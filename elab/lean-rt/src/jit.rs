//! In-process Cranelift JIT for flattened Lean IR (`prog::Prog`).
//!
//! Compiles hot interpreted functions one at a time directly into executable memory using the
//! existing `NativeCtx` ABI (`extern "C" fn(*mut NativeCtx, *const u64) -> u64`), counting
//! allocations identically to the interpreter and LLVM native code.
#![allow(unsafe_code)]

use std::collections::HashMap;
use std::time::Instant;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

static TOTAL_JIT_FNS: AtomicU64 = AtomicU64::new(0);
static TOTAL_JIT_OPS: AtomicU64 = AtomicU64::new(0);
static TOTAL_JIT_NS: AtomicU64 = AtomicU64::new(0);
static TOTAL_JIT_INSTRS: AtomicU64 = AtomicU64::new(0);

/// Return cumulative (fns, ops, ns, instrs) spent in Cranelift JIT compilation in this process.
pub fn global_stats() -> (u64, u64, u64, u64) {
    (
        TOTAL_JIT_FNS.load(Ordering::Relaxed),
        TOTAL_JIT_OPS.load(Ordering::Relaxed),
        TOTAL_JIT_NS.load(Ordering::Relaxed),
        TOTAL_JIT_INSTRS.load(Ordering::Relaxed),
    )
}

const JIT_TABLE_CAP: usize = 524_288;


use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, Block, FuncRef, InstBuilder, MachMemFlags, SigRef, Signature, StackSlot, StackSlotData,
    StackSlotKind, UserFuncName, Value, types,
};
use cranelift_codegen::isa::{CallConv, TargetFrontendConfig};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::Module;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::interp::Host;
use crate::layout;
use crate::native::{NativeCtx, NativeFn, abi};
use crate::obj::{self, EXTERNAL, Obj, Ref, SMALL_BYTES, bx};
use crate::prog::{Bi, NONE, Op, Prog, Sc};

/// Entry point of a Cranelift-JITted Lean IR function.
pub type JitFn = unsafe extern "C" fn(*mut NativeCtx, *const u64) -> u64;

/// How a direct call target `g` is known at JIT-compile time.
#[derive(Clone, Copy)]
pub(crate) enum CalleeInfo {
    SelfCall,
    Jit(JitFn),
    Native(NativeFn),
    Other,
}

#[derive(Default)]
struct JitStats {
    compiled_fns: usize,
    compiled_ops: usize,
    compile_ns: u64,
    compile_instrs: u64,
    failed_fns: usize,
    top: Vec<(String, usize, u64)>,
}

fn open_instr_fd() -> Option<i32> {
    #[repr(C)]
    struct PerfEventAttr {
        ty: u32,
        size: u32,
        config: u64,
        sample_period: u64,
        sample_type: u64,
        read_format: u64,
        flags: u64,
        wakeup_events: u32,
        bp_type: u32,
        config1: u64,
        config2: u64,
        branch_sample_type: u64,
        sample_regs_user: u64,
        sample_stack_user: u32,
        clockid: i32,
        sample_regs_intr: u64,
        aux_watermark: u32,
        sample_max_stack: u16,
        reserved2: u16,
    }
    let mut attr: PerfEventAttr = unsafe { std::mem::zeroed() };
    attr.ty = 0; // PERF_TYPE_HARDWARE
    attr.size = std::mem::size_of::<PerfEventAttr>() as u32;
    attr.config = 1; // PERF_COUNT_HW_INSTRUCTIONS
    attr.flags = (1 << 5) | (1 << 6); // exclude_kernel | exclude_hv
    let fd = unsafe { libc::syscall(libc::SYS_perf_event_open, &attr as *const _, 0i32, -1i32, -1i32, 0u64) } as i32;
    if fd >= 0 { Some(fd) } else { None }
}

fn read_instr(fd: Option<i32>) -> u64 {
    let Some(fd) = fd else { return 0 };
    let mut v: u64 = 0;
    let n = unsafe { libc::read(fd, &mut v as *mut u64 as *mut libc::c_void, 8) };
    if n == 8 { v } else { 0 }
}

/// Per-runtime Cranelift JIT state.
pub(crate) struct Jit {
    module: JITModule,
    ctx: cranelift_codegen::Context,
    fb_ctx: FunctionBuilderContext,
    pub(crate) threshold: u32,
    pub(crate) loop_threshold: u32,
    counts: Vec<u32>,
    failed: FxHashSet<u32>,
    stats: JitStats,
    print_stats: bool,
    opt_level: &'static str,
    instr_fd: Option<i32>,
    jit_table: Box<[AtomicUsize]>,
}

impl Drop for Jit {
    fn drop(&mut self) {
        if self.print_stats && self.stats.compiled_fns > 0 {
            self.stats.top.sort_by(|a, b| b.2.cmp(&a.2));
            let ms = self.stats.compile_ns as f64 / 1e6;
            let us_per_fn = (self.stats.compile_ns as f64 / 1e3) / self.stats.compiled_fns.max(1) as f64;
            let ns_per_op = self.stats.compile_ns as f64 / self.stats.compiled_ops.max(1) as f64;
            eprintln!(
                "cranelift-jit [opt={} thresh={}/{}]: {} fns ({} ops, {} failed) compiled in {:.2} ms / {:.3}G instrs ({:.1} us/fn, {:.0} ns/op, {:.0} instr/op)",
                self.opt_level,
                self.threshold,
                self.loop_threshold,
                self.stats.compiled_fns,
                self.stats.compiled_ops,
                self.stats.failed_fns,
                ms,
                self.stats.compile_instrs as f64 / 1e9,
                us_per_fn,
                ns_per_op,
                self.stats.compile_instrs as f64 / self.stats.compiled_ops.max(1) as f64
            );
            for (name, ops, ns) in self.stats.top.iter().take(15) {
                eprintln!("  {:7.1} us ({:4} ops) {}", *ns as f64 / 1e3, ops, name);
            }
        }
    }
}

impl Jit {
    #[cfg(test)]
    pub(crate) fn new_for_bench(opt_level: &'static str) -> Self {
        let mut flag_builder = settings::builder();
        flag_builder.set("opt_level", opt_level).expect("opt_level");
        flag_builder.set("use_colocated_libcalls", "false").expect("colocated");
        flag_builder.set("is_pic", "false").expect("is_pic");
        flag_builder.set("enable_verifier", "false").expect("verifier");
        let isa_builder = cranelift_native::builder().expect("host isa");
        let isa = isa_builder.finish(settings::Flags::new(flag_builder)).expect("isa");
        let builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let module = JITModule::new(builder);
        let ctx = module.make_context();
        Self {
            module,
            ctx,
            fb_ctx: FunctionBuilderContext::new(),
            threshold: 1,
            loop_threshold: 1,
            counts: Vec::new(),
            failed: FxHashSet::default(),
            stats: JitStats::default(),
            print_stats: false,
            opt_level,
            instr_fd: None,
            jit_table: (0..1024).map(|_| AtomicUsize::new(0)).collect::<Vec<_>>().into_boxed_slice(),
        }
    }

    pub(crate) fn from_env() -> Option<Box<Self>> {
        let raw = std::env::var("LEAP_JIT").ok()?;
        let raw = raw.trim();
        let (threshold, loop_threshold) = match raw {
            "" | "0" | "off" | "false" | "no" => return None,
            "1" | "on" | "true" | "yes" => {
                let lt = std::env::var("LEAP_JIT_LOOP_THRESH").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(16);
                (16, lt)
            }
            s => {
                let t = s.parse::<u32>().ok()?;
                if t == 0 {
                    return None;
                }
                let lt = std::env::var("LEAP_JIT_LOOP_THRESH").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(t);
                (t, lt)
            }
        };
        let opt_level: &'static str = match std::env::var("LEAP_JIT_OPT").ok().as_deref() {
            Some("none") => "none",
            Some("speed_and_size") => "speed_and_size",
            _ => "speed",
        };
        let print_stats = matches!(std::env::var("LEAP_JIT_STATS").ok().as_deref(), Some("1" | "true" | "on"));

        let mut flag_builder = settings::builder();
        flag_builder.set("opt_level", opt_level).expect("cranelift opt_level");
        flag_builder.set("use_colocated_libcalls", "false").expect("cranelift colocated");
        flag_builder.set("is_pic", "false").expect("cranelift is_pic");
        if !matches!(std::env::var("LEAP_JIT_VERIFY").ok().as_deref(), Some("1" | "true")) {
            flag_builder.set("enable_verifier", "false").expect("cranelift verifier");
        }
        let isa_builder = cranelift_native::builder().expect("cranelift native host isa");
        let isa = isa_builder.finish(settings::Flags::new(flag_builder)).expect("cranelift isa");
        let builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let module = JITModule::new(builder);
        let ctx = module.make_context();
        Some(Box::new(Self {
            module,
            ctx,
            fb_ctx: FunctionBuilderContext::new(),
            threshold,
            loop_threshold,
            counts: Vec::new(),
            failed: FxHashSet::default(),
            stats: JitStats::default(),
            print_stats,
            opt_level,
            instr_fd: open_instr_fd(),
            jit_table: (0..JIT_TABLE_CAP).map(|_| AtomicUsize::new(0)).collect::<Vec<_>>().into_boxed_slice(),
        }))
    }

    #[inline(always)]
    pub(crate) fn should_compile(&mut self, fid: u32, prog: &Prog) -> bool {
        let idx = fid as usize;
        if idx >= self.counts.len() {
            self.counts.resize(idx + 1, 0);
        }
        let c = self.counts[idx].saturating_add(1);
        self.counts[idx] = c;
        let limit = if has_loop(prog) { self.loop_threshold } else { self.threshold };
        c == limit && !self.failed.contains(&fid)
    }

    pub(crate) fn compile<H: Host>(
        &mut self,
        fid: u32,
        name: &str,
        prog: &Prog,
        callee_info: impl Fn(u32) -> CalleeInfo,
        const_val: impl Fn(u32) -> Option<(u64, bool)>,
        known_arity: impl Fn(u32) -> Option<usize>,
    ) -> Option<JitFn> {
        let t0 = Instant::now();
        let i0 = read_instr(self.instr_fd);
        let mut sig = self.module.make_signature();
        sig.call_conv = CallConv::SystemV;
        sig.params.push(AbiParam::new(types::I64)); // ctx: *mut NativeCtx
        sig.params.push(AbiParam::new(types::I64)); // args: *const u64
        sig.returns.push(AbiParam::new(types::I64)); // result: u64

        let func_id = match self.module.declare_anonymous_function(&sig) {
            Ok(id) => id,
            Err(_) => {
                self.failed.insert(fid);
                self.stats.failed_fns += 1;
                return None;
            }
        };
        self.ctx.func.signature = sig;
        self.ctx.func.name = UserFuncName::user(0, func_id.as_u32());

        let frontend_config = self.module.target_config();
        let self_ref = self.module.declare_func_in_func(func_id, &mut self.ctx.func);
        let jit_table_ptr = self.jit_table.as_ptr() as usize;
        {
            let builder = FunctionBuilder::new(&mut self.ctx.func, &mut self.fb_ctx);
            let mut compiler = Compiler::<H, _, _, _> {
                b: builder,
                prog,
                self_ref,
                frontend_config,
                jit_table_ptr,
                callee_info,
                const_val,
                known_arity,
                ctx_val: Value::from_u32(0),
                vars: Vec::new(),
                plain_vars: vec![false; prog.nvars as usize],
                op_blocks: HashMap::new(),
                body_block: Block::from_u32(0),
                trap_ret_blk: Block::from_u32(0),
                args_slot: StackSlot::from_u32(0),
                sigs: Sigs::default(),
                _host: std::marker::PhantomData,
            };
            compiler.emit();
        }

        if let Err(e) = self.module.define_function(func_id, &mut self.ctx) {
            if self.print_stats && self.stats.failed_fns < 3 { eprintln!("jit-define-err {}: {e:?}", name); }
            self.module.clear_context(&mut self.ctx);
            self.failed.insert(fid);
            self.stats.failed_fns += 1;
            return None;
        }
        self.module.clear_context(&mut self.ctx);
        if let Err(_e) = self.module.finalize_definitions() {
            self.failed.insert(fid);
            self.stats.failed_fns += 1;
            return None;
        }
        let code = self.module.get_finalized_function(func_id);
        let ns = t0.elapsed().as_nanos() as u64;
        let di = read_instr(self.instr_fd).saturating_sub(i0);
        self.stats.compiled_fns += 1;
        self.stats.compiled_ops += prog.ops.len();
        self.stats.compile_ns += ns;
        self.stats.compile_instrs += di;
        TOTAL_JIT_FNS.fetch_add(1, Ordering::Relaxed);
        TOTAL_JIT_OPS.fetch_add(prog.ops.len() as u64, Ordering::Relaxed);
        TOTAL_JIT_NS.fetch_add(ns, Ordering::Relaxed);
        TOTAL_JIT_INSTRS.fetch_add(di, Ordering::Relaxed);
        if (fid as usize) < self.jit_table.len() {
            self.jit_table[fid as usize].store(code as usize, Ordering::Relaxed);
        }
        if self.print_stats {
            self.stats.top.push((name.to_string(), prog.ops.len(), ns));
            if self.stats.compiled_fns == 1 || self.stats.compiled_fns % 25 == 0 || ns > 5_000_000 {
                eprintln!(
                    "jit-progress [opt={}]: fns={} ops={} total_ms={:.2} compile={:.3}G last={:.2}ms ({} ops) {}",
                    self.opt_level,
                    self.stats.compiled_fns,
                    self.stats.compiled_ops,
                    self.stats.compile_ns as f64 / 1e6,
                    self.stats.compile_instrs as f64 / 1e9,
                    ns as f64 / 1e6,
                    prog.ops.len(),
                    name
                );
            }
        }
        // SAFETY: `code` was produced by Cranelift with `CallConv::SystemV` and signature `(i64, i64) -> i64`.
        let f: JitFn = unsafe { std::mem::transmute(code) };
        Some(f)
    }
}

fn has_loop(prog: &Prog) -> bool {
    for (idx, op) in prog.ops.iter().enumerate() {
        match *op {
            Op::TailSelf { .. } => return true,
            Op::Jump { to } | Op::MoveJump { to, .. } | Op::Jmp { to, .. } if (to as usize) <= idx => return true,
            _ => {}
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Runtime C helpers called from JITted code
// ---------------------------------------------------------------------------

#[inline]
fn trusted_flags() -> MachMemFlags {
    MachMemFlags::trusted()
}

unsafe extern "C" fn jit_make_closure(fun: u64, arity: u64, args: *const u64, n: u64) -> u64 {
    let a = unsafe { std::slice::from_raw_parts(args, n as usize) };
    Obj::closure_from_fn(fun as u32, arity as u16, n as u16, |i| unsafe { Obj::from_word(a[i]) }).into_raw() as u64
}

unsafe extern "C" fn jit_constant<H: Host>(ctx: *mut NativeCtx, fid: u64) -> u64 {
    let rt = unsafe { abi::rt::<H>(ctx) };
    let r = rt.call_constant_from_jit(fid as u32);
    abi::ok(rt, r)
}

unsafe extern "C" fn jit_pap<H: Host>(ctx: *mut NativeCtx, fid: u64, args: *const u64, n: u64) -> u64 {
    let (rt, a) = unsafe { (abi::rt::<H>(ctx), std::slice::from_raw_parts(args, n as usize)) };
    let r = rt.partial_application_from_jit(fid as u32, a);
    abi::ok(rt, r)
}

unsafe extern "C" fn jit_inc_slow(o: u64, n: u32) {
    let r = unsafe { Ref::from_word(o) };
    r.retain_n(n);
}

unsafe extern "C" fn jit_dec_slow(o: u64) {
    drop(unsafe { Obj::from_word(o) });
}

unsafe extern "C" fn jit_reset_ctor(o: u64, n: u64) -> u64 {
    unsafe { Obj::from_word(o) }.reset_ctor(n as usize).into_raw() as u64
}

unsafe extern "C" fn jit_take_proj<H: Host>(ctx: *mut NativeCtx, o: u64, i: u64, n: u64) -> u64 {
    let obj = unsafe { Obj::from_word(o) };
    match obj.take_ctor_field(i as usize, n as u32) {
        Ok(v) => v.into_raw() as u64,
        Err(o) => {
            let rt = unsafe { abi::rt::<H>(ctx) };
            let r = match H::ext_proj(rt, o.borrow(), i as usize) {
                Ok(v) => {
                    v.retain_n(n as u32);
                    let word = v.addr() as u64;
                    drop(o);
                    Ok(word)
                }
                Err(e) => {
                    drop(o);
                    Err(e)
                }
            };
            abi::ok(rt, r)
        }
    }
}

unsafe extern "C" fn jit_ref_read<H: Host>(ctx: *mut NativeCtx, r_word: u64, take: u64) -> u64 {
    let rt = unsafe { abi::rt::<H>(ctx) };
    let r = unsafe { Ref::from_word(r_word) };
    let take = take != 0;
    let value = r.read_ref_cell(take).into_raw();
    if take && (r.is_shared_cell() || r.cell_context() == obj::ESCAPED_CONTEXT) {
        rt.record_taken_ref(r.addr(), value as usize);
    }
    value as u64
}

unsafe extern "C" fn jit_ref_write<H: Host>(ctx: *mut NativeCtx, r_word: u64, v_word: u64, swap: u64) -> u64 {
    let rt = unsafe { abi::rt::<H>(ctx) };
    let r = unsafe { Ref::from_word(r_word) };
    let v = unsafe { Obj::from_word(v_word) };
    let res = if swap != 0 {
        crate::prims::sys::swap_ref(rt, r, v).map(|old| old.into_raw() as u64)
    } else {
        crate::prims::sys::ref_set(rt, r, v).map(|()| bx(0) as u64)
    };
    abi::ok(rt, res)
}

unsafe extern "C" fn jit_str_eq(a: u64, b: u64) -> u64 {
    if a == b {
        return 1;
    }
    let (x, y): (Ref<'_, crate::view::Str>, Ref<'_, crate::view::Str>) =
        unsafe { (Ref::from_word(a).cast(), Ref::from_word(b).cast()) };
    u64::from(x.bytes() == y.bytes())
}

unsafe extern "C" fn jit_name_cmp_op(op: u64, a: u64, b: u64) -> u64 {
    let (x, y): (Ref<'_, crate::views::Name>, Ref<'_, crate::views::Name>) =
        unsafe { (Ref::from_word(a).cast(), Ref::from_word(b).cast()) };
    let code = |o: std::cmp::Ordering| match o {
        std::cmp::Ordering::Less => 0u64,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    };
    match op {
        0 => u64::from(crate::name::eq(x, y)),
        1 => u64::from(crate::name::quick_cmp(x, y).is_lt()),
        2 => code(crate::name::quick_cmp(x, y)),
        3 => u64::from(crate::name::cmp(x, y).is_lt()),
        _ => code(crate::name::cmp(x, y)),
    }
}

unsafe extern "C" fn jit_ext_tag_fast<H: Host>(ctx: *mut NativeCtx, o: u64) -> u64 {
    let r = unsafe { Ref::from_word(o) };
    if let Some(h) = r.header()
        && h.other == abi::EXTERNAL_FIELDS
    {
        let raw = unsafe { *(o as *const u64).byte_add(layout::EXTERNAL_TAG as usize) };
        if raw != 0 {
            return raw - 1;
        }
    }
    unsafe { abi::n_ext_tag::<H>(ctx, r) }
}

unsafe extern "C" fn jit_ext_proj_fast<H: Host>(ctx: *mut NativeCtx, o: u64, i: u64) -> u64 {
    let r = unsafe { Ref::from_word(o) };
    if i < abi::EXTERNAL_FIELD_COUNT as u64
        && let Some(h) = r.header()
        && h.other == abi::EXTERNAL_FIELDS
    {
        let raw = unsafe { *(o as *const u64).byte_add(layout::EXTERNAL_FIELDS as usize + 8 * i as usize) };
        if raw != 0 {
            return raw;
        }
    }
    unsafe { abi::n_ext_proj::<H>(ctx, r, i) }
}

// ---------------------------------------------------------------------------
// Cranelift IR Emitter
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Sigs {
    by_shape: FxHashMap<(u8, bool), SigRef>,
    inc_mt: Option<SigRef>,
}

struct Compiler<'a, H: Host, F1, F2, F3> {
    b: FunctionBuilder<'a>,
    prog: &'a Prog,
    self_ref: FuncRef,
    frontend_config: TargetFrontendConfig,
    jit_table_ptr: usize,
    callee_info: F1,
    const_val: F2,
    known_arity: F3,
    ctx_val: Value,
    vars: Vec<Variable>,
    plain_vars: Vec<bool>,
    op_blocks: HashMap<usize, Block>,
    body_block: Block,
    trap_ret_blk: Block,
    args_slot: StackSlot,
    sigs: Sigs,
    _host: std::marker::PhantomData<H>,
}

impl<'a, H: Host, F1, F2, F3> Compiler<'a, H, F1, F2, F3>
where
    F1: Fn(u32) -> CalleeInfo,
    F2: Fn(u32) -> Option<(u64, bool)>,
    F3: Fn(u32) -> Option<usize>,
{
    fn sig(&mut self, nparams: u8, ret: bool) -> SigRef {
        if let Some(&sr) = self.sigs.by_shape.get(&(nparams, ret)) {
            return sr;
        }
        let mut s = Signature::new(CallConv::SystemV);
        for _ in 0..nparams {
            s.params.push(AbiParam::new(types::I64));
        }
        if ret {
            s.returns.push(AbiParam::new(types::I64));
        }
        let sr = self.b.import_signature(s);
        self.sigs.by_shape.insert((nparams, ret), sr);
        sr
    }

    fn sig_inc_mt(&mut self) -> SigRef {
        if let Some(sr) = self.sigs.inc_mt {
            return sr;
        }
        let mut s = Signature::new(CallConv::SystemV);
        s.params.push(AbiParam::new(types::I64));
        s.params.push(AbiParam::new(types::I32));
        let sr = self.b.import_signature(s);
        self.sigs.inc_mt = Some(sr);
        sr
    }

    fn call_helper(&mut self, ptr: usize, args: &[Value], ret: bool) -> Option<Value> {
        let sr = self.sig(args.len() as u8, ret);
        let addr = self.b.ins().iconst(types::I64, ptr as i64);
        let inst = self.b.ins().call_indirect(sr, addr, args);
        if ret { Some(self.b.inst_results(inst)[0]) } else { None }
    }

    fn load_ctx(&mut self, off: usize) -> Value {
        self.b.ins().load(types::I64, trusted_flags(), self.ctx_val, off as i32)
    }

    fn check_trap(&mut self) {
        let trapped = self.load_ctx(std::mem::offset_of!(NativeCtx, trapped));
        let is_trapped = self.b.ins().icmp_imm(IntCC::NotEqual, trapped, 0);
        let cont_blk = self.b.create_block();
        self.b.ins().brif(is_trapped, self.trap_ret_blk, &[], cont_blk, &[]);
        self.b.switch_to_block(cont_blk);
    }

    fn trap_msg(&mut self, msg: &'static str) {
        let f = self.load_ctx(std::mem::offset_of!(NativeCtx, trap));
        let sr = self.sig(3, false);
        let ptr = self.b.ins().iconst(types::I64, msg.as_ptr() as usize as i64);
        let len = self.b.ins().iconst(types::I64, msg.len() as i64);
        self.b.ins().call_indirect(sr, f, &[self.ctx_val, ptr, len]);
        let zero = self.b.ins().iconst(types::I64, 0);
        self.b.ins().return_(&[zero]);
    }

    #[inline]
    fn get_var(&mut self, x: u32) -> Value {
        let v = self.vars[x as usize];
        self.b.use_var(v)
    }

    #[inline]
    fn set_var(&mut self, x: u32, val: Value) {
        let v = self.vars[x as usize];
        self.b.def_var(v, val);
    }

    fn fill_args(&mut self, arg_vars: &[u32]) -> Value {
        let base = self.b.ins().stack_addr(types::I64, self.args_slot, 0);
        for (i, &v) in arg_vars.iter().enumerate() {
            let val = self.get_var(v);
            self.b.ins().store(trusted_flags(), val, base, (i * 8) as i32);
        }
        base
    }

    fn fill_arg_vals(&mut self, vals: &[Value]) -> Value {
        let base = self.b.ins().stack_addr(types::I64, self.args_slot, 0);
        for (i, &val) in vals.iter().enumerate() {
            self.b.ins().store(trusted_flags(), val, base, (i * 8) as i32);
        }
        base
    }

    fn emit_inc(&mut self, o: Value, n: u32) {
        if n == 0 {
            return;
        }
        let is_sc = self.b.ins().band_imm(o, 1);
        let sc_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sc, 0);
        let obj_blk = self.b.create_block();
        let bump_blk = self.b.create_block();
        let slow_blk = self.b.create_block();
        let done_blk = self.b.create_block();
        self.b.set_cold_block(slow_blk);

        self.b.ins().brif(sc_cond, done_blk, &[], obj_blk, &[]);

        self.b.switch_to_block(obj_blk);
        let rc = self.b.ins().load(types::I32, trusted_flags(), o, layout::RC as i32);
        let is_st = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, rc, 0);
        self.b.ins().brif(is_st, bump_blk, &[], slow_blk, &[]);

        self.b.switch_to_block(bump_blk);
        let rc1 = self.b.ins().iadd_imm(rc, n as i64);
        self.b.ins().store(trusted_flags(), rc1, o, layout::RC as i32);
        self.b.ins().jump(done_blk, &[]);

        self.b.switch_to_block(slow_blk);
        let is_mt = self.b.ins().icmp_imm(IntCC::SignedLessThan, rc, 0);
        let mt_blk = self.b.create_block();
        self.b.set_cold_block(mt_blk);
        self.b.ins().brif(is_mt, mt_blk, &[], done_blk, &[]);

        self.b.switch_to_block(mt_blk);
        let sr = self.sig_inc_mt();
        let fptr = self.b.ins().iconst(types::I64, jit_inc_slow as *const () as usize as i64);
        let nv = self.b.ins().iconst(types::I32, n as i64);
        self.b.ins().call_indirect(sr, fptr, &[o, nv]);
        self.b.ins().jump(done_blk, &[]);

        self.b.switch_to_block(done_blk);
    }

    fn emit_dec(&mut self, o: Value) {
        let is_sc = self.b.ins().band_imm(o, 1);
        let sc_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sc, 0);
        let obj_blk = self.b.create_block();
        let drop_blk = self.b.create_block();
        let slow_blk = self.b.create_block();
        let done_blk = self.b.create_block();
        self.b.set_cold_block(slow_blk);

        self.b.ins().brif(sc_cond, done_blk, &[], obj_blk, &[]);

        self.b.switch_to_block(obj_blk);
        let rc = self.b.ins().load(types::I32, trusted_flags(), o, layout::RC as i32);
        let many = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, rc, 1);
        self.b.ins().brif(many, drop_blk, &[], slow_blk, &[]);

        self.b.switch_to_block(drop_blk);
        let rc1 = self.b.ins().iadd_imm(rc, -1);
        self.b.ins().store(trusted_flags(), rc1, o, layout::RC as i32);
        self.b.ins().jump(done_blk, &[]);

        self.b.switch_to_block(slow_blk);
        self.call_helper(jit_dec_slow as *const () as usize, &[o], false);
        self.b.ins().jump(done_blk, &[]);

        self.b.switch_to_block(done_blk);
    }

    fn emit_alloc_ctor(&mut self, tag: u32, objs: u32, scalars: u32) -> Value {
        let sz = (8 + 8 * objs as u64 + scalars as u64 + 7) & !7;
        if sz > SMALL_BYTES as u64 {
            let f = self.load_ctx(std::mem::offset_of!(NativeCtx, alloc_ctor));
            let sr = self.sig(3, true);
            let t = self.b.ins().iconst(types::I64, tag as i64);
            let o = self.b.ins().iconst(types::I64, objs as i64);
            let s = self.b.ins().iconst(types::I64, scalars as i64);
            let inst = self.b.ins().call_indirect(sr, f, &[t, o, s]);
            return self.b.inst_results(inst)[0];
        }
        let heads = self.load_ctx(std::mem::offset_of!(NativeCtx, heads));
        let list_off = (sz / 8 * 8) as i32;
        let cell = self.b.ins().load(types::I64, trusted_flags(), heads, list_off);
        let is_null = self.b.ins().icmp_imm(IntCC::Equal, cell, 0);

        let fast_blk = self.b.create_block();
        let slow_blk = self.b.create_block();
        let done_blk = self.b.create_block();
        self.b.append_block_param(done_blk, types::I64);
        self.b.set_cold_block(slow_blk);

        self.b.ins().brif(is_null, slow_blk, &[], fast_blk, &[]);

        self.b.switch_to_block(fast_blk);
        let next = self.b.ins().load(types::I64, trusted_flags(), cell, 0);
        self.b.ins().store(trusted_flags(), next, heads, list_off);
        let beats_ptr = self.load_ctx(std::mem::offset_of!(NativeCtx, beats));
        let b = self.b.ins().load(types::I64, trusted_flags(), beats_ptr, 0);
        let b1 = self.b.ins().iadd_imm(b, 1);
        self.b.ins().store(trusted_flags(), b1, beats_ptr, 0);
        let hdr = self.b.ins().iconst(types::I64, layout::header_word(1, sz as u16, objs as u8, tag as u8) as i64);
        self.b.ins().store(trusted_flags(), hdr, cell, 0);
        let zero = self.b.ins().iconst(types::I64, 0);
        for w in (1 + objs as u64)..(sz / 8) {
            self.b.ins().store(trusted_flags(), zero, cell, (w * 8) as i32);
        }
        self.b.ins().jump(done_blk, &[cell.into()]);

        self.b.switch_to_block(slow_blk);
        let f = self.load_ctx(std::mem::offset_of!(NativeCtx, alloc_ctor));
        let sr = self.sig(3, true);
        let t = self.b.ins().iconst(types::I64, tag as i64);
        let o = self.b.ins().iconst(types::I64, objs as i64);
        let s = self.b.ins().iconst(types::I64, scalars as i64);
        let inst = self.b.ins().call_indirect(sr, f, &[t, o, s]);
        let slow_val = self.b.inst_results(inst)[0];
        self.b.ins().jump(done_blk, &[slow_val.into()]);

        self.b.switch_to_block(done_blk);
        self.b.block_params(done_blk)[0]
    }

    fn emit_proj(&mut self, y_val: Value, i: u32) -> Value {
        let tg = self.b.ins().uload8(types::I64, trusted_flags(), y_val, layout::TAG as i32);
        let is_ext = self.b.ins().icmp_imm(IntCC::Equal, tg, EXTERNAL as i64);
        let ext_blk = self.b.create_block();
        let own_blk = self.b.create_block();
        let done_blk = self.b.create_block();
        self.b.append_block_param(done_blk, types::I64);
        self.b.set_cold_block(ext_blk);

        self.b.ins().brif(is_ext, ext_blk, &[], own_blk, &[]);

        self.b.switch_to_block(ext_blk);
        let iv = self.b.ins().iconst(types::I64, i as i64);
        let ev = self.call_helper(jit_ext_proj_fast::<H> as *const () as usize, &[self.ctx_val, y_val, iv], true).unwrap();
        self.check_trap();
        self.b.ins().jump(done_blk, &[ev.into()]);

        self.b.switch_to_block(own_blk);
        let ov = self.b.ins().load(types::I64, trusted_flags(), y_val, layout::ctor_word(i as u64) as i32);
        self.b.ins().jump(done_blk, &[ov.into()]);

        self.b.switch_to_block(done_blk);
        self.b.block_params(done_blk)[0]
    }

    fn emit_call_fid(&mut self, f: u32, arg_vars: &[u32]) -> Value {
        let base = self.fill_args(arg_vars);
        let res = match (self.callee_info)(f) {
            CalleeInfo::SelfCall => {
                let inst = self.b.ins().call(self.self_ref, &[self.ctx_val, base]);
                self.b.inst_results(inst)[0]
            }
            CalleeInfo::Jit(ptr) => {
                self.call_helper(ptr as usize, &[self.ctx_val, base], true).unwrap()
            }
            CalleeInfo::Native(nf) => {
                let direct = self.b.ins().iconst(types::I64, nf.direct() as i64);
                self.call_helper(nf.adapter() as usize, &[self.ctx_val, direct, base], true).unwrap()
            }
            CalleeInfo::Other => {
                if (f as usize) < JIT_TABLE_CAP {
                    let slot_addr = self.b.ins().iconst(types::I64, (self.jit_table_ptr + (f as usize) * 8) as i64);
                    let jptr = self.b.ins().load(types::I64, trusted_flags(), slot_addr, 0);
                    let has_jit = self.b.ins().icmp_imm(IntCC::NotEqual, jptr, 0);
                    let jit_blk = self.b.create_block();
                    let slow_blk = self.b.create_block();
                    let done_blk = self.b.create_block();
                    self.b.append_block_param(done_blk, types::I64);
                    self.b.ins().brif(has_jit, jit_blk, &[], slow_blk, &[]);

                    self.b.switch_to_block(jit_blk);
                    let jsr = self.sig(2, true);
                    let jinst = self.b.ins().call_indirect(jsr, jptr, &[self.ctx_val, base]);
                    let jr = self.b.inst_results(jinst)[0];
                    self.b.ins().jump(done_blk, &[jr.into()]);

                    self.b.switch_to_block(slow_blk);
                    let call_fn = self.load_ctx(std::mem::offset_of!(NativeCtx, call));
                    let sr = self.sig(4, true);
                    let fv = self.b.ins().iconst(types::I64, f as i64);
                    let nv = self.b.ins().iconst(types::I64, arg_vars.len() as i64);
                    let inst = self.b.ins().call_indirect(sr, call_fn, &[self.ctx_val, fv, base, nv]);
                    let sr_val = self.b.inst_results(inst)[0];
                    self.b.ins().jump(done_blk, &[sr_val.into()]);

                    self.b.switch_to_block(done_blk);
                    self.b.block_params(done_blk)[0]
                } else {
                    let call_fn = self.load_ctx(std::mem::offset_of!(NativeCtx, call));
                    let sr = self.sig(4, true);
                    let fv = self.b.ins().iconst(types::I64, f as i64);
                    let nv = self.b.ins().iconst(types::I64, arg_vars.len() as i64);
                    let inst = self.b.ins().call_indirect(sr, call_fn, &[self.ctx_val, fv, base, nv]);
                    self.b.inst_results(inst)[0]
                }
            }
        };
        self.check_trap();
        res
    }

    fn emit_call_fid_vals(&mut self, f: u32, vals: &[Value]) -> Value {
        let base = self.fill_arg_vals(vals);
        let call_fn = self.load_ctx(std::mem::offset_of!(NativeCtx, call));
        let sr = self.sig(4, true);
        let fv = self.b.ins().iconst(types::I64, f as i64);
        let nv = self.b.ins().iconst(types::I64, vals.len() as i64);
        let inst = self.b.ins().call_indirect(sr, call_fn, &[self.ctx_val, fv, base, nv]);
        let res = self.b.inst_results(inst)[0];
        self.check_trap();
        res
    }

    fn mask_bits(&mut self, bits: u8, v: Value) -> Value {
        if bits == 64 {
            v
        } else {
            self.b.ins().band_imm(v, ((1u64 << bits) - 1) as i64)
        }
    }

    /// Emit inline Cranelift IR for `Bi` on 1 or 2 argument values, falling back to `ctx.call(f, vals)`.
    fn emit_bi2(&mut self, bi: Bi, a0: Value, a1: Value, n: usize, f: u32) -> Value {
        let fallback_vals = |c: &mut Self| -> Value {
            if n == 1 {
                c.emit_call_fid_vals(f, &[a0])
            } else {
                c.emit_call_fid_vals(f, &[a0, a1])
            }
        };

        macro_rules! nat2_op {
            ($body:expr) => {{
                let both = self.b.ins().band(a0, a1);
                let is_small = self.b.ins().band_imm(both, 1);
                let ok = self.b.ins().icmp_imm(IntCC::NotEqual, is_small, 0);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(ok, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let x = self.b.ins().ushr_imm(a0, 1);
                let y = self.b.ins().ushr_imm(a1, 1);
                let res: Value = ($body)(self, x, y, slow);
                self.b.ins().jump(done, &[res.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }};
        }

        match bi {
            Bi::Add(bits) => {
                let r = self.b.ins().iadd(a0, a1);
                self.mask_bits(bits, r)
            }
            Bi::Sub(bits) => {
                let r = self.b.ins().isub(a0, a1);
                self.mask_bits(bits, r)
            }
            Bi::Mul(bits) => {
                let r = self.b.ins().imul(a0, a1);
                self.mask_bits(bits, r)
            }
            Bi::Land(bits) => {
                let r = self.b.ins().band(a0, a1);
                self.mask_bits(bits, r)
            }
            Bi::Lor(bits) => {
                let r = self.b.ins().bor(a0, a1);
                self.mask_bits(bits, r)
            }
            Bi::Xor(bits) => {
                let r = self.b.ins().bxor(a0, a1);
                self.mask_bits(bits, r)
            }
            Bi::Shl(bits) => {
                let sh = self.b.ins().band_imm(a1, (bits as i64) - 1);
                let r = self.b.ins().ishl(a0, sh);
                self.mask_bits(bits, r)
            }
            Bi::Shr(bits) => {
                let sh = self.b.ins().band_imm(a1, (bits as i64) - 1);
                let r = self.b.ins().ushr(a0, sh);
                self.mask_bits(bits, r)
            }
            Bi::Eq(_) => {
                let c = self.b.ins().icmp(IntCC::Equal, a0, a1);
                self.b.ins().uextend(types::I64, c)
            }
            Bi::Lt(_) => {
                let c = self.b.ins().icmp(IntCC::UnsignedLessThan, a0, a1);
                self.b.ins().uextend(types::I64, c)
            }
            Bi::Le(_) => {
                let c = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, a0, a1);
                self.b.ins().uextend(types::I64, c)
            }
            Bi::Trunc(bits) => self.mask_bits(bits, a0),
            Bi::ToNat(bits) => {
                if bits < 64 {
                    let s = self.b.ins().ishl_imm(a0, 1);
                    self.b.ins().bor_imm(s, 1)
                } else {
                    let ok = self.b.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, a0, 0);
                    let fast = self.b.create_block();
                    let slow = self.b.create_block();
                    let done = self.b.create_block();
                    self.b.append_block_param(done, types::I64);
                    self.b.set_cold_block(slow);
                    self.b.ins().brif(ok, fast, &[], slow, &[]);
                    self.b.switch_to_block(fast);
                    let s = self.b.ins().ishl_imm(a0, 1);
                    let r = self.b.ins().bor_imm(s, 1);
                    self.b.ins().jump(done, &[r.into()]);
                    self.b.switch_to_block(slow);
                    let sv = fallback_vals(self);
                    self.b.ins().jump(done, &[sv.into()]);
                    self.b.switch_to_block(done);
                    self.b.block_params(done)[0]
                }
            }
            Bi::OfNat(bits) => {
                let is_small = self.b.ins().band_imm(a0, 1);
                let ok = self.b.ins().icmp_imm(IntCC::NotEqual, is_small, 0);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(ok, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let u = self.b.ins().ushr_imm(a0, 1);
                let r = self.mask_bits(bits, u);
                self.b.ins().jump(done, &[r.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::MixHash => {
                let m = self.b.ins().iconst(types::I64, 0xc6a4a7935bd1e995u64 as i64);
                let k1 = self.b.ins().imul(a1, m);
                let k2 = self.b.ins().ushr_imm(k1, 47);
                let k3 = self.b.ins().bxor(k1, k2);
                let k4 = self.b.ins().bxor(k3, m);
                let h1 = self.b.ins().bxor(a0, k4);
                self.b.ins().imul(h1, m)
            }
            Bi::NatEq => {
                let either = self.b.ins().bor(a0, a1);
                let any_small = self.b.ins().band_imm(either, 1);
                let ok = self.b.ins().icmp_imm(IntCC::NotEqual, any_small, 0);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(ok, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let eq = self.b.ins().icmp(IntCC::Equal, a0, a1);
                let r = self.b.ins().uextend(types::I64, eq);
                self.b.ins().jump(done, &[r.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::NatLt => nat2_op!(|c: &mut Self, x, y, _slow| {
                let cmp = c.b.ins().icmp(IntCC::UnsignedLessThan, x, y);
                c.b.ins().uextend(types::I64, cmp)
            }),
            Bi::NatLe => nat2_op!(|c: &mut Self, x, y, _slow| {
                let cmp = c.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, x, y);
                c.b.ins().uextend(types::I64, cmp)
            }),
            Bi::NatAdd => nat2_op!(|c: &mut Self, x, y, slow| {
                let sum = c.b.ins().iadd(x, y);
                let fits = c.b.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, sum, 0);
                let ok_blk = c.b.create_block();
                c.b.ins().brif(fits, ok_blk, &[], slow, &[]);
                c.b.switch_to_block(ok_blk);
                let s = c.b.ins().ishl_imm(sum, 1);
                c.b.ins().bor_imm(s, 1)
            }),
            Bi::NatSub => nat2_op!(|c: &mut Self, x, y, _slow| {
                let ge = c.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, x, y);
                let diff = c.b.ins().isub(x, y);
                let zero = c.b.ins().iconst(types::I64, 0);
                let sat = c.b.ins().select(ge, diff, zero);
                let s = c.b.ins().ishl_imm(sat, 1);
                c.b.ins().bor_imm(s, 1)
            }),
            Bi::NatLand => nat2_op!(|c: &mut Self, x, y, _slow| {
                let v = c.b.ins().band(x, y);
                let s = c.b.ins().ishl_imm(v, 1);
                c.b.ins().bor_imm(s, 1)
            }),
            Bi::NatLor => nat2_op!(|c: &mut Self, x, y, _slow| {
                let v = c.b.ins().bor(x, y);
                let s = c.b.ins().ishl_imm(v, 1);
                c.b.ins().bor_imm(s, 1)
            }),
            Bi::NatXor => nat2_op!(|c: &mut Self, x, y, _slow| {
                let v = c.b.ins().bxor(x, y);
                let s = c.b.ins().ishl_imm(v, 1);
                c.b.ins().bor_imm(s, 1)
            }),
            Bi::NatShr => nat2_op!(|c: &mut Self, x, y, _slow| {
                let small_sh = c.b.ins().icmp_imm(IntCC::UnsignedLessThan, y, 64);
                let shifted = c.b.ins().ushr(x, y);
                let zero = c.b.ins().iconst(types::I64, 0);
                let v = c.b.ins().select(small_sh, shifted, zero);
                let s = c.b.ins().ishl_imm(v, 1);
                c.b.ins().bor_imm(s, 1)
            }),
            Bi::NatMul => nat2_op!(|c: &mut Self, x, y, slow| {
                let (prod, of) = c.b.ins().umul_overflow(x, y);
                let not_of = c.b.ins().icmp_imm(IntCC::Equal, of, 0);
                let fits_bits = c.b.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, prod, 0);
                let ok_all = c.b.ins().band(not_of, fits_bits);
                let ok_blk = c.b.create_block();
                c.b.ins().brif(ok_all, ok_blk, &[], slow, &[]);
                c.b.switch_to_block(ok_blk);
                let s = c.b.ins().ishl_imm(prod, 1);
                c.b.ins().bor_imm(s, 1)
            }),
            Bi::ArraySize => {
                let sz = self.b.ins().load(types::I64, trusted_flags(), a1, layout::ARRAY_SIZE as i32);
                let s = self.b.ins().ishl_imm(sz, 1);
                self.b.ins().bor_imm(s, 1)
            }
            Bi::ArrayUSize => {
                self.b.ins().load(types::I64, trusted_flags(), a1, layout::ARRAY_SIZE as i32)
            }
            Bi::BytesSize { string } => {
                let sz = self.b.ins().load(types::I64, trusted_flags(), a0, if string { layout::STRING_SIZE } else { layout::ARRAY_SIZE } as i32);
                let len = if string { self.b.ins().iadd_imm(sz, -1) } else { sz };
                let s = self.b.ins().ishl_imm(len, 1);
                self.b.ins().bor_imm(s, 1)
            }
            Bi::StrAtEnd => {
                let is_small = self.b.ins().band_imm(a1, 1);
                let small_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_small, 0);
                let fast = self.b.create_block();
                let big = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(big);
                self.b.ins().brif(small_cond, fast, &[], big, &[]);
                self.b.switch_to_block(fast);
                let idx = self.b.ins().ushr_imm(a1, 1);
                let sz = self.b.ins().load(types::I64, trusted_flags(), a0, layout::STRING_SIZE as i32);
                let len = self.b.ins().iadd_imm(sz, -1);
                let ge = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, idx, len);
                let r = self.b.ins().uextend(types::I64, ge);
                self.b.ins().jump(done, &[r.into()]);
                self.b.switch_to_block(big);
                let one = self.b.ins().iconst(types::I64, 1);
                self.b.ins().jump(done, &[one.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::StrGet { has_proof: false } => {
                let is_small = self.b.ins().band_imm(a1, 1);
                let small_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_small, 0);
                let check_len = self.b.create_block();
                let check_ascii = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(small_cond, check_len, &[], slow, &[]);
                self.b.switch_to_block(check_len);
                let idx = self.b.ins().ushr_imm(a1, 1);
                let sz = self.b.ins().load(types::I64, trusted_flags(), a0, layout::STRING_SIZE as i32);
                let len = self.b.ins().iadd_imm(sz, -1);
                let in_b = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                self.b.ins().brif(in_b, check_ascii, &[], slow, &[]);
                self.b.switch_to_block(check_ascii);
                let ptr = self.b.ins().iadd(a0, idx);
                let byte = self.b.ins().uload8(types::I64, trusted_flags(), ptr, layout::STRING_DATA as i32);
                let ascii = self.b.ins().icmp_imm(IntCC::UnsignedLessThan, byte, 128);
                self.b.ins().brif(ascii, done, &[byte.into()], slow, &[]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::StrNext { has_proof: false } => {
                let is_small = self.b.ins().band_imm(a1, 1);
                let small_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_small, 0);
                let check_len = self.b.create_block();
                let check_ascii = self.b.create_block();
                let ok_blk = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(small_cond, check_len, &[], slow, &[]);
                self.b.switch_to_block(check_len);
                let idx = self.b.ins().ushr_imm(a1, 1);
                let sz = self.b.ins().load(types::I64, trusted_flags(), a0, layout::STRING_SIZE as i32);
                let len = self.b.ins().iadd_imm(sz, -1);
                let in_b = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                self.b.ins().brif(in_b, check_ascii, &[], slow, &[]);
                self.b.switch_to_block(check_ascii);
                let ptr = self.b.ins().iadd(a0, idx);
                let byte = self.b.ins().uload8(types::I64, trusted_flags(), ptr, layout::STRING_DATA as i32);
                let ascii = self.b.ins().icmp_imm(IntCC::UnsignedLessThan, byte, 128);
                self.b.ins().brif(ascii, ok_blk, &[], slow, &[]);
                self.b.switch_to_block(ok_blk);
                let next = self.b.ins().iadd_imm(a1, 2);
                self.b.ins().jump(done, &[next.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::StrEq => {
                let eq_ptr = self.b.ins().icmp(IntCC::Equal, a0, a1);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.ins().brif(eq_ptr, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let one = self.b.ins().iconst(types::I64, 1);
                self.b.ins().jump(done, &[one.into()]);
                self.b.switch_to_block(slow);
                let r = self.call_helper(jit_str_eq as *const () as usize, &[a0, a1], true).unwrap();
                self.b.ins().jump(done, &[r.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::NameEq => {
                let eq_ptr = self.b.ins().icmp(IntCC::Equal, a0, a1);
                let same_blk = self.b.create_block();
                let chk_sc = self.b.create_block();
                let chk_hash = self.b.create_block();
                let slow = self.b.create_block();
                let diff_blk = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(eq_ptr, same_blk, &[], chk_sc, &[]);
                self.b.switch_to_block(same_blk);
                let one = self.b.ins().iconst(types::I64, 1);
                self.b.ins().jump(done, &[one.into()]);
                self.b.switch_to_block(chk_sc);
                let any_sc = self.b.ins().bor(a0, a1);
                let sc_bit = self.b.ins().band_imm(any_sc, 1);
                let is_sc = self.b.ins().icmp_imm(IntCC::NotEqual, sc_bit, 0);
                self.b.ins().brif(is_sc, diff_blk, &[], chk_hash, &[]);
                self.b.switch_to_block(chk_hash);
                let h0 = self.b.ins().load(types::I64, trusted_flags(), a0, layout::ctor_scalar(2, 0) as i32);
                let h1 = self.b.ins().load(types::I64, trusted_flags(), a1, layout::ctor_scalar(2, 0) as i32);
                let same_h = self.b.ins().icmp(IntCC::Equal, h0, h1);
                self.b.ins().brif(same_h, slow, &[], diff_blk, &[]);
                self.b.switch_to_block(diff_blk);
                let zero = self.b.ins().iconst(types::I64, 0);
                self.b.ins().jump(done, &[zero.into()]);
                self.b.switch_to_block(slow);
                let neq_fn = self.load_ctx(std::mem::offset_of!(NativeCtx, name_eq));
                let sr = self.sig(2, true);
                let inst = self.b.ins().call_indirect(sr, neq_fn, &[a0, a1]);
                let r = self.b.inst_results(inst)[0];
                self.b.ins().jump(done, &[r.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::NameLt | Bi::NameCmp | Bi::NameLexLt | Bi::NameLexCmp => {
                let op = match bi {
                    Bi::NameLt => 1,
                    Bi::NameCmp => 2,
                    Bi::NameLexLt => 3,
                    _ => 4,
                };
                let opv = self.b.ins().iconst(types::I64, op);
                self.call_helper(jit_name_cmp_op as *const () as usize, &[opv, a0, a1], true).unwrap()
            }
            Bi::PtrAddr => {
                let ptr = self.load_ctx(std::mem::offset_of!(NativeCtx, addr_uses));
                let c = self.b.ins().load(types::I64, trusted_flags(), ptr, 0);
                let c1 = self.b.ins().iadd_imm(c, 1);
                self.b.ins().store(trusted_flags(), c1, ptr, 0);
                a1
            }
            Bi::ExprData | Bi::ExprHash | Bi::ExprHas { .. } => {
                let tg = self.b.ins().uload8(types::I64, trusted_flags(), a0, layout::TAG as i32);
                let is_ext = self.b.ins().icmp_imm(IntCC::Equal, tg, EXTERNAL as i64);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(is_ext, slow, &[], fast, &[]);
                self.b.switch_to_block(fast);
                let num_objs = self.b.ins().uload8(types::I64, trusted_flags(), a0, layout::OTHER as i32);
                let off = self.b.ins().ishl_imm(num_objs, 3);
                let p = self.b.ins().iadd(a0, off);
                let data = self.b.ins().load(types::I64, trusted_flags(), p, layout::HEADER as i32);
                let res = match bi {
                    Bi::ExprData => data,
                    Bi::ExprHash => self.b.ins().band_imm(data, 0xffff_ffffu64 as i64),
                    Bi::ExprHas { shift, width } => {
                        let s = self.b.ins().ushr_imm(data, shift as i64);
                        let m = self.b.ins().band_imm(s, ((1u64 << width) - 1) as i64);
                        let nz = self.b.ins().icmp_imm(IntCC::NotEqual, m, 0);
                        self.b.ins().uextend(types::I64, nz)
                    }
                    _ => unreachable!(),
                };
                self.b.ins().jump(done, &[res.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::ExprIs(want) => {
                let tg = self.b.ins().uload8(types::I64, trusted_flags(), a0, layout::TAG as i32);
                let is_ext = self.b.ins().icmp_imm(IntCC::Equal, tg, EXTERNAL as i64);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(is_ext, slow, &[], fast, &[]);
                self.b.switch_to_block(fast);
                let eq = self.b.ins().icmp_imm(IntCC::Equal, tg, want as i64);
                let r = self.b.ins().uextend(types::I64, eq);
                self.b.ins().jump(done, &[r.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::ExprIsAtomic => {
                let tg = self.b.ins().uload8(types::I64, trusted_flags(), a0, layout::TAG as i32);
                let is_ext = self.b.ins().icmp_imm(IntCC::Equal, tg, EXTERNAL as i64);
                let fast = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(is_ext, slow, &[], fast, &[]);
                self.b.switch_to_block(fast);
                let le4 = self.b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, tg, 4);
                let eq9 = self.b.ins().icmp_imm(IntCC::Equal, tg, 9);
                let atomic = self.b.ins().bor(le4, eq9);
                let r = self.b.ins().uextend(types::I64, atomic);
                self.b.ins().jump(done, &[r.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::ExprEqv => {
                let eq_ptr = self.b.ins().icmp(IntCC::Equal, a0, a1);
                let same = self.b.create_block();
                let chk = self.b.create_block();
                let cmp_h = self.b.create_block();
                let diff = self.b.create_block();
                let slow = self.b.create_block();
                let done = self.b.create_block();
                self.b.append_block_param(done, types::I64);
                self.b.set_cold_block(slow);
                self.b.ins().brif(eq_ptr, same, &[], chk, &[]);
                self.b.switch_to_block(same);
                let one = self.b.ins().iconst(types::I64, 1);
                self.b.ins().jump(done, &[one.into()]);
                self.b.switch_to_block(chk);
                let t0 = self.b.ins().uload8(types::I64, trusted_flags(), a0, layout::TAG as i32);
                let t1 = self.b.ins().uload8(types::I64, trusted_flags(), a1, layout::TAG as i32);
                let e0 = self.b.ins().icmp_imm(IntCC::Equal, t0, EXTERNAL as i64);
                let e1 = self.b.ins().icmp_imm(IntCC::Equal, t1, EXTERNAL as i64);
                let any_ext = self.b.ins().bor(e0, e1);
                self.b.ins().brif(any_ext, slow, &[], cmp_h, &[]);
                self.b.switch_to_block(cmp_h);
                let o0 = self.b.ins().uload8(types::I64, trusted_flags(), a0, layout::OTHER as i32);
                let o1 = self.b.ins().uload8(types::I64, trusted_flags(), a1, layout::OTHER as i32);
                let off0 = self.b.ins().ishl_imm(o0, 3);
                let off1 = self.b.ins().ishl_imm(o1, 3);
                let p0 = self.b.ins().iadd(a0, off0);
                let p1 = self.b.ins().iadd(a1, off1);
                let h0 = self.b.ins().uload32(trusted_flags(), p0, layout::HEADER as i32);
                let h1 = self.b.ins().uload32(trusted_flags(), p1, layout::HEADER as i32);
                let same_h = self.b.ins().icmp(IntCC::Equal, h0, h1);
                self.b.ins().brif(same_h, slow, &[], diff, &[]);
                self.b.switch_to_block(diff);
                let zero = self.b.ins().iconst(types::I64, 0);
                self.b.ins().jump(done, &[zero.into()]);
                self.b.switch_to_block(slow);
                let sv = fallback_vals(self);
                self.b.ins().jump(done, &[sv.into()]);
                self.b.switch_to_block(done);
                self.b.block_params(done)[0]
            }
            Bi::ExprMkAppData => {
                let f = self.load_ctx(std::mem::offset_of!(NativeCtx, app_data));
                let sr = self.sig(2, true);
                let inst = self.b.ins().call_indirect(sr, f, &[a0, a1]);
                self.b.inst_results(inst)[0]
            }
            Bi::ExprApp => {
                let f = self.load_ctx(std::mem::offset_of!(NativeCtx, expr_app));
                let sr = self.sig(3, true);
                let inst = self.b.ins().call_indirect(sr, f, &[self.ctx_val, a0, a1]);
                let r = self.b.inst_results(inst)[0];
                self.check_trap();
                r
            }
            Bi::NameStr | Bi::NameNum => {
                let f = self.load_ctx(std::mem::offset_of!(NativeCtx, name_node));
                let sr = self.sig(3, true);
                let k = self.b.ins().iconst(types::I64, if bi == Bi::NameStr { 1 } else { 0 });
                let inst = self.b.ins().call_indirect(sr, f, &[a0, a1, k]);
                self.b.inst_results(inst)[0]
            }
            _ => fallback_vals(self),
        }
    }

    fn emit_case_dispatch(&mut self, tag: Value, t: u32, len: u32) {
        let mut switch = Switch::new();
        let def_idx = self.prog.tables[(t + len) as usize];
        let def_blk = if def_idx == NONE {
            let b = self.b.create_block();
            self.b.set_cold_block(b);
            b
        } else {
            self.op_blocks[&(def_idx as usize)]
        };
        for i in 0..len {
            let target = self.prog.tables[(t + i) as usize];
            if target != NONE && target != def_idx {
                let blk = self.op_blocks[&(target as usize)];
                switch.set_entry(i as u128, blk);
            }
        }
        switch.emit(&mut self.b, tag, def_blk);
        if def_idx == NONE {
            self.b.switch_to_block(def_blk);
            self.trap_msg("no alternative for tag in JIT");
        }
    }

    fn emit(mut self) {
        let mut max_args: usize = 6;
        for op in &self.prog.ops {
            let n = match *op {
                Op::Fap { n, .. } | Op::Tail { n, .. } | Op::Pap { n, .. } | Op::Ap { n, .. } | Op::TailAp { n, .. } | Op::Bi { n, .. } => n as usize,
                Op::Reuse { size, .. } => size as usize,
                Op::RefWrite { .. } => 5,
                Op::ArrayGet { .. } => 4,
                _ => 0,
            };
            if n > max_args {
                max_args = n;
            }
        }
        self.args_slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            (max_args * 8) as u32,
            3,
        ));

        for _ in 0..self.prog.nvars {
            self.vars.push(self.b.declare_var(types::I64));
        }

        self.body_block = self.b.create_block();
        self.trap_ret_blk = self.b.create_block();
        self.b.set_cold_block(self.trap_ret_blk);
        self.op_blocks.insert(0, self.body_block);
        for op in &self.prog.ops {
            match *op {
                Op::Jump { to } | Op::MoveJump { to, .. } | Op::Jmp { to, .. } => {
                    let t = to as usize;
                    self.op_blocks.entry(t).or_insert_with(|| self.b.create_block());
                }
                Op::Case { t, len, .. } | Op::CaseU { t, len, .. } => {
                    for i in 0..=(len as usize) {
                        let dst = self.prog.tables[t as usize + i];
                        if dst != NONE {
                            self.op_blocks.entry(dst as usize).or_insert_with(|| self.b.create_block());
                        }
                    }
                }
                Op::SharedCase { t, .. } | Op::BiCase { t, .. } => {
                    for i in 0..2 {
                        let dst = self.prog.tables[t as usize + i];
                        if dst != NONE {
                            self.op_blocks.entry(dst as usize).or_insert_with(|| self.b.create_block());
                        }
                    }
                }
                _ => {}
            }
        }

        let entry = self.b.create_block();
        self.b.append_block_params_for_function_params(entry);
        self.b.switch_to_block(entry);
        let ctx = self.b.block_params(entry)[0];
        let args_ptr = self.b.block_params(entry)[1];
        self.ctx_val = ctx;

        let zero = self.b.ins().iconst(types::I64, 0);
        for i in (self.prog.np as usize)..(self.prog.nvars as usize) {
            let v = self.vars[i];
            self.b.def_var(v, zero);
        }
        for i in 0..(self.prog.np as usize) {
            let val = self.b.ins().load(types::I64, trusted_flags(), args_ptr, (i * 8) as i32);
            let v = self.vars[i];
            self.b.def_var(v, val);
        }
        if self.prog.erased {
            let one = self.b.ins().iconst(types::I64, bx(0) as i64);
            let last = self.vars[self.prog.nvars as usize - 1];
            self.b.def_var(last, one);
        }
        self.b.ins().jump(self.body_block, &[]);

        let mut terminated = true;
        for (idx, op) in self.prog.ops.iter().enumerate() {
            if let Some(&blk) = self.op_blocks.get(&idx) {
                if !terminated {
                    self.b.ins().jump(blk, &[]);
                }
                self.b.switch_to_block(blk);
                terminated = false;
            } else if terminated {
                continue;
            }

            match *op {
                Op::Val { x, v } => {
                    let c = self.b.ins().iconst(types::I64, v as i64);
                    self.set_var(x, c);
                }
                Op::ValPair { x, y, first, second } => {
                    let c0 = self.b.ins().iconst(types::I64, first as i64);
                    let c1 = self.b.ins().iconst(types::I64, second as i64);
                    self.set_var(x, c0);
                    self.set_var(y, c1);
                }
                Op::ValRet { v } => {
                    let c = self.b.ins().iconst(types::I64, v as i64);
                    self.b.ins().return_(&[c]);
                    terminated = true;
                }
                Op::Ret { y } => {
                    let v = self.get_var(y);
                    self.b.ins().return_(&[v]);
                    terminated = true;
                }
                Op::Jump { to } => {
                    let blk = self.op_blocks[&(to as usize)];
                    self.b.ins().jump(blk, &[]);
                    terminated = true;
                }
                Op::MoveJump { to, x, y } => {
                    let v = self.get_var(y);
                    self.set_var(x, v);
                    let blk = self.op_blocks[&(to as usize)];
                    self.b.ins().jump(blk, &[]);
                    terminated = true;
                }
                Op::Jmp { to, a, n } => {
                    let pairs = &self.prog.args[a as usize..(a + 2 * n) as usize];
                    for pair in pairs.chunks_exact(2) {
                        let v = self.get_var(pair[1]);
                        self.set_var(pair[0], v);
                    }
                    let blk = self.op_blocks[&(to as usize)];
                    self.b.ins().jump(blk, &[]);
                    terminated = true;
                }
                Op::TailSelf { a, n } => {
                    let pairs = &self.prog.args[a as usize..(a + 2 * n) as usize];
                    for pair in pairs.chunks_exact(2) {
                        let v = self.get_var(pair[1]);
                        self.set_var(pair[0], v);
                    }
                    self.b.ins().jump(self.body_block, &[]);
                    terminated = true;
                }
                Op::Unreachable => {
                    self.trap_msg("unreachable code in JIT");
                    terminated = true;
                }
                Op::Constant { x, f } => {
                    let val = if let Some((v, shared)) = (self.const_val)(f) {
                        let c = self.b.ins().iconst(types::I64, v as i64);
                        if shared {
                            self.emit_inc(c, 1);
                        }
                        c
                    } else {
                        let fv = self.b.ins().iconst(types::I64, f as i64);
                        let r = self.call_helper(jit_constant::<H> as *const () as usize, &[self.ctx_val, fv], true).unwrap();
                        self.check_trap();
                        r
                    };
                    self.set_var(x, val);
                }
                Op::Proj { x, i, y } => {
                    let yv = self.get_var(y);
                    let v = self.emit_proj(yv, i);
                    self.set_var(x, v);
                }
                Op::ProjPair { first: [x, i, y], second: [next, j, z] } => {
                    let yv = self.get_var(y);
                    let v0 = self.emit_proj(yv, i);
                    self.set_var(x, v0);
                    let zv = self.get_var(z);
                    let v1 = self.emit_proj(zv, j);
                    self.set_var(next, v1);
                }
                Op::ProjInc { x, i, y, n } => {
                    let yv = self.get_var(y);
                    let v = self.emit_proj(yv, i);
                    self.emit_inc(v, n);
                    self.set_var(x, v);
                }
                Op::TakeProj { x, i, y, n } => {
                    let yv = self.get_var(y);
                    let tg = self.b.ins().uload8(types::I64, trusted_flags(), yv, layout::TAG as i32);
                    let is_ctor = self.b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, tg, 243);
                    let fast_blk = self.b.create_block();
                    let slow_blk = self.b.create_block();
                    let done_blk = self.b.create_block();
                    self.b.append_block_param(done_blk, types::I64);
                    self.b.set_cold_block(slow_blk);
                    self.b.ins().brif(is_ctor, fast_blk, &[], slow_blk, &[]);

                    self.b.switch_to_block(fast_blk);
                    let field = self.b.ins().load(types::I64, trusted_flags(), yv, layout::ctor_word(i as u64) as i32);
                    self.emit_inc(field, n);
                    self.emit_dec(yv);
                    self.b.ins().jump(done_blk, &[field.into()]);

                    self.b.switch_to_block(slow_blk);
                    let iv = self.b.ins().iconst(types::I64, i as i64);
                    let nv = self.b.ins().iconst(types::I64, n as i64);
                    let sr = self.call_helper(jit_take_proj::<H> as *const () as usize, &[self.ctx_val, yv, iv, nv], true).unwrap();
                    self.check_trap();
                    self.b.ins().jump(done_blk, &[sr.into()]);

                    self.b.switch_to_block(done_blk);
                    let r = self.b.block_params(done_blk)[0];
                    self.set_var(x, r);
                }
                Op::UProj { x, i, y } => {
                    let yv = self.get_var(y);
                    let v = self.b.ins().load(types::I64, trusted_flags(), yv, layout::ctor_word(i as u64) as i32);
                    self.set_var(x, v);
                }
                Op::SProj { x, n, off, y, sc } => {
                    let yv = self.get_var(y);
                    let tg = self.b.ins().uload8(types::I64, trusted_flags(), yv, layout::TAG as i32);
                    let is_ext = self.b.ins().icmp_imm(IntCC::Equal, tg, EXTERNAL as i64);
                    let ext_blk = self.b.create_block();
                    let own_blk = self.b.create_block();
                    let done_blk = self.b.create_block();
                    self.b.append_block_param(done_blk, types::I64);
                    self.b.set_cold_block(ext_blk);
                    self.b.ins().brif(is_ext, ext_blk, &[], own_blk, &[]);

                    self.b.switch_to_block(ext_blk);
                    let f = self.load_ctx(std::mem::offset_of!(NativeCtx, ext_sproj));
                    let sr = self.sig(4, true);
                    let nv = self.b.ins().iconst(types::I64, n as i64);
                    let ov = self.b.ins().iconst(types::I64, off as i64);
                    let inst = self.b.ins().call_indirect(sr, f, &[self.ctx_val, yv, nv, ov]);
                    let ev = self.b.inst_results(inst)[0];
                    self.check_trap();
                    self.b.ins().jump(done_blk, &[ev.into()]);

                    self.b.switch_to_block(own_blk);
                    let byte_off = layout::ctor_scalar(n as u64, off as u64) as i32;
                    let lv = match sc {
                        Sc::U8 => self.b.ins().uload8(types::I64, trusted_flags(), yv, byte_off),
                        Sc::U16 => self.b.ins().uload16(types::I64, trusted_flags(), yv, byte_off),
                        Sc::U32 | Sc::Float32 => self.b.ins().uload32(trusted_flags(), yv, byte_off),
                        _ => self.b.ins().load(types::I64, trusted_flags(), yv, byte_off),
                    };
                    self.b.ins().jump(done_blk, &[lv.into()]);

                    self.b.switch_to_block(done_blk);
                    let v = self.b.block_params(done_blk)[0];
                    self.set_var(x, v);
                }
                Op::Inc { x, n } => {
                    let xv = self.get_var(x);
                    self.emit_inc(xv, n);
                }
                Op::Incs { a, n } => {
                    let pairs = &self.prog.args[a as usize..(a + 2 * n) as usize];
                    for pair in pairs.chunks_exact(2) {
                        let xv = self.get_var(pair[0]);
                        self.emit_inc(xv, pair[1]);
                    }
                }
                Op::Dec { x } => {
                    let xv = self.get_var(x);
                    self.emit_dec(xv);
                }
                Op::Decs { a, n } => {
                    let xs = &self.prog.args[a as usize..(a + n) as usize];
                    for &v in xs {
                        let xv = self.get_var(v);
                        self.emit_dec(xv);
                    }
                }
                Op::Del { x } => {
                    let xv = self.get_var(x);
                    let is_sc = self.b.ins().band_imm(xv, 1);
                    let sc_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sc, 0);
                    let free_blk = self.b.create_block();
                    let done_blk = self.b.create_block();
                    self.b.ins().brif(sc_cond, done_blk, &[], free_blk, &[]);
                    self.b.switch_to_block(free_blk);
                    let f = self.load_ctx(std::mem::offset_of!(NativeCtx, free_cell));
                    let sr = self.sig(1, false);
                    self.b.ins().call_indirect(sr, f, &[xv]);
                    self.b.ins().jump(done_blk, &[]);
                    self.b.switch_to_block(done_blk);
                }
                Op::Ctor { x, cidx, size, scalar, a } => {
                    let o = self.emit_alloc_ctor(cidx, size, scalar);
                    let fields = &self.prog.args[a as usize..(a + size) as usize];
                    for (i, &fv) in fields.iter().enumerate() {
                        let v = self.get_var(fv);
                        self.b.ins().store(trusted_flags(), v, o, layout::ctor_word(i as u64) as i32);
                    }
                    self.set_var(x, o);
                }
                Op::CtorRet { cidx, size, scalar, a } => {
                    let o = self.emit_alloc_ctor(cidx, size, scalar);
                    let fields = &self.prog.args[a as usize..(a + size) as usize];
                    for (i, &fv) in fields.iter().enumerate() {
                        let v = self.get_var(fv);
                        self.b.ins().store(trusted_flags(), v, o, layout::ctor_word(i as u64) as i32);
                    }
                    self.b.ins().return_(&[o]);
                    terminated = true;
                }
                Op::Reset { x, n, y } => {
                    let yv = self.get_var(y);
                    let nv = self.b.ins().iconst(types::I64, n as i64);
                    let r = self.call_helper(jit_reset_ctor as *const () as usize, &[yv, nv], true).unwrap();
                    self.set_var(x, r);
                }
                Op::Reuse { x, y, cidx, size, scalar, upd, a } => {
                    let yv = self.get_var(y);
                    let is_sc = self.b.ins().band_imm(yv, 1);
                    let sc_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sc, 0);
                    let alloc_blk = self.b.create_block();
                    let reuse_blk = self.b.create_block();
                    let done_blk = self.b.create_block();
                    self.b.append_block_param(done_blk, types::I64);
                    self.b.ins().brif(sc_cond, alloc_blk, &[], reuse_blk, &[]);

                    self.b.switch_to_block(alloc_blk);
                    let fresh = self.emit_alloc_ctor(cidx, size, scalar);
                    self.b.ins().jump(done_blk, &[fresh.into()]);

                    self.b.switch_to_block(reuse_blk);
                    if upd {
                        let cv = self.b.ins().iconst(types::I64, cidx as i64);
                        self.b.ins().istore8(trusted_flags(), cv, yv, layout::TAG as i32);
                    }
                    self.b.ins().jump(done_blk, &[yv.into()]);

                    self.b.switch_to_block(done_blk);
                    let o = self.b.block_params(done_blk)[0];
                    let fields = &self.prog.args[a as usize..(a + size) as usize];
                    for (i, &fv) in fields.iter().enumerate() {
                        let v = self.get_var(fv);
                        self.b.ins().store(trusted_flags(), v, o, layout::ctor_word(i as u64) as i32);
                    }
                    self.set_var(x, o);
                }
                Op::Set { x, i, y } => {
                    let xv = self.get_var(x);
                    let yv = self.get_var(y);
                    self.b.ins().store(trusted_flags(), yv, xv, layout::ctor_word(i as u64) as i32);
                }
                Op::SetTag { x, c } => {
                    let xv = self.get_var(x);
                    let cv = self.b.ins().iconst(types::I64, c as i64);
                    self.b.ins().istore8(trusted_flags(), cv, xv, layout::TAG as i32);
                }
                Op::USet { x, i, y } => {
                    let xv = self.get_var(x);
                    let yv = self.get_var(y);
                    self.b.ins().store(trusted_flags(), yv, xv, layout::ctor_word(i as u64) as i32);
                }
                Op::SSet { x, n, off, y, sc } => {
                    let xv = self.get_var(x);
                    let yv = self.get_var(y);
                    let byte_off = layout::ctor_scalar(n as u64, off as u64) as i32;
                    match sc {
                        Sc::U8 => { self.b.ins().istore8(trusted_flags(), yv, xv, byte_off); }
                        Sc::U16 => { self.b.ins().istore16(trusted_flags(), yv, xv, byte_off); }
                        Sc::U32 | Sc::Float32 => { self.b.ins().istore32(trusted_flags(), yv, xv, byte_off); }
                        _ => { self.b.ins().store(trusted_flags(), yv, xv, byte_off); }
                    }
                }
                Op::Box { x, y, sc } => {
                    let yv = self.get_var(y);
                    let r = match sc {
                        Sc::U8 | Sc::U16 | Sc::U32 => {
                            let s = self.b.ins().ishl_imm(yv, 1);
                            self.b.ins().bor_imm(s, 1)
                        }
                        Sc::U64 | Sc::USize | Sc::Float => {
                            let o = self.emit_alloc_ctor(0, 0, 8);
                            self.b.ins().store(trusted_flags(), yv, o, layout::HEADER as i32);
                            o
                        }
                        Sc::Float32 => {
                            let o = self.emit_alloc_ctor(0, 0, 4);
                            self.b.ins().istore32(trusted_flags(), yv, o, layout::HEADER as i32);
                            o
                        }
                        Sc::Obj => yv,
                    };
                    self.set_var(x, r);
                }
                Op::Unbox { x, y, sc } => {
                    let yv = self.get_var(y);
                    let r = match sc {
                        Sc::U8 | Sc::U16 | Sc::U32 => self.b.ins().ushr_imm(yv, 1),
                        Sc::U64 | Sc::USize | Sc::Float => self.b.ins().load(types::I64, trusted_flags(), yv, layout::HEADER as i32),
                        Sc::Float32 => self.b.ins().uload32(trusted_flags(), yv, layout::HEADER as i32),
                        Sc::Obj => yv,
                    };
                    self.set_var(x, r);
                }
                Op::IsShared { x, y } => {
                    let yv = self.get_var(y);
                    let is_sc = self.b.ins().band_imm(yv, 1);
                    let sc_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sc, 0);
                    let obj_blk = self.b.create_block();
                    let done_blk = self.b.create_block();
                    self.b.append_block_param(done_blk, types::I64);
                    let zero = self.b.ins().iconst(types::I64, 0);
                    self.b.ins().brif(sc_cond, done_blk, &[zero.into()], obj_blk, &[]);
                    self.b.switch_to_block(obj_blk);
                    let rc = self.b.ins().load(types::I32, trusted_flags(), yv, layout::RC as i32);
                    let ne1 = self.b.ins().icmp_imm(IntCC::NotEqual, rc, 1);
                    let r = self.b.ins().uextend(types::I64, ne1);
                    self.b.ins().jump(done_blk, &[r.into()]);
                    self.b.switch_to_block(done_blk);
                    let v = self.b.block_params(done_blk)[0];
                    self.set_var(x, v);
                }
                Op::SharedCase { x, y, t } => {
                    let yv = self.get_var(y);
                    let is_sc = self.b.ins().band_imm(yv, 1);
                    let sc_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sc, 0);
                    let obj_blk = self.b.create_block();
                    let done_blk = self.b.create_block();
                    self.b.append_block_param(done_blk, types::I64);
                    let zero = self.b.ins().iconst(types::I64, 0);
                    self.b.ins().brif(sc_cond, done_blk, &[zero.into()], obj_blk, &[]);
                    self.b.switch_to_block(obj_blk);
                    let rc = self.b.ins().load(types::I32, trusted_flags(), yv, layout::RC as i32);
                    let ne1 = self.b.ins().icmp_imm(IntCC::NotEqual, rc, 1);
                    let r = self.b.ins().uextend(types::I64, ne1);
                    self.b.ins().jump(done_blk, &[r.into()]);
                    self.b.switch_to_block(done_blk);
                    let v = self.b.block_params(done_blk)[0];
                    self.set_var(x, v);
                    let t0 = self.prog.tables[t as usize];
                    let t1 = self.prog.tables[t as usize + 1];
                    let b0 = if t0 == NONE { let b = self.b.create_block(); self.b.set_cold_block(b); b } else { self.op_blocks[&(t0 as usize)] };
                    let b1 = if t1 == NONE { let b = self.b.create_block(); self.b.set_cold_block(b); b } else { self.op_blocks[&(t1 as usize)] };
                    let cond = self.b.ins().icmp_imm(IntCC::NotEqual, v, 0);
                    self.b.ins().brif(cond, b1, &[], b0, &[]);
                    if t0 == NONE {
                        self.b.switch_to_block(b0);
                        self.trap_msg("no alternative for SharedCase 0");
                    }
                    if t1 == NONE {
                        self.b.switch_to_block(b1);
                        self.trap_msg("no alternative for SharedCase 1");
                    }
                    terminated = true;
                }
                Op::Case { y, t, len } => {
                    let yv = self.get_var(y);
                    let is_sc = self.b.ins().band_imm(yv, 1);
                    let sc_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sc, 0);
                    let sc_blk = self.b.create_block();
                    let ob_blk = self.b.create_block();
                    let ext_blk = self.b.create_block();
                    let tag_blk = self.b.create_block();
                    self.b.append_block_param(tag_blk, types::I64);
                    self.b.set_cold_block(ext_blk);

                    self.b.ins().brif(sc_cond, sc_blk, &[], ob_blk, &[]);

                    self.b.switch_to_block(sc_blk);
                    let st = self.b.ins().ushr_imm(yv, 1);
                    self.b.ins().jump(tag_blk, &[st.into()]);

                    self.b.switch_to_block(ob_blk);
                    let ot = self.b.ins().uload8(types::I64, trusted_flags(), yv, layout::TAG as i32);
                    let is_ext = self.b.ins().icmp_imm(IntCC::Equal, ot, EXTERNAL as i64);
                    self.b.ins().brif(is_ext, ext_blk, &[], tag_blk, &[ot.into()]);

                    self.b.switch_to_block(ext_blk);
                    let et = self.call_helper(jit_ext_tag_fast::<H> as *const () as usize, &[self.ctx_val, yv], true).unwrap();
                    self.check_trap();
                    self.b.ins().jump(tag_blk, &[et.into()]);

                    self.b.switch_to_block(tag_blk);
                    let tag = self.b.block_params(tag_blk)[0];
                    self.emit_case_dispatch(tag, t, len);
                    terminated = true;
                }
                Op::CaseU { y, t, len } => {
                    let tag = self.get_var(y);
                    self.emit_case_dispatch(tag, t, len);
                    terminated = true;
                }
                Op::Fap { x, f, a, n } => {
                    let slice = &self.prog.args[a as usize..(a + n) as usize];
                    let r = self.emit_call_fid(f, slice);
                    self.set_var(x, r);
                }
                Op::Tail { x: _, f, a, n } => {
                    let slice = &self.prog.args[a as usize..(a + n) as usize];
                    let r = self.emit_call_fid(f, slice);
                    self.b.ins().return_(&[r]);
                    terminated = true;
                }
                Op::Pap { x, f, a, n } => {
                    let slice = &self.prog.args[a as usize..(a + n) as usize];
                    let c = if let Some(arity) = (self.known_arity)(f) {
                        let base = self.fill_args(slice);
                        let fv = self.b.ins().iconst(types::I64, f as i64);
                        let av = self.b.ins().iconst(types::I64, arity as i64);
                        let nv = self.b.ins().iconst(types::I64, n as i64);
                        self.call_helper(jit_make_closure as *const () as usize, &[fv, av, base, nv], true).unwrap()
                    } else {
                        let base = self.fill_args(slice);
                        let fv = self.b.ins().iconst(types::I64, f as i64);
                        let nv = self.b.ins().iconst(types::I64, n as i64);
                        let r = self.call_helper(jit_pap::<H> as *const () as usize, &[self.ctx_val, fv, base, nv], true).unwrap();
                        self.check_trap();
                        r
                    };
                    self.set_var(x, c);
                }
                Op::Ap { x, c, a, n } => {
                    let cv = self.get_var(c);
                    let slice = &self.prog.args[a as usize..(a + n) as usize];
                    let base = self.fill_args(slice);
                    let ap_fn = self.load_ctx(std::mem::offset_of!(NativeCtx, apply));
                    let sr = self.sig(4, true);
                    let nv = self.b.ins().iconst(types::I64, n as i64);
                    let inst = self.b.ins().call_indirect(sr, ap_fn, &[self.ctx_val, cv, base, nv]);
                    let r = self.b.inst_results(inst)[0];
                    self.check_trap();
                    self.set_var(x, r);
                }
                Op::TailAp { x: _, c, a, n } => {
                    let cv = self.get_var(c);
                    let slice = &self.prog.args[a as usize..(a + n) as usize];
                    let base = self.fill_args(slice);
                    let ap_fn = self.load_ctx(std::mem::offset_of!(NativeCtx, apply));
                    let sr = self.sig(4, true);
                    let nv = self.b.ins().iconst(types::I64, n as i64);
                    let inst = self.b.ins().call_indirect(sr, ap_fn, &[self.ctx_val, cv, base, nv]);
                    let r = self.b.inst_results(inst)[0];
                    self.b.ins().return_(&[r]);
                    terminated = true;
                }
                Op::ArrayGet { x, erased, array, index, owned, usize: is_usize, f } => {
                    let arr = self.get_var(array);
                    let idx_raw = self.get_var(index);
                    let elem = if is_usize {
                        let off = self.b.ins().ishl_imm(idx_raw, 3);
                        let p = self.b.ins().iadd(arr, off);
                        let v = self.b.ins().load(types::I64, trusted_flags(), p, layout::ARRAY_DATA as i32);
                        if owned {
                            self.emit_inc(v, 1);
                        }
                        v
                    } else {
                        let is_sm = self.b.ins().band_imm(idx_raw, 1);
                        let ok = self.b.ins().icmp_imm(IntCC::NotEqual, is_sm, 0);
                        let fast = self.b.create_block();
                        let slow = self.b.create_block();
                        let done = self.b.create_block();
                        self.b.append_block_param(done, types::I64);
                        self.b.set_cold_block(slow);
                        self.b.ins().brif(ok, fast, &[], slow, &[]);
                        self.b.switch_to_block(fast);
                        let idx = self.b.ins().ushr_imm(idx_raw, 1);
                        let off = self.b.ins().ishl_imm(idx, 3);
                        let p = self.b.ins().iadd(arr, off);
                        let v = self.b.ins().load(types::I64, trusted_flags(), p, layout::ARRAY_DATA as i32);
                        if owned {
                            self.emit_inc(v, 1);
                        }
                        self.b.ins().jump(done, &[v.into()]);
                        self.b.switch_to_block(slow);
                        let er = self.get_var(erased);
                        let sv = self.emit_call_fid_vals(f, &[er, arr, idx_raw, er]);
                        self.b.ins().jump(done, &[sv.into()]);
                        self.b.switch_to_block(done);
                        self.b.block_params(done)[0]
                    };
                    self.set_var(x, elem);
                }
                Op::RefRead { x, reference, take, .. } => {
                    let rv = self.get_var(reference);
                    let rc = self.b.ins().load(types::I32, trusted_flags(), rv, layout::RC as i32);
                    let is_local = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, rc, 0);
                    let fast = self.b.create_block();
                    let slow = self.b.create_block();
                    let done = self.b.create_block();
                    self.b.append_block_param(done, types::I64);
                    self.b.set_cold_block(slow);
                    if !take {
                        self.b.ins().brif(is_local, fast, &[], slow, &[]);
                        self.b.switch_to_block(fast);
                        let v = self.b.ins().load(types::I64, trusted_flags(), rv, layout::CELL_VALUE as i32);
                        self.emit_inc(v, 1);
                        self.b.ins().jump(done, &[v.into()]);
                    } else {
                        let chk_esc = self.b.create_block();
                        self.b.ins().brif(is_local, chk_esc, &[], slow, &[]);
                        self.b.switch_to_block(chk_esc);
                        let cell_ctx = self.b.ins().load(types::I64, trusted_flags(), rv, layout::CELL_CONTEXT as i32);
                        let esc_addr = &obj::ESCAPED_CONTEXT as *const usize as usize as i64;
                        let not_esc = self.b.ins().icmp_imm(IntCC::NotEqual, cell_ctx, esc_addr);
                        self.b.ins().brif(not_esc, fast, &[], slow, &[]);
                        self.b.switch_to_block(fast);
                        let v = self.b.ins().load(types::I64, trusted_flags(), rv, layout::CELL_VALUE as i32);
                        let z = self.b.ins().iconst(types::I64, 0);
                        self.b.ins().store(trusted_flags(), z, rv, layout::CELL_VALUE as i32);
                        self.b.ins().jump(done, &[v.into()]);
                    }
                    self.b.switch_to_block(slow);
                    let tv = self.b.ins().iconst(types::I64, take as i64);
                    let sv = self.call_helper(jit_ref_read::<H> as *const () as usize, &[self.ctx_val, rv, tv], true).unwrap();
                    self.b.ins().jump(done, &[sv.into()]);
                    self.b.switch_to_block(done);
                    let res = self.b.block_params(done)[0];
                    self.set_var(x, res);
                }
                Op::RefWrite { x, reference, value, swap, .. } => {
                    let rv = self.get_var(reference);
                    let vv = self.get_var(value);
                    let rc = self.b.ins().load(types::I32, trusted_flags(), rv, layout::RC as i32);
                    let is_local = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, rc, 0);
                    let chk_ctx = self.b.create_block();
                    let fast = self.b.create_block();
                    let slow = self.b.create_block();
                    let done = self.b.create_block();
                    self.b.append_block_param(done, types::I64);
                    self.b.set_cold_block(slow);
                    self.b.ins().brif(is_local, chk_ctx, &[], slow, &[]);

                    self.b.switch_to_block(chk_ctx);
                    let cell_ctx = self.b.ins().load(types::I64, trusted_flags(), rv, layout::CELL_CONTEXT as i32);
                    let cur_ctx = self.load_ctx(std::mem::offset_of!(NativeCtx, cell_context));
                    let same_ctx = self.b.ins().icmp(IntCC::Equal, cell_ctx, cur_ctx);
                    self.b.ins().brif(same_ctx, fast, &[], slow, &[]);

                    self.b.switch_to_block(fast);
                    let old = self.b.ins().load(types::I64, trusted_flags(), rv, layout::CELL_VALUE as i32);
                    self.b.ins().store(trusted_flags(), vv, rv, layout::CELL_VALUE as i32);
                    let r = if swap {
                        old
                    } else {
                        let non_null = self.b.ins().icmp_imm(IntCC::NotEqual, old, 0);
                        let dec_blk = self.b.create_block();
                        let after = self.b.create_block();
                        self.b.ins().brif(non_null, dec_blk, &[], after, &[]);
                        self.b.switch_to_block(dec_blk);
                        self.emit_dec(old);
                        self.b.ins().jump(after, &[]);
                        self.b.switch_to_block(after);
                        self.b.ins().iconst(types::I64, bx(0) as i64)
                    };
                    self.b.ins().jump(done, &[r.into()]);

                    self.b.switch_to_block(slow);
                    let sw = self.b.ins().iconst(types::I64, swap as i64);
                    let sv = self.call_helper(jit_ref_write::<H> as *const () as usize, &[self.ctx_val, rv, vv, sw], true).unwrap();
                    self.check_trap();
                    self.b.ins().jump(done, &[sv.into()]);

                    self.b.switch_to_block(done);
                    let res = self.b.block_params(done)[0];
                    self.set_var(x, res);
                }
                Op::Bi2 { x, bi, y, z, n, f } => {
                    let a0 = self.get_var(y);
                    let a1 = self.get_var(z);
                    let r = self.emit_bi2(bi, a0, a1, n as usize, f);
                    self.set_var(x, r);
                }
                Op::BiCase { x, bi, y, z, f, t } => {
                    let a0 = self.get_var(y);
                    let a1 = self.get_var(z);
                    let n = bi.bool_args().expect("Boolean operation");
                    let v = self.emit_bi2(bi, a0, a1, n, f);
                    self.set_var(x, v);
                    let t0 = self.prog.tables[t as usize];
                    let t1 = self.prog.tables[t as usize + 1];
                    let b0 = if t0 == NONE { let b = self.b.create_block(); self.b.set_cold_block(b); b } else { self.op_blocks[&(t0 as usize)] };
                    let b1 = if t1 == NONE { let b = self.b.create_block(); self.b.set_cold_block(b); b } else { self.op_blocks[&(t1 as usize)] };
                    let cond = self.b.ins().icmp_imm(IntCC::NotEqual, v, 0);
                    self.b.ins().brif(cond, b1, &[], b0, &[]);
                    if t0 == NONE {
                        self.b.switch_to_block(b0);
                        self.trap_msg("no alternative for BiCase 0");
                    }
                    if t1 == NONE {
                        self.b.switch_to_block(b1);
                        self.trap_msg("no alternative for BiCase 1");
                    }
                    terminated = true;
                }
                Op::Bi { x, bi, a, n, f } => {
                    let slice = &self.prog.args[a as usize..(a + n) as usize];
                    let r = match bi {
                        Bi::StrGet { has_proof: true } if slice.len() >= 2 => {
                            let s = self.get_var(slice[0]);
                            let pos = self.get_var(slice[1]);
                            let is_sm = self.b.ins().band_imm(pos, 1);
                            let sm_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sm, 0);
                            let check_len = self.b.create_block();
                            let check_ascii = self.b.create_block();
                            let slow = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.append_block_param(done, types::I64);
                            self.b.set_cold_block(slow);
                            self.b.ins().brif(sm_cond, check_len, &[], slow, &[]);
                            self.b.switch_to_block(check_len);
                            let idx = self.b.ins().ushr_imm(pos, 1);
                            let sz = self.b.ins().load(types::I64, trusted_flags(), s, layout::STRING_SIZE as i32);
                            let len = self.b.ins().iadd_imm(sz, -1);
                            let in_b = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                            self.b.ins().brif(in_b, check_ascii, &[], slow, &[]);
                            self.b.switch_to_block(check_ascii);
                            let ptr = self.b.ins().iadd(s, idx);
                            let byte = self.b.ins().uload8(types::I64, trusted_flags(), ptr, layout::STRING_DATA as i32);
                            let ascii = self.b.ins().icmp_imm(IntCC::UnsignedLessThan, byte, 128);
                            self.b.ins().brif(ascii, done, &[byte.into()], slow, &[]);
                            self.b.switch_to_block(slow);
                            let sv = self.emit_call_fid(f, slice);
                            self.b.ins().jump(done, &[sv.into()]);
                            self.b.switch_to_block(done);
                            self.b.block_params(done)[0]
                        }
                        Bi::StrNext { has_proof: true } if slice.len() >= 2 => {
                            let s = self.get_var(slice[0]);
                            let pos = self.get_var(slice[1]);
                            let is_sm = self.b.ins().band_imm(pos, 1);
                            let sm_cond = self.b.ins().icmp_imm(IntCC::NotEqual, is_sm, 0);
                            let check_len = self.b.create_block();
                            let check_ascii = self.b.create_block();
                            let ok_blk = self.b.create_block();
                            let slow = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.append_block_param(done, types::I64);
                            self.b.set_cold_block(slow);
                            self.b.ins().brif(sm_cond, check_len, &[], slow, &[]);
                            self.b.switch_to_block(check_len);
                            let idx = self.b.ins().ushr_imm(pos, 1);
                            let sz = self.b.ins().load(types::I64, trusted_flags(), s, layout::STRING_SIZE as i32);
                            let len = self.b.ins().iadd_imm(sz, -1);
                            let in_b = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                            self.b.ins().brif(in_b, check_ascii, &[], slow, &[]);
                            self.b.switch_to_block(check_ascii);
                            let ptr = self.b.ins().iadd(s, idx);
                            let byte = self.b.ins().uload8(types::I64, trusted_flags(), ptr, layout::STRING_DATA as i32);
                            let ascii = self.b.ins().icmp_imm(IntCC::UnsignedLessThan, byte, 128);
                            self.b.ins().brif(ascii, ok_blk, &[], slow, &[]);
                            self.b.switch_to_block(ok_blk);
                            let next = self.b.ins().iadd_imm(pos, 2);
                            self.b.ins().jump(done, &[next.into()]);
                            self.b.switch_to_block(slow);
                            let sv = self.emit_call_fid(f, slice);
                            self.b.ins().jump(done, &[sv.into()]);
                            self.b.switch_to_block(done);
                            self.b.block_params(done)[0]
                        }
                        Bi::ByteGet { string: false, usize: true } if slice.len() >= 2 => {
                            let ba = self.get_var(slice[0]);
                            let idx = self.get_var(slice[1]);
                            let p = self.b.ins().iadd(ba, idx);
                            self.b.ins().uload8(types::I64, trusted_flags(), p, layout::ARRAY_DATA as i32)
                        }
                        Bi::ByteGet { string: false, usize: false } if slice.len() >= 2 => {
                            let ba = self.get_var(slice[0]);
                            let pos = self.get_var(slice[1]);
                            let is_sm = self.b.ins().band_imm(pos, 1);
                            let ok = self.b.ins().icmp_imm(IntCC::NotEqual, is_sm, 0);
                            let fast = self.b.create_block();
                            let slow = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.append_block_param(done, types::I64);
                            self.b.set_cold_block(slow);
                            self.b.ins().brif(ok, fast, &[], slow, &[]);
                            self.b.switch_to_block(fast);
                            let idx = self.b.ins().ushr_imm(pos, 1);
                            let p = self.b.ins().iadd(ba, idx);
                            let byte = self.b.ins().uload8(types::I64, trusted_flags(), p, layout::ARRAY_DATA as i32);
                            self.b.ins().jump(done, &[byte.into()]);
                            self.b.switch_to_block(slow);
                            let sv = self.emit_call_fid(f, slice);
                            self.b.ins().jump(done, &[sv.into()]);
                            self.b.switch_to_block(done);
                            self.b.block_params(done)[0]
                        }
                        Bi::GetD { owned } if slice.len() >= 4 => {
                            let arr = self.get_var(slice[2]);
                            let idx_raw = self.get_var(slice[3]);
                            let is_sm = self.b.ins().band_imm(idx_raw, 1);
                            let ok = self.b.ins().icmp_imm(IntCC::NotEqual, is_sm, 0);
                            let chk = self.b.create_block();
                            let fast = self.b.create_block();
                            let slow = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.append_block_param(done, types::I64);
                            self.b.set_cold_block(slow);
                            self.b.ins().brif(ok, chk, &[], slow, &[]);
                            self.b.switch_to_block(chk);
                            let idx = self.b.ins().ushr_imm(idx_raw, 1);
                            let sz = self.b.ins().load(types::I64, trusted_flags(), arr, layout::ARRAY_SIZE as i32);
                            let in_b = self.b.ins().icmp(IntCC::UnsignedLessThan, idx, sz);
                            self.b.ins().brif(in_b, fast, &[], slow, &[]);
                            self.b.switch_to_block(fast);
                            let off = self.b.ins().ishl_imm(idx, 3);
                            let p = self.b.ins().iadd(arr, off);
                            let v = self.b.ins().load(types::I64, trusted_flags(), p, layout::ARRAY_DATA as i32);
                            if owned {
                                self.emit_inc(v, 1);
                            }
                            self.b.ins().jump(done, &[v.into()]);
                            self.b.switch_to_block(slow);
                            let sv = self.emit_call_fid(f, slice);
                            self.b.ins().jump(done, &[sv.into()]);
                            self.b.switch_to_block(done);
                            self.b.block_params(done)[0]
                        }
                        _ => self.emit_call_fid(f, slice),
                    };
                    self.set_var(x, r);
                }
            }
        }
        if !terminated {
            self.trap_msg("fell off end of JIT function");
        }
        self.b.switch_to_block(self.trap_ret_blk);
        let zero_ret = self.b.ins().iconst(types::I64, 0);
        self.b.ins().return_(&[zero_ret]);
        self.b.seal_all_blocks();
        self.b.finalize(self.frontend_config);
    }
}

#[cfg(test)]
mod bench_tests {
    use super::*;
    use crate::interp::{Host, Rt};
    use crate::ir::{Arg, Block, Code, CtorInfo, Expr, Instr, Lit, Param, Term, Ty};
    use crate::prog::{Bi, Prog, flatten};
    use crate::view::Str;
    use crate::views::Name;
    use std::hint::black_box;

    struct DummyHost;
    impl Host for DummyHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_rt: &mut Rt<Self>, _o: Ref<'_>) -> crate::interp::R<usize> { unreachable!() }
        fn ext_proj<'a>(_rt: &mut Rt<Self>, _o: Ref<'a>, _i: usize) -> crate::interp::R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_rt: &mut Rt<Self>, _o: Ref<'_>, _n: usize, _off: usize) -> crate::interp::R<u64> { unreachable!() }
    }

    fn bench_fn(rt: &mut Rt<DummyHost>, fid: u32, code: &'static Prog, args: &[u64], iters: usize) -> (u64, u64, u64, u64, u64, u64, f64, f64) {
        let fd = open_instr_fd();
        // 1. Interpreter
        let t0 = Instant::now();
        let i0 = read_instr(fd);
        let mut acc_interp = 0u64;
        for _ in 0..iters {
            acc_interp ^= rt.enter_for_bench(fid, code, args).unwrap();
        }
        let interp_ins = read_instr(fd).saturating_sub(i0);
        let interp_ns = t0.elapsed().as_nanos() as u64;

        // 2. Cranelift opt=none
        let mut jit_none = Jit::new_for_bench("none");
        let tc0 = Instant::now();
        let ic0 = read_instr(fd);
        let jf_none = jit_none.compile::<DummyHost>(
            fid, "bench", code,
            |g| if g == fid { CalleeInfo::SelfCall } else { CalleeInfo::Other },
            |_| None, |_| None,
        ).expect("jit none compile");
        let none_comp_ins = read_instr(fd).saturating_sub(ic0);
        let none_comp_us = tc0.elapsed().as_nanos() as f64 / 1e3;

        let t1 = Instant::now();
        let i1 = read_instr(fd);
        let mut acc_none = 0u64;
        for _ in 0..iters {
            acc_none ^= rt.call_jit(jf_none, args).unwrap();
        }
        let none_ins = read_instr(fd).saturating_sub(i1);
        let none_ns = t1.elapsed().as_nanos() as u64;
        assert_eq!(acc_interp, acc_none, "opt=none result mismatch");

        // 3. Cranelift opt=speed
        let mut jit_speed = Jit::new_for_bench("speed");
        let tc1 = Instant::now();
        let ic1 = read_instr(fd);
        let jf_speed = jit_speed.compile::<DummyHost>(
            fid, "bench", code,
            |g| if g == fid { CalleeInfo::SelfCall } else { CalleeInfo::Other },
            |_| None, |_| None,
        ).expect("jit speed compile");
        let speed_comp_ins = read_instr(fd).saturating_sub(ic1);
        let speed_comp_us = tc1.elapsed().as_nanos() as f64 / 1e3;

        let t2 = Instant::now();
        let i2 = read_instr(fd);
        let mut acc_speed = 0u64;
        for _ in 0..iters {
            acc_speed ^= rt.call_jit(jf_speed, args).unwrap();
        }
        let speed_ins = read_instr(fd).saturating_sub(i2);
        let speed_ns = t2.elapsed().as_nanos() as u64;
        assert_eq!(acc_interp, acc_speed, "opt=speed result mismatch");

        let _ = (none_comp_ins, speed_comp_ins);
        (interp_ins, interp_ns, none_ins, none_ns, speed_ins, speed_ns, none_comp_us, speed_comp_us)
    }

    #[test]
    #[ignore]
    fn jit_microbench() {
        let fd = open_instr_fd();
        let mut rt = Rt::<DummyHost>::new(DummyHost);

        // --- Benchmark 1: ASCII string scan loop (Whitespace.parallelScanAux pattern) ---
        // loop(s, pos, acc): if StrAtEnd(s, pos) then ret acc else
        //   c = StrGet(s, pos); pos' = StrNext(s, pos); acc' = if c == ' ' then acc + 1 else acc; tail loop(s, pos', acc')
        let f_at_end = rt.fun_id_of(Obj::<Name>::of_str("String.Pos.Raw.atEnd").persist());
        let f_get = rt.fun_id_of(Obj::<Name>::of_str("String.Pos.Raw.get").persist());
        let f_next = rt.fun_id_of(Obj::<Name>::of_str("String.Pos.Raw.next").persist());
        let f_eq32 = rt.fun_id_of(Obj::<Name>::of_str("UInt32.decEq").persist());
        let f_add64 = rt.fun_id_of(Obj::<Name>::of_str("UInt64.add").persist());
        let f_scan = rt.fun_id_of(Obj::<Name>::of_str("Bench.scanWhitespace").persist());

        let scan_code = Code {
            params: vec![0, 1, 2],
            nvars: 10,
            jps: vec![],
            body: Block {
                instrs: vec![Instr::VDecl(3, Ty::U8, Expr::Fap(f_at_end, vec![Arg::Var(0), Arg::Var(1)]))],
                term: Box::new(Term::Case(
                    Obj::<Name>::anonymous_impl(), 3, Ty::U8,
                    vec![
                        (Some(1), true, Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) }),
                        (Some(0), true, Block {
                            instrs: vec![
                                Instr::VDecl(4, Ty::U32, Expr::Fap(f_get, vec![Arg::Var(0), Arg::Var(1)])),
                                Instr::VDecl(5, Ty::Object, Expr::Fap(f_next, vec![Arg::Var(0), Arg::Var(1)])),
                                Instr::VDecl(6, Ty::U32, Expr::Lit(Lit::number(32))),
                                Instr::VDecl(7, Ty::U8, Expr::Fap(f_eq32, vec![Arg::Var(4), Arg::Var(6)])),
                            ],
                            term: Box::new(Term::Case(
                                Obj::<Name>::anonymous_impl(), 7, Ty::U8,
                                vec![
                                    (Some(1), true, Block {
                                        instrs: vec![
                                            Instr::VDecl(8, Ty::U64, Expr::Lit(Lit::number(1))),
                                            Instr::VDecl(9, Ty::U64, Expr::Fap(f_add64, vec![Arg::Var(2), Arg::Var(8)])),
                                            Instr::VDecl(9, Ty::U64, Expr::Fap(f_scan, vec![Arg::Var(0), Arg::Var(5), Arg::Var(9)])),
                                        ],
                                        term: Box::new(Term::Ret(Arg::Var(9))),
                                    }),
                                    (Some(0), true, Block {
                                        instrs: vec![
                                            Instr::VDecl(9, Ty::U64, Expr::Fap(f_scan, vec![Arg::Var(0), Arg::Var(5), Arg::Var(2)])),
                                        ],
                                        term: Box::new(Term::Ret(Arg::Var(9))),
                                    }),
                                ],
                            )),
                        }),
                    ],
                )),
            },
        };
        let bi_map = |g: u32| -> Option<Bi> {
            if g == f_at_end { Some(Bi::StrAtEnd) }
            else if g == f_get { Some(Bi::StrGet { has_proof: false }) }
            else if g == f_next { Some(Bi::StrNext { has_proof: false }) }
            else if g == f_eq32 { Some(Bi::Eq(32)) }
            else if g == f_add64 { Some(Bi::Add(64)) }
            else { None }
        };
        let scan_prog: &'static Prog = Box::leak(Box::new(flatten(f_scan, scan_code, &bi_map)));

        let sample = "theorem foo (x y : Nat) : x + y = y + x := by simp [Nat.add_comm]\n".repeat(1500); // ~99 KB
        let s_obj = Obj::<Str>::string_of(&sample).persist();
        let scan_args = [s_obj.erase().addr() as u64, bx(0) as u64, 0u64];
        let iters = 50;
        let (ii, it, ni, nt, si, st, ncu, scu) = bench_fn(&mut rt, f_scan, scan_prog, &scan_args, iters);

        // Hand-written Rust baseline
        let tr0 = Instant::now();
        let ir0 = read_instr(fd);
        let mut r_acc = 0u64;
        for _ in 0..iters {
            let mut cnt = 0u64;
            for &b in black_box(s_obj.bytes()) {
                if b == b' ' { cnt += 1; }
            }
            r_acc ^= black_box(cnt);
        }
        let rust_ins = read_instr(fd).saturating_sub(ir0);
        let rust_ns = tr0.elapsed().as_nanos() as u64;
        let _ = r_acc;

        eprintln!("\n=== Microbench 1: ASCII String Scan (99 KB x {iters} iters, {} Prog ops) ===", scan_prog.ops.len());
        eprintln!("  Interpreter:     {:8.2}M instrs | {:6.2} ms (1.00x)", ii as f64 / 1e6, it as f64 / 1e6);
        eprintln!("  Cranelift none:  {:8.2}M instrs | {:6.2} ms ({:.2}x ins, {:.2}x wall) [compile: {:.0} us]",
            ni as f64 / 1e6, nt as f64 / 1e6, ii as f64 / ni.max(1) as f64, it as f64 / nt.max(1) as f64, ncu);
        eprintln!("  Cranelift speed: {:8.2}M instrs | {:6.2} ms ({:.2}x ins, {:.2}x wall) [compile: {:.0} us]",
            si as f64 / 1e6, st as f64 / 1e6, ii as f64 / si.max(1) as f64, it as f64 / st.max(1) as f64, scu);
        eprintln!("  Hand-written Rs: {:8.2}M instrs | {:6.2} ms ({:.2}x ins, {:.2}x wall)",
            rust_ins as f64 / 1e6, rust_ns as f64 / 1e6, ii as f64 / rust_ins.max(1) as f64, it as f64 / rust_ns.max(1) as f64);

        // --- Benchmark 2: Recursive Expr walk with hasFVar flag (Aesop.hasUnknownFVar pattern) ---
        // Build balanced binary Expr.app tree of depth 14 (32,767 nodes) with hasFVar bit (bit 40) set on all apps, leaves = bvar(0) (tag 0)
        fn mk_tree(depth: u32) -> Obj {
            if depth == 0 {
                let mut o = Obj::ctor(0, [Obj::scalar(0)], 8); // Expr.bvar 0
                o.set_scalar_field(1, 0, 1u64 << 40);
                o
            } else {
                let l = mk_tree(depth - 1);
                let r = mk_tree(depth - 1);
                let mut o = Obj::ctor(5, [l, r], 8); // Expr.app
                o.set_scalar_field(2, 0, 1u64 << 40);
                o
            }
        }
        let tree = mk_tree(14).persist();
        let f_has_fvar = rt.fun_id_of(Obj::<Name>::of_str("Bench.exprHasFVar").persist());
        let f_visit = rt.fun_id_of(Obj::<Name>::of_str("Bench.hasUnknownFVar").persist());

        // visit(e): if !hasFVar(e) return 0; case e of app(fn, arg) => if visit(fn) == 1 then 1 else tail visit(arg) | default => 0
        let visit_code = Code {
            params: vec![0],
            nvars: 6,
            jps: vec![],
            body: Block {
                instrs: vec![Instr::VDecl(1, Ty::U8, Expr::Fap(f_has_fvar, vec![Arg::Var(0)]))],
                term: Box::new(Term::Case(
                    Obj::<Name>::anonymous_impl(), 1, Ty::U8,
                    vec![
                        (Some(0), true, Block {
                            instrs: vec![Instr::VDecl(2, Ty::U8, Expr::Lit(Lit::number(0)))],
                            term: Box::new(Term::Ret(Arg::Var(2))),
                        }),
                        (Some(1), true, Block {
                            instrs: vec![],
                            term: Box::new(Term::Case(
                                Obj::<Name>::anonymous_impl(), 0, Ty::Object,
                                vec![
                                    (Some(5), false, Block {
                                        instrs: vec![
                                            Instr::VDecl(3, Ty::Object, Expr::Proj(0, 0)),
                                            Instr::VDecl(4, Ty::Object, Expr::Proj(1, 0)),
                                            Instr::VDecl(5, Ty::U8, Expr::Fap(f_visit, vec![Arg::Var(3)])),
                                        ],
                                        term: Box::new(Term::Case(
                                            Obj::<Name>::anonymous_impl(), 5, Ty::U8,
                                            vec![
                                                (Some(1), true, Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(5))) }),
                                                (Some(0), true, Block {
                                                    instrs: vec![Instr::VDecl(5, Ty::U8, Expr::Fap(f_visit, vec![Arg::Var(4)]))],
                                                    term: Box::new(Term::Ret(Arg::Var(5))),
                                                }),
                                            ],
                                        )),
                                    }),
                                    (None, false, Block {
                                        instrs: vec![Instr::VDecl(2, Ty::U8, Expr::Lit(Lit::number(0)))],
                                        term: Box::new(Term::Ret(Arg::Var(2))),
                                    }),
                                ],
                            )),
                        }),
                    ],
                )),
            },
        };
        let bi_visit = |g: u32| -> Option<Bi> {
            if g == f_has_fvar { Some(Bi::ExprHas { shift: 40, width: 1 }) } else { None }
        };
        let visit_prog: &'static Prog = Box::leak(Box::new(flatten(f_visit, visit_code, &bi_visit)));
        let visit_args = [tree.addr() as u64];
        let v_iters = 200;
        let (ii, it, ni, nt, si, st, ncu, scu) = bench_fn(&mut rt, f_visit, visit_prog, &visit_args, v_iters);

        fn rust_visit(e: Ref<'_>) -> u64 {
            let data = e.scalar_field::<u64>(e.num_objs(), 0);
            if (data >> 40) & 1 == 0 { return 0; }
            if e.obj_tag() == 5 {
                if rust_visit(e.field(0)) != 0 { return 1; }
                return rust_visit(e.field(1));
            }
            0
        }
        let tr0 = Instant::now();
        let ir0 = read_instr(fd);
        let mut r_acc = 0u64;
        for _ in 0..v_iters {
            r_acc ^= black_box(rust_visit(black_box(tree)));
        }
        let rust_ins = read_instr(fd).saturating_sub(ir0);
        let rust_ns = tr0.elapsed().as_nanos() as u64;
        let _ = r_acc;

        eprintln!("\n=== Microbench 2: Recursive Expr Walk (32,767 nodes x {v_iters} iters, {} Prog ops) ===", visit_prog.ops.len());
        eprintln!("  Interpreter:     {:8.2}M instrs | {:6.2} ms (1.00x)", ii as f64 / 1e6, it as f64 / 1e6);
        eprintln!("  Cranelift none:  {:8.2}M instrs | {:6.2} ms ({:.2}x ins, {:.2}x wall) [compile: {:.0} us]",
            ni as f64 / 1e6, nt as f64 / 1e6, ii as f64 / ni.max(1) as f64, it as f64 / nt.max(1) as f64, ncu);
        eprintln!("  Cranelift speed: {:8.2}M instrs | {:6.2} ms ({:.2}x ins, {:.2}x wall) [compile: {:.0} us]",
            si as f64 / 1e6, st as f64 / 1e6, ii as f64 / si.max(1) as f64, it as f64 / st.max(1) as f64, scu);
        eprintln!("  Hand-written Rs: {:8.2}M instrs | {:6.2} ms ({:.2}x ins, {:.2}x wall)",
            rust_ins as f64 / 1e6, rust_ns as f64 / 1e6, ii as f64 / rust_ins.max(1) as f64, it as f64 / rust_ns.max(1) as f64);
    }
}
