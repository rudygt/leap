//! In-process Cranelift JIT prototype for hot interpreted Lean IR (`Prog`).
//!
//! Compiles a single flattened [`Prog`] into native x86-64 machine code using the existing
//! [`NativeCtx`] / [`NativeFn`] calling convention (`extern "C" fn(*mut NativeCtx, *const u64) -> u64`),
//! counting allocations and heartbeats identically to the interpreter.
#![allow(unsafe_code)]

use crate::interp::{Host, Rt};
use crate::layout;
use crate::native::abi::{NativeCtx, NativeFn};
use crate::obj::{EXTERNAL, SMALL_BYTES};
use crate::prog::{Bi, NONE, Op, Prog, Sc};
use cranelift_codegen::ir::{
    AbiParam, Block, InstBuilder, MemFlagsData, Signature, StackSlotData, StackSlotKind, Value,
    condcodes::IntCC, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module};
use rustc_hash::{FxHashMap, FxHashSet};
use std::mem::offset_of;
use std::time::Instant;

/// Host-specific `extern "C"` callback pointers embedded in JIT code.
#[derive(Clone, Copy)]
pub(crate) struct JitHelpers {
    pub constant: usize,
    pub pap: usize,
    pub inc_mt: usize,
    pub inc: usize,
    pub dec: usize,
    pub dec_slow: usize,
    pub proj: usize,
    pub call_table: usize,
    pub reset: usize,
    pub reuse: usize,
    pub box_large: usize,
    pub trap_case: usize,
    pub trap_unreach: usize,
}

/// What the compiler knows about callee `g` at JIT compile time.
#[derive(Clone, Copy)]
pub(crate) enum CalleeInfo {
    /// Already JIT-compiled to `extern "C" fn(*mut NativeCtx, *const u64) -> u64`.
    JitDirect(usize),
    /// Already compiled toolchain LLVM `NativeFn`: call `(adapter)(ctx, direct, args_buf)` directly.
    NativeDirect(usize, usize),
    /// Already computed persistent constant value.
    Const(u64),
    /// Already computed shared constant value (needs `inc 1`).
    ConstShared(u64),
    /// General call (checks live `jit_table[f]` first, else `ctx->call(ctx, g, args, n)`).
    Slow,
}

const JIT_TABLE_LEN: usize = 1 << 20;

/// A runtime's dispatch table: zero pages reserved for the process lifetime, which take memory only where an entry is
/// written (a zeroing allocation would write all of it in every runtime of every process).
fn dispatch_table() -> &'static mut [usize] {
    let bytes = JIT_TABLE_LEN * std::mem::size_of::<usize>();
    // SAFETY: a fresh private anonymous mapping, zero-filled, checked against `MAP_FAILED`; never unmapped.
    unsafe {
        let p = libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0);
        assert!(p != libc::MAP_FAILED, "reserving the JIT's dispatch table");
        // With transparent huge pages always on, one entry would fault in a whole 2 MiB page around it.
        libc::madvise(p, bytes, libc::MADV_NOHUGEPAGE);
        std::slice::from_raw_parts_mut(p as *mut usize, JIT_TABLE_LEN)
    }
}

pub(crate) struct Jit {
    module: JITModule,
    ctx: cranelift_codegen::Context,
    fb_ctx: FunctionBuilderContext,
    helpers: JitHelpers,
    pub(crate) threshold: u32,
    pub(crate) filter: Option<String>,
    opt_level: String,
    compact: u8,
    stats: bool,
    /// Per-function call counter (`u32::MAX` once compiled or skipped).
    counts: Vec<u32>,
    /// Direct pointers of JIT-compiled functions, keyed by `fid`.
    pub(crate) compiled: FxHashMap<u32, usize>,
    /// Fixed-address live dispatch table indexed by `fid` (`0` = not JIT-compiled, else `direct` ptr).
    jit_table: &'static mut [usize],
    /// Diagnostics.
    compiled_count: usize,
    total_compile_ns: u64,
    total_code_bytes: usize,
    compile_times_us: Vec<(String, u64, usize)>,
    /// Compiling in a build's zygote (`LEAP_JIT=zygote`): its forked processes weigh the functions they run and never
    /// compile; the zygote sums their reports and compiles a function once, between forks, for the processes forked
    /// after ([`Rt::absorb_jit_hot`]).
    pub(crate) zygote: bool,
    /// Per declaration address, the operations this runtime ran in the function bound to it (zygote mode).
    weights: FxHashMap<usize, u64>,
    /// The zygote's sums of its processes' reports, by declaration address.
    hot: FxHashMap<usize, u64>,
    /// Compiled code of declarations of the build's modules, by declaration address: a process binds it when its own
    /// resolution adds that declaration ([`Rt::jit_bind`]), never by name.
    by_decl: FxHashMap<usize, (NativeFn, usize)>,
}

impl Jit {
    pub(crate) fn from_env<H: Host>() -> Option<Box<Self>> {
        let mode = std::env::var("LEAP_JIT").ok()?;
        let mode = mode.trim();
        if mode.is_empty() || mode == "0" || mode.eq_ignore_ascii_case("off") || mode.eq_ignore_ascii_case("false") {
            return None;
        }
        let zygote = mode == "zygote";
        let opt_level = match mode {
            "fast" => "fast",
            "none" => "none",
            "speed_and_size" => "speed_and_size",
            _ => "speed",
        }
        .to_string();
        let threshold = std::env::var("LEAP_JIT_THRESHOLD")
            .ok()
            .and_then(|s| s.parse::<u32>().ok())
            .unwrap_or(if zygote { 100_000 } else { 64 })
            .max(1);
        let filter = std::env::var("LEAP_JIT_FILTER").ok().filter(|s| !s.is_empty());
        let stats = std::env::var("LEAP_JIT_STATS").ok().is_some_and(|v| v != "0" && !v.is_empty());
        let compact = std::env::var("LEAP_JIT_COMPACT")
            .ok()
            .and_then(|s| s.parse::<u8>().ok())
            .unwrap_or(1);
        let mut jit = Self::new_with_compact::<H>(&opt_level, threshold, filter, stats, compact);
        jit.zygote = zygote;
        Some(jit)
    }

    pub(crate) fn new_with<H: Host>(opt_level: &str, threshold: u32, filter: Option<String>, stats: bool) -> Box<Self> {
        Self::new_with_compact::<H>(opt_level, threshold, filter, stats, 1)
    }

    pub(crate) fn new_with_compact<H: Host>(opt_level: &str, threshold: u32, filter: Option<String>, stats: bool, compact: u8) -> Box<Self> {
        let mut flag_builder = settings::builder();
        let cl_opt = if opt_level == "fast" { "none" } else { opt_level };
        flag_builder.set("opt_level", cl_opt).expect("cranelift opt_level");
        flag_builder.set("is_pic", "false").expect("cranelift is_pic");
        flag_builder.set("enable_verifier", "false").expect("cranelift enable_verifier");
        if opt_level == "fast" {
            flag_builder.set("regalloc_algorithm", "single_pass").expect("cranelift single_pass");
        }
        let isa_builder = cranelift_native::builder().expect("host ISA supported by Cranelift");
        let isa = isa_builder.finish(settings::Flags::new(flag_builder)).expect("build Cranelift ISA");
        let builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let module = JITModule::new(builder);
        let ctx = module.make_context();

        let helpers = JitHelpers {
            constant: crate::native::abi::jit_constant::<H> as *const () as usize,
            pap: crate::native::abi::jit_pap::<H> as *const () as usize,
            inc_mt: crate::native::abi::jit_inc_mt as *const () as usize,
            inc: crate::native::abi::jit_inc as *const () as usize,
            dec: crate::native::abi::jit_dec as *const () as usize,
            dec_slow: crate::native::abi::jit_dec_slow as *const () as usize,
            proj: crate::native::abi::jit_proj as *const () as usize,
            call_table: crate::native::abi::jit_call_table as *const () as usize,
            reset: crate::native::abi::jit_reset as *const () as usize,
            reuse: crate::native::abi::jit_reuse as *const () as usize,
            box_large: crate::native::abi::jit_box_large as *const () as usize,
            trap_case: crate::native::abi::jit_trap_case::<H> as *const () as usize,
            trap_unreach: crate::native::abi::jit_trap_unreach::<H> as *const () as usize,
        };

        Box::new(Jit {
            module,
            ctx,
            fb_ctx: FunctionBuilderContext::new(),
            helpers,
            threshold,
            filter,
            opt_level: opt_level.to_string(),
            compact,
            stats,
            counts: Vec::new(),
            compiled: FxHashMap::default(),
            jit_table: dispatch_table(),
            compiled_count: 0,
            total_compile_ns: 0,
            total_code_bytes: 0,
            compile_times_us: Vec::new(),
            zygote: false,
            weights: FxHashMap::default(),
            hot: FxHashMap::default(),
            by_decl: FxHashMap::default(),
        })
    }

    /// Weigh `ops` operations the interpreter ran in the function bound to the declaration at `decl` (zygote mode).
    #[inline(always)]
    pub(crate) fn weigh(&mut self, decl: usize, ops: u64) {
        *self.weights.entry(decl).or_insert(0) += ops;
    }

    /// Increment call count for `f`; returns `true` on the exact call that crosses `threshold`.
    #[inline(always)]
    pub(crate) fn tick(&mut self, f: u32) -> bool {
        let idx = f as usize;
        if idx >= self.counts.len() {
            self.counts.resize(idx + 1, 0);
        }
        let c = &mut self.counts[idx];
        if *c == u32::MAX {
            return false;
        }
        *c += 1;
        if *c >= self.threshold {
            *c = u32::MAX;
            return true;
        }
        false
    }

    /// Mark `f` as never to be JIT-compiled (e.g. filtered out).
    #[inline(always)]
    pub(crate) fn skip(&mut self, f: u32) {
        let idx = f as usize;
        if idx >= self.counts.len() {
            self.counts.resize(idx + 1, 0);
        }
        self.counts[idx] = u32::MAX;
    }

    /// Compile `prog` for function `fid` (`name`) into native code and return its [`NativeFn`].
    pub(crate) fn compile_prog(
        &mut self,
        fid: u32,
        name: &str,
        prog: &Prog,
        callee_info: impl Fn(u32) -> CalleeInfo,
    ) -> Result<NativeFn, String> {
        let t0 = Instant::now();
        self.module.clear_context(&mut self.ctx);

        let call_conv = self.module.isa().default_call_conv();
        self.ctx.func.signature.call_conv = call_conv;
        self.ctx.func.signature.params.push(AbiParam::new(types::I64)); // ctx: *mut NativeCtx
        self.ctx.func.signature.params.push(AbiParam::new(types::I64)); // args: *const u64
        self.ctx.func.signature.returns.push(AbiParam::new(types::I64));

        // Max argument count needed in the scratch stack buffer for outgoing calls.
        let mut max_call_args: usize = 5;
        for op in &prog.ops {
            let n = match *op {
                Op::Fap { n, .. } | Op::Tail { n, .. } | Op::Pap { n, .. }
                | Op::Ap { n, .. } | Op::TailAp { n, .. } | Op::Bi { n, .. }
                | Op::RefRead { n, .. } => n as usize,
                Op::Reuse { size, .. } => size as usize,
                Op::RefWrite { .. } => 5,
                Op::ArrayGet { .. } => 4,
                _ => 0,
            };
            if n > max_call_args {
                max_call_args = n;
            }
        }

        let helpers = self.helpers;
        let jit_table_ptr = self.jit_table.as_ptr() as usize;
        let target_cfg = self.module.target_config();
        {
            let mut fb = FunctionBuilder::new(&mut self.ctx.func, &mut self.fb_ctx);
            let mut lc = LowerCtx::new(&mut fb, call_conv, fid, prog, helpers, jit_table_ptr, self.compact, max_call_args, &callee_info);
            lc.lower();
            fb.finalize(target_cfg);
        }

        // Per compiled body: one function can have several (the zygote's of several modules' declarations of a name).
        let sym = format!("__leap_jit_{fid}_{}", self.compiled_count);
        let func_id = self
            .module
            .declare_function(&sym, Linkage::Local, &self.ctx.func.signature)
            .map_err(|e| format!("declare {name}: {e}"))?;
        self.module
            .define_function(func_id, &mut self.ctx)
            .map_err(|e| format!("define {name}: {e:?}"))?;
        let code_bytes = self
            .ctx
            .compiled_code()
            .map(|c| c.code_buffer().len())
            .unwrap_or(0);
        self.module.clear_context(&mut self.ctx);
        self.module
            .finalize_definitions()
            .map_err(|e| format!("finalize {name}: {e}"))?;
        let ptr = self.module.get_finalized_function(func_id);

        let dt_ns = t0.elapsed().as_nanos() as u64;
        self.compiled.insert(fid, ptr as usize);
        if (fid as usize) < self.jit_table.len() {
            self.jit_table[fid as usize] = ptr as usize;
        }
        self.compiled_count += 1;
        self.total_compile_ns += dt_ns;
        self.total_code_bytes += code_bytes;
        if self.stats {
            self.compile_times_us.push((name.to_string(), dt_ns / 1000, code_bytes));
        }

        Ok(NativeFn::from_jit(ptr as *const ()))
    }
}

impl Jit {
    pub(crate) fn report(&self) {
        if self.stats && self.compiled_count > 0 {
            let total_ms = self.total_compile_ns as f64 / 1e6;
            let avg_us = (self.total_compile_ns as f64 / self.compiled_count as f64) / 1e3;
            eprintln!(
                "[jit] opt={} compact={} threshold={} compiled={} total_compile={:.2}ms avg={:.1}us code_bytes={}",
                self.opt_level, self.compact, self.threshold, self.compiled_count, total_ms, avg_us, self.total_code_bytes
            );
            let mut top = self.compile_times_us.clone();
            top.sort_by(|a, b| b.1.cmp(&a.1));
            for (name, us, bytes) in top.iter().take(15) {
                eprintln!("[jit]   {:6}us {:6}B  {}", us, bytes, name);
            }
        }
    }
}

impl Drop for Jit {
    fn drop(&mut self) {
        // A runtime of another thread ends: what it weighed is the process's.
        if !self.weights.is_empty() {
            let mut all = PROCESS_WEIGHTS.lock().unwrap_or_else(|e| e.into_inner());
            let all = all.get_or_insert_with(Default::default);
            for (&d, &w) in &self.weights { *all.entry(d).or_insert(0) += w; }
        }
        self.report();
    }
}

/// What the process's runtimes that ended weighed, by declaration address (zygote mode).
static PROCESS_WEIGHTS: std::sync::Mutex<Option<FxHashMap<usize, u64>>> = std::sync::Mutex::new(None);

/// Cached Cranelift call signatures for helper callbacks.
struct Sigs {
    /// `(ctx, fid, args_ptr, n) -> u64` (`ctx->call`, `jit_pap`)
    call5: cranelift_codegen::ir::SigRef,
    call4: cranelift_codegen::ir::SigRef,
    /// `(ctx, args_ptr) -> u64` (direct JIT callee)
    jit2: cranelift_codegen::ir::SigRef,
    /// `(ctx, fid) -> u64` (`jit_constant`, `ctx->ext_tag`)
    ctx_u64_ret: cranelift_codegen::ir::SigRef,
    /// `(ctx, a, b) -> u64` (`ctx->ext_proj`)
    call3: cranelift_codegen::ir::SigRef,
    /// `(a, b, c) -> u64` (`ctx->alloc_ctor`)
    u64_3_ret: cranelift_codegen::ir::SigRef,
    /// `(a) -> void` (`ctx->free`, `ctx->free_cell`)
    u64_1_void: cranelift_codegen::ir::SigRef,
    /// `(a, b) -> void` (`jit_inc_mt`, `jit_trap_unreach`)
    u64_2_void: cranelift_codegen::ir::SigRef,
    /// `(a, b, c) -> void` (`jit_trap_case`)
    u64_3_void: cranelift_codegen::ir::SigRef,
    /// `(a, b) -> u64` (`jit_reset`, `jit_box_large`, `ctx->name_eq`, `ctx->name_cmp`)
    u64_2_ret: cranelift_codegen::ir::SigRef,
    /// `(a, b, c, d, e, f) -> u64` (`jit_reuse`)
    u64_6_ret: cranelift_codegen::ir::SigRef,
}

impl Sigs {
    fn new(fb: &mut FunctionBuilder<'_>, cc: CallConv) -> Self {
        let mut mk = |n_params: usize, ret: bool| {
            let mut s = Signature::new(cc);
            for _ in 0..n_params {
                s.params.push(AbiParam::new(types::I64));
            }
            if ret {
                s.returns.push(AbiParam::new(types::I64));
            }
            fb.import_signature(s)
        };
        Self {
            call5: mk(5, true),
            call4: mk(4, true),
            jit2: mk(2, true),
            ctx_u64_ret: mk(2, true),
            call3: mk(3, true),
            u64_3_ret: mk(3, true),
            u64_1_void: mk(1, false),
            u64_2_void: mk(2, false),
            u64_3_void: mk(3, false),
            u64_2_ret: mk(2, true),
            u64_6_ret: mk(6, true),
        }
    }
}

struct LowerCtx<'a, 'b, F: Fn(u32) -> CalleeInfo> {
    fb: &'a mut FunctionBuilder<'b>,
    fid: u32,
    prog: &'a Prog,
    helpers: JitHelpers,
    jit_table_ptr: usize,
    compact: u8,
    callee_info: &'a F,
    sigs: Sigs,
    ctx_val: Value,
    args_buf: Value,
    vars: Vec<Variable>,
    blocks: FxHashMap<u32, Block>,
    trap_block: Block,
    terminated: bool,
}

impl<'a, 'b, F: Fn(u32) -> CalleeInfo> LowerCtx<'a, 'b, F> {
    fn new(
        fb: &'a mut FunctionBuilder<'b>,
        cc: CallConv,
        fid: u32,
        prog: &'a Prog,
        helpers: JitHelpers,
        jit_table_ptr: usize,
        compact: u8,
        max_call_args: usize,
        callee_info: &'a F,
    ) -> Self {
        let sigs = Sigs::new(fb, cc);
        let entry = fb.create_block();
        fb.append_block_params_for_function_params(entry);
        fb.switch_to_block(entry);

        let ctx_val = fb.block_params(entry)[0];
        let args_ptr = fb.block_params(entry)[1];

        let slot = fb.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            (max_call_args * 8) as u32,
            3,
        ));
        let args_buf = fb.ins().stack_addr(types::I64, slot, 0);

        let total_vars = (prog.nvars as usize) + 2;
        let mut vars = Vec::with_capacity(total_vars);
        let zero = fb.ins().iconst(types::I64, 0);
        let bx0 = fb.ins().iconst(types::I64, 1);
        for i in 0..total_vars {
            let v = fb.declare_var(types::I64);
            if i < prog.np as usize {
                let a = fb.ins().load(types::I64, MemFlagsData::new(), args_ptr, (i * 8) as i32);
                fb.def_var(v, a);
            } else {
                fb.def_var(v, zero);
            }
            vars.push(v);
        }
        if prog.erased {
            // `Stack::frame` initializes `fp[prog.nvars - 1] = bx(0)` (the erased-argument slot).
            let last = prog.nvars as usize - 1;
            fb.def_var(vars[last], bx0);
        }

        // Collect all basic block leaders.
        let mut leaders = FxHashSet::default();
        leaders.insert(0u32);
        let n_ops = prog.ops.len() as u32;
        for (idx, op) in prog.ops.iter().enumerate() {
            let next = idx as u32 + 1;
            let mut mark = |t: u32| {
                if t != NONE && t < n_ops {
                    leaders.insert(t);
                }
            };
            match *op {
                Op::Jump { to } | Op::MoveJump { to, .. } | Op::Jmp { to, .. } => {
                    mark(to);
                    mark(next);
                }
                Op::Case { t, len, .. } | Op::CaseU { t, len, .. } => {
                    for k in 0..=len {
                        mark(prog.tables[(t + k) as usize]);
                    }
                    mark(next);
                }
                Op::SharedCase { t, .. } | Op::BiCase { t, .. } => {
                    mark(prog.tables[t as usize]);
                    mark(prog.tables[(t + 1) as usize]);
                    mark(next);
                }
                Op::Ret { .. } | Op::ValRet { .. } | Op::CtorRet { .. }
                | Op::TailSelf { .. } | Op::Tail { .. } | Op::TailAp { .. }
                | Op::Unreachable => {
                    mark(next);
                }
                _ => {}
            }
        }

        let mut blocks = FxHashMap::default();
        for &l in &leaders {
            blocks.insert(l, fb.create_block());
        }
        let trap_block = fb.create_block();

        let b0 = blocks[&0];
        fb.ins().jump(b0, &[]);
        fb.seal_block(entry);

        Self {
            fb,
            fid,
            prog,
            helpers,
            jit_table_ptr,
            compact,
            callee_info,
            sigs,
            ctx_val,
            args_buf,
            vars,
            blocks,
            trap_block,
            terminated: true,
        }
    }

    #[inline(always)]
    fn use_v(&mut self, v: u32) -> Value {
        self.fb.use_var(self.vars[v as usize])
    }

    #[inline(always)]
    fn def_v(&mut self, v: u32, val: Value) {
        self.fb.def_var(self.vars[v as usize], val);
    }

    fn lower(&mut self) {
        for idx in 0..self.prog.ops.len() {
            let idx_u32 = idx as u32;
            if let Some(&blk) = self.blocks.get(&idx_u32) {
                if !self.terminated {
                    self.fb.ins().jump(blk, &[]);
                }
                self.fb.switch_to_block(blk);
                self.terminated = false;
            }
            if self.terminated {
                continue;
            }
            let op = self.prog.ops[idx];
            self.lower_op(op);
        }
        if !self.terminated {
            let z = self.fb.ins().iconst(types::I64, 0);
            self.fb.ins().return_(&[z]);
        }

        // Shared trap exit block: returns 0 (`ctx->trapped` is already set).
        self.fb.switch_to_block(self.trap_block);
        let zero = self.fb.ins().iconst(types::I64, 0);
        self.fb.ins().return_(&[zero]);

        self.fb.seal_all_blocks();
    }

    /// Check `ctx->trapped != 0` after any potentially trapping call; jump to `trap_block` if set.
    fn check_trap(&mut self) {
        let off = offset_of!(NativeCtx, trapped) as i32;
        let trapped = self.fb.ins().load(types::I64, MemFlagsData::new(), self.ctx_val, off);
        let cont = self.fb.create_block();
        self.fb.ins().brif(trapped, self.trap_block, &[], cont, &[]);
        self.fb.switch_to_block(cont);
    }

    /// Emit `inc(v, n)`.
    fn emit_inc(&mut self, v: Value, n: u32) {
        if n == 0 {
            return;
        }
        if self.compact >= 2 {
            let helper = self.fb.ins().iconst(types::I64, self.helpers.inc as i64);
            let n64 = self.fb.ins().iconst(types::I64, n as i64);
            self.fb.ins().call_indirect(self.sigs.u64_2_void, helper, &[v, n64]);
            return;
        }
        let one = self.fb.ins().iconst(types::I64, 1);
        let is_scalar = self.fb.ins().band(v, one);
        let heap_blk = self.fb.create_block();
        let st_blk = self.fb.create_block();
        let done_blk = self.fb.create_block();
        if self.compact == 1 {
            let slow_blk = self.fb.create_block();
            self.fb.ins().brif(is_scalar, done_blk, &[], heap_blk, &[]);
            self.fb.switch_to_block(heap_blk);
            let rc = self.fb.ins().load(types::I32, MemFlagsData::new(), v, layout::RC as i32);
            let z32 = self.fb.ins().iconst(types::I32, 0);
            let is_st = self.fb.ins().icmp(IntCC::SignedGreaterThan, rc, z32);
            self.fb.ins().brif(is_st, st_blk, &[], slow_blk, &[]);

            self.fb.switch_to_block(st_blk);
            let n32 = self.fb.ins().iconst(types::I32, n as i64);
            let new_rc = self.fb.ins().iadd(rc, n32);
            self.fb.ins().store(MemFlagsData::new(), new_rc, v, layout::RC as i32);
            self.fb.ins().jump(done_blk, &[]);

            self.fb.switch_to_block(slow_blk);
            let helper = self.fb.ins().iconst(types::I64, self.helpers.inc_mt as i64);
            let n64 = self.fb.ins().iconst(types::I64, n as i64);
            self.fb.ins().call_indirect(self.sigs.u64_2_void, helper, &[v, n64]);
            self.fb.ins().jump(done_blk, &[]);

            self.fb.switch_to_block(done_blk);
            return;
        }
        let mt_check_blk = self.fb.create_block();
        let mt_blk = self.fb.create_block();

        self.fb.ins().brif(is_scalar, done_blk, &[], heap_blk, &[]);
        self.fb.switch_to_block(heap_blk);
        let rc = self.fb.ins().load(types::I32, MemFlagsData::new(), v, layout::RC as i32);
        let z32 = self.fb.ins().iconst(types::I32, 0);
        let is_st = self.fb.ins().icmp(IntCC::SignedGreaterThan, rc, z32);
        self.fb.ins().brif(is_st, st_blk, &[], mt_check_blk, &[]);

        self.fb.switch_to_block(st_blk);
        let n32 = self.fb.ins().iconst(types::I32, n as i64);
        let new_rc = self.fb.ins().iadd(rc, n32);
        self.fb.ins().store(MemFlagsData::new(), new_rc, v, layout::RC as i32);
        self.fb.ins().jump(done_blk, &[]);

        self.fb.switch_to_block(mt_check_blk);
        let is_mt = self.fb.ins().icmp(IntCC::SignedLessThan, rc, z32);
        self.fb.ins().brif(is_mt, mt_blk, &[], done_blk, &[]);

        self.fb.switch_to_block(mt_blk);
        let helper = self.fb.ins().iconst(types::I64, self.helpers.inc_mt as i64);
        let n64 = self.fb.ins().iconst(types::I64, n as i64);
        self.fb.ins().call_indirect(self.sigs.u64_2_void, helper, &[v, n64]);
        self.fb.ins().jump(done_blk, &[]);

        self.fb.switch_to_block(done_blk);
    }

    /// Emit `dec(v)`.
    fn emit_dec(&mut self, v: Value) {
        if self.compact >= 2 {
            let helper = self.fb.ins().iconst(types::I64, self.helpers.dec as i64);
            self.fb.ins().call_indirect(self.sigs.u64_2_void, helper, &[self.ctx_val, v]);
            return;
        }
        let one = self.fb.ins().iconst(types::I64, 1);
        let is_scalar = self.fb.ins().band(v, one);
        let heap_blk = self.fb.create_block();
        let st_dec_blk = self.fb.create_block();
        let done_blk = self.fb.create_block();
        if self.compact == 1 {
            let slow_blk = self.fb.create_block();
            self.fb.ins().brif(is_scalar, done_blk, &[], heap_blk, &[]);
            self.fb.switch_to_block(heap_blk);
            let rc = self.fb.ins().load(types::I32, MemFlagsData::new(), v, layout::RC as i32);
            let one32 = self.fb.ins().iconst(types::I32, 1);
            let gt_one = self.fb.ins().icmp(IntCC::SignedGreaterThan, rc, one32);
            self.fb.ins().brif(gt_one, st_dec_blk, &[], slow_blk, &[]);

            self.fb.switch_to_block(st_dec_blk);
            let new_rc = self.fb.ins().isub(rc, one32);
            self.fb.ins().store(MemFlagsData::new(), new_rc, v, layout::RC as i32);
            self.fb.ins().jump(done_blk, &[]);

            self.fb.switch_to_block(slow_blk);
            let helper = self.fb.ins().iconst(types::I64, self.helpers.dec_slow as i64);
            self.fb.ins().call_indirect(self.sigs.u64_2_void, helper, &[self.ctx_val, v]);
            self.fb.ins().jump(done_blk, &[]);

            self.fb.switch_to_block(done_blk);
            return;
        }
        let slow_check_blk = self.fb.create_block();
        let free_blk = self.fb.create_block();

        self.fb.ins().brif(is_scalar, done_blk, &[], heap_blk, &[]);
        self.fb.switch_to_block(heap_blk);
        let rc = self.fb.ins().load(types::I32, MemFlagsData::new(), v, layout::RC as i32);
        let one32 = self.fb.ins().iconst(types::I32, 1);
        let gt_one = self.fb.ins().icmp(IntCC::SignedGreaterThan, rc, one32);
        self.fb.ins().brif(gt_one, st_dec_blk, &[], slow_check_blk, &[]);

        self.fb.switch_to_block(st_dec_blk);
        let new_rc = self.fb.ins().isub(rc, one32);
        self.fb.ins().store(MemFlagsData::new(), new_rc, v, layout::RC as i32);
        self.fb.ins().jump(done_blk, &[]);

        self.fb.switch_to_block(slow_check_blk);
        let z32 = self.fb.ins().iconst(types::I32, 0);
        let non_zero = self.fb.ins().icmp(IntCC::NotEqual, rc, z32);
        self.fb.ins().brif(non_zero, free_blk, &[], done_blk, &[]);

        self.fb.switch_to_block(free_blk);
        let free_fn = self.fb.ins().load(
            types::I64,
            MemFlagsData::new(),
            self.ctx_val,
            offset_of!(NativeCtx, free) as i32,
        );
        self.fb.ins().call_indirect(self.sigs.u64_1_void, free_fn, &[v]);
        self.fb.ins().jump(done_blk, &[]);

        self.fb.switch_to_block(done_blk);
    }

    /// Emit constructor allocation with small-object freelist pop + heartbeat increment,
    /// falling back to `ctx->alloc_ctor(cidx, size, scalar)`.
    fn emit_alloc_ctor(&mut self, cidx: u32, size: u32, scalar: u32) -> Value {
        let total = 8 + 8 * size as usize + ((scalar as usize + 7) & !7);
        if self.compact == 0 && total <= SMALL_BYTES {
            let class = total / 8;
            let heads = self.fb.ins().load(
                types::I64,
                MemFlagsData::new(),
                self.ctx_val,
                offset_of!(NativeCtx, heads) as i32,
            );
            let cell = self.fb.ins().load(types::I64, MemFlagsData::new(), heads, (class * 8) as i32);
            let fast_blk = self.fb.create_block();
            let slow_blk = self.fb.create_block();
            let done_blk = self.fb.create_block();
            self.fb.append_block_param(done_blk, types::I64);

            self.fb.ins().brif(cell, fast_blk, &[], slow_blk, &[]);

            self.fb.switch_to_block(fast_blk);
            let next = self.fb.ins().load(types::I64, MemFlagsData::new(), cell, 0);
            self.fb.ins().store(MemFlagsData::new(), next, heads, (class * 8) as i32);
            let beats_ptr = self.fb.ins().load(
                types::I64,
                MemFlagsData::new(),
                self.ctx_val,
                offset_of!(NativeCtx, beats) as i32,
            );
            let beats = self.fb.ins().load(types::I64, MemFlagsData::new(), beats_ptr, 0);
            let one = self.fb.ins().iconst(types::I64, 1);
            let beats1 = self.fb.ins().iadd(beats, one);
            self.fb.ins().store(MemFlagsData::new(), beats1, beats_ptr, 0);
            let hdr = self.fb.ins().iconst(
                types::I64,
                layout::header_word(1, total as u16, size as u8, cidx as u8) as i64,
            );
            self.fb.ins().store(MemFlagsData::new(), hdr, cell, 0);
            self.fb.ins().jump(done_blk, &[cell.into()]);

            self.fb.switch_to_block(slow_blk);
            let alloc_fn = self.fb.ins().load(
                types::I64,
                MemFlagsData::new(),
                self.ctx_val,
                offset_of!(NativeCtx, alloc_ctor) as i32,
            );
            let cidx_v = self.fb.ins().iconst(types::I64, cidx as i64);
            let size_v = self.fb.ins().iconst(types::I64, size as i64);
            let scal_v = self.fb.ins().iconst(types::I64, scalar as i64);
            let call = self.fb.ins().call_indirect(self.sigs.u64_3_ret, alloc_fn, &[cidx_v, size_v, scal_v]);
            let slow_res = self.fb.inst_results(call)[0];
            self.fb.ins().jump(done_blk, &[slow_res.into()]);

            self.fb.switch_to_block(done_blk);
            self.fb.block_params(done_blk)[0]
        } else {
            let alloc_fn = self.fb.ins().load(
                types::I64,
                MemFlagsData::new(),
                self.ctx_val,
                offset_of!(NativeCtx, alloc_ctor) as i32,
            );
            let cidx_v = self.fb.ins().iconst(types::I64, cidx as i64);
            let size_v = self.fb.ins().iconst(types::I64, size as i64);
            let scal_v = self.fb.ins().iconst(types::I64, scalar as i64);
            let call = self.fb.ins().call_indirect(self.sigs.u64_3_ret, alloc_fn, &[cidx_v, size_v, scal_v]);
            self.fb.inst_results(call)[0]
        }
    }

    /// Emit `proj(y, i)` handling external objects via `ctx->ext_proj`.
    fn emit_proj(&mut self, y: Value, i: u32) -> Value {
        if self.compact >= 1 && i >= 5 {
            // Host external objects have at most 5 object fields (ModuleData).
            return self.fb.ins().load(types::I64, MemFlagsData::new(), y, layout::ctor_word(i as u64) as i32);
        }
        if self.compact >= 2 {
            let helper = self.fb.ins().iconst(types::I64, self.helpers.proj as i64);
            let idx_v = self.fb.ins().iconst(types::I64, i as i64);
            let call = self.fb.ins().call_indirect(self.sigs.call3, helper, &[self.ctx_val, y, idx_v]);
            let res = self.fb.inst_results(call)[0];
            self.check_trap();
            return res;
        }
        let tag = self.fb.ins().load(types::I8, MemFlagsData::new(), y, layout::TAG as i32);
        let ext_tag = self.fb.ins().iconst(types::I8, EXTERNAL as i64);
        let is_ext = self.fb.ins().icmp(IntCC::Equal, tag, ext_tag);
        let ext_blk = self.fb.create_block();
        let fast_blk = self.fb.create_block();
        let done_blk = self.fb.create_block();
        self.fb.append_block_param(done_blk, types::I64);

        self.fb.ins().brif(is_ext, ext_blk, &[], fast_blk, &[]);

        self.fb.switch_to_block(fast_blk);
        let fv = self.fb.ins().load(types::I64, MemFlagsData::new(), y, layout::ctor_word(i as u64) as i32);
        self.fb.ins().jump(done_blk, &[fv.into()]);

        self.fb.switch_to_block(ext_blk);
        let ext_fn = self.fb.ins().load(
            types::I64,
            MemFlagsData::new(),
            self.ctx_val,
            offset_of!(NativeCtx, ext_proj) as i32,
        );
        let idx_v = self.fb.ins().iconst(types::I64, i as i64);
        let call = self.fb.ins().call_indirect(self.sigs.call3, ext_fn, &[self.ctx_val, y, idx_v]);
        let ev = self.fb.inst_results(call)[0];
        self.check_trap();
        self.fb.ins().jump(done_blk, &[ev.into()]);

        self.fb.switch_to_block(done_blk);
        self.fb.block_params(done_blk)[0]
    }

    /// Store `vals` into `self.args_buf` and invoke callee `f`.
    fn emit_call_vals(&mut self, f: u32, vals: &[Value]) -> Value {
        for (k, &v) in vals.iter().enumerate() {
            self.fb.ins().store(MemFlagsData::new(), v, self.args_buf, (k * 8) as i32);
        }
        match (self.callee_info)(f) {
            CalleeInfo::JitDirect(ptr) => {
                let fn_ptr = self.fb.ins().iconst(types::I64, ptr as i64);
                let call = self.fb.ins().call_indirect(self.sigs.jit2, fn_ptr, &[self.ctx_val, self.args_buf]);
                let res = self.fb.inst_results(call)[0];
                self.check_trap();
                res
            }
            CalleeInfo::NativeDirect(direct, adapter) => {
                let ad = self.fb.ins().iconst(types::I64, adapter as i64);
                let dp = self.fb.ins().iconst(types::I64, direct as i64);
                let call = self.fb.ins().call_indirect(self.sigs.call3, ad, &[self.ctx_val, dp, self.args_buf]);
                let res = self.fb.inst_results(call)[0];
                self.check_trap();
                res
            }
            CalleeInfo::Const(v) if vals.is_empty() => self.fb.ins().iconst(types::I64, v as i64),
            CalleeInfo::ConstShared(v) if vals.is_empty() => {
                let cv = self.fb.ins().iconst(types::I64, v as i64);
                self.emit_inc(cv, 1);
                cv
            }
            _ if (f as usize) < JIT_TABLE_LEN && self.compact >= 1 => {
                let helper = self.fb.ins().iconst(types::I64, self.helpers.call_table as i64);
                let tbl_v = self.fb.ins().iconst(types::I64, self.jit_table_ptr as i64);
                let fid_v = self.fb.ins().iconst(types::I64, f as i64);
                let n_v = self.fb.ins().iconst(types::I64, vals.len() as i64);
                let call = self.fb.ins().call_indirect(
                    self.sigs.call5,
                    helper,
                    &[self.ctx_val, tbl_v, fid_v, self.args_buf, n_v],
                );
                let res = self.fb.inst_results(call)[0];
                self.check_trap();
                res
            }
            _ if (f as usize) < JIT_TABLE_LEN => {
                // Check live `jit_table[f]`: once `f` gets JIT-compiled later, callers dispatch directly!
                let slot_addr = self.fb.ins().iconst(types::I64, (self.jit_table_ptr + (f as usize) * 8) as i64);
                let jit_ptr = self.fb.ins().load(types::I64, MemFlagsData::new(), slot_addr, 0);
                let fast_blk = self.fb.create_block();
                let slow_blk = self.fb.create_block();
                let done_blk = self.fb.create_block();
                self.fb.append_block_param(done_blk, types::I64);
                self.fb.ins().brif(jit_ptr, fast_blk, &[], slow_blk, &[]);

                self.fb.switch_to_block(fast_blk);
                let call_f = self.fb.ins().call_indirect(self.sigs.jit2, jit_ptr, &[self.ctx_val, self.args_buf]);
                let fr = self.fb.inst_results(call_f)[0];
                self.fb.ins().jump(done_blk, &[fr.into()]);

                self.fb.switch_to_block(slow_blk);
                let call_fn = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, call) as i32,
                );
                let fid_v = self.fb.ins().iconst(types::I64, f as i64);
                let n_v = self.fb.ins().iconst(types::I64, vals.len() as i64);
                let call_s = self.fb.ins().call_indirect(
                    self.sigs.call4,
                    call_fn,
                    &[self.ctx_val, fid_v, self.args_buf, n_v],
                );
                let sr = self.fb.inst_results(call_s)[0];
                self.fb.ins().jump(done_blk, &[sr.into()]);

                self.fb.switch_to_block(done_blk);
                let res = self.fb.block_params(done_blk)[0];
                self.check_trap();
                res
            }
            _ => {
                let call_fn = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, call) as i32,
                );
                let fid_v = self.fb.ins().iconst(types::I64, f as i64);
                let n_v = self.fb.ins().iconst(types::I64, vals.len() as i64);
                let call = self.fb.ins().call_indirect(
                    self.sigs.call4,
                    call_fn,
                    &[self.ctx_val, fid_v, self.args_buf, n_v],
                );
                let res = self.fb.inst_results(call)[0];
                self.check_trap();
                res
            }
        }
    }

    fn emit_call_slice(&mut self, f: u32, a: u32, n: u32) -> Value {
        let mut vals = smallvec::SmallVec::<[Value; 8]>::with_capacity(n as usize);
        for k in 0..n {
            let v_idx = self.prog.args[(a + k) as usize];
            vals.push(self.use_v(v_idx));
        }
        self.emit_call_vals(f, &vals)
    }

    fn emit_apply(&mut self, c: Value, a: u32, n: u32) -> Value {
        for k in 0..n {
            let v_idx = self.prog.args[(a + k) as usize];
            let v = self.use_v(v_idx);
            self.fb.ins().store(MemFlagsData::new(), v, self.args_buf, (k * 8) as i32);
        }
        let apply_fn = self.fb.ins().load(
            types::I64,
            MemFlagsData::new(),
            self.ctx_val,
            offset_of!(NativeCtx, apply) as i32,
        );
        let n_v = self.fb.ins().iconst(types::I64, n as i64);
        let call = self.fb.ins().call_indirect(
            self.sigs.call4,
            apply_fn,
            &[self.ctx_val, c, self.args_buf, n_v],
        );
        let res = self.fb.inst_results(call)[0];
        self.check_trap();
        res
    }

    fn emit_case_switch(&mut self, tag: Value, t: u32, len: u32) {
        let def_target = self.prog.tables[(t + len) as usize];
        let trap_miss = self.fb.create_block();
        let def_blk = if def_target == NONE {
            trap_miss
        } else {
            self.blocks[&def_target]
        };
        let mut sw = Switch::new();
        for k in 0..len {
            let tgt = self.prog.tables[(t + k) as usize];
            if tgt != NONE {
                sw.set_entry(k as u128, self.blocks[&tgt]);
            }
        }
        sw.emit(self.fb, tag, def_blk);

        if def_target == NONE {
            self.fb.switch_to_block(trap_miss);
            let helper = self.fb.ins().iconst(types::I64, self.helpers.trap_case as i64);
            let fid_v = self.fb.ins().iconst(types::I64, self.fid as i64);
            self.fb.ins().call_indirect(self.sigs.u64_3_void, helper, &[self.ctx_val, fid_v, tag]);
            self.fb.ins().jump(self.trap_block, &[]);
        }
        self.terminated = true;
    }

    /// Lower an inline `Bi2` / `BiCase` operation, falling back to `ctx->call(ctx, f, args, n)` on slow paths.
    fn emit_bi2(&mut self, bi: Bi, y: Value, z: Value, n: u32, f: u32) -> Value {
        let args = if n == 1 { [y, y] } else { [y, z] };
        let arg_slice = &args[..n as usize];
        let mask_val = |fb: &mut FunctionBuilder<'_>, bits: u8, v: Value| -> Value {
            if bits >= 64 {
                v
            } else {
                let m = fb.ins().iconst(types::I64, ((1u64 << bits) - 1) as i64);
                fb.ins().band(v, m)
            }
        };

        match bi {
            Bi::Add(b) => {
                let r = self.fb.ins().iadd(y, z);
                mask_val(self.fb, b, r)
            }
            Bi::Sub(b) => {
                let r = self.fb.ins().isub(y, z);
                mask_val(self.fb, b, r)
            }
            Bi::Mul(b) => {
                let r = self.fb.ins().imul(y, z);
                mask_val(self.fb, b, r)
            }
            Bi::Land(b) => {
                let r = self.fb.ins().band(y, z);
                mask_val(self.fb, b, r)
            }
            Bi::Lor(b) => {
                let r = self.fb.ins().bor(y, z);
                mask_val(self.fb, b, r)
            }
            Bi::Xor(b) => {
                let r = self.fb.ins().bxor(y, z);
                mask_val(self.fb, b, r)
            }
            Bi::Shl(b) => {
                let sh = if b.is_power_of_two() {
                    let m = self.fb.ins().iconst(types::I64, (b as i64) - 1);
                    self.fb.ins().band(z, m)
                } else {
                    let bv = self.fb.ins().iconst(types::I64, b as i64);
                    self.fb.ins().urem(z, bv)
                };
                let r = self.fb.ins().ishl(y, sh);
                mask_val(self.fb, b, r)
            }
            Bi::Shr(b) => {
                let sh = if b.is_power_of_two() {
                    let m = self.fb.ins().iconst(types::I64, (b as i64) - 1);
                    self.fb.ins().band(z, m)
                } else {
                    let bv = self.fb.ins().iconst(types::I64, b as i64);
                    self.fb.ins().urem(z, bv)
                };
                self.fb.ins().ushr(y, sh)
            }
            Bi::Eq(_) => {
                let c = self.fb.ins().icmp(IntCC::Equal, y, z);
                self.fb.ins().uextend(types::I64, c)
            }
            Bi::Lt(_) => {
                let c = self.fb.ins().icmp(IntCC::UnsignedLessThan, y, z);
                self.fb.ins().uextend(types::I64, c)
            }
            Bi::Le(_) => {
                let c = self.fb.ins().icmp(IntCC::UnsignedLessThanOrEqual, y, z);
                self.fb.ins().uextend(types::I64, c)
            }
            Bi::Trunc(b) => mask_val(self.fb, b, y),
            Bi::ToNat(b) if b < 64 => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let sh = self.fb.ins().ishl(y, one);
                self.fb.ins().bor(sh, one)
            }
            Bi::ToNat(_) => {
                let lim = self.fb.ins().iconst(types::I64, (1u64 << 63) as i64);
                let ok = self.fb.ins().icmp(IntCC::UnsignedLessThan, y, lim);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(ok, fast, &[], slow, &[]);
                self.fb.switch_to_block(fast);
                let one = self.fb.ins().iconst(types::I64, 1);
                let sh = self.fb.ins().ishl(y, one);
                let r = self.fb.ins().bor(sh, one);
                self.fb.ins().jump(done, &[r.into()]);
                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::OfNat(b) => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let is_small = self.fb.ins().band(y, one);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(is_small, fast, &[], slow, &[]);
                self.fb.switch_to_block(fast);
                let raw = self.fb.ins().ushr(y, one);
                let r = mask_val(self.fb, b, raw);
                self.fb.ins().jump(done, &[r.into()]);
                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::MixHash => {
                let m = self.fb.ins().iconst(types::I64, 0xc6a4a7935bd1e995u64 as i64);
                let r47 = self.fb.ins().iconst(types::I64, 47);
                let k1 = self.fb.ins().imul(z, m);
                let k_sh = self.fb.ins().ushr(k1, r47);
                let k2 = self.fb.ins().bxor(k1, k_sh);
                let k3 = self.fb.ins().bxor(k2, m);
                let h1 = self.fb.ins().bxor(y, k3);
                self.fb.ins().imul(h1, m)
            }
            Bi::PtrAddr => {
                let ptr = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, addr_uses) as i32,
                );
                let cur = self.fb.ins().load(types::I64, MemFlagsData::new(), ptr, 0);
                let one = self.fb.ins().iconst(types::I64, 1);
                let cur1 = self.fb.ins().iadd(cur, one);
                self.fb.ins().store(MemFlagsData::new(), cur1, ptr, 0);
                z
            }
            Bi::NatEq => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let any_small = self.fb.ins().bor(y, z);
                let small_bit = self.fb.ins().band(any_small, one);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(small_bit, fast, &[], slow, &[]);
                self.fb.switch_to_block(fast);
                let eq = self.fb.ins().icmp(IntCC::Equal, y, z);
                let r = self.fb.ins().uextend(types::I64, eq);
                self.fb.ins().jump(done, &[r.into()]);
                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::NatLt | Bi::NatLe => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let both_small = self.fb.ins().band(y, z);
                let small_bit = self.fb.ins().band(both_small, one);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(small_bit, fast, &[], slow, &[]);
                self.fb.switch_to_block(fast);
                let cc = if bi == Bi::NatLt { IntCC::UnsignedLessThan } else { IntCC::UnsignedLessThanOrEqual };
                let cmp = self.fb.ins().icmp(cc, y, z);
                let r = self.fb.ins().uextend(types::I64, cmp);
                self.fb.ins().jump(done, &[r.into()]);
                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::NatAdd => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let both_small = self.fb.ins().band(y, z);
                let small_bit = self.fb.ins().band(both_small, one);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(small_bit, fast, &[], slow, &[]);
                self.fb.switch_to_block(fast);
                let y0 = self.fb.ins().isub(y, one); // 2*va
                let (sum, ovf) = self.fb.ins().uadd_overflow(y0, z); // 2*(va+vb)+1
                self.fb.ins().brif(ovf, slow, &[], done, &[sum.into()]);
                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::NatSub => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let both_small = self.fb.ins().band(y, z);
                let small_bit = self.fb.ins().band(both_small, one);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(small_bit, fast, &[], slow, &[]);
                self.fb.switch_to_block(fast);
                let gt = self.fb.ins().icmp(IntCC::UnsignedGreaterThan, y, z);
                let diff = self.fb.ins().isub(y, z);
                let boxed = self.fb.ins().bor(diff, one);
                let r = self.fb.ins().select(gt, boxed, one);
                self.fb.ins().jump(done, &[r.into()]);
                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::NatLand | Bi::NatLor | Bi::NatXor => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let both_small = self.fb.ins().band(y, z);
                let small_bit = self.fb.ins().band(both_small, one);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(small_bit, fast, &[], slow, &[]);
                self.fb.switch_to_block(fast);
                let r = match bi {
                    Bi::NatLand => both_small,
                    Bi::NatLor => self.fb.ins().bor(y, z),
                    _ => {
                        let xr = self.fb.ins().bxor(y, z);
                        self.fb.ins().bor(xr, one)
                    }
                };
                self.fb.ins().jump(done, &[r.into()]);
                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::ArraySize => {
                let sz = self.fb.ins().load(types::I64, MemFlagsData::new(), z, layout::ARRAY_SIZE as i32);
                let one = self.fb.ins().iconst(types::I64, 1);
                let sh = self.fb.ins().ishl(sz, one);
                self.fb.ins().bor(sh, one)
            }
            Bi::ArrayUSize => {
                self.fb.ins().load(types::I64, MemFlagsData::new(), z, layout::ARRAY_SIZE as i32)
            }
            Bi::BytesSize { string } => {
                let raw = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    y,
                    if string { layout::STRING_SIZE } else { layout::ARRAY_SIZE } as i32,
                );
                let one = self.fb.ins().iconst(types::I64, 1);
                let sz = if string { self.fb.ins().isub(raw, one) } else { raw };
                let sh = self.fb.ins().ishl(sz, one);
                self.fb.ins().bor(sh, one)
            }
            Bi::StrAtEnd => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let is_small = self.fb.ins().band(z, one);
                let fast = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(is_small, fast, &[], done, &[one.into()]);
                self.fb.switch_to_block(fast);
                let pos = self.fb.ins().ushr(z, one);
                let raw_sz = self.fb.ins().load(types::I64, MemFlagsData::new(), y, layout::STRING_SIZE as i32);
                let blen = self.fb.ins().isub(raw_sz, one);
                let at_end = self.fb.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, pos, blen);
                let r = self.fb.ins().uextend(types::I64, at_end);
                self.fb.ins().jump(done, &[r.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::StrGet { has_proof: false } | Bi::StrNext { has_proof: false } => {
                let one = self.fb.ins().iconst(types::I64, 1);
                let is_small = self.fb.ins().band(z, one);
                let check_len = self.fb.create_block();
                let check_ascii = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(is_small, check_len, &[], slow, &[]);

                self.fb.switch_to_block(check_len);
                let pos = self.fb.ins().ushr(z, one);
                let raw_sz = self.fb.ins().load(types::I64, MemFlagsData::new(), y, layout::STRING_SIZE as i32);
                let blen = self.fb.ins().isub(raw_sz, one);
                let in_bounds = self.fb.ins().icmp(IntCC::UnsignedLessThan, pos, blen);
                self.fb.ins().brif(in_bounds, check_ascii, &[], slow, &[]);

                self.fb.switch_to_block(check_ascii);
                let data_base = self.fb.ins().iadd_imm_s(y, layout::STRING_DATA as i64);
                let byte_ptr = self.fb.ins().iadd(data_base, pos);
                let b8 = self.fb.ins().load(types::I8, MemFlagsData::new(), byte_ptr, 0);
                let b64 = self.fb.ins().uextend(types::I64, b8);
                let lim = self.fb.ins().iconst(types::I64, 128);
                let is_ascii = self.fb.ins().icmp(IntCC::UnsignedLessThan, b64, lim);
                let fast_val = if matches!(bi, Bi::StrGet { .. }) {
                    b64
                } else {
                    self.fb.ins().iadd_imm_s(z, 2)
                };
                self.fb.ins().brif(is_ascii, done, &[fast_val.into()], slow, &[]);

                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::ExprData | Bi::ExprHash | Bi::ExprHas { .. } => {
                let tag = self.fb.ins().load(types::I8, MemFlagsData::new(), y, layout::TAG as i32);
                let ext = self.fb.ins().iconst(types::I8, EXTERNAL as i64);
                let is_ext = self.fb.ins().icmp(IntCC::Equal, tag, ext);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(is_ext, slow, &[], fast, &[]);

                self.fb.switch_to_block(fast);
                let nobj = self.fb.ins().load(types::I8, MemFlagsData::new(), y, layout::OTHER as i32);
                let nobj64 = self.fb.ins().uextend(types::I64, nobj);
                let three = self.fb.ins().iconst(types::I64, 3);
                let off = self.fb.ins().ishl(nobj64, three);
                let addr = self.fb.ins().iadd(y, off);
                let data = self.fb.ins().load(types::I64, MemFlagsData::new(), addr, layout::HEADER as i32);
                let res = match bi {
                    Bi::ExprData => data,
                    Bi::ExprHash => {
                        let m = self.fb.ins().iconst(types::I64, 0xffff_ffffu64 as i64);
                        self.fb.ins().band(data, m)
                    }
                    Bi::ExprHas { shift, width } => {
                        let mask = ((1u64 << width) - 1) << shift;
                        let mv = self.fb.ins().iconst(types::I64, mask as i64);
                        let masked = self.fb.ins().band(data, mv);
                        let z0 = self.fb.ins().iconst(types::I64, 0);
                        let nz = self.fb.ins().icmp(IntCC::NotEqual, masked, z0);
                        self.fb.ins().uextend(types::I64, nz)
                    }
                    _ => unreachable!(),
                };
                self.fb.ins().jump(done, &[res.into()]);

                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::ExprIs(want) => {
                let tag = self.fb.ins().load(types::I8, MemFlagsData::new(), y, layout::TAG as i32);
                let ext = self.fb.ins().iconst(types::I8, EXTERNAL as i64);
                let is_ext = self.fb.ins().icmp(IntCC::Equal, tag, ext);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(is_ext, slow, &[], fast, &[]);

                self.fb.switch_to_block(fast);
                let w = self.fb.ins().iconst(types::I8, want as i64);
                let eq = self.fb.ins().icmp(IntCC::Equal, tag, w);
                let r = self.fb.ins().uextend(types::I64, eq);
                self.fb.ins().jump(done, &[r.into()]);

                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::ExprIsAtomic => {
                let tag = self.fb.ins().load(types::I8, MemFlagsData::new(), y, layout::TAG as i32);
                let ext = self.fb.ins().iconst(types::I8, EXTERNAL as i64);
                let is_ext = self.fb.ins().icmp(IntCC::Equal, tag, ext);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(is_ext, slow, &[], fast, &[]);

                self.fb.switch_to_block(fast);
                let c4 = self.fb.ins().iconst(types::I8, 4);
                let c9 = self.fb.ins().iconst(types::I8, 9);
                let le4 = self.fb.ins().icmp(IntCC::UnsignedLessThanOrEqual, tag, c4);
                let eq9 = self.fb.ins().icmp(IntCC::Equal, tag, c9);
                let both = self.fb.ins().bor(le4, eq9);
                let r = self.fb.ins().uextend(types::I64, both);
                self.fb.ins().jump(done, &[r.into()]);

                self.fb.switch_to_block(slow);
                let sr = self.emit_call_vals(f, arg_slice);
                self.fb.ins().jump(done, &[sr.into()]);
                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::NameEq => {
                let eq_ptr = self.fb.ins().icmp(IntCC::Equal, y, z);
                let one = self.fb.ins().iconst(types::I64, 1);
                let zero = self.fb.ins().iconst(types::I64, 0);
                let chk_scalar = self.fb.create_block();
                let chk_hash = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(eq_ptr, done, &[one.into()], chk_scalar, &[]);

                self.fb.switch_to_block(chk_scalar);
                let any_sc = self.fb.ins().bor(y, z);
                let sc_bit = self.fb.ins().band(any_sc, one);
                self.fb.ins().brif(sc_bit, done, &[zero.into()], chk_hash, &[]);

                self.fb.switch_to_block(chk_hash);
                let hy = self.fb.ins().load(types::I64, MemFlagsData::new(), y, layout::ctor_scalar(2, 0) as i32);
                let hz = self.fb.ins().load(types::I64, MemFlagsData::new(), z, layout::ctor_scalar(2, 0) as i32);
                let same_h = self.fb.ins().icmp(IntCC::Equal, hy, hz);
                self.fb.ins().brif(same_h, slow, &[], done, &[zero.into()]);

                self.fb.switch_to_block(slow);
                let neq_fn = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, name_eq) as i32,
                );
                let call = self.fb.ins().call_indirect(self.sigs.u64_2_ret, neq_fn, &[y, z]);
                let sr = self.fb.inst_results(call)[0];
                self.fb.ins().jump(done, &[sr.into()]);

                self.fb.switch_to_block(done);
                self.fb.block_params(done)[0]
            }
            Bi::NameCmp | Bi::NameLt => {
                let cmp_fn = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, name_cmp) as i32,
                );
                let call = self.fb.ins().call_indirect(self.sigs.u64_2_ret, cmp_fn, &[y, z]);
                let ord = self.fb.inst_results(call)[0];
                if bi == Bi::NameCmp {
                    ord
                } else {
                    let z0 = self.fb.ins().iconst(types::I64, 0);
                    let is_lt = self.fb.ins().icmp(IntCC::Equal, ord, z0);
                    self.fb.ins().uextend(types::I64, is_lt)
                }
            }
            _ => self.emit_call_vals(f, arg_slice),
        }
    }

    fn lower_op(&mut self, op: Op) {
        match op {
            Op::Ctor { x, cidx, size, scalar, a } => {
                let o = self.emit_alloc_ctor(cidx, size, scalar);
                for k in 0..size {
                    let v = self.use_v(self.prog.args[(a + k) as usize]);
                    self.fb.ins().store(MemFlagsData::new(), v, o, layout::ctor_word(k as u64) as i32);
                }
                self.def_v(x, o);
            }
            Op::CtorRet { cidx, size, scalar, a } => {
                let o = self.emit_alloc_ctor(cidx, size, scalar);
                for k in 0..size {
                    let v = self.use_v(self.prog.args[(a + k) as usize]);
                    self.fb.ins().store(MemFlagsData::new(), v, o, layout::ctor_word(k as u64) as i32);
                }
                self.fb.ins().return_(&[o]);
                self.terminated = true;
            }
            Op::Reset { x, n, y } => {
                let yv = self.use_v(y);
                let helper = self.fb.ins().iconst(types::I64, self.helpers.reset as i64);
                let nv = self.fb.ins().iconst(types::I64, n as i64);
                let call = self.fb.ins().call_indirect(self.sigs.u64_2_ret, helper, &[yv, nv]);
                let res = self.fb.inst_results(call)[0];
                self.def_v(x, res);
            }
            Op::Reuse { x, y, cidx, size, scalar, upd, a } => {
                let yv = self.use_v(y);
                for k in 0..size {
                    let v = self.use_v(self.prog.args[(a + k) as usize]);
                    self.fb.ins().store(MemFlagsData::new(), v, self.args_buf, (k * 8) as i32);
                }
                let helper = self.fb.ins().iconst(types::I64, self.helpers.reuse as i64);
                let cidx_v = self.fb.ins().iconst(types::I64, cidx as i64);
                let size_v = self.fb.ins().iconst(types::I64, size as i64);
                let scal_v = self.fb.ins().iconst(types::I64, scalar as i64);
                let upd_v = self.fb.ins().iconst(types::I64, upd as i64);
                let call = self.fb.ins().call_indirect(
                    self.sigs.u64_6_ret,
                    helper,
                    &[yv, cidx_v, size_v, scal_v, upd_v, self.args_buf],
                );
                let res = self.fb.inst_results(call)[0];
                self.def_v(x, res);
            }
            Op::Proj { x, i, y } => {
                let yv = self.use_v(y);
                let r = self.emit_proj(yv, i);
                self.def_v(x, r);
            }
            Op::ProjPair { first: [x, i, y], second: [nx, j, z] } => {
                let yv = self.use_v(y);
                let r1 = self.emit_proj(yv, i);
                self.def_v(x, r1);
                let zv = self.use_v(z);
                let r2 = self.emit_proj(zv, j);
                self.def_v(nx, r2);
            }
            Op::UProj { x, i, y } => {
                let yv = self.use_v(y);
                let r = self.fb.ins().load(types::I64, MemFlagsData::new(), yv, layout::ctor_word(i as u64) as i32);
                self.def_v(x, r);
            }
            Op::SProj { x, n, off, y, sc } => {
                let yv = self.use_v(y);
                let tag = self.fb.ins().load(types::I8, MemFlagsData::new(), yv, layout::TAG as i32);
                let ext = self.fb.ins().iconst(types::I8, EXTERNAL as i64);
                let is_ext = self.fb.ins().icmp(IntCC::Equal, tag, ext);
                let ext_blk = self.fb.create_block();
                let fast_blk = self.fb.create_block();
                let done_blk = self.fb.create_block();
                self.fb.append_block_param(done_blk, types::I64);
                self.fb.ins().brif(is_ext, ext_blk, &[], fast_blk, &[]);

                self.fb.switch_to_block(fast_blk);
                let byte_off = layout::ctor_scalar(n as u64, off as u64) as i32;
                let fv = match sc {
                    Sc::U8 => {
                        let b = self.fb.ins().load(types::I8, MemFlagsData::new(), yv, byte_off);
                        self.fb.ins().uextend(types::I64, b)
                    }
                    Sc::U16 => {
                        let b = self.fb.ins().load(types::I16, MemFlagsData::new(), yv, byte_off);
                        self.fb.ins().uextend(types::I64, b)
                    }
                    Sc::U32 | Sc::Float32 => {
                        let b = self.fb.ins().load(types::I32, MemFlagsData::new(), yv, byte_off);
                        self.fb.ins().uextend(types::I64, b)
                    }
                    _ => self.fb.ins().load(types::I64, MemFlagsData::new(), yv, byte_off),
                };
                self.fb.ins().jump(done_blk, &[fv.into()]);

                self.fb.switch_to_block(ext_blk);
                let sproj_fn = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, ext_sproj) as i32,
                );
                let nv = self.fb.ins().iconst(types::I64, n as i64);
                let ov = self.fb.ins().iconst(types::I64, off as i64);
                let call = self.fb.ins().call_indirect(self.sigs.call4, sproj_fn, &[self.ctx_val, yv, nv, ov]);
                let ev = self.fb.inst_results(call)[0];
                self.check_trap();
                self.fb.ins().jump(done_blk, &[ev.into()]);

                self.fb.switch_to_block(done_blk);
                let res = self.fb.block_params(done_blk)[0];
                self.def_v(x, res);
            }
            Op::Fap { x, f, a, n } => {
                let res = self.emit_call_slice(f, a, n);
                self.def_v(x, res);
            }
            Op::Tail { x: _, f, a, n } => {
                let res = self.emit_call_slice(f, a, n);
                self.fb.ins().return_(&[res]);
                self.terminated = true;
            }
            Op::TailSelf { a, n } => {
                for k in 0..n {
                    let dst = self.prog.args[(a + 2 * k) as usize];
                    let src = self.prog.args[(a + 2 * k + 1) as usize];
                    let sv = self.use_v(src);
                    self.def_v(dst, sv);
                }
                let b0 = self.blocks[&0];
                self.fb.ins().jump(b0, &[]);
                self.terminated = true;
            }
            Op::Pap { x, f, a, n } => {
                for k in 0..n {
                    let v = self.use_v(self.prog.args[(a + k) as usize]);
                    self.fb.ins().store(MemFlagsData::new(), v, self.args_buf, (k * 8) as i32);
                }
                let helper = self.fb.ins().iconst(types::I64, self.helpers.pap as i64);
                let fid_v = self.fb.ins().iconst(types::I64, f as i64);
                let n_v = self.fb.ins().iconst(types::I64, n as i64);
                let call = self.fb.ins().call_indirect(
                    self.sigs.call4,
                    helper,
                    &[self.ctx_val, fid_v, self.args_buf, n_v],
                );
                let res = self.fb.inst_results(call)[0];
                self.check_trap();
                self.def_v(x, res);
            }
            Op::Ap { x, c, a, n } => {
                let cv = self.use_v(c);
                let res = self.emit_apply(cv, a, n);
                self.def_v(x, res);
            }
            Op::TailAp { x: _, c, a, n } => {
                let cv = self.use_v(c);
                let res = self.emit_apply(cv, a, n);
                self.fb.ins().return_(&[res]);
                self.terminated = true;
            }
            Op::Box { x, y, sc } => {
                let yv = self.use_v(y);
                let res = match sc {
                    Sc::Obj => yv,
                    Sc::U8 | Sc::U16 | Sc::U32 => {
                        let one = self.fb.ins().iconst(types::I64, 1);
                        let sh = self.fb.ins().ishl(yv, one);
                        self.fb.ins().bor(sh, one)
                    }
                    Sc::U64 | Sc::USize | Sc::Float => {
                        let o = self.emit_alloc_ctor(0, 0, 8);
                        self.fb.ins().store(MemFlagsData::new(), yv, o, layout::HEADER as i32);
                        o
                    }
                    Sc::Float32 => {
                        let helper = self.fb.ins().iconst(types::I64, self.helpers.box_large as i64);
                        let scv = self.fb.ins().iconst(types::I64, sc as u8 as i64);
                        let call = self.fb.ins().call_indirect(self.sigs.u64_2_ret, helper, &[scv, yv]);
                        self.fb.inst_results(call)[0]
                    }
                };
                self.def_v(x, res);
            }
            Op::Unbox { x, y, sc } => {
                let yv = self.use_v(y);
                let res = match sc {
                    Sc::Obj => yv,
                    Sc::U8 | Sc::U16 | Sc::U32 => {
                        let one = self.fb.ins().iconst(types::I64, 1);
                        self.fb.ins().ushr(yv, one)
                    }
                    Sc::U64 | Sc::USize | Sc::Float => {
                        self.fb.ins().load(types::I64, MemFlagsData::new(), yv, layout::HEADER as i32)
                    }
                    Sc::Float32 => {
                        let w = self.fb.ins().load(types::I32, MemFlagsData::new(), yv, layout::HEADER as i32);
                        self.fb.ins().uextend(types::I64, w)
                    }
                };
                self.def_v(x, res);
            }
            Op::Val { x, v } => {
                let c = self.fb.ins().iconst(types::I64, v as i64);
                self.def_v(x, c);
            }
            Op::ValPair { x, y, first, second } => {
                let c1 = self.fb.ins().iconst(types::I64, first as i64);
                let c2 = self.fb.ins().iconst(types::I64, second as i64);
                self.def_v(x, c1);
                self.def_v(y, c2);
            }
            Op::ValRet { v } => {
                let c = self.fb.ins().iconst(types::I64, v as i64);
                self.fb.ins().return_(&[c]);
                self.terminated = true;
            }
            Op::Constant { x, f } => {
                let res = match (self.callee_info)(f) {
                    CalleeInfo::Const(v) => self.fb.ins().iconst(types::I64, v as i64),
                    CalleeInfo::ConstShared(v) => {
                        let cv = self.fb.ins().iconst(types::I64, v as i64);
                        self.emit_inc(cv, 1);
                        cv
                    }
                    _ => {
                        let helper = self.fb.ins().iconst(types::I64, self.helpers.constant as i64);
                        let fid_v = self.fb.ins().iconst(types::I64, f as i64);
                        let call = self.fb.ins().call_indirect(self.sigs.ctx_u64_ret, helper, &[self.ctx_val, fid_v]);
                        let r = self.fb.inst_results(call)[0];
                        self.check_trap();
                        r
                    }
                };
                self.def_v(x, res);
            }
            Op::IsShared { x, y } => {
                let yv = self.use_v(y);
                let res = self.emit_is_shared(yv);
                self.def_v(x, res);
            }
            Op::SharedCase { x, y, t } => {
                let yv = self.use_v(y);
                let res = self.emit_is_shared(yv);
                self.def_v(x, res);
                let b0 = self.prog.tables[t as usize];
                let b1 = self.prog.tables[(t + 1) as usize];
                let blk0 = self.blocks[&b0];
                let blk1 = self.blocks[&b1];
                self.fb.ins().brif(res, blk1, &[], blk0, &[]);
                self.terminated = true;
            }
            Op::Set { x, i, y } => {
                let xv = self.use_v(x);
                let yv = self.use_v(y);
                self.fb.ins().store(MemFlagsData::new(), yv, xv, layout::ctor_word(i as u64) as i32);
            }
            Op::SetTag { x, c } => {
                let xv = self.use_v(x);
                let cv = self.fb.ins().iconst(types::I8, c as i64);
                self.fb.ins().store(MemFlagsData::new(), cv, xv, layout::TAG as i32);
            }
            Op::USet { x, i, y } => {
                let xv = self.use_v(x);
                let yv = self.use_v(y);
                self.fb.ins().store(MemFlagsData::new(), yv, xv, layout::ctor_word(i as u64) as i32);
            }
            Op::SSet { x, n, off, y, sc } => {
                let xv = self.use_v(x);
                let yv = self.use_v(y);
                let byte_off = layout::ctor_scalar(n as u64, off as u64) as i32;
                match sc {
                    Sc::U8 => {
                        let v8 = self.fb.ins().ireduce(types::I8, yv);
                        self.fb.ins().store(MemFlagsData::new(), v8, xv, byte_off);
                    }
                    Sc::U16 => {
                        let v16 = self.fb.ins().ireduce(types::I16, yv);
                        self.fb.ins().store(MemFlagsData::new(), v16, xv, byte_off);
                    }
                    Sc::U32 | Sc::Float32 => {
                        let v32 = self.fb.ins().ireduce(types::I32, yv);
                        self.fb.ins().store(MemFlagsData::new(), v32, xv, byte_off);
                    }
                    _ => {
                        self.fb.ins().store(MemFlagsData::new(), yv, xv, byte_off);
                    }
                }
            }
            Op::Inc { x, n } => {
                let xv = self.use_v(x);
                self.emit_inc(xv, n);
            }
            Op::Incs { a, n } => {
                for k in 0..n {
                    let vx = self.prog.args[(a + 2 * k) as usize];
                    let cnt = self.prog.args[(a + 2 * k + 1) as usize];
                    let xv = self.use_v(vx);
                    self.emit_inc(xv, cnt);
                }
            }
            Op::ProjInc { x, i, y, n } => {
                let yv = self.use_v(y);
                let fv = self.emit_proj(yv, i);
                self.emit_inc(fv, n);
                self.def_v(x, fv);
            }
            Op::TakeProj { x, i, y, n } => {
                let yv = self.use_v(y);
                let fv = self.emit_proj(yv, i);
                self.emit_inc(fv, n);
                self.emit_dec(yv);
                self.def_v(x, fv);
            }
            Op::Dec { x } => {
                let xv = self.use_v(x);
                self.emit_dec(xv);
            }
            Op::Decs { a, n } => {
                for k in 0..n {
                    let vx = self.prog.args[(a + k) as usize];
                    let xv = self.use_v(vx);
                    self.emit_dec(xv);
                }
            }
            Op::Del { x } => {
                let xv = self.use_v(x);
                let one = self.fb.ins().iconst(types::I64, 1);
                let is_scalar = self.fb.ins().band(xv, one);
                let free_blk = self.fb.create_block();
                let done_blk = self.fb.create_block();
                self.fb.ins().brif(is_scalar, done_blk, &[], free_blk, &[]);
                self.fb.switch_to_block(free_blk);
                let free_cell = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, free_cell) as i32,
                );
                self.fb.ins().call_indirect(self.sigs.u64_1_void, free_cell, &[xv]);
                self.fb.ins().jump(done_blk, &[]);
                self.fb.switch_to_block(done_blk);
            }
            Op::Ret { y } => {
                let yv = self.use_v(y);
                self.fb.ins().return_(&[yv]);
                self.terminated = true;
            }
            Op::Jump { to } => {
                let blk = self.blocks[&to];
                self.fb.ins().jump(blk, &[]);
                self.terminated = true;
            }
            Op::MoveJump { to, x, y } => {
                let yv = self.use_v(y);
                self.def_v(x, yv);
                let blk = self.blocks[&to];
                self.fb.ins().jump(blk, &[]);
                self.terminated = true;
            }
            Op::Jmp { to, a, n } => {
                for k in 0..n {
                    let dst = self.prog.args[(a + 2 * k) as usize];
                    let src = self.prog.args[(a + 2 * k + 1) as usize];
                    let sv = self.use_v(src);
                    self.def_v(dst, sv);
                }
                let blk = self.blocks[&to];
                self.fb.ins().jump(blk, &[]);
                self.terminated = true;
            }
            Op::Case { y, t, len } => {
                let yv = self.use_v(y);
                let one = self.fb.ins().iconst(types::I64, 1);
                let is_scalar = self.fb.ins().band(yv, one);
                let sc_blk = self.fb.create_block();
                let hp_blk = self.fb.create_block();
                let ext_blk = self.fb.create_block();
                let sw_blk = self.fb.create_block();
                self.fb.append_block_param(sw_blk, types::I64);
                self.fb.ins().brif(is_scalar, sc_blk, &[], hp_blk, &[]);

                self.fb.switch_to_block(sc_blk);
                let stag = self.fb.ins().ushr(yv, one);
                self.fb.ins().jump(sw_blk, &[stag.into()]);

                self.fb.switch_to_block(hp_blk);
                let htag8 = self.fb.ins().load(types::I8, MemFlagsData::new(), yv, layout::TAG as i32);
                let ext8 = self.fb.ins().iconst(types::I8, EXTERNAL as i64);
                let is_ext = self.fb.ins().icmp(IntCC::Equal, htag8, ext8);
                let htag64 = self.fb.ins().uextend(types::I64, htag8);
                self.fb.ins().brif(is_ext, ext_blk, &[], sw_blk, &[htag64.into()]);

                self.fb.switch_to_block(ext_blk);
                let ext_fn = self.fb.ins().load(
                    types::I64,
                    MemFlagsData::new(),
                    self.ctx_val,
                    offset_of!(NativeCtx, ext_tag) as i32,
                );
                let call = self.fb.ins().call_indirect(self.sigs.ctx_u64_ret, ext_fn, &[self.ctx_val, yv]);
                let etag = self.fb.inst_results(call)[0];
                self.check_trap();
                self.fb.ins().jump(sw_blk, &[etag.into()]);

                self.fb.switch_to_block(sw_blk);
                let tag = self.fb.block_params(sw_blk)[0];
                self.emit_case_switch(tag, t, len);
            }
            Op::CaseU { y, t, len } => {
                let yv = self.use_v(y);
                self.emit_case_switch(yv, t, len);
            }
            Op::ArrayGet { x, erased: _, array, index, owned, usize, f: _ } => {
                let av = self.use_v(array);
                let iv = self.use_v(index);
                let idx = if usize {
                    iv
                } else {
                    let one = self.fb.ins().iconst(types::I64, 1);
                    self.fb.ins().ushr(iv, one)
                };
                let three = self.fb.ins().iconst(types::I64, 3);
                let off = self.fb.ins().ishl(idx, three);
                let base = self.fb.ins().iadd(av, off);
                let elem = self.fb.ins().load(types::I64, MemFlagsData::new(), base, layout::ARRAY_DATA as i32);
                if owned {
                    self.emit_inc(elem, 1);
                }
                self.def_v(x, elem);
            }
            Op::RefRead { x, reference, take, a, n, f } => {
                let rv = self.use_v(reference);
                let rc = self.fb.ins().load(types::I32, MemFlagsData::new(), rv, layout::RC as i32);
                let z32 = self.fb.ins().iconst(types::I32, 0);
                let is_local = self.fb.ins().icmp(IntCC::SignedGreaterThan, rc, z32);
                let fast = self.fb.create_block();
                let slow = self.fb.create_block();
                let done = self.fb.create_block();
                self.fb.append_block_param(done, types::I64);
                self.fb.ins().brif(is_local, fast, &[], slow, &[]);

                self.fb.switch_to_block(fast);
                if take {
                    let ctx_val = self.fb.ins().load(types::I64, MemFlagsData::new(), rv, layout::CELL_CONTEXT as i32);
                    let esc = self.fb.ins().iconst(types::I64, crate::obj::ESCAPED_CONTEXT as i64);
                    let is_esc = self.fb.ins().icmp(IntCC::Equal, ctx_val, esc);
                    let do_take = self.fb.create_block();
                    self.fb.ins().brif(is_esc, slow, &[], do_take, &[]);
                    self.fb.switch_to_block(do_take);
                    let val = self.fb.ins().load(types::I64, MemFlagsData::new(), rv, layout::CELL_VALUE as i32);
                    let z64 = self.fb.ins().iconst(types::I64, 0);
                    self.fb.ins().store(MemFlagsData::new(), z64, rv, layout::CELL_VALUE as i32);
                    self.fb.ins().jump(done, &[val.into()]);
                } else {
                    let val = self.fb.ins().load(types::I64, MemFlagsData::new(), rv, layout::CELL_VALUE as i32);
                    self.emit_inc(val, 1);
                    self.fb.ins().jump(done, &[val.into()]);
                }

                self.fb.switch_to_block(slow);
                let sr = self.emit_call_slice(f, a, n);
                self.fb.ins().jump(done, &[sr.into()]);

                self.fb.switch_to_block(done);
                let res = self.fb.block_params(done)[0];
                self.def_v(x, res);
            }
            Op::RefWrite { x, reference: _, value: _, swap: _, a, f } => {
                let res = self.emit_call_slice(f, a, 5);
                self.def_v(x, res);
            }
            Op::Bi { x, bi, a, n, f } => {
                match bi {
                    Bi::StrGet { has_proof: true } | Bi::StrNext { has_proof: true } => {
                        let s = self.use_v(self.prog.args[a as usize]);
                        let p = self.use_v(self.prog.args[(a + 1) as usize]);
                        let one = self.fb.ins().iconst(types::I64, 1);
                        let is_small = self.fb.ins().band(p, one);
                        let check_len = self.fb.create_block();
                        let check_ascii = self.fb.create_block();
                        let slow = self.fb.create_block();
                        let done = self.fb.create_block();
                        self.fb.append_block_param(done, types::I64);
                        self.fb.ins().brif(is_small, check_len, &[], slow, &[]);

                        self.fb.switch_to_block(check_len);
                        let pos = self.fb.ins().ushr(p, one);
                        let raw_sz = self.fb.ins().load(types::I64, MemFlagsData::new(), s, layout::STRING_SIZE as i32);
                        let blen = self.fb.ins().isub(raw_sz, one);
                        let in_bounds = self.fb.ins().icmp(IntCC::UnsignedLessThan, pos, blen);
                        self.fb.ins().brif(in_bounds, check_ascii, &[], slow, &[]);

                        self.fb.switch_to_block(check_ascii);
                        let data_base = self.fb.ins().iadd_imm_s(s, layout::STRING_DATA as i64);
                        let byte_ptr = self.fb.ins().iadd(data_base, pos);
                        let b8 = self.fb.ins().load(types::I8, MemFlagsData::new(), byte_ptr, 0);
                        let b64 = self.fb.ins().uextend(types::I64, b8);
                        let lim = self.fb.ins().iconst(types::I64, 128);
                        let is_ascii = self.fb.ins().icmp(IntCC::UnsignedLessThan, b64, lim);
                        let fast_val = if matches!(bi, Bi::StrGet { .. }) {
                            b64
                        } else {
                            self.fb.ins().iadd_imm_s(p, 2)
                        };
                        self.fb.ins().brif(is_ascii, done, &[fast_val.into()], slow, &[]);

                        self.fb.switch_to_block(slow);
                        let sr = self.emit_call_slice(f, a, n);
                        self.fb.ins().jump(done, &[sr.into()]);
                        self.fb.switch_to_block(done);
                        let res = self.fb.block_params(done)[0];
                        self.def_v(x, res);
                    }
                    Bi::ByteGet { string, usize } => {
                        let s = self.use_v(self.prog.args[a as usize]);
                        let p = self.use_v(self.prog.args[(a + 1) as usize]);
                        let one = self.fb.ins().iconst(types::I64, 1);
                        let check_len = self.fb.create_block();
                        let read_blk = self.fb.create_block();
                        let slow = self.fb.create_block();
                        let done = self.fb.create_block();
                        self.fb.append_block_param(done, types::I64);
                        if usize {
                            self.fb.ins().jump(check_len, &[]);
                        } else {
                            let is_small = self.fb.ins().band(p, one);
                            self.fb.ins().brif(is_small, check_len, &[], slow, &[]);
                        }

                        self.fb.switch_to_block(check_len);
                        let pos = if usize { p } else { self.fb.ins().ushr(p, one) };
                        let raw_sz = self.fb.ins().load(
                            types::I64,
                            MemFlagsData::new(),
                            s,
                            if string { layout::STRING_SIZE } else { layout::ARRAY_SIZE } as i32,
                        );
                        let blen = if string { self.fb.ins().isub(raw_sz, one) } else { raw_sz };
                        let in_bounds = self.fb.ins().icmp(IntCC::UnsignedLessThan, pos, blen);
                        self.fb.ins().brif(in_bounds, read_blk, &[], slow, &[]);

                        self.fb.switch_to_block(read_blk);
                        let data_off = if string { layout::STRING_DATA } else { layout::ARRAY_DATA };
                        let data_base = self.fb.ins().iadd_imm_s(s, data_off as i64);
                        let byte_ptr = self.fb.ins().iadd(data_base, pos);
                        let b8 = self.fb.ins().load(types::I8, MemFlagsData::new(), byte_ptr, 0);
                        let b64 = self.fb.ins().uextend(types::I64, b8);
                        self.fb.ins().jump(done, &[b64.into()]);

                        self.fb.switch_to_block(slow);
                        let sr = self.emit_call_slice(f, a, n);
                        self.fb.ins().jump(done, &[sr.into()]);
                        self.fb.switch_to_block(done);
                        let res = self.fb.block_params(done)[0];
                        self.def_v(x, res);
                    }
                    _ => {
                        let res = self.emit_call_slice(f, a, n);
                        self.def_v(x, res);
                    }
                }
            }
            Op::Bi2 { x, bi, y, z, n, f } => {
                let yv = self.use_v(y);
                let zv = self.use_v(z);
                let res = self.emit_bi2(bi, yv, zv, n, f);
                self.def_v(x, res);
            }
            Op::BiCase { x, bi, y, z, f, t } => {
                let yv = self.use_v(y);
                let zv = self.use_v(z);
                let n = bi.bool_args().expect("Boolean BiCase") as u32;
                let res = self.emit_bi2(bi, yv, zv, n, f);
                self.def_v(x, res);
                let b0 = self.prog.tables[t as usize];
                let b1 = self.prog.tables[(t + 1) as usize];
                let blk0 = self.blocks[&b0];
                let blk1 = self.blocks[&b1];
                self.fb.ins().brif(res, blk1, &[], blk0, &[]);
                self.terminated = true;
            }
            Op::Unreachable => {
                let helper = self.fb.ins().iconst(types::I64, self.helpers.trap_unreach as i64);
                let fid_v = self.fb.ins().iconst(types::I64, self.fid as i64);
                self.fb.ins().call_indirect(self.sigs.u64_2_void, helper, &[self.ctx_val, fid_v]);
                self.fb.ins().jump(self.trap_block, &[]);
                self.terminated = true;
            }
        }
    }

    fn emit_is_shared(&mut self, y: Value) -> Value {
        let one = self.fb.ins().iconst(types::I64, 1);
        let is_scalar = self.fb.ins().band(y, one);
        let heap = self.fb.create_block();
        let done = self.fb.create_block();
        self.fb.append_block_param(done, types::I64);
        self.fb.ins().brif(is_scalar, done, &[one.into()], heap, &[]);

        self.fb.switch_to_block(heap);
        let rc = self.fb.ins().load(types::I32, MemFlagsData::new(), y, layout::RC as i32);
        let one32 = self.fb.ins().iconst(types::I32, 1);
        let shared = self.fb.ins().icmp(IntCC::NotEqual, rc, one32);
        let r = self.fb.ins().uextend(types::I64, shared);
        self.fb.ins().jump(done, &[r.into()]);

        self.fb.switch_to_block(done);
        self.fb.block_params(done)[0]
    }
}

impl<H: Host> Rt<H> {
    /// What this process weighed (zygote mode), this runtime's and the ended runtimes' of its other threads: each
    /// declaration whose function ran at least a hundredth of the threshold, by address, with its operations.
    pub fn jit_hot(&self) -> Vec<(usize, u64)> {
        let Some(jit) = self.jit.as_ref().filter(|j| j.zygote) else { return Vec::new() };
        let t = jit.threshold as u64;
        let mut all = PROCESS_WEIGHTS.lock().unwrap_or_else(|e| e.into_inner()).clone().unwrap_or_default();
        for (&d, &w) in &jit.weights { *all.entry(d).or_insert(0) += w; }
        all.into_iter().filter(|&(_, w)| w * 100 >= t).collect()
    }

    /// Forget what was weighed so far (zygote mode): a forked process starts its own account.
    pub fn jit_forget_weights(&mut self) {
        if let Some(jit) = self.jit.as_mut() { jit.weights.clear(); }
        *PROCESS_WEIGHTS.lock().unwrap_or_else(|e| e.into_inner()) = None;
    }

    /// Take what processes forked from this one weighed ([`Rt::jit_hot`]; addresses they inherited from this one), and
    /// compile each declaration whose sum reaches the threshold, once. A function this runtime has bound to that
    /// declaration (an image's) runs its code from now on in every process forked after; one it has not bound (a build
    /// module's) keeps its code by the declaration, which a process binds when its own resolution adds that declaration.
    /// Returns the declarations compiled and the time it took.
    pub fn absorb_jit_hot(&mut self, rows: &[(usize, u64)]) -> (usize, std::time::Duration) {
        let Some(jit) = self.jit.as_mut().filter(|j| j.zygote) else { return (0, std::time::Duration::ZERO) };
        let t = jit.threshold as u64;
        let mut due = Vec::new();
        for (addr, w) in rows {
            let sum = jit.hot.entry(*addr).or_insert(0);
            if *sum < t && *sum + w >= t {
                due.push(*addr);
            }
            *sum = sum.saturating_add(*w);
        }
        let start = std::time::Instant::now();
        let mut compiled = 0;
        for addr in due {
            if self.jit_compile_decl(addr) { compiled += 1; }
        }
        (compiled, start.elapsed())
    }

    /// Compile the declaration at `addr`: see [`Rt::absorb_jit_hot`].
    fn jit_compile_decl(&mut self, addr: usize) -> bool {
        // SAFETY: a forked process reports only declarations in images or this process's pack, mapped here at the
        // same address for the process lifetime.
        let Ok(decl) = unsafe { crate::obj::Ref::from_word(addr as u64) }.downcast::<crate::views::IrDecl>() else { return false };
        let decl_name = match decl.view() {
            crate::views::IrDeclView::Fdecl(x) => x.f(),
            crate::views::IrDeclView::Extern(_) => return false,
        };
        let f = self.fun_id_of(decl_name);
        let fun = &self.fns[f as usize];
        let bound = fun.head.as_ref().is_some_and(|h| h.source_addr() == addr);
        // A declaration this runtime has not bound is a function of no kind here yet (`Missing`) until a process's
        // resolution adds it; any other kind (a primitive, a host replacement) runs in place of its IR.
        let runs_ir = if bound { matches!(fun.kind, crate::interp::Kind::Ir) } else { matches!(fun.kind, crate::interp::Kind::Missing | crate::interp::Kind::Ir) };
        if fun.host || !runs_ir || fun.native.is_some() { return false; }
        let prog: &'static Prog = if bound { self.code_for_jit(f) } else { self.prog_of_decl(f, decl) };
        if prog.np == 0 { return false; }
        if self.native.is_none() {
            self.native = Some(crate::native::State::new::<H>());
        }
        let label = self.name_of(f);
        let mut jit = self.jit.take().expect("zygote JIT");
        let snapshot: FxHashMap<u32, usize> = jit.compiled.clone();
        let res = jit.compile_prog(f, &label, prog, |g| {
            if let Some(&ptr) = snapshot.get(&g) {
                return CalleeInfo::JitDirect(ptr);
            }
            match self.entry.get(g as usize).copied() {
                Some(crate::interp::Entry::Native(nf)) => {
                    let (d, a) = nf.parts();
                    CalleeInfo::NativeDirect(d as usize, a as *const () as usize)
                }
                Some(crate::interp::Entry::Const(v)) => CalleeInfo::Const(v),
                Some(crate::interp::Entry::ConstShared(v)) => CalleeInfo::ConstShared(v),
                _ => CalleeInfo::Slow,
            }
        });
        let ok = match res {
            Ok(nfn) => {
                if bound {
                    self.fns[f as usize].native = Some(nfn);
                    self.entry[f as usize] = crate::interp::Entry::Native(nfn);
                } else {
                    // Reached by no name here: callers' code and the dispatch table find it only through a process's
                    // own binding.
                    let direct = jit.compiled.remove(&f).expect("compiled code");
                    if (f as usize) < jit.jit_table.len() { jit.jit_table[f as usize] = 0; }
                    jit.by_decl.insert(addr, (nfn, direct));
                }
                true
            }
            Err(e) => {
                eprintln!("[jit] compile failed for {label}: {e}");
                false
            }
        };
        self.jit = Some(jit);
        ok
    }

    /// Run `f` (just bound to declaration `addr` by this process's resolution) from the code the zygote compiled for
    /// that declaration, if any.
    pub(crate) fn jit_bind(&mut self, f: u32, addr: usize) {
        let Some(jit) = self.jit.as_mut() else { return };
        let Some(&(nfn, direct)) = jit.by_decl.get(&addr) else { return };
        let fun = &self.fns[f as usize];
        if fun.host || !matches!(fun.kind, crate::interp::Kind::Ir) || fun.native.is_some() { return; }
        if (f as usize) < jit.jit_table.len() { jit.jit_table[f as usize] = direct; }
        jit.compiled.insert(f, direct);
        self.fns[f as usize].native = Some(nfn);
        self.entry[f as usize] = crate::interp::Entry::Native(nfn);
    }

    pub fn report_jit(&self) {
        if let Some(jit) = &self.jit {
            jit.report();
        }
    }

    /// Tick JIT call counter for `f` (`prog`) and compile if it hits threshold.
    #[cold]
    #[inline(never)]
    pub(crate) fn maybe_jit_compile(&mut self, f: u32, prog: &'static Prog) -> Option<NativeFn> {
        let has_filter = {
            let jit = self.jit.as_mut()?;
            if jit.zygote {
                return None;
            }
            if !jit.tick(f) {
                return None;
            }
            jit.filter.is_some()
        };
        if has_filter {
            let name = self.name_of(f);
            let jit = self.jit.as_mut()?;
            if let Some(filter) = &jit.filter
                && !name.contains(filter.as_str())
            {
                jit.skip(f);
                return None;
            }
        }
        let should_compile = true;
        if !should_compile {
            return None;
        }
        if prog.np == 0 || self.fns[f as usize].host {
            return None;
        }
        if self.native.is_none() {
            self.native = Some(crate::native::State::new::<H>());
        }
        let name = self.name_of(f);
        let mut jit = self.jit.take()?;
        let snapshot: FxHashMap<u32, usize> = jit.compiled.clone();
        let res = jit.compile_prog(f, &name, prog, |g| {
            if let Some(&ptr) = snapshot.get(&g) {
                return CalleeInfo::JitDirect(ptr);
            }
            match self.entry.get(g as usize).copied() {
                Some(crate::interp::Entry::Native(nf)) => {
                    let (d, a) = nf.parts();
                    CalleeInfo::NativeDirect(d as usize, a as *const () as usize)
                }
                Some(crate::interp::Entry::Const(v)) => CalleeInfo::Const(v),
                Some(crate::interp::Entry::ConstShared(v)) => CalleeInfo::ConstShared(v),
                _ => CalleeInfo::Slow,
            }
        });
        self.jit = Some(jit);
        match res {
            Ok(nfn) => {
                self.fns[f as usize].native = Some(nfn);
                self.entry[f as usize] = crate::interp::Entry::Native(nfn);
                Some(nfn)
            }
            Err(e) => {
                eprintln!("[jit] compile failed for {name}: {e}");
                None
            }
        }
    }
}

#[cfg(test)]
mod bench_tests {
    use super::*;
    use crate::interp::{Entry, Host, Kind, R, Rt};
    use crate::ir::{DeclHead, Param, Ty};
    use crate::obj::{Obj, Ref};
    use crate::prog::{Bi, NONE, Op, Prog, Sc};
    use std::hint::black_box;
    use std::time::Instant;

    struct DummyHost;
    impl Host for DummyHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    fn make_tree(depth: u32, val: u64) -> Obj {
        if depth == 0 {
            let mut o = Obj::ctor(0, [], 8);
            o.set_scalar_field(0, 0, val);
            o
        } else {
            let l = make_tree(depth - 1, val * 2);
            let r = make_tree(depth - 1, val * 2 + 1);
            Obj::ctor(1, [l, r], 0)
        }
    }

    fn make_bst(lo: u64, hi: u64) -> Obj {
        if lo >= hi {
            return Obj::scalar(0);
        }
        let mid = (lo + hi) / 2;
        let l = make_bst(lo, mid);
        let r = make_bst(mid + 1, hi);
        let mut o = Obj::ctor(1, [l, r], 16);
        o.set_scalar_field(2, 0, mid);
        o.set_scalar_field(2, 8, mid * 7);
        o
    }

    fn rust_tree_walk(o: Ref<'_>) -> u64 {
        if o.obj_tag() == 0 {
            o.scalar_field::<u64>(0, 0)
        } else {
            rust_tree_walk(o.field(0)).wrapping_add(rust_tree_walk(o.field(1)))
        }
    }

    fn rust_bst_find(mut o: Ref<'_>, key: u64) -> u64 {
        loop {
            if o.is_scalar() {
                return 0;
            }
            let k = o.scalar_field::<u64>(2, 0);
            if key < k {
                o = o.field(0);
            } else if key > k {
                o = o.field(1);
            } else {
                return o.scalar_field::<u64>(2, 8);
            }
        }
    }

    fn rust_byte_scan(n: u64, acc: u64) -> u64 {
        let mut i = n;
        let mut a = acc;
        while i != 0 {
            let c = (i.wrapping_mul(2654435761) >> 24) & 0xff;
            if c == 32 || c == 9 {
                a = a.wrapping_add(1);
            } else {
                a = a.wrapping_add(c & 1);
            }
            i -= 1;
        }
        a
    }

    fn rust_tree_rebuild(o: Ref<'_>) -> Obj {
        if o.obj_tag() == 0 {
            let v = o.scalar_field::<u64>(0, 0);
            let mut n = Obj::ctor(0, [], 8);
            n.set_scalar_field(0, 0, v.wrapping_add(1));
            n
        } else {
            let l = rust_tree_rebuild(o.field(0));
            let r = rust_tree_rebuild(o.field(1));
            Obj::ctor(1, [l, r], 0)
        }
    }

    fn prog_byte_scan() -> Prog {
        let ops = vec![
            /* 0  */ Op::Val { x: 2, v: 0 },
            /* 1  */ Op::Bi2 { x: 3, bi: Bi::Eq(64), y: 0, z: 2, f: 0, n: 2 },
            /* 2  */ Op::CaseU { y: 3, t: 0, len: 2 },
            /* 3  */ Op::Ret { y: 1 },
            /* 4  */ Op::Val { x: 4, v: 2654435761 },
            /* 5  */ Op::Bi2 { x: 5, bi: Bi::Mul(64), y: 0, z: 4, f: 0, n: 2 },
            /* 6  */ Op::Val { x: 6, v: 24 },
            /* 7  */ Op::Bi2 { x: 5, bi: Bi::Shr(64), y: 5, z: 6, f: 0, n: 2 },
            /* 8  */ Op::Val { x: 8, v: 0xff },
            /* 9  */ Op::Bi2 { x: 7, bi: Bi::Land(64), y: 5, z: 8, f: 0, n: 2 },
            /* 10 */ Op::Val { x: 9, v: 32 },
            /* 11 */ Op::Bi2 { x: 3, bi: Bi::Eq(64), y: 7, z: 9, f: 0, n: 2 },
            /* 12 */ Op::CaseU { y: 3, t: 3, len: 2 },
            /* 13 */ Op::Val { x: 10, v: 9 },
            /* 14 */ Op::Bi2 { x: 3, bi: Bi::Eq(64), y: 7, z: 10, f: 0, n: 2 },
            /* 15 */ Op::CaseU { y: 3, t: 6, len: 2 },
            /* 16 */ Op::Val { x: 11, v: 1 },
            /* 17 */ Op::Bi2 { x: 13, bi: Bi::Add(64), y: 1, z: 11, f: 0, n: 2 },
            /* 18 */ Op::Jump { to: 22 },
            /* 19 */ Op::Val { x: 11, v: 1 },
            /* 20 */ Op::Bi2 { x: 5, bi: Bi::Land(64), y: 7, z: 11, f: 0, n: 2 },
            /* 21 */ Op::Bi2 { x: 13, bi: Bi::Add(64), y: 1, z: 5, f: 0, n: 2 },
            /* 22 */ Op::Val { x: 11, v: 1 },
            /* 23 */ Op::Bi2 { x: 12, bi: Bi::Sub(64), y: 0, z: 11, f: 0, n: 2 },
            /* 24 */ Op::TailSelf { a: 0, n: 2 },
        ];
        Prog {
            f: 0, ops,
            args: vec![0, 12, 1, 13],
            tables: vec![4, 3, NONE, 13, 16, NONE, 19, 16, NONE],
            np: 2,
            nvars: 14,
            erased: false,
        }
    }

    fn prog_tree_walk(fid: u32) -> Prog {
        let ops = vec![
            /* 0 */ Op::Case { y: 0, t: 0, len: 2 },
            /* 1 */ Op::SProj { x: 5, n: 0, off: 0, y: 0, sc: Sc::U64 },
            /* 2 */ Op::Ret { y: 5 },
            /* 3 */ Op::Proj { x: 1, i: 0, y: 0 },
            /* 4 */ Op::Proj { x: 2, i: 1, y: 0 },
            /* 5 */ Op::Fap { x: 3, f: fid, a: 0, n: 1 },
            /* 6 */ Op::Fap { x: 4, f: fid, a: 1, n: 1 },
            /* 7 */ Op::Bi2 { x: 5, bi: Bi::Add(64), y: 3, z: 4, f: 0, n: 2 },
            /* 8 */ Op::Ret { y: 5 },
        ];
        Prog {
            f: 0, ops,
            args: vec![1, 2],
            tables: vec![1, 3, NONE],
            np: 1,
            nvars: 6,
            erased: false,
        }
    }

    fn prog_bst_find() -> Prog {
        let ops = vec![
            /* 0  */ Op::Case { y: 0, t: 0, len: 2 },
            /* 1  */ Op::Val { x: 5, v: 0 },
            /* 2  */ Op::Ret { y: 5 },
            /* 3  */ Op::SProj { x: 2, n: 2, off: 0, y: 0, sc: Sc::U64 },
            /* 4  */ Op::Bi2 { x: 3, bi: Bi::Lt(64), y: 1, z: 2, f: 0, n: 2 },
            /* 5  */ Op::CaseU { y: 3, t: 3, len: 2 },
            /* 6  */ Op::Proj { x: 4, i: 0, y: 0 },
            /* 7  */ Op::TailSelf { a: 0, n: 1 },
            /* 8  */ Op::Bi2 { x: 3, bi: Bi::Lt(64), y: 2, z: 1, f: 0, n: 2 },
            /* 9  */ Op::CaseU { y: 3, t: 6, len: 2 },
            /* 10 */ Op::Proj { x: 4, i: 1, y: 0 },
            /* 11 */ Op::TailSelf { a: 0, n: 1 },
            /* 12 */ Op::SProj { x: 5, n: 2, off: 8, y: 0, sc: Sc::U64 },
            /* 13 */ Op::Ret { y: 5 },
        ];
        Prog {
            f: 0, ops,
            args: vec![0, 4],
            tables: vec![1, 3, NONE, 8, 6, NONE, 12, 10, NONE],
            np: 2,
            nvars: 6,
            erased: false,
        }
    }

    fn prog_tree_rebuild(fid: u32) -> Prog {
        let ops = vec![
            /* 0  */ Op::Case { y: 0, t: 0, len: 2 },
            /* 1  */ Op::SProj { x: 6, n: 0, off: 0, y: 0, sc: Sc::U64 },
            /* 2  */ Op::Val { x: 7, v: 1 },
            /* 3  */ Op::Bi2 { x: 6, bi: Bi::Add(64), y: 6, z: 7, f: 0, n: 2 },
            /* 4  */ Op::Ctor { x: 5, cidx: 0, size: 0, scalar: 8, a: 0 },
            /* 5  */ Op::SSet { x: 5, n: 0, off: 0, y: 6, sc: Sc::U64 },
            /* 6  */ Op::Ret { y: 5 },
            /* 7  */ Op::Proj { x: 1, i: 0, y: 0 },
            /* 8  */ Op::Proj { x: 2, i: 1, y: 0 },
            /* 9  */ Op::Fap { x: 3, f: fid, a: 2, n: 1 },
            /* 10 */ Op::Fap { x: 4, f: fid, a: 3, n: 1 },
            /* 11 */ Op::Ctor { x: 5, cidx: 1, size: 2, scalar: 0, a: 0 },
            /* 12 */ Op::Ret { y: 5 },
        ];
        Prog {
            f: 0, ops,
            args: vec![3, 4, 1, 2],
            tables: vec![1, 7, NONE],
            np: 1,
            nvars: 8,
            erased: false,
        }
    }

    fn install_prog(rt: &mut Rt<DummyHost>, name: &str, prog: Prog) -> (u32, &'static Prog) {
        let fid = rt.fun_id_of(crate::name::mk_str(Obj::<crate::views::Name>::anonymous_impl(), name).borrow());
        let np = prog.np;
        let p: &'static Prog = Box::leak(Box::new(prog));
        rt.fns[fid as usize].head = Some(DeclHead::new(
            rt.fns[fid as usize].name,
            (0..np).map(|x| Param { x, borrow: true, ty: Ty::U64 }).collect(),
            Ty::U64,
            None,
        ).into());
        rt.fns[fid as usize].kind = Kind::Ir;
        rt.fns[fid as usize].code = Some(p);
        rt.entry[fid as usize] = Entry::Ir(p);
        (fid, p)
    }

    fn run_mode(opt: &str, compact: u8) {
        let mut rt = Rt::new(DummyHost);
        let (f_scan, p_scan) = install_prog(&mut rt, "bench_byte_scan", prog_byte_scan());
        let f_walk_id = rt.fun_id_of(crate::name::mk_str(Obj::<crate::views::Name>::anonymous_impl(), "bench_tree_walk").borrow());
        let (f_walk, p_walk) = install_prog(&mut rt, "bench_tree_walk", prog_tree_walk(f_walk_id));
        let (f_bst, p_bst) = install_prog(&mut rt, "bench_bst_find", prog_bst_find());
        let f_reb_id = rt.fun_id_of(crate::name::mk_str(Obj::<crate::views::Name>::anonymous_impl(), "bench_tree_rebuild").borrow());
        let (f_reb, p_reb) = install_prog(&mut rt, "bench_tree_rebuild", prog_tree_rebuild(f_reb_id));

        if opt != "interp" {
            rt.jit = Some(Jit::new_with_compact::<DummyHost>(opt, 1, None, true, compact));
            for (f, p) in [(f_scan, p_scan), (f_walk, p_walk), (f_bst, p_bst), (f_reb, p_reb)] {
                let _ = rt.maybe_jit_compile(f, p);
            }
        }
        let comp_us: Vec<(String, u64, usize)> = rt.jit.as_ref().map(|j| j.compile_times_us.clone()).unwrap_or_default();

        // Warmup 1 call each
        let tree = make_tree(12, 1);
        let tw = tree.borrow().addr() as u64;
        let bst = make_bst(0, 4095);
        let bw = bst.borrow().addr() as u64;
        let tree11 = make_tree(11, 1);
        let tw11 = tree11.borrow().addr() as u64;

        let exp_scan = rust_byte_scan(100_000, 0);
        let exp_walk = rust_tree_walk(tree.borrow());
        assert_eq!(rt.call(f_scan, &[100_000, 0]).unwrap(), exp_scan);
        assert_eq!(rt.call(f_walk, &[tw]).unwrap(), exp_walk);
        assert_eq!(rt.call(f_bst, &[bw, 1234]).unwrap(), rust_bst_find(bst.borrow(), 1234));

        let t0 = Instant::now();
        let mut s1 = 0u64;
        for _ in 0..50 { s1 ^= rt.call(f_scan, &[100_000, 0]).unwrap(); }
        let dt_scan = t0.elapsed().as_secs_f64() * 1e6 / 50.0;

        let t0 = Instant::now();
        let mut s2 = 0u64;
        for _ in 0..200 { s2 ^= rt.call(f_walk, &[tw]).unwrap(); }
        let dt_walk = t0.elapsed().as_secs_f64() * 1e6 / 200.0;

        let t0 = Instant::now();
        let mut s3 = 0u64;
        for k in 0..50_000u64 { s3 = s3.wrapping_add(rt.call(f_bst, &[bw, k & 4095]).unwrap()); }
        let dt_bst = t0.elapsed().as_secs_f64() * 1e6 / 50.0;

        let t0 = Instant::now();
        let mut s4 = 0u64;
        for _ in 0..100 {
            let res = rt.call(f_reb, &[tw11]).unwrap();
            let obj = unsafe { Obj::from_word(res) };
            s4 ^= obj.borrow().obj_tag() as u64;
            drop(obj);
        }
        let dt_reb = t0.elapsed().as_secs_f64() * 1e6 / 100.0;

        black_box((s1, s2, s3, s4));
        eprintln!(
            "{:14} | scan={:7.1}us  walk={:7.1}us  bst1k={:6.1}us  rebuild={:7.1}us | compile={}",
            format!("{opt}_c{compact}"), dt_scan, dt_walk, dt_bst, dt_reb,
            comp_us.iter().map(|(n, u, b)| format!("{}={}us/{}B", n.trim_start_matches("bench_"), u, b)).collect::<Vec<_>>().join(", ")
        );
    }

    #[test]
    #[ignore]
    fn bench_cranelift_micro() {
        let t0 = Instant::now();
        let mut s1 = 0u64;
        for _ in 0..50 { s1 ^= rust_byte_scan(black_box(100_000), 0); }
        let r_scan = t0.elapsed().as_secs_f64() * 1e6 / 50.0;

        let tree = make_tree(12, 1);
        let t0 = Instant::now();
        let mut s2 = 0u64;
        for _ in 0..200 { s2 ^= rust_tree_walk(black_box(tree.borrow())); }
        let r_walk = t0.elapsed().as_secs_f64() * 1e6 / 200.0;

        let bst = make_bst(0, 4095);
        let t0 = Instant::now();
        let mut s3 = 0u64;
        for k in 0..50_000u64 { s3 = s3.wrapping_add(rust_bst_find(black_box(bst.borrow()), k & 4095)); }
        let r_bst = t0.elapsed().as_secs_f64() * 1e6 / 50.0;

        let tree11 = make_tree(11, 1);
        let t0 = Instant::now();
        let mut s4 = 0u64;
        for _ in 0..100 {
            let o = rust_tree_rebuild(black_box(tree11.borrow()));
            s4 ^= o.borrow().obj_tag() as u64;
            drop(o);
        }
        let r_reb = t0.elapsed().as_secs_f64() * 1e6 / 100.0;
        black_box((s1, s2, s3, s4));
        eprintln!("rust_O3        | scan={:7.1}us  walk={:7.1}us  bst1k={:6.1}us  rebuild={:7.1}us", r_scan, r_walk, r_bst, r_reb);

        run_mode("interp", 0);
        run_mode("fast", 0);
        run_mode("fast", 1);
        run_mode("fast", 2);
        run_mode("none", 0);
        run_mode("none", 1);
        run_mode("none", 2);
        run_mode("speed", 0);
        run_mode("speed", 1);
        run_mode("speed", 2);
    }
}
