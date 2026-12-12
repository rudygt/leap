//! A build's modules on threads of the build process (`LEAP_BUILD_THREADS`, M2a): the publisher dispatches each ready
//! module to a thread of its own, over its state as sealed at the dispatch, in place of forking a lane's process for it.
use super::checkpoint::{Held, Stripe};
use super::driver::{Cx, Lent, ModuleLoop, ModuleShared};
use super::recovery::Recovery;
use leap_sys::generation::{Publisher, Shell, Snapshot};
use std::path::PathBuf;

/// Optional thread-count override from `LEAP_BUILD_THREADS` (alias for `LEAP_BUILD_LANES`).
/// Threads are always the default execution path; there is no opt-out to forked lanes.
pub(super) fn threads_override() -> Option<usize> {
    std::env::var("LEAP_BUILD_THREADS").ok().map(|n| {
        let count: usize = n.parse().expect("LEAP_BUILD_THREADS: a thread count");
        assert!(count > 0, "LEAP_BUILD_THREADS must be positive (threads are the default build path)");
        count
    })
}

/// Whether this build must use forked lanes instead of module threads.
/// Only `LEAP_WRITE_WATCH` needs forked lanes, because it proves copy-on-write isolation via
/// `mprotect(PROT_READ)` and `SIGSEGV` faults in forked child processes.
pub(super) fn use_fork_lanes() -> bool {
    !matches!(leap_sys::write_watch::mode(), leap_sys::write_watch::Mode::Off)
}

/// What the publisher sealed for a dispatch: read-only shells of its build context and held modules, its runtime,
/// and the thread-locals a lane re-layers, captured on its thread.
pub(super) struct Sealed {
    cx: Shell<Cx>,
    held: Shell<Held>,
    runtime: crate::elab::lean_meta::SealedRuntime,
    tokens: crate::parse::tokens::SealedTokens,
    hygiene: crate::elab::hygiene::Sealed,
    stx_tmpl: crate::elab::stx_tmpl::Sealed,
}

static DISPATCH_COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static DISPATCH_PUB_HEADS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static DISPATCH_PUB_TERM_ELAB: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static DISPATCH_PUB_TOKENS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static DISPATCH_PUB_SHELLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

pub(super) fn report_dispatch_stats() {
    use std::sync::atomic::Ordering::Relaxed;
    let n = DISPATCH_COUNT.load(Relaxed);
    let heads = DISPATCH_PUB_HEADS.load(Relaxed);
    let term_elab = DISPATCH_PUB_TERM_ELAB.load(Relaxed);
    let tokens = DISPATCH_PUB_TOKENS.load(Relaxed);
    let shells = DISPATCH_PUB_SHELLS.load(Relaxed);
    let total = heads + term_elab + tokens + shells;
    eprintln!(
        "[threads-dispatch] dispatches={n} pub_bytes={total} ({:.1} B/dispatch; heads={heads} term_elab={term_elab} tokens={tokens} shells={shells})",
        if n > 0 { total as f64 / n as f64 } else { 0.0 },
    );
}

/// The publisher's side of a dispatch, right before the seal that makes what it captures part of the generation.
pub(super) fn capture(publisher: &Publisher, cx: &mut Cx, held: &Held) -> Sealed {
    use std::sync::atomic::Ordering::Relaxed;
    let _shared = leap_sys::allocator::enter_zygote_shared();
    let (runtime, heads_b, term_elab_b) = crate::elab::lean_meta::seal_runtime(publisher, &mut cx.e);
    let p_tok0 = leap_sys::allocator::pub_used_bytes();
    let tokens = crate::parse::tokens::TokenStr::seal();
    let p_tok1 = leap_sys::allocator::pub_used_bytes();
    let cx_shell = publisher.snapshot(&*cx);
    let held_shell = publisher.snapshot(held);
    let p_sh1 = leap_sys::allocator::pub_used_bytes();
    DISPATCH_COUNT.fetch_add(1, Relaxed);
    DISPATCH_PUB_HEADS.fetch_add(heads_b, Relaxed);
    DISPATCH_PUB_TERM_ELAB.fetch_add(term_elab_b, Relaxed);
    DISPATCH_PUB_TOKENS.fetch_add(p_tok1.saturating_sub(p_tok0), Relaxed);
    DISPATCH_PUB_SHELLS.fetch_add(p_sh1.saturating_sub(p_tok1), Relaxed);
    Sealed {
        cx: cx_shell,
        held: held_shell,
        runtime,
        tokens,
        hygiene: crate::elab::hygiene::seal(),
        stx_tmpl: crate::elab::stx_tmpl::seal(),
    }
}

/// A module dispatched to a thread: the lane it takes the place of, the module, its kernel session, and the sealed
/// state it builds over.
pub(super) struct Dispatch {
    pub(super) lane: usize,
    pub(super) lanes: usize,
    pub(super) module: usize,
    pub(super) kernel: Option<String>,
    /// The lane's recovery directory, its output directory, and the build's checkpoints.
    pub(super) work: PathBuf,
    pub(super) out: PathBuf,
    pub(super) checkpoints: PathBuf,
    pub(super) save_learning: bool,
    pub(super) sealed_pub_end: usize,
    pub(super) sealed: Snapshot<Sealed>,
}

impl Cx {
    /// A module's build context over the publisher's sealed one, writing to `out`, for module `m` (stock's `stock`-th).
    fn view(sealed: &'static Cx, out: PathBuf, m: &str, stock: usize) -> Cx {
        assert!(sealed.parser_boot.is_none(), "a parser bootstrap at the seal");
        Cx {
            e: crate::elab::Elab::view(&sealed.e),
            ps: Lent::new(crate::parse::parsers::Parsers::view(&sealed.ps)),
            parser_boot: None,
            export: crate::parse::state::Export::view(&sealed.export),
            unloaded: sealed.unloaded.clone(),
            reference: sealed.reference.as_ref().map(|r| r.for_module(m, stock)),
            set_renamed: sealed.set_renamed.clone(),
            set_renamed_stock: sealed.set_renamed_stock.clone(),
            renamed: crate::shared::LaneMap::view(&sealed.renamed),
            stock_ir_heads: Default::default(),
            stock_oleans: Default::default(),
            stock_auxiliaries: Default::default(),
            out,
            artifacts: super::artifacts::Artifacts::view(&sealed.artifacts),
        }
    }
}

/// A value the publisher made, as the module thread's own: a copy in the module's arena. The publisher's stays in its
/// heap, which no module thread frees into.
fn adopt<T: Clone>(value: T) -> T {
    let own = value.clone();
    std::mem::forget(value);
    own
}

/// Releases a module thread's blocking workers, TLS caches, overlay handles, and file mappings in reverse
/// dependency order once its runtime and build context have dropped, including on unwind.
struct ModuleReleaseGuard<'a> {
    workers: &'a lean_rt::tasks::ModuleWorkers,
    overlay: &'a lean_rt::obj::ModuleOverlay,
}

impl Drop for ModuleReleaseGuard<'_> {
    fn drop(&mut self) {
        self.workers.drain();
        crate::elab::lean_meta::clear_module_tls();
        lean_rt::prims::io::set_module_stripe(None);
        self.overlay.drain();
        crate::env::clear_module_mapped_tls();
    }
}

thread_local! {
    static MODULE_FAULT: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Record a recoverable module fault on the current module thread (works even under `panic = "abort"`).
pub(super) fn record_module_fault(msg: String) {
    let _host = leap_sys::allocator::enter_process_heap();
    MODULE_FAULT.with(|f| *f.borrow_mut() = Some(msg));
}

fn take_module_fault() -> Option<String> {
    MODULE_FAULT.with(|f| f.borrow_mut().take())
}

/// Build the dispatched module on the calling thread, which works for it (its arena, workers and overlay entered).
pub(super) fn run(
    d: Dispatch,
    shared: &ModuleShared<'_>,
    workers: &lean_rt::tasks::ModuleWorkers,
    overlay: &lean_rt::obj::ModuleOverlay,
) {
    let Dispatch { lane, lanes, module, kernel, work, out, checkpoints, save_learning, sealed_pub_end: _, sealed } = d;
    let (kernel, work, out, checkpoints) = (kernel.map(adopt), adopt(work), adopt(out), adopt(checkpoints));
    sealed.enter(|s| {
        lean_rt::prims::io::set_module_stripe(Some((lane, lanes)));
        let _release = ModuleReleaseGuard { workers, overlay };
        crate::parse::tokens::TokenStr::enter_module(&s.tokens);
        crate::elab::hygiene::enter_module(&s.hygiene);
        crate::elab::stx_tmpl::enter_module(&s.stx_tmpl);
        let _runtime = crate::elab::lean_meta::install_module_runtime(&s.runtime);
        crate::elab::lean_meta::count_inherited_images();
        if save_learning {
            crate::elab::lean_meta::begin_learning();
        }
        let layout = shared.layout;
        let mut cx = Cx::view(s.cx.get(), out.clone(), &layout.names[module], layout.stock[module]);
        let mut held = Held::view(s.held.get());
        let startup = crate::instr::count_with_workers();
        let startup_cycles = crate::instr::cycles_with_workers();
        let mut kernel_setup = 0;
        if let Some(name) = kernel {
            let kernel_start = crate::instr::count_with_workers();
            let mut kernel = match crate::kernel::worker::BuildKernel::connect(&name) {
                Ok(k) => k,
                Err(reason) => {
                    record_module_fault(format!("{}: {reason}", crate::kernel::worker::LOST_IDLE));
                    return;
                }
            };
            let extra = std::mem::take(&mut cx.e.m.kernel_lane_extra);
            let modules = cx.e.m.modules.as_ref().expect("the build's modules");
            for entry in &extra {
                let &(k, ref at, from_cache) = *entry;
                let native = cx.artifacts.native(k, modules);
                let res = if from_cache { kernel.import_cached_section(native, at.clone()) } else { kernel.import_section(native, at.clone()) };
                if let Err(reason) = res {
                    record_module_fault(format!("{}: replaying pending kernel import: {reason}", crate::kernel::worker::LOST_IDLE));
                    return;
                }
            }
            cx.e.m.kernel = Some(kernel);
            kernel_setup = crate::instr::count_with_workers() - kernel_start;
        }
        let stripe = Stripe::lane(checkpoints, lane, lanes);
        let plan = stripe.forked(layout, module, &held.present_all());
        super::driver::build_modules(ModuleLoop {
            shared,
            cx,
            held: &mut held,
            kernel_setup,
            lane: Some(plan),
            memory: None,
            out: &out,
            recovery: Recovery::at(work),
            save_lane_learning: save_learning,
            startup,
            startup_cycles,
            stripe: Some(stripe),
            watch_guard: None,
        });
    });
}

/// A module thread the publisher runs: its lane, the pipe the thread writes a byte to when done with its module, and
/// the module's arena, which outlives the thread.
pub(super) struct ModuleThread<'scope> {
    pub(super) lane: usize,
    pub(super) handle: std::thread::ScopedJoinHandle<'scope, leap_sys::allocator::ModuleOutcome<()>>,
    pub(super) done: std::io::PipeReader,
    pub(super) arena: std::sync::Arc<leap_sys::allocator::ModuleArena>,
}

/// Start a thread for dispatch `d`, in `scope`.
pub(super) fn spawn<'scope, 'env>(scope: &'scope std::thread::Scope<'scope, 'env>, d: Dispatch, shared: &'env ModuleShared<'env>)
    -> ModuleThread<'scope>
{
    let lane = d.lane;
    let arena = std::sync::Arc::new(leap_sys::allocator::ModuleArena::acquire().expect("a module arena"));
    let (done, mut done_write) = std::io::pipe().expect("a module thread's pipe");
    let in_arena = arena.clone();
    let handle = std::thread::Builder::new()
        .name(format!("module {}", d.module))
        .stack_size(crate::stack::STACK_BYTES)
        .spawn_scoped(scope, move || {
            let _ = lean_rt::prims::io::take_module_exit_code();
            let _ = take_module_fault();
            let res = in_arena.run_catching_outcome(|| {
                let overlay = std::sync::Arc::new(lean_rt::obj::ModuleOverlay::new_at(d.sealed_pub_end));
                let workers = std::sync::Arc::new(lean_rt::tasks::ModuleWorkers::new(in_arena.clone(), overlay.clone()));
                let _workers = workers.enter();
                let _overlay = overlay.enter();
                run(d, shared, &workers, &overlay);
            });
            let res = if let Some(code) = lean_rt::prims::io::take_module_exit_code() {
                leap_sys::allocator::ModuleOutcome::Exit(code)
            } else if let Some(msg) = take_module_fault() {
                leap_sys::allocator::ModuleOutcome::Panic(msg)
            } else {
                res
            };
            std::io::Write::write_all(&mut done_write, b"1").expect("tell the publisher a module is done");
            res
        })
        .expect("start a module thread");
    ModuleThread { lane, handle, done, arena }
}
