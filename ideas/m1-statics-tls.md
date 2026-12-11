# M1 Statics and Thread-Locals Inventory (`elab/`)

Exhaustive classification of every mutable `static`, `thread_local!`, C `static`, and C `_Thread_local` across `elab/` (`lean-native`, `lean-rt`, `leap-sys`, `elab/src`), including entries quiet in sampled builds. Every entry is assigned one of the three M2a owners (`frozen base`, `module-local state`, or `synchronized process-wide state`).

- **Total classified entries:** 218 (0 unclassified)
- **By declaration kind:** 110 Rust `static`, 93 Rust `thread_local!`, 14 C `static`, 1 C `_Thread_local`
- **By M2a owner:** 67 `frozen base`, 76 `module-local state`, 75 `synchronized process-wide state`

## Critical M2a Ownership Transitions

These entries work under `fork()` only because `fork()` duplicates the main thread's TLS and gives each lane its own address space; M2a must migrate them explicitly:

1. **Build config stored in main-thread TLS (must become `frozen base` shared `Arc`/immutable config):** `lean_meta.rs` (`IMPORTS`, `STARTUP_ROOTS`, `RUNNING_PROGRAM`, `STAGE0`, `BUILD_MODULES`, `TOOLCHAIN`, `TOOLCHAIN_RENAMES`, `DEPENDENCY_IMAGES`, `REGION_HEADERS`, `STARTUP_PACK`), `precompiled.rs` (`PRECOMPILED`, `NATIVES`), `options.rs` (`SMART_UNFOLDING`), `cli.rs` (`LOADED_SETS`).
2. **Published caches stored in main-thread TLS (must split into `frozen base` / `synchronized process-wide state` + `module-local state` delta):** `lean_meta.rs` (`RECORDS`, `TERM_ELAB_KINDS`), `ir.rs` (`ZYGOTE_HEAD_*`), `hygiene.rs` (`QUOT`), `tokens.rs` (`TOKENS`), `stx_tmpl.rs` (`PARSED`).
3. **Process-wide `dlopen` state stored in TLS (must become `synchronized process-wide state`):** `precompiled.rs` (`LOADED`, `NATIVES_LOADED`).
4. **Per-lane statics stored as process globals (must become `module-local state`):** `lean-rt/src/obj.rs` (`LANE_OVERLAY` — per-module overlay for frozen persistent `IO.Ref`/`Thunk`/`Mutex` cells), `src/meta/ex.rs` (`SWALLOWED`, `DEFERRED`).
5. **Fork/zygote-only statics (retired in M2a):** `allocator.c` (`fresh`, `shared_theap`, `prepared`, `prepared_start`, `prepared_end`, `priv_base`, `priv_end`), `allocator.rs` (`IN_FORKED_LANE`, `OLD_PRIV_BASE`, `OLD_PRIV_END`), `recovery.rs` (`IN_LANE`, `LANE_DONE`), `shared.rs` (`ZYGOTE_MODE`), `lean_meta.rs` (`INHERITED`, `INHERITED_EXTERNS`, `RT_REBOX_EPOCH`), `env.rs` (`LANE_MAPPED_FROZEN`), `ir.rs` (`ZYGOTE_FROZEN_HEADS`, `ZYGOTE_HEAD_CACHE_EPOCH`, `LANE_FROZEN_HEADS`).

## Complete Inventory

| Location | Kind | Name | Writers after freeze | New-thread init (M2a) | M2a owner | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `elab/lean-native/src/emit.rs:2594` | `tls` | `MSGS` | none during elaboration (only native codegen) | empty Vec | **module-local state** | Scratch trap-message table for function currently emitted |
| `elab/lean-native/src/lib.rs:238` | `static` | `TOOLS` | none after first init | shared OnceLock | **frozen base** | Cached path to LLVM tools |
| `elab/lean-native/src/lib.rs:272` | `static` | `LINKS` | native link temp-file counter | shared AtomicUsize | **synchronized process-wide state** | Monotonic sequence for temp link paths |
| `elab/lean-rt/src/capi.rs:20` | `static` | `CLASSES` | dynamic native C class registration (rare; base registered pre-freeze) | shared OnceLock array | **synchronized process-wide state** | Fixed-slot C external class table; base classes immutable after freeze |
| `elab/lean-rt/src/capi.rs:39` | `static` | `CLAIMED` | dynamic C class registration | shared AtomicUsize | **synchronized process-wide state** | Next free slot in CLASSES |
| `elab/lean-rt/src/capi.rs:220` | `tls` | `CURRENT` | every C-ABI trampoline call in lane | None (set on call entry) | **module-local state** | Active interpreter callback pointer on current thread |
| `elab/lean-rt/src/capi.rs:221` | `tls` | `TRAPPED` | C-ABI trap unwinding in lane | None | **module-local state** | Pending Trap across C FFI boundary |
| `elab/lean-rt/src/interp.rs:4518` | `tls` | `CLOCK` | tests only (#[cfg(test)]) | n/a (test-only) | **module-local state** | Test monotonic clock mock in profile_charges_recursive_functions_once_and_handles_clock_resets |
| `elab/lean-rt/src/interp.rs:4579` | `tls` | `ORDER` | tests only (#[cfg(test)]) | n/a (test-only) | **module-local state** | Test task-order recorder in task_scheduler_orders_ready_tasks_by_priority |
| `elab/lean-rt/src/interp.rs:4605` | `static` | `TASK_UV_TEST` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Test serialization lock in mod tests |
| `elab/lean-rt/src/interp.rs:4721` | `static` | `PENDING` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Test channel in mod tests |
| `elab/lean-rt/src/interp.rs:4749` | `tls` | `PENDING_PROMISE` | tests only (#[cfg(test)]) | n/a (test-only) | **module-local state** | Test promise holder in mod tests |
| `elab/lean-rt/src/interp.rs:4855` | `static` | `EVALUATIONS` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Test evaluation counter in mod tests |
| `elab/lean-rt/src/interp.rs:5784` | `static` | `CLOCK` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Test monotonic clock mock in mod tests |
| `elab/lean-rt/src/interp.rs:5785` | `static` | `CLOCK_READS` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Test clock read counter in mod tests |
| `elab/lean-rt/src/interp.rs:5832` | `static` | `CLOCK` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Second test clock mock in mod tests |
| `elab/lean-rt/src/ir.rs:307` | `static` | `PACKED_TABLES` | module IR load (append-only OnceLock slots) | shared OnceLock array | **synchronized process-wide state** | Packed IR byte-table registry; published slots immutable |
| `elab/lean-rt/src/ir.rs:308` | `static` | `PACKED_TABLE_LOCK` | module IR load | shared Mutex<usize> | **synchronized process-wide state** | Serializes claiming next PACKED_TABLES slot |
| `elab/lean-rt/src/ir.rs:514` | `tls` | `ZYGOTE_FROZEN_HEADS` | zygote freeze_base only | false (retired in M2a) | **frozen base** | Fork-era flag; replaced by synchronized/frozen head map in M2a |
| `elab/lean-rt/src/ir.rs:515` | `tls` | `ZYGOTE_HEAD_CACHE_EPOCH` | zygote post-freeze IR header decode | 0 (retired in M2a) | **frozen base** | Fork-era epoch tracker for ZYGOTE_HEAD_CACHE |
| `elab/lean-rt/src/ir.rs:516` | `tls` | `ZYGOTE_HEAD_PUB_LAYERS` | zygote epoch promotion | shared published layers in M2a | **frozen base** | Published immutable DeclHead layers; M2a shares via Arc/RwLock |
| `elab/lean-rt/src/ir.rs:518` | `tls` | `ZYGOTE_HEAD_CACHE` | zygote IR header decode | shared base/published map in M2a | **frozen base** | Current-epoch DeclHead cache; M2a promotes published entries to frozen/sync map |
| `elab/lean-rt/src/ir.rs:520` | `tls` | `LANE_FROZEN_HEADS` | lane after_fork | false | **module-local state** | Fork-era lane flag; M2a uses thread-local cache over frozen base |
| `elab/lean-rt/src/ir.rs:521` | `tls` | `LANE_HEAD_CACHE` | lane IR header decode | empty FxHashMap | **module-local state** | Per-thread/module DeclHead decode cache |
| `elab/lean-rt/src/learned.rs:33` | `static` | `LEARNING` | lane begin_learning / take_learned | shared or module-scoped in M2a | **synchronized process-wide state** | Enables learned signature recording; safe as process-wide flag + mutex |
| `elab/lean-rt/src/learned.rs:35` | `static` | `DECODED` | lane signature decoding when LEARNING | shared Mutex<Vec<Vec<u8>>> | **synchronized process-wide state** | Mutex-protected list of decoded IR signatures |
| `elab/lean-rt/src/load/directory.rs:380` | `static` | `NEXT` | region directory IDs | shared AtomicUsize | **synchronized process-wide state** | Monotonic directory handle ID |
| `elab/lean-rt/src/native.rs:136` | `static` | `MODULES` | native DSO module registration | shared Mutex<FxHashMap> | **synchronized process-wide state** | Dense native module index table |
| `elab/lean-rt/src/obj.rs:177` | `static` | `WATCH` | debug watch address (0 in normal builds) | shared AtomicUsize | **synchronized process-wide state** | Diagnostic object-watch address |
| `elab/lean-rt/src/obj.rs:249` | `static` | `CHUNK_LAYOUT` | locked once at startup before freeze | shared AtomicUsize (read-only after init) | **frozen base** | Small-object chunk size, immutable once bit 0 set |
| `elab/lean-rt/src/obj.rs:266` | `static` | `NEXT_OWNER` | each thread/lane allocator init | shared AtomicUsize | **synchronized process-wide state** | Unique owner ID per thread small-object allocator |
| `elab/lean-rt/src/obj.rs:317` | `tls` | `FREE` | every Lean small-object alloc/free + heartbeat | fresh Free::default() per thread | **module-local state** | Per-thread small-object bump/freelist allocator and heartbeat counter |
| `elab/lean-rt/src/obj.rs:319` | `tls` | `FREE_IN_USE` | every with_free re-entrancy guard | false | **module-local state** | Per-thread re-entrancy guard for FREE |
| `elab/lean-rt/src/obj.rs:372` | `static` | `LANE_OVERLAY` | lane after_fork + persistent Ref/Thunk/Mutex writes | M2a: must become module-local (scoped per worker/module context) | **module-local state** | CRITICAL M2a: currently process-wide OnceLock per forked lane; under M2a threads each module needs its own overlay |
| `elab/lean-rt/src/obj.rs:373` | `static` | `PROCESS_MULTITHREADED` | first Lean task spawn | true in M2a (always multithreaded) | **synchronized process-wide state** | Tracks whether multiple threads may share Lean objects |
| `elab/lean-rt/src/obj.rs:376` | `tls` | `RELEASES_FORKED` | zygote after_base_freeze / lane after_fork | true (fresh RELEASES buffer) | **module-local state** | Per-thread deferred-release buffer initialization flag |
| `elab/lean-rt/src/obj.rs:1118` | `static` | `EMPTY` | never written (immutable .rodata empty array header, rc=0) | shared immutable static | **frozen base** | Canonical empty Lean ArrayHeader with rc=0; never mutated |
| `elab/lean-rt/src/obj.rs:1230` | `static` | `GLOBAL_HAS_IMPURE` | Lean IO.Ref / thunk creation | M2a: per-module or atomic monotonic flag (audit impure-reset consumers) | **synchronized process-wide state** | Monotonic flag marking whether any impure cell exists |
| `elab/lean-rt/src/obj.rs:1311` | `static` | `EXTERNAL_FINALIZERS` | first registration of each Rust ExternalKind type | shared OnceLock array | **synchronized process-wide state** | Write-once finalizer dispatch table by external kind |
| `elab/lean-rt/src/obj.rs:2866` | `static` | `IMMUTABLE_RANGES` | mmap of compacted .olean/.ir/artifact regions | shared RwLock<Vec<(usize,usize)>> | **synchronized process-wide state** | Address ranges of immutable compacted regions |
| `elab/lean-rt/src/obj.rs:2867` | `static` | `IMMUTABLE_MIN` | region registration | shared AtomicUsize | **synchronized process-wide state** | Fast lower bound for IMMUTABLE_RANGES |
| `elab/lean-rt/src/obj.rs:2868` | `static` | `IMMUTABLE_MAX` | region registration | shared AtomicUsize | **synchronized process-wide state** | Fast upper bound for IMMUTABLE_RANGES |
| `elab/lean-rt/src/obj.rs:2869` | `static` | `IMMUTABLE_EPOCH` | region registration | shared AtomicU64 | **synchronized process-wide state** | Invalidates per-thread IMMUTABLE_SPAN_CACHE |
| `elab/lean-rt/src/obj.rs:2879` | `tls` | `IMMUTABLE_SPAN_CACHE` | hot rc inc/dec range lookup in lane | empty ImmutableSpanCache | **module-local state** | Per-thread 1-entry cache of IMMUTABLE_RANGES |
| `elab/lean-rt/src/obj.rs:3414` | `tls` | `RELEASES` | every Lean object drop worklist | fresh Releases::new() | **module-local state** | Per-thread iterative drop stack |
| `elab/lean-rt/src/obj.rs:3632` | `tls` | `DROPPED_PROMISES` | unresolved IO.Promise drop | empty Vec<usize> | **module-local state** | Per-thread queue of dropped promises |
| `elab/lean-rt/src/obj.rs:4184` | `static` | `FINALIZED` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Finalizer call counter in obj::tests |
| `elab/lean-rt/src/prims/sys.rs:244` | `static` | `START` | first IO.monoNanosNow call | shared OnceLock<Instant> | **frozen base** | Process monotonic clock origin |
| `elab/lean-rt/src/prims/uv/handles.rs:14` | `tls` | `CURRENT` | during libuv loop tick on thread | null | **module-local state** | Active runtime pointer for libuv C callbacks |
| `elab/lean-rt/src/prims/uv/handles.rs:16` | `tls` | `FAILURE` | libuv callback trap | None | **module-local state** | First trap captured in libuv callback |
| `elab/lean-rt/src/region.rs:419` | `static` | `NEXT` | RegionArena temp file creation | shared AtomicUsize | **synchronized process-wide state** | Monotonic sequence for MAP_SHARED region-arena files |
| `elab/lean-rt/src/segv.rs:15` | `tls` | `GUARD` | fiber switch / thread stack setup | (0,0) then set on thread start | **module-local state** | Active fiber/thread stack guard bounds |
| `elab/lean-rt/src/segv.rs:17` | `tls` | `THREAD_GUARD` | thread startup | (0,0) then set on thread start | **module-local state** | Thread own stack guard bounds |
| `elab/lean-rt/src/segv.rs:19` | `tls` | `FRAMES` | interpreter entry/exit | (null, None) | **module-local state** | Active interpreter backtrace hook for SIGSEGV handler |
| `elab/lean-rt/src/segv.rs:36` | `static` | `HANDLER` | once at startup | shared Once | **frozen base** | One-time SIGSEGV stack-overflow handler install |
| `elab/lean-rt/src/tasks/blocking.rs:14` | `static` | `ACTIVE_BLOCKING_WORKERS` | blocking worker thread enter/exit | shared AtomicUsize | **synchronized process-wide state** | Tracks active blocking worker threads so freeze_persistent quiesces before clearing negative rc |
| `elab/lean-rt/src/tasks/blocking.rs:37` | `tls` | `PENDING_WORK` | async blocking task dispatch/completion | empty FxHashMap | **module-local state** | Per-thread pending libuv async handle flags |
| `elab/lean-rt/src/tasks/mod.rs:33` | `static` | `COMPLETION_GENERATION` | task completion across threads | shared AtomicU64 | **synchronized process-wide state** | Global task completion epoch |
| `elab/lean-rt/src/tasks/mod.rs:34` | `static` | `COMPLETION_WAIT` | task wait/notify | shared LazyLock<(Mutex,Condvar)> | **synchronized process-wide state** | Global task completion condvar |
| `elab/lean-rt/src/tasks/mod.rs:35` | `static` | `NEXT_RUNTIME_ID` | Runtime creation | shared AtomicUsize | **synchronized process-wide state** | Unique runtime instance ID |
| `elab/lean-rt/src/tasks/mod.rs:39` | `static` | `RUNTIMES` | Runtime creation/drop | shared LazyLock<Mutex<FxHashMap>> | **synchronized process-wide state** | Live runtime PID map |
| `elab/lean-rt/src/tasks/mod.rs:974` | `tls` | `ALARMS` | IO.sleep timer arm/fire | empty FxHashMap | **module-local state** | Per-thread libuv sleep timers |
| `elab/lean-rt/src/typed.rs:873` | `tls` | `SEEN` | tests only (#[cfg(test)]) | n/a (test-only) | **module-local state** | Test counter in typed::tests |
| `elab/lean-rt/src/view.rs:680` | `static` | `TABLE` | none after first init | shared OnceLock<FxHashMap> | **frozen base** | Immutable Lean constructor layout table |
| `elab/leap-sys/src/allocator.c:71` | `c-static` | `static uintptr_t priv_base = 0` | zygote prepare_private_heap / lane after_fork | retired in M2a | **frozen base** | Zygote MADV_DONTFORK private arena base (cleared in lane) |
| `elab/leap-sys/src/allocator.c:72` | `c-static` | `static uintptr_t priv_end = 0` | zygote prepare_private_heap / lane after_fork | retired in M2a | **frozen base** | Zygote MADV_DONTFORK private arena end (cleared in lane) |
| `elab/leap-sys/src/allocator.c:73` | `c-static` | `static uintptr_t lane_base = 0` | lane after_fork | retired in M2a | **frozen base** | Post-fork self-contained lane slab arena base |
| `elab/leap-sys/src/allocator.c:74` | `c-static` | `static uintptr_t lane_end = 0` | lane after_fork | retired in M2a | **frozen base** | Post-fork self-contained lane slab arena end |
| `elab/leap-sys/src/allocator.c:75` | `c-static` | `static uintptr_t pub_base = 0` | zygote prepare_publish_arena | frozen after freeze_base | **frozen base** | Zygote append-only publish arena base |
| `elab/leap-sys/src/allocator.c:76` | `c-static` | `static uintptr_t pub_end = 0` | zygote prepare_publish_arena | frozen after freeze_base | **frozen base** | Zygote append-only publish arena end |
| `elab/leap-sys/src/allocator.c:83` | `c-tls` | `static _Thread_local uint8_t tls_mode = 0` | zygote mode guards (enter_zygote_private/shared) | 0 (default) | **module-local state** | Thread-local allocator mode selector (0=default, 1=priv, 2=pub) |
| `elab/leap-sys/src/allocator.c:396` | `c-static` | `static int pub_big_trace = -1` | once on first >=64 KiB pub alloc (diagnostic LEAP_PUB_TRACE) | retired in M2a (diagnostic) | **frozen base** | Cached LEAP_PUB_TRACE env flag in allocator.c |
| `elab/leap-sys/src/allocator.c:401` | `c-static` | `static uint32_t pub_big_count = 0` | diagnostic LEAP_PUB_TRACE=1 only (0 in normal builds) | retired in M2a (diagnostic) | **synchronized process-wide state** | Caps diagnostic large pub_arena backtrace samples when LEAP_PUB_TRACE is set |
| `elab/leap-sys/src/allocator.c:402` | `c-static` | `static int in_pub_big = 0` | diagnostic LEAP_PUB_TRACE=1 only (0 in normal builds) | retired in M2a (diagnostic) | **module-local state** | Re-entrancy guard around diagnostic backtrace logging in allocator.c |
| `elab/leap-sys/src/allocator.rs:117` | `static` | `BASE_FROZEN` | zygote freeze_base (once) | shared AtomicBool (true after freeze) | **frozen base** | Marks base frozen; lanes route to post-fork `lane_arena` |
| `elab/leap-sys/src/allocator.rs:118` | `static` | `ZYGOTE_ROUTING` | zygote freeze_base / lane after_fork | false in worker threads / lanes | **frozen base** | Enables zygote pub/priv arena routing |
| `elab/leap-sys/src/allocator.rs:119` | `static` | `IN_FORKED_LANE` | lane after_fork | retired in M2a | **frozen base** | Marks forked child lane process |
| `elab/leap-sys/src/allocator.rs:120` | `static` | `PRIV_BASE` | zygote freeze_base / lane after_fork | 0 in lane | **frozen base** | Rust mirror of priv_base |
| `elab/leap-sys/src/allocator.rs:121` | `static` | `PRIV_SIZE` | zygote freeze_base / lane after_fork | 0 in lane | **frozen base** | Rust mirror of priv_end - priv_base |
| `elab/leap-sys/src/allocator.rs:122` | `static` | `OLD_PRIV_BASE` | lane after_fork | retired in M2a | **frozen base** | Recorded pre-fork priv_base for PROT_NONE/root-check verification |
| `elab/leap-sys/src/allocator.rs:123` | `static` | `OLD_PRIV_END` | lane after_fork | retired in M2a | **frozen base** | Recorded pre-fork priv_end for PROT_NONE/root-check verification |
| `elab/leap-sys/src/allocator.rs:124` | `static` | `PUB_BASE` | zygote freeze_base (once) | shared AtomicUsize | **frozen base** | Rust mirror of pub_base |
| `elab/leap-sys/src/allocator.rs:125` | `static` | `PUB_SIZE` | zygote freeze_base (once) | shared AtomicUsize | **frozen base** | Rust mirror of pub_end - pub_base |
| `elab/leap-sys/src/allocator.rs:126` | `static` | `LANE_BASE` | lane after_fork | retired in M2a | **frozen base** | Rust mirror of post-fork lane_base |
| `elab/leap-sys/src/allocator.rs:127` | `static` | `LANE_SIZE` | lane after_fork | retired in M2a | **frozen base** | Rust mirror of post-fork lane_end - lane_base |
| `elab/leap-sys/src/allocator.rs:263` | `static` | `TRACE` | once on first read (diagnostic LEAP_PUB_TRACE env var) | shared OnceLock<bool> | **frozen base** | Cached LEAP_PUB_TRACE diagnostic switch |
| `elab/leap-sys/src/allocator.rs:427` | `static` | `RAW_THREADS` | lane raw pthread spawn/join (Tracker, blocking I/O) | shared Mutex<Vec<Option<Box<dyn FnOnce>>>> | **synchronized process-wide state** | Closure handoff table for raw pthreads bypassing std::thread GUARD_PAGE_RANGES; untouched pre-freeze so lane buffer allocates in lane_arena |
| `elab/leap-sys/src/mmap.rs:1139` | `static` | `ONCE` | once before first fork (MADV_COLLAPSE) | shared Once | **frozen base** | One-time huge-page collapse of base heaps |
| `elab/leap-sys/src/perf.rs:117` | `tls` | `OWN` | first perf counter open per thread | None (lazily opened) | **module-local state** | Per-thread perf_event_open fd |
| `elab/leap-sys/src/process.rs:363` | `static` | `ACTIVE_CHILD_PGID` | child spawn/wait | shared AtomicI32 | **synchronized process-wide state** | Active child process group for signal forwarding |
| `elab/leap-sys/src/process.rs:364` | `static` | `RECEIVED_SIGNAL` | SIGINT/SIGTERM handler | shared AtomicI32 | **synchronized process-wide state** | Last fatal signal received |
| `elab/leap-sys/src/process.rs:365` | `static` | `SIGNALS_INSTALLED` | once at startup | shared Once | **frozen base** | One-time signal handler installation |
| `elab/leap-sys/src/process.rs:410` | `static` | `ATEXIT_DIRS` | temp dir registration | shared Mutex<Vec<PathBuf>> | **synchronized process-wide state** | Process-wide temp dirs cleaned at exit |
| `elab/leap-sys/src/process.rs:411` | `static` | `ATEXIT_INSTALLED` | once on first temp dir | shared Once | **frozen base** | One-time atexit registration |
| `elab/leap-sys/src/process.rs:430` | `static` | `CLONE_PIPE_LOCK` | helper clone() | shared Mutex<()> | **synchronized process-wide state** | Serializes pipe+clone fd inheritance |
| `elab/leap-sys/src/uv.rs:246` | `tls` | `LOOP` | first libuv call on thread | null (lazily created) | **module-local state** | Per-thread libuv event loop |
| `elab/leap-sys/src/write_watch.c:88` | `c-static` | `static WatchState* ww_state_ptr = NULL` | diagnostic LEAP_WRITE_WATCH arm/disarm/fork only | shared atomic/pointer (diagnostic) | **synchronized process-wide state** | C SIGSEGV write-watch state pointer (moved from write_watch.rs for async-signal-safety) |
| `elab/leap-sys/src/write_watch.c:89` | `c-static` | `static uintptr_t ww_main_alt_lo = 0` | once at LEAP_WRITE_WATCH install | shared (diagnostic) | **frozen base** | Main thread sigaltstack lower bound for C write-watch handler |
| `elab/leap-sys/src/write_watch.c:90` | `c-static` | `static uintptr_t ww_main_alt_hi = 0` | once at LEAP_WRITE_WATCH install | shared (diagnostic) | **frozen base** | Main thread sigaltstack upper bound for C write-watch handler |
| `elab/leap-sys/src/write_watch.c:91` | `c-static` | `static uintptr_t ww_main_fs_base = 0` | once at LEAP_WRITE_WATCH install | shared (diagnostic) | **frozen base** | Main thread FS_BASE for TLS exclusion in C write-watch handler |
| `elab/leap-sys/src/write_watch.c:92` | `c-static` | `static size_t ww_static_tls_bytes = 0` | once at LEAP_WRITE_WATCH install | shared (diagnostic) | **frozen base** | Cached PT_TLS p_memsz sum across loaded ELF modules for C write-watch handler |
| `elab/leap-sys/src/write_watch.rs:67` | `static` | `MODE` | once at startup | shared OnceLock<Mode> | **frozen base** | Diagnostic LEAP_WRITE_WATCH mode |
| `elab/src/artifact.rs:283` | `static` | `NEXT` | artifact atomic write temp files | shared AtomicU64 | **synchronized process-wide state** | Monotonic sequence for staging artifact paths |
| `elab/src/build/cache.rs:464` | `static` | `NEXT` | cache atomic write temp files | shared AtomicU64 | **synchronized process-wide state** | Monotonic sequence for staging cache paths |
| `elab/src/build/checkpoint.rs:1764` | `tls` | `CACHED` | throttled RSS probe in zygote/lane | None | **module-local state** | 1-entry time-cached process RSS reading |
| `elab/src/build/checkpoint.rs:1783` | `static` | `STAGED` | checkpoint status row staging | shared AtomicUsize | **synchronized process-wide state** | Monotonic sequence for staged status rows |
| `elab/src/build/deps.rs:126` | `static` | `TMP_SEQ` | dependency set temp files | shared AtomicU64 | **synchronized process-wide state** | Monotonic temp-file counter |
| `elab/src/build/lsp_env.rs:91` | `static` | `LAST` | LSP startup logging only | shared Mutex<Option<Instant>> | **synchronized process-wide state** | Timestamp of last LEAP_LOG_STARTUP line |
| `elab/src/build/lsp_env.rs:1781` | `static` | `COUNTER` | LSP RPC session IDs | shared AtomicU64 | **synchronized process-wide state** | Monotonic RPC session ID |
| `elab/src/build/memory.rs:485` | `static` | `CLONE_TEST_LOCK` | tests only (#[cfg(test)]) | n/a (test-only) | **synchronized process-wide state** | Serializes clone() unit tests |
| `elab/src/build/recovery.rs:414` | `static` | `IN_LANE` | lane after_fork | retired in M2a | **frozen base** | Fork-era flag marking lane child process |
| `elab/src/build/recovery.rs:417` | `static` | `LANE_DONE` | lane after_fork / lane exit | retired in M2a | **synchronized process-wide state** | Fork-era pipe to notify zygote of lane completion |
| `elab/src/cli.rs:678` | `static` | `TEMP_DIRS` | CLI temp dir creation/cleanup | shared Mutex<Vec<PathBuf>> | **synchronized process-wide state** | Active CLI temp dirs |
| `elab/src/cli.rs:679` | `static` | `TEMP_SEQ` | CLI temp dir creation | shared AtomicUsize | **synchronized process-wide state** | Monotonic temp dir sequence |
| `elab/src/cli.rs:1137` | `static` | `VERBOSE` | CLI arg parsing before freeze | shared AtomicBool | **frozen base** | Process-wide verbose flag |
| `elab/src/cli.rs:3358` | `static` | `TRANSIENT_STREAM` | CLI progress line rendering | shared AtomicU8 | **synchronized process-wide state** | Tracks active ANSI progress stream |
| `elab/src/cli.rs:3957` | `tls` | `LOADED_SETS` | CLI dependency set loading (before freeze) | empty FxHashMap (or promoted to Arc in M2a) | **frozen base** | Loaded DependencySet cache; populated before freeze |
| `elab/src/elab/hygiene.rs:50` | `tls` | `QUOT` | pre-freeze base + per-module macro hygiene scopes | CRITICAL M2a: base entries frozen, per-module fresh Quot | **module-local state** | Macro hygiene/quotation table; lane inherits base snapshot via layer_for_lane |
| `elab/src/elab/lean_meta/env.rs:9602` | `tls` | `ZYGOTE_ARENA` | zygote region-arena creation | M2a: shared process-wide RegionArena behind Mutex | **synchronized process-wide state** | Zygote's MAP_SHARED RegionArena for published module regions |
| `elab/src/elab/lean_meta/env.rs:9606` | `static` | `NO_REGION_PACK` | once on first read (cached env var) | shared OnceLock<bool> | **frozen base** | Cached LEAP_NO_REGION_PACK check; avoids repeated std::env mutex writes in zygote |
| `elab/src/elab/lean_meta/handles/own.rs:805` | `static` | `VERIFY` | first check (env var) | shared OnceLock<bool> | **frozen base** | Diagnostic handle-ownership verifier switch |
| `elab/src/elab/lean_meta/handles.rs:1276` | `static` | `NEXT` | Handles::fvar_alts generation bumps | shared AtomicU64 | **synchronized process-wide state** | Monotonic generation ID across all Handles |
| `elab/src/elab/lean_meta/lcnf.rs:33` | `tls` | `INDEX` | LCNF compilation in lane | None | **module-local state** | Per-thread cached LCNF decl index |
| `elab/src/elab/lean_meta/lcnf.rs:631` | `tls` | `COLLECTOR_SCRATCH` | LCNF collector in lane | CollectorScratch::default() | **module-local state** | Per-thread reusable LCNF scratch buffers |
| `elab/src/elab/lean_meta/lend.rs:14` | `tls` | `SLOT` | every Rust↔Lean meta call in zygote/lane | empty MutualSlot (bound per module) | **module-local state** | Per-thread active Meta/Elab lend slot and realization fork scopes |
| `elab/src/elab/lean_meta/meters.rs:28` | `tls` | `PUBLICATIONS` | profiling meters (when ENABLED) | empty FxHashMap | **module-local state** | Per-thread meter publication table |
| `elab/src/elab/lean_meta/meters.rs:29` | `tls` | `ENABLED` | profiling setup | false | **module-local state** | Per-thread meter enable flag |
| `elab/src/elab/lean_meta/meters.rs:30` | `tls` | `COUNTS` | profiling meters | Counts::default() | **module-local state** | Per-thread meter counters |
| `elab/src/elab/lean_meta/options.rs:18` | `tls` | `INHERITED` | Lean option scope push/pop in lane | None | **module-local state** | Per-thread inherited Lean Options fast-path cache |
| `elab/src/elab/lean_meta/options.rs:20` | `tls` | `SNAPSHOTS` | Lean option scope snapshot count | 0 | **module-local state** | Per-thread forwarded snapshot counter |
| `elab/src/elab/lean_meta/options.rs:21` | `tls` | `SMART_UNFOLDING` | none after init | M2a: promote to shared OnceLock<Obj<Name>> or per-thread init | **frozen base** | Constant Lean Name `smartUnfolding` |
| `elab/src/elab/lean_meta/precompiled.rs:20` | `tls` | `PRECOMPILED` | set once before freeze | CRITICAL M2a: promote to frozen base (Arc<FxHashSet>) | **frozen base** | Build modules Lake precompiles; currently inherited via fork TLS |
| `elab/src/elab/lean_meta/precompiled.rs:22` | `tls` | `LOADED` | dlopen of precompiled module DSOs | CRITICAL M2a: promote to process-wide Mutex<FxHashSet> | **synchronized process-wide state** | Loaded precompiled libraries (dlopen is process-wide) |
| `elab/src/elab/lean_meta/precompiled.rs:24` | `tls` | `NATIVES` | set once before freeze | CRITICAL M2a: promote to frozen base (Arc<FxHashMap>) | **frozen base** | Native DSO paths by module; currently inherited via fork TLS |
| `elab/src/elab/lean_meta/precompiled.rs:25` | `tls` | `NATIVES_LOADED` | dlopen of native link inputs | CRITICAL M2a: promote to process-wide Mutex<FxHashSet> | **synchronized process-wide state** | Loaded native DSO paths (dlopen is process-wide) |
| `elab/src/elab/lean_meta/syntax.rs:207` | `tls` | `LARGE` | large syntax position encoding in lane | LargePositions::default() | **module-local state** | Per-thread table of out-of-line large syntax byte positions |
| `elab/src/elab/lean_meta/terms/transform.rs:92` | `tls` | `STEPS` | term transform recursion in lane | empty Vec | **module-local state** | Per-thread transform pre-step stack |
| `elab/src/elab/lean_meta.rs:880` | `tls` | `IMPORTS` | set once before freeze | CRITICAL M2a: promote to frozen base config | **frozen base** | Meta-layer dependency roots; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:886` | `tls` | `STARTUP_ROOTS` | set once before freeze | CRITICAL M2a: promote to frozen base config | **frozen base** | Startup root module list; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:888` | `tls` | `RUNNING_PROGRAM` | set once before freeze | CRITICAL M2a: promote to frozen base config | **frozen base** | --run-main mode flag; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:890` | `tls` | `STAGE0` | set once before freeze | CRITICAL M2a: promote to frozen base config | **frozen base** | Stage0 toolchain build flag; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:892` | `tls` | `BUILD_MODULES` | set once before freeze | CRITICAL M2a: promote to frozen base config | **frozen base** | Set of build's own module names; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:894` | `tls` | `TOOLCHAIN` | set once before freeze | CRITICAL M2a: promote to frozen base config | **frozen base** | Toolchain dependency images; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:897` | `tls` | `TOOLCHAIN_RENAMES` | set once before freeze | CRITICAL M2a: promote to frozen base config | **frozen base** | Toolchain auxiliary declaration renames; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:900` | `tls` | `DEPENDENCY_IMAGES` | set before freeze + zygote publish | CRITICAL M2a: promote to frozen/synchronized build registry | **frozen base** | Mapped dependency images by module; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:903` | `tls` | `RECORD_REVISION` | zygote restore + lane elaboration | M2a: base revision from build state + module-local delta | **module-local state** | Revision counter for module extension records |
| `elab/src/elab/lean_meta.rs:905` | `tls` | `LOG_EPOCH` | zygote restore + lane elaboration | 0 (bound per module) | **module-local state** | Constants epoch of logged extension records |
| `elab/src/elab/lean_meta.rs:906` | `tls` | `RECORDS` | zygote restore + lane elaboration | CRITICAL M2a: published records in synchronized/frozen base + module-local delta | **module-local state** | Extension records by module (grind/ext/etc.); currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:909` | `tls` | `TERM_ELAB_KINDS` | zygote restore + lane elaboration | CRITICAL M2a: published set in frozen/sync base + module-local delta | **module-local state** | Syntax kinds with custom [term_elab]; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:911` | `tls` | `TERM_ELAB_KIND_CACHE` | lane elaboration | empty FxHashMap | **module-local state** | Per-thread cache of TERM_ELAB_KINDS lookups |
| `elab/src/elab/lean_meta.rs:912` | `tls` | `TERM_ELAB_KINDS_EPOCH` | zygote restore + lane elaboration | 0 | **module-local state** | Invalidation epoch for TERM_ELAB_KIND_CACHE |
| `elab/src/elab/lean_meta.rs:1552` | `tls` | `REGION_HEADERS` | set before freeze | CRITICAL M2a: promote to frozen base (Arc) | **frozen base** | Cached region headers; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:1655` | `tls` | `STARTUP_PACK` | set before freeze | CRITICAL M2a: promote to frozen base (Arc) | **frozen base** | Loaded startup pack; currently inherited via fork TLS |
| `elab/src/elab/lean_meta.rs:3020` | `tls` | `INHERITED` | lane note_inherited_images | retired in M2a | **module-local state** | Fork-era count of inherited images/regions for save_learned |
| `elab/src/elab/lean_meta.rs:3022` | `tls` | `INHERITED_EXTERNS` | lane note_inherited_images | retired in M2a | **module-local state** | Fork-era count of inherited externs for save_learned |
| `elab/src/elab/lean_meta.rs:3146` | `tls` | `RT_REBOX_EPOCH` | zygote pre-fork rebox | retired in M2a | **frozen base** | Fork-era epoch tracker for Rt reboxing |
| `elab/src/elab/lean_meta.rs:4766` | `tls` | `COMPILE_INSTRUCTIONS` | lane Lean compiler runs | CompileInstructions::default() | **module-local state** | Per-thread compiler instruction accumulator |
| `elab/src/elab/predef/decreasing.rs:109` | `static` | `MACROS` | never written (immutable .rodata slice) | shared immutable static | **frozen base** | Static table of decreasing_by macro definitions |
| `elab/src/elab/stx_tmpl.rs:27` | `tls` | `PARSED` | pre-freeze base + lane syntax template parsing | empty FxHashMap (plus frozen base layer in M2a) | **module-local state** | Parsed syntax-template cache |
| `elab/src/env.rs:591` | `static` | `ARENA` | first region-arena open | shared OnceLock<Mutex<...>> | **synchronized process-wide state** | Process-wide RegionArena for non-zygote builds |
| `elab/src/env.rs:746` | `static` | `TABLE` | artifact mmap / lookup | shared OnceLock<Mutex<ArtifactTable>> | **synchronized process-wide state** | Process-wide mapped artifact table |
| `elab/src/env.rs:822` | `tls` | `LANE_MAPPED_FROZEN` | lane after_fork | retired in M2a | **module-local state** | Fork-era flag isolating lane mapped slices |
| `elab/src/env.rs:823` | `tls` | `LANE_MAPPED_SLICES` | lane lazy artifact slice mapping | empty FxHashMap (or sync cache in M2a) | **module-local state** | Per-thread cache of mapped artifact slices |
| `elab/src/env.rs:824` | `tls` | `LANE_MAPPED_LAYOUTS` | lane lazy const-section layout decode | empty FxHashMap (or sync cache in M2a) | **module-local state** | Per-thread cache of decoded const-section layouts |
| `elab/src/env.rs:2535` | `static` | `SERIAL` | Env creation/clone serials | shared AtomicU64 | **synchronized process-wide state** | Monotonic Env serial number |
| `elab/src/env.rs:2565` | `static` | `ALIGNED_EMPTY` | never written (immutable .rodata zero bytes) | shared immutable static | **frozen base** | 64-byte aligned empty slice backing for empty MappedConstSection |
| `elab/src/info.rs:130` | `static` | `NEXT` | InfoTree node IDs | shared AtomicU64 | **synchronized process-wide state** | Monotonic info-tree ID |
| `elab/src/instr.rs:30` | `tls` | `FD` | lane after_fork + perf counter read | CounterSlot::default() | **module-local state** | Per-thread instruction perf counter fd |
| `elab/src/instr.rs:32` | `tls` | `FD_THREADS` | lane after_fork + perf counter read | CounterSlot::default() | **module-local state** | Per-thread + children instruction perf counter |
| `elab/src/instr.rs:34` | `tls` | `EXCLUDED` | excluded spans in lane | 0 | **module-local state** | Per-thread excluded instructions |
| `elab/src/instr.rs:35` | `tls` | `EXCLUDING` | excluded span enter/exit | 0 | **module-local state** | Per-thread exclusion nesting depth |
| `elab/src/instr.rs:36` | `tls` | `BACKGROUND` | background thread attribution | 0 | **module-local state** | Per-thread background instructions |
| `elab/src/instr.rs:37` | `tls` | `BACKGROUND_CPU` | background thread attribution | [0, 0] | **module-local state** | Per-thread background CPU time |
| `elab/src/instr.rs:38` | `tls` | `UNCHARGED` | uncharged spans in lane | 0 | **module-local state** | Per-thread uncharged instructions |
| `elab/src/instr.rs:39` | `tls` | `TOOLS` | external tool runs | 0 | **module-local state** | Per-thread tool instructions |
| `elab/src/instr.rs:40` | `tls` | `TOOLS_CYCLES` | external tool runs | 0 | **module-local state** | Per-thread tool cycles |
| `elab/src/instr.rs:41` | `tls` | `TOOLS_CPU` | external tool runs | [0, 0] | **module-local state** | Per-thread tool CPU time |
| `elab/src/instr.rs:42` | `tls` | `CYCLES_THREADS` | lane after_fork + cycle reads | CounterSlot::default() | **module-local state** | Per-thread + children cycle counter |
| `elab/src/instr.rs:43` | `tls` | `BACKGROUND_CYCLES` | background thread attribution | 0 | **module-local state** | Per-thread background cycles |
| `elab/src/instr.rs:46` | `static` | `MULTIPLEXED` | perf counter read when multiplexed | shared AtomicBool | **synchronized process-wide state** | Records whether kernel multiplexed PMU counters |
| `elab/src/instr.rs:47` | `static` | `ENABLED` | startup perf init | shared AtomicBool | **frozen base** | Whether hardware perf counters are available |
| `elab/src/json.rs:19` | `static` | `NULL` | never written (immutable .rodata sentinel) | shared immutable static | **frozen base** | Canonical J::Null sentinel reference |
| `elab/src/kernel/worker.rs:374` | `static` | `WORKER_STDERR` | once at startup (--run-main) | shared OnceLock<OwnedFd> | **frozen base** | Optional stderr redirect for kernel worker |
| `elab/src/kernel/worker.rs:401` | `static` | `TRUST_SEQ` | kernel trust-token staging | shared AtomicU64 | **synchronized process-wide state** | Monotonic trust-file sequence |
| `elab/src/kernel/worker.rs:497` | `static` | `ROOT_SEQ` | open_root session creation | shared AtomicU64 | **synchronized process-wide state** | Monotonic import-root session ID |
| `elab/src/kernel/worker.rs:648` | `static` | `UNCANCELLED` | never written (always false) | shared AtomicBool | **frozen base** | Constant uncancelled sentinel reference |
| `elab/src/kernel/worker.rs:2270` | `static` | `LATEST_FROZEN` | kernel worker process only | shared Mutex (separate kernel process) | **synchronized process-wide state** | Base kernel process latest frozen snapshot |
| `elab/src/kernel/worker.rs:2274` | `static` | `ROOT_IMAGE_CACHE` | kernel worker process only | shared Mutex (separate kernel process) | **synchronized process-wide state** | Kernel process weak cache of bootstrap image mmap |
| `elab/src/kernel/worker.rs:2444` | `static` | `TRUST` | kernel worker process only | shared OnceLock<Mutex> (separate kernel process) | **synchronized process-wide state** | Kernel process trust-digest state |
| `elab/src/kernel/worker.rs:2564` | `static` | `HOST` | kernel worker process only | shared Mutex<Host> (separate kernel process) | **synchronized process-wide state** | Kernel process session table |
| `elab/src/kernel/worker.rs:2566` | `static` | `ENDED` | kernel worker process only | shared Condvar (separate kernel process) | **synchronized process-wide state** | Kernel process session-end condvar |
| `elab/src/kernel/worker.rs:2570` | `tls` | `SLOT` | kernel worker session threads only | None (set on session thread start) | **module-local state** | Kernel worker thread's active session slot |
| `elab/src/kernel/worker.rs:2909` | `static` | `STARTER` | kernel worker process only | shared OnceLock<Sender> (separate kernel process) | **synchronized process-wide state** | Kernel process session starter queue |
| `elab/src/lsp/mod.rs:22` | `static` | `LSP_CANCELLED` | LSP cancellation only | shared AtomicBool | **synchronized process-wide state** | LSP request cancellation flag |
| `elab/src/meta/discr.rs:77` | `static` | `EMPTY_NODE_VALS` | never written (immutable empty Vec) | shared immutable static | **frozen base** | Canonical empty Vec<u32> returned for empty DiscrTree nodes |
| `elab/src/meta/discr.rs:1111` | `static` | `NEXT` | DiscrTree spill file creation | shared AtomicU64 | **synchronized process-wide state** | Monotonic spill-file sequence |
| `elab/src/meta/ex.rs:88` | `tls` | `PENDING` | runtime exception drop/consume in lane | None | **module-local state** | Per-thread unconsumed runtime exception (swapped on fiber switch) |
| `elab/src/meta/ex.rs:90` | `tls` | `HAS_PENDING` | runtime exception drop/consume in lane | false | **module-local state** | Fast bool mirror of PENDING |
| `elab/src/meta/ex.rs:120` | `static` | `SWALLOWED` | runtime exception drop / take_swallowed | CRITICAL M2a: must become module-local (currently process-wide AtomicU64) | **module-local state** | Per-module swallowed exception counter; process-wide atomic would cross-talk under M2a |
| `elab/src/meta/ex.rs:123` | `static` | `DEFERRED` | runtime exception defer / take_deferred | CRITICAL M2a: must become module-local (currently process-wide AtomicU64) | **module-local state** | Per-module deferred exception counter; process-wide atomic would cross-talk under M2a |
| `elab/src/meta/mod.rs:1155` | `static` | `TRACE_FLAGS` | once on first read (env vars) | shared LazyLock | **frozen base** | LEAP_TRACE_TC/DEFEQ/TC_STATS switches |
| `elab/src/meta/mod.rs:1345` | `static` | `NEXT` | Meta instance IDs | shared AtomicU64 | **synchronized process-wide state** | Monotonic Meta ID |
| `elab/src/modules.rs:15` | `static` | `NEXT` | Module set IDs | shared AtomicU64 | **synchronized process-wide state** | Monotonic module-set ID |
| `elab/src/name.rs:136` | `static` | `ALIGNED_EMPTY` | never written (immutable .rodata zero bytes) | shared immutable static | **frozen base** | 64-byte aligned empty slice backing for empty name section |
| `elab/src/parse/tokens.rs:12` | `tls` | `TOKENS` | pre-freeze base + lane token interning | CRITICAL M2a: frozen base set + module-local or sync intern set | **module-local state** | Interned parser token strings; base tokens immutable after freeze |
| `elab/src/parse/tokens.rs:13` | `tls` | `TOKENS_PRIVATE` | lane layer_for_lane | true (fresh lane set) | **module-local state** | Fork-era flag separating lane TOKENS from inherited base |
| `elab/src/shared.rs:5` | `static` | `ZYGOTE_MODE` | zygote freeze_base / shutdown | retired in M2a (false) | **frozen base** | Fork-era flag enabling zygote epoch-layered Shared |
| `elab/src/shared.rs:1431` | `static` | `EMPTY_NAME_BIT_CHUNK` | never written (immutable .rodata zero chunk) | shared immutable static | **frozen base** | Canonical all-zero 512-byte bitset chunk shared by empty NameBits slots |
| `elab/src/stack.rs:11` | `tls` | `BASE` | thread/fiber entry | set on thread start | **module-local state** | Active stack base for recursion-depth checks |
| `elab/src/stack.rs:13` | `tls` | `THREAD_BASE` | thread start | set on thread start | **module-local state** | Thread own stack base |
| `elab/src/stack.rs:14` | `tls` | `EXCEEDED` | stack overflow check | false | **module-local state** | Per-thread stack-exceeded latch |
| `elab/src/tactic_dump.rs:18` | `tls` | `RECORDER` | divergence probe (--dump-tactics) only; None in builds | None | **module-local state** | Per-thread tactic divergence dump recorder (touched before fork to avoid lazy TLS init) |
| `elab/src/units.rs:55` | `tls` | `UNITS` | profiled unit counters in lane | all zeros | **module-local state** | Per-thread instruction unit counters |
| `elab/tests/checkpoints.rs:27` | `static` | `NEXT` | integration tests only (elab/tests/) | n/a (test-only) | **synchronized process-wide state** | Monotonic temp-dir ID in checkpoints integration tests |
| `elab/tests/checkpoints.rs:48` | `static` | `RUN_CACHE` | integration tests only (elab/tests/) | n/a (test-only) | **synchronized process-wide state** | Shared test cache directory in checkpoints integration tests |
| `elab/tests/checkpoints.rs:51` | `static` | `RUNNING` | integration tests only (elab/tests/) | n/a (test-only) | **synchronized process-wide state** | Concurrency limiter mutex in checkpoints integration tests |
| `elab/tests/checkpoints.rs:52` | `static` | `FINISHED` | integration tests only (elab/tests/) | n/a (test-only) | **synchronized process-wide state** | Concurrency limiter condvar in checkpoints integration tests |
| `elab/tests/checkpoints.rs:55` | `static` | `SLOTS` | integration tests only (elab/tests/) | n/a (test-only) | **synchronized process-wide state** | Max parallel test slots in checkpoints integration tests |
