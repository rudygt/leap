# M2a: one elaborator process — the thread model and the pool

Design, revised after Astra's and Fable's reviews, before the build-out. It stacks on the M1 branch `speed-arch-zygote-wip`; the branch merges it in as it moves, and the stacking claim names the accepted M1 head when there is one. Plan §4: one elaborator process, a thread per module over the frozen base mapped read-only, a build-wide pool at core count, the kernel in its own process; the zygote, the checkpoint round trip and the inline restages go; artifacts are written in the background; a supervisor restarts the build process from written artifacts after a crash. Pass: artifact hashes equal between 1 and 8 threads on three consecutive full builds, M1's checks, kernel time under 4%.

## 1. Processes

- **Supervisor**: today's `leap build` parent. It runs the build process and, when that dies, starts it again from the durably committed artifacts and status rows (§5), as `LEAP_BUILD_CHECKPOINTS` resumes today (`withdraw_stale`, `checkpoint.rs:1760`). A module in flight at two consecutive crashes is built alone in a single-module process (today's lane path, `driver.rs:696-769`, kept for that) and the build process skips it (plan risk 4).
- **Build process**: one address space with
  - the *publisher* thread: today's zygote loop (`recovery::fork_lanes`, `recovery.rs:470`) without the fork: claim and priority (`Zygote::claim`, `Lane::best`), install, absorb, publication, admission;
  - *module threads*: in the first slice a fresh thread per module, under a cap of `cores` concurrent ones (§3);
  - the *background writer*, later (§5).
- **Kernel process**: as today. A module's session is a thread in the kernel process opened from the latest frozen snapshot (`BuildKernel::fork_async`, `worker.rs:562`); the module thread connects to it as a lane does.

## 2. Generations, dispatch and readers

- **Roles**: every thread has a role, publisher or module, set at its entry and read by the C allocator, the Rust allocation routing and `Shared`, worker threads included. Today a thread in `tls_mode` 0 still sends C `malloc` to the publisher's private slab whenever `priv_base` is set (`allocator.c:747-753`), `join_fresh_heap` sets mode 1 (`:719`), and `Shared::deref_mut` chooses between publisher and reader behaviour by the process-wide `ZYGOTE_MODE` (`shared.rs:5,419`). Under threads it is the thread's role: only the publisher writes the publish arena or copies on epoch; a module thread allocates from its own heap and never from the publisher's slabs.
- **Generation**: a sealed publish epoch. The publisher seals (`seal_zygote_for_fork`, `recovery.rs:367`, without the fork) before a dispatch only when it has written since the last seal, so dispatches in between share a generation. Today `seal_publish_for_fork` returns early when nothing is new but bumps the epoch anyway, which makes the next write copy on epoch for nothing: the epoch advances only when something was sealed. M1's copy-on-epoch writes (`Shared::deref_mut`; the interners' `ensure_epoch`; `pub_layers` promotion) keep every later publisher write off storage reachable at a sealed generation, so M1's count 1 (zero publisher writes to published bytes) is a correctness condition under threads. Sharing a generation is valid only because its published state is identical.
- **Dispatch record**: built by the publisher, which registers and pins its generation before queueing it. It holds what a fork carries today (`checkpoint.rs:1698-1740`, `driver.rs:698-745`):
  - the roots;
  - the generation's visible imports;
  - the kernel session and its catch-up list;
  - the module's identity;
  - the publisher's mutable cells as of g: extension registries and the other base cells the publisher keeps writing for later modules, as the versions sealed at g. Per M1's count 1 those writes are already copies on epoch, so the record carries the addresses current at the seal.

  Nothing of the old per-lane process setup is repeated: `set_env_var`, the stderr `dup2` and `IN_LANE` (`recovery.rs:549-569`) would change every sibling. A module's log and outputs are its record's.
- **Snapshot, lease and views**: the record is a typed value that crosses threads, and it owns the lease on its generation. Its contents are the sealed parts of the 14 structures a lane rewrites after its fork today (`driver.rs:713-727`: `cx.e`, `cx.e.m`, `info`, `xcache`, `env`, `modules`, `export`, `ps` with its rebox, tokens, hygiene, `stx_tmpl`, `lean_meta`, `artifacts`, `held`, `renamed`).
  - Readers borrow from the record (`view(&self) -> View<'_>`), never as `&'static`. A reference copied into a longer-lived cache cannot then outlive the pin.
  - The module thread builds its shells from those borrows, on its own thread, with empty private deltas and counted handles of its own. No `Rc` crosses: `Shared<T>`'s `Live(Rc<T>)` makes a publisher-side `view(&self) -> Self` no guarantee.
  - Every asynchronous consumer (queued jobs, blocking workers, pending results) owns a lease of its own.
  - `Shared::Frozen(&'static T)` (`shared.rs:21-24`) and the address-only `Identity::Frozen` (`:388-401`) get the same boundary.
  - The compiler checks `Send` and `Sync` on the shared representation as it is, and a compile-fail test shows that a view cannot escape its lease.
  - In the first slice all storage is still allocated behind this interface, and nothing is reclaimed.
- **Reclamation**: none in the first slice. M1's retirement call (`retire_published_generation(addr, len, dedicated_pages)`, `leap-sys/src/allocator.rs`; at every replacement of a generation, `9d3a9c4808`) only counts retired storage there. Its C side, `leap_allocator_retire_published`, is where M2a defers reclamation. When reclamation comes:
  - Storage is retired whole, once no publisher, current or future root can reach it. A reader watermark is necessary and not sufficient, since generation g+1 can still reference a chunk of g.
  - The retirement records the last generation that can see the storage, inclusive. The storage is reclaimed only once no lease at or below that generation remains.
  - `pub_release_pages` (`MADV_DONTNEED` plus `PROT_NONE`) never applies to storage a live lease may reach in one address space. From before the first dispatch, threaded mode suppresses the hook's immediate release of dedicated ranges (`allocator.c:569-579`), for every caller including future ones. A test parks an old reader across that path.
  - Tested by a queued reader leasing g while a newer snapshot keeps one child of g's layer, and by the compile-fail check above.
- **Read-only base, in every build**: every byte of the frozen base is mapped `PROT_READ` for every thread, the publisher included, in ordinary builds as well, so that a stray write (user `@[extern]` code, a runtime bug) faults in its module instead of reaching the other modules (plan §3, §4). The base is:
  - the pre-freeze heap, including the runtime roots frozen before `allocator::freeze_base` (`checkpoint.rs:785-807`);
  - the mapped arrays;
  - the sealed publish generations.

  No published byte ever shares a writable page: the publish arena's open tail is sealed and rotated at each seal, or kept on pages of its own. A writer-side check cannot stop a native store into a mixed page. An unhandled protection fault ends the build process, and the supervisor restarts it (§1). This is the per-lane write watch's successor, and it needs §3's separate module heaps to hold.

## 3. Module threads

- **One thread per module**, spawned for it and joined at its end, under the cap, as plan §3 has it. Its runtime, heap and overlay are destroyed with it, so no state of one module reaches the next. The spawn costs microseconds. The real price per module is `from_initialized_images`, to be measured. A reused thread would need an assertion at module start that every module-local entry is in its initial state, plus builds that run modules after different predecessors.
- **A heap per module**: arenas of the module's own, destroyed whole at the module's end. Results cross as bytes (§5), so nothing published points into them. By role, no allocation and no free by a module thread ever lands in the base's arenas; today a lane never frees into the base either (`in_forked_lane && is_base_mimalloc`). The per-module peak that status rows report and admission estimates comes from this allocator, since `/proc` no longer separates modules.
- **Mapped regions**: every region modules share is mapped by the publisher before the generation is sealed. A module maps nothing another module could map, since regions sit at fixed addresses (`MAP_FIXED_NOREPLACE`, `region.rs:284`). So no module registers or unregisters shared ranges in `IMMUTABLE_RANGES` (`obj.rs:2866`; `region.rs:325,333,1474,1678`), whose every change would also invalidate every thread's span cache, and `LANE_MAPPED_SLICES` and `LANE_MAPPED_LAYOUTS` go. `PROCESS_MULTITHREADED` is always set under threads: what that costs is measured in instructions per module against the lanes build.
- **Limits**: the CPU limit per module (1,800 s, `recovery.rs:128`), a module's memory limit and the OOM killer each end one lane today; a thread cannot be killed. Under threads the supervisor kills the build process and the module goes to the build-alone path (§1). The price is every module in flight, and the base rebuilt at the restart. How often each limit fires on Mathlib and the suite today is counted before the policy is final.
- **Runtime**: the module's runtime is a view of the publisher's runtime at the record's generation (the record's `lean_meta` part), not a runtime bootstrapped from images. A lane today runs on the zygote's runtime, and its identifiers and orders are the zygote's.
  - A runtime made by `from_initialized_images` (M2c's compiler worker) shares only the imported directory's prefix (`interp.rs:1892-1944`). It would hand out per-runtime identifiers again, in its own order, and lacks everything the zygote acquired after startup:
    - the extension indices (`ExtNames`, `env.rs:176`) and the persistent-extension registry (`:752`);
    - the module ids (`intern_module`, `:1583`) and IR owners (`index_ir_decls_owners`);
    - the function ids past the imported prefix;
    - absorbed learning and the native slots (`Rt::absorb`, `absorb_slots`);
    - the prepared store and the host name tables;
    - the image caches (`build_image_caches`, the zygote's only);
    - the pending initializers (`Reuse` skips them).
  - M1 already keeps these as layers sealed for copy-on-write lanes (`Rt::layer_for_zygote`, `interp.rs:2604`, with `fns`, `entry`, native, `by_name`, `prepared`; `lean_meta::layer_for_zygote`, `lean_meta.rs:3222`, with the host tables and `exts`). The module's runtime borrows them from the record and adds a private delta, as a lane's copy does, so its identifiers are the publisher's.
  - Each module's runtime has its own stacks, task scheduler (Lean tasks stay fibers on its thread, `lean-rt/src/tasks/mod.rs`) and small-object allocator, and its runtime id is its own.
  - **Native code** is split three ways:
    - *Shared by the artifact's identity:* immutable build configuration and successful library loads. A load is shared as a completed load or an error, so a concurrent waiter never sees a library as loaded before `dlopen` has finished. Today `NATIVES_LOADED` inserts before `dlopen`.
    - *Per runtime:* the installation into a runtime, meaning its bound functions, pending names and slot tables (`native.rs:466-486,509-520`). It lives in the generation's bindings plus the runtime's private delta. `LOADED` (`precompiled.rs:102-105,135-136`) guards the whole `install(rt, …)` today, so a process-wide entry must never suppress another runtime's installation.
    - *Separately:* sibling and replacement symbol visibility under `RTLD_GLOBAL` (`capi.rs:315-333`), apart from descriptor caching.
  - **Built on the module's own thread**, as the fork path already builds them on the executing thread (`native.rs:731-765`): the native call context (`NativeCtx`), slot-pointer cells, allocator heads and heartbeat pointer. `call_native` mutates `ctx.rt`, the cell context and the trap (`native/abi.rs:745-770`).
  - **Recorded per runtime table:** what a lane inherits and what it resets. For example, `interp.rs:2666-2693` resets the initializer order, origins and scratch, and copies the initializer and reduction maps.
- **Overlay for the base's mutable cells**: `LANE_OVERLAY` (`obj.rs:372`), a process-wide `OnceLock` set by `after_fork`, becomes the module's. It is reached through the module context, which native and interpreted access share, and the module's blocking workers use it too. Admission follows published ownership for the module's snapshot:
  - Admitted are cells in three kinds of range: the pre-freeze heap, the sealed publish generations up to the module's, and the registered immutable ranges. Thunks inside mapped images go through the overlay too. That covers the heap objects made persistent before the arena existed and the `ConstShared` cells (`interp.rs:1927-1944`).
  - Neither a publish-arena range nor `rc == 0` alone decides it.
  - A cell a module made and made persistent is the module's own.
  - The raw handles held as overlay values are released when the module drains (`obj.rs:430-442`).

  Tests:
  - the initialized Batteries `ST.Ref` the compiler-worker test shares (`env/compiler.rs:619-636`) and an inherited thunk, with their addresses and owners verified;
  - two concurrent modules see independent changes;
  - a module's worker sees its owner's change;
  - a module-created persistent cell stays local.
- **Thread-locals** (`ideas/m1-statics-tls.md`): the module-local entries are fresh in a fresh thread. Configuration fixed before the first dispatch (`IMPORTS`, `TOOLCHAIN`, `REGION_HEADERS`, …) becomes process-wide and immutable. What the publisher adds to (`RECORDS`, `TOKENS`, …) becomes published layers in the snapshot. Not everything moves: hygiene's `QUOT` holds a fresh macro scope and an `Rc<Cell<u64>>` and is reset on a lane's entry today (`hygiene.rs:36-66`), so it stays module-local and starts from the snapshot. The fork-only statics retire.

## 4. The pool

- `cores` permits for CPU work: a running module thread holds one. M2c's compiler workers draw from it later.
- Blocking I/O takes no permit, and the event loop's progress never waits for one. Running a blocking job inline for lack of a permit could deadlock: at one permit a pipe read can wait for a sibling fiber on the same thread to write (`blocking.rs:162-180`; `io.rs:40,931` cover stream I/O and process waits).
- Blocking jobs are scoped per module, where `ACTIVE_BLOCKING_WORKERS` and the detached workers are process-wide today. A module's end, cancellation or unwind drains its own.
- Tested at one permit and with every permit held.
- Admission: the publisher picks by `Lane::best` among ready modules. Today's 1.5 GiB (`recovery.rs:885-898`) is an initial cap on the count, not a reservation per dispatch (`admits_another`, `checkpoint.rs:1804-1818`). The slice keeps today's rule. Its replacement is the per-module allocator accounting above. It counts queued result bytes and retired generations. The writer is never starved of the memory to drain.

## 5. A module's end

- **Install from the module's own bytes**: the module thread writes its artifact as a lane does, and the publisher installs it with the unchanged restore (`Zygote::install`, `checkpoint.rs:935`, `restore_artifact_with_trust`). Learned functions and parser reports go through the same files. A thread-built module enters the base as a lane-built one does.
- **Lean objects** entering the base are made persistent by the publisher after the module's thread has ended, so the freeze walk meets no live concurrent count (`freeze_persistent`, `obj.rs:3171`).
- **Later, the background writer**, with two states kept apart:
  - *ready* for import in this process: the publisher may install from the owned bytes;
  - *durably committed* for a restart: the status row is written only after the complete artifact and the kernel's acceptance.

  A retry is idempotent, the writer is joined and drained before the build ends, and its errors surface as the module's.

## 6. Restages

- No process forks a helper once module threads run: `fork` requires a quiescent process (`recovery.rs:396-405`). Simp and instance restages (`restage_simp`, `restage_inst`, from install at `checkpoint.rs:1034-1035,1241-1264`) fork today. Under threads the publisher merges the overlay layers into a new published layer between dispatches; until that merge exists, the deltas stay unmerged.
- The kernel restage stays inside the kernel process, triggered by its replay volume as today (`restage_kernel`, `poll_restages`).

## 7. The first slice

1. **Runtime view.** For each per-runtime table above, show that its sealed layer exists or add it, and record what a lane inherits and what it resets. Then build a module runtime as a view at a generation and measure its cost per module. Two tests:
   - one module, against a lane-built one: hashes, messages, heartbeats;
   - two runtimes from the same generation that both first use the same precompiled artifact after dispatch, each taking the native entry and calling back into its own runtime, in both orders. The kernel result, diagnostics and per-declaration heartbeats are compared with lanes. One-module parity cannot catch this case.
2. **`LEAP_BUILD_THREADS=N`.**
   - The publisher is today's zygote loop, with dispatch records in place of forks.
   - In: thread roles; the sealed snapshot with module-side shells; the module overlay with ownership admission; shared configuration with module-local `QUOT`; a fresh thread per module under the cap; per-module blocking jobs.
   - Unchanged: the disk round trip and the install.
   - Simp and instance restages are off with their deltas unmerged, so nothing forks after the first module thread starts. Nothing is reclaimed.
3. **Checks**, on CompPoly (466 modules), then the ContDiff.Basic closure (2,059 modules), from source:
   - Between lanes and threads, between 1 and 8 threads, and between different dispatch orders: artifact hashes, ordered messages, per-declaration heartbeats, and acceptance by leap's own kernel.
   - A ThreadSanitizer build on a small closure, if the toolchain allows it. The read-only base sees only writes to published bytes, not races in statics, DSO data, or the state a module shares with its blocking workers.
   - The read-only debug mode clean.
   - The overlay and blocking tests above.
   - Each module's release at its end: file descriptors, its own mappings, child processes, the kernel session's socket, finalizable external objects. The build process's open descriptors, mappings and children stay flat over the whole build.
   - A run that crosses a restage threshold, a saturated pool, and a cancelled module.
   - Recorded: wall, peak memory, kernel share, `from_initialized_images` per module, and `PROCESS_MULTITHREADED`'s cost per module.
4. **Then**, each with the same checks:
   - the background writer and in-memory install;
   - the supervisor;
   - restages by layer merge;
   - reclamation behind pins with its test;
   - full Mathlib three times.

## Appendix A. The runtime's tables under a view (`lean-rt` `Rt`, `interp.rs:1756`)

What a lane does with each field today (`Rt::layer_for_lane`, `reseat_scratch_for_layer`, `interp.rs:2656-2700`), and what a module runtime built as a view at generation g does instead. "Sealed" means the publisher seals the field's open part at the seal (as `freeze_for_fork` seals `entry.zygote_static`, `fns.zygote_changed_bits`, `fns.zygote_code`, `fns.zygote_const_failed` and `fns`'s changes, `interp.rs:2580-2598`) and the view borrows it.

| field | a lane today | a module runtime at g |
| --- | --- | --- |
| `fns` | `fns.layer_for_lane`: inherited layers frozen, own changes after | sealed layers borrowed, own delta |
| `entry` | `entry.layer_for_lane` | sealed layers borrowed, own delta |
| `native` | `layer_native_for_lane` | sealed slot tables borrowed, own delta; installation per runtime (§3) |
| `prepared` | `clone_for_lane` | sealed store borrowed, own delta |
| `by_name`, `inherited_by_name` | own names moved to inherited (`inherit_names`) | the publisher's names as of g, sealed into `pub_by_name`; own `by_name` empty |
| `base_by_name`, `pub_by_name`, `imported_names` | inherited | borrowed |
| `prims`, `overrides`, `specialized`, `registered_suffixes` | inherited (filled at startup) | borrowed, read-only after startup |
| `inits`, `uninitialized`, `reduced_original`, `exported_original`, `calls` | copied | copied from the sealed values at g |
| `init_order`, `init_origins`, `frames`, `trapped_frames`, `externs_reached`, `signature_errors`, `taken`, `inline_bodies`, `primitive_builtins` | reset | fresh |
| `stack` | fresh if empty | fresh |
| `tasks`, `background_tasks`, `io` | the zygote's, continued | fresh, with the module runtime's own id |
| `learning` | started by `begin_learning` when saving | per runtime, as a lane's |
| `fallback_native` | inherited (installed by `load_native`, `native.rs:484,503`; used directly at `interp.rs:3385`, never refilled lazily) | the bindings as of g, borrowed, with the runtime's own overrides and removals |
| `trace`, `trace_frames`, `check_ownership`, `profile`, `meter`, `categories`, `initializing` | inherited | copied from the configuration |
| `directory_key` | inherited | copied |
| `host` | `lean_meta::layer_for_lane` | Appendix B, to follow |

## Appendix B. The host and the store under a view

`lean_meta::layer_for_lane` (`lean_meta.rs:3252`) is today's list:
- **Layered tables, frozen with a delta after:** the Meta store's names, levels and terms (`st.names`, `st.lv`, `st.ex`); the runtime (Appendix A); and the host's `parsing`, `names`, `native_names`, `sync`, `hs` and `exts`.
- **Scratch replaced fresh:** about 40 host fields (`reseat_meta_host_scratch`: name memos, caches, eval environments, tasks, realizations, …).
- **Thread-locals:** `TERM_ELAB_KINDS` copied, `TERM_ELAB_KIND_CACHE` reset, and the rebox (`rebox_for_lane`).

A module at g does the same on its own copy of the shells (Appendix C).

## Appendix C. The first slice's mechanism: explicit constructors

A module's structures are built by constructors on its own thread, never by copying the publisher's shells. A bit copy of a shell duplicates ownership, even with no counted handle and no private pointer in it:
- `Functions::layer_for_lane` (`interp.rs:826-833`) moves a non-empty `added` vector into `zygote_added`, where it stays an owning `Vec`. A copy and the publisher's original would then own one allocation, and dropping either, at a cancelled dispatch or at the module's end, frees what the other still uses.
- `reseat_meta_host_scratch` creates a publisher-private `Rc<RefCell<_>>` (`lean_meta.rs:3278-3303`). A fork may discard the copied pointer unread; a copy shared between threads may not.
- `rebox_for_lane` (`lent.rs:142-149`) abandons its source, which the publisher keeps using.

Fork watches show none of this: not the pointer's absence, not `Send`/`Sync`, not independent destruction, not a borrow's lifetime.

**What the record holds.** Only leased sealed backing and genuinely `Copy` metadata. The module thread creates its local containers, scratch and thread-locals itself, then reuses the existing layer lookup and initialization logic once ownership is right. The compiler checks `Send` and `Sync` on the record as it is. There is no `unsafe impl Send` for an opaque shell.

**Order of work.** One typed projection, along the first module's real path: the structures that module touches, built field by field per appendices A and B. Missing cases show up as fields the constructor cannot build or types the compiler rejects. The other structures follow as modules reach them.

**Tests**, each while the publisher and another reader keep running:
- a queued dispatch cancelled before it starts;
- a module's ordinary teardown;
- a module whose initialization fails part way.

**What a fork gave a lane that the constructors must now give a module** (Fable):
- *Addresses.* A fork keeps every structure at its address. A module's structures are new values, so the constructors build every pointer between them for their new location: the peer and mutual slots (`leap_sys::lent::PeerSlot<Elab>`, re-seated at a lane's setup, `build/driver.rs:696`), the back-pointers between the runtime and its host, and anything self-referential. No pointer into the publisher's structures or its stack survives into the module's, except into sealed backing through the lease.
- *Inline state.* A fork gave the lane its own copy of each `RefCell` flag, lock word and thread-affine value. A constructor creates them fresh. A lock or atomic over data shared with the publisher is listed and justified, never duplicated.
- *Release at the end.* A lane's exit closed what it opened, and made the finalizers of external Lean objects irrelevant. A module thread's end does neither. The module keeps an explicit list of what it opens and releases it at its end: file descriptors, its own mappings, child processes, the kernel session's socket, external objects with finalizers. The slice checks that the build process's open descriptors, mappings and children stay flat over the build.
- *Private-heap pointers.* In every build, not only debug ones, a conservative scan of the record's own bytes aborts on any word inside the publisher's private range. A stale private pointer faults in a lane today; under threads it would read live publisher data silently. The typed walk stays for debug builds.

**What the constructors take from the publisher** (seal census, `m2a-census`: every container field's entries in a CompPoly lane right after its setup):
- `Elab`: none. Its containers are empty, so a module's `Elab` is `Elab::with_kinds` over its `Meta`, with the publisher's scalar configuration copied.
- `Meta`: its layered tables (`st`, `env`, `info`, `xcache`, `xcands`, `modules`) and the kernel session (`kernel`, `kernel_lane_extra`, `root_kernels`). Everything else starts empty.
- `MetaHost`: the layered `names`, `native_names`, `parsing`, `sync`, `hs` and `exts`, plus `core_modules`, `imported_regular_inits`, `pending_inits`, `native_stale`, `lean_parsers`, `term_fns`, `macro_extension`, `do_builtins`, `file_setup` and `native_lib`. The 4096-slot memos are made fresh.
- `Rt`: its layered tables (`fns`, `entry`, `native`, `prepared`, the name tables) and the startup tables (`registered_suffixes`, `prims`, `overrides`, `specialized`, `inits`, `uninitialized`, `reduced_original`, `exported_original`, `calls`, `fallback_native`, `directory_key`).

None of the shared tables' types is `Sync` as it is. Lean object references are raw pointers, interner layers sit behind `RefCell`s, and native entries are code pointers. The record therefore carries each table's sealed parts as types of their own: borrowed layer slices, and persistent objects as `Persistent`. Each such type states the invariant that makes it `Sync`: frozen at the seal, never written after it (M1's lane write watch, phase 1). The publisher's open tails at g (`Functions::added` and `changed`, `EntryTable::own` and `overrides`, the open name tables) are copied into the record at dispatch, on the publisher's thread, as a fork copied them.
