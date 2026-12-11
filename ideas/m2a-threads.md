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
- **Snapshot and shells**: the record's snapshot is a typed, sealed value that crosses threads (`Send`): the addresses of the sealed parts of the 14 structures a lane rewrites after its fork today (`driver.rs:713-727`). Those are `cx.e`, `cx.e.m`, `info`, `xcache`, `env`, `modules`, `export`, `ps` with its rebox, tokens, hygiene, `stx_tmpl`, `lean_meta`, `artifacts`, `held` and `renamed`.

  The snapshot holds only `&'static` sealed data and no `Rc`. The module thread builds its own shells from it, on its own thread, with empty private deltas and counted handles of its own. Because `Shared<T>` has `Live(Rc<T>)`, a publisher-side `view(&self) -> Self` would guarantee nothing, so there is none.
- **Reclamation**: none in the first slice; M1's `mem::forget` stands. When it comes, a reader watermark is necessary and not sufficient, since generation g+1 can still reference a chunk allocated in g:
  - Storage is retired only as whole storage that no publisher root, current root or future root can reach.
  - It is then reclaimed only once every pin older than its retirement is released.
  - Everything that keeps an address holds the pin of its generation or owns its data: queued jobs, parked workers, callbacks, pending writes and results, identity caches. `Identity::Frozen` compares addresses and assumes one is never reused (`shared.rs:388-401`).
  - `pub_release_pages` (`MADV_DONTNEED` plus `PROT_NONE`) cannot be applied to storage any reader may still reach in one address space.
  - Its test is a queued reader pinned at g, plus a newer snapshot that keeps one child of g's layer.
- **Read-only base, in every build**: every byte of the frozen base is mapped `PROT_READ` for every thread, the publisher included, in ordinary builds as well, so that a stray write (user `@[extern]` code, a runtime bug) faults in its module instead of reaching the other modules (plan §3, §4). The base is:
  - the pre-freeze heap, including the runtime roots frozen before `allocator::freeze_base` (`checkpoint.rs:785-807`);
  - the mapped arrays;
  - the sealed publish generations.

  Mutable tails sit on pages apart from published bytes, or are checked at the writer. This is the per-lane write watch's successor, and it needs §3's separate module heaps to hold.

## 3. Module threads

- **One thread per module**, spawned for it and joined at its end, under the cap, as plan §3 has it. Its runtime, heap and overlay are destroyed with it, so no state of one module reaches the next. The spawn costs microseconds. The real price per module is `from_initialized_images`, to be measured. A reused thread would need an assertion at module start that every module-local entry is in its initial state, plus builds that run modules after different predecessors.
- **A heap per module**: arenas of the module's own, destroyed whole at the module's end. Results cross as bytes (§5), so nothing published points into them. By role, no allocation and no free by a module thread ever lands in the base's arenas; today a lane never frees into the base either (`in_forked_lane && is_base_mimalloc`). The per-module peak that status rows report and admission estimates comes from this allocator, since `/proc` no longer separates modules.
- **Mapped regions**: every region modules share is mapped by the publisher before the generation is sealed. A module maps nothing another module could map, since regions sit at fixed addresses (`MAP_FIXED_NOREPLACE`, `region.rs:284`). So no module registers or unregisters shared ranges in `IMMUTABLE_RANGES` (`obj.rs:2866`; `region.rs:325,333,1474,1678`), whose every change would also invalidate every thread's span cache, and `LANE_MAPPED_SLICES` and `LANE_MAPPED_LAYOUTS` go. `PROCESS_MULTITHREADED` is always set under threads: what that costs is measured in instructions per module against the lanes build.
- **Limits**: the CPU limit per module (1,800 s, `recovery.rs:128`), a module's memory limit and the OOM killer each end one lane today; a thread cannot be killed. Under threads the supervisor kills the build process and the module goes to the build-alone path (§1). The price is every module in flight, and the base rebuilt at the restart. How often each limit fires on Mathlib and the suite today is counted before the policy is final.
- **Runtime**: one `Rt` per module thread, bootstrapped as M2c's compiler worker is (`Meta::from_initialized_images`, `lean_meta/compiler_worker.rs`). That bootstrap shares only the imported directory's prefix (`interp.rs:1892-1905,1927`). The module's runtime also needs, at its record's generation:
  - the built modules' declarations;
  - their registration order;
  - the learned functions;
  - the per-runtime identifiers.

  Each comes from the snapshot or is rebuilt from it in the same order a lane sees today. Spelling this out per item is the first piece of work, before any thread runs a module.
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

1. **Runtime bootstrap.** Spell out, item by item, how the record's generation reaches a module runtime: declarations, registration order, learned functions, identifiers. Test it on one module against a lane-built one, and measure its cost per module.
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
   - A run that crosses a restage threshold, a saturated pool, and a cancelled module.
   - Recorded: wall, peak memory, kernel share, `from_initialized_images` per module, and `PROCESS_MULTITHREADED`'s cost per module.
4. **Then**, each with the same checks:
   - the background writer and in-memory install;
   - the supervisor;
   - restages by layer merge;
   - reclamation behind pins with its test;
   - full Mathlib three times.
