# M2a: one elaborator process — the thread model and the pool

Design for review (Fable, Astra) before the build-out, stacked on the M1 head `speed-arch-zygote-wip` at `a26221a2e2`. Plan §4: one elaborator process, a thread per module over the frozen base mapped read-only, a build-wide pool at core count, the kernel in its own process; the zygote, the checkpoint round trip and the inline restages go; artifacts are written in the background; a supervisor restarts the build process from written artifacts after a crash. Pass: artifact hashes equal between 1 and 8 threads on three consecutive full builds, M1's checks, kernel time under 4%.

## 1. Processes

- **Supervisor**: today's `leap build` parent. It runs the build process and, when that dies, starts it again resuming from the artifact store and status rows, as `LEAP_BUILD_CHECKPOINTS` resumes today (`withdraw_stale`, `checkpoint.rs:1760`). A module in flight at two consecutive crashes is built alone in a single-module process (today's lane path, `driver.rs:696-769`, kept for that) and the build process skips it (plan risk 4).
- **Build process**: one address space with
  - the *publisher* thread: today's zygote loop (`recovery::fork_lanes`, `recovery.rs:470`) minus the fork: claim and priority (`Zygote::claim`, `Lane::best`), install, absorb, publication, memory admission (`admits_another`);
  - *module threads*: a fixed set of `cores` threads, each running one module at a time;
  - the *background writer*: writes artifacts and status rows off the module's critical path.
- **Kernel process**: as today. A module's session is a thread in the kernel process opened from the latest frozen snapshot (`BuildKernel::fork_async`, `worker.rs:562`) with its catch-up imports (`kernel_lane_extra`, `driver.rs:745-757`); a module thread connects to it as a lane does.

## 2. Generations, snapshots and readers

- **Generation**: a sealed publish epoch. At each dispatch the publisher seals, as it does before a fork today without the fork (`seal_zygote_for_fork`, `recovery.rs:367`: `obj::seal_for_fork`, `allocator::seal_publish_for_fork`), and the module thread's view is taken at that generation. M1's copy-on-epoch writes (`Shared::deref_mut`, `shared.rs:416`; the interners' `ensure_epoch`; `pub_layers` promotion in `LaneMap`/`LayeredMap`/`FrozenMap`) then keep every later publisher write off storage reachable at a sealed generation. Under threads this is the reader's only protection, so M1's count 1 (zero publisher writes to published bytes) becomes a correctness condition, not a memory one.
- **A module's view**: today a lane rewrites the handle shells of its forked copy in place (`driver.rs:713-727`: `cx.e`, `cx.e.m`, `info`, `xcache`, `env`, `modules`, `export`, `ps` with its rebox, tokens, hygiene, `stx_tmpl`, `lean_meta`, `artifacts`, `held`, `renamed`). Each of those 14 gets `fn view(&self) -> Self`: a new value whose published parts are copies of the sealed handles (addresses, no counts written) and whose private delta starts empty. `LaneMap::layer_for_lane`'s assertion becomes the view's precondition: the source is sealed.
- **Reader protection**: a module thread registers its generation in a reader table at dispatch and leaves at its end, a parked thread included. Retirement records storage superseded at generation g with g. Reclamation (`allocator::pub_release_pages`, or reuse) runs for that storage only once every registered reader's generation is newer than g. `pub_release_pages` cannot be used as it is: `MADV_DONTNEED` plus `PROT_NONE` in one address space faults any reader still there, which the reader table rules out. Until reclamation is built, M1's `mem::forget` stands and nothing is reclaimed. The slice runs that way.
- **Read-only base**: the debug mode maps sealed publish chunks `PROT_READ` for every thread, the publisher included, so any write to a sealed generation faults with its stack. It replaces the per-lane write watch, and the nightly keeps it (plan risk 2).

## 3. Module threads

- **Runtime**: one `Rt` per module thread, made as M2c's compiler worker makes one (`Meta::from_initialized_images`, `lean_meta/compiler_worker.rs`): it shares the images, the initialized constants and the imports directory, and has its own stacks and extension tables. The thread's small-object allocator is its own (`obj::FREE`, `allocator::join_fresh_heap`). Lean tasks stay fibers on the module's thread (`lean-rt/src/tasks/mod.rs`).
- **Overlay for the base's mutable cells**: `LANE_OVERLAY` (`obj.rs:372`), a process-wide `OnceLock` set by `after_fork`, becomes a field of the module's runtime, reached through the runtime pointer and shared by the module's blocking workers. Admission changes from `rc == 0` to cells inside the frozen base's ranges (risk 12): a cell a module thread made and made persistent is its own.
- **Thread-locals** (`ideas/m1-statics-tls.md`): the 72 module-local entries are per thread already when a thread runs one module at a time, and are reset at a module's start. The build configuration and published caches that reach lanes only through the main thread's TLS today (`IMPORTS`, `RECORDS`, `TOOLCHAIN`, `REGION_HEADERS`, `TOKENS`, `QUOT`, …) become process-wide values, set before the first dispatch and immutable after it, or published layers where the publisher adds to them. The fork-only statics retire.
- **Allocator routing**: module threads allocate from the ordinary heap (`tls_mode` 0). Only the publisher allocates in the publish arena. The private arena's `MADV_DONTFORK` and the lane arena go with the forks.

## 4. The pool

- One build-wide pool of `cores` tokens. A running module thread holds one. A blocking worker (`tasks/blocking.rs:170`) takes one or runs inline on its module thread when none is free, so a module can always progress. M2c's compiler workers draw from the same pool later.
- Scheduling is today's: the publisher picks the next module by `Lane::best` priority among ready ones and hands it to an idle module thread when memory admits it (`admits_another`).

## 5. A module's end

- **Handoff, not round trip**: today a lane serializes the module to the store and the zygote reads it back whole (`Zygote::install`, `checkpoint.rs:935`, through `restore_artifact_with_trust`), with learned functions and parser reports in files (`absorb_learned`, `absorb_parser_reports`). Under threads the module thread passes an owned result to the publisher: the artifact's sections in memory plus learned functions and parser reports. The publisher installs from those bytes with the same restore code, so a thread-built module enters the base as a lane-built one does, and the background writer writes the same bytes to the store.
- **Lean objects** entering the base are made persistent by the publisher after the module's thread has ended, so the freeze walk meets no live concurrent count (`freeze_persistent`, `obj.rs:3171`).
- Later, once hashes hold: installing from the module's own structures instead of decoding its bytes.

## 6. Restages

- Simp and instance restages stop forking helpers (`restage_simp`, `restage_inst`). The publisher merges the overlay layers into a new published layer between dispatches.
- The kernel restage stays inside the kernel process, triggered by its replay volume as today (`restage_kernel`, `poll_restages`).

## 7. The first slice

1. `LEAP_BUILD_THREADS=N`. The publisher is today's zygote loop, and dispatch replaces the fork closure. The 14 views, the overlay per runtime and the shared configuration are in. The disk round trip stays, with install unchanged, to bound the change. Nothing is reclaimed.
2. On CompPoly (466 modules), then the ContDiff.Basic closure (2,059 modules), both from source:
   - artifact hashes equal to the lanes build's, and between 1 and 8 threads;
   - the read-only-base debug mode clean;
   - wall, peak memory and kernel share recorded.
3. Then, each with the same checks:
   - the in-memory handoff and background writer;
   - the supervisor;
   - pool tokens for blocking workers;
   - restages by layer merge;
   - reclamation behind the reader table;
   - full Mathlib three times.

## 8. For review

- **Seal per dispatch.** It costs a sealed tail per dispatch (memory rule 3), as a fork does. The alternative is to seal per batch of dispatches.
- **Overlay admission.** Admitting cells by base range is stricter than `rc == 0`. Does any cell a lane writes today lie outside the base and still need the overlay?
- **Restore path.** Is decoding the module's own bytes an acceptable first install, as the one path that is known to give lane-equal artifacts?
- **Memory admission.** The pool's admission keeps today's rule (1 GiB margin, `LANE_MEMORY` 1.5 GiB) until threads' own memory is measured.
