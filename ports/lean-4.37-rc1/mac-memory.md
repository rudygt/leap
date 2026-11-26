# Apple Silicon development with an elastic memory budget

Requested direction: make the 4.37rc1 branch useful for local Mac iteration, with RAM controlling parallelism and retained caches. This is a design, not implemented Mac support or measured performance. The user has redirected the port toward Mac development; do not let the earlier Boat-only workflow become an architectural dependency.

## Existing mechanisms to preserve

`elab/src/build/recovery.rs` chooses at most eight lanes from cores, module count and available RAM. Its current estimate is 2765 MiB per lane, measured on Linux project builds. `elab/src/build/checkpoint.rs` already delays module admission under memory pressure and retires idle lanes after 30 seconds. Adapt these mechanisms rather than adding an independent scheduler with a conflicting budget. Re-measure the lane estimate on Apple Silicon.

## Portability comes first

The native backend currently embeds `x86_64-unknown-linux-gnu` triples and x86 CPU options (`elab/lean-native/src/{emit,lib}.rs`). Region mapping uses Linux `MAP_FIXED_NOREPLACE`. Memory measurement, process supervision and cache admission read `/proc` and cgroups. A Mac build cannot be obtained merely by replacing the memory reader.

Introduce a small platform layer for process-tree accounting, usable memory headroom, pressure signals, mapping, and process supervision. Keep Linux cgroup behavior. On Mac, use native OS measurements and label the accounting metric accurately rather than calling it Linux PSS. Ordinary hinted mmap plus checked relocation can provide a correctness-first mapping path without forcibly replacing existing mappings. Validate both requested-address and relocated paths.

Start with stock Lean's native Apple Silicon toolchain and a functioning Leap interpreter path. Audit interpreter imports and initialization for native-backend dependencies before promising that mode. Port LLVM target selection, linker conventions, symbols and dynamic loading before enabling Leap native compilation on Mac. Avoid an emulated x86 path as the assumed performance baseline.

## One memory budget

Proposed user interface, not implemented:

```text
--memory-budget auto
--memory-budget 8GiB
--max-jobs 4
```

The budget covers the whole local build: elaborator workers, kernel workers, compiler subprocesses and retained caches. Do not let each subsystem independently consume the entire budget. In automatic mode, retain headroom for macOS, the editor and other applications; incorporate current pressure rather than deriving the budget from total RAM alone. An explicit budget remains subject to pressure-based admission control.

Allocate the minimum useful foreground working set first, then additional workers, then warm caches. Admit work using estimated incremental private memory plus a safety margin. Learn estimates from observed module/process peaks, initially conservatively. If no work fits, run at most one oversized job under a visible policy or stop and report the required headroom; do not wait forever.

Under pressure, stop admitting background work, evict reconstructible caches, and retire idle workers at module boundaries. Preserve active proof state. Resume gradually after sustained recovery, with hysteresis to prevent worker/cache oscillation. Existing process restart and checkpoint mechanisms are useful boundaries for returning retained allocator memory to the OS. Eviction alone does not guarantee that an allocator returns RAM immediately.

Use separate versioned disk artifacts for cold state. Retain frequently used, safe-to-reconstruct state in RAM only within the budget. Never evict live objects still referenced by elaboration or the kernel; add ownership/lifetime boundaries before claiming caches can be discarded independently.

## Keep the edit loop usable

Prioritize the requested file and its affected dependency closure. Reuse exact-version stock Mathlib dependencies. Run broad regression and whole-project work separately. Preserve the existing build-versus-proof-check distinction: stock Lean is the source-build fallback, while pinned con-ron/nanoda adapters are optional proof-checking backends. None of these is inherently a low-memory backend; measure them.

Do not disable kernel checking as a RAM optimization. Memory policy changes scheduling and caching, not theorem validity. Exported artifacts must retain exact toolchain identity, complete dependency/proof information, and backend provenance.

A soft budget can control concurrency and retained caches; it cannot guarantee that every individual Mathlib/GRH module fits arbitrary RAM. Report an oversized module clearly. Optional remote overflow to Hetzner is a later policy, requiring a configured connection and matching toolchain; local correctness must not depend on it.

## Acceptance sequence

1. Compile and run small stock/Leap cases natively on arm64 macOS; preserve accepted and must-reject outcomes.
2. Validate module-region relocation, process timeout/reaping, and memory accounting on Mac.
3. Run small Mathlib source targets using freshly generated 4.37 inputs, recording stock fallbacks.
4. Repeat a representative warm-edit workload under explicit 4/8/16 GiB budgets where feasible. Report wall time, process-tree footprint, swap change, cache reuse, worker count and fallback counts. These are experimental budgets, not supported minimum-RAM claims.
5. Apply external memory pressure while building. Verify that admission shrinks and recovers without corruption, false success or deadlock. Measure sampler overhead separately.

Keep the unvalidated native backend and independent checker adapters disabled until these gates pass.

## Metal

The requested optional GPU path is specified in [Metal acceleration](metal.md). GPU buffers and in-flight work share the same memory budget with CPU workers and caches. Begin with measured batch operations and a complete CPU fallback; general elaboration/kernel acceleration remains a separate research question.
