# Optional Metal acceleration for the Mac port

The Mac port includes an experimental Metal compute shader for batched SHA-256 and a command to fingerprint an artifact directory. On the M4 Pro, parallel CommonCrypto was faster at every measured size, so the edit loop uses CPU by default. The commands and timings are in the [probe README](metal-probe/README.md). The sections below describe how to evaluate further operations.

## Scope and first experiments

Keep a complete CPU path and add optional Metal compute operations behind a small backend interface. Candidate workloads are large batches of independent integer/finite-field operations, hashing, and the NTT/MSM work of a future zk proving backend. These are hypotheses to measure on actual application inputs, not promises that the current Leap stack or zk backend exposes these operations already. First profile to establish whether any candidate matters to total time.

Term elaboration, definitional equality and the kernel's irregular dependency traversal stay on CPU initially. Do not assume a general Lean `decide` computation can be translated to a GPU shader. If a specific decision procedure has a batch-friendly implementation, compare its end-to-end cost and correctness separately. Metal support is not compilation of arbitrary Lean to GPU code.

Prototype one real operation with a CPU reference and precise integer semantics. Select the operation from profiles; an isolated vector addition benchmark would establish dispatch plumbing, not a Leap speedup. Do not introduce a proving backend or select a curve merely to produce a GPU benchmark.

## Shared memory policy

Apple Silicon CPU and GPU share system memory ([Apple resource storage guide](https://developer.apple.com/documentation/metal/choosing-a-resource-storage-mode-for-apple-gpus)). Metal allocations therefore belong to the same overall build budget as elaborator workers, compiler processes and CPU caches. GPU capacity is not a second independent RAM allowance.

Reserve GPU work before dispatch: inputs, outputs, scratch, retained pipeline resources and all in-flight batches. Attribute memory carefully to avoid double-counting shared buffers already included in the measured process footprint. Track reservations as forward estimates and reconcile them with observations. Shared storage still requires explicit CPU/GPU ownership and synchronization.

Use device capabilities, allocation limits and the advisory [`recommendedMaxWorkingSetSize`](https://developer.apple.com/documentation/metal/mtldevice/recommendedmaxworkingsetsize), bounded by the application budget and observed system pressure. The recommendation is not a hard process memory cap. Start with one bounded queue and few in-flight batches. Under pressure reduce batch size and concurrency, stop admitting new GPU work, and reclaim completed buffers/caches. Restore capacity gradually after recovery.

Buffers referenced by in-flight commands cannot be reused or freed merely because a timeout occurred. Retain them until safe completion or controlled worker teardown. GPU error recovery must preserve the same CPU/checked result contract as ordinary execution.

## Correctness and fallback

Proposed selection, not implemented: `--compute-backend auto|cpu|metal`. `auto` uses Metal only for validated operations with a measured crossover threshold. Small inputs, unavailable devices, unsupported capabilities, memory pressure and backend errors use CPU. Report the actual backend and fallback reason. Never label CPU completion as GPU acceleration.

Use exact integer/field encodings with documented overflow/reduction rules. Differential-test boundary values, random batches, malformed lengths and all supported device variants against the CPU implementation. Compare final results, not just kernel completion. Serialize/export the same proof statements and dependencies regardless of backend.

Define the trust boundary before enabling an operation. For proof search or witness production, use GPU output as an untrusted candidate checked by the existing checker or proof verification protocol. A GPU answer cannot directly justify `decide`, a theorem, or a kernel acceptance. Operations inside a trusted checking path need a justified validation method or an explicitly reviewed trust expansion; checking a few random outputs is not a substitute for this contract. Never convert an acceptance disagreement into a successful fallback: preserve it as an error and diagnostic.

## Acceptance gates

1. Record chip, OS, Metal capabilities and exact compiler/shader identities; establish CPU correctness and performance baselines.
2. Implement one profiled operation with differential and negative tests. Retain the CPU-only build on other platforms.
3. Measure complete work: packing, allocation, synchronization, dispatch, compute, validation and integration. Separate first-use pipeline compilation from warm runs; report GPU-only timing only as a component.
4. Repeat under small and large shared-memory budgets and concurrent CPU load. Report process footprint/reservations, pressure, throughput, latency and fallback counts.
5. Enable automatic selection only where end-to-end performance improves and the correctness/trust gates pass. No claimed Mathlib, compilation or zk proving speedup until measured in that workload.
