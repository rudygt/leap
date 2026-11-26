# SHA-256 parent batches on Metal

This Mac probe hashes each consecutive pair of 32-byte digests. It applies standard SHA-256 once to the 64-byte concatenation. The CPU implementation uses CommonCrypto and distributes groups of 256 parents over Grand Central Dispatch. The Metal compute shader assigns one GPU thread per parent. Every GPU output is compared byte for byte with the CPU implementation before the probe publishes it.

Run from this directory with the Apple command line tools installed.

```sh
./run.sh --backend metal --parents 65536 --budget-mib 8
./run.sh --backend cpu --parents 65536 --budget-mib 8
./run.sh --backend auto --input child-pairs.bin --output parents.bin --budget-mib 1
```

Each input record must contain exactly 64 bytes. Empty files produce empty output. The probe creates the requested output path only after it has checked all results and refuses to replace an existing file. Without an input file, it generates reproducible data. Standard output carries a JSON report including the SHA-256 of the concatenated output digests.

Choose `metal` to require an actual GPU dispatch for nonempty input. The experiment's `auto` mode attempts Metal and records a fallback reason if it needs to run on CPU. A CPU/GPU disagreement fails the run. `--budget-mib` caps logical bytes for the CPU reference and Metal input/output arrays. Pipeline objects, driver memory and allocator overhead add to the process footprint. The probe processes large files one chunk at a time. In `auto` mode it samples macOS VM pressure before setup and at each chunk boundary. A critical reading releases the completed GPU resources and limits subsequent CPU chunks to 4,096 parents (384 KiB of array payload). A run that switched backends reports `mixed` and counts the parents each backend produced. In the pressure-transition test on the M4 Pro, an injected critical reading after the first 8,192 parents moved the remaining 8,808 to CPU and the digest matched a CPU-only run.

## First measurement

Apple M4 Pro, macOS 15.7.5, Apple clang 17.0.0 (clang-1700.0.13.5). Each row used the same shader, SHA-256 `68a730290fa8bd9e9d10628d8d8f9afa817a6fea82a7648ae1f21e9a3a7357a4`. The workload was generated, and each GPU digest matched CommonCrypto.

| Parents | Buffer budget | Dispatches | GPU dispatch + wait | CPU reference on the same inputs |
|---:|---:|---:|---:|---:|
| 65,536 | 1 MiB | 8 | 8.20 ms | 2.79 ms |
| 65,536 | 8 MiB | 1 | 4.37–4.51 ms | 2.27–2.29 ms |
| 1,048,576 | 8 MiB | 16 | 29.34 ms | 21.86 ms |

The middle row gives the range of three runs. The other rows each give one observation. For 1,048,576 parents, the probe took 95.60 ms with Metal, including 29.95 ms of setup and a full CPU comparison, and 40.79 ms in CPU-only mode. These totals cover generation, digest aggregation and execution inside the probe. The wrapper caches the compiled host in the worktree's ignored `.port-build/metal` directory. On an unchanged build, the command still pays for process launch and pipeline setup. Set `LEAP_METAL_CACHE` to choose a different cache directory. The parallel CPU path was faster at these sizes.

In automatic mode the probe also checks macOS memory pressure between chunks. Under critical pressure it releases completed GPU buffers and finishes on CPU with chunks of at most 4,096 parents. The report counts the digests completed on each backend.
