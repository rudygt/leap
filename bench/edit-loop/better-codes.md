# Editing the 64.02-bit Better Codes submission on an M4 Pro

We measured the interval from changing a proof to seeing diagnostics and to producing an artifact another module can import. The workload is BitWonka's [binary lower submission](https://github.com/proximity-prize/proximity-prize/commit/b5305f3129ed90875c37d00f13c4e3bde6b3f581). The checkout pins stock Lean 4.36.0 (`611c117b`), ArkLib `151fd294` and Mathlib `fc4f59e5`. The [public verification run](https://github.com/proximity-prize/proximity-prize/actions/runs/45833759678) is separate from these local build measurements.

## The published candidate

Stock Lake built the unmodified `ProximityPrize.SubmissionBinaryLower.Solution:olean` target in about 98 min 5 s on the Mac with `LEAN_NUM_THREADS=4`. The submission itself started without build artifacts. Dependencies used a warm cache and Lake rebuilt stale inputs. All 488 submission modules built. Lake counted 9,751 jobs across the dependency graph, including up-to-date jobs. The initial wall time is taken from the creation and final write of the build log. Other experiments shared the machine during this run.

The candidate proved `ProtocolClaim 6402 78643482 268435456`. Its axiom report contained exactly `propext`, `Classical.choice` and `Quot.sound`, the three allowed by the binary-lower benchmark.

Once warm, a focused stock Lake build of this same target took a median 4.56 s with no changes (three runs). Wrapping `Binary6402Dispatch.every_1 i` in `id` changed the final proof body and took a median 9.06 s to rebuild (two runs). A reference to an unknown constant failed in 9.17 s. Restoring the published proof took 9.29 s and left the checkout clean.

On that exact top-level edit, the warm Beam diagnostics took 0.30 s. In a separate trial starting from the original worker document, saving the edit and its artifacts in one command took 9.52 s. The edited `.olean` and `.ilean` matched an independent stock build byte for byte. That stock build took 12.26 s in the private copy, compared with the 9.06 s stock median above. The sample establishes fast diagnostics on this leaf and leaves the artifact build advantage inconclusive. Lake accepted the checkpoint as current in 4.80 s. The invalid edit produced one diagnostic in 0.33 s and the failed save preserved the prior output files.

## Full build through Beam

Beam built the complete, unmodified candidate on the M4 Pro in **2 h 11 min 55 s**, including worker startup. The stock Lake run took approximately **1 h 38 min 5 s**. Beam took about 33 min 49 s longer (34%) in these runs. Stock rebuilt 88 ArkLib modules along with the local package and shared the machine with other trials. Beam had the resulting external artifacts available from the start. Each method ran once.

| Full candidate build or check | Wall time |
|---|---:|
| Stock Lake source build | 1 h 38 min 5 s |
| Beam source build, through the last checkpoint | 2 h 11 min 55 s |
| Stock Lake freshness check after the Beam build | 4.65 s |

All 492 modules produced checkpoints. Lake reported all 9,751 jobs up to date. Stock Lean compared all 43,188 declarations, including 31,642 theorems, across the two builds. Every declaration type and available body matched. Both final theorems had the same score, radius and three axioms. All 492 `.ilean` files and 132 `.olean` files were byte-identical. In 120 modules the saved linter-log entry count differed. A further 240 modules had different bytes with equal entry counts for every extension. In one of those, `B6402CellBounds`, all 17 differing bytes came from a generated name changing from `_uniq.2108` to `_uniq.2109` and the cached hashes of that name and its child. The remaining binary differences have not been individually classified.

The original import graph periodically allowed only one file to run. For example, `Live6402_156` took 73.56 s to sync and another 5.90 s to checkpoint, with stock Lake reporting 67 s for the same module. For a new checkout on this workload, stock Lake was the faster build. For repeated changes in an open file, Beam's warm diagnostics remain much quicker. The CSV gives timings in checkpoint completion order. Its last timing column includes any wait for the single owner's save lock. [Per-module timings and binary comparisons](better-codes-full-build.csv) · [Overall measurements](better-codes-results.json)

The candidate's import graph contains 492 local modules, including four benchmark modules, and 1,301 direct local import edges. A three-module control showed that calling `lean-beam close-save` on the top file of an empty build lets Lake compile the missing imports. To measure Beam across the full graph, we started with an empty root-package build directory and kept the pinned third-party package artifacts from the completed stock run.

The driver opens one Beam owner and elaborates up to four files at a time. A file becomes eligible once Beam has saved and checked each local import. For each file, it runs `sync`, checks for errors, confirms that an `.olean` has yet to appear, and calls `close-save` on the same document version. Every checkpoint must have the expected source hash and artifact set. The owner serializes saves while other files can continue elaborating. A separate stock `lake --no-build build` checks whether Lake accepts the completed candidate as current. [Beam's checkpoint concurrency contract](https://github.com/leanprover/lean-beam/blob/10c7238efd7915bba2a7cca951c32b8485b8fa2e/docs/SYNC_AND_DIAGNOSTICS.md#L150-L157)

To repeat the full build, give the driver a clean private checkout at the submission revision with built dependencies under `.lake/packages` and an empty root build. Supply a new log directory outside the checkout. The driver writes each module's diagnostics and save result there, along with the overall wall time. For the measured run we supplied the earlier stock build log via `--stock-log` to prioritize long dependency chains. The driver can also schedule by import depth alone.

```sh
python3 bench/edit-loop/better-codes-full-beam.py \
  --workspace /path/to/disposable-proximity-prize \
  --target ProximityPrize.SubmissionBinaryLower.Solution \
  --log-dir /tmp/better-codes-beam-run
```

To compare the contents of a module with its independently compiled stock version, pass the two build directories and one or more module names to the comparator. It reads both artifacts with the submission's own Lean release and checks the declaration information, types and available bodies. It also reports differences in the number of entries saved by each environment extension.

```sh
elan run leanprover/lean4:v4.36.0 lean --run bench/edit-loop/CompareBeamModules.lean \
  /path/to/stock/.lake/build/lib/lean /path/to/beam/.lake/build/lib/lean \
  ProximityPrize.SubmissionBinaryLower.Solution
```

## Same-file edits

The arithmetic case changes the last tactic in `P64C7ProfileArithmetic.profile_algebra` to `exact id (by nlinarith only […])`. The original and edited modules have different `.olean` hashes. Imports were built ahead of time. Each timing includes starting the CLI process. The Beam measurements reuse a live worker from the pinned Lean installation. The Mac was also building the rest of the submission. [Individual timings and artifact hashes](better-codes-results.json)

| Operation on the edited arithmetic proof | Wall time | What finished |
|---|---:|---|
| `lean-beam sync` | 0.31–0.32 s, 3 edits | Diagnostics for the new document version |
| `lean-beam save` | 8.06–8.09 s, 2 edits | New `.olean` and `.ilean`, both byte-identical to stock |
| `lake build +ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic:olean` | 11.73–12.16 s, 2 edits | Stock module build |
| `lake --no-build build` on the edited module immediately after the Beam save | 6.38–6.59 s, 2 checks | Lake accepted the saved artifacts as current |

Replacing the proof with `exact True.intro` produced a type mismatch at line 81 in 0.35 s. Beam's `sync` command can exit zero when it successfully *delivers* an error. Read `result.readiness.save_ready` and the error count before accepting an edit. The `save` command failed on the same bad edit and a corrected proof subsequently saved successfully.

In the 4,510-line `B6401QuotInterp` module, changing the final `nlinarith` proof took 2.76 s to diagnose in the warm worker and a further 11.05 s to save. A stock rebuild of the edited source took 69.01 s. Lake accepted the checkpoint as current. The `.ilean` files matched byte for byte. The `.olean` files differed. Reading both with the pinned Lean release gave the same imports, declaration names and all 483 `ConstantInfo` records, including theorem types and proof bodies. Stock serialized a `Lean.Linter.lintLogExt` entry that the worker omitted. Checkpoint timing therefore describes a developer build with a measurable difference in saved linter data.

A dependency-change control altered an imported definition's type from `Nat` to `String` while its consumer was open. Beam refused the stale checkpoint and preserved the existing artifact. A focused Lake build and a refreshed worker both reported the expected type error in the consumer.

## Reusing earlier builds

A second experiment on the arithmetic module alternated two proof versions in a private copy of the checkout. With Lake's local artifact cache enabled for the root package, restoring three previously seen versions took 7.15, 6.22 and 6.18 s. Rebuilding the corresponding versions with the cache disabled took 19.55, 13.91 and 12.72 s. The cache produced the original `.olean` bytes for each version. Recording the initial state took 6.34 s. Compiling a previously unseen edit still took 16.65 s. The cache occupied 40.16 MiB after recording both versions. Even a successful restore scheduled 8,889 Lake jobs.

We repeated the up-to-date check on that graph with 1, 2, 4 and 8 threads, three times per setting in varying order. Median wall times were 7.37, 6.55, 6.39 and 7.25 s. At four threads the process tree used a median of 7.12 s of system CPU. Increasing parallelism to eight workers added overhead in this test.

A compiler snapshot also helped a new proof edit near the end of `P64SubstitutionVanish`. With the same Lake-generated module setup and one compiler worker, ordinary compilation took a median 4.54 s and loading the original snapshot took 3.47 s over four builds per route. Both routes produced the same edited `.olean` in every run and rejected the bad proof at line 283. Snapshot creation added 2.89 s and used 148.6 MiB. The snapshot-generated `.ilean` lost the enclosing declaration name on 222 of 398 source usage ranges. The experiment confines these outputs to a temporary directory.

## Preventing unnecessary downstream builds

The submission puts 1,131 `by decide +kernel` proofs in 49 numbered `KernelMoment` files. Each file imports the common definitions in `B6402DimensionBudget`. Each file after the first also imports the preceding numbered file. We tested that second import in a disposable copy using modules 0 through 3 and an identical consumer that explicitly imports all four and uses their theorems `g0`, `g24`, `g48` and `g72`.

With both graphs warm, we changed a proof body in module 0 and built the consumer with stock Lake. On the second trial we used a different proof edit and reversed the order of the two graphs. Both edits changed module 0's `.olean`.

| Imports in modules 1–3 | First edit | Second edit | Modules rebuilt |
|---|---:|---:|---|
| Each also imports its predecessor | 50.06 s | 54.75 s | 0, 1, 2, 3 and consumer |
| Each imports the common definitions directly | 20.53 s | 20.63 s | 0 and consumer |

The chained build recompiled all three intermediate modules even though their `.olean` bytes remained unchanged. Removing three imports saved 59–62% on these two edits. Keeping imports explicit at the consumer is essential because the consumer uses proofs from all four modules.

We also built all 49 moment modules from scratch with warm dependencies. On the original serial graph, Lake's reported module times summed to 32 min 46 s. On the changed graph, explicit batches of at most four modules took 12 min 8 s combined, including the repeated Lake invocations. The aggregator and the first real consumer, `KernelPriceTarget0`, took a further 29 s. The samples ran under different concurrent machine loads. For all 49 modules and that consumer, stock Lean compared 2,432 declaration records, including 2,360 theorem constants. Every type and available proof or definition body matched the original. The test of the patched graph ends at the first consumer.

For the full corpus, the patch generator removes the 48 predecessor imports and changes the first downstream consumer, `KernelPriceTarget0`, to import all 49 via a new `KernelMomentAll` module. It checks the pinned revision and prints a diff. To try it on a disposable checkout, run from the Leap repository.

```sh
python3 bench/edit-loop/better-codes-moment-patch.py /path/to/disposable-proximity-prize > /tmp/moments.patch
git -C /path/to/disposable-proximity-prize apply --check /tmp/moments.patch
git -C /path/to/disposable-proximity-prize apply /tmp/moments.patch
```

Parallelizing a single moment file showed little benefit. Compiling the same changed `KernelMoment34` source with one, four and eight threads took 58.19, 58.35 and 58.80 s. Each build used roughly one core and produced identical `.olean`, `.ilean` and C files. These direct invocations reused the same Lake-generated setup and exclude Lake's own dependency checks.

## Reproduce

Run in a checkout of the pinned submission. The repository's default Lake target covers the public contracts. The submitted candidate has its own module target.

```sh
lake build +ProximityPrize.SubmissionBinaryLower.Solution:olean
```

For repeated edits to one proof, start the included worker in a terminal. Keep it alive while editing.

```sh
elan run leanprover/lean4:v4.36.0 lean-beam --root . serve
```

From the same checkout, save the source file in your editor and run either command according to the result you need. Use `refresh` when reopening after an imported source changes. An edit to a dependency also warrants a final Lake build of the candidate to update its downstream modules.

```sh
file=ProximityPrize/SubmissionBinaryLower/P64C7ProfileArithmetic.lean
elan run leanprover/lean4:v4.36.0 lean-beam --root . sync "$file"
elan run leanprover/lean4:v4.36.0 lean-beam --root . save "$file"
```

To repeat the private compiler snapshot experiment from the Leap repository, point the script at the prebuilt checkout.

```sh
python3 bench/edit-loop/better-codes-snapshot.py /path/to/proximity-prize
```

The Beam benchmark edits the arithmetic proof in a disposable prebuilt copy and compares the resulting files with stock Lake. It also checks rejection and recovery.

```sh
python3 bench/edit-loop/better-codes-beam.py --disposable-checkout /path/to/disposable-proximity-prize
```
