# Lean 4.37.0-rc1 on Apple Silicon

The branch pins the arm64 stock toolchain at commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. Stock Lake builds the smoke project locally, and the arm64 Leap kernel replays its exported proofs. LeapMeta compiles with 4.37 and the native Rust elaborator links. Building a Mathlib source module throughout with Leap still needs validation.

## Run the local edit loop

From the port worktree, use an exact-version project checkout and the usual Lake dependency cache.

```sh
python3 ports/lean-4.37-rc1/iterate.py build \
  --project ports/lean-4.37-rc1/smoke --memory-budget 8GiB --max-jobs 4
```

The runner samples available memory at the start of each backend attempt and limits worker concurrency. Use `doctor` in place of `build` to inspect the plan. The report includes the sample and the worker settings that were passed to the backend. On macOS Leap currently uses one exec-based file-build lane. Stock Lake uses the selected thread count. Each module has its own working set, so the budget is a scheduling estimate. See [the RAM experiment](mac-memory.md).

### Build the file you are editing

From a project pinned to 4.37.0-rc1, use `build --file Foo/Bar.lean` for a focused Lake build. For repeated edits, the bundled Lean Beam worker can keep the file's elaboration state in memory and save new module artifacts. Start it in one terminal, using an absolute session directory.

```sh
session="$PWD/.leap-port/beam-session"
mkdir -p "$session"
elan run leanprover/lean4:v4.37.0-rc1 lean-beam --root . --session-dir "$session" serve
```

From another terminal in the same checkout, run this after saving your edit. Substitute the path to the port's runner and the project-relative source file.

```sh
python3 /path/to/leap/ports/lean-4.37-rc1/iterate.py build \
  --project . --file Foo/Bar.lean --beam-session "$PWD/.leap-port/beam-session"
```

A successful report names the producing backend, `beam` or `stock`. An absent session falls back to the focused Lake build. A bad proof fails the request. If an import changes and Beam reports a stale dependency trace, follow the diagnostic to save the stale dependencies in Beam, or stop the session before updating them with Lake. Resource settings for a live worker are established when it starts. Build the downstream target with Lake when you need the entire project up to date.

In the 4.37rc1 smoke project, stock Lake accepted the worker's edited artifacts and both paths rejected an incompatible import change. On a larger Better Codes module with its own 4.36 pin, the saved proof declarations matched stock and the serialized linter log differed. [Apple Silicon edit measurements and reproduction](../../bench/edit-loop/better-codes.md)

We also edited `Set.inter_comm` and added a theorem in a disposable copy of Mathlib's `Mathlib/Data/Set/Basic.lean` at `31ce06ea` on 4.37rc1. Beam saved the module in 1.39 s and focused stock Lake built it in 1.78 s. The public and server `.olean` parts, `.ilean`, `.ir` and `.ir.sig` matched stock. The private `.olean` differed across backends. A fresh downstream `import all` saw the edited proofs in both builds, and stock `leanchecker Mathlib.Data.Set.Basic` accepted each. These are single-run measurements with warm imports.

## Metal experiment

The optional Metal shader hashes pairs of artifact digests. The CPU implementation supplies the reference. Run the same fingerprint on a built artifact tree with either backend.

```sh
python3 ports/lean-4.37-rc1/artifact_root.py path/to/lib/lean --backend cpu
python3 ports/lean-4.37-rc1/artifact_root.py path/to/lib/lean --backend metal --budget-mib 8
```

CPU remains the default. On an M4 Pro the two backends produced the same root for 114 `Init/Data/Array` artifacts. In a cached-helper run the complete Metal command took 78 ms. The same experiment took 27 ms on CPU. The probe also measures the batched operation by itself. See [measurements and reproduction commands](metal-probe/README.md).

## What is implemented

- Pinned LeapMeta to 4.37.0-rc1; the Rust runtime selects libuv from that pin (including `ELAN_HOME`) instead of hardcoding a 4.35 installation.
- Updated the runtime version primitives and release commit identity (`0b77e12952ad39077d80d8bd6b66d601f225c321`).
- Started the `.olean` v4 port: a data-size field follows the fixed header, and closure/library tables follow the data. The reader validates the exact version, commit and GMP encoding, and the writer emits empty relocation tables. Native closure relocation is explicitly unsupported, including when mapping succeeds at the preferred address. This should trigger the stock path rather than treating function pointers as ordinary persisted data.
- Separated Leap module artifacts using format version 2 and the full release-candidate identity. The build fingerprint includes `lean-toolchain`.
- Added `iterate.py`, which records each attempted backend, command, exit code, duration and log in a fresh JSON report. Backend results are never cached by this wrapper. Lake retains normal incremental builds; Leap adapters have a separate persistent output path.

Upstream format reference: [Lean 4.37.0-rc1 module.cpp](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/library/module.cpp). The runtime loaded the 704-module IR import closure of `Lean.Elab.Term` on macOS. Further coverage is needed for changes to runtime object layouts, expression hashing, externs, and module-level elaboration.

## Fast iteration and fallback

For a larger project, select a Lake target and allow enough time for cold dependencies.

```sh
python3 ports/lean-4.37-rc1/iterate.py build \
  --project /path/to/grh --target Main --timeout 1800
```

The default is a pinned, incremental stock `lake build Main`. A Leap adapter can be enabled explicitly once the port is validated. Build attempts run Leap first, then stock after a failure, missing executable or timeout. Reports retain the Leap failure even when stock succeeds. A stock result is reported as stock, never as a Leap success.

`--target` is passed as one Lake target. Omit it for default targets; use a module/olean target for a short edit loop. Keep the existing stock dependency cache for the exact pinned toolchain. Do not reuse 4.35 snapshots, exports, native libraries or `.olean` files.

Use `--config config.json` with this shape (start with `config.example.json`, whose empty maps keep unvalidated adapters disabled):

```json
{
  "toolchain": "leanprover/lean4:v4.37.0-rc1",
  "build": {
    "leap": ["/absolute/path/to/validated-build-adapter", "{project}", "{target}", "{out}"]
  },
  "verify": {
    "con-ron": ["/absolute/path/to/pinned-con-ron-adapter", "{export}", "{toolchain}"]
  }
}
```

The example shows the adapter interface. See [the export smoke test](export-smoke.md) for tested commands and inputs. Commands are argv arrays, not shell strings. Available substitutions: `{project}`, `{target}`, `{out}`, `{export}`, `{toolchain}`. Environment variables `LEAP_PORT_OUT` and `LEAP_PORT_TOOLCHAIN` carry the same output directory and pin. The adapter must use compatible binaries and put Leap outputs under `{out}`, separate from `.lake/build`. The wrapper does not convert Leap artifacts into stock `.olean` files. An adapter must only exit successfully when its requested target is completely built, with honest stand-in reporting; it cannot treat a successful process exit with failed module statuses as success. Existing Leap `build` needs a dependency set, stock exports, meta exports and parser exports; those must be regenerated for 4.37 before enabling it.

The wrapper itself has no source-result cache, so a failed/stale Leap attempt cannot suppress the next stock build. Each attempt starts a new process group; timeout/interruption kills and reaps the group. Default timeout is 300 seconds per backend; use a higher limit for large targets.

## Checking proofs

Con-ron and nanoda verify exported proof terms; they cannot replace parsing, elaboration or native compilation. Source fallback always needs stock Lean. The independent-checker path is a separate operation:

```sh
python3 ports/lean-4.37-rc1/iterate.py verify \
  --project /path/to/grh --config config.json \
  --export /path/to/full.ndjson --export-manifest /path/to/export.json
```

The exporter must supply a manifest with `toolchain` equal to the pin, `sha256` equal to the export's SHA-256, `includes_proofs: true` and `complete_closure: true`. These are provenance declarations by the exporter, not properties the wrapper proves. The exporter/checker adapter remains responsible for private proof bodies, dependency closure, correct statement identity and allowed axioms. No metadata normalization or unsupported declaration skipping is allowed to turn an incompatible export into an acceptance.

Checkers run in order: Leap, con-ron, nanoda, stock (only those explicitly configured). A stock *verification* adapter must actually kernel-check the export or its exact corresponding compiled development; there is no automatic `lake build` substitution for checking an NDJSON export.

Adapter exit contract:

- `0`: verified the entire requested input under the adapter's documented axiom policy.
- `1`: rejected; stop immediately. Another checker cannot override a rejection.
- `2`: unsupported toolchain/input; try the next configured checker.
- Any other completed exit, including a signal: checker error; stop.
- Missing executable or timeout: record it and try the next checker.

Most checkers do not natively implement these exit codes. Wrap them explicitly; a rejection must never be relabeled as unsupported. No configured checker means failure, not acceptance. A zero exit from a user-supplied adapter is trusted by this runner, so adapters must be reviewed and version-pinned. A 4.35 con-ron or nanoda binary is not a validated 4.37 checker.

## Reproduce the builds

The following commands build the port on an Apple Silicon development machine with the pinned arm64 toolchain installed.

```sh
export CARGO_TARGET_DIR="$PWD/.port-build/mac"
cargo build --locked --manifest-path elab/Cargo.toml
cargo build --release --locked --manifest-path kernel/Cargo.toml
(cd elab/lean-meta && lake build)
python3 -m unittest discover -s ports/lean-4.37-rc1 -p 'test_*.py'
```

Run the Mac runtime and proof smoke tests from the worktree root.

```sh
bash ports/lean-4.37-rc1/validate-mac-runtime.sh
python3 ports/lean-4.37-rc1/export-smoke.py --kernel .port-build/mac/release/leap-kernel
```

The runtime test executes stock-compiled Lean IR with Leap. The [proof smoke](export-smoke.md) exercises Leap, con-ron and nanoda on the same export, including a corrupted proof and an unavailable Leap executable. The existing Linux worker route is `validate-remote.sh`. Keep caches for each OS and toolchain separate. The Mac source backend still needs regenerated file-build inputs, comparison to stock on real project modules, and measurements of warm Mathlib edits.
