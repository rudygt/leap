# Lean 4.37.0-rc1 iteration port (work in progress)

This branch ports Leap from 4.35 to `leanprover/lean4:v4.37.0-rc1`, targeting Mathlib and the current GRH development. It starts from Leap main `3a52be9dd2170969b759fa287bd76c2918c9eed7`. Keep it separate from the ongoing 4.35 work: this is **not yet a validated 4.37 Leap build**.

## What is implemented

- Pinned LeapMeta to 4.37.0-rc1; the Rust runtime selects libuv from that pin (including `ELAN_HOME`) instead of hardcoding a 4.35 installation.
- Updated the runtime version primitives and release commit identity (`0b77e12952ad39077d80d8bd6b66d601f225c321`).
- Started the `.olean` v4 port: a data-size field follows the fixed header, and closure/library tables follow the data. The reader validates the exact version, commit and GMP encoding, and the writer emits empty relocation tables. Native closure relocation is explicitly unsupported, including when mapping succeeds at the preferred address. This should trigger the stock path rather than treating function pointers as ordinary persisted data.
- Separated Leap module artifacts using format version 2 and the full release-candidate identity. The build fingerprint includes `lean-toolchain`.
- Added `iterate.py`, which records each attempted backend, command, exit code, duration and log in a fresh JSON report. Backend results are never cached by this wrapper. Lake retains normal incremental builds; Leap adapters have a separate persistent output path.

Upstream format reference: [Lean 4.37.0-rc1 module.cpp](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/library/module.cpp). The runtime object layouts, Expr hashing, compiler IR, new externs and LeanMeta API compatibility still need build/runtime validation. Reading the new framing does not establish compatibility with the objects inside it.

## Fast iteration and fallback

Run these commands **on the designated worker VM**, following `AGENTS.md` and that worker's `WORKER-RULES.md`. Host Lean/Rust compilation is prohibited by the repository rules.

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

These are adapter interfaces, **not existing working con-ron/nanoda integrations**. Commands are argv arrays, not shell strings. Available substitutions: `{project}`, `{target}`, `{out}`, `{export}`, `{toolchain}`. Environment variables `LEAP_PORT_OUT` and `LEAP_PORT_TOOLCHAIN` carry the same output directory and pin. The adapter must use compatible binaries and put Leap outputs under `{out}`, separate from `.lake/build`. The wrapper does not convert Leap artifacts into stock `.olean` files. An adapter must only exit successfully when its requested target is completely built, with honest stand-in reporting; it cannot treat a successful process exit with failed module statuses as success. Existing Leap `build` needs a dependency set, stock exports, meta exports and parser exports; those must be regenerated for 4.37 before enabling it.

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

## Validation still needed

The wrapper's eight fixture tests pass locally without compiling or executing Lean. Shell syntax checks pass. The Rust/Lean changes have **not been compiled**: the required worker environment is unavailable on the current Mac.

On the assigned worker, with the pinned toolchain installed:

```sh
LEAP_PORT_REMOTE=1 bash ports/lean-4.37-rc1/validate-remote.sh
```

This uses the existing incremental release profile (256 codegen units), a version-specific Cargo directory, builds LeapMeta and native code, runs region/artifact tests and a stock smoke project. It does not yet establish Leap elaboration correctness. Then:

1. Fix compile/API errors; validate region round trips against stock 4.37, both mapped and relocated. Add native closure relocation or retain the explicit fallback.
2. Regenerate the smoke project's Leap inputs; compare Leap declarations, IR and module statuses against stock. Exercise stock stand-ins and downstream imports.
3. Pin/build 4.37-compatible con-ron and nanoda adapters. Run accepted and must-reject corpora, including quotients, primitive reductions, and version mismatch cases.
4. Run a few fresh Mathlib modules, then one GRH target and its closure. Measure cold setup separately from warm edits and report fallback counts alongside time.
5. Expand to a full stock GRH baseline and a mixed Leap build only after the small tests pass. A successful mixed build is not a full Leap source rebuild.

Run wrapper tests (no Lean execution) with:

```sh
python3 -m unittest discover -s ports/lean-4.37-rc1 -p 'test_*.py'
```
