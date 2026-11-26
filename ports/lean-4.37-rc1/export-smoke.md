# Replay a 4.37rc1 stock proof export with three native checkers

Run from the port worktree with its native `leap-kernel` available. The script takes `leanexport`, `con-ron`, and `nanoda_bin` from the installed 4.37.0-rc1 Lean release.

```sh
python3 ports/lean-4.37-rc1/export-smoke.py --kernel .port-build/mac/release/leap-kernel
```

Each run builds the stock smoke project in a fresh directory and exports the dependencies of `LeapPortSmoke.addition`, `LeapPortSmoke.concreteDecision` and `LeapPortSmoke.quotientIdentity_eq`. The script checks for theorem records with proof bodies and inventories every axiom declaration. The allowed axioms for these three roots are `propext` and `Quot.sound`. A pinned export digest binds their types, the targets’ statements and all proof terms. Changing a source or toolchain and producing a different digest requires reviewing the new closure.

The run directory contains the export, its manifest, and an operational `config.json` for the iteration runner. The adapter takes an expected SHA-256 independently supplied by a trusted stock build, checks the exact release and format, and feeds the verified copy to the selected checker. Con-ron runs in `--verified` mode with its embedded pins. Nanoda checks with a hard axiom allowlist and its Nat and String extensions enabled. `KERNEL_THREADS` controls all three backends. An unavailable checker or an explicit unsupported result from Leap permits trying the next one. An invalid term or unexpected exit is terminal. Nanoda lacks a distinct documented decline status, so any nonzero exit from the executable is terminal.

The arm64 smoke export contains 235,130 bytes. Its SHA-256 is `26dd69cbdc7da7e36baccab5d9d6802af98e9f5a28891fdd5151f6eab56f5b82`. Leap checks 124 declaration groups, con-ron reports 124 declarations, and nanoda reports 167 declarations under its counting convention. The smoke runs all three through `iterate.py verify`, then exercises fallback to con-ron with the Leap executable unavailable. Finally it substitutes the quotient theorem's proposition for its proof, pins the changed bytes for the negative test, and passes them to each checker. Leap and con-ron report a type mismatch. Nanoda exits 101 after an assertion failure, which the adapter reports as a checker error. Each run saves the original diagnostics in its directory.
