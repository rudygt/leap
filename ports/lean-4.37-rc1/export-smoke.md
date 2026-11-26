# Replay a 4.37rc1 stock proof export with three native checkers

Run from the port worktree with its native `leap-kernel` available. The script takes `leanexport`, `con-ron`, and `nanoda_bin` from the installed 4.37.0-rc1 Lean release.

```sh
python3 ports/lean-4.37-rc1/export-smoke.py --kernel .port-build/mac/release/leap-kernel
```

Each run builds the stock smoke project in a fresh directory and exports the dependencies of `LeapPortSmoke.addition`, `LeapPortSmoke.concreteDecision` and `LeapPortSmoke.quotientIdentity_eq`. The script checks for theorem records with proof bodies and inventories every axiom declaration. The allowed axioms for these three roots are `propext` and `Quot.sound`. A pinned export digest binds their types, the targets’ statements and all proof terms. Changing a source or toolchain and producing a different digest requires reviewing the new closure.

The run directory contains the export, its manifest, and an operational `config.json` for the iteration runner. The adapter takes an expected SHA-256 independently supplied by a trusted stock build, checks the exact release and format, and feeds the verified copy to the selected checker. Con-ron runs in `--verified` mode with its embedded pins. Nanoda checks with a hard axiom allowlist and its Nat and String extensions enabled. `KERNEL_THREADS` controls all three backends. An unavailable checker or an explicit unsupported result from Leap permits trying the next one. An invalid term or unexpected exit is terminal. Nanoda lacks a distinct documented decline status, so any nonzero exit from the executable is terminal.

The arm64 smoke export contains 235,130 bytes. Its SHA-256 is `26dd69cbdc7da7e36baccab5d9d6802af98e9f5a28891fdd5151f6eab56f5b82`. Leap checks 124 declaration groups, con-ron reports 124 declarations, and nanoda reports 167 declarations under its counting convention. The smoke runs all three through `iterate.py verify`, then exercises fallback to con-ron with the Leap executable unavailable. Finally it substitutes the quotient theorem's proposition for its proof, pins the changed bytes for the negative test, and passes them to each checker. Leap and con-ron report a type mismatch. Nanoda exits 101 after an assertion failure, which the adapter reports as a checker error. Each run saves the original diagnostics in its directory.

## Replay from the Mathlib cache

The Mathlib test uses commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the revision pinned by the GRH project. From that checkout, fetch the cache for the module defining the theorem.

```sh
lake exe cache get Mathlib/Data/Set/Basic.lean
```

From the Leap port worktree, replay the cached theorem using the same three checkers and negative control.

```sh
python3 ports/lean-4.37-rc1/export-smoke.py \
  --mathlib /path/to/pinned/mathlib4 --kernel .port-build/mac/release/leap-kernel
```

On the M4 Pro, the fetch downloaded and decompressed 351 cache files. The bundled Lean 4.37.0-rc1 exporter produced a proof of `Set.inter_comm` and its dependencies in 822,823 bytes. Its SHA-256 was `f27c100cf32a8a77dd3b1bb114c9f09b4830c8ef0bb596f01ed54c0b29ff0d49`. The only axiom declarations were `propext` and `Quot.sound`. [Pinned theorem source](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Set/Basic.lean#L800)

Leap checked 378 declaration groups. Con-ron and nanoda accepted the identical export. With the Leap executable unavailable, the runner selected con-ron successfully. Replacing just the proof of `Set.inter_comm` with its type yielded a type error naming the theorem from both Leap and con-ron. Nanoda exited with an assertion failure, which the runner treats as a terminal checker error. This experiment covers replay of a single Mathlib theorem from stock-built artifacts. Direct source elaboration by Leap remains untested here.
