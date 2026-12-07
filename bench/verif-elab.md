# Verification projects' exports

Three Lean 4.35 verification projects are the file builds' and the regression scripts' workload, read from pinned copies built at these commits (~/code/leap-scratch/projects/CompPoly and CompStark, ~/code/leap-scratch/aeneas-lib for Aeneas), never from a working checkout that may move:

| project | what it verifies | commit |
| --- | --- | --- |
| CompPoly | computable polynomial operations over finite fields | `fd569e6` |
| [CompStark](https://github.com/zksecurity/CompStark) | STARK provers and verifiers | `f8c85cc0` |
| [Aeneas](https://github.com/zksecurity/aeneas-pp) Lean library | the models of Rust's integers, arrays and slices that Aeneas-translated programs are verified against | `dbe2d8bd` |

[env.sh](verif-elab/env.sh) exports a project's environment, all its built modules (listed in `verif-elab/P/imports.txt`), into `verif-elab/P-env`: the [module exports and elaboration metadata](term-elab.md) and the project's `lean-path.txt`. CompPoly's environment snapshot (`snap/comppoly`, leap-elab `build-env` from them) is what the fixture suite's tests that need an imported environment read. Each project's built files are split at random into halves ([`NAME-files.txt`](verif-elab) and `NAME-heldout-files.txt`), whose union the parser's stock reference covers ([parse.sh](file-build/parse.sh)).
