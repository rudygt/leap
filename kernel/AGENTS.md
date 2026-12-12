# Agents

## Changing the kernel

Every change under `kernel/` is decided by the kernel-proof coordinator (T3 thread `150cff60-70e5-4c5a-bc88-7107551809b4`) before it lands. Send that thread the branch and its commits, what the change does, which kernel operations and caches it touches (inference, evaluation, conversion, readback, declaration admission, native arithmetic, snapshots), and why soundness is unaffected. The coordinator answers in your thread and arranges any review itself. A later change to an accepted branch goes back to the coordinator.

The decision is whether the change is compatible with the soundness argument in [`ideas/kernel-soundness/kernel-contract.md`](../ideas/kernel-soundness/kernel-contract.md) (with [`calculus-boundary.md`](../ideas/kernel-soundness/calculus-boundary.md) and the two nested-inductive pages), or the argument and the Lean kernel can be adapted to cover it. Shortcuts that reuse results across scopes, prune captured environments or publish equality results speculatively are the expensive kind. A change that cannot affect what the kernel accepts (diagnostics, error messages, benchmarks, tests) says so and is confirmed quickly.

## Working on the proof

The goal and the layers are in [`verification/README.md`](verification/README.md). Paths below are relative to `verification/`.

- The metalean copy here is the development: change it in place. Its `README.md` and licence stay.
- All builds run on the worker's Boat VM, never on the host.
- Push to `main` when the build is green: merge `origin/main`, never rebase. The landing script `bench/remote/land` is for the Rust and elaborator code and is not used for changes confined to this directory. Land proof-line commits from their checkout with `kernel/verification/land`. It checks the committed import closure and end-statement kernel identity and pushes that SHA to `kernel-metatheory`. Run `kernel/verification/land --check-only` to validate the commit locally. The post-push audit builds the default targets.
- A proof starts from a paper blueprint: an idea page with the statement and the proof's structure, reviewed by two reviewers of different model families. No large formalisation without one.
- The Lean kernel is the intermediate specification for the Rust kernel, not a product: no work on its speed, on reading export files, or on running it over real libraries.
- Progress is a headline theorem that holds for more of Lean, proved from fewer hypotheses. Lines of proof, lemma counts and intermediate interfaces are not progress. Do not introduce structures of proposition-valued hypotheses to hand obligations between parts of the proof.
- When a statement turns out false or a paper proof is wrong, fix the mathematics first and update the idea page; do not work around it case by case.
- Prefer short proofs with high automation. Delete what the headline theorems cannot reach.
- No status reports, certificates or progress logs in the repository. Docs describe what is, not how it got there.
