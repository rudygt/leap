# Pull request checks

Open a pull request against `main`. When the PR's branch is in this repository and its head commit was authored or pushed by a zksecurity organization member or mitschabaude-bot, every push starts two parallel checks of the new head within a minute, once per commit; a newer push cancels the checks of the older head. A draft PR runs no checks; marking it ready for review starts them at its head. A PR from a fork waits for a maintainer to review each pushed commit before starting the checks. GitHub shows the results on the tested commit. Passing both checks leaves the PR open.

- **Leap / Internal CI** runs the landing guards and compilation check, then the [internal CI gate](bench/gate/gate.sh). It checks Lean core, Lean tests, Rust tests and selected CompPoly, CompStark and Aeneas modules with their imports. A failed check identifies the failing stage or tests.
- **Leap / CLI smoke and performance** tests native calls and invalidation, then measures `leap build` on a [small project](bench/leap-build/root) after an edit and again with no changes. Four pairs alternate the base and proposed merge on one VM, with separate caches. The check shows the changes in median elapsed time and peak anonymous and shared memory.

A performance regression fails the second check when both the medians and at least three pairs exceed both thresholds. Wall time must grow by more than 10% and 50 ms. Memory must grow by more than 3% and 16 MiB. Ask the maintainer for the raw measurements or additional failure diagnostics.
