# Changelog

## Unreleased

- `leap lean` accepts `-Dname=value` and `-D name=value` for the requested file. Changing these flags keeps the project's default build cache separate.
- Kernel checks retain each declaration's heartbeat and recursion limits through deferred checks and replay. Kernel queries use the checked declarations from the requested environment.
- Workspace builds and the editor track changes to native libraries, symlinked sources and files read during elaboration. Cached stock modules are tied to the workspace and the artifacts used to build them.
- `lean --run` distinguishes scripts by module name and Leap build, including when two scripts have identical contents.
- A kernel query about a staged auxiliary declaration respects its local limits before publication. If the check exhausts its budget, the auxiliary declaration stays out of the checked kernel environment.
- `leap build` honors `-D` options in Lake’s `weakLeanArgs` and `moreLeanArgs`. Like `lake lean`, `leap lean` skips `weakLeanArgs` for the requested file and applies the root package’s settings to scratch files outside declared libraries.
- The editor honors Lake’s `moreServerOptions` and `-D` flags in `moreGlobalServerArgs`. Build-only flags stay out of the editor’s settings.
- `leap env lean`, `lake env lean` and the `lean` command supplied by Leap use Lean’s defaults plus explicit flags for the requested file. They keep these results separate from builds that apply the lakefile’s settings.
- Before publication, each release must compile and load a precompiled Lean module from a cold cache using the LLVM tools in the downloaded archive. The test also checks the result of running the module’s code.
- Leap stores compiled Lake configuration files in `.lake/leap/config`. Switching between Leap and stock Lake in the same workspace leaves stock Lake’s `.lake/config` intact. If an earlier Leap build already caused an incompatible header error in that directory, move `.lake/config` aside and rerun `lake build` to regenerate it.
- A metaprogram that catches a declaration type mismatch can still encounter a difference from stock Lean. If the check used part of its heartbeat budget, Leap can give recovery a fresh budget and introduce a named axiom where stock Lean leaves the name unavailable. The rejected proof is discarded. Use `#print axioms` on a downstream theorem to see whether it depends on that axiom.
- Leap’s kernel can time out on proofs that stock Lean accepts at the same heartbeat limit. When comparing two applications of the same function, Leap can unfold the function body and repeat work for every copy of an argument. This affects some generated proofs. If you hit this timeout, check the unchanged proof with stock Lean.

## 4.36-0.6

- Lean 4.36.0 toolchain support alongside Lean 4.35.0: `leap` picks each project's toolchain from `lean-toolchain` and installs it on first use.
- Prebuilt dependency cache for Mathlib `v4.36.0` (`fc4f59e577`) and its dependencies; stock `.olean` reuse converts Lean 4.36.0 builds.
- Full Lean 4.36.0 runtime and C ABI support, including in-process CaDiCaL for `bv_decide`, `Float`/`Float32` min/max, `ByteArray` comparison, and updated `Std.Internal.UV` primitives.
- Cross-declaration type-class instance cache persistence matching Lean 4.36.0.

## 4.35-0.6

- Releases are numbered `<Lean version>-0.<n>` (e.g. `4.35-0.6`), with a version-free `leap` front and `leap toolchain` subcommands that select and install each project's Lean version under `~/.leap/toolchains/VERSION`. Users upgrading from `v0.1.5` should re-run `install.sh` once for the new tag scheme.

- Language server: a file opened by an editor that sends no `dependencyBuildMode` builds its imports first, as stock's server does, instead of leaving them unbuilt. The first open resolves the file's own imports before the rest of the workspace, and the server returns the memory its workspace plan took.
- Stock `.olean` reuse over a Mathlib cache converts the ProofWidgets and ImportGraph widget modules and the modules over them, which v0.1.5 built from source: leap now names the declarations that macros, `deriving` clauses and syntax commands generate as stock Lean does.
- Reaching `maxRecDepth` or `maxHeartbeats` inside a tactic that catches it (`first`, `simp`'s loop check, `decide`) recovers as in Lean.
- `leap build`'s launcher holds 31–40 MiB while the build runs, where it grew to 173–211 MiB in a fresh Mathlib project.
- Pruning the snapshot cache no longer fails when another leap process exits meanwhile.

## v0.1.5

- Stock `.olean` files are reused over imports leap built itself, wherever the compiled interfaces match: many more modules convert in projects that mix the two. Switching a stock-built Clean (over a leap-built Mathlib) to `leap build` takes 204 s, down from 427 s.
- The edit loop on a stock-built project no longer stalls: rebuilding after a one-comment edit of a Clean gadget takes 2.7 s warm, where v0.1.4 took 95 s.
- Calls of Mathlib functions' reduced-arity forms are accepted when stock's and leap's builds agree on them.

## v0.1.4

- `leap build` reuses stock Lean 4.35.0's builds: each `.olean` file Lake takes as up to date (built by stock Lean or fetched by `lake exe cache get`) is converted once, checked by leap's kernel and kept in `~/.cache/leap`, instead of building its module. A file leap cannot verify is skipped with the reason printed, and its module is built from source. All of Mathlib converts.
- `leap build --no-olean` takes no stock `.olean` file: leap builds every module itself.
- Module artifacts are `.oleap` files, loaded lazily: a small `import Mathlib` project starts cold in seconds instead of minutes, and the dependency data on disk is much smaller.
- Lower build memory.
- A module's initializers take effect only in the modules that import it.
- Binary cache hits across checkouts of the same project, with download progress and one cached/built summary line.
- A no-op build after a build takes the cached plan; `leap cache status` counts each file once.
- `leap build` builds the default executables, and `leap exe` is faster.
- Builds of all of Mathlib no longer hang, and a build that runs leap again inside it (a package's build programs) no longer crashes.
- Language server: the first open of a file takes about 2 s, and completion is faster.
- The toolchain shims answer `lean --help`, `lean FILE` and `lake env`.
- Releases install into a versioned layout, and the binary cache is read from the release server's directory of the binary's Lean version (`/cache/4.35.0`).

## v0.1.3

Tagged but not released: its changes reach users in v0.1.4.

## v0.1.2

- Quiet Lake-style progress, Lake-compatible flags and log levels, and the `lean-toolchain` check.
- `leap update` (alias `leap self-update`), with update hints.
- File paths and custom Lake targets as build targets, `--targets-file`, and `leap cache status` / `leap cache clean`.
- The installer replaces an earlier install's elan link; language-server restart fixes.

## v0.1.1

- Mathlib's dependencies download from the release server's binary cache instead of building from source.
- Editor support: a language server for VS Code and other LSP clients, with `lean` and `lake` entry points and the elan toolchain link.
- Live build progress, `leap --version` and `--help`; executables written to Lake's `.lake/build/bin`.

## v0.1.0

- First release: `leap build`, `leap exe` and `leap lean` build Lean 4.35 projects (all of Mathlib, CompPoly, CompStark, the Aeneas library, Clean and veil) from source, with nothing from stock Lean, checked by leap's own kernel.
