# Release consumer inventories

The elaborator, kernel worker and CLI run in the same `leap-elab` executable. The release wrappers select `leap`, `lean` and `lake` by argv[0]. A packaged program starts in `leap-launch` and re-executes the payload's runtime in `run-program` mode. Each release directory contains two logical inventories, a build record and a digest of the underlying compiler data.

## Read the data

The compressed compiler data lives in `~/artifacts/kernel-consumers/TAG/`. On a Boat worker, unpack the matching published release into `dist` and its inventory archive into `data`. Check the archive and both deployed executables before using the manifests. For v0.1.5, with `tools` set to this directory and `archives` to the artifact directory for the tag, run

```bash
(cd "$archives" && sha256sum -c "$tools/releases/v0.1.5/archive.sha256")
mkdir data
tar -I zstd -xf "$archives/v0.1.5-compiler-inventory.tar.zst" -C data
python3 "$tools/check-data.py" "$tools/releases/v0.1.5" data dist/bin
```

Each operation in a manifest names a rustc definition. Its site numbers index the typed source sites and monomorphic MIR boundary rows in `summary/leap-elab/sites.json`. These include inferred methods, value accessors, formatting and drop glue. Kernel callbacks retain the types and spans of their arguments. The dictionary also records dispatcher arms, process arguments, forks, signal sites and registrations from the meta host's extern table. `otherCompiledOperations` retains definitions for which that mode has no reference in the collected graph.

The mode walk follows MIR references, including inlined code, address-taking and matching vtable slots. It connects literal process arguments to the corresponding internal modes. A mode can consequently include code that a particular invocation never executes. Candidates in `indirect.jsonl` carry the compilation target and local instance ID. A signature or vtable match identifies possible targets. Empty lists record sites where the compiler data supplies none. Inter-crate matches are retained as candidates, while the mode walks use local MIR edges. Raw `capture/*/mono.tsv` contains the instance, source and edge data.

`native/native.json` indexes the libraries supplied by the release. Each per-library JSONL groups its function records by descriptor. A function row gives the module and function indices, declaration offset, arity, direct and adapter virtual addresses and optional name address. The reader resolves the ELF relocations and checks every direct and adapter address against an executable load segment. Native libraries supplied by a workspace at runtime have their own descriptors.

## Reproduce the capture

Use the release checkout, its original build path, Cargo profile, toolchain and environment. Capture a clean, unwrapped normal Cargo build with `-v` and keep its target directory. The observer uses the compiler's private libraries from the matching `rustc-dev` component. Installing `rust-src` can alter embedded source locations. Setting `RUSTC_WRAPPER` also changes the build IDs embedded by the elaborator. The commands below run the observer after the normal link.

```bash
bash "$tools/build-observer.sh" "$work/observe"
python3 "$tools/replay.py" "$checkout/elab" "$work/cargo-build.log" "$dist/bin" "$work/capture" "$work/observe"
python3 "$tools/summarize.py" "$work/capture" "$work/summary"
python3 "$tools/native.py" "$dist/bin/native" "$dist/bin" "$work/native"
```

The replay checks both executable digests and reads the compiler argv from Cargo's verbose output. It recovers build-script settings from the normal build, checks them against rustc's dependency files, captures the binary, client library, launcher, runtime and kernel compilations, and stops before code generation. Each target directory includes its argv, effective target configuration, typed bodies and calls, monomorphic instances and references. The site numbers are local to the archived capture.

For v0.1.5 the verbose log comes from a byte-identical reproduction. The build used the published source path and the mimalloc timestamp recorded in the release binary, with the epoch given in `release.json`. In this version a lane communicates with a forked kernel worker. Its child resumes the request loop, and SIGUSR1 sets the cancellation flag read by checks under `with_limits`.

Two sites in the v0.1.5 binary have no Rust target candidate. The native adapter call reads the function and adapter pair installed from a module descriptor. The shipped table is in the archive. The other site calls a boxed task-completion callback in `lean-rt/src/tasks/blocking.rs`. Its queue starts empty, the source producer is `background_task`, and the matching producer has no monomorphic instance in the captured binary. Both sites stay in the data. The release's meta extern table registers kernel operations through the host. The exported runtime symbol `leap_call_export` dispatches by Lean name.

`check-data.py` checks the identity and internal consistency of this data. A production soundness claim also requires the matching extracted kernel image and a reviewed interpretation covering every inventoried operation.
