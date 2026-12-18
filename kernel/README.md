# leap-kernel

`leap-kernel` is a fast Lean 4 kernel in safe Rust with a [machine-checked proof of soundness and consistency](verification/README.md) for its typed checking engine.

- **Soundness:** Under the documented assumptions, every safe declaration the checking engine accepts is derivable in [metalean](https://github.com/intgrah/metalean)'s typing rules.
- **Consistency:** Under the same documented assumptions (plus inaccessible cardinals), every accepted dependency-closed part whose safe axioms are limited to Lean's three standard axioms is consistent and cannot prove `False`.
- **Speed:** In the [Lean Kernel Arena](https://arena.lean-lang.org/)'s published Mathlib results (2026-12-17), it runs in 81.6 s virtual CPU time (36.2 s wall time on 4 threads, 3.2 GB peak memory), 25× faster in virtual CPU time than the official Lean 4.35.0 kernel (33.5 min, 9.9 GB) and about 7× faster than any other checker with a soundness or consistency proof on that run.
- **No speed trade-offs:** The proof verifies this same optimized production engine (NbE with hash-consed values, memoized evaluation and conversion, schema-checked native `Nat` arithmetic, and parallel checking pools) rather than a slower reference checker, and `./build.sh` builds it with profile-guided optimization.
- **Reader scope:** As a deliberate prioritization, the standalone `lean4export` NDJSON reader and export checking path are outside the proof because we verified the typed kernel interface that the Leap toolchain actually uses first.

## Theory

[Lean4Lean](https://arxiv.org/abs/2403.14064) ([`digama0/lean4lean`](https://github.com/digama0/lean4lean)) posed key metatheory conjectures for Lean 4 and noted that nested inductives and structure eta made Carneiro's 2019 soundness proof no longer directly applicable.

Upstream [metalean](https://github.com/intgrah/metalean) had already proved diagonal definitional inversion, unique typing, weak-head subject reduction, and set-model consistency for non-nested mutual inductives with zero `sorry`s.

Building on `metalean` with zero `sorry`s, Leap adds a substantial extension of the domain-model soundness proof and set model to nested inductive types (across `Type u`, `Prop`, and `Sort u`) and generalized structure eta. Upstream's inversion and unique-typing proofs carried over almost unchanged, while weak-head subject reduction was extended to the new rules.

Every safe inductive block accepted by the Rust engine is covered by the consistency theorem. See [`verification/README.md#theory`](verification/README.md#theory) for the full breakdown, open questions, and narrow admission corner cases.

## Relation to other verified checkers

Verified Lean 4 kernels follow two main proof strategies. [con-leche](https://github.com/leanprover/con-leche) and its ports ([con-ron](https://github.com/leanprover/con-ron), [con-agua](https://github.com/leanprover/con-agua), and [con-panqueque](https://github.com/flamingoponderado/con-panqueque)) prove directly that accepted declarations have a set-theoretic model, bypassing an abstract typing judgment.

Those checkers also verify their `lean4export` parser over the input bytes (with file reading and worker scheduling assumed or left to a small trusted driver or harness), and `con-agua` verifies its emitted x86-64 assembly to remove `rustc`/LLVM and the Lean runtime from its trusted base.

[Lean4Lean](https://github.com/digama0/lean4lean) and [metalean](https://github.com/intgrah/metalean) instead go through a formal typing judgment and its metatheory, laying the groundwork `leap-kernel` builds on. `leap-kernel` follows this second approach, extends `metalean` to nested inductives and generalized structure eta, and puts that proof on a mature, fast production kernel in safe Rust that checks real Lean projects such as Mathlib.

## Usage

```sh
./build.sh                                          # profile-guided release build
IN=export.ndjson KERNEL_THREADS=4 ./run.sh          # check an export
cargo test --release                                # unit tests
python3 tests/regress.py                            # regression oracle
python3 tests/threads.py                            # same output with one checking thread and several
```

The command-line checker reads a [lean4export](https://github.com/leanprover/lean4export) NDJSON stream on standard input and exits 0 to accept, 1 to reject, 2 to decline, or 3 on startup errors or panics.

Unsafe and partial definition records whose `all` list names several constants form one mutual block (like `Declaration::MutualDefinitions`), with their records following each other consecutively in `all` order. Safe definition records sharing an `all` list are separate declarations, as in Lean.

The tests require Python 3.10+ and the stock Lean toolchain installed by `elan toolchain install "$(cat verification/refinement/lean-toolchain)"`. The bundled `leanexport` writes declaration closures for the Lean sources under `tests/`, and Python builds malformed records and mutations.

Both `cargo test` and the regression oracle generate their inputs under `target/fixtures/`, keyed by the generator and source contents. The PGO build uses the same toolchain to export `Init.Prelude`, while an ordinary `cargo build` needs only Rust.

| path | what |
| --- | --- |
| [`src/`](src) | the checker: ingest (`parse.rs`, `ingest.rs`), term store (`arena.rs`, `term.rs`, `scope_*.rs`), evaluation and conversion (`nbe.rs`), inductive types and quotients (`inductive.rs`, `quotient.rs`), parallel checking (`check.rs`) |
| [`verification/`](verification) | Machine-checked Lean 4.36.0 soundness and consistency proof for the Rust checking engine behind Leap's typed kernel interface, with no admitted proof steps (`metalean/`, `refinement/`, `aeneas/`) |
| [`verification/metalean/`](verification/metalean) | [metalean](https://github.com/intgrah/metalean) (Apache-2.0), copied at `8b370d94471efbf806ea2027ccc08d4e5271d47d` and developed here: Lean's idealised type theory formalised in Lean, with diagonal definitional inversion, unique typing, weak-head subject reduction, and set-model consistency proved (assuming inaccessible cardinals), extended to nested inductives; see [`verification/README.md`](verification/README.md) |
| [`tests/`](tests) | the regression oracle: Arena tests, con-leche fixtures and known soundness-bug witnesses, with deliberate deviations from con-leche listed in `deviations.tsv`, and the check that their verdicts and errors do not depend on the thread count |

The kernel does not have to match Lean's kernel exactly: the goal is a kernel that is sound, complete and practically as powerful as Lean's. Being stricter than Lean on inputs no elaborator produces is fine; rejecting anything real code needs is not.

## Bootstrap images and frozen bases

The `leap_kernel::snapshot` library module provides `write_bootstrap` and `load_bootstrap_mapped` / `load_bootstrap_mapped_root` to persist and map a committed module-artifact replay, and `freeze` / `thaw` to share the same immutable base state in memory across sessions. `snapshot::path` keys base file names by the kernel build's ABI fingerprint.

The format contains fixed-width little-endian arrays, offset-based pools, a dense declaration index and precomputed open-addressing tables using the kernel-defined `leap-splitmix32-v1` hash. Loading checks the header, section ranges, widths, counts, table capacities and bootstrap replay registry, then reads aligned slices through safe `bytemuck` APIs over the caller's mapping. It requires a little-endian host and performs no per-object decoding or rehashing at load time.

`storage::Base` and `storage::Map` form the storage boundary for translation and proofs. A base denotes an immutable sequence, indexed references remain valid for its lifetime, and decoding a page preserves that sequence. Arenas append above the base; forks share it and have independent mutable suffixes. Maps validate complete keys after probing; mutable entries and deletions shadow the base. Pages decode on first access, including names, declarations and literal payloads. The soundness proofs cover how the kernel uses storage and its snapshot load and write code under the documented file, mapping, host, and artifact-provenance rules (undisturbed staging files, byte-stable mapped backing, and matching bytes from an earlier successful write or commit, as detailed in [base assumptions](../lab/ideas/kernel-soundness/stateful-layer-premises.md)).

The evaluator borrows contiguous slices for ordinary frozen terms. Arena lookup checks the ordinary vector and its private suffix directly; packed records are reached on a miss. `Base::get_with_tail` indexes the concatenation of the frozen sequence and the supplied suffix, returning `None` exactly outside its length.

## Typed declarations

`parse::Input::declare(declaration::Declaration)` accepts kernel handles without export indices or JSON. Names are interned through `input.str_name` and `num_name` (anonymous name is `0`); terms and universes through `input.node` and `input.level` (zero universe is `0`). `term::{Name, Expr, Level, Node, Univ}` describe these handles and nodes. Every handle embedded in a node or declaration belongs to that input and must remain stored while referenced. Binders use de Bruijn indices; binder names and elaborator metadata do not affect kernel expressions.

`declaration::Signature` holds a name, distinct universe-parameter names and a type. `Declaration` covers axioms, definitions with `env::Hints` and `declaration::Safety`, theorems, opaque constants, inductive blocks and the four `QuotientKind` primitives. An `InductiveBlock` gives the common parameter count and its types, each with its constructors; mutual-name lists and constructor indices follow their order. The kernel validates the package and retains all generated recursors, including nested recursors, and their terms. Callers cannot submit arbitrary constructor or recursor declarations through this interface.

Ordinary declarations are queued through the same safety, dependency, scope and typing checks as NDJSON declarations. Call `input.flush()` before accepting a declaration sequence; it finishes the queued checks and reports the first failing declaration in submission order. Candidates enter the environment before checking, and an error can leave candidates and partial inductive packages installed. After a declaration or checking error, roll back an active checkpoint or discard the input. Inductive and quotient validators are shared by both interfaces. Typed declarations do not rewind generated terms, so handles retained by their declarations remain valid.

`error::KernelException` exposes structured failures with expression handles in the returning input. Failed evaluator calls unwind every binder and retain immutable value codes and binder contexts; diagnostic readback runs at the public checking boundary. Each local context entry carries `binder: Option<Expr>`: the original source Π/λ/let node for a source opening, or `None` for an internal local. `LetTypeMismatch` carries the source let node whose value has the wrong type as `binder`. Binder handles are imported into the returning input alongside the other diagnostic expressions; kernel syntax remains nameless. `Error::provisional_constants()` returns the signatures provisionally installed for the failing block in kernel installation order, including nested auxiliaries. Each `Signature { name, params, ty }` uses the returning input’s handles, including after worker readback import. The CLI formats the same errors through `Display`. `KernelException::Other` carries Lean 4.35’s text for corresponding inductive and declaration checks, including constructor names and 1-based argument positions. Declaration and NDJSON line prefixes belong only to the CLI presentation; they are not added to the exception payload. Checks specific to export metadata and the kernel’s additional safety restrictions retain their own messages.

`input.checkpoint()?` finishes earlier checks and opens a transaction over an accepted prefix, nested inside any active transaction. Tokens close innermost first; using another token is an error. `input.commit_checkpoint(&checkpoint)?` checks and folds its declarations into the enclosing transaction, so rolling back that enclosing transaction removes them too; on error the token remains usable with `input.rollback(checkpoint)?`. Rollback joins all workers, discards queued jobs, restores declarations, names, term/universe lengths, export indices, declaration counts and dependency marks, resets value stores and scratch caches, and leaves the enclosing transaction active. Map and index journals record only changes; checkpoint and rollback do not copy or scan the base environment. Do not retain storage forks or environment snapshots across transaction operations. A failed transaction rejects further declarations, checkpoints and flushes until rollback.

Handles created through `input.node`, `input.level` and `input.str_name`/`num_name` survive `declare`, `flush`, freezing and cache resets. A rollback preserves every handle created before its checkpoint, including handles created immediately before that checkpoint. Copy names are the exception to what it keeps of the module view: a rollback forgets the copies `Input::declaration_name` minted in the view, also those minted before its checkpoint, so that the display name resolves to itself again (`visible_constant`) and declaring a forgotten copy's handle fails its screening; mint the name again after the rollback. It invalidates names, universes and expressions created afterwards; their numeric IDs may be reused, so the caller must remove corresponding memo entries. `Terms::rewind` similarly invalidates its removed expression/universe suffix. NDJSON record-local scratch rewinds and worker-private scratch rewinds preserve existing input handles. Clearing evaluation stores invalidates internal evaluation values, not public kernel handles. Shared-prefix handles have the same meaning in a storage fork; newly appended handles belong to that fork.

```rust
use leap_kernel::{
    declaration::{Declaration, Safety, Signature}, env::Hints,
    parse::Input, term::{Node, Univ},
};
use std::num::NonZeroUsize;

let mut input = Input::new(NonZeroUsize::MIN);
let name = input.str_name(0, "PropAlias");
let one = input.level(Univ::Succ(0));
let ty = input.node(Node::Sort(one));
let value = input.node(Node::Sort(0));
input.declare(Declaration::Definition {
    signature: Signature { name, params: vec![], ty },
    value, hints: Hints::Abbrev, safety: Safety::Safe,
})?;
input.flush()?;
```

An identical typed redeclaration is accepted without queueing, installing or incrementing the declaration count. Identity includes the kind, safety, ordered universe parameters, type, body and definition hints; inductive blocks must match every type and constructor, their order and their mutual group. A partially present block or any differing field is an error. Terms compare by handle where possible and otherwise by memoized structural equality, because imported compound terms need not share handles with reconstructed terms. For this comparison the environment and trusted snapshots retain the bodies of opaque constants and of NDJSON theorems, a 128-bit fingerprint of each typed theorem's body, and inductive source metadata. The NDJSON reader rejects all duplicate declarations.

## Import roots

An import root is the environment a running Lean program makes with `importModules` or `mkEmptyEnvironment`. Its declarations are checked in an input of its own, made by `Input::new_root` for a root of no imports or by `snapshot::load_bootstrap_mapped_root` over the dependencies' image. The input imports the sections of the build's modules among the root's imports and enters the root's view with `enter_root_view`, which takes the partial axioms the root sees as a mask. The view lasts as long as the input: its entering checkpoint is never committed.

A root input publishes nothing. `write_bootstrap`, `freeze`, `begin_module_artifact` and `commit_module_artifact` refuse it, and so does the export reader. It declares only in its view. A name the kernel recognizes by its spelling (`synthetic::is_protected`: the context spellings and the names `builtins::fixed_artifact_name` keeps fixed) always takes a copy of its own there, even when no declaration has it. A fresh declaration at such a name's exact key is refused. Nothing a root declares is therefore a builtin or resolves a spelling: a root's own `Nat` has no numerals, while a root that imports the builtins uses them at their exact keys. A root's quotient primitives are copies too, and the quotient check reads them, and the `Eq` they rest on, through the root's view, as stock's `quotDecl` takes whichever `Eq` its environment has.

The elaborator runs each root's kernel in a worker process of its own, opened at the root's first check and closed when its module ends. A root's imports must be in this process: the dependencies, and the build's modules the process installed or built. The process building a module holds only that module's imports, so `importModules` of a build module outside them is refused with a message saying the module is not loaded.
