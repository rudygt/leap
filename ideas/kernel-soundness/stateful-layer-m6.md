# Stateful layer: milestone 6, modules, snapshots, and the multi-process theorem

This file is the reconciled paper plan of milestone 6 of the [stateful layer plan](stateful-layer-plan.md): extending the tree-level model `Model.K`, the simulation relations `Rep`/`RepFailed`, and the single-process theorem `kernel_sound` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.4) to module views, copy relocation, partial-axiom masks, module artifacts (`begin_module_artifact`, `commit_module_artifact`, `rollback_module_artifact`, `import_module_artifact`), import roots (`new_root`, `enter_root_view`), bootstrap flat images (`write_bootstrap`, `load_bootstrap_mapped`, `load_bootstrap_mapped_root`), and in-process `freeze`/`thaw`, culminating in the zero-external-root multi-process companion theorem `kernel_sound_dag` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.6).

Rust references are to `kernel/src` and `elab/src` at the frozen kernel `origin/main` `fd7185ea7f` (all files under `kernel/src/artifact/*`, `kernel/src/snapshot.rs`, `kernel/src/snapshot/*`, `kernel/src/parse/views.rs`, `kernel/src/parse/views/bootstrap.rs`, `kernel/src/flat.rs`, `kernel/src/flat/writer.rs`, `kernel/src/storage/{packed,page_cache}.rs`, `kernel/src/quotient.rs`, `kernel/src/synthetic.rs`, `kernel/src/builtins.rs`, `elab/src/kernel.rs`, `elab/src/kernel/worker.rs` — *read* at the earlier pins `0bb74479c8` and `fb5da47742` and carried to `fd7185ea7f` along the diff: a cited line is unchanged since the pin it was read at, or was read again at `fd7185ea7f`). Lean references and reuse counts are *measured* on `4a07cef17c` / `origin/kernel-module-theorem` (`b886f5659c`, 0 `sorry` across all module/image files). The Lean text in §§2–4 has not been compiled.

State and Lean location: [stateful-layer-plan.md](stateful-layer-plan.md) §4.

---

## 0. Settled design, statement refinements, and boundary items

### 0.1 What importing is

An import does not re-typecheck the declarations it installs. `import_module_artifact` (`artifact/mod.rs:318-357`, `artifact/io.rs:34-42`; *read*) checks the BLAKE3 hash of the bytes against `expected_hash`, verifies the manifest against the importing module's identity and installed imports, decodes the tables, and inserts each decoded declaration directly via `Input::insert_decl` (`artifact/decls.rs:738-745`; *read*). Its checks are structural (block/kind match, backwards references, closed terms, universe parameter scoping, freshness, unmoved reserved names, inductive block links, `decls.rs:323-375, 435-660, 751-884`), with two exceptions: a partial block under an active mask is re-declared (`decls.rs:704-719`), and a quotient primitive is checked by `quotient::check_replayed` (`decls.rs:731-733`, `quotient.rs:90-115`).

Every semantic guarantee about imported declarations therefore comes from the earlier run that wrote the section. The reader's role is to reconstruct the writer's declarations in the importer over the same dependencies; the multi-process companion theorem discharges the writer's guarantee by induction over the acyclic family of runs.

### 0.2 Points settled jointly (and carried into 1a, premises, and §1.6)

1. **BLAKE3 collisions — unconditional disjunctive form in §1.6 (Gregor's wording).**
   A section's manifest binds its direct and referenced imports only by module name and 32-byte BLAKE3 hash (`manifest.rs:25-56, 82-123`), never comparing dependency bytes. Without ruling out a hash collision among the family's sections, a 4-run counterexample breaks soundness: `tr₁` commits `A` with `axiom x : Nat` (`B₁`, hash `H`); `tr₂` commits `A` with `axiom x : Bool` (`B₂ ≠ B₁`, same hash `H`); `tr₃` imports `B₁` and commits `B` with `def y : Nat := x` (`B_B`, referencing `(A, H)`); `tr₄` imports `B₂` then `B_B` and accepts ill-typed `y : Nat := x` with `x : Bool`.
   Because universal collision-freeness is false by pigeonhole, it is never asserted as an axiom or Lean hypothesis. Instead, `kernel_sound_dag` (§4.1) is stated unconditionally in **disjunctive form**: for every wired family `F` of runs, *either* `F` contains an explicit BLAKE3 collision between two distinct sections it wrote (`HasBlake3CollisionM6 F`), *or* every run satisfies all four clauses of `kernel_sound` plus `EnvExtends`. The trusted base ([stateful-layer-premises.md](stateful-layer-premises.md) §0) records the cryptographic expectation once ("nobody exhibits a BLAKE3 collision among the sections leap writes"), alongside determinism of `blake3::hash` (`artifact/io.rs:17-19`) and the OS file/mapping stability law for bootstrap snapshots.

2. **Host-parametric `Checks` with `Renaming` (Route (a), folded into milestone 1a §5).**
   The writer checked a module's declarations in its own environment; the importer hosts the module's import closure possibly under renamed internal names (copies), in another order, among other modules. Rather than transporting judgments along `EnvMap` (`HeadTransport`/`ReadingTransport` + `entry_setSupported_mapHead`), `Checks` in [stateful-layer-m1a.md](stateful-layer-m1a.md) §5 is stated for every well-formed host `P : Pred` and injective `ν : Renaming` (fixing `fixedNames = builtins::fixed_artifact_name`, `builtins.rs:55-60`) with `Hosts P ν (cone sp before d rs)` and `RecStable ν rs` (each recursor row of `rs` keeps its last component over the image of the type it is named from, `decls.rs:338` — a condition on the declaration's own recursor rows rather than a field of `Renaming` or a condition on every name `T.rec_k`, because a relocation can move a name `T` while leaving an unrelated constant `T.rec`, or `T.rec_5` beyond the block's auxiliaries, unmoved).
   - Verified by both reviewers against `Layered/Nbe/Motives.lean` (`MotiveEval`, `MotiveConv` universally quantify over `L : LogicalWorld`, which carries no names) and `Layered/Nbe/Sound/DerivesSound.lean:27`: **zero changes to `Layered/Nbe`'s 103,076 lines**.
   - Unifies milestone 5's per-part clause 4 (`ν = id` at the part's `Pred`) with milestone 6's import transfer (arbitrary `ν`, one-line composition `ν ∘ φ`, Lemma M2), and re-derives `block_supported` directly at the receiver's `Pred` via `extendPred` (eliminating `EnvMap`, `HeadTransport`, and `entry_setSupported_mapHead`).

3. **Erased theorem proof terms (`decls.rs:211-214`) and explicit `DagWiring`.**
   On the wire, `Declaration::Theorem`'s proof term is erased to a 128-bit `Identity::Theorem { fingerprint }`. In `kernel_sound_dag`, `DagWiring` records explicit causal producer edges (`importSrc`, `snapshotSrc`) — necessary even when two producers emit identical section bytes from different theorem proofs — and `acceptedDag` appends the producer's full `Decl` list renamed by `σ`, retaining theorem proof terms. This both supplies the inhabiting witness for Metalean's `EntryWF.opaque` and ensures clause 4's `DepClosed` sees bad-axiom dependencies (such as `sorryAx`) inside imported theorems.

4. **Family-form quotients (1a §6.4), import-root `DepClosed`, and `Eq`-route immutability.**
   - In an import root (`root = true`), `quotient::declare` (`quotient.rs:44-70, 245-248`) resolves `Quot`, `Quot.mk`, and `Eq` through the view, declaring copies (`Quot._leap_copy.1` over `Eq._leap_copy.1`). Milestone 1a §6.4 is already written in family form (`Kind.quotient (q : QuotKind) (family eqName : Name)`, `HasCanonicalEqAt`, `canonicalEq`, per-family `quotName`/`quotOne`/`quotEq`), so M6 uses 1a's `extend_quot` verbatim without reopening 1a.
   - A copied `.quotient s .type` does not syntactically mention the `Eq` it resolved (`Eq._leap_copy.1 ∉ spelledNames`), and which copy the view resolves is not a function of the transcript: it is `visible_constant` of the name `Eq` (`quotient.rs:245-248`, `parse/views.rs:689-694`), which depends on the copy the import closure makes visible. `DepClosedM6` (§4.1) therefore closes a `.quotient _ .type` over every inductive declaration of a name `Eq` or `Eq._leap_copy.k` (`IsEqName`). The resolved name is one of these: every name registered or minted for the display name `Eq` is `Eq` or a copy minted at `views.rs:745-748` (`views.rs:437-456, 713-757, 837-852, 1040-1045`, `views/bootstrap.rs:62-68`, *read*; the lemma also needs that the anonymous name is never copied), and it is an inductive type (`quotient.rs:192-204`). Outside roots the clause adds nothing new for the resolved name, since `` `Eq `` ∈ `spelledNames`.
   - **`Eq`-route immutability (verified in `parse/views.rs` at `fd7185ea7f`, zero kernel change):** `extend_quot`'s `.lift` case requires the `Eq` resolved at `Quot.lift` to equal the `Eq` resolved at its `Quot`. Verified across every write to `views.local` (`views.rs:179, 285, 453, 757`): at `quotient::declare` for `Quot`, `eq₀ = visible_constant("Eq")` is already installed and visible; `check_quotient_member` (`views.rs:958`) requires `Quot.lift` in the same `views.current`, where neither `view_declaration_name` (`:717`, `:722`) nor `views.register` (`:452`, since `screen_copy_name` blocks unminted copies and `"Eq"` has no proper prefix) can overwrite `local["Eq"]`. Stated as a named invariant of `RepViews` (§5.1).

5. **Closing the opaque in-house boundary for `storage::page_cache::Pages`, `flat::Image`, and `HashSlots` ([stateful-layer-premises.md](stateful-layer-premises.md) row F2).**
   At `4a07cef17c`/`b886f5659c`, `ReleaseAudit/Boundary.lean:46-47, 74-80` leaves these in-house kernel modules opaque. Under Gregor's zero-unproved-premises rule, no in-house code remains opaque:
   - `flat.rs` and `storage/packed.rs` are already pure Rust over `bytemuck::cast_slice` (`KernelModel/FlatCast.lean`, 106 lines) and `Arc<dyn AsRef<[u8]> + Send + Sync>`; `Image/LoaderAgrees.lean` proves their specs once extracted.
   - `Cache<T>` (`storage/page_cache.rs:36-42`) stores no decoder: a page is decoded through the `PageRecord` impl of its record type (`storage.rs:28-33`), so the module extracts. `PagesFamilyReturn`, `PagesFamilyHostReads`, and `PagesTrimLaw` are proved over the `OnceLock` and `Mutex` rows of [host-interface.md](host-interface.md) ("Standard library synchronization cells").

6. **`shared_base_image` extending branch, 20-section / 13-decoder image coverage, and `Staged`.**
   At `fd7185ea7f` (`flat.rs:8-35`, version 10), a flat image has **20 sections** and **13 lazily decoded record types**, each with a `PageRecord` impl (`snapshot/decode.rs:22-36`, `thaw.rs:151-205`): 6 packed term-storage sections (`PACKED_NODES` with `decode_packed_node`'s `MaskTag::{WideMask,WideBound}` and `ConstLevelsTag::Pooled` checks, `EXTRA`, `LEVEL_ARGS`, `WIDE_MASKS`, `NATS`, `STRS`), `LEVELS`, `NAMES`, `DECLS`, `WORDS`, `BYTES`, `HINTS`, `HINT_TABLE`, `LEVEL_TABLE`, `NAME_TABLE`, `DISPLAY_TABLE`, `DECL_INDEX`, `FREE_NAMES`, `FREE_BOUNDS`, and `BOOTSTRAP`. `Image/FreshProof.lean` (415 lines on `b886f5659c`) proves only `DECLS` on the fresh branch (`Image/DirCounts.lean:32` assumes `shared_base_image = ok none`), whereas production (`elab/src/kernel/worker.rs:2525-2596`) takes the extending branch every 224 MiB (`BOOTSTRAP_REPLAY_BYTES`). M6b covers all 20 sections / 13 decoders (sections 1–9 on both fresh and `shared_base_image` prefix-copy paths, `WORDS`/`BYTES` prefix-copy + pool tail, `HINTS`/`HINT_TABLE` fresh vs `write_hints_extending`, sections 14–20 direct writes, plus `bootstrap.rs` `OwnerMap`/`MappedArtifactRows`), states `from_image_sim` as a round-trip (`ImageEncodesInput img s₀` from `snapshot_encode_sim`) matching lazy `Pages::new::<D>` decoding, and re-targets `Image/WriterHost.lean` to `struct Staged` (`snapshot.rs:62-91`).

7. **Flags for the moving kernel (rework, S1–S5, the stock-bootstrap format):**
   - `replay` inserts imported declarations via `Input::insert_decl` (`decls.rs:742`), bypassing `Input::install`. Any check added to `install` (S5's synchronous `builtins::validate`, M1c's confined zero check R1–R4) is therefore not re-run on import; soundness holds because the writer ran it and `RowsOf` / `BlockLayout` (including R1–R4) are preserved by `Renaming` (Lemma M3).
   - `Provenance::StockBootstrap` and `Group::BootstrapInductive` (`decls.rs:18, 37, 52-55, 460, 562-564, 726-729, 736`) have no producer outside tests: the checked path installs an unsafe block as `Kind::Inductive` (`inductive.rs:1453-1468`), never as the axiom rows the group stands for, and leap commits only `Source` and `StandIn` (`elab/src/kernel/worker.rs:117-118`). Until they are deleted, the reader lemma of M6b keeps their case.
   - The frozen kernel has S1, S2, S3 and S5 and not S4: `ensure_quiescent` reads no cross-call batch, `Input::context` is refreshed eagerly across view, mask and thaw transitions, the input holds the package's verdicts and no package store, a declaration's reserved-name validation runs at `declare`, and `Store::for_context` keeps a pooled store of no generation (`nbe.rs:878-885`).

---

## 1. Call alphabet at `origin/main` (`fd7185ea7f`)

Audited against every `pub fn` in `kernel/src/` and every call site in `elab/src/kernel.rs` and `elab/src/kernel/worker.rs` (*read*):

| Category | Rust entry point (`fd7185ea7f`) | Return | Caller (`elab/`) |
|---|---|---|---|
| **M1–M5 Session (17 calls)** | `Input::new`, builders, `declare`, `flush`, `checkpoint`, `commit_checkpoint`, `rollback`, queries, inspections, memory calls | As in `EndStatement/Calls.lean:100-118` | `kernel.rs`, `worker.rs` |
| **Root creation** | `Input::new_root(threads)` (`parse.rs:651`) | `InputId` (`root = true`) | `worker.rs:2146` |
| **Module identity & root view** | `Input::name_native_module(index, name)` (`views.rs:534`) | `Result<()>` | `worker.rs:2095, 2566` |
| | `Input::enter_root_view(index, name, imports, partial_axioms)` (`views.rs:630`) | `Result<()>` | `worker.rs:2690` |
| **View naming & inspection** *(session calls: `inspect` and `viewOp`; they answer by the view from M6 on)* | `visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation` (`views.rs:689-868`) | `Name` / `bool` / `u64` | `kernel.rs:229, 234-235, 382, 640, 1095, 1108, 1123` |
| **Module artifacts** | `begin_module_artifact(module)` (`artifact/mod.rs:201`) | `Result<ModuleCheckpoint>` | `worker.rs:2496` |
| | `commit_module_artifact(cp, module, prov)` (`artifact/io.rs:23`) | `Result<Section>` (`bytes`, `hash`) | `worker.rs:2504` |
| | `rollback_module_artifact(cp)` (`artifact/mod.rs:243`) | `Result<()>` | `worker.rs:2518` |
| | `import_module_artifact(module, bytes, expected_hash)` (`artifact/io.rs:34`) | `Result<Provenance>` | `worker.rs:2603, 2714` |
| **Bootstrap snapshots** | `snapshot::write_bootstrap(input, path, sections, toolchain)` (`snapshot.rs:102`) | `io::Result<()>` | `worker.rs:2225, 2557` |
| | `snapshot::load_bootstrap_mapped(backing, sections, toolchain, threads)` (`snapshot.rs:118`) | `io::Result<InputId>` (`root = false`) | `worker.rs:2660` |
| | `snapshot::load_bootstrap_mapped_root(backing, sections, toolchain, threads)` (`snapshot.rs:138`) | `io::Result<InputId>` (`root = true`) | `worker.rs:2668` |
| **In-process freeze/thaw** | `snapshot::freeze(input)` (`snapshot/thaw.rs:39`) | `Result<Arc<Frozen>, (io::Error, Input)>` | `worker.rs:1892` |
| | `snapshot::thaw(base, threads)` (`snapshot/thaw.rs:130`) | `InputId` (`root = false`) | `worker.rs:1894, 1977` |

**Outside `Call`:** `enter_module`, `base_modules` and `base_owner` are `#[cfg(test)] pub(crate)` (`views.rs:620, 574, 598`). `snapshot::path` (`snapshot.rs:41`, called at `elab/src/build/driver.rs:1534` and `elab/src/build/checkpoint.rs:838`) is a function of the build alone and takes no input. The kernel's own binary reads an export through `read_and_check` (`main.rs:30`), the checking reader of row T1 of [stateful-layer-premises.md](stateful-layer-premises.md), which leap does not call.

---

## 2. The model's extension (`KM`), steps, and lemmas M1–M3

### 2.1 Minimal abstract state

`KM` extends `Model.K` with only the module/artifact/mask state that model steps and `getDecl` observe. Display-name routing (`copies`, `copy_of`, `repeated`, `local`, `minted`) does not affect `E` or `Sound` and lives in `RepViews` (§5.1).

```lean
namespace Model

abbrev ModIdx := UInt32
abbrev Digest := Vector UInt8 32

structure Installed where
  name       : String
  hash       : Digest
  toolchain  : Digest
  provenance : Provenance
  direct     : List ModIdx
  rows       : List Name         -- section's declaration rows, in section order, by internal name

structure View where
  module  : ModIdx
  closure : List ModIdx          -- transitive import closure, itself included
  root    : Bool

structure MaskedDef where
  actualName : Name
  original   : Row               -- `original.partialFlag = true ∧ original.unsafeFlag = false`

/-- Which call opened a checkpoint. A module's begin opens `modOuter` and then `modInner`
(`ModuleCheckpoint.publication` and `.module`, `artifact/mod.rs:222-223`). -/
inductive MarkKind | session | modOuter | modInner

/-- An open checkpoint: the entry length, and the view and masks to restore
(`Checkpoint.views`, taken by `views.begin`, `parse/transaction.rs:520`). -/
structure Mark where
  len    : Nat
  kind   : MarkKind
  view   : Option View
  masked : List MaskedDef

structure MEntry extends Entry where
  owner    : Option ModIdx       -- owning module of all rows in this entry (cut automatically on rollback)
  imported : Bool

structure KM where
  entries   : List MEntry
  marks     : List Mark                                  -- open checkpoints, innermost first
  failed    : Bool
  natives   : List (ModIdx × String)
  artifacts : List (ModIdx × Nat × Installed)            -- `(index, installedAtEntriesLen, record)`
  view      : Option View
  isRoot    : Bool
  masked    : List MaskedDef                             -- active partial-axiom masks in `view`

/-- Underlying 1a `K` projection (`entries.map (·.toEntry)`). -/
def KM.toK (k : KM) : K := ⟨k.entries.map (·.toEntry), k.marks.map (·.len), k.failed⟩

/-- Owning module of an installed row name, derived directly from `k.entries`. -/
def KM.ownerOf (k : KM) (n : Name) : Option ModIdx :=
  (k.entries.find? (fun e => e.rows.any (·.name == n))).bind (·.owner)

/-- Active installed artifact for module index `idx`. -/
def KM.artifactOf (k : KM) (idx : ModIdx) : Option Installed :=
  (k.artifacts.find? (fun p => p.1 == idx)).map (·.2.2)

/-- A row visible to declarations in the current view. -/
def Visible (k : KM) (n : Name) : Prop :=
  match k.view with
  | none => True
  | some v => match k.ownerOf n with | none => True | some o => o ∈ v.closure

/-- Rows as observed by `getDecl`: masked partial defs appear as unsafe axioms while `view` is open. -/
def KM.effectiveRows (k : KM) : List Row
```

`KM.init root` has empty `entries`, `marks`, `natives`, `artifacts`, `masked`, `failed := false`, `view := none`, `isRoot := root`. Putting `owner` on `MEntry`, tagging each artifact record with the `entries.length` at which it was installed, and keeping the view and masks on each mark means both ordinary `rollback` (even across nested checkpoints containing imports or committed modules, `parse/transaction.rs:520, 606`) and `rollbackModule` restore `ownerOf`, `artifacts`, `view`, and `masked` cleanly by truncation.

### 2.2 Why views, copies, masks, and multi-`Quot` do not complicate `Sound`

1. **Copies and diamond `subsumes`/`canonical_ranks` (`views.rs:289-419, 479-514`) never alter `E`.** Every copy is installed at its own distinct structural `Name`; `select`/`subsumes` only update `views.local` in `RepViews`, so no calculus equivalence between subsuming copies is needed.
2. **Partial-axiom masking leaves safe rows and `E` invariant (`effectiveRows_safe_eq`):** `select_partial_axioms` (`views.rs:223-258`) swaps `partialFlag = true` (`safe = false`) with `unsafeFlag = true, Kind::Axiom` (`safe = false`). Hence `k.effectiveRows.filter Row.safe = logical k.toK.entries`: `E`, `Roles`, `Pred`, and every safe judgment are unchanged across mask entry/exit, while `k.masked` simulates `getDecl` on masked flagged rows.
3. **Multiple `Quot` families are already covered by 1a §6.4.** Every `.quotient .type fam eqName` installs its own `Entry.quot ηEq`, and `check_quotient_member` / `check_quotient_members` enforce per-family uniqueness (`QuotUnique`).
4. **Spelled names resolved by a declaration's view and Lemma M1 (`cone_in_closure`):**
   In `parse/views.rs:805-808` (*read*), `Input::spelling` resolves a spelling only when `self.views.visible(n)` holds. Moreover, of the 25 names in `spelledNames` (`synthetic::SPELLINGS`, `synthetic.rs:29-33`), 20 belong to `fixedNames` (`builtins::fixed_artifact_name`, `builtins.rs:55-60`); the remaining 5 (`And`, `outParam`, `semiOutParam`, `optParam`, `autoParam`) are only ever tested by the kernel on constants already present in the submitted/unfolded term (`nbe.rs:4664`, `inductive::Gadgets`) — never introduced without a mention. Thus in M6, every entry's `e.spelled` (1a §2 & §5) is taken as `{n ∈ fixedNames ∩ spelledNames | Visible k n ∧ n declared in k}`, so `e.spelled ⊆ fixedNames ∩ spelledNames` (hence fixed pointwise by every `Renaming`) and every row named in `e.spelled` is visible to `e.owner`.

**Lemma M1 (`cone_in_closure`).** In a reachable state (`KM.Inv k`), for every entry `e ∈ k.entries` with `e.owner = some o`, every row in `cone e.spelled before e.decl e.rows` is owned by a module in `o`'s import closure (or unowned, which cannot occur in an artifact module since `open_module_artifact` refuses unowned declarations, `artifact/mod.rs:219-221`). *Proof.* By induction along `k.entries`: `RowsOf` inside an open view requires every mentioned constant/projection and literal/quotient prerequisite to satisfy `Visible` (`check_dependencies`, `parse.rs:2430-2476`; `get_dependency`, `views.rs:1006-1015`; `spelling`, `views.rs:805-808`), `KM.Inv` requires `∀ n ∈ e.spelled, VisibleAt e.owner n`, and module closures are transitive (`views.rs:182-208`). ∎

### 2.3 Steps and `KM.Inv`

`Step` is parameterized by `blake3 : List UInt8 → Digest` (instantiated at `Leap.Statement.blake3` in `kernel_sound_dag`). The 1a steps lift to `KM`:
- `declareIdentical`: checks `Identical k.effectiveEntries d` (`k.failed = false`), where `k.effectiveEntries` applies `maskRow k.masked` to each entry's rows while retaining `Entry.decl` (`allRows k.effectiveEntries = k.effectiveRows`), leaving `k` unchanged. This matches `identical_redeclaration` reading the effective declaration map when an active partial-axiom mask replaces a partial definition with an unsafe axiom. In `Stateful/DagSim.lean`, `ModelEventSimM6` matches a successful `.session (.declare _ raw)` directly via `(ms runIdx i iid).readDecl raw = some d ∧ KM.Step blake3M6 k (.session (.declare d)) .ok k'` rather than falling through to base `ModelEventSim` on `k.toK`; `acceptedSyncM6_declare_ok` proves the `stepOwn` accepted-declaration fold leaves effective duplicates unchanged (every primary name is already installed because `maskRow` preserves names and `RowsOf` makes recursors non-partial) and appends one pending entry on fresh installs.
- `declareNow` / `declareDeferred`: require `sp ⊆ fixedNames ∩ spelledNames` with `∀ n ∈ sp, Visible k n`, every mentioned name and literal/quotient prerequisite `Visible k`, `k.isRoot = true → k.view.isSome` (a root declares only in its view: `root_declaration`, `declaration.rs:248-251`), `check_quotient_member`, and on `declareNow` the safe-inductive `RefsInCone sp k.toK.entries d rs` premise of 1a §5 (`declareDeferred` has `¬ Immediate d`, so never `.inductive`), and append `MEntry` with `owner := k.view.map (·.module)` and `imported := false`.
- `checkpoint`: requires `k.FlushOK`, pushes `⟨k.entries.length, .session, k.view, k.masked⟩` to `marks`.
- `commit`: requires `k.FlushOK`, `k.marks = m :: ms` with `m.kind = .session`, and `m.view = none → k.view = none`; sets `marks := ms`. The last premise is the kernel's refusal to commit the checkpoint that entered an import root's view (`commit_checkpoint`, `parse/transaction.rs:546-551`: `closes_module && in_root_view()` returns `Err` before the flush); that refusal is the step that leaves `k`. A session mark with view `none` under an open module view cannot be on top, since the module's two marks are above it.
- `rollback`: when `k.marks = ⟨m, .session, v, mask⟩ :: ms`, sets `entries := k.entries.take m`, `marks := ms`, `artifacts := k.artifacts.filter (·.2.1 ≤ m)`, `view := v`, `masked := mask`, `failed := false`.
- `declare` refused: `declareRefused` sets `failed := true`, as in 1a. An import root's `declare` that `root_declaration` refuses (outside the root's view, or a fresh protected spelling at its exact name; `declaration.rs:228-230, 248-256`) returns before `transaction_result` and leaves the input unfailed: it is the `sessionRefusedBefore` step, whose calls include `declare`, and it leaves `k`.

New steps. The calls not listed with a refused step of their own refuse as 1a's `refusedBefore` does, leaving `k`:

```lean
-- Parameterized by `(blake3 : List UInt8 → Digest)`:
| nameNative : k.failed = false → k.marks = [] → freshNative i s k →
    Step blake3 k (.nameNative i s) .ok { k with natives := (i, s) :: k.natives }
| beginModule : k.failed = false → k.isRoot = false → k.view = none →
    NoUnowned k → ImportsInstalled k M → ValidMask k M.partialAxioms → k.toK.FlushOK →
    let v := some ⟨M.index, closureOf k M, false⟩
    let mask := maskOf k M.partialAxioms
    Step blake3 k (.beginModule M) .ok
      { k.flushed with marks := ⟨k.entries.length, .modInner, k.view, k.masked⟩ ::
                                ⟨k.entries.length, .modOuter, k.view, k.masked⟩ :: k.marks,
                       view := v, masked := mask }
-- A begin refuses in one of three ways (`open_module_artifact`, `artifact/mod.rs:207-240`): before
-- its flush, leaving `k`; in its flush, which poisons; or after a clean flush, when the second
-- checkpoint or `enter_module_view` fails and the call rolls back what it opened.
| beginModuleRefusedBefore : Step blake3 k (.beginModule M) .err k
| beginModuleRefusedInFlush : Step blake3 k (.beginModule M) .err { k with failed := true }
| beginModuleRefusedAfter : k.failed = false → k.toK.FlushOK →
    Step blake3 k (.beginModule M) .err k.flushed
| commitModule : k.view = some v → v.module = M.index → k.toK.FlushOK →
    k.marks = ⟨_, .modInner, _, _⟩ :: ⟨_, .modOuter, v₂, mask₂⟩ :: ms →
    SectionOf k M σ → Encodes σ bytes → blake3 bytes = h →
    Step blake3 k (.commitModule M prov) (.section bytes h)
      { k.flushed with marks := ms, view := v₂, masked := mask₂,
                       artifacts := (M.index, k.entries.length,
                         ⟨M.name, h, M.toolchain, prov, M.imports, σ.rowNames⟩) :: k.artifacts }
| importModule : k.failed = false → k.view = none → NoUnowned k → k.toK.FlushOK →
    blake3 bytes = h → Encodes σ bytes → RefsInstalled k M σ →
    Realized k M σ ν new → (∀ e ∈ new, e.checked = true ∧ e.owner = some M.index ∧ e.imported = true) →
    (∀ i (hi : i < new.length),
      let pre := (k.flushed.entries ++ new.take i).map (·.toEntry)
      RowsOf pre new[i].decl new[i].rows ∧
      Checks new[i].spelled pre new[i].decl new[i].rows ∧
      (∀ np types, new[i].decl = .inductive np types → new[i].decl.safe = true →
        RefsInCone new[i].spelled pre new[i].decl new[i].rows) ∧
      new[i].spelled ⊆ fixedNames ∩ spelledNames ∧
      ∀ n ∈ new[i].spelled, VisibleInClosure k M n) →
    Step blake3 k (.importModule M bytes h) .ok
      { k.flushed with entries := k.flushed.entries ++ new,
                       artifacts := (M.index, k.flushed.entries.length + new.length,
                         ⟨M.name, h, M.toolchain, σ.provenance, M.imports, rowNamesOf new⟩) :: k.artifacts }
-- An import refuses like a begin: before its flush (hash, imports, manifest, or the refusals of
-- `open_module_artifact`), in the flush, or after it, when the replay or one of the two commits
-- fails and the call rolls back to its outer checkpoint (`artifact/mod.rs:318-357`).
| importModuleRefusedBefore : Step blake3 k (.importModule M bytes h) .err k
| importModuleRefusedInFlush : Step blake3 k (.importModule M bytes h) .err { k with failed := true }
| importModuleRefusedAfter : k.failed = false → k.toK.FlushOK →
    Step blake3 k (.importModule M bytes h) .err k.flushed
| rollbackModule : k.marks = ⟨_, .modInner, _, _⟩ :: ⟨m₂, .modOuter, v₂, mask₂⟩ :: ms →
    Step blake3 k .rollbackModule .ok
      { k with entries := k.entries.take m₂, marks := ms,
               artifacts := k.artifacts.filter (·.2.1 ≤ m₂),
               failed := false, view := v₂, masked := mask₂ }
-- A refused commit of the innermost open module is a rollback to the module's begin, and the
-- input is usable again whatever `failed` was (`commit_hashed_artifact`, `artifact/mod.rs:265-301`;
-- `rollback` clears the flag, `parse/transaction.rs:611`). A commit refused because the input is a
-- root's or the checkpoint is not the innermost open one changes nothing (`artifact/io.rs:29`,
-- `artifact/mod.rs:263`).
| commitModuleRefused : k.marks = ⟨_, .modInner, _, _⟩ :: ⟨m₂, .modOuter, v₂, mask₂⟩ :: ms →
    Step blake3 k (.commitModule M prov) .err
      { k with entries := k.entries.take m₂, marks := ms,
               artifacts := k.artifacts.filter (·.2.1 ≤ m₂),
               failed := false, view := v₂, masked := mask₂ }
| commitModuleUnowned : Step blake3 k (.commitModule M prov) .err k
| enterRootView : k.failed = false → k.isRoot = true → k.marks ≠ [] → k.view = none →
    ImportsEntered k imports → ValidMask k axioms →
    Step blake3 k (.enterRootView i s imports axioms) .ok
      { k with view := some ⟨i, closureOf' k imports, true⟩, masked := maskOf k axioms }
| writeBootstrap : k.failed = false → k.isRoot = false → k.marks = [] → k.view = none →
    AllChecked k → NoUnowned k → SectionsMatch k secs tc →
    Step blake3 k (.writeBootstrap path secs tc) (.bytes imgBytes) k
| loadBootstrap (isRoot : Bool) :
    -- initialized from writer's `k_W` (with `marks = []`, `view = none`, `masked = []`, `isRoot := isRoot`; `entries` unchanged, so `Inv.refsInCone` carries over directly from `k_W`'s `KM.Inv`)
| freeze : k.failed = false → k.isRoot = false → k.marks = [] → k.view = none → AllChecked k →
    -- produces `FrozenK := k`
| thaw : -- new input initialized from `FrozenK` (`isRoot := false`; `entries` unchanged, so `Inv.refsInCone` carries over directly from `FrozenK`'s `KM.Inv`)
```

The model's call does not carry the checkpoint, so both refused commits are steps wherever their premises hold; the simulation takes `commitModuleRefused` exactly when the kernel's `owns_checkpoint` succeeds.

`KM.Inv` extends 1a's `Inv k.toK` with: a `modInner` mark sits directly on a `modOuter` mark of the same length, view and masks, and a `modOuter` mark directly under a `modInner` one; a root has no module marks; `artifacts` timestamps monotone and `≤ k.entries.length`; every installed artifact's `rows` are installed rows owned by its module in order; `ArtifactsClosed` (every import named by an installed artifact is installed); `FixedNamesUnrelocated` (in native modules, every `fixedNames` row keeps its exact name); `QuotUnique` (per-family uniqueness and same-module ownership); `spelledVisible` (`∀ e ∈ k.entries, e.spelled ⊆ fixedNames ∩ spelledNames ∧ ∀ n ∈ e.spelled, VisibleAt e.owner n`); and `masked` contains only installed partial rows. Two clauses tie the views saved on marks to the current view, and without them the invariant is not kept by rollback, which installs the popped mark's view: `marksView : ∀ i mk, k.marks[i]? = some mk → mk.view.isSome → mk.view = k.view ∧ ∀ m' ∈ k.marks.take i, m'.kind = .session ∧ m'.view = mk.view` (a mark with a saved view was pushed by a session checkpoint inside the view that is still open, and every mark above it is such a mark), and `viewNeedsMark : k.view.isSome → ∃ mk ∈ k.marks, mk.view = none` (an open view has below it the mark it was entered on). `checkpoint` pushes the current view; `beginModule` and `enterRootView` require `k.view = none`, so every mark they find has view `none`; every pop removes a prefix of `marks`. Three clauses say where unowned entries can be, and Lemma M1 rests on the third: `rootOwned : k.isRoot = true → NoUnowned k`, `viewOwned : k.view.isSome → NoUnowned k`, and `ownedPrefix : ∀ i e, k.entries[i]? = some e → e.owner.isSome → ∀ j < i, ∀ e', k.entries[j]? = some e' → e'.owner.isSome`. A root's entries are imported, loaded from a writer that had none unowned (`writeBootstrap` requires `NoUnowned`, and the step that loads a bootstrap carries it over), or declared in its view; `beginModule` requires `NoUnowned` and `enterRootView` has it from `rootOwned`; an owned entry is appended only by a declare in a view or by `importModule`, both under `NoUnowned`; truncation keeps a prefix.

### 2.4 Host-parametric `Checks`, Lemmas M2 and M3, and per-judgment store invariant

Using 1a §5's `cone (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row)`, `Renaming` (`f`, `inj`, `fixed : ∀ n ∈ fixedNames, f n = n`), `RecStable ν rs`, `Hosts P ν C`, and `Checks sp before d rs`:

- **Lemma M2 (`checks_rename`).** If `Checks sp before d rs`, `sp ⊆ fixedNames`, `φ : Renaming`, `RecStable φ rs`, and `cone sp before' (d.rename φ) (rs.map (·.rename φ)) = (cone sp before d rs).map (·.rename φ)` as sets, then `Checks sp before' (d.rename φ) (rs.map (·.rename φ))`. *Proof.* Since `sp ⊆ fixedNames`, `φ.f` fixes every `n ∈ sp`. For any host `(P, ν)` of the renamed cone with `RecStable ν (rs.map (·.rename φ))`, `(P, ν ∘ φ)` hosts `cone sp before d rs` and satisfies `RecStable (ν ∘ φ) rs` (a recursor row `r` of `rs` named `.str base s` has `(r.rename φ).name = .str (φ.f base) s` by `RecStable φ rs`, and it is a recursor row of the renamed rows, so `ν.f (.str (φ.f base) s) = .str ((ν.f ∘ φ.f) base) s`); apply `Checks sp before d rs` at `(P, ν ∘ φ)`. ∎
- **Lemma M3 (`rowsOf_rename`).** Under the same cone condition, `RecStable φ rs`, freshness of the renamed row names in `before'`, and receiver per-family quotient uniqueness (`check_quotient_member`), `RowsOf before d rs → RowsOf before' (d.rename φ) (rs.map (·.rename φ))`. *Proof.* Per declaration kind: positive conditions (`ReservedOK` prerequisites, stored constructors read by `BlockLayout`, `HasCanonicalEqAt`, quotient family prerequisites) read rows inside the cone; freshness and per-family quotient uniqueness are hypotheses; syntactic relations (`BlockLayout` including uniform occurrences, `group_order`, `has_own_prefix`, confined R1–R4, generated recursor names via `RecStable φ rs`, and `canonicalQuotTypeAt` / the 4-name exact-quotient guard via `φ.fixed`) are equivariant under `Renaming`. ∎
- **Per-judgment store invariant for milestones 3–4 (no change to `Layered/Nbe`):** Every cached entry in a worker `Store` (WHNF, inferred type, positive conversion, native verdict) is a judgment about terms that holds in every host `(P, ν)` of those terms' cone. Every rule in `Layered/Nbe` (`MotiveEval`/`MotiveConv`) already quantifies over all `L : LogicalWorld` agreeing with the rule's input names (`WorldAgreesC`), and `LogicalWorld` carries no names; the renaming lives solely in the map from kernel ids to model names. One item for the re-pin: the footprint of a judgment contains every spelling the context resolved (`GenContextC.Resolved`, `CFootprint.ofSpelling`, `L/Nbe/Motives.lean:88, 152`; *read* at `4a07cef17c`, where the list is the older kernel's). For the cone of 2.2 item 4 to be the footprint, the unconditional part of the footprint at the reworked kernel is the 20 fixed spellings, and `And` and the four binder gadgets enter it through the constant that mentions them, which is how the kernel uses them (`nbe.rs:4664`, `inductive.rs:559-625`; *read*). That is a change to the definition of `Resolved` and to the lemmas that use the five, not to the `∀ L` form.

---

## 3. Abstract sections and zero-premise accounting

### 3.1 Abstract sections (`ASection` and `Encodes`)

Matching `artifact/mod.rs:363-459`, `decls.rs:43-252`, `arena.rs:100-259` (*read*):

```lean
inductive DRef | self (row : Nat) | dep (slot : Nat) (row : Nat)
inductive STerm -- `Term` with `const (r : DRef) (us : List ULevel)` and `proj (owner : DRef) …`

structure SRow where
  display     : Name
  parent      : Option Nat
  params      : List Name
  type        : STerm
  kind        : SKind
  unsafeFlag  : Bool
  partialFlag : Bool
  identity    : SIdentity

structure ASection where
  name       : String
  provenance : Provenance
  direct     : List (String × Digest)
  referenced : List (String × Digest)
  blocks     : List (List SRow)

/-- `bytes` is the wire form of `σ`, via the pure decoder (`theory/Model/Module/Wire.lean`, 384 lines). -/
def Encodes (σ : ASection) (bytes : List UInt8) : Prop :=
  Model.Module.Wire.decodeSection bytes = some σ.records

def ASection.inst (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name) : List Row
def SectionOf (k : KM) (M : ModuleArg) (σ : ASection) : Prop
def Realized (k : KM) (M : ModuleArg) (σ : ASection) (ν : Nat → Name) (new : List Entry) : Prop
def RefsInstalled (k : KM) (M : ModuleArg) (σ : ASection) : Prop
```

**Row order in a section.** A section lists the rows of an entry in wire order, which for an inductive block is not the order of `BlockRows`. The kernel lists a block as `Declaration::names` gives it, each type followed by its constructors, then the next type (`declaration.rs:147-155`), then `T.rec` for each type and the nested `rec_k` of the first (`views.rs:1018-1037`); `register_installed` stores that list, the writer writes it in order (`artifact/mod.rs:276-282`, `artifact/decls.rs:43-90`), and a `(slot, row)` reference indexes it. `BlockRows` puts the formers of all types first, then all constructors, then the recursors. The two differ exactly when a block has two or more types and a type before the last has a constructor. The module model therefore reads an entry's rows through `wireRows : Decl → List Row → List Row`, the identity except on `.inductive`, where it interleaves each former with its constructors and leaves the recursors last. It is defined by splitting the list at `types.length` and each `ctors.length`, so that for every `d` and `rs` it is a permutation of `rs`, keeps the length, and commutes with renaming. `SectionOf`, `Realized`, `rowNamesOf` (hence `Installed.rows` and `depRowOf`) and `ArtifactsCertified` use `wireRows e.decl e.rows`; `BlockRows` and the single-process model are unchanged.

Because `Encodes` is defined through the deterministic function `Model.Module.Wire.decodeSection`, a byte vector determines at most one writer-shaped `ASection`. The pure decoder lives in `theory/Model/Module/Wire.lean` (namespace `Model.Module.Wire`, zero imports) so `theory/Model/Module/Section.lean` stays inside the pure `theory/` layer without importing `src/LeapRefinement/`.

### 3.2 Zero-premise accounting — module artifacts (`kernel/src/artifact/*`)

Every fact relied on at `import_module_artifact` is closed either by a reader check or by the writer's theorem (+ `HasBlake3Collision` disjunction):

| Fact needed on import | Closed by | Rust site / Lean lemma |
|---|---|---|
| Byte digest matches `expected_hash` | **Reader check** | `artifact/mod.rs:325` |
| Wire envelope (`MAGIC`, `VERSION = 2`, toolchain, provenance, module name, direct imports names+hashes+order, no trailing bytes) | **Reader check** | `manifest.rs:58-90`, `mod.rs:528`, `wire.rs:91-97` |
| Sparse referenced modules lie in `closure(M) \ {M}`, distinct, matching name, toolchain, installed hash | **Reader check** | `manifest.rs:94-123` |
| Transitive dependency artifacts in receiver came from identical bytes as in writer | **Writer (`manifest_written`) + collision disjunction (Lemma D)** | `manifest.rs:25-56, 82-121` |
| All `.name`/`.level`/`.term` wire refs have `slot = SELF_SLOT` | **Writer (`writer_tables_self_only`)** | `arena.rs:136-259` |
| Non-`SELF_SLOT` `.decl` wire refs index valid rows of `sparse[slot]` matching writer's declarations | **Writer (`writer_decl_ref_exact`)** | `arena.rs:100-134`, `mod.rs:166-185` |
| Decoded tables match writer's trees renamed by `σ` | **Writer (`encoder_tables`) + Reader (`tables_read`, `terms_read`)** | `arena.rs:444-640` |
| Local names fresh, duplicate-free, non-copy-display, preserve `rec`/`rec_k` parent suffix, fix `fixedNames` | **Reader (`directory_read`, `check_relocation`) + Writer (`block_order`)** | `decls.rs:68-85, 323-375` |
| Block order, flags, universe param `Nodup`/scoping, closedness, acyclic forward refs, inductive links | **Both Writer + Reader checks** | `decls.rs:385-660, 720-884` |
| Safe declaration typing, unfolding, erased theorem proof `v_W`, `BlockEv`, `BlockLayout` (incl. nested inductives and M1c R1–R4) | **Writer (`Inv`, flushed before encode at `mod.rs:277-282`) + M2, M3** | `mod.rs:277-282` |
| Quotient family uniqueness & same-module ownership | **Reader (`quotient::check_replayed`, `check_quotient_member`)** | `decls.rs:731-733`, `quotient.rs:90-115` |
| Partial block validity under receiver's mask | **Reader (re-declares via `input.mutual_definitions`)** | `decls.rs:704-719` |
| Literal support (`Nat`/`String`) present & visible at exact fixed names | **Reader (`literal_dependencies`) + Writer `FixedNamesUnrelocated`** | `mod.rs:531-535`, `decls.rs:405-410` |

### 3.3 Zero-premise accounting — bootstrap flat images & `freeze`/`thaw`

| Fact needed on `load_bootstrap_mapped{,_root}` / `thaw` | Closed by | Rust site / Lean lemma |
|---|---|---|
| Alignment, magic/version/ABI/source `(0,0)`, disjoint in-bounds directory, counts, hash-table capacities, hint bounds | **Reader (`Image::load`, `read_directory`)** | `flat.rs:175-253, 293-309` (`Image/LoaderAgrees.lean`) |
| All 20 flat-image sections / 13 lazy `Pages::new` (`PageRecord`) record decoders (`PackedNodes`, `Extras`, `LevelArgs`, `WideMasks`, `Nats`, `Strs`, `Levels`, `LevelEntries`, `Displays`, `NameKeys`, `DisplayEntries`, `NameEntries`, `DeclEntries`) + `WORDS`/`BYTES` + `HINTS`/`HINT_TABLE` + `LEVEL_TABLE`/`NAME_TABLE`/`DISPLAY_TABLE`/`DECL_INDEX` + eager `FREE_NAMES`/`FREE_BOUNDS` round-trip identically to writer's `Input` (`ImageEncodesInput img s₀`, fresh AND `shared_base_image` extending branches) | **Writer (`snapshot_encode_fresh`, `snapshot_encode_extending`) + extracted `Pages` + `from_image_sim`** | `flat.rs:8-35`, `snapshot/encode.rs:226-709`, `decode.rs:22-269`, `thaw.rs:151-205`, `storage/page_cache.rs` |
| `BOOTSTRAP` registry (magic, toolchain, exact `sections`/hashes, `DECLS`/`DECL_INDEX` 1-to-1 match, total duplicate-free `OwnerMap`, `MappedArtifactRows`, `copies`/`copy_of`/`repeated`) | **Writer (`encode_bootstrap_registry_spec`) + Reader (`decode_bootstrap_registry`)** | `artifact/io/bootstrap.rs:13-260`, `views/bootstrap.rs:12-78`, `storage/packed.rs:46-350` |
| Quotient family uniqueness across loaded image | **Certified writer (`KM.Inv.quotUnique`, preserved by `KM.inv_loadBootstrap` in `dag_step_loadBootstrap`; the reader's `check_quotient_members` is not used by the proof)** | `theory/Model/Module/Step.lean` (`KM.inv_loadBootstrap`), `Stateful/DagSim.lean` (`dag_step_loadBootstrap`) |
| `hints.packed` hash-cons lookup soundness | **Consumer check (`matches_hint` checks full node equality)** | `scope_backend.rs:1966-1971` ([stateful-layer-premises.md](stateful-layer-premises.md) F3) |
| `freeze`/`thaw`: quiescent preflight, `native::record` `HolderOK` & `native_authorized_phys_frame`, `renew_pages` read invariance, independent `Input` sharing sealed bases/views | **Simulation lemmas F (`freeze_sim`, `thaw_sim`)** | `snapshot/thaw.rs:39-148` |

---

## 4. Multi-process DAG companion theorem (`kernel_sound_dag`, §1.6)

The session alphabet embeds in `CallM6`, including the six view operations listed in §1. The twelve additional calls cover module checkpoints, artifacts, frozen inputs and bootstrap images. A family may contain a single run.

### 4.1 Extended calls, transcript predicates, and statement (unconditional disjunctive form)

**Calls and handles.** `DagTypes.lean` defines `CallM6` and its dependent return type. `DagHost.lean` pins each entry to its generated body through `m6EntryCode`. This includes the extracted `snapshot.write_bootstrap` and both mapped loaders. A write takes the input, destination path, section digests and toolchain digest. A load takes the bytes of its immutable backing, section digests, toolchain digest and thread count.

| Operation | Public state at return |
|---|---|
| `newRoot`, `thaw`, successful mapped load | The caller receives a fresh input. A refused load creates none. A frozen handle may be used for several thaws. |
| Module entry, naming and import | The retained input receives the returning call’s writeback. A successful begin also allocates a module token containing the outer publication and inner module checkpoints. Commit and rollback consume the token on either verdict. |
| `freeze` | Success consumes the input and allocates a frozen handle. Refusal returns the input under the same handle. Its terms may have grown during `native::record`. |
| `writeBootstrap` | The call borrows its input. On success the public result records the bytes of the inode that its rename published at the destination. |

**Which executions the theorem covers.** `ConcurrentRuntimeM6` starts with `ProcessStart` at the empty public state. It carries the pinned entry, thread and site code, atomic execution, boundary replay, disjoint live public receivers and well-bracketed public calls. `ExecToConcurrentM6` ties the build to the extracted image and projects all ABI returns in log order. Each return has its matching activation’s entry, the arguments and writeback in `RetainedFrameM6`, and a pre-state obtained after the caller’s drops. `RunsM6` projects those events to their calls and results. These definitions are in `Layered/Stateful/{DagHost,DagSim}.lean`.

**Which bytes a load inherits.** For a successful bootstrap write, `RenamedContentM6` selects the writer activation’s successful rename from staging path `src` to `dest` with no subsequent rename by that activation before it leaves. Replay through that rename returns the destination inode and its content at that instant. Another activation can replace the destination before the first writer returns. An `envFile` observation may write at an offset, replace or truncate an inode, create a file at an unbound path, unlink a path, or rebind it to an existing inode. In the simple system, `ReliedWrite W k i` identifies the writes selected by successful wired loads; at those writes `SimpleStepM6` requires the simple sink’s publication to equal the public event’s bytes. On the concurrent-host side, `ExecToConcurrentM6` and `RunsM6` are parameterized by `relied : Nat → Prop` (instantiated at `ReliedWrite W k` in `KernelSoundDagConclusion`, leaving single-process `WellBehavedHost` unchanged). Whenever `relied` holds for a successful bootstrap write, `RenamedContentM6` adds the external-environment execution assumption `StagingUnmodifiedM6` on the same `(before, after, src, ticket, r)`: along one realized `BoundaryReplay` of `σ` reaching `r` at the publishing `fsRename` and continuing to `σ.now`, `before` contains `owner`'s exclusive creating `fileOpen` (`createNewFlag = true`) at `src` binding `(src.bytes, iSrc)`, and every intervening `envFile` observation along that realized segment (`EnvFilePreservesStaging`) preserves `paths src.bytes` and `inodes iSrc`. Same-process noninterference is not assumed here; the M6 (B) proof must separately establish that no other activation of the same process modifies `paths src.bytes` or `inodes iSrc` during that window, prove exclusive use of the writer's own file handle and buffer through pinned bodies (using `FileState.Fresh` for fresh handle/buffer numbers), and fold `FileEffect` across the writer's file operations to derive `published = ev.published`. Establishing same-process noninterference requires the kernel to serialize the file-producing region of `write_bootstrap` within a process (which the pinned kernel does not yet do) and requires the fine host to make an unwinding release of that lock abandon the guarded normal continuation. See `Host/FileRows.lean`, `Layered/Stateful/DagHost.lean`, and `Layered/Host/PureM6.lean`.

**Edges and meanings.** A site is a process and event index. `DagWiring.importMatch` supplies a successful producer commit returning the imported bytes and hash. The two module arguments and provenance values may differ. `snapshotMatch` supplies a successful writer of the loaded bytes for either load variant. The loader checks its own metadata. `rankStep` orders successive sites in one process and `acyclic` puts every selected producer strictly before its consumer. `ReadableDag` establishes per-run readability, restoration at the saved checkpoint, and inheritance of handle meanings from the earlier freeze or the wired writer. The accepted declarations are computed by `acceptedDagState` and `acceptedDag`. The computation tracks pending and settled entries, saves the checkpoint cuts, restores on an owned rollback (including a refused commit that rolls the module back), renames imported declarations and inherits the producer’s settled state at thaw or load.

**Public statement.** In `Layered/Stateful/DagSim.lean` the theorem has this header:

```lean
theorem kernel_sound_dag (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    KernelSoundDagConclusion b
```

`KernelSoundDagConclusion` gives `NonVacuous (Runs b)`. For every wired family of `RunsM6 b (ReliedWrite W k)` transcripts it gives either two distinct emitted sections with equal BLAKE3 hashes (`HasBlake3CollisionM6`), or meanings and import renamings satisfying `ReadableDag` and `SoundDagTranscript` for each run. At every input and prefix the latter supplies a well-formed environment realizing the accepted declarations. Inspection answers persist at later prefixes since the last rollback. Query answers hold in the environment immediately after the query, and a successful module commit returns the hash of its bytes. Environments extend across rollback-free intervals. Every dependency-closed sublist satisfying `StandardAxioms` has a consistent realization. When the sublist includes a quotient type, `DepClosedM6` includes the source list’s inductive declarations for `Eq` and its copies.

The public proof uses `dag_trace_sim` and `soundDagTranscript_of_traceSim`. The layer (A)/(B) factorization takes the same conclusion through `SimpleSystem.RunsOf`. Layer (C) projects `host.toStdLibraryLaws` into the multi-process layer (A). The bootstrap transfers use the 64-bit platform, total size, usize size and two unstable-sort laws from that bundle. [Layer statements, §1.3](stateful-layer-end.md)

### 4.2 Proof architecture (`dag_trace_sim`, Lemma D, and Lemma D′)

By excluded middle on `HasBlake3CollisionM6 F`: if a collision exists, the left disjunct holds immediately; otherwise every pair of sections in `emittedSectionsM6 F` with equal BLAKE3 hashes is byte-for-byte equal.

Under no collision, proceed by strong induction on `W.rank ⟨k, i⟩` (well-founded via `InvImage (· < ·) W.rank`, increasing along each run by `W.rankStep` and along cross-run edges by `W.acyclic`), carrying a certified product registry `CertReg` over all sites `t` with `W.rank t < W.rank ⟨k, i⟩` (`CertSection` with writer's `k_W`, `KM.Inv k_W`, `SectionOf`, `Encodes`; `CertSnapshot` with quiescent `k_W`, `KM.Inv k_W`, `Rep`; `CertFrozen` with `k_F`, `KM.Inv k_F`, `RepFrozen`) and per-input `Rep`/`RepFailed` + `KM.Inv`:

- **Commit (`W`):** Flushes, applies `commit_encodes` to get `σ` with `SectionOf k M σ`, `Encodes σ bytes`, `blake3 bytes = h`, records `CertSection ⟨k, i⟩ bytes` in `CertReg`, steps `KM.Inv`.
- **What the registry certifies of a state (`ArtifactsCertified`).** Lemma D is stated for two states in which every installed artifact has a section, the same for equal hashes, such that: the artifact's name, direct imports and referenced modules are the section's; the rows of the entries its module owns are the section instantiated at the artifact's row names; those entries have the section's block lengths, in order; and the naming keeps the fixed names (`FixedPreserving`). The block lengths are what make an entry of the writer and the entry of the receiver that holds its renamed rows the same block, so that a block's siblings map into the receiver's cone. A committed artifact has all of this from `SectionOf`, an imported one from `RefsInstalled` and `Realized`, and a loaded bootstrap from its writer; the induction of `dag_trace_sim` carries it for every state it applies Lemma D to.
- **Import (`R` + Lemma D + Lemma D′ + M1–M3):** Look up `t = W.importSrc ⟨k, i⟩` (`W.rank t < W.rank ⟨k, i⟩`) in `CertReg` to get writer `k_W`, `KM.Inv k_W`, and writer-shaped `σ` with `SectionOf k_W M_W σ` and `Encodes σ bytes`. Apply `import_realizes` (`R`) to get `RefsInstalled k M σ` and `Realized k M σ ν new` with injective, fresh `ν` fixing `fixedNames` and keeping each recursor row's last component.
  - **Lemma D (`deps_correspond`):** For each section `σ` references, the receiver's and writer's installed artifacts have equal BLAKE3 hashes (`RefsInstalled` + `manifest_written`), hence equal bytes (by `¬ HasBlake3CollisionM6 F`), hence equal `ASection` (by `Encodes`). By induction on the reference graph depth, their rows correspond under a single injective finite partial map `φ_part` (consistent across overlapping closures because each mapping is determined by the two inputs' namings of the same abstract rows), extended on `M`'s own rows by `ν ∘ ν_W⁻¹`, fixing every name in `dom(φ_part) ∩ fixedNames`, and mapping no non-fixed name into `fixedNames` (since `FixedNamesUnrelocated` holds on both sides and relocated copies carry the `_leap_copy` component, which no name in `fixedNames` has).
  - **Lemma D′ (`renaming_of_partial`):** Because `Name \ fixedNames` is countably infinite and `dom(φ_part) \ fixedNames` and `ran(φ_part) \ fixedNames` are finite of equal cardinality, `φ_part` extends to a total injective `φ : Renaming` fixing `fixedNames`, with `RecStable φ e.rows` for every entry `e` of `M`: each recursor row of `M` and the type it is named from are rows of `M`, so both are in `dom(φ_part)`, and the reader keeps the recursor's last component under the relocated type (`decls.rs:338`). No condition is put on names of the shape `T.rec_k` that are not rows.
  - Set `importRen ⟨k, i⟩ := φ` and set `new` to the writer's entries of `M` renamed by `φ` (preserving theorem proof terms, with `spelled := e.spelled` unchanged since `e.spelled ⊆ fixedNames`, `owner := some M.index`, `checked := true`, `imported := true`). By `SectionOf` and `Realized` at the same `σ`, their rows equal the rows `R` installed. By M1 (`cone_in_closure`), each entry's `cone e.spelled` lies in `M`'s closure, so the cone condition of M2 (`checks_rename`) and M3 (`rowsOf_rename`) holds; `RowsOf` and `Checks` follow from the writer's `KM.Inv k_W`, and `RefsInCone` for safe inductives transports from `k_W`'s `Inv.refsInCone` via `cone_rename_subset` instantiated at `rs := []` (since `cone e.spelled _ _ [] ⊆ cone e.spelled _ _ e.rows` and `e.spelled ⊆ fixedNames`). Step `importModule` preserves `KM.Inv` and `Rep`.
- **Snapshot write / load (`I`) and `freeze` / `thaw` (`F`):** `writeBootstrap` records `CertSnapshot`; `loadBootstrapMapped{,Root}` looks up `W.snapshotSrc ⟨k, i⟩` and establishes `Rep s' k_W'` directly (carrying `KM.Inv k_W'`); `freeze`/`thaw` do the same in-process via `CertFrozen`.
- **Projection to §1.6:** Identical to milestone 5 ([stateful-layer-end.md](stateful-layer-end.md) §§2.2–2.5), using `extendPred` at every settled entry (live or imported) and instantiating 1a's host-parametric `Checks` at `ν = Renaming.id` for clause 4 (note `e.spelled ⊆ spelledNames`, covered by `DepClosed`).

---

## 5. Rust simulation lemmas and `RepViews` / `RepPacked` / `RepFrozen`

### 5.1 Relation extensions

- **`RepViews s k rows`.** Translate module indices, names and owners through their lookup functions, and tie the physical map cardinalities (`mapLen views.artifacts` and `mapLen views.modules`, i.e. `storage.Map.impl.len`) to the modeled artifact count (plus the active view, if any). Each registered artifact satisfies `InstalledArtifactMatches`: it has the modeled digest, toolchain, provenance, ordered imports and row count; for each in-range declaration index representable as a `usize`, the mapped handle denotes the model row name, and conversely every successful declaration lookup has an in-range index and a handle denoting that row name; every successful `MappedArtifactRows.level` lookup returns an in-bounds level handle and, when `poly = false`, a closed level (`LevelClosedA`); its `encoded_tables` slice decodes via `decodeArtifactTables` at the current name-arena length (monotone under arena growth via `decodeArtifactTables_mono`) to declaration rows matching the mapped declarations in order, with each row's mapped handle `h` and wire `display` handle `d` satisfying `views.copy_of h = ok od` with `od.getD h = d`, and with every non-polymorphic level entry closed in the level arena (`LevelClosedA`). An active view identifies its concrete ordinal and visible closure. For a named module, its direct imports generate that closure together with the module itself, and its installed block handles match its owned entries in order. With no active view the direct imports and installed blocks are empty. `SelectedPartialHandle` selects the first listed copy owned by the requested module, or the owned display itself when there is no copies entry. `displayRouting` relates actual handles to their display names, including that every entry `c` in `views.copies[disp]` is in-bounds in the name arena and satisfies `c = disp ∨ views.copy_of c = some disp`. `viewsBases` records `FlatBaseOK` for `views.names` and `views.closures`, and `localFlatNone` records `views.local.flat = none`. The declaration-name steps and the successful declaration step carry the installed, visible equality head across the call through `EqRoutePreserved`. Both `RepViews` and `RepViewsPrePublish` carry `copyMapsUnpacked : s.views.minted.flat = none ∧ s.views.copy_of.flat = none` for packed and unpacked inputs. Mapped bootstrap rebuilds `copy_of` by inserting copy-to-display entries into a default map. Sharing defaults `minted` and clones `copy_of`, preserving its producer's backing. These facts establish `copyMapsUnpacked` in the thawed input's `RepViews`.
- **`RepPacked s rows`.** Relate the declaration map to its row lookup function and the local overlays to their backing image. `PackedTermsPhysOK` embeds the flat-aware `TermsPhysOK` (supplying `StoreOK` with `TermStoreOK`, `CellMetaOK`, `FreeNamesOK`, `Layered.Terms.HintChainsOK`, `TermStoreWF` bounds, `LevelArenaWF`, and `InstOK`) together with UTF-8 string validity (level-map layout is carried by `levelMapFlat : FlatMapOK`; `verified_level_store::intern` validates every candidate hit against the level arena); `hintChains` carries the writer-facing `Layered.Check.HintChainsOK` (`Check/WriterDecodes.lean`), which can be constructed from `Layered.Terms.HintChainsOK`'s seven projections (`headsIn`, `prevDown`, `prevKeysIn`, `prevInj`, `headNotPrev`, `headsInj`, `headsListed`), and `hintBasesUnpacked` records `(Arc.deref s.t.scope.hints.heads.base).flat = none ∧ (Arc.deref s.t.scope.hints.previous.base).flat = none` (matching M4's `RepPhysFailed.hintBasesUnpacked`). Flat-backed maps satisfy `FlatMapOK` (parameterized by `unique : Bool` and key-representability guard `keyOK : K → Prop`): on the flat backing alone (`flatOnlyMap fa`), independent of local entries and tombstones, positive lookups follow first-match semantics on the flat entry base (matching `DISPLAY_TABLE` and `LEVEL_TABLE` `firstIndex` for `name_map` and `level_map`, and unique keys for `name_intern` and `decls`) and absent keys satisfying `keyOK` return `none`, while full-map lookups return for every key satisfying `keyOK` (`NameKeyHashable`, requiring `(BigUint.digits n.val).length ≤ Usize.max` on `.Num _ n` because `NameKey.stable_hash` calls `BigUint.to_u32_digits`, for `name_intern`; `fun _ => True` for the other three maps). `SingleBaseImage` ties every paged flat base (`fl.pages = some pg`) and `hints.packed` to at most one backing `baseImg : Option (Arc flat.Image)` (allowing sealed in-memory bases with `fl.pages = none`), and when `baseImg = some img`, `baseCoherence` carries `ExtendingBaseOK s img` from the earlier certified writer site. `ownerMapOK` and `hintsOK` constrain the owner map and hint index; the artifact-row lookup clauses belong to `RepViews`.
- **`RepFrozen fr k s₀`.** Tie the frozen storage, seven sealed tables, module views, count and recorded verdicts to the producing input `s₀` and its quiescent model `k`. The frozen declaration map agrees with `s₀.env.decls` on lookups and `mapLen` (`storage.Map.impl.len`), satisfies key identity (`raw.name = h`), and covers `k.effectiveRows` mutually under row denotation at `s₀`. `viewsShared` records idempotence of `ModuleViews.share` on `fr.views`; `repeatedWF` records `BaseLenWF fr.views.repeated` (carried into thawed `RepMarksM` by `thaw_sim`); `undoClear` records empty undo journals on `fr.{name_map, name_intern, decls}` and the six view maps (`modules`, `ordinals_by_name`, `artifacts`, `copies`, `copy_of`, `owners`); `freeNames` ties `fr.storage.free_names` to `termCell s₀.t.scope` `.Free` cells; and `baseCoherence` ties all paged frozen bases/maps and `fr.storage.hints` to a single `baseImg`, carrying `ExtendingBaseWitness s₀ img` and the `DECLS` flat-entry correspondence when `baseImg = some img`.

**Flat-base chunk tiling.** `FlatBaseOK.flatOK` (`LeapRefinement/Terms/ArenaWF.lean`) requires `ChunksTile fl.prefix_len.val fl.chunks.val fl.sealed_len.val`: each chunk in `fl.chunks` starts where the previous chunk ends, tiling `[prefix_len, sealed_len)` in order (allowing empty chunks). `FlatBaseOK.get_chunk` derives the returning `Base::get` lookup for any `i ∈ [prefix_len, sealed_len)` from `ChunksTile`, and the base producers (`FlatBaseOK.of_from_packed` and `FlatBaseOK.thaw_base` in `ArenaWF.lean`, `seal_get` in `Check/BaseTransport.lean`, `arena_freeze_wf` and `arena_base_cut_cells` in `Check/EnvTransaction.lean`, and `renewBase` and `shareFrozenBase` in `Stateful/Module.lean`) maintain it.

**Receiver universe rows.** R3 (`import_read_tables_sim`) establishes `LocalUniversesOK` for the level handles and their flags. The lists have equal length, each paired handle is live and a false polymorphism flag requires a closed level. R4 preserves the lists. Transport the row bound and closedness along level-arena extension using `UniverseRowOK.mono` before applying R5 (`import_read_terms_sim`). R5 uses the unpacked hint-interner bases and the U32 interner entry-lookup specification directly.

**Closed declarations (`DeclsClosed`).** `DeclsClosed s.t s.env` is carried in `RepCaches`, `MarkOK`, and `MarkOKM` (`stateful-layer-rep.md` §§2–3), so freeze obtains closure from `RepM` alongside `RepViews.localFlatNone`. Init, checkpoint/commit/rollback, term growth/rewinds, ordinary/mutual/quotient declarations, `thaw_sim`, and `load_bootstrap_mapped_sim` preserve it. For safe and unsafe inductive installations, the M3 proof must establish the hypotheses of `Layered.Check.block_tail_declsClosed` (`Check/BlockDecls.lean`) at the block tail.

**Checkpoint journals and repeated-view bounds (`RepMarksM`, `RepFrozen`).** `RepMarksM.ownerUndo` (`Layered/Stateful/Module.lean`) is `Layered.Check.ModuleCodec.OwnerJournaled s.views.owners (g.marks.reverse.map fun m => Layered.Check.ModuleCodec.ownerSnapshot m.inpC.views.owners)` (`Check/ModuleOwnerJournal.lean`, carrying ordered, bounded undo checkpoint offsets, insertion preservation via `owner_journal_insert`, and exact lookup restoration on rollback), together with saved owner-base agreement across all marks (`∀ m ∈ g.marks, s.views.owners.base = m.inpC.views.owners.base`) and `g.marks = [] → s.views.owners.undo = none`. `RepMarksM.repeatedWF` and `RepFrozen.repeatedWF` carry `BaseLenWF s.views.repeated` and `BaseLenWF fr.views.repeated` so `Base::push` extends `ViewPrefixes.repeated` without overwriting earlier slots; `thaw_sim` transfers `repeatedWF` from `RepFrozen.repeatedWF`, and `load_bootstrap_mapped_sim` establishes it from `BaseLenWF.default` and `restoreBootstrapCopyRepeated`.

**Hint chains (`StoreOK.hints`).** `Layered.Terms.StoreOK` (`Layered/Terms/Store.lean`) carries `hints : Layered.Terms.HintChainsOK s` (`Layered/Terms/Hints.lean`), and `StoreSame` (`Layered/Stateful/Phys.lean`) carries `hints : Layered.Terms.HintChainsOK s'`, so term-store frames preserve hint-chain well-formedness without a separate frame family. The seven `Layered.Terms.HintChainsOK` projections (`headsIn`, `prevDown`, `prevKeysIn`, `prevInj`, `headNotPrev`, `headsInj`, `headsListed`) construct the distinct writer certificate `Layered.Check.HintChainsOK` (`Check/WriterDecodes.lean`) carried by `RepPacked.hintChains`. The store producers (`storeOK_of_storage_default` in `Check/InputBuilders.lean`, `thawedStore` and `fromImageStore`/`fromImageRepOfRead` in `Stateful/Module.lean`) establish `Layered.Terms.HintChainsOK` via `HintChainsOK.of_default`, and the store transports (`free_variable_store_ok` and `storage_node_store_ok` in `Terms/Store.lean`, `intern_bound_hints` and `intern_binary_hints` in `Terms/Intern.lean`, `storage_rewind_hints` in `Terms/Rewind.lean`, `save_abstract_ok` in `Terms/Close.lean`, `save_subst_ok` and `save_block_ok` in `Terms/ScopeContract.lean`, `set_arguments_ok` in `Terms/Substitute.lean`, `Layered.Terms.StoreOK.mono_levels` in `Check/Instantiate.lean`, and `Layered.Terms.StoreOK.of_same`, `terms_freeze_phys_frame`, `terms_fork_leased_phys_frame`, `terms_retire_phys_frame`, and `storeOK_rewind` in `Stateful/Phys.lean`) maintain it.

**Rollback-mark invariants (`RepPacked`, `MarkOKM`, `ViewPrefixes`, `RepMarksM`, `RepFrozen`).** `RepPacked.depsTail` records `MemoTailClear s.dependencies` (matching `RepPhysFailed.depsTail`), so dependency-memo rollback via `rollback_deps_restores_undo` applies from both `RepM` and `RepMFailed`. `MarkOKM` carries the saved checked environment, entry, and literal invariants (`live : EnvOK m.inpC.t m.inpC.env synthetic.Context.LIVE m.rowsC`, `entry : EntryPhys m.inpC`, and `literals : LiteralAdmission m.inpC`) alongside `packed` and `declsClosed` so rollback restores `RepM.live`, dependency-memo closure, and literal admission. `ViewPrefixes` uses structural `Layered.Check.BaseExtends` for all five restorable view arrays (`closures`, `names`, `parents`, `identities`, `repeated`), supplying `base_truncate_restore` with verbatim saved bases and live backing even from `RepMFailed`; this structural relation holds because under an open checkpoint the five arrays change only by `push`, the same call's `pop`, and rollback's `truncate`, while `seal` and `share` run only at `freeze` and `thaw` (which require no open checkpoint). `RepMarksM.parentsIdentitiesWF` and `RepFrozen.parentsIdentitiesWF` record `BaseLenWF` on `views.parents` and `views.identities` (established from defaults, `sealBaseLenWF`, and bootstrap registration pushes, and carried through thaw and replay) so creating the first checkpoint from arbitrary `RepM` has reflexive `BaseExtends` for all five view arrays. `RepMarksM.natives` records equality of the native-module registry maps with every saved mark (`∀ m ∈ g.marks, s.views.native_modules = m.inpC.views.native_modules ∧ s.views.native_indices = m.inpC.views.native_indices`), which holds because `name_native_module` refuses under an open checkpoint and nothing else mutates those two maps (supplying the equalities needed because `ModuleViews.rollback` leaves them unchanged). `RepMarksM.savedBaseLen` records `∀ m ∈ g.marks, s.t.scope.base_len = m.inpC.t.scope.base_len`, supplying the `s.t.scope.base_len.val ≤ termLen m.inpC.t.scope` bound (equivalently the packed length in `m.cp.terms.storage` by `MarkOKM.terms`) that `terms_rewind_store_frame` requires for `FreeBoundsOK` after storage truncation (and surviving the first physical rollback unchanged for the second in paired module rollback); this holds because returned operations preserve the live input's `base_len` across an open mark, while worker forks (`Storage::fork` and `Storage::fork_leased`) initialize their own private copies. `RepMarksM.savedPackedHints` (`∀ m ∈ g.marks, s.t.scope.hints.packed = m.inpC.t.scope.hints.packed`) and `RepMarksM.savedBaseImage` (`∀ m ∈ g.marks, ∀ img, SingleBaseImage m.inpC img → SingleBaseImage s img`) preserve the live input's packed hint index and backing-image coherence across open marks: `Terms::freeze` and `Terms::rewind` leave `hints.packed` and every arena/map flat-base image handle unchanged, so rollback recovers `HintIndexOK` at the saved extents and reconstructs `SingleBaseImage` and `ExtendingBaseOK` from `MarkOKM.packed.baseCoherence`; both hold because returned operations under an open mark neither replace `hints.packed` nor rebind flat-base image handles (`from_image`, `thaw`, and `snapshot::freeze` run only with no open mark, while `Pages::trim` preserves `image` and `len`).

**View-closure support and poisoned local routing (`RepViews`, `RepViewsPrePublish`, `RepMFailed`).** `RepViews.closureSupport` records that every bit `ord₂` set in a registered module's closure bitset (`ModuleViews.includes s.views ord₁ ord₂ = ok true`) maps to a registered module `idx₂` in `Model.closureOfAt k idx₁`; `RepViewsPrePublish.closureSupport` uses the same pending-module branch as `RepViewsPrePublish.registryMatch` (`idx₂ = M.index ∨ idx₂ ∈ Model.closureOf' k (M.imports.map Prod.fst)` for the unpublished `M.index`, and `Model.closureOfAt k idx₁` for already-installed modules). This prevents unconstrained bits at unmapped or out-of-range ordinals from leaking into `registryMatch` or `viewMatch` when `add_module` appends a new module ordinal and unions parent closures, and holds inductively from empty defaults, `add_module` (setting only the new ordinal's bit and unioning already-registered parents' closures), freeze/thaw, and bootstrap reconstruction. `RepMFailed.localFlatNone` records `s.views.local.flat = none` alongside `RepViews.localFlatNone` so `visible_constant` reads the live overlay length rather than a stale cached `flat` length when `view_declaration_name` / `declaration_name` updates `views.local` on a poisoned input; `views.local` is never flat-backed (`ModuleViews.default`, `select_all`, and `rollback` construct it with `flat = none`, `Input::freeze_views` seals then shares via `ModuleViews::share` which requires `current.is_none()` and initializes `local` from `ModuleViews::default`, and `Map::insert` preserves `flat`).

### 5.2 Named simulation lemmas (uniform 3.4 shape)

- **W (`commit_encodes`):** `encoder_tables` (first-use table order; `writer_tables_self_only`), `writer_decl_ref_exact`, `write_decl_records`, `block_order`, `manifest_written` → `SectionOf k M σ ∧ Encodes σ bytes ∧ blake3 bytes = h`.
- **R (`import_realizes`):** `manifest_read`, `tables_read`, `directory_read` (fresh, duplicate-free, `rec`/`rec_k` suffix, `check_relocation` fixing `fixedNames`), `terms_read`, `blocks_read`, `links_valid`, `check_replayed_sim`, `partial_recheck_sim`, `replay_rollback` → `RefsInstalled k M σ ∧ Realized k M σ ν new` (stated for writer-shaped `σ` only).
- **I (`image_round_trip`):** `snapshot_encode_fresh_all` (all 20 sections / 13 lazy record decoders + `HINTS`/`HINT_TABLE` + `FREE_NAMES`/`FREE_BOUNDS`) + `snapshot_encode_extending_all` (`shared_base_image` prefix-copy + suffix-merge across sections 1–13), `from_image_sim` (round-trip via certified `ImageEncodesInput`, which packages `Loaded`, `decodeProjection`, `DerivedAgree`, `EncoderTablesOK`, `WriterRowsWith`, `WriterSectionsAgree` carrying eight section counts (the six term arenas plus `LEVELS` and `NAMES`), per-slot reads for the six term arenas, and exact `BOOTSTRAP` bytes, and `flat.Image.bootstrap`), `encode_bootstrap_registry_spec`, `decode_bootstrap_registry_spec`, `ownerMap_mapped_spec`, `mappedArtifactRows_spec`, `staged_write_spec` → `Rep s' k'`. The bootstrap encode/load lemmas carry `KM.Inv` (from `CertSnapshot`) and the end-statement host/platform premises (`platform64`, `sizeOfTotal`, `sizeOfUsize`, `sortUnstableByKeyLaw`, `sortUnstableByLaw`).
- **F (`thaw_of_freeze`):** `freeze_sim` (`ensure_quiescent`, `native::record` `HolderOK` + `native_authorized_phys_frame`, sealing + `renew_pages`) and `thaw_sim` → `Rep s' k'`.
- **V (views & naming):** `new_sim` (`Input::new` at `KM.init false`, supplying `.session (.newInput _)`), `new_root_sim` (`Input::new_root` at `KM.init true`), `name_native_module_sim`, `enter_root_view_sim`, `begin_module_artifact_sim`, `rollback_module_artifact_sim`, and the six naming/view queries (`visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation`), plus lifting existing M3–M4 calls from `ViewsIdle`/`InputUnpacked` to `RepViews`/`RepPacked` (with `Layered.Terms.HintChainsOK` preserved automatically inside `StoreOK`).

**Writer checkpoints.** Take `views.installed_blocks` and commit the inner module checkpoint before encoding. `commit_module_inner_for_encode_sim` gives the surviving publication mark, the alignment of the taken handles with the module's rows, and `RepMPrePublish` for the closed view whose bytes are being encoded. The artifact lookup for the new module is still empty. An encoder failure rolls back the outer publication checkpoint. After successful encoding, publishing adds the artifact and establishes the row bounds and denotations in `RepViews`.

**Receiver success and rollback.** Feed the successful replay the writer's `Encodes` witness and the receiver's actual imported rows. The directory records a group per block and an address and member index per declaration. At each block preserve earlier lookups and show conversely that every resulting row is either an earlier row or one just installed. `register_artifact_keeps_input` preserves the receiver's environment, terms and jobs while allowing a refresh of its spelling context and generation. For arbitrary input bytes the error proof starts at the represented pre-open state, follows the successful open and failed replay, and shows that a returning rollback succeeds and recovers `RepM` for the flushed pre-open model. `import_open_replay_err_rollback_sim` takes no encoding witness and requires no denotation for partially installed rows at the failed replay.

**Snapshot publication.** For a write selected by `ReliedWrite`, identify the bytes in the file bound to the staging path at the successful rename. The DAG load uses that publication event and its bytes. Another writer may rename to the same destination before the first call returns, so the file at return need not contain the first writer's bytes.

**Pool-reply lift (`FlushP` migration).** Fifteen module theorems use `Stateful/FlushP.lean`'s pool-reply interface (`BodyRun` over the generated `Leap.Host.Twin.Body.Kernel.*` bodies and `SimpleReplies pureSessionProgram.closures` from starting reply state `rs`, threading `rs'` and preserving the unread suffix `rest`): in `Stateful/ModuleFlush.lean`, `flush_repM_sim`, `whnf_under_repM_sim`, `infer_under_repM_sim` and `is_def_eq_under_repM_sim`; in `Stateful/Module.lean`, `checkpoint_repM_sim`, `commit_checkpoint_repM_sim`, `begin_module_artifact_sim`, `commit_artifact_checkpoint_sim`, `commit_module_inner_for_encode_sim`, and `commit_encodes`; in `Stateful/ModuleImport.lean`, `import_open_replay_err_rollback_sim`, `import_open_module_artifact_sim`, `import_realizes`, and `import_module_artifact_sim`; and in `Stateful/DagSim.lean`, `dag_step_import`. The two uncalled `SectionHasher`-generic stubs (`commit_hashed_artifact_sim` and `import_hashed_artifact_sim`, which have no separate `Twin.Body`) are retired in favor of `commit_encodes` and `import_realizes` over the generated `commit_module_artifact` and `import_module_artifact` bodies. All seven checkpoint-drawing calls take `hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val` alongside `SimpleReplies` and `BodyRun`, matching `PureSim.checkpoint_simP`: the four that expose an open checkpoint (`checkpoint_repM_sim`, `begin_module_artifact_sim`, `import_open_module_artifact_sim`, and `import_open_replay_err_rollback_sim` after its successful open) conclude `FreshDraw rs.draws iid` and `rs'.draws` membership (plus `publication.owner.val < module.owner.val` on paired opens), while `import_realizes`, `import_module_artifact_sim`, and `dag_step_import` close both temporary marks before returning and expose no owner in their conclusions. Open proof obligations for proving and consuming these lemmas: (1) `FlushP`'s `flush_with_order_simP` and `query_simP` take the hypotheses `Rep` and `RepM` both supply and an explicit `σ.handles = []` premise ([stateful-layer-rep.md](stateful-layer-rep.md) §4, "The shared rows"), whereas an M6 call has arbitrary initial `rs.handles`. `poolHandleFrame` (`FlushP`) bridges them at `pureSessionProgram.closures`: for a `HandlesBalanced` body it gives `SimpleReplies pureSessionProgram.closures o {rs with handles := []} used {rs' with handles := []}` and `rs'.handles.Perm rs.handles`. The flush and query wrappers apply it with `flush_balanced` and `query_balanced`; `checkpoint_balanced` and `commit_checkpoint_balanced` are proved for their generated bodies beside them (`Host/SessionPoolHandles.lean`), and the balance lemmas of the artifact bodies are open; (2) for an embedded call, split `BodyRun` and `SimpleReplies` from the enclosing execution over the consumed segment (and for `import_open_replay_err_rollback_sim`, which reads `BodyRun` only for `open_module_artifact` while keeping `replay` and `rollback_module_artifact` as source calls, derive the stated source result and post-input from each corresponding body run, using `.recovers` where exact agreement on every consumed reply is proved; where legal replies diverge, prove the needed rollback frame directly from the body run), keeping the existing M6 step and `RepM`/`RepMFailed` conclusions; and (3) at the DAG boundary (`dag_step_import`), supply `BodyRun` and `SimpleReplies` from the same enclosing activation, input, result, consumed prefix, and reply state.

#### Source lemmas for the writer, receiver and snapshot proofs

| Step | Source call and reusable result | Obligation at the model boundary |
|---|---|---|
| W, section bytes | Apply `encode_assembly` to the successful artifact encode. Supply the text, quotient-payload and directory guards to `SectionAssembly.decoded`. It returns one `SectionRecords` with the exact `decodeSection` equation, manifest dependencies, table sources, directory addresses and ordered payload sources. The proofs descend through the manifest, table, directory, term and payload writers. | Prove `decodeASection records = some σ` using self-slot name, level and term references. Resolve each declaration operand against its actual local or sparse import row. Use the pre-publication row denotations to prove the row, block, freshness and recursor-parent clauses of `SectionOf`. The two decoder equations compose by the definition of `Encodes`. |
| R, section bytes | Use `read_tables_decoded`, `directory_placement`, `resolve_fields`, and the ordered term and payload reads at their actual reader cursors. The manifest, structural table, directory, term and block loops each hand the unread suffix to the next loop. Determinism identifies the records with those decoded by W. | Instantiate the records with the receiver's handles. Use the mapped declaration lookup in both directions, preserve the other tables and views across each loop, and record each fresh declaration's address and denotation. Recursor rules use the decoded right-hand-side term and constructor reference. |
| R and V, installing rows | Use `single_block_calls` at a singleton group, `block_publication_calls` for the publication steps and the unchanged reader cursor, and the per-call view and input frames. Induct on the concrete registration sequence in `OwnerRegistrations.journal`, using `owner_journal_insert` at each write. Use the begin, commit and rollback lemmas at the surrounding checkpoint operations. Close a successful writer's inner checkpoint with the row and registry frames at the actual close. | Derive the frame for the concrete reply taken at each host operation. Carry the saved mask, outer publication mark and old/new row alternatives through `OpenImportInv` for both session and root importers. The scoped spelling and closure lemmas apply where all required declarations have owners. A failed replay uses its own rollback argument above. |
| I, bootstrap image | Prove the registry layout and use `encode_bootstrap_registry_of_parts`. Instantiate `fresh_writer_decodes_of_sections` or `extending_writer_decodes_of_sections` at the emitted registry bytes and the actual base-image reply. The fresh proof assembles the individual sections; both branch assemblies export `WriterSectionsAgree` (eight section counts — the six term arenas plus `LEVELS` and `NAMES` — per-slot reads for the six term arenas, and exact `BOOTSTRAP` bytes; `WriterRowsWith` supplies the decoded `LEVELS` and `NAMES` rows). The extending proof needs the earlier image's base and table invariants for the copied prefix and the locally written suffix. | Use `StorageBase` for the base lookups. For a declaration map with `flat = none`, `writerInputOK_of_rows` supplies the writer's input condition from `EnvRows`. For a base with no flat backing, `provAt_of_none` supplies its provenance condition. Supply `repM_writer_inputs`, `repM_bootstrap_views`, the file-sink law and the accepted loader's directory checks (`dirChecks_of_loadDirectory`). Combine the two branch results with the registry decode for `WriteBootstrapDecodes` (carrying `decodeProjection`, `DerivedAgree`, `EncoderTablesOK`, `WriterRowsWith`, `WriterSectionsAgree`, and `BootstrapRegistryOf`) and apply `bootstrap_encode_sim_of_decodes` to obtain `ImageEncodesInput`. |

For local wire and placement facts, use the hypotheses supplied by the actual writer or receiver call. The DAG induction in §4.2 supplies the producing run for an imported section. It also supplies the earlier certified image for an extending snapshot. This keeps the physical reader and writer facts usable without an assumption about externally supplied artifacts.


---

## 6. Three properties the design has by construction

| Property | How it holds |
|---|---|
| References to the name, level and term tables resolve within the writer’s section. | The writer returns a `SELF_SLOT` row for each of those tables. Use `encoder_tables_self_only` and `encoder_terms_self_only` for their byte encodings. A declaration reference inside a term may point to a dependency. The writer and receiver interpret it through the section’s declaration and import tables (§5.2). |
| An import or snapshot load can use the producer’s invariant. | `DagWiring.importMatch` and `snapshotMatch` identify the successful producer event, and `DagWiring.acyclic` gives it strictly smaller rank. The induction hypothesis supplies its certificate, including `KM.Inv`, even when the producer belongs to the same run (§4.2). |
| Replayed declaration rows receive fresh, distinct names. | The reader rejects names already installed or repeated in the directory. `Realized` gives freshness and injectivity on the section’s row indices. With the writer’s `SectionOf` and both states’ certified artifacts, `deps_correspond` gives a partial bijection between row names. `import_renaming_exists` extends the correspondence to a single injective renaming (§4.2). |

---

## 7. Where the module and snapshot work lives in Lean

Paths are under `kernel/verification/refinement/`.

| Part | Lean | Section |
|---|---|---|
| The model `KM`, its steps and its invariant | `theory/Model/Module/{Syntax, Step}.lean` | 2.1, 2.3 |
| Cones, renaming and the host-parametric checks (M1, M2, M3) | `theory/Model/Module/{Cone, Rename}.lean` | 2.4 |
| Abstract sections: `ASection`, `decodeASection`, `Encodes`, `SectionOf`, `Realized` | `theory/Model/Module/Section.lean`; the wire decoder `decodeSection` is in `src/LeapRefinement/EndStatement/ModuleWire.lean` | 3.1 |
| Lemma D and the soundness of an import | `theory/Model/Module/{Corresp, ImportSound, Dag}.lean` | 4.2 |
| Source lemmas of the artifact writer and reader | `layered/Layered/Check/Module*.lean` | 3.2, and the source-lemma table of 5.2 |
| Source lemmas of the image writer and loader | `layered/Layered/Check/Writer*.lean`, `src/LeapRefinement/Image/` | 3.3, and the source-lemma table of 5.2 |
| Simulation of views, module calls, snapshots, `freeze` and `thaw` | `layered/Layered/Stateful/{Module, ModuleImport}.lean` | 5 |
| The multi-process theorem | `layered/Layered/Stateful/{DagTypes, DagSim, DagHost}.lean`, `layered/Layered/Host/PureM6.lean` | 4 |

The fine-grained extraction contains the page-cache bodies. The simple host represents calls to seven of them as reply sites in `src/LeapRefinement/Statement/PureHost.lean`. `pagesNew` fixes the image, length and cache layout. A legal `pagesGet` reply agrees with the successful source decode at the requested index. `pagesTrim`, `pagesShare` and `pagesRenewed` preserve the corresponding `SamePages` relation. `pagesBytes` and `pagesIsShared` permit any result of their respective types.

The module model for this route is in `theory/Model/Module/`. Its end-theorem files also reach `ModuleTheory.HeadTransport` through `layered/Layered/Check/SigsEmbSyntax.lean`. This is their only import from `theory/ModuleTheory/` in the transitive closure. The closure contains no module from `theory/ImageTheory/`.

---

## 8. Steps

| Step | Scope |
|---|---|
| **M6a. The model and the tree-level theory** | `KM`, `MaskedDef`, the steps, `KM.Inv`, `effectiveRows_safe_eq`, M1 (`cone_in_closure`), M2 (`checks_rename`), M3 (`rowsOf_rename`, per declaration kind, `BlockLayout` included), `ASection`, `Encodes`, `SectionOf`, `Realized`, Lemma D (`deps_correspond`). |
| **M6b. Artifact and snapshot codecs** | The artifact writer W and reader R. The flat image: its sections and record decoders, the fresh branch and the branch that extends a shared base image, the bootstrap registry, the packed storage (`OwnerMap`, the mapped artifact rows, the dense index and hash slots), and the staged file. |
| **M6c. Simulation of views, module calls and snapshots** | `RepViews`, `RepPacked`, `RepFrozen`; the calls of milestones 3 and 4 with an active view and a packed store; the naming and root calls; the artifact calls; the snapshot calls, `freeze` and `thaw`. |
| **M6d. The multi-process assembly** | `Model.DagSite`, `DagWiring`, `HasBlake3CollisionM6`, `ReadableDag`, `acceptedDag`, `DepClosedM6`, `InventoryModeledM6`, `CertReg`, the readability of the family's handles, `dag_trace_sim`, `kernel_sound_dag`. |

For M6d, layer (A) carries the §4.2 induction over the per-process simple runs in `SimpleSystem.RunsOf`. Layer (B) must supply those runs from the concurrent executions, including the publication facts for the snapshot writes on which a load relies; the replies at `arcStrongCount` and `arcPtrEqImage` come from the per-return rows of the fine host's reference-count group (`Arc::strong_count`: `1 ≤ reply`; `Arc::ptr_eq`: `reply = true → a = b`), which (B) obtains from `WellBehavedHost`. The end statement follows by composition.

### 8.1 Page reads of a created cache (layer (B))

In `pureM6Program` a page cache is created, by `Pages.new` at a load and by `renewed` and `share` at a freeze or a thaw, so the exclusion that closes page reads in a session run ([stateful-layer-plan.md](stateful-layer-plan.md) §4.1 item 3) does not apply, and `ReplyOK.pagesGet` has to be proved: the reply of a returning fine `Pages::get` is the decoded record of the argument's image at the index. The fine `get` reads two `OnceLock::get_or_init` cells, the super block and the page slot. A reply is the cell's value, stored by the initializer of the call that initialized it; `trim` parks page values under the residents mutex, and `decode_page` may return a parked one. So the rule holds when the cells a read uses hold the decoding of the page the read means. That has two parts.

*Cell contents.* `CacheCellsOK`, a predicate on a cache value in a host state. Each super cell exists, and an initialized one has the sub-cells `Cache::new`'s count gives, all existing. An initialized page cell of block `u`, slot `v` holds values `vals` with `vals.length ≤ min 64 (len − 64·page)` for `page = 64·u + v`, each the successful source decode at its image index. The length is bounded and not exact: the generated `decode_page` computes its end with a wrapping add, so the last page below the word limit decodes to an empty list. The parked entries of the residents hold the same for their page while the mutex is free and unpoisoned; an unwinding release poisons it and need not store a correct map, and a poisoned lock returns no parked hit. Each cell carries an origin fixed at its allocation: the allocating cache, the cell's role and its index. `share` keeps the origin; `renewed` allocates a fresh cache over the same image and length. The predicate is stated over the prefixes of a run, for the caches issued up to that position, and is preserved by the initializers, by `get_mut` with its write-back and by `take`.

*Ownership of the argument.* At each reached page operation the `Pages` value's cells have that value's own cache as origin. A Lean `Pages` value could carry any cell identifiers, and a `get` or a `trim` on a value that shares cells with another cache writes into that cache's cells, so ownership is needed at every page operation and not only at reads. It is a fact about how values flow through the program: every `Pages` in a live input, in a frame, in a worker's or a catch's argument, or in a writeback not yet committed is one a constructor returned.

Open: the proof of ownership. Two candidates are to be sized: a relation over the types that hold a `Flat`, emitted by the generator with one preservation lemma per function; or a certificate that outside the page-cache functions the generated code neither builds nor takes apart a `Pages` or a `Cache`, composed over moves, containers and closure captures. Two routes are excluded. A host row that fixes what a page cell holds would assume the kernel's own cache coherence. A set of issued caches on the simple host, with `pagesGet` promising the decoded record only for an issued argument, does not remove the obligation: an operation on a value that is not issued can still write into an issued cache's cells.

M6a uses the model from milestones 1a to 1c and the wire decoder named in §7. M6b to M6d rest on the pinned extraction and on milestones 2 to 5. The state of each step is in [stateful-layer-plan.md](stateful-layer-plan.md) §4, row 6.
