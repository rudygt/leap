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
   Because universal collision-freeness is false by pigeonhole, it is never asserted as an axiom or Lean hypothesis. Instead, `kernel_sound_dag` (§4.1) is stated unconditionally in **disjunctive form**: for every wired family `F` of runs, *either* `F` contains an explicit BLAKE3 collision between two distinct sections it wrote (`HasBlake3Collision F`), *or* every run satisfies all four clauses of `kernel_sound` plus `EnvExtends`. The trusted base ([stateful-layer-premises.md](stateful-layer-premises.md) §0) records the cryptographic expectation once ("nobody exhibits a BLAKE3 collision among the sections leap writes"), alongside determinism of `blake3::hash` (`artifact/io.rs:17-19`) and the OS file/mapping stability law for bootstrap snapshots.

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
| Quotient family uniqueness across loaded image | **Reader (`check_quotient_members`)** | `snapshot.rs:129-131`, `views.rs:968-999` |
| `hints.packed` hash-cons lookup soundness | **Consumer check (`matches_hint` checks full node equality)** | `scope_backend.rs:1966-1971` ([stateful-layer-premises.md](stateful-layer-premises.md) F3) |
| `freeze`/`thaw`: quiescent preflight, `native::record` `HolderOK` & `native_authorized_phys_frame`, `renew_pages` read invariance, independent `Input` sharing sealed bases/views | **Simulation lemmas F (`freeze_sim`, `thaw_sim`)** | `snapshot/thaw.rs:39-148` |

---

## 4. Multi-process DAG companion theorem (`kernel_sound_dag`, §1.6)

**Relation to `kernel_sound` (§1.4):** `kernel_sound` stays on the 17-call session alphabet (single-run, no modules or snapshots). Every module, view, snapshot, and `freeze`/`thaw` call is covered by `kernel_sound_dag` below (including a single-run family `[tr]`).

### 4.1 Extended calls, transcript predicates, and statement (unconditional disjunctive form)

`CallM6` is `Call` (`EndStatement/Calls.lean:98-120`) and the 12 calls of §1 that `Call` lacks. The six view calls of §1 are already session calls: `inspect` with `visibleConstant`, `declared`, `repeated`, `viewGeneration`, and `viewOp` with `declarationName`, `displayName` (`Calls.lean:46-57, 84-86, 113-114`). Under the `Staged` OS file-I/O host external (`snapshot.rs:62-91`), the return of `writeBootstrap` records the exact byte sequence written to `BufWriter<File>` (seekable, since `flat/writer.rs:20, 79-82` seeks back to 0 to patch the header) before `Staged::rename` publishes it to `path`. A module checkpoint and a frozen base are named by identifiers the run assigns, as `TokenId` names a checkpoint: `ModuleCheckpoint` has private fields and only `begin_module_artifact` makes one (`artifact/mod.rs:52-56`), and only `freeze` makes a `Frozen`. `freeze` takes its input by value: an `Ok` consumes that input, and a refused one returns it under the same `InputId` (`snapshot/thaw.rs:39-68`; note `freeze_within` calls `native::record(&mut input.t, ...)` at `:62` before the `seal_shared`/`frozen_map`/`freeze_tables` refusals at `:63-68`, so a refused input's term arena may have grown, with no rollback). `InventoryModeledM6 b` asserts that every `leap-kernel` entry point invoked by either consumer of build `b` belongs to `CallM6`, `snapshot::path` excepted (`Input::count` is `#[cfg(test)]`-only in `elab/src/`; `snapshotCreate` and `snapshotLoadMapped` are absent from `AbiEntry`).

**What each new call runs (the rows `RunsM6` adds to `Runs`).** The Rust function of each call is in the table of §1. On `HostStateM6` (live inputs, session checkpoints, module checkpoints, frozen bases, and thread limits; ownership of both session and module checkpoints is read directly from `Input.transaction : Option U64` and `Checkpoint.owner : U64`, `Types.lean:1100, 3413`, dropping the old erased-`Arc` shadow stack `activeOwnerIds`/`tokenOwnerIds`):
- `newRoot`, `thaw` and an `Ok` `loadBootstrapMapped{,Root}` add an input under a fresh `InputId`; a refused load adds none.
- `nameNativeModule`, `enterRootView`, `beginModuleArtifact`, `importModuleArtifact` run on their input by `&mut`; `writeBootstrap` by `&`, so it leaves the input as it was (`snapshot.rs:102-114`).
- `beginModuleArtifact` returning `Ok` gives the caller a module checkpoint under a fresh `ModuleTokenId`. `commitModuleArtifact` and `rollbackModuleArtifact` take it by value (`artifact/io.rs:23-31`, `artifact/mod.rs:243`), so the caller has it no more whatever they return.
- `freeze` takes its input by value: `Ok` removes the input and gives a frozen base under a fresh `FrozenId`; `Err` hands the input back under the same `InputId` (possibly with terms grown by `native::record`, `snapshot/thaw.rs:39-68`). A frozen base is shared (`Arc`) and never consumed; `thaw` borrows it.
- The file external: `writeBootstrap` returning `Ok` records the bytes it wrote through `Staged` (`ByteBuf`, with `Write + Seek`) and renamed into place; a load is given the bytes of its immutable `Backing` mapping as an argument. Which write a load's bytes come from is the family's wiring (`DagWiring.snapshotMatch`), not part of a run; file-write fidelity and mapped-file stability within a run sit in the trusted base ([stateful-layer-premises.md](stateful-layer-premises.md) §0).

**Committed `whole`-mode extraction status (`origin/kernel-metatheory` `ba76bc9a31`, `refinement/generated/Kernel/`, stamped at `f7b82d7bdb`; *measured*):** 9 of the 12 functions are already extracted `def`s in `Kernel/Funs.lean` (`parse.Input.new_root:109246`, `parse.views.Input.name_native_module:108215`, `parse.views.Input.enter_root_view:108316`, `parse.artifact.Input.begin_module_artifact:97872`, `parse.artifact.io.Input.commit_module_artifact:96196`, `parse.artifact.Input.rollback_module_artifact:96035`, `parse.artifact.io.Input.import_module_artifact:97782`, `snapshot.thaw.freeze:117536`, `snapshot.thaw.thaw:117574`), along with `snapshot.encode.encode:116635` (polymorphic in `{W} (Write W) (Seek W)`), `snapshot.thaw.from_image:117770`, `parse.views.Input.check_quotient_members:108567`, and `parse.Input.into_root:109240`. The 3 snapshot entry points are opaque `axiom`s in `Kernel/FunsExternal.lean` at the `f7b82d7bdb` pin (`snapshot.write_bootstrap:1214`, `snapshot.load_bootstrap_mapped:1220`, `snapshot.load_bootstrap_mapped_root:1227`), because `translate.sh` in `whole` mode leaves out `parse::artifact::io::bootstrap` and `parse::views::bootstrap` and keeps `write_bootstrap`, `load_bootstrap_mapped`, `load_bootstrap_mapped_root`, `section_hash`, `flat::Image::load`, and `storage::{packed,producer,page_cache}` opaque (`kernel/verification/aeneas/translate.sh:54, 89, 97-99, 111-114, 173-174`; `run3` mode leaves out all of `parse::artifact::io` and keeps all of `snapshot` opaque, `:50, 125`, and `aeneas/lean/Kernel/Funs.lean` has none of the 12). Note that `load_bootstrap_mapped{,_root}` (`snapshot.rs:118-145`) perform zero OS file I/O (only reading `Backing::as_ref`), so once the single re-pin extraction un-excludes `io::bootstrap`/`views::bootstrap` and extracts `flat::Image::load` and `storage::{packed,producer,page_cache}`, both loads become transparent `def`s in `Funs.lean`, while `write_bootstrap` runs the extracted `encode_bootstrap_registry` + `snapshot.encode.encode` on `ByteBuf`.

```lean
namespace Leap.Statement

/-- A module as leap passes it (`artifact/mod.rs:29-37`). -/
structure ModuleArg where
  index : U32
  name : String
  toolchain : Digest
  imports : List (U32 × Digest)
  partialAxioms : List (U32 × U32)

abbrev ModuleTokenId := Nat
abbrev FrozenId := Nat

inductive CallM6 where
  | session (c : Call)
  | newRoot (threads : NonZeroUsize)
  | nameNativeModule (iid : InputId) (index : U32) (name : String)
  | enterRootView (iid : InputId) (index : U32) (name : String)
      (imports : List U32) (partialAxioms : List (U32 × U32))
  | beginModuleArtifact (iid : InputId) (M : ModuleArg)
  | commitModuleArtifact (iid : InputId) (cp : ModuleTokenId) (M : ModuleArg) (prov : Model.Provenance)
  | rollbackModuleArtifact (iid : InputId) (cp : ModuleTokenId)
  | importModuleArtifact (iid : InputId) (M : ModuleArg) (bytes : List UInt8) (hash : Digest)
  | writeBootstrap (iid : InputId) (path : String) (secs : List (U32 × Digest)) (tc : Digest)
  | loadBootstrapMapped (bytes : List UInt8) (secs : List (U32 × Digest)) (tc : Digest)
      (threads : NonZeroUsize)
  | loadBootstrapMappedRoot (bytes : List UInt8) (secs : List (U32 × Digest)) (tc : Digest)
      (threads : NonZeroUsize)
  | freeze (iid : InputId)
  | thaw (fid : FrozenId) (threads : NonZeroUsize)

abbrev CallReturnM6 : CallM6 → Type
  | .session c => CallReturn c
  | .newRoot _ => InputId
  | .nameNativeModule .. => core.result.Result Unit KernelError
  | .enterRootView .. => core.result.Result Unit KernelError
  | .beginModuleArtifact .. => core.result.Result ModuleTokenId KernelError
  | .commitModuleArtifact .. => core.result.Result (List UInt8 × Digest) KernelError
  | .rollbackModuleArtifact .. => core.result.Result Unit KernelError
  | .importModuleArtifact .. => core.result.Result Model.Provenance KernelError
  | .writeBootstrap .. => core.result.Result (List UInt8) IoError
  | .loadBootstrapMapped .. => core.result.Result InputId IoError
  | .loadBootstrapMappedRoot .. => core.result.Result InputId IoError
  | .freeze _ => core.result.Result FrozenId IoError
  | .thaw .. => InputId

structure EventM6 where
  call : CallM6
  ret : CallReturnM6 call

abbrev TranscriptM6 := List EventM6

/-! ### `RunsM6` (host state, file external, 12 step rows, concurrency) and `InventoryModeledM6` -/

abbrev IoError := core.io.error.Error
abbrev Backing :=
  alloc.sync.Arc (Dyn (fun _dyn => core.convert.AsRef _dyn (Slice U8)))

def abiByte (b : UInt8) : U8 := UScalar.ofNatCore b.toNat b.toBitVec.isLt
def abiSlice {α : Type} (xs : List α) (h : xs.length ≤ Usize.max) : Slice α := Slice.from xs h
def abiBytes (bs : List UInt8) (h : bs.length ≤ Usize.max) : Slice U8 :=
  abiSlice (bs.map abiByte) (by simpa using h)
def abiDigest (d : Digest) : Array U8 32#usize :=
  Array.from (d.toArray.toList.map abiByte) (by simp)
def digestAtReturn (d : Array U8 32#usize) : Digest :=
  ⟨(d.val.map fun b => UInt8.ofNat b.val).toArray, by simp⟩
def bytesAtReturn (v : alloc.vec.Vec U8) : List UInt8 :=
  v.val.map fun b => UInt8.ofNat b.val

def abiProvenance : Model.Provenance → Kernel.parse.artifact.manifest.Provenance
  | .source         => .Source
  | .standIn        => .StandIn
  | .stockBootstrap => .StockBootstrap

def provenanceAtReturn : Kernel.parse.artifact.manifest.Provenance → Model.Provenance
  | .Source         => .source
  | .StandIn        => .standIn
  | .StockBootstrap => .stockBootstrap

def abiSections (secs : List (U32 × Digest)) (h : secs.length ≤ Usize.max) :
    Slice (U32 × Array U8 32#usize) :=
  abiSlice (secs.map fun (i, d) => (i, abiDigest d)) (by simpa using h)

def ModuleArg.AtABI (arg : ModuleArg) (raw : Kernel.parse.artifact.Module) : Prop :=
  ∃ (hn : arg.name.toUTF8.size ≤ Usize.max)
    (hi : arg.imports.length ≤ Usize.max)
    (hm : arg.partialAxioms.length ≤ Usize.max),
    raw = {
      index          := arg.index
      «name»         := stringToStr arg.name hn
      toolchain      := abiDigest arg.toolchain
      imports        := abiSlice (arg.imports.map fun (i, d) => ⟨i, abiDigest d⟩) (by simpa using hi)
      partial_axioms := abiSlice arg.partialAxioms hm
    }

/-- The extraction's BLAKE3 digest (`FunsExternal.lean:1154`, wrapping `section_hash` at `:1156`).
    Every emitted section comes from `Vec U8`, whose length is `≤ Usize.max`. -/
noncomputable def blake3 (bytes : List UInt8) : Digest :=
  if h : bytes.length ≤ Usize.max then
    digestAtReturn (Kernel.parse.artifact.io.blake3Digest (abiBytes bytes h))
  else
    Vector.replicate 32 0

/-- Host state across normally returning M6 calls: live inputs, session checkpoints, module
    checkpoints, shared frozen bases, monotone fresh-ID counters, the process `CHECKPOINTS`
    counter (`nextOwner`, `parse/transaction.rs:8`), and thread limits. Ownership of both session
    and module checkpoints lives in the extracted `U64` data (`Input.transaction` and
    `Checkpoint.owner`, `Types.lean:1100, 3413`), with no shadow stack. -/
structure HostStateM6 where
  inputs         : InputId → Option Kernel.parse.Input
  nextInputId    : InputId
  tokens         : TokenId → Option Kernel.parse.transaction.Checkpoint
  nextTokenEvent : Nat
  modTokens      : ModuleTokenId → Option Kernel.parse.artifact.ModuleCheckpoint
  nextModToken   : ModuleTokenId
  frozens        : FrozenId → Option (alloc.sync.Arc Kernel.snapshot.thaw.Frozen)
  nextFrozenId   : FrozenId
  nextOwner      : U64
  limits         : ThreadLimits

def HostStateM6.empty : HostStateM6 where
  inputs         := fun _ => none
  nextInputId    := 0
  tokens         := fun _ => none
  nextTokenEvent := 0
  modTokens      := fun _ => none
  nextModToken   := 0
  frozens        := fun _ => none
  nextFrozenId   := 0
  nextOwner      := 0#u64
  limits         := { maxRecDepth := none, cancel := false }

/-- Caller-owned handle drops and thread-limit changes between calls. -/
structure HostObsM6 where
  droppedInputs    : List InputId
  droppedTokens    : List TokenId
  droppedModTokens : List ModuleTokenId
  droppedFrozens   : List FrozenId
  limitsBefore     : ThreadLimits

def HostObsM6.apply (obs : HostObsM6) (st : HostStateM6) : HostStateM6 where
  inputs         := fun i => if i ∈ obs.droppedInputs then none else st.inputs i
  nextInputId    := st.nextInputId
  tokens         := fun t => if t ∈ obs.droppedTokens then none else st.tokens t
  nextTokenEvent := st.nextTokenEvent
  modTokens      := fun m => if m ∈ obs.droppedModTokens then none else st.modTokens m
  nextModToken   := st.nextModToken
  frozens        := fun f => if f ∈ obs.droppedFrozens then none else st.frozens f
  nextFrozenId   := st.nextFrozenId
  nextOwner      := st.nextOwner
  limits         := obs.limitsBefore

def setFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

def HostStateM6.allocInput (st : HostStateM6) (inp : Kernel.parse.Input) : HostStateM6 :=
  { st with inputs := setFn st.inputs st.nextInputId (some inp), nextInputId := st.nextInputId + 1 }

def HostStateM6.updateInput (st : HostStateM6) (iid : InputId) (inp : Kernel.parse.Input) : HostStateM6 :=
  { st with inputs := setFn st.inputs iid (some inp) }

def HostStateM6.dropInput (st : HostStateM6) (iid : InputId) : HostStateM6 :=
  { st with inputs := setFn st.inputs iid none }

def HostStateM6.allocToken (st : HostStateM6) (cp : Kernel.parse.transaction.Checkpoint) : HostStateM6 :=
  { st with
    tokens         := setFn st.tokens (st.nextTokenEvent, 0) (some cp)
    nextTokenEvent := st.nextTokenEvent + 1 }

def HostStateM6.dropToken (st : HostStateM6) (tid : TokenId) : HostStateM6 :=
  { st with tokens := setFn st.tokens tid none }

def HostStateM6.allocModToken (st : HostStateM6) (cp : Kernel.parse.artifact.ModuleCheckpoint) : HostStateM6 :=
  { st with modTokens := setFn st.modTokens st.nextModToken (some cp), nextModToken := st.nextModToken + 1 }

def HostStateM6.dropModToken (st : HostStateM6) (cp : ModuleTokenId) : HostStateM6 :=
  { st with modTokens := setFn st.modTokens cp none }

def HostStateM6.allocFrozen (st : HostStateM6) (fr : alloc.sync.Arc Kernel.snapshot.thaw.Frozen) : HostStateM6 :=
  { st with frozens := setFn st.frozens st.nextFrozenId (some fr), nextFrozenId := st.nextFrozenId + 1 }

/-- One atomic draw from `CHECKPOINTS` (`parse/transaction.rs:8-14`, `host-interface.md:199`):
    returns `none` at `U64.max`, otherwise `some (c + 1)` and advances the counter. -/
def DrawOwner (c : U64) (ans : Option U64) (c' : U64) : Prop :=
  if c.val = U64.max then ans = none ∧ c' = c
  else
    let next : U64 := ⟨BitVec.ofNat 64 (c.val + 1)⟩
    ans = some next ∧ c' = next

/-- Seekable in-memory byte buffer modeling `BufWriter<File>` on a fresh `Staged` temp file
    (`snapshot.rs:49-91`, `flat/writer.rs:20, 79-82`) when all write/seek/flush/rename calls succeed. -/
structure ByteBuf where
  bytes : List UInt8
  pos   : Nat

def ByteBuf.empty : ByteBuf := ⟨[], 0⟩

/-- Write `src` at `buf.pos`, zero-extending if `buf.pos > buf.bytes.length`, overwriting any
    bytes in `[buf.pos, buf.pos + src.length)`, and advancing `pos` by `src.length`. -/
def ByteBuf.writeBytes (buf : ByteBuf) (src : List UInt8) : ByteBuf :=
  let padded := buf.bytes ++ List.replicate (buf.pos - buf.bytes.length) 0
  let out    := padded.take buf.pos ++ src ++ padded.drop (buf.pos + src.length)
  ⟨out, buf.pos + src.length⟩

/-- `core::io::Write` on `ByteBuf` (`Types.lean:87-92`), parameterized by an `IoError` for
    position overflow (never hit on the `.Ok` path of `WriteBootstrapBytes`). -/
def ByteBuf.writeInst (ioErr : IoError) : Kernel.core.io.write.Write ByteBuf where
  write buf sl :=
    let src := sl.val.map fun b => UInt8.ofNat b.val
    if h : buf.pos + src.length ≤ U64.max ∧ src.length ≤ Usize.max then
      .ok (.Ok ⟨BitVec.ofNat System.Platform.numBits src.length⟩, buf.writeBytes src)
    else
      .ok (.Err ioErr, buf)
  flush buf := .ok (.Ok (), buf)
  write_all buf sl :=
    let src := sl.val.map fun b => UInt8.ofNat b.val
    if buf.pos + src.length ≤ U64.max then
      .ok (.Ok (), buf.writeBytes src)
    else
      .ok (.Err ioErr, buf)

/-- `core::io::Seek` on `ByteBuf` (`Types.lean:66-80`): supports `Start`, `End`, `Current`,
    and `stream_position`. -/
def ByteBuf.seekInst (ioErr : IoError) : Kernel.core.io.seek.Seek ByteBuf where
  seek buf fromPos :=
    let target : Int := match fromPos with
      | .Start n   => (n.val : Int)
      | .Current d => (buf.pos : Int) + d.val
      | .End d     => (buf.bytes.length : Int) + d.val
    if 0 ≤ target ∧ target ≤ (U64.max : Int) then
      let p := target.toNat
      .ok (.Ok ⟨BitVec.ofNat 64 p⟩, { buf with pos := p })
    else
      .ok (.Err ioErr, buf)
  stream_position buf :=
    if buf.pos ≤ U64.max then
      .ok (.Ok ⟨BitVec.ofNat 64 buf.pos⟩, buf)
    else
      .ok (.Err ioErr, buf)

/-- `backing` exposes the byte slice `bytes` via its `AsRef<[u8]>` trait object
    (`Dyn.inst`/`Dyn.value`, `Aeneas/Std/Primitives.lean:494-500`, `Core/Convert.lean:28-29`).
    No Lean `axiom` is needed; stability of the mapping is simply that `as_ref` is a pure function. -/
def BackingBytes (backing : Backing) (bytes : List UInt8) : Prop :=
  let d := alloc.sync.Arc.deref backing
  ∃ s : Slice U8, d.inst.as_ref d.value = .ok s ∧
    s.val.map (fun b => UInt8.ofNat b.val) = bytes

/-- What an `Ok bytes` return of `snapshot::write_bootstrap` produces (`snapshot.rs:49-58, 102-114`),
    with `parse::artifact::io::bootstrap::encode_bootstrap_registry` extracted in the single re-pin. -/
def WriteBootstrapBytes (inp : Kernel.parse.Input) (secs : List (U32 × Digest))
    (tc : Digest) (bytes : List UInt8) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max) (reg : alloc.vec.Vec U8) (hreg : reg.val.length ≤ Usize.max)
    (ioErr : IoError) (buf : ByteBuf),
    Kernel.parse.Input.ensure_quiescent inp = .ok (.Ok ()) ∧
    Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry
      inp (abiSections secs hsecs) (abiDigest tc) = .ok (.Ok reg) ∧
    Kernel.snapshot.encode.encode (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      inp (Slice.from reg.val hreg) (0#u64, 0#u64) ByteBuf.empty = .ok (.Ok buf) ∧
    bytes = buf.bytes

/-- What `snapshot::load_bootstrap_mapped{,_root}` runs (`snapshot.rs:118-145`): zero OS file I/O;
    transparent in `Funs.lean` in the single re-pin extraction (with `io::bootstrap`/`views::bootstrap`,
    `flat::Image::load`, and `storage::{packed,producer,page_cache}` extracted). -/
def LoadBootstrapStep (isRoot : Bool) (backing : Backing) (secs : List (U32 × Digest))
    (tc : Digest) (threads : NonZeroUsize)
    (res : core.result.Result Kernel.parse.Input IoError) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max),
    (if isRoot then Kernel.snapshot.load_bootstrap_mapped_root
     else Kernel.snapshot.load_bootstrap_mapped)
      backing (abiSections secs hsecs) (abiDigest tc) threads = .ok res

structure CallEventM6 where
  call    : CallM6
  pre     : HostStateM6
  ret     : CallReturnM6 call
  post    : HostStateM6
  hostObs : HostObsM6

/-- The 17 session calls on `HostStateM6`. The 14 non-checkpoint rows (`StepSessionNonCpM6`) are
    `EndStatement/Calls.lean:407-448, 511-545` without `MapDeltaMatches`, preserving `modTokens`,
    `nextModToken`, `frozens`, `nextFrozenId`, and `nextOwner`. The 3 checkpoint rows below drop
    the old shadow stack and read ownership directly from `Input.transaction` and `Checkpoint.owner`,
    with `checkpoint` written in draw-explicit form (`Funs.lean:97335-97401`, `host-interface.md`
    "Recorded calls": `checkpointCore`) rather than calling the opaque `next_checkpoint` axiom. -/
def StepSessionM6 (c : Call) (pre : HostStateM6) (ret : CallReturn c) (post : HostStateM6) : Prop :=
  match c, ret with
  | .checkpoint iid, ret =>
      ∃ inp inp1 flushRet,
        pre.inputs iid = some inp ∧
        Kernel.parse.Input.flush inp = .ok (flushRet, inp1) ∧
        match flushRet with
        | .Err e =>
            ret = .Err e ∧ post = pre.updateInput iid inp1
        | .Ok () =>
            ∃ drawAns nextOwner' inp' rawRet,
              DrawOwner pre.nextOwner drawAns nextOwner' ∧
              Kernel.parse.transaction.Input.checkpoint_after_flush inp1 drawAns = .ok (rawRet, inp') ∧
              match rawRet with
              | .Ok cp =>
                  ret = .Ok (pre.nextTokenEvent, 0) ∧
                  post = { (pre.updateInput iid inp').allocToken cp with nextOwner := nextOwner' }
              | .Err e =>
                  ret = .Err e ∧
                  post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | .commitCp iid tid, ret =>
      -- `commit_checkpoint` borrows `&Checkpoint`: `tid` stays in `tokens`.
      -- Ownership (`inp.transaction = some cp.owner`) is checked inside `commit_checkpoint` (`Funs.lean:95927`).
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        Kernel.parse.transaction.Input.commit_checkpoint inp cp = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | .rollbackCp iid tid, ret =>
      -- `rollback` takes `Checkpoint` by value: `tid` is removed from `tokens` on both `Ok` and `Err`.
      -- Ownership (`inp.transaction = some cp.owner`) is checked inside `rollback` (`Funs.lean:94706`).
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        Kernel.parse.transaction.Input.rollback inp cp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropToken tid
  | c, ret => StepSessionNonCpM6 c pre ret post

/-- One normally returning M6 step.

    **Recorded-site reading (important for `CHECKPOINTS` draws):** equations on extracted functions
    in `StepSessionM6` and `StepGraphM6` are read in [host-interface.md](host-interface.md)'s
    recorded-reply sense (`CoreGraph`), where every recorded host site (`CHECKPOINTS`/`next_checkpoint`
    draws, worker-pool deliveries, `Limits::declaring`, `CancelToken::poll`) is answered from the
    run's resource log rather than from the opaque axioms in `FunsExternal.lean`. In particular,
    `beginModuleArtifact` and `importModuleArtifact` both reach `open_module_artifact`
    (`artifact/mod.rs:222-223`, `Funs.lean:97405`), which performs up to two `DrawOwner` transitions
    on `nextOwner` (first for `publication`, then for `module`), advancing `pre.nextOwner` to
    `nextOwner'` via those draws; in a concurrent run, draws from overlapping `checkpoint`,
    `beginModuleArtifact`, and `importModuleArtifact` calls on distinct inputs interleave
    monotonically on `nextOwner`. -/
def StepGraphM6 (st : HostStateM6) (ev : CallEventM6) : Prop :=
  ev.pre = ev.hostObs.apply st ∧
  match ev with
  | ⟨.session c, pre, ret, post, _⟩ =>
      StepSessionM6 c pre ret post
  | ⟨.newRoot threads, pre, ret, post, _⟩ =>
      ∃ inp',
        Kernel.parse.Input.new_root threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'
  | ⟨.nameNativeModule iid idx name, pre, ret, post, _⟩ =>
      ∃ inp inp' (hn : name.toUTF8.size ≤ Usize.max),
        pre.inputs iid = some inp ∧
        Kernel.parse.views.Input.name_native_module inp idx (stringToStr name hn) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.enterRootView iid idx name imports mask, pre, ret, post, _⟩ =>
      ∃ inp inp' (hn : name.toUTF8.size ≤ Usize.max)
        (hi : imports.length ≤ Usize.max) (hm : mask.length ≤ Usize.max),
        pre.inputs iid = some inp ∧
        Kernel.parse.views.Input.enter_root_view inp idx (stringToStr name hn)
          (abiSlice imports hi) (abiSlice mask hm) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.beginModuleArtifact iid arg, pre, ret, post, _⟩ =>
      -- Runs in recorded-reply sense: the two `checkpoint` calls in `open_module_artifact`
      -- (`artifact/mod.rs:222-223`) consume 0, 1, or 2 `DrawOwner` steps, advancing `pre.nextOwner`
      -- to `nextOwner'`.
      ∃ inp inp' rawArg rawRet nextOwner',
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        Kernel.parse.artifact.Input.begin_module_artifact inp rawArg = .ok (rawRet, inp') ∧
        match rawRet with
        | .Ok rawCp =>
            ret = .Ok pre.nextModToken ∧
            -- the outer checkpoint is drawn first, the inner one second (`artifact/mod.rs:222-223`)
            pre.nextOwner.val < rawCp.publication.owner.val ∧
            rawCp.publication.owner.val < rawCp.module.owner.val ∧
            rawCp.module.owner.val ≤ nextOwner'.val ∧
            post = { (pre.updateInput iid inp').allocModToken rawCp with nextOwner := nextOwner' }
        | .Err e =>
            ret = .Err e ∧
            pre.nextOwner.val ≤ nextOwner'.val ∧
            post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | ⟨.commitModuleArtifact iid cp arg prov, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp rawArg rawRet,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        arg.AtABI rawArg ∧
        Kernel.parse.artifact.io.Input.commit_module_artifact
          inp rawCp rawArg (abiProvenance prov) = .ok (rawRet, inp') ∧
        -- `checkpoint` is taken by value: `cp` is gone on both `Ok` and `Err`.
        post = (pre.updateInput iid inp').dropModToken cp ∧
        match rawRet with
        | .Ok sec => ret = .Ok (bytesAtReturn sec.bytes, digestAtReturn sec.hash)
        | .Err e  => ret = .Err e
  | ⟨.rollbackModuleArtifact iid cp, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        Kernel.parse.artifact.Input.rollback_module_artifact inp rawCp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropModToken cp
  | ⟨.importModuleArtifact iid arg bytes hash, pre, ret, post, _⟩ =>
      -- Runs in recorded-reply sense: `open_module_artifact` (`artifact/mod.rs:222-223`) consumes
      -- 0, 1, or 2 `DrawOwner` steps, advancing `pre.nextOwner` to `nextOwner'`.
      ∃ inp inp' rawArg (hb : bytes.length ≤ Usize.max) rawRet nextOwner',
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        Kernel.parse.artifact.io.Input.import_module_artifact
          inp rawArg (abiBytes bytes hb) (abiDigest hash) = .ok (rawRet, inp') ∧
        pre.nextOwner.val ≤ nextOwner'.val ∧
        post = { pre.updateInput iid inp' with nextOwner := nextOwner' } ∧
        match rawRet with
        | .Ok p  => ret = .Ok (provenanceAtReturn p)
        | .Err e => ret = .Err e
  | ⟨.writeBootstrap iid _path secs tc, pre, ret, post, _⟩ =>
      ∃ inp,
        pre.inputs iid = some inp ∧
        post = pre ∧
        match ret with
        | .Ok bytes => WriteBootstrapBytes inp secs tc bytes
        | .Err _    => True
  | ⟨.loadBootstrapMapped bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ backing rawRet,
        BackingBytes backing bytes ∧
        LoadBootstrapStep false backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e   => ret = .Err e ∧ post = pre
  | ⟨.loadBootstrapMappedRoot bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ backing rawRet,
        BackingBytes backing bytes ∧
        LoadBootstrapStep true backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e   => ret = .Err e ∧ post = pre
  | ⟨.freeze iid, pre, ret, post, _⟩ =>
      ∃ inp rawRet,
        pre.inputs iid = some inp ∧
        Kernel.snapshot.thaw.freeze inp = .ok rawRet ∧
        match rawRet with
        | .Ok arcFr =>
            ret = .Ok pre.nextFrozenId ∧
            post = (pre.dropInput iid).allocFrozen arcFr
        | .Err (e, inp') =>
            ret = .Err e ∧
            post = pre.updateInput iid inp'
  | ⟨.thaw fid threads, pre, ret, post, _⟩ =>
      ∃ arcFr inp',
        pre.frozens fid = some arcFr ∧
        Kernel.snapshot.thaw.thaw arcFr threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'

def endStateM6 (p : List CallEventM6) : HostStateM6 :=
  match p.getLast? with
  | none    => HostStateM6.empty
  | some ev => ev.post

/-- Serial step-graph prefix pinned to build `b`. -/
inductive ExecPinnedM6 (b : BuildIdentity) : List CallEventM6 → Prop where
  | nil  : b.kernel = extractedImage → ExecPinnedM6 b []
  | snoc : ExecPinnedM6 b p → StepGraphM6 (endStateM6 p) ev → ExecPinnedM6 b (p ++ [ev])

/-- Rust aliasing discipline for concurrent overlapping spans (`host-interface.md:122-145`). -/
def receiverAccessM6 : CallM6 → ReceiverAccess
  | .session c => receiverAccess c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw .. => .none
  | .writeBootstrap iid .. => .shared iid
  | .nameNativeModule iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .freeze iid => .exclusive iid

/-- `tr` is the return-order projection of a concurrent host execution (`ExecToConcurrentM6`,
    extending [host-interface.md](host-interface.md) over `HostStateM6`, `StepGraphM6`,
    `receiverAccessM6`, and the `CHECKPOINTS` draw + `Staged`/`Backing` resource transitions) of
    build `b` pinned to `extractedImage`. Every serial `ExecPinnedM6 b p` embeds via `toConcurrent`. -/
def RunsM6 (b : BuildIdentity) (tr : TranscriptM6) : Prop :=
  b.kernel = extractedImage ∧
  ∃ log, ExecToConcurrentM6 b log ∧
    tr = log.returnedEvents.map fun ev => ⟨ev.call, ev.ret⟩

/-- The owners of the checkpoints the caller holds: a session token's, and a module token's
    outer and inner one. A token stays held after a `commitCp` (it is borrowed), so this is a
    superset of the open checkpoints' owners. -/
def heldOwners (st : HostStateM6) (o : U64) : Prop :=
  (∃ tid cp, st.tokens tid = some cp ∧ cp.owner = o) ∨
  (∃ m mcp, st.modTokens m = some mcp ∧ (mcp.publication.owner = o ∨ mcp.module.owner = o))

/-- Every owner a run hands out is a different draw: in the state after any prefix of a run, two
    held checkpoints have different owners, a module token's two differ, every held owner is at
    most `nextOwner`, and so is the innermost open owner of every input. It follows from the rows:
    `DrawOwner` strictly increases `nextOwner`, a session `checkpoint` takes the draw as its owner,
    and a begin's two owners lie strictly above the `nextOwner` before it. -/
theorem held_owners_distinct {b p} (hrun : ExecPinnedM6 b p) :
    let st := endStateM6 p
    (∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ → c₁.owner = c₂.owner → t₁ = t₂) ∧
    (∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
       (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
        c₁.publication.owner = c₂.module.owner) → m₁ = m₂) ∧
    (∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner) ∧
    (∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
       c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner) ∧
    (∀ o, heldOwners st o → o.val ≤ st.nextOwner.val) ∧
    (∀ iid inp o, st.inputs iid = some inp → inp.transaction = some o → o.val ≤ st.nextOwner.val)

/-- Corollary of `RunsM6`: `nextFrozenId` starts at `0`, only an `Ok` `freeze` allocates a
    `FrozenId`, and `thaw` requires `pre.frozens fid = some _`, so every `thaw` cites a unique
    earlier `Ok` `freeze` in the same run. -/
theorem thaw_in_run {b tr i fid threads iid'} (hrun : RunsM6 b tr)
    (hi : tr[i]? = some ⟨.thaw fid threads, iid'⟩) :
    ∃ j iidF, j < i ∧ tr[j]? = some ⟨.freeze iidF, .Ok fid⟩ ∧
      ∀ j' iidF', tr[j']? = some ⟨.freeze iidF', .Ok fid⟩ → j' = j ∧ iidF' = iidF

/-- The ABI entry a `CallM6` invokes (extends `Call.entry`, `EndStatement/Calls.lean:796-824`;
    `snapshotCreate` and `snapshotLoadMapped` are absent from `AbiEntry`). -/
def CallM6.entry : CallM6 → AbiEntry
  | .session c                     => c.entry
  | .newRoot _                     => .inputNewRoot
  | .nameNativeModule ..           => .nameNativeModule
  | .enterRootView ..              => .enterRootView
  | .beginModuleArtifact ..        => .beginModuleArtifact
  | .commitModuleArtifact ..       => .commitModuleArtifact
  | .rollbackModuleArtifact ..     => .rollbackModuleArtifact
  | .importModuleArtifact ..       => .importModuleArtifact
  | .writeBootstrap ..             => .snapshotWriteBootstrap
  | .loadBootstrapMapped ..        => .snapshotLoadBootstrapMapped
  | .loadBootstrapMappedRoot ..    => .snapshotLoadBootstrapMappedRoot
  | .freeze _                      => .snapshotFreeze
  | .thaw ..                       => .snapshotThaw

/-- Every `leap-kernel` entry point invoked by either consumer of build `b` (`elaborator` with its
    worker, or `cli`) is modeled by `CallM6`, except the stateless ABI-fingerprint helper
    `snapshot::path` (`snapshot.rs:41`, called at `elab/src/build/driver.rs:1534` and `elab/src/build/checkpoint.rs:838`). -/
def InventoryModeledM6 (b : BuildIdentity) : Prop :=
  ∀ e, e ∈ b.elaborator.inventory ∨ e ∈ b.cli.inventory →
    e = .snapshotPath ∨ ∃ c : CallM6, c.entry = e

def CallM6.targetInput : CallM6 → Option InputId
  | .session c => c.targetInput
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw .. => none
  | .nameNativeModule iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .writeBootstrap iid .. | .freeze iid => some iid

/-- The input an event is about: its target, or the input it created. A refused load has none. -/
def EventM6.input? (ev : EventM6) : Option InputId :=
  match ev.call, ev.ret with
  | .session (.newInput _), iid => some iid
  | .newRoot _, iid => some iid
  | .thaw _ _, iid => some iid
  | .loadBootstrapMapped .., .Ok iid => some iid
  | .loadBootstrapMappedRoot .., .Ok iid => some iid
  | c, _ => c.targetInput

/-! ### Open checkpoints and rollbacks, from one run's transcript alone -/

inductive OpenCp where
  | session (tid : TokenId)
  | modOuter (cp : ModuleTokenId)
  | modInner (cp : ModuleTokenId)
  deriving DecidableEq

/-- The effect of one event on the open checkpoints of `iid`, innermost first. It follows the
kernel's `transaction` field: `checkpoint` pushes; `commit_checkpoint` pops on `Ok` and keeps on
`Err`; `rollback` pops; a begin pushes two; a commit of the innermost open module pops two
whether it returns `Ok` or `Err`; an import opens and closes its two inside the call
(`parse/transaction.rs:508-613`, `artifact/mod.rs:207-303`). -/
def cpStep (iid : InputId) (ev : EventM6) (s : List OpenCp) : List OpenCp :=
  if ev.input? ≠ some iid then s else
  match ev.call, ev.ret with
  | .session (.checkpoint _), .Ok tid => .session tid :: s
  | .session (.commitCp _ tid), .Ok () | .session (.rollbackCp _ tid), .Ok () =>
      match s with
      | .session t :: rest => if t = tid then rest else s
      | _ => s
  | .beginModuleArtifact _ _, .Ok cp => .modInner cp :: .modOuter cp :: s
  | .commitModuleArtifact _ cp _ _, _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match s with
      | .modInner a :: .modOuter b :: rest => if a = cp ∧ b = cp then rest else s
      | _ => s
  | .thaw _ _, _ | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ => []
  | _, _ => s

/-- The open checkpoints of `iid` after the first `i` events. A thawed or loaded input starts with
none; so does a created one in a run, where `iid` has no event before the one that creates it. -/
def cpStackAt (tr : TranscriptM6) (i : Nat) (iid : InputId) : List OpenCp :=
  (tr.take i).foldl (fun s ev => cpStep iid ev s) []

/-- Before event `i`, `cp` is the innermost open checkpoint of `iid` (`owns_checkpoint` of its
inner checkpoint, `parse/transaction.rs:535-541`). -/
def OwnsModule (tr : TranscriptM6) (i : Nat) (iid : InputId) (cp : ModuleTokenId) : Prop :=
  ∃ rest, cpStackAt tr i iid = .modInner cp :: .modOuter cp :: rest

/-- Event `i` discards declarations and handles of its input: an `Ok` session rollback, an `Ok`
module rollback, or a refused commit of the innermost open module. -/
def IsRollbackAtM6 (tr : TranscriptM6) (i : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev.call = .session (.rollbackCp iid tid) ∧ ev.ret = .Ok ()) ∨
     (∃ iid cp, ev.call = .rollbackModuleArtifact iid cp ∧ ev.ret = .Ok ()) ∨
     (∃ iid cp M prov e, ev.call = .commitModuleArtifact iid cp M prov ∧ ev.ret = .Err e ∧
        OwnsModule tr i iid cp))

/-- Event `i` returns its input to the state before event `j`, which opened the checkpoint. -/
def RollsBackToM6 (tr : TranscriptM6) (i j : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid evCp, ev.call = .session (.rollbackCp iid tid) ∧ ev.ret = .Ok () ∧
        tr[j]? = some evCp ∧ evCp.call = .session (.checkpoint iid) ∧ evCp.ret = .Ok tid) ∨
     (∃ iid cp M evB,
        ((ev.call = .rollbackModuleArtifact iid cp ∧ ev.ret = .Ok ()) ∨
         (∃ M' prov e, ev.call = .commitModuleArtifact iid cp M' prov ∧ ev.ret = .Err e ∧
            OwnsModule tr i iid cp)) ∧
        tr[j]? = some evB ∧ evB.call = .beginModuleArtifact iid M ∧ evB.ret = .Ok cp))

def NoRollbackBetweenM6 (tr : TranscriptM6) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ k ev, i₀ ≤ k → k < i → tr[k]? = some ev → ev.input? = some iid → ¬ IsRollbackAtM6 tr k

def SinceLastRollbackM6 (tr : TranscriptM6) (iid : InputId) (j i : Nat) : Prop :=
  NoRollbackBetweenM6 tr iid (j + 1) i

/-- §1.2's `Readable` over `EventM6`, with the rollbacks above. -/
structure ReadableM6 (tr : TranscriptM6) (ms : Nat → InputId → Meaning) : Prop where
  base : ∀ i iid, (ms i iid).name 0 = some .anonymous ∧ (ms i iid).level 0 = some .zero
  built : ∀ i c r, tr[i]? = some ⟨.session c, r⟩ → BuilderAgrees (ms i) ⟨c, r⟩ (ms (i + 1))
  inspected : ∀ i c r, tr[i]? = some ⟨.session c, r⟩ → InspectionAgrees (ms (i + 1)) ⟨c, r⟩
  /-- A naming call returns a name handle that reads. -/
  named : ∀ i iid op n, tr[i]? = some ⟨.session (.viewOp iid op), n⟩ → ((ms (i + 1) iid).name n).isSome
  kept : ∀ i ev iid, tr[i]? = some ev → (ev.input? ≠ some iid ∨ ¬ IsRollbackAtM6 tr i) →
    ms i iid ≤ ms (i + 1) iid
  otherInput : ∀ i ev iid, tr[i]? = some ev → ev.input? ≠ some iid → ms (i + 1) iid = ms i iid
  restored : ∀ i j ev iid, tr[i]? = some ev → ev.input? = some iid → RollsBackToM6 tr i j →
    ms (i + 1) iid = ms j iid
  declared : ∀ i iid raw, tr[i]? = some ⟨.session (.declare iid raw), .Ok ()⟩ →
    ((ms i iid).readDecl raw).isSome

/-! ### The family -/

structure Site where
  run : Nat
  ev  : Nat
  deriving DecidableEq

/-- All section byte vectors emitted by `Ok` `commitModuleArtifact` events in `F`. -/
def emittedSections (F : List TranscriptM6) : List (List UInt8) :=
  F.flatMap fun tr => tr.filterMap fun ev =>
    match ev.call, ev.ret with
    | .commitModuleArtifact _ _ _ _, .Ok (bytes, _) => some bytes
    | _, _ => none

/-- Causal wiring of a finite acyclic family of transcripts `F`:
    every `Ok` artifact import points to an earlier `Ok` commit emitting the exact same bytes;
    every `Ok` bootstrap load points to an earlier `Ok` `writeBootstrap` emitting the exact same image bytes.
    That a `thaw` borrows a `FrozenId` an earlier `Ok` `freeze` of the same run returned is not part of
    the wiring: it is the lemma `thaw_in_run` from `RunsM6`. -/
structure DagWiring (F : List TranscriptM6) where
  rank          : Site → Nat
  rankStep      : ∀ r s, rank ⟨r, s⟩ < rank ⟨r, s + 1⟩
  importSrc     : Site → Option Site
  snapshotSrc   : Site → Option Site
  acyclic       : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) →
                    rank t < rank s
  importMatch   : ∀ k tr_k i ev iid arg bytes hash prov,
                    F[k]? = some tr_k → tr_k[i]? = some ev →
                    ev.call = .importModuleArtifact iid arg bytes hash → ev.ret = .Ok prov →
                    ∃ t tr_j ev_j iid_j cp_j arg_j prov_j,
                      importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some tr_j ∧ tr_j[t.ev]? = some ev_j ∧
                      ev_j.call = .commitModuleArtifact iid_j cp_j arg_j prov_j ∧
                      ev_j.ret = .Ok (bytes, hash)
  snapshotMatch : ∀ k tr_k i ev bytes secs tc threads iid',
                    F[k]? = some tr_k → tr_k[i]? = some ev →
                    (ev.call = .loadBootstrapMapped bytes secs tc threads ∨
                     ev.call = .loadBootstrapMappedRoot bytes secs tc threads) → ev.ret = .Ok iid' →
                    ∃ t tr_j ev_j iid_j path_j,
                      snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some tr_j ∧ tr_j[t.ev]? = some ev_j ∧
                      ev_j.call = .writeBootstrap iid_j path_j secs tc ∧ ev_j.ret = .Ok bytes

/-- Explicit BLAKE3 collision between two distinct module sections written by runs in `F`. -/
def HasBlake3Collision (F : List TranscriptM6) : Prop :=
  ∃ s₁ s₂, s₁ ∈ emittedSections F ∧ s₂ ∈ emittedSections F ∧ s₁ ≠ s₂ ∧ blake3 s₁ = blake3 s₂

/-- Handle meanings across `F`: `ReadableM6` per run, and inheritance across `thaw` and
    `loadBootstrapMapped{,Root}`. -/
structure ReadableDag (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) : Prop where
  perRun   : ∀ k tr_k, F[k]? = some tr_k → ReadableM6 tr_k (ms k)
  thawed   : ∀ k tr_k i fid threads iid' j ev_j iid_f,
    F[k]? = some tr_k → tr_k[i]? = some ⟨.thaw fid threads, iid'⟩ →
    j < i → tr_k[j]? = some ev_j → ev_j.call = .freeze iid_f → ev_j.ret = .Ok fid →
    ms k (i + 1) iid' = ms k j iid_f
  loaded   : ∀ k tr_k i ev bytes secs tc threads iid' t tr_j ev_j iid_w path_j,
    F[k]? = some tr_k → tr_k[i]? = some ev →
    (ev.call = .loadBootstrapMapped bytes secs tc threads ∨
     ev.call = .loadBootstrapMappedRoot bytes secs tc threads) → ev.ret = .Ok iid' →
    W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some tr_j → tr_j[t.ev]? = some ev_j →
    ev_j.call = .writeBootstrap iid_w path_j secs tc → ev_j.ret = .Ok bytes →
    ms k (i + 1) iid' = ms t.run t.ev iid_w

/-- State of the transcript pass for one input, as §1.9's `AcceptedState` with the open
checkpoints of `cpStep`. -/
structure AcceptedStateM6 where
  decls : List (Decl × Bool)
  saved : List (OpenCp × List (Decl × Bool))

def AcceptedStateM6.settle (st : AcceptedStateM6) : AcceptedStateM6 :=
  { st with decls := st.decls.map fun (d, _) => (d, true) }

/-- What a thawed or loaded input starts with: the producer's declarations, all settled, and no
open checkpoint. An `Ok` `writeBootstrap` or `freeze` means nothing was pending and no checkpoint
was open (`ensure_quiescent`, `parse.rs:694-705`). -/
def AcceptedStateM6.inherit (st : AcceptedStateM6) : AcceptedStateM6 :=
  { st.settle with saved := [] }

/-- The effect on `st` of an event of its own input that needs nothing of the family. `m` is the
input's meaning before the event. An `Err` of a begin or an import leaves the declarations, and
may have checked pending ones, which the pass leaves pending as §1.9 does at a refused `flush`. -/
def stepOwn (m : Meaning) (ev : EventM6) (st : AcceptedStateM6) : AcceptedStateM6 :=
  match ev.call, ev.ret with
  | .session (.declare _ raw), .Ok () =>
      match m.readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => d'.primaryNames
          if d.primaryNames.all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .session (.flush _), .Ok ()
  | .session (.whnfUnder _ _ _ _), .Ok _
  | .session (.inferUnder _ _ _ _), .Ok _
  | .session (.defEqUnder _ _ _ _ _), .Ok _
  | .writeBootstrap _ _ _ _, .Ok _ => st.settle
  | .session (.checkpoint _), .Ok tid =>
      let s := st.settle
      { s with saved := (.session tid, s.decls) :: s.saved }
  | .session (.commitCp _ tid), .Ok () =>
      match st.saved with
      | (.session t, _) :: rest => if t = tid then { st.settle with saved := rest } else st
      | _ => st
  | .session (.rollbackCp _ tid), .Ok () =>
      match st.saved with
      | (.session t, snap) :: rest => if t = tid then ⟨snap, rest⟩ else st
      | _ => st
  | .beginModuleArtifact _ _, .Ok cp =>
      let s := st.settle
      { s with saved := (.modInner cp, s.decls) :: (.modOuter cp, s.decls) :: s.saved }
  | .commitModuleArtifact _ cp _ _, .Ok _ =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, _) :: rest =>
          if a = cp ∧ b = cp then { st.settle with saved := rest } else st
      | _ => st
  | .commitModuleArtifact _ cp _ _, .Err _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, snap) :: rest =>
          if a = cp ∧ b = cp then ⟨snap, rest⟩ else st
      | _ => st
  | _, _ => st

/-- The declarations a module commit publishes, from its input's state before the commit event:
those accepted since the module's begin. Inside a module the list only extends the begin's
snapshot, since an inner rollback restores an inner snapshot, which extends it. -/
def moduleDecls (stBefore : AcceptedStateM6) (cp : ModuleTokenId) : List Decl :=
  match stBefore.saved with
  | (.modInner a, _) :: (.modOuter b, snap) :: _ =>
      if a = cp ∧ b = cp then (stBefore.decls.drop snap.length).map (·.1) else []
  | _ => []

/-- The `freeze` of `tr` before event `i` that returned `fid`: its index and its input. -/
def freezeSite (tr : TranscriptM6) (i : Nat) (fid : FrozenId) : Option (Nat × InputId) :=
  (List.range i).findSome? fun j =>
    match tr[j]? with
    | some ⟨.freeze iidF, .Ok f⟩ => if f = fid then some (j, iidF) else none
    | _ => none

/-- State of input `iid` of run `k` after the first `i` events of that run. An import settles
what was pending (it takes a checkpoint first, `artifact/mod.rs:222`) and appends the producer's
module declarations under the receiver's renaming, theorem proofs included, all settled; the
reader refuses a section one of whose relocated names is already declared
(`artifact/decls.rs:350-352`), so nothing is dropped as a redeclaration. -/
def acceptedDagState (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Site → Renaming) :
    (k i : Nat) → InputId → AcceptedStateM6
  | _, 0, _ => ⟨[], []⟩
  | k, i + 1, iid =>
    let st := acceptedDagState F W ms importRen k i iid
    match (F[k]?).bind (·[i]?) with
    | none => st
    | some ev =>
      if ev.input? ≠ some iid then st else
      match ev.call, ev.ret with
      | .thaw fid _, _ =>
          match (F[k]?).bind (freezeSite · i fid) with
          | some (j, iidF) => (acceptedDagState F W ms importRen k j iidF).inherit
          | none => ⟨[], []⟩
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
          match W.snapshotSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.ev]?) with
              | some ⟨.writeBootstrap iidW _ _ _, .Ok _⟩ =>
                  (acceptedDagState F W ms importRen t.run t.ev iidW).inherit
              | _ => ⟨[], []⟩
          | none => ⟨[], []⟩
      | .importModuleArtifact _ _ _ _, .Ok _ =>
          match W.importSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.ev]?) with
              | some ⟨.commitModuleArtifact iidW cp _ _, .Ok _⟩ =>
                  let src := acceptedDagState F W ms importRen t.run t.ev iidW
                  let new := (moduleDecls src cp).map fun d => (d.rename (importRen ⟨k, i⟩), true)
                  { st.settle with decls := st.settle.decls ++ new }
              | _ => st
          | none => st
      | _, _ => stepOwn (ms k i iid) ev st
termination_by k i => W.rank ⟨k, i⟩
-- Decreasing: `W.rank ⟨k, i⟩ < W.rank ⟨k, i + 1⟩` by `W.rankStep`; so is `W.rank ⟨k, j⟩` for the `j < i` of
-- `freezeSite`, by `W.rankStep` iterated; the two cross-site calls are below by `W.acyclic ⟨k, i⟩ t`.

def acceptedDag F W ms importRen k i iid : List Decl :=
  ((acceptedDagState F W ms importRen k i iid).decls.filter (·.2)).map (·.1)

/-- Holds of every transcript: a thawed or loaded input starts with no open checkpoint on both
sides, also where its source is not found. -/
theorem acceptedDagState_saved (F W ms importRen k i iid) (tr) (h : F[k]? = some tr) :
    (acceptedDagState F W ms importRen k i iid).saved.map (·.1) = cpStackAt tr i iid

/-- `Eq`, or a copy of it (`parse/views.rs:29, 745-748`). -/
def IsEqName (n : Name) : Prop :=
  n = `Eq ∨ ∃ k : Nat, n = .num (.str `Eq "_leap_copy") k

/-- `DepClosed`, and a quotient type brings every inductive declaration of an `Eq` or a copy of
`Eq`: the one its view resolved is among them (§0.2 item 4). -/
def DepClosedM6 (ds ds' : List Decl) : Prop :=
  DepClosed ds ds' ∧
  ((∃ s, Decl.quotient s .type ∈ ds') →
    ∀ d₀ ∈ ds, (∃ ps types t, d₀ = .inductive ps types ∧ t ∈ types ∧ IsEqName t.sig.name) →
      d₀ ∈ ds')

/-- `AnswerHoldsM6`: extends §1.10's `AnswerHolds` to M6 calls.
    - Queries (`whnfUnder`, `inferUnder`, `defEqUnder`) and `getDecl`: identical to §1.10
      (note: a masked partial row returns `unsafeFlag = true`, still satisfying `unsafeFlag ∨ partialFlag`).
    - `commitModuleArtifact` returning `Ok (bytes, hash)`: `hash = blake3 bytes`
      (wire-level semantic soundness is witnessed whenever any run imports `bytes`).
    - The six view calls are session calls (`inspect`, `viewOp`) and answer as §1.10 says.
    - The other new calls (`newRoot`, `nameNativeModule`, `enterRootView`,
      `begin`/`rollback`/`importModuleArtifact`, `write`/`loadBootstrap`, `freeze`/`thaw`): `True`
      (handle agreement is in `ReadableDag`, accepted declarations in `Realizes`). -/
def AnswerHoldsM6 {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ds : List Decl)
    (m : Meaning) (ev : EventM6) : Prop :=
  match ev.call, ev.ret with
  | .commitModuleArtifact _ _ _ _, .Ok (bytes, hash) => hash = blake3 bytes
  | .session c, r => AnswerHolds E ρ ds m ⟨c, r⟩     -- the 17 session calls, as in §1.10
  | _, _ => True

/-- Unconditional companion multi-process soundness theorem (§1.6, zero external-root premises):
    either `F` exhibits an explicit BLAKE3 collision between two distinct sections it wrote,
    or every run satisfies all four clauses of `kernel_sound` and `EnvExtends`. -/
theorem kernel_sound_dag (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    NonVacuous b ∧
    ∀ (F : List TranscriptM6) (W : DagWiring F),
      (∀ k tr, F[k]? = some tr → RunsM6 b tr) →
      HasBlake3Collision F ∨
      ∃ ms (importRen : Site → Renaming), ReadableDag F W ms ∧
      ∀ k tr, F[k]? = some tr →
        ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
          (∀ i (hi : i ≤ tr.length) iid,
            EnvWF (E i hi iid) ∧
            Realizes (E i hi iid) (ρ i hi iid) (acceptedDag F W ms importRen k i iid) ∧
            (∀ j ev, j < i → tr[j]? = some ev → ev.input? = some iid → SinceLastRollbackM6 tr iid j i →
              AnswerHoldsM6 (E i hi iid) (ρ i hi iid)
                (acceptedDag F W ms importRen k i iid) (ms k (j + 1) iid) ev) ∧
            (∀ ds', ds'.Sublist (acceptedDag F W ms importRen k i iid) →
              DepClosedM6 (acceptedDag F W ms importRen k i iid) ds' →
              StandardAxioms ds' →
              ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
                EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
          (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
            i₀ ≤ i → NoRollbackBetweenM6 tr iid i₀ i →
            EnvExtends (E i₀ hi₀ iid) (ρ i₀ hi₀ iid) (E i hi iid) (ρ i hi iid))
```

### 4.2 Proof architecture (`dag_trace_sim`, Lemma D, and Lemma D′)

By excluded middle on `HasBlake3Collision F`: if a collision exists, the left disjunct holds immediately; otherwise every pair of sections in `emittedSections F` with equal BLAKE3 hashes is byte-for-byte equal.

Under no collision, proceed by strong induction on `W.rank ⟨k, i⟩` (well-founded via `InvImage (· < ·) W.rank`, increasing along each run by `W.rankStep` and along cross-run edges by `W.acyclic`), carrying a certified product registry `CertReg` over all sites `t` with `W.rank t < W.rank ⟨k, i⟩` (`CertSection` with writer's `k_W`, `KM.Inv k_W`, `SectionOf`, `Encodes`; `CertSnapshot` with quiescent `k_W`, `KM.Inv k_W`, `Rep`; `CertFrozen` with `k_F`, `KM.Inv k_F`, `RepFrozen`) and per-input `Rep`/`RepFailed` + `KM.Inv`:

- **Commit (`W`):** Flushes, applies `commit_encodes` to get `σ` with `SectionOf k M σ`, `Encodes σ bytes`, `blake3 bytes = h`, records `CertSection ⟨k, i⟩ bytes` in `CertReg`, steps `KM.Inv`.
- **What the registry certifies of a state (`ArtifactsCertified`).** Lemma D is stated for two states in which every installed artifact has a section, the same for equal hashes, such that: the artifact's name, direct imports and referenced modules are the section's; the rows of the entries its module owns are the section instantiated at the artifact's row names; those entries have the section's block lengths, in order; and the naming keeps the fixed names (`FixedPreserving`). The block lengths are what make an entry of the writer and the entry of the receiver that holds its renamed rows the same block, so that a block's siblings map into the receiver's cone. A committed artifact has all of this from `SectionOf`, an imported one from `RefsInstalled` and `Realized`, and a loaded bootstrap from its writer; the induction of `dag_trace_sim` carries it for every state it applies Lemma D to.
- **Import (`R` + Lemma D + Lemma D′ + M1–M3):** Look up `t = W.importSrc ⟨k, i⟩` (`W.rank t < W.rank ⟨k, i⟩`) in `CertReg` to get writer `k_W`, `KM.Inv k_W`, and writer-shaped `σ` with `SectionOf k_W M_W σ` and `Encodes σ bytes`. Apply `import_realizes` (`R`) to get `RefsInstalled k M σ` and `Realized k M σ ν new` with injective, fresh `ν` fixing `fixedNames` and keeping each recursor row's last component.
  - **Lemma D (`deps_correspond`):** For each section `σ` references, the receiver's and writer's installed artifacts have equal BLAKE3 hashes (`RefsInstalled` + `manifest_written`), hence equal bytes (by `¬ HasBlake3Collision F`), hence equal `ASection` (by `Encodes`). By induction on the reference graph depth, their rows correspond under a single injective finite partial map `φ_part` (consistent across overlapping closures because each mapping is determined by the two inputs' namings of the same abstract rows), extended on `M`'s own rows by `ν ∘ ν_W⁻¹`, fixing every name in `dom(φ_part) ∩ fixedNames`, and mapping no non-fixed name into `fixedNames` (since `FixedNamesUnrelocated` holds on both sides and relocated copies carry the `_leap_copy` component, which no name in `fixedNames` has).
  - **Lemma D′ (`renaming_of_partial`):** Because `Name \ fixedNames` is countably infinite and `dom(φ_part) \ fixedNames` and `ran(φ_part) \ fixedNames` are finite of equal cardinality, `φ_part` extends to a total injective `φ : Renaming` fixing `fixedNames`, with `RecStable φ e.rows` for every entry `e` of `M`: each recursor row of `M` and the type it is named from are rows of `M`, so both are in `dom(φ_part)`, and the reader keeps the recursor's last component under the relocated type (`decls.rs:338`). No condition is put on names of the shape `T.rec_k` that are not rows.
  - Set `importRen ⟨k, i⟩ := φ` and set `new` to the writer's entries of `M` renamed by `φ` (preserving theorem proof terms, with `spelled := e.spelled` unchanged since `e.spelled ⊆ fixedNames`, `owner := some M.index`, `checked := true`, `imported := true`). By `SectionOf` and `Realized` at the same `σ`, their rows equal the rows `R` installed. By M1 (`cone_in_closure`), each entry's `cone e.spelled` lies in `M`'s closure, so the cone condition of M2 (`checks_rename`) and M3 (`rowsOf_rename`) holds; `RowsOf` and `Checks` follow from the writer's `KM.Inv k_W`, and `RefsInCone` for safe inductives transports from `k_W`'s `Inv.refsInCone` via `cone_rename_subset` instantiated at `rs := []` (since `cone e.spelled _ _ [] ⊆ cone e.spelled _ _ e.rows` and `e.spelled ⊆ fixedNames`). Step `importModule` preserves `KM.Inv` and `Rep`.
- **Snapshot write / load (`I`) and `freeze` / `thaw` (`F`):** `writeBootstrap` records `CertSnapshot`; `loadBootstrapMapped{,Root}` looks up `W.snapshotSrc ⟨k, i⟩` and establishes `Rep s' k_W'` directly (carrying `KM.Inv k_W'`); `freeze`/`thaw` do the same in-process via `CertFrozen`.
- **Projection to §1.6:** Identical to milestone 5 ([stateful-layer-end.md](stateful-layer-end.md) §§2.2–2.5), using `extendPred` at every settled entry (live or imported) and instantiating 1a's host-parametric `Checks` at `ν = Renaming.id` for clause 4 (note `e.spelled ⊆ spelledNames`, covered by `DepClosed`).

---

## 5. Rust simulation lemmas and `RepViews` / `RepPacked` / `RepFrozen`

### 5.1 Relation extensions

- **`RepViews s k rows`.** Translate module indices, names and owners through their lookup functions, and tie the physical map cardinalities (`views.artifacts.len` and `views.modules.len`) to the modeled artifact count (plus the active view, if any). Each registered artifact satisfies `InstalledArtifactMatches`: it has the modeled digest, toolchain, provenance, ordered imports and row count; for each in-range declaration index representable as a `usize`, the mapped handle denotes the model row name, and conversely every successful declaration lookup has an in-range index and a handle denoting that row name; its `encoded_tables` slice decodes via `decodeArtifactTables` at the current name-arena length (monotone under arena growth via `decodeArtifactTables_mono`) to declaration rows matching the mapped declarations in order, with every non-polymorphic level entry closed in the level arena (`LevelClosedA`). An active view identifies its concrete ordinal and visible closure. For a named module, its direct imports generate that closure together with the module itself, and its installed block handles match its owned entries in order. With no active view the direct imports and installed blocks are empty. `SelectedPartialHandle` selects the first listed copy owned by the requested module, or the owned display itself when there is no copies entry. `displayRouting` relates actual handles to their display names. The declaration-name steps and the successful declaration step carry the installed, visible equality head across the call through `EqRoutePreserved`.
- **`RepPacked s rows`.** Relate the declaration map to its row lookup function and the local overlays to their backing image. `PackedTermsPhysOK` embeds the flat-aware `TermsPhysOK` (supplying `TermStoreOK`, `CellMetaOK`, `FreeNamesOK`, `TermStoreWF` bounds, `LevelArenaWF`, and `InstOK`) together with level-map and UTF-8 string invariants; `hintChains` carries `HintChainsOK` (required on `rep_to_repM` as well). Flat-backed maps satisfy `FlatMapOK` (parameterized by `unique : Bool` and key-representability guard `keyOK : K → Prop`): positive unshadowed lookups follow first-match semantics on the flat entry base (matching `DISPLAY_TABLE` and `LEVEL_TABLE` `firstIndex` for `name_map` and `level_map`, and unique keys for `name_intern` and `decls`); for each key satisfying `keyOK`, lookup returns and returns `none` when the key is absent from the flat entries, local overlay, and removed set (`NameKeyHashable`, requiring `(BigUint.digits n.val).length ≤ Usize.max` on `.Num _ n` because `NameKey.stable_hash` calls `BigUint.to_u32_digits`, for `name_intern`; `fun _ => True` for the other three maps). `SingleBaseImage` ties every paged flat base (`fl.pages = some pg`) and `hints.packed` to at most one backing `baseImg : Option (Arc flat.Image)` (allowing sealed in-memory bases with `fl.pages = none`), and when `baseImg = some img`, `baseCoherence` carries `ExtendingBaseOK s img` from the earlier certified writer site. `ownerMapOK` and `hintsOK` constrain the owner map and hint index; the artifact-row lookup clauses belong to `RepViews`.
- **`RepFrozen fr k s₀`.** Tie the frozen storage, seven sealed tables, module views, count and recorded verdicts to the producing input `s₀` and its quiescent model `k`. The frozen declaration map agrees with `s₀.env.decls` on lookups and `mapLen` (`storage.Map.impl.len`), satisfies key identity (`raw.name = h`), and covers `k.effectiveRows` mutually under row denotation at `s₀`. `viewsShared` records idempotence of `ModuleViews.share` on `fr.views`; `undoClear` records empty undo journals on `fr.{name_map, name_intern, decls}` and the six view maps (`modules`, `ordinals_by_name`, `artifacts`, `copies`, `copy_of`, `owners`); `freeNames` ties `fr.storage.free_names` to `termCell s₀.t.scope` `.Free` cells; and `baseCoherence` ties all paged frozen bases/maps and `fr.storage.hints` to a single `baseImg`, carrying `ExtendingBaseWitness s₀ img` and the `DECLS` flat-entry correspondence when `baseImg = some img`.

### 5.2 Named simulation lemmas (uniform 3.4 shape)

- **W (`commit_encodes`):** `encoder_tables` (first-use table order; `writer_tables_self_only`), `writer_decl_ref_exact`, `write_decl_records`, `block_order`, `manifest_written` → `SectionOf k M σ ∧ Encodes σ bytes ∧ blake3 bytes = h`.
- **R (`import_realizes`):** `manifest_read`, `tables_read`, `directory_read` (fresh, duplicate-free, `rec`/`rec_k` suffix, `check_relocation` fixing `fixedNames`), `terms_read`, `blocks_read`, `links_valid`, `check_replayed_sim`, `partial_recheck_sim`, `replay_rollback` → `RefsInstalled k M σ ∧ Realized k M σ ν new` (stated for writer-shaped `σ` only).
- **I (`image_round_trip`):** `snapshot_encode_fresh_all` (all 20 sections / 13 lazy record decoders + `HINTS`/`HINT_TABLE` + `FREE_NAMES`/`FREE_BOUNDS`) + `snapshot_encode_extending_all` (`shared_base_image` prefix-copy + suffix-merge across sections 1–13), `from_image_sim` (round-trip via certified `ImageEncodesInput`, which packages `Loaded`, `decodeProjection`, `DerivedAgree`, `EncoderTablesOK`, `WriterRowsWith`, `WriterSectionsAgree` carrying eight section counts (the six term arenas plus `LEVELS` and `NAMES`), per-slot reads for the six term arenas, and exact `BOOTSTRAP` bytes, and `flat.Image.bootstrap`), `encode_bootstrap_registry_spec`, `decode_bootstrap_registry_spec`, `ownerMap_mapped_spec`, `mappedArtifactRows_spec`, `check_quotient_members_spec`, `staged_write_spec` → `Rep s' k'`. The bootstrap encode/load lemmas carry `KM.Inv` (from `CertSnapshot`) and the end-statement host/platform premises (`platform64`, `sizeOfTotal`, `sizeOfUsize`, `sortUnstableByKeyLaw`, `sortUnstableByLaw`).
- **F (`thaw_of_freeze`):** `freeze_sim` (`ensure_quiescent`, `native::record` `HolderOK` + `native_authorized_phys_frame`, sealing + `renew_pages`) and `thaw_sim` → `Rep s' k'`.
- **V (views & naming):** `new_root_sim`, `name_native_module_sim`, `enter_root_view_sim`, `begin_module_artifact_sim`, `rollback_module_artifact_sim`, and the six naming/view queries (`visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation`), plus `rep_to_repM` (embedding a fresh session input carrying `HintChainsOK` into `RepM`) and lifting existing M3–M4 calls from `ViewsIdle`/`InputUnpacked` to `RepViews`/`RepPacked` (preserving `HintChainsOK` via leaf lemmas at `Storage.node` and `Storage.rewind`, threaded through callers either by folding `HintChainsOK` into the term-store invariant or via an explicit frame family).

**Writer checkpoints.** Take `views.installed_blocks` and commit the inner module checkpoint before encoding. `commit_module_inner_for_encode_sim` gives the surviving publication mark, the alignment of the taken handles with the module's rows, and `RepMPrePublish` for the closed view whose bytes are being encoded. The artifact lookup for the new module is still empty. An encoder failure rolls back the outer publication checkpoint. After successful encoding, publishing adds the artifact and establishes the row bounds and denotations in `RepViews`.

**Receiver success and rollback.** Feed the successful replay the writer's `Encodes` witness and the receiver's actual imported rows. The directory records a group per block and an address and member index per declaration. At each block preserve earlier lookups and show conversely that every resulting row is either an earlier row or one just installed. `register_artifact_keeps_input` preserves the receiver's environment, terms and jobs while allowing a refresh of its spelling context and generation. For arbitrary input bytes the error proof starts at the represented pre-open state, follows the successful open and failed replay, and shows that a returning rollback succeeds and recovers `RepM` for the flushed pre-open model. `import_open_replay_err_rollback_sim` takes no encoding witness and requires no denotation for partially installed rows at the failed replay.

**Snapshot publication.** For a write selected by `ReliedWrite`, identify the bytes in the file bound to the staging path at the successful rename. The DAG load uses that publication event and its bytes. Another writer may rename to the same destination before the first call returns, so the file at return need not contain the first writer's bytes.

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

The fine-grained extraction contains the page-cache bodies. The simple host represents calls to seven of them as reply sites in `src/LeapRefinement/Statement/PureHost.lean`. `pagesNew` fixes the image and length. `pagesGet` requires the extracted `decode_uncached` core to return the same element on a legal reply cursor and consume that cursor. `pagesTrim`, `pagesShare` and `pagesRenewed` preserve the image and length. `pagesBytes` and `pagesIsShared` permit any result of their respective types.

The module model for this route is in `theory/Model/Module/`. Its end-theorem files also reach `ModuleTheory.HeadTransport` through `layered/Layered/Check/SigsEmbSyntax.lean`. This is their only import from `theory/ModuleTheory/` in the transitive closure. The closure contains no module from `theory/ImageTheory/`.

---

## 8. Steps

| Step | Scope |
|---|---|
| **M6a. The model and the tree-level theory** | `KM`, `MaskedDef`, the steps, `KM.Inv`, `effectiveRows_safe_eq`, M1 (`cone_in_closure`), M2 (`checks_rename`), M3 (`rowsOf_rename`, per declaration kind, `BlockLayout` included), `ASection`, `Encodes`, `SectionOf`, `Realized`, Lemma D (`deps_correspond`). |
| **M6b. Artifact and snapshot codecs** | The artifact writer W and reader R. The flat image: its sections and record decoders, the fresh branch and the branch that extends a shared base image, the bootstrap registry, the packed storage (`OwnerMap`, the mapped artifact rows, the dense index and hash slots), and the staged file. |
| **M6c. Simulation of views, module calls and snapshots** | `RepViews`, `RepPacked`, `RepFrozen`; the calls of milestones 3 and 4 with an active view and a packed store; the naming and root calls; the artifact calls; the snapshot calls, `freeze` and `thaw`. |
| **M6d. The multi-process assembly** | `Model.DagSite`, `DagWiring`, `HasBlake3CollisionM6`, `ReadableDag`, `acceptedDag`, `DepClosedM6`, `InventoryModeledM6`, `CertReg`, the readability of the family's handles, `dag_trace_sim`, `kernel_sound_dag`. |

For M6d, layer (A) carries the §4.2 induction over the per-process simple runs in `SimpleSystem.RunsOf`. Layer (B) must supply those runs from the concurrent executions, including the publication facts for the snapshot writes on which a load relies. The end statement follows by composition.

M6a uses the model from milestones 1a to 1c and the wire decoder named in §7. M6b to M6d rest on the pinned extraction and on milestones 2 to 5. The state of each step is in [stateful-layer-plan.md](stateful-layer-plan.md) §4, row 6.
