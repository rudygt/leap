import Layered.Stateful.Inductive
import LeapRefinement.Terms.ArenaWF
import Layered.Stateful.Flush
import Layered.Check.WriterDecodes
import Layered.Check.WriterExtendingSections
import LeapRefinement.Image.Total
import LeapRefinement.Host.Transfer.DecodedBytes
import Model.Module.Dag
import LeapRefinement.Image.Writer
import LeapRefinement.Image.VisitAgree
import LeapRefinement.Image.MappedLookup
import Layered.Check.Iter
import Layered.Check.ParseSoundness
import LeapRefinement.Image.FreezeThaw
import LeapRefinement.Host.Transfer.Exclusive
import LeapRefinement.Host.Transfer.MapClone
import Layered.Check.MapJournal
import Layered.Check.ModuleInstallRows
import Layered.Check.ModuleClosure
import Layered.Check.ModuleCodec
import Layered.Check.ModuleReader
import Layered.Check.ModuleNameFrame
import Layered.Check.ModuleManifestWrites
import Layered.Check.ModuleManifest
import Layered.Check.ModuleDirectImports
import Layered.Check.GenerateInner
import Layered.Check.WriterBootstrap
import Layered.Check.QuoteInv

/-!
# Milestone 6 module-views, artifact, and freeze/thaw simulation outline (`Layered.Stateful.Module`)

Outlines `stateful-layer-m6.md` §5 against `theory/Model/Module/*` (`KM`, `KM.Step`, `KM.Inv`,
`ASection`, `Encodes`, `SectionOf`, `Realized`, `RefsInstalled`) and the extracted M6 entry points
in `Kernel.Funs`:
1. ABI decoding helpers for M6 module/artifact structures (`digestOfArray`, `provenanceOfRaw`,
   `DenotesModuleArg`).
2. Relation extensions (§5.1): `RepPacked` (flat-aware `PackedNameKeysOK` / `PackedTermsPhysOK`
   with `FlatBaseOK` / `FlatMapOK` / `SingleBaseImage` / `ExtendingBaseOK` / `OwnerMapOK` /
   `HintIndexOK` / `HintChainsOK`), `RepViews` (tying all 23 fields of `ModuleViews` + `OwnerMap` +
   `MappedArtifactRows` to `KM`, with step-level `EqRoutePreserved`), `MarkOKM` / `RepMarksM`,
   `RepM` / `RepMFailed`, `IsEqName` / `QuotEqName` / `QuotEqNameM6`, structural `RepFrozen`,
   and `rep_to_repM`.
3. Named simulation lemmas (§5.2):
   - **V (Views & naming):** `new_root_sim`, `name_native_module_sim`, `add_module_sim`,
     `select_partial_axioms_sim`, `restore_partial_definitions_sim`, `select_all_sim`,
     `enter_module_view_sim`, `enter_root_view_sim`, `view_declaration_name_sim`,
     `replay_declaration_name_sim`, `check_quotient_member_sim`, `check_quotient_members_sim`,
     `register_installed_sim`, `register_artifact_declaration_sim`, and the six view/naming
     operations (`visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`,
     `view_generation`, valid on both `RepM` and `RepMFailed`).
   - **3b (Lifted session calls):** `declare_repM_body_sim` / `declare_repM_sim` (over
     `QuotEqNameM6`, covering both normal `transaction_result` refusal and import-root early
     refusal), `flush_repM_sim`, `whnf_under_repM_sim`, `infer_under_repM_sim`,
     `is_def_eq_under_repM_sim`, `checkpoint_repM_sim` (draw-explicit),
     `commit_checkpoint_repM_sim`, `rollback_repM_sim`.
   - **A (Artifacts — W + signed R leaves):** draw-explicit `openModuleArtifactDraw` /
     `beginModuleArtifactDraw` / `importHashedArtifactDraw` / `importModuleArtifactDraw` and
     their five source pins, `begin_module_artifact_sim`, `rollback_module_artifact_sim`, W1–W6
     (`EncoderStateOK`, `EncoderResolvesDecl`, `encoder_declaration_exact`,
     `encoder_{name,level,term}_self_only`, `encoder_{tables,terms}_self_only`,
     `write_decl_encodes`, `manifest_write_encodes`, `write_block_encodes`, `artifact_encode_sim`,
     `commit_hashed_artifact_sim`) → `commit_encodes`, plus signed R leaves
     (`import_manifest_read_sim`, `import_check_relocation_sim`, `import_read_level_sim`,
     `import_read_child_sim`). Remaining R2–R9 and `import_module_artifact_sim` live in
     `Layered.Stateful.ModuleImport`.
   - **F (`freeze`/`thaw`/`from_image`):** `freeze_within_sim`, `freeze_sim`, `thaw_sim`,
     structural `ImageEncodesInput`, `encode_bootstrap_registry_sim`, `snapshot_encode_sim`,
     `from_image_sim`, and `load_bootstrap_mapped_sim`.
-/

noncomputable section

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Layered.Sim Layered.Check Layered.Session
open Leap.Refinement.Terms (FlatBaseOK termLen)
open Leap.Image (FileSink SinkFollows)
open Leap.Host.Transfer (ArcReplyOK)

/-! ### 1. M6 ABI decoding helpers -/

/-- Convert a 32-byte Aeneas array into `Model.Digest` (`Vector UInt8 32`). -/
def digestOfArray (a : Array Std.U8 32#usize) : Model.Digest :=
  ⟨(a.val.map fun b => UInt8.ofNat b.val).toArray, by simp [a.property]⟩

/-- Convert a `List Std.U8` into `List UInt8`. -/
def bytesOfU8List (bs : List Std.U8) : List UInt8 :=
  bs.map fun b => UInt8.ofNat b.val

/-- Convert a `UInt8` into an Aeneas `Std.U8`. -/
def u8OfUInt8 (b : UInt8) : Std.U8 :=
  UScalar.ofNatCore b.toNat b.toBitVec.isLt

/-- The extraction's BLAKE3 digest (`FunsExternal.lean:1046`), returning `Model.Digest` for every
slice representable in `Usize.max`. -/
noncomputable def blake3M6 (bytes : List UInt8) : Model.Digest :=
  if h : bytes.length ≤ Usize.max then
    let bs : Slice Std.U8 := Slice.from (bytes.map u8OfUInt8) (by simpa using h)
    digestOfArray (parse.artifact.io.blake3Digest bs)
  else
    Vector.replicate 32 0

/-- Seekable in-memory byte buffer modeling `BufWriter<File>` on a fresh `Staged` temp file
(`snapshot.rs:49-91`, `flat/writer.rs:20, 79-82`) when all write/seek/flush/rename calls succeed. -/
structure ByteBuf where
  bytes : List UInt8
  pos : Nat

def ByteBuf.empty : ByteBuf := ⟨[], 0⟩

/-- Write `src` at `buf.pos`, zero-extending if `buf.pos > buf.bytes.length`, overwriting any bytes
in `[buf.pos, buf.pos + src.length)`, and advancing `pos` by `src.length`. A zero-length write is
a no-op matching `FileSink.put` (does not zero-pad when `buf.pos > buf.bytes.length`). -/
def ByteBuf.writeBytes (buf : ByteBuf) (src : List UInt8) : ByteBuf :=
  if src.isEmpty then buf
  else
    let padded := buf.bytes ++ List.replicate (buf.pos - buf.bytes.length) 0
    let out := padded.take buf.pos ++ src ++ padded.drop (buf.pos + src.length)
    ⟨out, buf.pos + src.length⟩

-- No bytes written past the end pad no zeros.
example : ByteBuf.writeBytes { bytes := [], pos := 3 } ([] : List UInt8) = { bytes := [], pos := 3 } := by
  simp [ByteBuf.writeBytes]

/-- `core::io::Write` on `ByteBuf` (`Types.lean:85-90`), parameterized by an `IoError` for position
overflow (never hit on the `.Ok` path). -/
def ByteBuf.writeInst (ioErr : core.io.error.Error) : core.io.write.Write ByteBuf where
  write buf sl :=
    let src := bytesOfU8List sl.val
    if buf.pos + src.length ≤ U64.max ∧ src.length ≤ Usize.max then
      .ok (.Ok ⟨BitVec.ofNat System.Platform.numBits src.length⟩, buf.writeBytes src)
    else
      .ok (.Err ioErr, buf)
  flush buf := .ok (.Ok (), buf)
  write_all buf sl :=
    let src := bytesOfU8List sl.val
    if buf.pos + src.length ≤ U64.max then
      .ok (.Ok (), buf.writeBytes src)
    else
      .ok (.Err ioErr, buf)

/-- `core::io::Seek` on `ByteBuf` (`Types.lean:74-79`). -/
def ByteBuf.seekInst (ioErr : core.io.error.Error) : core.io.seek.Seek ByteBuf where
  seek buf fromPos :=
    let target : Int := match fromPos with
      | .Start n => (n.val : Int)
      | .Current d => (buf.pos : Int) + d.val
      | .End d => (buf.bytes.length : Int) + d.val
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

/-- Immutable `Backing` trait object carrying a mapped flat-image byte slice. -/
abbrev Backing :=
  alloc.sync.Arc (Dyn (fun (_dyn : Type) => core.convert.AsRef _dyn (Slice Std.U8)))

/-- `backing` exposes the byte slice `bytes` via its pure `AsRef<[u8]>` trait object. -/
def BackingBytes (backing : Backing) (bytes : List UInt8) : Prop :=
  ∃ s : Slice Std.U8, (alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value = .ok s ∧
    bytesOfU8List s.val = bytes

/-- `backing` exposes `bytes` exactly when the handle on it (`Mapped::new`) reads them back (`Mapped::read`). -/
theorem backingBytes_iff_mapped (backing : Backing) (bytes : List UInt8) :
    BackingBytes backing bytes ↔
      ∃ m s, _root_.flat.mapped.Mapped.new backing = .ok m ∧ _root_.flat.mapped.Mapped.read m = .ok s ∧
        bytesOfU8List s.val = bytes := by
  constructor
  · rintro ⟨s, h, hb⟩
    exact ⟨_, s, rfl, h, hb⟩
  · rintro ⟨m, s, hn, hr, hb⟩
    simp only [_root_.flat.mapped.Mapped.new] at hn
    cases Result.ok_injective hn
    exact ⟨s, hr, hb⟩

/-- Convert an Aeneas `parse.artifact.manifest.Provenance` into `Model.Provenance`. -/
def provenanceOfRaw : parse.artifact.manifest.Provenance → Model.Provenance
  | .Source => .source
  | .StandIn => .standIn
  | .StockBootstrap => .stockBootstrap

/-- Convert an Aeneas `parse.artifact.manifest.Provenance` into `ModuleWire.Provenance`. -/
def wireProvenanceOfRaw : parse.artifact.manifest.Provenance → ModuleWire.Provenance
  | .Source => .source
  | .StandIn => .standIn
  | .StockBootstrap => .stockBootstrap

/-- Lookup in `storage.Map U32 U32` (used for `views.modules`, `views.copy_of`, `views.local`,
`views.minted`). -/
noncomputable def lookupModU32 (m : storage.Map U32 U32) (key : U32) : Result (Option U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
    core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)
    PairU32U32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map (Arc Str) U32` (used for `views.ordinals_by_name`,
`views.native_indices`, `env.name_map`). -/
noncomputable def lookupStrU32 (m : storage.Map (alloc.sync.Arc Str) U32) (key : Str) :
    Result (Option U32) :=
  storage.Map.get
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map U32 (Arc Installed)` (`views.artifacts`). -/
noncomputable def lookupArtifactMap
    (m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)) (key : U32) :
    Result (Option (alloc.sync.Arc parse.artifact.Installed)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
    core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)
    PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map U32 (Vec U32)` (`views.copies`). -/
noncomputable def lookupCopiesMap (m : storage.Map U32 (alloc.vec.Vec U32)) (key : U32) :
    Result (Option (alloc.vec.Vec U32)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
    core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)
    PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map level_ast.Univ U32` (`u.map.base`, `fr.level_map`). -/
noncomputable def lookupLevelMap (m : storage.Map level_ast.Univ U32) (key : level_ast.Univ) :
    Result (Option U32) :=
  storage.Map.get
    level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash
    level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket level_ast.Univ)
    PairUnivU32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map env.NameKey U32` (`env.name_intern`, `fr.name_intern`). -/
noncomputable def lookupNameKeyMap (m : storage.Map env.NameKey U32) (key : env.NameKey) :
    Result (Option U32) :=
  storage.Map.get
    env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash
    env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket env.NameKey)
    PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key

/-- First owner-matching handle selected by `ModuleViews.select_partial_axioms` (`views.rs:226-245`):
for `(modIdx, display)`, resolves `modIdx` to its ordinal `ord` and either takes `display` itself
when no copy bucket exists, or takes the first candidate `h` in `views.copies[display]` owned by
`ord` (with every preceding candidate in the bucket having a defined owner `≠ some ord`). -/
def SelectedPartialHandle (mv : parse.views.ModuleViews) (p : U32 × U32)
    (h : U32) : Prop :=
  ∃ ord, lookupModU32 mv.modules p.1 = .ok (some ord) ∧
    storage.packed.OwnerMap.owner mv.owners h = .ok (some ord) ∧
    ((lookupCopiesMap mv.copies p.2 = .ok none ∧ h = p.2) ∨
     ∃ cs, ∃ pre post : List U32,
       lookupCopiesMap mv.copies p.2 = .ok (some cs) ∧
       cs.val = pre ++ (h :: post) ∧
       ∀ x ∈ pre, ∃ o, storage.packed.OwnerMap.owner mv.owners x = .ok o ∧
         o ≠ some ord)

/-- Exact partial-axiom pair coupling (`views.rs:226-245`): `p = (modIdx, display)` maps to
`q = (modIdx, actualName)` via `SelectedPartialHandle` when `select_partial_axioms` finds a
candidate, or falls back to `display` on a refused call when no candidate is selected. -/
def DenotesPartialAxiom (s : parse.Input) (p : U32 × U32)
    (q : Model.ModIdx × Model.Name) : Prop :=
  UInt32.ofNat p.1.val = q.1 ∧
    ((∃ h, SelectedPartialHandle s.views p h ∧ DenotesName s h q.2) ∨
     ((¬ ∃ h, SelectedPartialHandle s.views p h) ∧ DenotesName s p.2 q.2))

/-- A raw `parse.artifact.Module` denotes `M : Model.ModuleArg` in input `s`:
`partial_axioms` entries `(ownerMod, displayName)` resolve in `s`'s view to `(ownerMod, actualName)`
via `DenotesPartialAxiom`. -/
structure DenotesModuleArg (s : parse.Input) (raw : parse.artifact.Module)
    (M : Model.ModuleArg) : Prop where
  indexEq : UInt32.ofNat raw.index.val = M.index
  nameEq : strToUTF8? raw.«name» = some M.name
  toolchainEq : digestOfArray raw.toolchain = M.toolchain
  importsEq : raw.imports.val.map (fun imp => (UInt32.ofNat imp.module.val, digestOfArray imp.hash)) =
    M.imports
  axiomsLen : raw.partial_axioms.val.length = M.partialAxioms.length
  axiomsDen : ∀ (i : Nat) (rawPair : U32 × U32) (mPair : Model.ModIdx × Model.Name),
    raw.partial_axioms.val[i]? = some rawPair →
    M.partialAxioms[i]? = some mPair →
    DenotesPartialAxiom s rawPair mPair

/-! ### 2. Relation extensions (`RepPacked`, `RepViews`, `RepM`, `RepMFailed`, `RepFrozen`) -/

/-- Representability guard for `env.NameKey` lookups through a flat-backed `storage.Map`
(`env.rs:1402-1422`, `BigUint.to_u32_digits`): `.Root` and `.Str` hash unconditionally, while
`.Num _ n` requires `n`'s base-`2^32` digit count to fit in `Usize`. -/
def NameKeyHashable : env.NameKey → Prop
  | .Num _ n => (num_bigint.biguint.BigUint.digits n.val).length ≤ Usize.max
  | _ => True

/-- Flat-backed `storage.Map K V` well-formedness (`storage.rs`, `storage/producer.rs`):
when a flat backing `fa` is present, its entry base satisfies `FlatBaseOK`, unshadowed lookups
follow first-match semantics on `fa.entries` (matching `DISPLAY_TABLE` and `LEVEL_TABLE`
`firstIndex` when `unique = false`, and distinct keys for `name_intern` and `decls` when
`unique = true`), and every `keyOK` lookup returns (for `name_intern`, `keyOK = NameKeyHashable`,
since `NameKey.stable_hash` calls `BigUint.to_u32_digits`; for all other maps, `fun _ => True`). -/
structure FlatMapOK {K V : Type} (inst : storage.PageRecord (K × V))
    (lookup : storage.Map K V → K → Result (Option V)) (m : storage.Map K V)
    (unique : Bool) (keyOK : K → Prop) : Prop where
  flatOK : ∀ fa, m.flat = some fa →
    FlatBaseOK inst fa.entries ∧
    ∃ entries : List (K × V),
      entries.length = fa.entries.len.val ∧
      (∀ (i : Usize) (hi : i.val < entries.length),
        storage.Base.get inst fa.entries i = .ok (some (entries[i.val]'hi))) ∧
      (if unique then (entries.map Prod.fst).Nodup else True) ∧
      (∀ (i : Nat) (hi : i < entries.length),
        (∀ j (hj : j < i), (entries[j]'(by omega)).1 ≠ (entries[i]'hi).1) →
        KernelModel.FiniteMap.lookup m.«local».contents (entries[i]'hi).1 = none →
        KernelModel.FiniteMap.lookup m.removed.map.contents (entries[i]'hi).1 = none →
        lookup m (entries[i]'hi).1 = .ok (some (entries[i]'hi).2)) ∧
      (∀ k, keyOK k → (∀ v, (k, v) ∉ entries) →
        KernelModel.FiniteMap.lookup m.«local».contents k = none →
        KernelModel.FiniteMap.lookup m.removed.map.contents k = none →
        lookup m k = .ok none)
  total : ∀ k, keyOK k → ∃ o, lookup m k = .ok o

/-- Mapped `OwnerMap` well-formedness (`storage/packed.rs`): lookups through any mapped base
succeed cleanly for every name handle. -/
def OwnerMapOK (om : storage.packed.OwnerMap) : Prop :=
  ∀ n : U32,
    (∃ o, storage.packed.OwnerMap.owner om n = .ok o) ∧
    (∃ d, storage.packed.OwnerMap.declaration_row om n = .ok d)

/-- Packed `TermHints` well-formedness (`hint_index.rs`): when `packed = some hi`, its node and
name bounds fit inside `sc` and `names`, and its backing image has all 20 format-v10 sections. -/
def HintIndexOK (h : scope_backend.TermHints) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ hi, h.packed = some hi →
    hi.nodes.val ≤ termLen sc ∧
    hi.names.val ≤ arenaLen names ∧
    hi.image.sections.val.length = 20

/-- Flat-aware name-table invariant of `RepPacked`: carries the shared two-way
`Layered.Check.NameKeysOK` invariant (`Check/NameTables.lean` — already flat-aware through
`ArenaWF`, giving `name_intern ↔ name_keys` in both directions, `name_keys ↔ keyDisplay/names`
at every non-root slot, `name_map → names`, parent acyclicity, `Str` UTF-8, and fixed-spelling
`name_map` completeness) plus UTF-8 validity of every display cell. -/
structure PackedNameKeysOK (ev : env.Environment) : Prop where
  keys : NameKeysOK ev
  displayUtf8 : ∀ (i : Nat) (nm : alloc.sync.Arc Str),
    arenaCell ev.names i = some nm → (strToUTF8? nm).isSome

theorem PackedNameKeysOK.lenEq {ev : env.Environment} (h : PackedNameKeysOK ev) :
    arenaLen ev.names = arenaLen ev.name_keys :=
  h.keys.tables.2.2.1

theorem PackedNameKeysOK.rootKey {ev : env.Environment} (h : PackedNameKeysOK ev) :
    arenaCell ev.name_keys 0 = some .Root :=
  h.keys.tables.2.2.2.1

theorem PackedNameKeysOK.nameMapOK {ev : env.Environment} (h : PackedNameKeysOK ev)
    {nm : alloc.sync.Arc Str} {idx : U32}
    (hl : lookupStrU32 ev.name_map nm = .ok (some idx)) :
    idx.val < arenaLen ev.names ∧ arenaCell ev.names idx.val = some nm := by
  have hc := h.keys.tables.2.2.2.2.2.1 nm idx hl
  exact ⟨Nat.lt_of_not_ge (fun hge => by rw [h.keys.tables.1.past _ hge] at hc; cases hc), hc⟩

theorem PackedNameKeysOK.internMapOK {ev : env.Environment} (h : PackedNameKeysOK ev)
    {nk : env.NameKey} {idx : U32}
    (hl : lookupNameKeyMap ev.name_intern nk = .ok (some idx)) :
    idx.val < arenaLen ev.name_keys ∧ arenaCell ev.name_keys idx.val = some nk := by
  have hc := h.keys.tables.2.2.2.2.2.2.1 nk idx hl
  exact ⟨Nat.lt_of_not_ge (fun hge => by rw [h.keys.tables.2.1.past _ hge] at hc; cases hc), hc⟩

theorem PackedNameKeysOK.keyDisplayOK {ev : env.Environment} (h : PackedNameKeysOK ev)
    {i : Nat} {nk : env.NameKey} (hi : 0 < i) (hc : arenaCell ev.name_keys i = some nk) :
    ∃ d, keyDisplay ev nk = .ok (some d) ∧ arenaCell ev.names i = some d :=
  h.keys.tables.2.2.2.2.2.2.2.2 i nk hi hc

/-- Flat-aware terms/levels invariant of `RepPacked` (`stateful-layer-m6.md` §5.1 / §5.2 I):
carries the flat-aware `TermsPhysOK` (`StoreOK` with `TermStoreOK`/`CellMetaOK`/`FreeNamesOK`/
`TermStoreWF` bounds, `LevelArenaWF`, and `InstOK`), level-map agreement, and UTF-8 validity of
every string literal in `t.scope.strs` (`snapshot/decode.rs:132`). -/
structure PackedTermsPhysOK (t : term.Terms) : Prop where
  phys : TermsPhysOK t
  levelMapOK : ∀ (u : level_ast.Univ) (id : U32),
    lookupLevelMap t.u.map.base u = .ok (some id) →
    id.val < arenaLen t.u.levels ∧ arenaCell t.u.levels id.val = some u
  strsUtf8 : ∀ (i : Nat) (str : alloc.sync.Arc String),
    arenaCell t.scope.strs i = some str →
    ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
      alloc.string.String.from_utf8 v = .ok (.Ok str)

theorem PackedTermsPhysOK.levelZero {t : term.Terms} (h : PackedTermsPhysOK t) :
    arenaCell t.u.levels 0 = some .Zero :=
  h.phys.levels.zeroAt0

theorem PackedTermsPhysOK.levelsPos {t : term.Terms} (h : PackedTermsPhysOK t) :
    0 < arenaLen t.u.levels :=
  h.phys.levels.mem.some_lt h.phys.levels.zeroAt0

theorem PackedTermsPhysOK.levelsOK {t : term.Terms} (h : PackedTermsPhysOK t) :
    ∀ i : Nat, i < arenaLen t.u.levels → (arenaCell t.u.levels i).isSome :=
  fun i hi => Option.isSome_iff_exists.mpr (h.phys.levels.mem.cells i hi)

theorem PackedTermsPhysOK.termsOK {t : term.Terms} (h : PackedTermsPhysOK t) :
    ∀ i : Nat, i < termLen t.scope → (termCell t.scope i).isSome := by
  intro i hi
  have hle := h.phys.store.terms.store.packedBound
  have hlt : i < 2 ^ UScalarTy.U32.numBits := by
    have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    unfold termLen at hi
    omega
  let e : U32 := UScalar.ofNatCore i hlt
  obtain ⟨raw, hraw⟩ := h.phys.store.terms.decodes e (by simpa [e] using hi)
  obtain ⟨node, hnode⟩ := Layered.Terms.rawTermDenotes_cell hraw
  exact Option.isSome_iff_exists.mpr ⟨node, by simpa [e] using hnode⟩

/-- Single-base-image coherence (`snapshot/encode.rs:40-59`, `storage.rs:106-127`): every
image-backed page cache and packed hint index in `s` comes from the unique backing `flat.Image`
`baseImg` (so `baseImg = none` allows both unsealed in-memory bases and sealed chunked bases with
`pages = none` produced by `freeze`/`thaw`, and `shared_base_image` never copies from a mismatched
image regardless of `Arc::ptr_eq`). -/
def SingleBaseImage (s : parse.Input) (baseImg : Option (alloc.sync.Arc flat.Image)) : Prop :=
  let baseMatches {T : Type} (b : storage.Base T) : Prop :=
    ∀ fl, b.flat = some fl → ∀ pg, fl.pages = some pg → baseImg = some pg.cache.image
  let mapMatches {K V : Type} (m : storage.Map K V) : Prop :=
    ∀ fa, m.flat = some fa → baseMatches fa.entries
  baseMatches s.t.scope.packed.base ∧
  baseMatches s.t.scope.extra.base ∧
  baseMatches s.t.scope.level_args.base ∧
  baseMatches s.t.scope.wide_masks.base ∧
  baseMatches s.t.scope.nats.base ∧
  baseMatches s.t.scope.strs.base ∧
  baseMatches s.t.scope.free_bounds.base ∧
  baseMatches s.t.u.levels.base ∧
  baseMatches s.env.names.base ∧
  baseMatches s.env.name_keys.base ∧
  mapMatches s.t.u.map.base ∧
  mapMatches s.env.name_map ∧
  mapMatches s.env.name_intern ∧
  mapMatches s.env.decls ∧
  ∀ hi, s.t.scope.hints.packed = some hi → baseImg = some hi.image

/-- The arenas of a packed input have representable lengths: a loaded image's counts fit, and every
push checks its room. -/
structure ArenasBounded (s : parse.Input) : Prop where
  packed : arenaLen s.t.scope.packed ≤ Usize.max
  extra : arenaLen s.t.scope.extra ≤ Usize.max
  levelArgs : arenaLen s.t.scope.level_args ≤ Usize.max
  wideMasks : arenaLen s.t.scope.wide_masks ≤ Usize.max
  nats : arenaLen s.t.scope.nats ≤ Usize.max
  strs : arenaLen s.t.scope.strs ≤ Usize.max
  freeBounds : arenaLen s.t.scope.free_bounds ≤ Usize.max
  levels : arenaLen s.t.u.levels ≤ Usize.max
  names : arenaLen s.env.names ≤ Usize.max
  nameKeys : arenaLen s.env.name_keys ≤ Usize.max

/-- Packed / flat-backed physical invariant generalizing `InputUnpacked` (`stateful-layer-m6.md`
§5.1): uses flat-aware `PackedNameKeysOK` and `PackedTermsPhysOK` (embedding `TermsPhysOK`),
bounds the arenas' lengths, covers flat-backed `storage::Base` across all 10 storage arenas,
flat-backed `storage::Map` across `u.map`, `name_map`, `name_intern`, and `decls`, single-base-
image coherence (`SingleBaseImage` + `ExtendingBaseOK`), `OwnerMapOK`, `HintIndexOK`, and
`HintChainsOK`. -/
structure RepPacked (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : PackedNameKeysOK s.env
  bounded : ArenasBounded s
  terms : PackedTermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unleased : Unleased s
  compactNone : s.env.compact_name_intern = none
  packedNodesBase : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord
    s.t.scope.packed.base
  extraBase : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord s.t.scope.extra.base
  levelArgsBase : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord s.t.scope.level_args.base
  wideMasksBase : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord s.t.scope.wide_masks.base
  natsBase : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord
    s.t.scope.nats.base
  strsBase : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord
    s.t.scope.strs.base
  freeBoundsBase : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord
    s.t.scope.free_bounds.base
  levelsBase : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord s.t.u.levels.base
  namesBase : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base
  nameKeysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base
  levelMapFlat : FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
    lookupLevelMap s.t.u.map.base false (fun _ => True)
  nameMapFlat : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
    (fun m k => lookupStrU32 m k) s.env.name_map false (fun _ => True)
  nameInternFlat : FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord
    lookupNameKeyMap s.env.name_intern true NameKeyHashable
  declsFlat : FlatMapOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
    lookupDeclInMap s.env.decls true (fun _ => True)
  baseCoherence : ∃ baseImg, SingleBaseImage s baseImg ∧
    ∀ img, baseImg = some img → Layered.Check.ExtendingBaseOK s img
  ownerMapOK : OwnerMapOK s.views.owners
  hintsOK : HintIndexOK s.t.scope.hints s.t.scope s.env.names
  hintChains : Layered.Check.HintChainsOK s.t.scope

/-- Structural copy placement relation (`views.rs:736-797`): relates a display name `d` to an
installed/minted copy `a` obtained by zero or more `_leap_copy.k` markers and/or preserving string
or numeric suffixes after prefix relocation (e.g., `I.mk` placed at `I._leap_copy.1.mk`). -/
inductive ViewNamePlacement : Model.Name → Model.Name → Prop where
  | same (n) : ViewNamePlacement n n
  | copy {d a} (p : ViewNamePlacement d a) (i : Nat) :
      ViewNamePlacement d (.num (.str a "_leap_copy") i)
  | str {d a} (p : ViewNamePlacement d a) (s : String) :
      ViewNamePlacement (.str d s) (.str a s)
  | num {d a} (p : ViewNamePlacement d a) (i : Nat) :
      ViewNamePlacement (.num d i) (.num a i)

/-- The committed display for a writer-owned direct copy of a fixed name. -/
def WriterFixedCopyDisplay (s : parse.Input) (k : Model.KM) (modIdx : Model.ModIdx)
    (rows : U32 → Option env.Decl) : Prop :=
  ∀ h d cn, rows h = some d → DenotesName s h cn → k.ownerOf cn = some modIdx →
    ∀ fn ∈ Model.fixedNames, Model.IsCopyOf fn cn →
      ∃ disp, lookupModU32 s.views.copy_of h = .ok (some disp) ∧ DenotesName s disp fn

/-- Certified artifact-entry coupling shared by `RepViews.artifactsMatch` and
`RepViewsPrePublish.artifactsMatch` (`stateful-layer-m6.md` §5.1 / §5.2 I): ties a raw
`parse.artifact.Installed` to `art : Model.Installed`, including range lookups, certified
`MappedArtifactRows.encoded_tables` decoding (`decodeArtifactTables`) agreeing with `declaration`
lookups, and closed non-polymorphic levels (`LevelClosedA`). -/
def InstalledArtifactMatches (s : parse.Input) (rawArt : parse.artifact.Installed)
    (art : Model.Installed) : Prop :=
  strToUTF8? rawArt.«name» = some art.name ∧
  digestOfArray rawArt.hash = art.hash ∧
  digestOfArray rawArt.toolchain = art.toolchain ∧
  provenanceOfRaw rawArt.provenance = art.provenance ∧
  rawArt.direct.val.map (fun x => UInt32.ofNat x.val) = art.direct ∧
  (∃ cnt, storage.packed.MappedArtifactRows.declaration_count rawArt.rows = .ok cnt ∧
    cnt.val = art.rows.length ∧
    (∀ (i : Usize) (nm : Model.Name), i.val < art.rows.length →
      art.rows[i.val]? = some nm →
      ∃ h, storage.packed.MappedArtifactRows.declaration rawArt.rows i = .ok (some h) ∧
        DenotesName s h nm) ∧
    (∀ (i : Usize) h, storage.packed.MappedArtifactRows.declaration rawArt.rows i = .ok (some h) →
      ∃ nm, art.rows[i.val]? = some nm ∧ DenotesName s h nm ∧ h.val < arenaLen s.env.names) ∧
    (∀ (i : Usize) h, storage.packed.MappedArtifactRows.name rawArt.rows i = .ok (some h) →
      h.val < arenaLen s.env.names) ∧
    (∀ (i : Usize) h poly, storage.packed.MappedArtifactRows.level rawArt.rows i = .ok (some (h, poly)) →
      h.val < arenaLen s.t.u.levels)) ∧
  ∃ tblBytes names levels terms bootRows,
    storage.packed.MappedArtifactRows.encoded_tables rawArt.rows = .ok tblBytes ∧
    Leap.Image.decodeArtifactTables (arenaLen s.env.names)
      (Layered.Check.u8ListToUInt8 tblBytes.val) =
      some (names, levels, terms, bootRows) ∧
    bootRows.length = art.rows.length ∧
    (∀ (r : Nat) (hr : r < bootRows.length) (ru : Usize), ru.val = r →
      ∃ h d : U32, storage.packed.MappedArtifactRows.declaration rawArt.rows ru = .ok (some h) ∧
        h.val = (bootRows[r]'hr).name ∧
        d.val = (bootRows[r]'hr).display ∧
        ∃ od, lookupModU32 s.views.copy_of h = .ok od ∧ od.getD h = d) ∧
    (∀ e ∈ levels, e.2 = 0 →
      ∃ l : U32, l.val = e.1 ∧ Layered.Terms.LevelClosedA (arenaCell s.t.u.levels) l)

/-- `decodeArtifactTables` is monotone in its name-arena length bound (`Image/WriterRows.lean`),
so interning names never disturbs `InstalledArtifactMatches`. -/
theorem decodeArtifactTables_mono {n n' : Nat} {bs : List UInt8}
    {x : List Nat × List (Nat × Nat) × List Nat × List Leap.Image.BootRow}
    (hle : n ≤ n') (h : Leap.Image.decodeArtifactTables n bs = some x) :
    Leap.Image.decodeArtifactTables n' bs = some x := by
  have readIdMono : ∀ {s : List UInt8} {p : Nat × List UInt8},
      (Leap.Image.readId n).run s = some p → (Leap.Image.readId n').run s = some p := by
    intro s p hid
    unfold Leap.Image.readId at hid ⊢
    simp only [StateT.run_bind, Option.bind_eq_bind] at hid ⊢
    obtain ⟨q, hq, hid⟩ := Option.bind_eq_some_iff.mp hid
    rw [hq, Option.bind_some]
    split at hid
    · cases hid
    · rename_i hlt
      rw [ite_eq_right (show ¬ q.1 ≥ n' by omega)]
      exact hid
  have readRowMono : ∀ {s : List UInt8} {p : Leap.Image.BootRow × List UInt8},
      (Leap.Image.readRow n).run s = some p → (Leap.Image.readRow n').run s = some p := by
    intro s p hrow
    unfold Leap.Image.readRow at hrow ⊢
    simp only [StateT.run_bind, Option.bind_eq_bind] at hrow ⊢
    obtain ⟨q1, hq1, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨q2, hq2, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    rw [readIdMono hq1, Option.bind_some, readIdMono hq2, Option.bind_some]
    exact hrow
  have mapMMono : ∀ (xs : List Nat) {s : List UInt8} {p : List Leap.Image.BootRow × List UInt8},
      (xs.mapM (fun _ => Leap.Image.readRow n)).run s = some p →
      (xs.mapM (fun _ => Leap.Image.readRow n')).run s = some p := by
    intro xs
    induction xs with
    | nil => intro _ _ hm; exact hm
    | cons _ tl ih =>
      intro s p hm
      simp only [List.mapM_cons, StateT.run_bind, Option.bind_eq_bind] at hm ⊢
      obtain ⟨q1, hq1, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨q2, hq2, hm⟩ := Option.bind_eq_some_iff.mp hm
      rw [readRowMono hq1, Option.bind_some, ih hq2, Option.bind_some]
      exact hm
  unfold Leap.Image.decodeArtifactTables at h ⊢
  simp only [StateT.run_bind, Option.bind_eq_bind] at h ⊢
  obtain ⟨⟨v, rest⟩, hgo, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q1, hq1, hgo⟩ := Option.bind_eq_some_iff.mp hgo
  obtain ⟨q2, hq2, hgo⟩ := Option.bind_eq_some_iff.mp hgo
  obtain ⟨q3, hq3, hgo⟩ := Option.bind_eq_some_iff.mp hgo
  obtain ⟨q4, hq4, hgo⟩ := Option.bind_eq_some_iff.mp hgo
  obtain ⟨q5, hq5, hgo⟩ := Option.bind_eq_some_iff.mp hgo
  rw [hq1, Option.bind_some, hq2, Option.bind_some, hq3, Option.bind_some, hq4, Option.bind_some,
    mapMMono _ hq5, Option.bind_some, hgo, Option.bind_some]
  exact htail

/-- Full view-layer simulation invariant replacing `ViewsIdle` (`stateful-layer-m6.md` §5.1):
ties `s.root` and all 23 fields of `s.views` (`ModuleViews`, `OwnerMap`, `MappedArtifactRows`,
module registry, `native_modules`/`native_indices`, `artifacts`, `owners`, active view & closures,
`installed_blocks` for non-root module views, `partial_definitions`, display routing
`copies`/`copy_of`/`repeated`/`local`/`minted`, and quotient display-name placement) to
`k : Model.KM`.
Installed rows match `k.effectiveRows`, while safe rows match `Model.logical k.toK.entries`
(`effectiveRows_safe_eq`). Step-level `Eq`-route immutability while a view stays open is stated on
the mutating view/declaration steps (`view_declaration_name_sim`, `declaration_name_repM_sim`,
`declare_repM_body_sim`). -/
structure RepViews (s : parse.Input) (k : Model.KM) (rows : U32 → Option env.Decl) : Prop where
  rootEq : s.root = k.isRoot
  nativesByIdx : ∀ idx : U32,
    ∃ o, parse.views.Input.native_module_name s idx = .ok o ∧
      o.bind strToUTF8? = k.nativeNameOf (UInt32.ofNat idx.val)
  nativesByName : ∀ (raw : Str) (nm : String), strToUTF8? raw = some nm →
    ∃ o, parse.views.Input.native_module_index s raw = .ok o ∧
      o.map (fun i => UInt32.ofNat i.val) = k.nativeIdxOf nm
  artifactsMatch : ∀ idx : U32,
    ∃ o, lookupArtifactMap s.views.artifacts idx = .ok o ∧
      (o.isSome ↔ (k.artifactOf (UInt32.ofNat idx.val)).isSome) ∧
      ∀ (rawArt : parse.artifact.Installed) (art : Model.Installed),
        o = some rawArt → k.artifactOf (UInt32.ofNat idx.val) = some art →
          InstalledArtifactMatches s rawArt art
  registryMatch :
    s.views.names.len = s.views.closures.len ∧
    s.views.parents.len = s.views.closures.len ∧
    s.views.identities.len = s.views.closures.len ∧
    (∃ n, Layered.Session.mapLen s.views.artifacts = .ok n ∧ n.val = k.artifacts.length) ∧
    (∃ n, Layered.Session.mapLen s.views.modules = .ok n ∧
      n.val = k.artifacts.length + (if k.view.isSome then 1 else 0)) ∧
    (∀ idx : U32,
      (∃ ord : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
        ord.val < s.views.closures.len.val) ↔
      ((k.artifactOf (UInt32.ofNat idx.val)).isSome ∨
        ∃ v, k.view = some v ∧ v.module = UInt32.ofNat idx.val)) ∧
    (∀ idx₁ idx₂ ord₁ ord₂ : U32,
      lookupModU32 s.views.modules idx₁ = .ok (some ord₁) →
      lookupModU32 s.views.modules idx₂ = .ok (some ord₂) →
      (ord₁ = ord₂ ↔ idx₁ = idx₂) ∧
      (parse.views.ModuleViews.includes s.views ord₁ ord₂ = .ok true ↔
        UInt32.ofNat idx₂.val ∈ Model.closureOfAt k (UInt32.ofNat idx₁.val))) ∧
    (∀ (idx ord : U32) (art : Model.Installed),
      lookupModU32 s.views.modules idx = .ok (some ord) →
      k.artifactOf (UInt32.ofNat idx.val) = some art →
      ∃ rawNm,
        storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s.views.names ⟨BitVec.ofNat System.Platform.numBits ord.val⟩ = .ok (some rawNm) ∧
        strToUTF8? rawNm = some art.name ∧
        lookupStrU32 s.views.ordinals_by_name rawNm = .ok (some ord))
  ownersMatch :
    (parse.views.Input.has_unowned_declarations s = .ok false ↔ Model.NoUnowned k) ∧
    ∀ h raw r, rows h = some raw → DenotesRow s raw r →
      ∃ o, storage.packed.OwnerMap.owner s.views.owners h = .ok o ∧
        (o = none ↔ k.ownerOf r.name = none) ∧
        (∀ ord, o = some ord →
          ∃ idx : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
            k.ownerOf r.name = some (UInt32.ofNat idx.val))
  viewMatch :
    (s.views.current = none ↔ k.view = none) ∧
    (k.view = none →
      s.views.direct_imports.val = [] ∧ s.views.installed_blocks.val = []) ∧
    (∀ v, k.view = some v →
      ∃ curOrd idx : U32,
        s.views.current = some curOrd ∧
        UInt32.ofNat idx.val = v.module ∧
        lookupModU32 s.views.modules idx = .ok (some curOrd) ∧
        (∀ ord : U32, parse.views.ModuleViews.includes s.views curOrd ord = .ok true ↔
          ∃ mIdx : U32, lookupModU32 s.views.modules mIdx = .ok (some ord) ∧
            UInt32.ofNat mIdx.val ∈ v.closure) ∧
        (∀ imp ∈ s.views.direct_imports.val, (k.artifactOf (UInt32.ofNat imp.val)).isSome) ∧
        ((k.nativeNameOf v.module).isSome →
          ∀ o, o ∈ v.closure ↔ o = v.module ∨
            o ∈ Model.closureOf' k
              (s.views.direct_imports.val.map fun x => UInt32.ofNat x.val)) ∧
        ((k.nativeNameOf v.module).isSome →
          (s.views.installed_blocks.val.map fun blk => blk.val.length) =
            (k.entries.filter (·.owner == some v.module)).map (·.wireRows.length) ∧
          List.Forall₂
            (fun blk e => List.Forall₂ (fun h r => DenotesName s h r.name) blk.val e.wireRows)
            s.views.installed_blocks.val
            (k.entries.filter (·.owner == some v.module)))) ∧
    (∀ h nm, (rows h).isSome → DenotesName s h nm →
      (parse.views.ModuleViews.visible s.views h = .ok true ↔ Model.Visible k nm))
  displayRouting :
    (∀ c disp, lookupModU32 s.views.copy_of c = .ok (some disp) →
      c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
      ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ ViewNamePlacement dn cn) ∧
    (∀ disp actual, lookupModU32 s.views.«local» disp = .ok (some actual) →
      actual.val < arenaLen s.env.names ∧
      (actual = disp ∨ lookupModU32 s.views.copy_of actual = .ok (some disp) ∨
        lookupModU32 s.views.minted actual = .ok (some disp)) ∧
      ((rows actual).isSome → parse.views.ModuleViews.visible s.views actual = .ok true)) ∧
    (∀ c disp, lookupModU32 s.views.minted c = .ok (some disp) →
      c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
      ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ ViewNamePlacement dn cn) ∧
    (∀ disp cs, lookupCopiesMap s.views.copies disp = .ok (some cs) →
      ∀ c ∈ cs.val, c.val < arenaLen s.env.names ∧
        (c = disp ∨ lookupModU32 s.views.copy_of c = .ok (some disp)))
  quotientDisplay : ∀ h raw r qk fam eqName,
    rows h = some raw → DenotesRow s raw r → r.kind = .quotient qk fam eqName → qk ≠ .type →
    DenotesName s h (Model.quotName qk) ∨
      ∃ disp cs, DenotesName s disp (Model.quotName qk) ∧
        lookupCopiesMap s.views.copies disp = .ok (some cs) ∧ h ∈ cs.val
  effectiveForward : ∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw ∧ DenotesRow s raw r
  effectiveBackward : ∀ h raw, rows h = some raw →
    ∃ r ∈ k.effectiveRows, DenotesRow s raw r
  maskedExact : List.Forall₂
    (fun (raw : env.Decl) (m : Model.MaskedDef) =>
      DenotesRow s raw m.original ∧
      ∃ d', rows raw.«name» = some d' ∧ DenotesName s raw.«name» m.actualName ∧
        d'.kind = .Axiom ∧ d'.unsafe_ = true)
    s.views.partial_definitions.val k.masked
  maskOwners : ∀ v, k.view = some v →
    ∀ m ∈ k.masked, k.ownerOf m.actualName ≠ some v.module
  fixedUnrelocated : Model.FixedNamesUnrelocated k
  writerDisplay : ∀ v, k.view = some v → (k.nativeNameOf v.module).isSome →
    WriterFixedCopyDisplay s k v.module rows

/-- Checkpoint mark invariant for module-layer inputs (`RepM` / `RepMFailed`): identical to
`MarkOK` in `Rep.lean` except that it uses `RepPacked` (allowing flat-backed storage) and drops
`viewsMark : m.cp.views.current = none` (since module views may be active across checkpoints,
including `begin_module_artifact`'s paired `modOuter`/`modInner` checkpoints). -/
structure MarkOKM (depth : Nat) (m : SavedMark) : Prop where
  packed : RepPacked m.inpC m.rowsC
  idle : m.inpC.jobs.val = [] ∧ m.inpC.transaction_failed = false ∧
    m.inpC.env.checking_cache = none
  baseHolder : HolderOK m.inpC.t m.inpC.env m.inpC.base_verdicts.1 m.inpC.base_verdicts.2
  owner : m.inpC.transaction = some m.cp.owner
  terms : term.Terms.checkpoint m.inpC.t = .ok m.cp.terms
  names : m.cp.names.val = arenaLen m.inpC.env.names
  memoLen : m.cp.dependencies.val = m.inpC.dependencies.len.val
  count : m.cp.count = m.inpC.count
  stringFlag : m.cp.string_package = m.inpC.string_package
  agrees : EnvAgrees m.inpC.env m.e0
  viewsMark :
    m.cp.views.closures = m.inpC.views.closures.len ∧
    m.cp.views.base = m.inpC.views.base ∧
    m.cp.views.repeated = m.inpC.views.repeated.len ∧
    m.cp.views.current = m.inpC.views.current ∧
    m.cp.views.next_row = m.inpC.views.next_row ∧
    m.cp.views.blocks.val = m.inpC.views.installed_blocks.val.length

/-- The live overlay journal restores the saved maps, in checkpoint order, over one flat base. -/
def ViewMapJournaled {K V : Type} [DecidableEq K]
    (field : parse.views.ModuleViews → storage.Map K V)
    (mv : parse.views.ModuleViews) (marks : List SavedMark) : Prop :=
  Journaled (field mv) (marks.reverse.map fun m => mapSnap (field m.inpC.views)) ∧
  ∀ m ∈ marks, (field mv).flat = (field m.inpC.views).flat

/-- Each pop of the packed owner journal restores the owner and declaration-row lookups
of the corresponding checkpoint. Marks are innermost first. -/
def OwnerJournaled (owners : storage.packed.OwnerMap) : List SavedMark → Prop
  | [] => owners.undo = none
  | m :: rest =>
    ∃ restored, storage.packed.OwnerMap.rollback owners = .ok restored ∧
      restored.base = m.inpC.views.owners.base ∧ restored.len = m.inpC.views.owners.len ∧
      (∀ h, storage.packed.OwnerMap.lookup_entry restored h =
        storage.packed.OwnerMap.lookup_entry m.inpC.views.owners h) ∧
      OwnerJournaled restored rest

/-- Reads in the saved prefix agree for both local and mapped view arrays. -/
def ViewArrayPrefix {T : Type} (inst : storage.PageRecord T)
    (saved live : storage.Base T) : Prop :=
  saved.len.val ≤ live.len.val ∧ ∀ i : Usize, i.val < saved.len.val →
    storage.Base.get inst live i = storage.Base.get inst saved i

/-- Checkpointed view data used by the truncations and retained fields in ModuleViews.rollback. -/
structure ViewPrefixes (saved live : parse.views.ModuleViews) : Prop where
  lengths : saved.names.len = saved.closures.len ∧ saved.parents.len = saved.closures.len ∧
    saved.identities.len = saved.closures.len
  closures : ViewArrayPrefix alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord saved.closures live.closures
  names : ViewArrayPrefix alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord saved.names live.names
  parents : ViewArrayPrefix alloc.vec.VecU32.Insts.Leap_kernelStoragePageRecord saved.parents live.parents
  identities : ViewArrayPrefix core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord
    saved.identities live.identities
  repeated : ViewArrayPrefix U32.Insts.Leap_kernelStoragePageRecord saved.repeated live.repeated
  blocks : live.installed_blocks.val.take saved.installed_blocks.val.length = saved.installed_blocks.val
  active : saved.current.isSome → live.direct_imports = saved.direct_imports ∧
    live.partial_definitions = saved.partial_definitions

/-- Module-layer transaction and checkpoint-mark invariant replacing `RepMarks` inside `RepM` /
`RepMFailed`: omits `ViewsIdle` (replaced by `RepViews`) and uses `MarkOKM` so root inputs and
active module views are satisfiable. -/
structure RepMarksM (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  mark : ∀ i m, g.marks[i]? = some m → MarkOKM (g.marks.length - 1 - i) m
  readers : IndexIdle s.names ([0#u32]) g.marks.length ∧
    IndexIdle s.levels ([0#u32]) g.marks.length ∧
    IndexIdle s.exprs ([]) g.marks.length
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  parents : ∀ i m, g.marks[i]? = some m → m.cp.parent = g.marks[i + 1]?.map (·.cp.owner)
  owners : (g.marks.map (·.cp.owner)).Nodup ∧ ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  modules : ViewMapJournaled (·.modules) s.views g.marks
  ordinals : ViewMapJournaled (·.ordinals_by_name) s.views g.marks
  artifacts : ViewMapJournaled (·.artifacts) s.views g.marks
  copies : ViewMapJournaled (·.copies) s.views g.marks
  copyOf : ViewMapJournaled (·.copy_of) s.views g.marks
  ownerUndo : OwnerJournaled s.views.owners g.marks
  viewChain : (g.marks.reverse.map (·.inpC.views) ++ [s.views]).Pairwise ViewPrefixes
  chain : (g.marks.reverse.map (·.inpC.t) ++ [s.t]).Pairwise TermsPrefix
  nameChain : (g.marks.reverse.map (·.inpC.env) ++ [s.env]).Pairwise NamesPrefix
  depUndo : ∀ m ∈ g.marks, DepUndoAt s m
  outermost : g.marks = [] → s.dependency_undo.val = []
  depUndoDesc : (g.marks.map (·.cp.dependency_undo.val)).Pairwise (· ≥ ·)
  outermostUndo : ∀ m, g.marks.getLast? = some m → m.cp.dependency_undo.val = 0
  constant : ∀ m ∈ g.marks, m.inpC.base_verdicts = s.base_verdicts ∧
    m.inpC.root = s.root ∧ m.inpC.threads = s.threads
  model : RepMarksModel k.toK g
  markViews : ∀ (i : Nat) (m : SavedMark) (mk : Model.Mark), g.marks[i]? = some m → k.marks[i]? = some mk →
    m.cp.views.current.isSome = mk.view.isSome ∧
    RepViews m.inpC
      { k with
        entries := k.entries.take mk.len
        artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mk.len)
        view := mk.view
        masked := mk.masked }
      m.rowsC

/-- Module-layer simulation relation for an unpoisoned input (`KM`), lifting `Rep` from
`ViewsIdle`/`InputUnpacked` to `RepViews`/`RepPacked`/`RepMarksM` (`stateful-layer-m6.md` §5.1). -/
structure RepM (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  notFailed : s.transaction_failed = false ∧ k.failed = false
  packed : RepPacked s g.rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE g.rows
  views : RepViews s k g.rows
  marks : RepMarksM s k g ctr
  caches : RepCaches s g
  jobs : RepJobs s k.toK g

/-- Module-layer simulation relation for a poisoned input (`KM`, Flag 2a-4 forward `effectiveRows`,
preserving current routing bounds through failure so `visible_constant` stays in-bounds). -/
structure RepMFailed (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  failed : s.transaction_failed = true ∧ k.failed = true
  packed : RepPacked s g.rows
  effectiveForward : ∀ r ∈ k.effectiveRows, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  routingBounds :
    (∀ n h, lookupModU32 s.views.local n = .ok (some h) → h.val < arenaLen s.env.names) ∧
    (∀ d cs, lookupCopiesMap s.views.copies d = .ok (some cs) → ∀ h ∈ cs.val, h.val < arenaLen s.env.names)
  marks : RepMarksM s k g ctr
  caches : RepCachesFailed s

/-- `Eq`, or a copy of it (`parse/views.rs:28, 744-747`). -/
def IsEqName (n : Model.Name) : Prop :=
  n = `Eq ∨ ∃ k : Nat, n = .num (.str `Eq "_leap_copy") k

/-- Every quotient row in `es` resolves its equality to `Eq` or a copy of `Eq`
(`views.rs:745-748`, `stateful-layer-m6.md` §0.2 item 4). -/
def QuotEqName (es : List Model.Entry) : Prop :=
  ∀ e ∈ es, ∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → IsEqName eqName

/-- Exact M6 quotient equality invariant (`quotient.rs:47-50, 59, 245-248`, `views.rs:745-748`):
every quotient row resolves its equality to `Eq` or a copy of `Eq` in a root input, and to
exact `` `Eq `` in a non-root input. Committing writers, `writeBootstrap`, and `freeze` all have
`isRoot = false`, so `` `Eq `` transports across `φ : Model.Renaming` via `φ.fixed `Eq`. -/
def QuotEqNameM6 (k : Model.KM) : Prop :=
  ∀ e ∈ k.entries, ∀ r ∈ e.rows, ∀ qk fam eqName,
    r.kind = .quotient qk fam eqName → if k.isRoot then IsEqName eqName else eqName = `Eq

theorem QuotEqNameM6.init (isRoot : Bool) : QuotEqNameM6 (Model.KM.init isRoot) := by
  intro e he
  cases he

theorem QuotEqNameM6.toQuotEqName {k : Model.KM} (h : QuotEqNameM6 k) :
    QuotEqName (Model.checkedPrefix k.toK.entries) := by
  intro e he r hr qk fam eqName hkind
  have he' : e ∈ k.toK.entries := (List.takeWhile_prefix _).sublist.subset he
  obtain ⟨em, hem, rfl⟩ := List.mem_map.mp he'
  have hq := h em hem r hr qk fam eqName hkind
  by_cases hroot : k.isRoot = true
  · simpa [hroot] using hq
  · simp [hroot] at hq
    exact Or.inl hq

theorem QuotEqNameM6.of_loadBootstrap {kW : Model.KM} (hq : kW.Quiescent)
    (h : QuotEqNameM6 kW) (isRoot : Bool) :
    QuotEqNameM6 (kW.loadBootstrap isRoot) := by
  intro e he r hr qk fam eqName hkind
  have hqW := h e he r hr qk fam eqName hkind
  simp only [hq.2.1, Bool.false_eq_true, ↓reduceIte] at hqW
  cases isRoot
  · simpa [Model.KM.loadBootstrap] using hqW
  · simp only [Model.KM.loadBootstrap, ↓reduceIte]; exact Or.inl hqW

theorem QuotEqNameM6.of_thaw {kF : Model.FrozenK} (hq : kF.Quiescent)
    (h : QuotEqNameM6 kF) :
    QuotEqNameM6 kF.thaw := by
  intro e he r hr qk fam eqName hkind
  have hqF := h e he r hr qk fam eqName hkind
  simp only [hq.2.1, Bool.false_eq_true, ↓reduceIte] at hqF
  simpa [Model.KM.thaw] using hqF

/-- Structural base-arena equality between a sealed `storage.Base T` and an active
`verified_arena.Arena T` (`snapshot/thaw.rs`). -/
def BaseMatchesArena {T : Type} [Leap.EndStatement.ArenaRecord T] (inst : storage.PageRecord T)
    (b : storage.Base T) (a : verified_arena.Arena T) : Prop :=
  FlatBaseOK inst b ∧
  b.len.val = arenaLen a ∧
  ∀ i : Usize, i.val < b.len.val →
    ∃ v, storage.Base.get inst b i = .ok (some v) ∧ arenaCell a i.val = some v

/-- Frozen snapshot invariant (`stateful-layer-m6.md` §5.1): structurally ties
`snapshot.thaw.Frozen`'s `FrozenStorage`, 7 sealed tables (`levels`, `level_map`, `names`,
`name_keys`, `name_map`, `name_intern`, `decls`), `FrozenViews`, `count`, and recorded verdicts
(`HolderOK`) to quiescent `k : Model.FrozenK` and its unpoisoned `RepM` producer `s₀`. -/
structure RepFrozen (fr : snapshot.thaw.Frozen) (k : Model.FrozenK) (s₀ : parse.Input) : Prop where
  quiescent : k.Quiescent
  inv : Model.KM.Inv k
  producerRep : ∃ g ctr, RepM s₀ k g ctr
  countEq : fr.count = s₀.count
  packedNodes : BaseMatchesArena scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord
    fr.storage.packed s₀.t.scope.packed
  extra : BaseMatchesArena ArrayU322.Insts.Leap_kernelStoragePageRecord
    fr.storage.extra s₀.t.scope.extra
  levelArgs : BaseMatchesArena U32.Insts.Leap_kernelStoragePageRecord
    fr.storage.level_args s₀.t.scope.level_args
  wideMasks : BaseMatchesArena U64.Insts.Leap_kernelStoragePageRecord
    fr.storage.wide_masks s₀.t.scope.wide_masks
  nats : BaseMatchesArena alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord
    fr.storage.nats s₀.t.scope.nats
  strs : BaseMatchesArena alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord
    fr.storage.strs s₀.t.scope.strs
  freeBounds : ∃ s₁, scope_backend.Storage.flush_free_tail s₀.t.scope = .ok s₁ ∧
    BaseMatchesArena ArrayU322.Insts.Leap_kernelStoragePageRecord fr.storage.free_bounds s₁.free_bounds
  hintsMatch : fr.storage.hints = s₀.t.scope.hints.packed ∧
    HintIndexOK s₀.t.scope.hints s₀.t.scope s₀.env.names
  levels : BaseMatchesArena level_ast.Univ.Insts.Leap_kernelStoragePageRecord
    fr.levels s₀.t.u.levels
  names : BaseMatchesArena alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
    fr.names s₀.env.names
  nameKeys : BaseMatchesArena env.NameKey.Insts.Leap_kernelStoragePageRecord
    fr.name_keys s₀.env.name_keys
  levelMap : FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
    lookupLevelMap fr.level_map false (fun _ => True) ∧
    ∀ u id, lookupLevelMap fr.level_map u = .ok (some id) →
      id.val < fr.levels.len.val ∧
      storage.Base.get level_ast.Univ.Insts.Leap_kernelStoragePageRecord fr.levels
        ⟨BitVec.ofNat System.Platform.numBits id.val⟩ = .ok (some u)
  nameMap : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
    lookupStrU32 fr.name_map false (fun _ => True) ∧
    ∀ nm, lookupStrU32 fr.name_map nm = lookupStrU32 s₀.env.name_map nm
  nameIntern : FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord
    lookupNameKeyMap fr.name_intern true NameKeyHashable ∧
    ∀ nk, lookupNameKeyMap fr.name_intern nk = lookupNameKeyMap s₀.env.name_intern nk
  declsMatch : ∃ rows : U32 → Option env.Decl,
    FlatMapOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord lookupDeclInMap fr.decls true (fun _ => True) ∧
    (∀ n, lookupDeclInMap fr.decls n = .ok (rows n)) ∧
    (∀ n, lookupDeclInMap fr.decls n = lookupDeclInMap s₀.env.decls n) ∧
    Layered.Session.mapLen fr.decls = Layered.Session.mapLen s₀.env.decls ∧
    (∀ h raw, rows h = some raw → raw.«name» = h) ∧
    QuotKindValid rows ∧
    (∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw ∧ DenotesRow s₀ raw r) ∧
    (∀ h raw, rows h = some raw → ∃ r ∈ k.effectiveRows, DenotesRow s₀ raw r) ∧
    RepViews { s₀ with views := fr.views } k rows ∧
    OwnerMapOK fr.views.owners
  viewsShared : parse.views.ModuleViews.share fr.views = .ok fr.views
  undoClear :
    fr.name_map.undo = none ∧
    fr.name_intern.undo = none ∧
    fr.decls.undo = none ∧
    fr.views.modules.undo = none ∧
    fr.views.ordinals_by_name.undo = none ∧
    fr.views.artifacts.undo = none ∧
    fr.views.copies.undo = none ∧
    fr.views.copy_of.undo = none ∧
    fr.views.owners.undo = none
  freeNames : ∀ v idx,
    Layered.Terms.CacheHas fr.storage.free_names v 0#u32 0#u32 idx ↔
      termCell s₀.t.scope idx.val = some (.Free v)
  baseCoherence : ∃ baseImg : Option (alloc.sync.Arc flat.Image),
    (let baseMatches {T : Type} (b : storage.Base T) : Prop :=
      ∀ fl, b.flat = some fl → ∀ pg, fl.pages = some pg → baseImg = some pg.cache.image
     let mapMatches {K V : Type} (m : storage.Map K V) : Prop :=
      ∀ fa, m.flat = some fa → baseMatches fa.entries
     baseMatches fr.storage.packed ∧ baseMatches fr.storage.extra ∧
     baseMatches fr.storage.level_args ∧ baseMatches fr.storage.wide_masks ∧
     baseMatches fr.storage.nats ∧ baseMatches fr.storage.strs ∧
     baseMatches fr.storage.free_bounds ∧ baseMatches fr.levels ∧
     baseMatches fr.names ∧ baseMatches fr.name_keys ∧
     mapMatches fr.level_map ∧ mapMatches fr.name_map ∧
     mapMatches fr.name_intern ∧ mapMatches fr.decls ∧
     ∀ hi, fr.storage.hints = some hi → baseImg = some hi.image) ∧
    ∀ img, baseImg = some img →
      ∃ w : Layered.Check.ExtendingBaseWitness s₀ img,
        ∃ fa, fr.decls.flat = some fa ∧
          fa.entries.len.val = w.baseDir.countOf Leap.Image.DECLS ∧
          ∀ (bi : Usize) (hbi : bi.val < w.baseV.decls.size),
            ∃ k d, k.val = (w.baseV.decls[bi.val]'hbi).name ∧
              Leap.Image.declK (w.baseV.decls[bi.val]'hbi) = some d ∧
              Leap.Image.BaseUncached Leap.Image.DeclInst fa.entries bi (k, d)
  verdictsHolder : HolderOK s₀.t s₀.env fr.verdicts.1 fr.verdicts.2

/-- Initial session-mode default-registry invariant (established by `Input::new` at depth 0,
where `ViewsIdle.ownerUndo` is `none` and `ModuleViews::default` holds): `s.root = false` and
`s.views` is `ModuleViews::default`. -/
def SessionViewsDefault (s : parse.Input) : Prop :=
  s.root = false ∧
  parse.views.ModuleViews.Insts.CoreDefaultDefault.default = .ok s.views

/-- A mark-free single-process `Rep` state with default session views and valid hint chains
(such as after `Input::new`) embeds into `RepM` at a viewless, artifact-free `KM`. -/
theorem rep_to_repM {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hmarks : k.marks = [] ∧ g.marks = [])
    (hviews : SessionViewsDefault s)
    (hhints : Layered.Check.HintChainsOK s.t.scope) :
    ∃ km : Model.KM, km.toK = k ∧ km.isRoot = false ∧ km.view = none ∧
      km.artifacts = [] ∧ km.masked = [] ∧ RepM s km g ctr := by
  sorry

/-! ### 3. Named simulation lemmas — V (Views & naming, `stateful-layer-m6.md` §5.2) -/

/-- `Input::new_root` establishes `RepM` at `KM.init true` with empty ghost marks. -/
theorem new_root_sim {threads : NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new_root threads = .ok s) :
    RepM s (Model.KM.init true) ⟨fun _ => none, []⟩ 0 := by
  sorry

/-- `Input::name_native_module` simulates `KM.Step.nameNative` / `nameNativeRefused`. -/
theorem name_native_module_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hcall : parse.views.Input.name_native_module s modIdx modName = .ok (r, s')) :
    ∃ k',
      ArenasExtend s s' ∧ ArenasExtend s' s ∧
      Model.KM.Step blake3 k (.nameNative (UInt32.ofNat modIdx.val) modStr)
        (match r with | .Ok () => .ok | .Err _ => .err) k' ∧
      RepM s' k' g ctr := by
  sorry

/-- View helper V1 (`ModuleViews.add_module`): validates module/name freshness and imported
ordinals, pushes the transitive bitset closure (`union_closure`) and parents without mutating
`s.t` or `s.env`. -/
theorem add_module_sim {mv mv' : parse.views.ModuleViews} {modIdx ord : U32}
    {modName : Str} {imports : Slice U32}
    (hcall : parse.views.ModuleViews.add_module mv modIdx modName imports = .ok (.Ok ord, mv')) :
    ord.val = mv.closures.len.val ∧
    mv'.closures.len.val = mv.closures.len.val + 1 ∧
    mv'.names.len.val = mv.names.len.val + 1 := by
  obtain ⟨reg⟩ := Layered.Check.add_module_registration hcall
  exact ⟨reg.ordinalAtEnd, Layered.Check.base_push_len_succ reg.closureAppend,
    Layered.Check.base_push_len_succ reg.nameAppend⟩

/-- View helper V2a (`ModuleViews.select_partial_axioms`): replaces each `(ownerMod, displayName)`
partial definition in `closure(M) \ {M}` with an unsafe axiom in `env.decls` and records the
original `Arc<Decl>` in `partial_definitions` (`k.masked`), preserving `env.names` and `env.name_keys`
and leaving all unmasked rows unchanged. -/
theorem select_partial_axioms_sim {mv mv' : parse.views.ModuleViews}
    {ev ev' : env.Environment} {rows : U32 → Option env.Decl}
    {axioms : Slice (U32 × U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrows : EnvRows ev rows) (hkeys : NameKeysOK ev)
    (hnames : EnvNamesIn rows (arenaLen ev.names))
    (hempty : mv.partial_definitions.val = [])
    (hcall : parse.views.ModuleViews.select_partial_axioms mv ev axioms = .ok (r, mv', ev')) :
    ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧ NameKeysOK ev' ∧
    ∃ rows', EnvRows ev' rows' ∧ EnvNamesIn rows' (arenaLen ev'.names) ∧
      (∀ h, (∀ d ∈ mv'.partial_definitions.val, d.«name» ≠ h) → rows' h = rows h) ∧
      (∀ d ∈ mv'.partial_definitions.val, rows d.«name» = some d ∧
        ∃ d', rows' d.«name» = some d' ∧ d'.kind = .Axiom ∧ d'.unsafe_ = true) ∧
      (r = .Ok () →
        List.Forall₂
          (fun p d => SelectedPartialHandle mv p d.«name» ∧
            rows d.«name» = some d ∧ d.«partial» = true)
          axioms.val mv'.partial_definitions.val) := by
  sorry

private def envNameFields' (e : env.Environment) :=
  (e.names, e.name_map, e.name_keys, e.name_intern)

private theorem replace_view_declaration_nameFields {e1 e2 : env.Environment}
    {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.replace_view_declaration e1 d = Result.ok e2) :
    envNameFields' e2 = envNameFields' e1 := by
  unfold env.Environment.replace_view_declaration at h
  iterate 6 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem nameKeysOK_congr {ev ev' : env.Environment} (h : NameKeysOK ev)
    (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map)
    (hk : ev'.name_keys = ev.name_keys) (hi : ev'.name_intern = ev.name_intern) :
    NameKeysOK ev' := by
  refine ⟨h.tables.congr hn hm hk hi, ?_, ?_, ?_, ?_⟩
  · intro i p s hc; rw [hk] at hc; exact h.strParent i p s hc
  · intro i p k hc; rw [hk] at hc; exact h.numParent i p k hc
  · intro i p s hc; rw [hk] at hc; exact h.utf8 i p s hc
  · intro sp hsp n q hden hnm
    rw [hk] at hden
    rw [hn] at hnm
    have hg : nameGet ev' q = nameGet ev q := by unfold nameGet; rw [hm]
    rw [hg]
    exact h.spelling sp hsp n q hden hnm

private theorem vec_drain_full_val {T A : Type _} {v v' : alloc.vec.Vec T}
    {iter : alloc.vec.drain.Drain T A}
    (h : alloc.vec.Vec.drain A (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Std.Usize)
      v () = Result.ok (iter, v')) : v'.val = [] := by
  unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound at h
  simp only [bind_ok] at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp
  · exact absurd h (by simp)

private theorem installedByKey_eq {declarations : List env.Decl} {rows rows₀ : U32 → Option env.Decl}
    (hmask : ∀ h, (∀ d ∈ declarations, d.«name» ≠ h) → rows h = rows₀ h)
    (horig : ∀ d ∈ declarations, rows₀ d.«name» = some d) :
    Layered.Check.ModuleCodec.installedByKey declarations rows = rows₀ := by
  funext key
  simp only [Layered.Check.ModuleCodec.installedByKey]
  cases found : declarations.find? (fun row => row.«name» == key) with
  | none =>
    have hfalse : ∀ d ∈ declarations, ¬((d.«name» == key) = true) := List.find?_eq_none.mp found
    have outside : ∀ d ∈ declarations, d.«name» ≠ key := by
      intro d member same
      exact hfalse d member (by rw [same]; simp)
    simp only [Option.orElse_none, hmask key outside]
  | some d =>
    have member := List.mem_of_find?_eq_some found
    have hpred : ((d.«name» == key)) = true :=
      List.find?_some (p := fun row : env.Decl => row.«name» == key) found
    have keyAt : d.«name» = key := beq_iff_eq.mp hpred
    rw [Option.orElse_some, ← keyAt]
    exact (horig d member).symm

private theorem restore_names_loop :
    ∀ (iter : alloc.vec.drain.Drain (alloc.sync.Arc env.Decl) alloc.alloc.Global)
      (e1 e2 : env.Environment),
      parse.views.ModuleViews.restore_partial_definitions_loop iter e1 = Result.ok e2 →
      envNameFields' e2 = envNameFields' e1 := by
  partial_induct parse.views.ModuleViews.restore_partial_definitions_loop
  intro loop ih iter e1 e2 h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some d =>
    obtain ⟨e', replaced, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    exact (ih iter1 e' e2 h).trans (replace_view_declaration_nameFields replaced)

/-- View helper V2b (`ModuleViews.restore_partial_definitions`): drains `partial_definitions` and
restores every masked declaration back to its original `env.Decl` row in `env.decls`, recovering
the pre-masking `EnvRows ev' rows₀`. -/
theorem restore_partial_definitions_sim {mv mv' : parse.views.ModuleViews}
    {ev ev' : env.Environment} {rows₀ rows : U32 → Option env.Decl}
    (hrows : EnvRows ev rows) (hkeys : NameKeysOK ev)
    (hmask : ∀ h, (∀ d ∈ mv.partial_definitions.val, d.«name» ≠ h) → rows h = rows₀ h)
    (horig : ∀ d ∈ mv.partial_definitions.val, rows₀ d.«name» = some d)
    (hcall : parse.views.ModuleViews.restore_partial_definitions mv ev = .ok (mv', ev')) :
    ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧ NameKeysOK ev' ∧
    EnvRows ev' rows₀ ∧ mv'.partial_definitions.val = [] := by
  have hcall₀ := hcall
  unfold parse.views.ModuleViews.restore_partial_definitions at hcall
  obtain ⟨⟨iter, drained⟩, drainAt, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨env2, hloop, hfinal⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  have hdrained : drained.val = [] := vec_drain_full_val drainAt
  have hrestore := Layered.Check.ModuleCodec.restore_partial_rows Layered.Check.arcGetMutLaw hrows hcall₀
  obtain ⟨hEnvRows, hNameKeys⟩ := hrestore
  have hkeyEq : Layered.Check.ModuleCodec.installedByKey mv.partial_definitions.val.reverse rows = rows₀ :=
    installedByKey_eq
      (fun h hno => hmask h (fun d hd => hno d (List.mem_reverse.mpr hd)))
      (fun d hd => horig d (List.mem_reverse.mp hd))
  rw [hkeyEq] at hEnvRows
  have hfields : envNameFields' env2 = envNameFields' ev :=
    restore_names_loop iter ev env2 hloop
  simp only [envNameFields', Prod.mk.injEq] at hfields
  obtain ⟨h1, h2, h3, h4⟩ := hfields
  obtain ⟨hview, henv⟩ := Prod.mk.inj (Result.ok_injective hfinal)
  cases hview
  cases henv
  exact ⟨h1, h3, nameKeysOK_congr hkeys h1 h2 h3 h4, hEnvRows, hdrained⟩

/-- View helper V3a (`parse.views.subsumes`): read-only structural/safety subsumption test
between two installed copies `a`, `b` (`same_structure` + `prop_cheap`). -/
theorem subsumes_read_only {t : term.Terms} {ev : env.Environment} {a b : U32} {res : Bool}
    (hcall : parse.views.subsumes t ev a b = .ok res) :
    res = true → ∃ da db, env.Environment.get ev a = .ok (.Ok da) ∧
      env.Environment.get ev b = .ok (.Ok db) ∧ da.params = db.params := by
  intro hres
  unfold parse.views.subsumes at hcall
  obtain ⟨r1, h1, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨r2, h2, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases r1 with
  | Err e =>
    rw [(Result.ok_injective hcall).symm] at hres
    cases hres
  | Ok da =>
    cases r2 with
    | Err e =>
      rw [(Result.ok_injective hcall).symm] at hres
      cases hres
    | Ok db =>
      obtain ⟨b2, hb2, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases b2 with
      | true =>
        rw [(Result.ok_injective hcall).symm] at hres
        cases hres
      | false =>
        exact ⟨da, db, h1, h2,
          alloc.vec.Vec.ext da.params db.params (Layered.Check.vec_u32_ne_false hb2)⟩

/-- View helper V3b (`ModuleViews.canonical_ranks`): read-only Kahn topological sort over the
current closure returning a positive rank for every module in `closure(current)`. -/
theorem canonical_ranks_total {mv : parse.views.ModuleViews}
    {ranks : alloc.vec.Vec Usize} {cur : U32}
    (hcur : mv.current = some cur)
    (hcall : parse.views.ModuleViews.canonical_ranks mv = .ok ranks) :
    ranks.val.length = cur.val + 1 := by
  sorry

private theorem copies_index_lookup {mv : parse.views.ModuleViews} {display : U32}
    {copies : alloc.vec.Vec U32}
    (h : storage.Map.Insts.CoreOpsIndexIndexShared0QV.index U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket Std.U32)
      PairU32VecU32.Insts.Leap_kernelStoragePageRecord mv.copies display = Result.ok copies) :
    lookupCopiesMap mv.copies display = Result.ok (some copies) := by
  unfold storage.Map.Insts.CoreOpsIndexIndexShared0QV.index at h
  obtain ⟨o, hget, hexp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  unfold lookupCopiesMap
  cases o with
  | none => simp [core.option.Option.expect] at hexp
  | some v =>
    simp only [core.option.Option.expect] at hexp
    cases Result.ok_injective hexp
    exact hget

private theorem select_loop_mem (mv : parse.views.ModuleViews) (t : term.Terms) (env1 : env.Environment)
    (display : U32) (copies : alloc.vec.Vec U32) :
    ∀ (ranks : Option (alloc.vec.Vec Usize)) (chosen : Option U32) (i : Usize)
      (r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic))
      (ranks' : Option (alloc.vec.Vec Usize)),
      parse.views.ModuleViews.select_loop mv t env1 display ranks copies chosen i =
        Result.ok (r, ranks') →
      (∀ c, chosen = some c → c ∈ copies.val) →
      ∀ c, r = core.result.Result.Ok (some c) → c ∈ copies.val := by
  partial_induct parse.views.ModuleViews.select_loop
  intro loop ih ranks chosen i r ranks' h hinv c hres
  dsimp only at h
  split at h
  · obtain ⟨c0, hc0raw, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hc0 : alloc.vec.Vec.index_usize copies i = Result.ok c0 := by
      simp only [alloc.vec.Vec.index_slice_index] at hc0raw
      exact hc0raw
    obtain ⟨i2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨b, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hmem : c0 ∈ copies.val := by
      obtain ⟨hbound, hval⟩ := Leap.Refinement.Models.vec_index_val hc0
      exact hval ▸ List.getElem_mem hbound
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte] at h
      cases chosen with
      | none =>
        exact ih ranks (some c0) i2 r ranks' h
          (fun c' hc' => by cases hc'; exact hmem) c hres
      | some prev =>
        obtain ⟨b1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        by_cases hb1 : b1 = true
        · simp only [hb1, ↓reduceIte] at h
          obtain ⟨b2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          by_cases hb2 : b2 = true
          · simp only [hb2, ↓reduceIte] at h
            obtain ⟨ranks1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
            iterate 4 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
            split at h
            · exact ih ranks1 (some c0) i2 r ranks' h
                (fun c' hc' => by cases hc'; exact hmem) c hres
            · exact ih ranks1 (some prev) i2 r ranks' h hinv c hres
          · simp only [hb2, ↓reduceIte] at h
            exact ih ranks (some c0) i2 r ranks' h
              (fun c' hc' => by cases hc'; exact hmem) c hres
        · simp only [hb1, ↓reduceIte] at h
          obtain ⟨b2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          by_cases hb2 : b2 = true
          · simp only [hb2, ↓reduceIte] at h
            exact ih ranks (some prev) i2 r ranks' h hinv c hres
          · simp only [hb2, ↓reduceIte] at h
            iterate 8 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hres
    · simp only [hb, ↓reduceIte] at h
      exact ih ranks chosen i2 r ranks' h hinv c hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hinv c (by injection hres)

/-- View helper V3c (`ModuleViews.select`): read-only deterministic selection of the visible copy
for one repeated display name `display`, using `subsumes` and `canonical_ranks`, preserving the
copy-membership arena bound from `RepViews.displayRouting`. -/
theorem select_one_sim {mv : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {display : U32} {ranks ranks' : Option (alloc.vec.Vec Usize)}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (hcopies : ∀ d cs, lookupCopiesMap mv.copies d = .ok (some cs) →
      ∀ h ∈ cs.val, h.val < arenaLen ev.names)
    (hcall : parse.views.ModuleViews.select mv t ev display ranks = .ok (r, ranks')) :
    ∀ chosen, r = .Ok (some chosen) → chosen.val < arenaLen ev.names := by
  unfold parse.views.ModuleViews.select at hcall
  obtain ⟨copies, hidx, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  have hlookup := copies_index_lookup hidx
  intro chosen hres
  exact hcopies display copies hlookup chosen
    (select_loop_mem mv t ev display copies ranks none 0#usize r ranks' hcall
      (fun c hc => by cases hc) chosen hres)

/-- The `select_all` loop returns its input views unchanged. -/
private theorem select_all_loop_frame (views : parse.views.ModuleViews) (terms : term.Terms)
    (environment : env.Environment) :
    ∀ (localMap : storage.Map U32 U32) (i : Usize) (ranks : Option (alloc.vec.Vec Usize))
      (result : Sum ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
        parse.views.ModuleViews) (parse.views.ModuleViews × storage.Map U32 U32)),
      parse.views.ModuleViews.select_all_loop views terms environment localMap i ranks =
        Result.ok result →
      (match result with
        | Sum.inl p => p.2 = views
        | Sum.inr q => q.1 = views) := by
  partial_induct parse.views.ModuleViews.select_all_loop
  intro loop ih localMap i ranks result call
  dsimp only at call
  obtain ⟨n, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  split at call
  · obtain ⟨display, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨pair, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨r, ranks1⟩ := pair
    cases r with
    | Err e => cases Result.ok_injective call; rfl
    | Ok val =>
      obtain ⟨local1, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      simp only [lift, bind_ok] at call
      exact ih local1 _ ranks1 _ call
  · cases Result.ok_injective call; rfl

/-- View helper V3 (`ModuleViews.select_all`): chains `select_one_sim` over `mv.repeated` without
mutating `t` or `env`, establishing deterministic `local` routing and `EqRouteImmutable`. -/
theorem select_all_sim {mv mv' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.views.ModuleViews.select_all mv t ev = .ok (r, mv')) :
    mv'.current = mv.current ∧ mv'.partial_definitions = mv.partial_definitions := by
  unfold parse.views.ModuleViews.select_all at hcall
  obtain ⟨localMap, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨result, hloop, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  have frame := select_all_loop_frame mv t ev localMap 0#usize none result hloop
  cases result with
  | inl p =>
    obtain ⟨status, after⟩ := p
    have frame' : after = mv := frame
    cases frame'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨rfl, rfl⟩
  | inr q =>
    obtain ⟨after, lm⟩ := q
    have frame' : after = mv := frame
    cases frame'
    dsimp only at hcall
    obtain ⟨n, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    split at hcall
    · simp only [lift, bind_ok] at hcall
      obtain ⟨i1, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨rfl, rfl⟩

/-- View helper V4 (`Input.enter_module_view`): chains V1 (`add_module`), V2 (`select_partial_axioms`),
and V3 (`select_all`), opening `views.current` and updating `RepM` on `.Ok ()`, and rolling back
`restore_partial_definitions` + `current := none` + `remove_last_module` cleanly on error without
poisoning `s` (`ArenasExtend s s' ∧ ArenasExtend s' s`). -/
theorem enter_module_view_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {imports : Slice U32} {partialAxioms : Slice (U32 × U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hcall : parse.views.Input.enter_module_view s modIdx modName imports partialAxioms = .ok (r, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧
    (r = .Ok () → ∃ k' g',
      s'.views.current.isSome = true ∧
      k'.entries = k.entries ∧ k'.artifacts = k.artifacts ∧
      k'.natives = k.natives ∧ k'.isRoot = k.isRoot ∧
      k'.marks = k.marks ∧ k'.failed = false ∧
      (∃ v, k'.view = some v ∧ v.module = UInt32.ofNat modIdx.val ∧
        (∀ o, o ∈ v.closure ↔ o = UInt32.ofNat modIdx.val ∨
          o ∈ Model.closureOf' k (imports.val.map fun x => UInt32.ofNat x.val)) ∧
        v.root = false) ∧
      (∀ maskPairs : List (Model.ModIdx × Model.Name),
        List.Forall₂ (DenotesPartialAxiom s) partialAxioms.val maskPairs →
        k'.masked = Model.maskOf k maskPairs) ∧
      RepM s' k' g' ctr) ∧
    (∀ err, r = .Err err → RepM s' k g ctr) := by
  sorry

/-- Step-level `Eq`-route immutability (`stateful-layer-m6.md` §5.1, `views.rs:451, 712, 717, 888`):
while a view remains open, any display name `` `Eq `` that already resolved to an installed visible
declaration `eqActual` in `s` still resolves to the exact same `eqActual` in `s'`. -/
def EqRoutePreserved (s s' : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  s.views.current.isSome → s'.views.current = s.views.current →
  ∀ eqDisp eqActual,
    DenotesName s eqDisp `Eq →
    parse.views.Input.visible_constant s eqDisp = .ok eqActual →
    (rows eqActual).isSome →
    parse.views.ModuleViews.visible s.views eqActual = .ok true →
    parse.views.Input.visible_constant s' eqDisp = .ok eqActual

/-- `Input::enter_root_view` simulates `KM.Step.enterRootView` / `enterRootViewRefused`. -/
theorem enter_root_view_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {imports : Slice U32} {partialAxioms : Slice (U32 × U32)}
    {axioms : List (Model.ModIdx × Model.Name)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hax : partialAxioms.val.length = axioms.length ∧
      ∀ (i : Nat) (p : U32 × U32) (q : Model.ModIdx × Model.Name),
        partialAxioms.val[i]? = some p → axioms[i]? = some q →
        DenotesPartialAxiom s p q)
    (hcall : parse.views.Input.enter_root_view s modIdx modName imports partialAxioms = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧ ArenasExtend s' s ∧
      Model.KM.Step blake3 k
        (.enterRootView (UInt32.ofNat modIdx.val) modStr
          (imports.val.map fun x => UInt32.ofNat x.val) axioms)
        (match r with | .Ok () => .ok | .Err _ => .err) k' ∧
      RepM s' k' g' ctr := by
  sorry

/-- View helper V5 (`Input.view_declaration_name` & `replay_declaration_name`): may intern a fresh
`_leap_copy` name (using `minted_prefix` / `relocate_minted_prefix`) and update `views.minted` /
`views.local` / `views.generation` without modifying `s.t` or `s.env.decls`. When `protect = true`
(an import root's `declaration_name`), protected/fixed names are relocated into copies; committed
and replayed native artifacts (`protect = false` + `check_relocation`) keep `Model.FixedNamesUnrelocated`.
Does not require `transaction_ready()`, so it preserves either `RepM` or `RepMFailed`, and keeps
any existing installed visible `Eq` route immutable (`EqRoutePreserved`). -/
theorem view_declaration_name_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32} {protect : Bool}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.view_declaration_name s n protect = .ok (ret, s')) :
    (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧
    ArenasExtend s s' ∧ EqRoutePreserved s s' g.rows := by
  sorry

/-- `Input::replay_declaration_name` (`view_declaration_name s n false`): used during artifact
directory replay (`decls.read_directory`). -/
theorem replay_declaration_name_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.replay_declaration_name s n = .ok (ret, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ EqRoutePreserved s s' g.rows := by
  sorry

/-- View naming call `declaration_name` (`view_declaration_name s n s.root`): valid on both
`RepM` and `RepMFailed` (no `transaction_ready()` guard), preserving `RepM`/`RepMFailed`,
`ArenasExtend`, and `EqRoutePreserved`. -/
theorem declaration_name_repM_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.declaration_name s n = .ok (ret, s')) :
    (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧
    ArenasExtend s s' ∧ EqRoutePreserved s s' g.rows := by
  sorry

/-- View naming call `display_name`: valid on both `RepM` and `RepMFailed`, may intern display
prefix names while preserving `RepM`/`RepMFailed` and `ArenasExtend`. -/
theorem display_name_repM_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.display_name s n = .ok (ret, s')) :
    (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧ ArenasExtend s s' := by
  sorry

private theorem visible_constant_val {s : parse.Input} {n ret : U32}
    (hcall : parse.views.Input.visible_constant s n = Result.ok ret) :
    ret = n ∨ ∃ h, lookupModU32 s.views.local n = Result.ok (some h) ∧ ret = h := by
  unfold parse.views.Input.visible_constant at hcall
  obtain ⟨i, hi, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  by_cases hlen : i = 0#usize
  · simp only [hlen, ↓reduceIte] at hcall
    exact Or.inl (Result.ok_injective hcall).symm
  · simp only [hlen, ↓reduceIte] at hcall
    obtain ⟨o, hget, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨o1, hcopied, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    have ho1 : o1 = o := (Result.ok_injective hcopied).symm
    rw [ho1] at hcall
    have hret : ret = core.option.Option.unwrap_or o n := (Result.ok_injective hcall).symm
    cases o with
    | none =>
      refine Or.inl ?_
      rw [hret]
      rfl
    | some v =>
      exact Or.inr ⟨v, hget, by rw [hret]; rfl⟩

private theorem visible_constant_bound {s : parse.Input} {n ret : U32}
    (hroute : ∀ d h, lookupModU32 s.views.local d = Result.ok (some h) →
      h.val < arenaLen s.env.names)
    (hcall : parse.views.Input.visible_constant s n = Result.ok ret) :
    n.val < arenaLen s.env.names → ret.val < arenaLen s.env.names := by
  intro hn
  rcases visible_constant_val hcall with h | ⟨h, hget, hr⟩
  · rw [h]; exact hn
  · rw [hr]; exact hroute n h hget

private theorem declared_val {s : parse.Input} {rows : U32 → Option env.Decl} (hrows : EnvRows s.env rows)
    {n : U32} {b : Bool} (hcall : parse.views.Input.declared s n = Result.ok b) :
    ∃ vis, parse.views.Input.visible_constant s n = Result.ok vis ∧
      ((rows vis = none ∧ b = false) ∨
       ((rows vis).isSome ∧ parse.views.ModuleViews.visible s.views vis = Result.ok b)) := by
  unfold parse.views.Input.declared at hcall
  obtain ⟨c, hvis, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨m, hdecls, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨bb, hck, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold storage.Map.contains_key at hck
  obtain ⟨o, hget, hck⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hck
  have hm : m = alloc.sync.Arc.deref s.env.decls := (Result.ok_injective hdecls).symm
  have hbb : bb = o.isSome := (Result.ok_injective hck).symm
  have hge : Leap.EndStatement.lookupDeclInMap s.env.decls c = Result.ok o := by
    unfold Leap.EndStatement.lookupDeclInMap
    rw [hm] at hget
    exact hget
  have ho : o = rows c :=
    (Result.ok_injective ((hrows.map c).symm.trans hge)).symm
  refine ⟨c, hvis, ?_⟩
  cases hsome : o.isSome with
  | false =>
    have hbb' : bb = false := by rw [hbb, hsome]
    have hon : o = none := by
      cases o with
      | none => rfl
      | some v => simp at hsome
    rw [hbb'] at hcall
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    exact Or.inl ⟨by rw [← ho, hon], (Result.ok_injective hcall).symm⟩
  | true =>
    have hbb' : bb = true := by rw [hbb, hsome]
    have hpos : (o.isSome) = true := hsome
    rw [hbb'] at hcall
    simp only [↓reduceIte] at hcall
    exact Or.inr ⟨by rw [ho] at hpos; exact hpos, hcall⟩

/-- Read-only view queries (`visible_constant`, `declared`, `repeated`, `view_generation`):
valid on both `RepM` and `RepMFailed`, do not mutate `s`, and reflect `RepPacked`/`RepViews`
(`declared` short-circuits to `false` when `g.rows vis = none`, otherwise evaluates `visible`,
`views.rs:826-829`). -/
theorem view_queries_repM_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr) :
    (∀ n ret, parse.views.Input.visible_constant s n = .ok ret →
      n.val < arenaLen s.env.names → ret.val < arenaLen s.env.names) ∧
    (∀ n b, parse.views.Input.declared s n = .ok b →
      ∃ vis, parse.views.Input.visible_constant s n = .ok vis ∧
        ((g.rows vis = none ∧ b = false) ∨
         ((g.rows vis).isSome ∧ parse.views.ModuleViews.visible s.views vis = .ok b))) := by
  by_cases hf : k.failed = true
  · have hrep' : RepMFailed s k g ctr := by simpa [hf] using hrep
    exact ⟨fun n ret hc hn =>
        visible_constant_bound (fun d h hl => hrep'.routingBounds.1 d h hl) hc hn,
      fun n b hc => declared_val hrep'.packed.envRows hc⟩
  · have hrep' : RepM s k g ctr := by simpa [hf] using hrep
    exact ⟨fun n ret hc hn =>
        visible_constant_bound (fun d h hl => (hrep'.views.displayRouting.2.1 d h hl).1) hc hn,
      fun n b hc => declared_val hrep'.packed.envRows hc⟩

/-- View helper V6a (`Input.check_quotient_member`): read-only verification that a quotient
primitive of `kind` (`ctor`/`lift`/`ind`) has the same module owner as its `Quot` type and is the
unique primitive of its kind for that `Quot` family (`Model.QuotUnique`). -/
theorem check_quotient_member_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {quot display : U32} {kind : Str}
    (hrep : RepM s k g ctr)
    (hcall : parse.views.Input.check_quotient_member s quot kind display = .ok (.Ok ())) :
    storage.packed.OwnerMap.owner s.views.owners quot = .ok s.views.current ∧
    parse.views.Input.quotient_member s quot kind display = .ok none := by
  sorry

/-- View helper V6b (`Input.check_quotient_members`): read-only verification of `Model.QuotUnique`
across all `Quot.mk`, `Quot.lift`, and `Quot.ind` buckets (called on `load_bootstrap_mapped`). -/
theorem check_quotient_members_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (hnou : Model.NoUnowned k)
    (hcall : parse.views.Input.check_quotient_members s = .ok (.Ok ())) :
    Model.QuotUnique k := by
  sorry

/-- View helper V7a (`Input.register_installed`): records newly installed declarations and
generated recursors in `views.{owners, copies, copy_of, local}` while preserving `ArenasExtend`
and `RepPacked`. -/
theorem register_installed_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {names types : Slice U32}
    (hp : RepPacked s rows)
    (hcall : parse.views.Input.register_installed s names types = .ok s') :
    ArenasExtend s s' ∧ RepPacked s' rows := by
  sorry

/-- View helper V7b (`Input.register_artifact_declaration`): registers one replayed artifact
declaration `(name, display)` in `views` without mutating `s.t` or `s.env`. -/
theorem register_artifact_declaration_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {nm disp : U32}
    (hp : RepPacked s rows)
    (hcall : parse.views.Input.register_artifact_declaration s nm disp = .ok s') :
    s'.t = s.t ∧ s'.env = s.env ∧ RepPacked s' rows := by
  sorry

/-! ### 3b. Session calls lifted to `RepM` / `RepMFailed` (`stateful-layer-m6.md` §5.2 V) -/

/-- Draw-explicit verbatim extraction of `parse.transaction.Input.checkpoint` (`Funs.lean:105941-105952`)
with the single `CHECKPOINTS`/`next_checkpoint` draw replaced by `drawAns`. -/
def checkpointWithDraw (drawAns : Option U64) (self : parse.Input) :
    Result ((core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let (r, self1) ← parse.Input.flush self
  match r with
  | core.result.Result.Ok _ =>
    parse.transaction.Input.checkpoint_after_flush self1 drawAns
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self1)

/-- Exact source pin for `checkpointWithDraw`: when the extracted `CHECKPOINTS`/`next_checkpoint`
draw returns `o`, `parse.transaction.Input.checkpoint` is identically `checkpointWithDraw o`. -/
theorem checkpoint_eq_checkpointWithDraw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.transaction.Input.checkpoint s = checkpointWithDraw o s := by
  simp only [parse.transaction.Input.checkpoint, checkpointWithDraw, hC, hN, bind_ok]
  exact rfl

/-- Lifted body-level `declareReply` simulation under `RepM`:
- on `.Ok ()`, steps `KM.Step.declareIdentical`, `declareNow`, or `declareDeferred` (establishing
  `Model.DeclareViewOK` against `k.view` and recording `owner := k.view.map (·.module)` in
  `views.owners` and `views.installed_blocks`), preserving `RepM` and `QuotEqNameM6` (which allows
  copy-named quotients and `IsEqName` equality resolution on an import root, while keeping exact
  `` `Eq `` on non-root inputs);
- on `.Err _`, handles both normal `transaction_result` refusal (`KM.Step.declareRefused` →
  `RepMFailed`) and import-root `root_declaration` early refusal (`KM.Step.sessionRefusedBefore`
  leaving `s'` unpoisoned and `RepM s' k g ctr` intact). -/
theorem declare_repM_body_sim {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  sorry

/-- Source-level corollary of `declare_repM_body_sim` at `deviceReply`. -/
theorem declare_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) :=
  declare_repM_body_sim hrep hinv hquot deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

/-- Lifted `parse.Input.flush` simulation under `RepM` (with `FlushWorkerContracts`): steps
`KM.Step.flush` / `flushRefused`, preserving `RepViews` and `RepMarksM`. -/
theorem flush_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.Input.flush s = .ok (r, s')) :
    ∃ k' g',
      Model.KM.Step blake3 k (.session .flush) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr) := by
  sorry

/-- Lifted `whnf_under` simulation under `RepM` (with `FlushWorkerContracts`). -/
theorem whnf_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.query.Input.whnf_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.whnf ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted `infer_under` simulation under `RepM` (with `FlushWorkerContracts`). -/
theorem infer_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.query.Input.infer_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.infer ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted `is_def_eq_under` simulation under `RepM` (with `FlushWorkerContracts`). -/
theorem is_def_eq_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.query.Input.is_def_eq_under s params a b n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ eq, r = .Ok eq →
        ∃ ps ta tb,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
          Model.KM.Step blake3 k (.session (.query (.defEq ps ta tb n.val))) (.answer (.flag eq)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted draw-explicit `checkpoint` simulation under `RepM`: flushes (via `hwork`), pushes a
session mark recording `k.view` and `k.masked` (`KM.Step.checkpoint`), and preserves `RepM` on
`.Ok cp` or `RepM`/`RepMFailed` on `.Err`. -/
theorem checkpoint_repM_sim {blake3 : List UInt8 → Model.Digest}
    {drawAns : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hdraw : ∀ o, drawAns = some o → ctr < o.val)
    (hcall : checkpointWithDraw drawAns s = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ cp, r = .Ok cp →
        drawAns = some cp.owner ∧ ctr' = cp.owner.val ∧
        Model.KM.Step blake3 k (.session .checkpoint) .ok k' ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        Model.KM.Step blake3 k (.session .checkpoint) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  sorry

/-- Lifted `commit_checkpoint` simulation under `RepM`: flushes (via `hwork`), verifies session
mark ownership and the `m.view = none → k.view = none` guard (`KM.Step.commit`), and preserves
`RepM` on `.Ok ()` or `RepM`/`RepMFailed` on `.Err`. `hkind` captures Rust's type-level separation
between session `Checkpoint` handles and opaque `ModuleCheckpoint` wrappers (provided at the call
site by `HostTokensM6OK`). -/
theorem commit_checkpoint_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hkind : s.transaction = some cp.owner →
      ∃ m ms sm srest, k.marks = m :: ms ∧ g.marks = sm :: srest ∧
        m.kind = .session ∧ sm.cp = cp)
    (hcall : parse.transaction.Input.commit_checkpoint s cp = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        Model.KM.Step blake3 k (.session .commit) .ok k' ∧
        RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.session .commit) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted `rollback` simulation under `RepM` / `RepMFailed`: rolls back an owned innermost
session mark (`KM.Step.rollback`), restoring `m.view`, `m.masked`, and `k.artifacts.filter`,
producing unpoisoned `RepM` on `.Ok ()` and leaving `s` untouched on `.Err`. -/
theorem rollback_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hkind : s.transaction = some cp.owner →
      ∃ m ms sm srest, k.marks = m :: ms ∧ g.marks = sm :: srest ∧
        m.kind = .session ∧ sm.cp = cp)
    (hcall : parse.transaction.Input.rollback s cp = .ok (r, s')) :
    ∃ k' g',
      (r = .Ok () →
        Model.KM.Step blake3 k (.session .rollback) .ok k' ∧
        RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.session .rollback) .err k' ∧ s' = s) := by
  sorry

/-! ### 4. Named simulation lemmas — A (Module artifacts: draw-explicit open/begin/import, rollback, W `commit_encodes`, R `import_realizes`) -/

/-- Draw-explicit verbatim extraction of `parse.artifact.Input.open_module_artifact`
(`Funs.lean:105956-106036`) with only its two `parse.transaction.Input.checkpoint` calls replaced
by `checkpointWithDraw draw₁` (outer `publication`) and `checkpointWithDraw draw₂` (inner `module`). -/
def openModuleArtifactDraw (draw₁ draw₂ : Option U64) (self : parse.Input)
    (module : parse.artifact.Module) (imports : parse.artifact.ResolvedImports) :
    Result ((core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← parse.transaction.Input.transaction_ready self
  match r with
  | core.result.Result.Ok _ =>
    let b ← parse.views.Input.in_module self
    if b
    then
      let e ←
        core.convert.IntoFrom.into
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
          "kernel artifact entry requires no active module")
      Result.ok (core.result.Result.Err e, self)
    else
      let o ← parse.views.Input.native_module_name self module.index
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) o (some
          module.name)
      if b1
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
            "kernel artifact entry requires its registered module name")
        Result.ok (core.result.Result.Err e, self)
      else
        let b2 ← parse.views.Input.has_unowned_declarations self
        if b2
        then
          let e ←
            core.convert.IntoFrom.into
              error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
              "kernel artifact input contains unowned declarations; import a bootstrap section first")
          Result.ok (core.result.Result.Err e, self)
        else
          let (r1, self1) ← checkpointWithDraw draw₁ self
          match r1 with
          | core.result.Result.Ok val =>
            let (r2, self2) ← checkpointWithDraw draw₂ self1
            match r2 with
            | core.result.Result.Ok checkpoint =>
              let s := alloc.vec.Vec.deref imports.direct
              let (r3, self3) ←
                parse.views.Input.enter_module_view self2 module.index
                  module.name s module.partial_axioms
              match r3 with
              | core.result.Result.Ok _ =>
                Result.ok (core.result.Result.Ok
                  {
                    module := checkpoint,
                    publication := val,
                    toolchain := module.toolchain
                  }, self3)
              | core.result.Result.Err error1 =>
                let (r4, self4) ←
                  parse.artifact.Input.rollback_module_artifact self3
                    {
                      module := checkpoint,
                      publication := val,
                      toolchain := module.toolchain
                    }
                match r4 with
                | core.result.Result.Ok _ =>
                  Result.ok (core.result.Result.Err error1, self4)
                | core.result.Result.Err e =>
                  Result.ok (core.result.Result.Err e, self4)
            | core.result.Result.Err error1 =>
              let (r3, self3) ← parse.transaction.Input.rollback self2 val
              match r3 with
              | core.result.Result.Ok _ =>
                Result.ok (core.result.Result.Err error1, self3)
              | core.result.Result.Err e =>
                Result.ok (core.result.Result.Err e, self3)
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self1)
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)

/-- Draw-explicit verbatim extraction of `parse.artifact.Input.begin_module_artifact`
(`Funs.lean:106424-106437`) with only `open_module_artifact` replaced by
`openModuleArtifactDraw draw₁ draw₂`. -/
def beginModuleArtifactDraw (draw₁ draw₂ : Option U64) (self : parse.Input)
    (module : parse.artifact.Module) :
    Result ((core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← parse.Input.ensure_publishes self
  match r with
  | core.result.Result.Ok _ =>
    let r1 ← parse.artifact.Module.resolve_imports module self
    match r1 with
    | core.result.Result.Ok val =>
      openModuleArtifactDraw draw₁ draw₂ self module val
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)

/-- Draw-explicit verbatim extraction of `parse.artifact.Input.import_hashed_artifact`
(`Funs.lean:106245-106329`) with only `open_module_artifact` replaced by
`openModuleArtifactDraw draw₁ draw₂`. -/
def importHashedArtifactDraw {H : Type _} (SectionHasherInst : parse.artifact.SectionHasher H)
    (draw₁ draw₂ : Option U64) (self : parse.Input) (module : parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize) (hasher : H) :
    Result ((core.result.Result parse.artifact.manifest.Provenance
      (error_ast.Error error.Diagnostic)) × parse.Input) := do
  let a ← SectionHasherInst.hash hasher bytes
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a expected_hash
  if b
  then
    let e ←
      core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
        "kernel artifact section hash mismatch")
    Result.ok (core.result.Result.Err e, self)
  else
    let r ← parse.artifact.Module.resolve_imports module self
    match r with
    | core.result.Result.Ok val =>
      let reader ← parse.artifact.wire.Reader.new bytes
      let s := alloc.vec.Vec.deref val.modules
      let (r1, reader1) ← parse.artifact.manifest.read reader module s
      match r1 with
      | core.result.Result.Ok val1 =>
        let (r2, self1) ←
          openModuleArtifactDraw draw₁ draw₂ self module val
        match r2 with
        | core.result.Result.Ok val2 =>
          let (result, self2) ← parse.artifact.replay self1 reader1 module val1
          match result with
          | core.result.Result.Ok result1 =>
            let (rows, addresses) := result1
            let (r3, self3) ←
              parse.artifact.Input.commit_artifact_checkpoint self2 val2.module
            match r3 with
            | core.result.Result.Ok _ =>
              let s1 := alloc.vec.Vec.deref addresses
              let installed_rows ←
                parse.artifact.InstalledRows.from_owned self3 rows s1
              let a1 ←
                alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from
                  module.name
              let a2 ←
                lift (alloc.sync.Arc.new
                  ({
                     «name» := a1,
                     hash := expected_hash,
                     toolchain := module.toolchain,
                     provenance := val1,
                     direct := val.direct,
                     rows := installed_rows
                   } : parse.artifact.Installed))
              let m ←
                storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                  PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
                  self3.views.artifacts module.index a2
              let (r4, self4) ←
                parse.artifact.Input.commit_artifact_checkpoint
                  { self3 with views := { self3.views with artifacts := m } }
                  val2.publication
              match r4 with
              | core.result.Result.Ok _ => Result.ok (r1, self4)
              | core.result.Result.Err e =>
                Result.ok (core.result.Result.Err e, self4)
            | core.result.Result.Err error1 =>
              let (r4, self4) ←
                parse.transaction.Input.rollback self3 val2.publication
              match r4 with
              | core.result.Result.Ok _ =>
                Result.ok (core.result.Result.Err error1, self4)
              | core.result.Result.Err e =>
                Result.ok (core.result.Result.Err e, self4)
          | core.result.Result.Err error1 =>
            let (r3, self3) ←
              parse.artifact.Input.rollback_module_artifact self2 val2
            match r3 with
            | core.result.Result.Ok _ =>
              Result.ok (core.result.Result.Err error1, self3)
            | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self3)
        | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self1)
      | core.result.Result.Err _ => Result.ok (r1, self)
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)

/-- Draw-explicit verbatim extraction of `parse.artifact.io.Input.import_module_artifact`
(`Funs.lean:106334-106342`). -/
def importModuleArtifactDraw (draw₁ draw₂ : Option U64) (self : parse.Input)
    (module : parse.artifact.Module) (bytes : Slice Std.U8)
    (expected_hash : Array Std.U8 32#usize) :
    Result ((core.result.Result parse.artifact.manifest.Provenance
      (error_ast.Error error.Diagnostic)) × parse.Input) :=
  importHashedArtifactDraw parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
    draw₁ draw₂ self module bytes expected_hash ()

/-- Exact source pins for the four artifact draw-explicit functions: when the extracted
`CHECKPOINTS`/`next_checkpoint` draw returns `o`, each source function equals its `*Draw o o`
transcription identically. -/
theorem open_module_artifact_eq_draw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (imps : parse.artifact.ResolvedImports)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.Input.open_module_artifact s m imps =
      openModuleArtifactDraw o o s m imps := by
  simp only [parse.artifact.Input.open_module_artifact, openModuleArtifactDraw,
    parse.transaction.Input.checkpoint, checkpointWithDraw, hC, hN, bind_ok]
  exact rfl

theorem begin_module_artifact_eq_draw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.Input.begin_module_artifact s m =
      beginModuleArtifactDraw o o s m := by
  simp only [parse.artifact.Input.begin_module_artifact, beginModuleArtifactDraw,
    parse.artifact.Input.open_module_artifact, openModuleArtifactDraw,
    parse.transaction.Input.checkpoint, checkpointWithDraw, hC, hN, bind_ok]
  exact rfl

theorem import_hashed_artifact_eq_draw {H : Type _}
    (inst : parse.artifact.SectionHasher H)
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize) (hasher : H)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.Input.import_hashed_artifact inst s m bytes expected_hash hasher =
      importHashedArtifactDraw inst o o s m bytes expected_hash hasher := by
  simp only [parse.artifact.Input.import_hashed_artifact, importHashedArtifactDraw,
    parse.artifact.Input.open_module_artifact, openModuleArtifactDraw,
    parse.transaction.Input.checkpoint, checkpointWithDraw, hC, hN, bind_ok]
  exact rfl

theorem import_module_artifact_eq_draw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.io.Input.import_module_artifact s m bytes expected_hash =
      importModuleArtifactDraw o o s m bytes expected_hash := by
  simp only [parse.artifact.io.Input.import_module_artifact, importModuleArtifactDraw,
    parse.artifact.Input.import_hashed_artifact, importHashedArtifactDraw,
    parse.artifact.Input.open_module_artifact, openModuleArtifactDraw,
    parse.transaction.Input.checkpoint, checkpointWithDraw, hC, hN, bind_ok]
  exact rfl

/-- A declaration is not a `BootstrapInductive` stand-in (`Kind::Axiom` with
`Identity::Inductive { unsafe_: true }`, `artifact/decls.rs:52-55`). -/
def NotBootstrapInductiveDecl (d : env.Decl) : Prop :=
  ¬ (d.kind = .Axiom ∧
    ∃ np ni cs all nst rec refl, d.identity = some (.Inductive np ni cs all nst rec refl true))

/-- Draw-explicit `begin_module_artifact` flushes pending jobs (via `hwork`), opens the paired
`(modOuter, modInner)` checkpoints (`publication` at `draw₁`, `module` at `draw₂`), enters `M`'s
view, and simulates `KM.Step.beginModule` / `beginModuleRefused*`. -/
theorem begin_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : beginModuleArtifactDraw draw₁ draw₂ s rawMod = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        draw₁ = some mcp.publication.owner ∧ draw₂ = some mcp.module.owner ∧
        ctr' = mcp.module.owner.val ∧
        Model.KM.Step blake3 k (.beginModule M) .ok k' ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        Model.KM.Step blake3 k (.beginModule M) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  sorry

/-- `rollback_module_artifact` rolls back both `modInner` and `modOuter` checkpoints, restoring
unpoisoned `RepM` at `mOut.len` (from either `RepM` or `RepMFailed`) and simulating
`KM.Step.rollbackModule` / `rollbackModuleRefused`. `hkind` ties an owned `mcp.module.owner` to the
top paired `(modInner, modOuter)` checkpoints (`HostTokensM6OK`). -/
theorem rollback_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hkind : s.transaction = some mcp.module.owner →
      ∃ mIn mOut ms smIn smOut srest,
        k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
        mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
        smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hcall : parse.artifact.Input.rollback_module_artifact s mcp = .ok (r, s')) :
    ∃ k' g',
      (r = .Ok () →
        Model.KM.Step blake3 k .rollbackModule .ok k' ∧ RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k .rollbackModule .err k' ∧ s' = s) := by
  sorry

/-- Commit-side helper: `commit_artifact_checkpoint` on the active owned checkpoint `cp` flushes
(via `hwork`) and commits `cp`, or on error rolls back `cp` cleanly without leaving the input
poisoned. -/
theorem commit_artifact_checkpoint_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hown : ∃ m, g.marks.head? = some m ∧ m.cp = cp)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hcall : parse.artifact.Input.commit_artifact_checkpoint s cp = .ok (r, s')) :
    (r = .Ok () → ArenasExtend s s' ∧ k.toK.FlushOK) ∧
    (∀ err, r = .Err err → s'.transaction_failed = false) := by
  sorry

private theorem option_shared_eq_true {o : Option U32} {x : U32}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU32) o (some x) = Result.ok true) :
    o = some x := by
  cases o <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqU32.eq]

private theorem option_arcstr_ne_false {o : Option Str} {x : Str}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) o (some x) = Result.ok false) :
    o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  cases o <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqShared.eq, Str.Insts.CoreCmpPartialEqStr.eq]

private theorem forall₂_flip {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ (fun b a => R a b) ys xs := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons hr ih

private theorem forall₂_map_right {α β γ : Type} {R : α → γ → Prop} {f : β → γ}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun x y => R x (f y)) xs ys) : List.Forall₂ R xs (ys.map f) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons hr ih

private theorem mapGet_lookupArtifact
    (m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)) (key : U32) :
    Layered.Check.moduleMapGet m key = lookupArtifactMap m key :=
  rfl

set_option maxHeartbeats 1200000 in
-- `RepViews.artifactsMatch` unfolds several large record projections in one goal.
private theorem directImportAt_to_sim {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} (hv : RepViews s k rows)
    {tc : Array Std.U8 32#usize} {M : Model.ModuleArg} (htool : digestOfArray tc = M.toolchain)
    {request : parse.artifact.manifest.Import} {art : alloc.sync.Arc parse.artifact.Installed}
    (h : Layered.Check.ModuleCodec.DirectImportAt s tc request art) :
    ∃ (idx32 : U32) (mArt : Model.Installed),
      UInt32.ofNat idx32.val = UInt32.ofNat request.module.val ∧
      lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
      k.artifactOf (UInt32.ofNat request.module.val) = some mArt ∧
      strToUTF8? art.«name» = some mArt.name ∧
      digestOfArray art.hash = mArt.hash ∧ mArt.hash = digestOfArray request.hash ∧
      digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain := by
  obtain ⟨hget, hhash, htc⟩ := h
  have hget' : lookupArtifactMap s.views.artifacts request.module = .ok (some art) := by
    rw [← mapGet_lookupArtifact]; exact hget
  obtain ⟨o, ho, hsome, hmatch⟩ := hv.artifactsMatch request.module
  rw [hget'] at ho
  have hone : o = some art := (Result.ok_injective ho).symm
  subst hone
  have hisSome : (some art : Option (alloc.sync.Arc parse.artifact.Installed)).isSome = true := rfl
  have hnotnone : k.artifactOf (UInt32.ofNat request.module.val) ≠ none := by
    intro hnn
    have := hsome.mp hisSome
    rw [hnn] at this
    simp at this
  cases hk : k.artifactOf (UInt32.ofNat request.module.val) with
  | none => exact absurd hk hnotnone
  | some mArt =>
    obtain ⟨hnm, hhashEq, htcEq, -, -, -, -⟩ := hmatch art mArt rfl hk
    have hhash' : art.hash = request.hash := by simpa only [alloc.sync.Arc.deref] using hhash
    have htc' : art.toolchain = tc := by simpa only [alloc.sync.Arc.deref] using htc
    refine ⟨request.module, mArt, rfl, hget', rfl, hnm, hhashEq, ?_, htcEq, ?_⟩
    · rw [← hhashEq, hhash']
    · rw [← htcEq, htc', htool]

set_option maxHeartbeats 2000000 in
-- Unfolds `artifact_commit_imports` and `RepM`/`RepViews` projections for all direct imports.
/-- Commit-side helper: `artifact_commit_imports` is read-only and verifies `views.current = some M.index`,
`native_module_name M.index = some M.name`, and `imports.direct = views.direct_imports`. -/
theorem artifact_commit_imports_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    (hrep : RepM s k g ctr)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (himpEq : rawMod.imports.val.map (fun imp => (UInt32.ofNat imp.module.val, digestOfArray imp.hash)) =
      M.imports)
    (hcall : parse.artifact.Input.artifact_commit_imports s rawMod = .ok (.Ok imports)) :
    k.nativeNameOf M.index = some M.name ∧
    (∃ v, k.view = some v ∧ v.module = M.index) ∧
    s.views.direct_imports.val = imports.direct.val ∧
    imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
    List.Forall₂
      (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
        ∃ (idx32 : U32) (mArt : Model.Installed),
          UInt32.ofNat idx32.val = imp.1 ∧
          lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
          k.artifactOf imp.1 = some mArt ∧
          strToUTF8? art.«name» = some mArt.name ∧
          digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
          digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
      imports.modules.val M.imports := by
  unfold parse.artifact.Input.artifact_commit_imports at hcall
  obtain ⟨cur, hcur, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases cur with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hcall
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    exact absurd (Result.ok_injective hcall) (by intro h; cases h)
  | true =>
    simp only [ite_true] at hcall
    obtain ⟨o, hnat, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨b1, hb1, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases b1 with
    | true =>
      simp only [ite_true] at hcall
      obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      exact absurd (Result.ok_injective hcall) (by intro h; cases h)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hcall
      obtain ⟨r, hres, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases r with
      | Err e => exact absurd (Result.ok_injective hcall) (by intro h; cases h)
      | Ok val =>
        obtain ⟨b2, hb2, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        cases b2 with
        | true =>
          simp only [ite_true] at hcall
          obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          exact absurd (Result.ok_injective hcall) (by intro h; cases h)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hcall
          have hval : val = imports := by
            have := Result.ok_injective hcall
            simpa using this
          subst hval
          have hsome : ∃ c, s.views.current = some c ∧
              lookupModU32 s.views.modules rawMod.index = .ok (some c) := by
            cases hact : s.views.current with
            | none =>
              simp only [parse.views.Input.current_module_is, core.option.Option.is_some_and, hact,
                Result.ok.injEq, Bool.false_eq_true] at hcur
            | some c =>
              refine ⟨c, rfl, ?_⟩
              simp only [parse.views.Input.current_module_is, core.option.Option.is_some_and, hact]
                at hcur
              obtain ⟨o2, hget2, heq2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcur
              rw [option_shared_eq_true heq2] at hget2
              exact hget2
          obtain ⟨curOrd, hcurrent, hmodGet⟩ := hsome
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · obtain ⟨o', hnat', hbind⟩ := hrep.views.nativesByIdx rawMod.index
            have ho : o = some rawMod.«name» := option_arcstr_ne_false hb1
            have ho' : o' = o := by
              rw [hnat] at hnat'
              exact (Result.ok_injective hnat').symm
            rw [ho', ho] at hbind
            simp only [Option.bind_some] at hbind
            rw [hname] at hbind
            rw [← hidx]
            exact hbind.symm
          · have hne : k.view ≠ none := by
              intro hv
              have hnn := hrep.views.viewMatch.1
              rw [hcurrent] at hnn
              exact absurd (hnn.mpr hv) (by simp)
            cases hk : k.view with
            | none => exact absurd hk hne
            | some v =>
              refine ⟨v, rfl, ?_⟩
              obtain ⟨curOrd2, idx, hcur2, hidx2, hmod2, -⟩ := hrep.views.viewMatch.2.2.1 v hk
              rw [hcurrent] at hcur2
              injection hcur2 with hcur3
              subst hcur3
              have hinj := (hrep.views.registryMatch.2.2.2.2.2.2.1 idx rawMod.index curOrd curOrd
                hmod2 hmodGet).1
              have hidxEq : idx = rawMod.index := hinj.mp rfl
              rw [← hidx2, hidxEq, hidx]
          · have hdirval := Layered.Check.vec_u32_ne_false hb2
            exact hdirval.symm
          · have hres' := Layered.Check.ModuleCodec.resolve_imports_at hres
            obtain ⟨hdir, -⟩ := hres'
            rw [hdir, List.map_map, ← himpEq, List.map_map]
            rfl
          · have hres' := Layered.Check.ModuleCodec.resolve_imports_at hres
            obtain ⟨-, hmods⟩ := hres'
            rw [← himpEq]
            have hstep : List.Forall₂
                (fun (art : alloc.sync.Arc parse.artifact.Installed)
                    (imp : parse.artifact.manifest.Import) =>
                  ∃ (idx32 : U32) (mArt : Model.Installed),
                    UInt32.ofNat idx32.val = UInt32.ofNat imp.module.val ∧
                    lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
                    k.artifactOf (UInt32.ofNat imp.module.val) = some mArt ∧
                    strToUTF8? art.«name» = some mArt.name ∧
                    digestOfArray art.hash = mArt.hash ∧ mArt.hash = digestOfArray imp.hash ∧
                    digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
                val.modules.val rawMod.imports.val :=
              (forall₂_flip hmods).imp (fun art imp h => directImportAt_to_sim hrep.views htool h)
            exact forall₂_map_right hstep

/-- Resolve one wire declaration reference `(slot, index)` against own-module handle table
`ownNames` and `enc.imported` (`artifact/mod.rs:410-449`, `arena.rs:95-130`). -/
def EncoderResolvesDecl (enc : parse.artifact.arena.Encoder) (ownNames : List U32)
    (row : parse.artifact.wire.Row) (h : U32) : Prop :=
  (row.slot = parse.artifact.wire.SELF_SLOT ∧
    ownNames[row.index.val]? = some h) ∨
  (∃ art, enc.imported.val[row.slot.val]? = some art ∧
    storage.packed.MappedArtifactRows.declaration art.rows
      ⟨BitVec.ofNat System.Platform.numBits row.index.val⟩ = .ok (some h))

/-- Every declaration reference inside `st : Model.STerm` resolves either to an own row
`< ownNames.length` or to a currently allocated import slot `< enc.imported.val.length` and an
existing row in that slot's `MappedArtifactRows`. Extending `enc.imported` / `deps` on fresh slots
therefore preserves `st.inst ownFn deps`. -/
def STermRefsAllocated (enc : parse.artifact.arena.Encoder) (ownNames : List U32) :
    Model.STerm → Prop
  | .bound _ | .sort _ | .natLit _ | .strLit _ => True
  | .const r _ =>
      match r with
      | .self i => i < ownNames.length
      | .dep slot row => ∃ art h, ∃ i : Usize, enc.imported.val[slot]? = some art ∧
          i.val = row ∧ storage.packed.MappedArtifactRows.declaration art.rows i = .ok (some h)
  | .app f a => STermRefsAllocated enc ownNames f ∧ STermRefsAllocated enc ownNames a
  | .lam d b | .pi d b => STermRefsAllocated enc ownNames d ∧ STermRefsAllocated enc ownNames b
  | .letE ty v b =>
      STermRefsAllocated enc ownNames ty ∧ STermRefsAllocated enc ownNames v ∧
      STermRefsAllocated enc ownNames b
  | .proj r _ subj =>
      (match r with
      | .self i => i < ownNames.length
      | .dep slot row => ∃ art h, ∃ i : Usize, enc.imported.val[slot]? = some art ∧
          i.val = row ∧ storage.packed.MappedArtifactRows.declaration art.rows i = .ok (some h)) ∧
      STermRefsAllocated enc ownNames subj

/-- Post-inner-commit, pre-publication view invariant for encoding module `M`:
after `commit_hashed_artifact` commits the inner module checkpoint, `s.views.current = none`
(`k.view = none`) while `M.index` remains registered in `s.views.modules` / `s.views.closures`
with its captured closure `M.index :: closureOf' k (M.imports.map Prod.fst)` until `register_artifact`
inserts `M`'s published artifact into `s.views.artifacts`. -/
structure RepViewsPrePublish (s : parse.Input) (k : Model.KM) (M : Model.ModuleArg)
    (rows : U32 → Option env.Decl) : Prop where
  rootFlag : s.root = k.isRoot
  viewClosed : s.views.current = none ∧ k.view = none
  pendingUnpublished : k.artifactOf M.index = none
  nativesByIdx : ∀ idx : U32,
    ∃ o, parse.views.Input.native_module_name s idx = .ok o ∧
      o.bind strToUTF8? = k.nativeNameOf (UInt32.ofNat idx.val)
  nativesByName : ∀ (raw : Str) (nm : String), strToUTF8? raw = some nm →
    ∃ o, parse.views.Input.native_module_index s raw = .ok o ∧
      o.map (fun i => UInt32.ofNat i.val) = k.nativeIdxOf nm
  artifactsMatch :
    ∀ idx : U32,
      (lookupArtifactMap s.views.artifacts idx = .ok none ∧
        k.artifactOf (UInt32.ofNat idx.val) = none) ∨
      (∃ rawArt art,
        lookupArtifactMap s.views.artifacts idx = .ok (some rawArt) ∧
        k.artifactOf (UInt32.ofNat idx.val) = some art ∧
        InstalledArtifactMatches s rawArt art)
  registryMatch :
    s.views.names.len = s.views.closures.len ∧
    s.views.parents.len = s.views.closures.len ∧
    s.views.identities.len = s.views.closures.len ∧
    (∃ n, Layered.Session.mapLen s.views.artifacts = .ok n ∧ n.val = k.artifacts.length) ∧
    (∃ n, Layered.Session.mapLen s.views.modules = .ok n ∧ n.val = k.artifacts.length + 1) ∧
    (∀ idx : U32,
      (∃ ord : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
        ord.val < s.views.closures.len.val) ↔
      ((k.artifactOf (UInt32.ofNat idx.val)).isSome ∨ UInt32.ofNat idx.val = M.index)) ∧
    (∀ idx₁ idx₂ ord₁ ord₂ : U32,
      lookupModU32 s.views.modules idx₁ = .ok (some ord₁) →
      lookupModU32 s.views.modules idx₂ = .ok (some ord₂) →
      (ord₁ = ord₂ ↔ idx₁ = idx₂) ∧
      (parse.views.ModuleViews.includes s.views ord₁ ord₂ = .ok true ↔
        if UInt32.ofNat idx₁.val = M.index then
          UInt32.ofNat idx₂.val = M.index ∨
            UInt32.ofNat idx₂.val ∈ Model.closureOf' k (M.imports.map Prod.fst)
        else
          UInt32.ofNat idx₂.val ∈ Model.closureOfAt k (UInt32.ofNat idx₁.val))) ∧
    (∀ (idx ord : U32) (art : Model.Installed),
      lookupModU32 s.views.modules idx = .ok (some ord) →
      k.artifactOf (UInt32.ofNat idx.val) = some art →
      ∃ rawNm,
        storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s.views.names ⟨BitVec.ofNat System.Platform.numBits ord.val⟩ = .ok (some rawNm) ∧
        strToUTF8? rawNm = some art.name ∧
        lookupStrU32 s.views.ordinals_by_name rawNm = .ok (some ord))
  ownersMatch :
    (parse.views.Input.has_unowned_declarations s = .ok false ↔ Model.NoUnowned k) ∧
    ∀ h raw r, rows h = some raw → DenotesRow s raw r →
      ∃ o, storage.packed.OwnerMap.owner s.views.owners h = .ok o ∧
        (o = none ↔ k.ownerOf r.name = none) ∧
        (∀ ord, o = some ord →
          ∃ idx : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
            k.ownerOf r.name = some (UInt32.ofNat idx.val))
  effectiveForward : ∀ h raw, rows h = some raw →
    ∃ r ∈ k.effectiveRows, DenotesRow s raw r
  effectiveBackward : ∀ r ∈ k.effectiveRows,
    ∃ h raw, DenotesName s h r.name ∧ rows h = some raw ∧ DenotesRow s raw r
  fixedUnrelocated : Model.FixedNamesUnrelocated k
  writerDisplay : WriterFixedCopyDisplay s k M.index rows

/-- Model-level pre-publication state relation: `k` is the post-inner-commit state obtained from a
valid (`KM.Inv`) pre-commit state `kPre` whose active view is `M` and whose top two marks are
`(modInner, modOuter)`, after closing the inner module checkpoint (clearing `view` and `masked`
while keeping `kPre.flushed.entries`, `kPre.artifacts`, `kPre.natives`, and the outer publication
mark `mOut :: ms`). Used by `write_block_encodes` and `artifact_encode_sim` so `KM.Inv` is held
on the reachable pre-commit state rather than the transient post-inner-commit state. -/
def PrePublishInv (k : Model.KM) (M : Model.ModuleArg) : Prop :=
  ∃ (kPre : Model.KM) (v : Model.View) (mIn mOut : Model.Mark) (ms : List Model.Mark),
    Model.KM.Inv kPre ∧
    kPre.failed = false ∧
    kPre.view = some v ∧ v.module = M.index ∧ v.root = false ∧
    (∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf kPre M) ∧
    kPre.toK.FlushOK ∧
    kPre.marks = mIn :: mOut :: ms ∧
    mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
    mIn.view = none ∧ mIn.masked = [] ∧
    k = { kPre.flushed with view := none, masked := [], marks := mOut :: ms }

/-- Post-inner-commit, pre-publication simulation relation for `commit_hashed_artifact`:
same as `RepM` except `RepViewsPrePublish` tracks `M.index`'s committed ordinal and captured
closure before `register_artifact` publishes `M`'s artifact. -/
structure RepMPrePublish (s : parse.Input) (k : Model.KM) (M : Model.ModuleArg)
    (g : RepGhost) (ctr : Nat) : Prop where
  notFailed : s.transaction_failed = false ∧ k.failed = false
  packed : RepPacked s g.rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE g.rows
  views : RepViewsPrePublish s k M g.rows
  marks : RepMarksM s k g ctr
  caches : RepCaches s g
  jobs : RepJobs s k.toK g

/-- Taking the writer's blocks and committing its inner checkpoint preserves artifact lookups and
the captured block rows. Masked rows are restored to their saved declarations. On success the
encoder receives the pre-publication representation. On either result, rolling back the outer
publication checkpoint restores the represented input. -/
theorem commit_module_inner_for_encode_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hnative : k.nativeNameOf M.index = some M.name)
    (hview : ∃ v, k.view = some v ∧ v.module = M.index ∧ v.root = false ∧
      (∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf k M))
    (hmarks : k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
      mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
      mIn.view = none ∧ mIn.masked = [] ∧
      smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hcall : parse.artifact.Input.commit_artifact_checkpoint
      { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
      mcp.module = .ok (r, s')) :
    (r = .Ok () →
      let k' : Model.KM := { k.flushed with view := none, masked := [], marks := mOut :: ms }
      ∃ g',
        k.toK.FlushOK ∧
        ArenasExtend s s' ∧
        (∀ h, (∀ d ∈ s.views.partial_definitions.val, d.«name» ≠ h) →
          g'.rows h = g.rows h) ∧
        (∀ d ∈ s.views.partial_definitions.val, g'.rows d.«name» = some d) ∧
        (∀ blk ∈ s.views.installed_blocks.val, ∀ h ∈ blk.val, g'.rows h = g.rows h) ∧
        g'.marks = smOut :: srest ∧
        (∀ i : U32, lookupArtifactMap s'.views.artifacts i =
          lookupArtifactMap s.views.artifacts i) ∧
        PrePublishInv k' M ∧
        RepMPrePublish s' k' M g' ctr ∧
        List.Forall₂
          (fun blk e => List.Forall₂ (fun h r => DenotesName s' h r.name) blk.val e.wireRows)
          s.views.installed_blocks.val (k'.entries.filter (·.owner == some M.index)) ∧
        (∀ (sf : parse.Input) (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
          parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf) →
          rr = .Ok () ∧
          ∃ gf, gf.marks = srest ∧
            RepM sf
              { k with
                entries := k.entries.take mOut.len
                marks := ms
                artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mOut.len)
                failed := false
                view := mOut.view
                masked := mOut.masked } gf ctr)) ∧
    (∀ err, r = .Err err →
      s'.transaction_failed = false ∧
      ∀ (sf : parse.Input) (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf) →
        rr = .Ok () ∧
        ∃ gf, gf.marks = srest ∧
          RepM sf
            { k with
              entries := k.entries.take mOut.len
              marks := ms
              artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mOut.len)
              failed := false
              view := mOut.view
              masked := mOut.masked } gf ctr) := by
  sorry

/-- Semantic invariant of an artifact `arena.Encoder` building a section for module `M` from the
post-inner-commit, pre-publication state `k` (`RepMPrePublish`, after `commit_hashed_artifact` has
captured imports and blocks and committed the inner module checkpoint) over own-module declaration
handles `ownNames` (`stateful-layer-m6.md` §5.2 W, `arena.rs:46-280`):
- `enc.addresses = none` (`Encoder::new`, not `Encoder::for_address`), `enc.module` matches
  `M.index`, `k.view = none`, and `enc.input` satisfies `RepMPrePublish` at `(k, M)`;
- `ownNames.Nodup`, and every `ownNames[i]` is pre-seeded in `enc.declarations` at `Row.local i`;
- `enc.imported` holds distinct registered artifacts from `enc.input.views.artifacts` in
  `closureOf' k (M.imports.map Prod.fst)` matching `k.artifactOf` (including their exact row
  tables), and all encoder caches agree with `ownNames`, `enc.imported`, and `enc.rows`;
- `enc.rows.{names,levels,terms}` and `enc.{names,levels,terms}` decode via `ModuleWire` +
  `Model.decode{Name,Level,Term}Table` (`SELF_SLOT`-only) to the exact denotations of `enc.rows`
  under `ownFn` and `deps`, with every encoded term referencing only currently allocated slots. -/
structure EncoderStateOK (enc : parse.artifact.arena.Encoder) (k : Model.KM) (M : Model.ModuleArg)
    (g : RepGhost) (ctr : Nat) (ownNames : List U32)
    (ownFn : Nat → Model.Name) (deps : Nat → Nat → Model.Name) : Prop where
  addrNone : enc.addresses = none
  modEq : UInt32.ofNat enc.module.val = M.index
  viewClosed : k.view = none
  importsInstalled : ∀ imp ∈ M.imports,
    ∃ mArt, k.artifactOf imp.1 = some mArt ∧ mArt.hash = imp.2 ∧ mArt.toolchain = M.toolchain
  repInput : RepMPrePublish enc.input k M g ctr
  ownNodup : ownNames.Nodup
  ownDen : ∀ i h, ownNames[i]? = some h → DenotesName enc.input h (ownFn i)
  ownSeeded : ∀ i h, ownNames[i]? = some h →
    KernelModel.FiniteMap.lookup enc.declarations.contents h =
      some ⟨parse.artifact.wire.SELF_SLOT, ⟨BitVec.ofNat 32 i⟩⟩
  declsCacheOK : ∀ h row,
    KernelModel.FiniteMap.lookup enc.declarations.contents h = some row →
    EncoderResolvesDecl enc ownNames row h
  importedValid : ∀ (slot : Nat) (art : parse.artifact.Installed),
    enc.imported.val[slot]? = some art →
    ∃ (idx32 : U32) (mArt : Model.Installed),
      UInt32.ofNat idx32.val ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
      lookupArtifactMap enc.input.views.artifacts idx32 = .ok (some art) ∧
      k.artifactOf (UInt32.ofNat idx32.val) = some mArt ∧
      strToUTF8? art.«name» = some mArt.name ∧
      digestOfArray art.hash = mArt.hash ∧
      digestOfArray art.toolchain = mArt.toolchain ∧
      ∀ (i : Usize) (h : U32),
        storage.packed.MappedArtifactRows.declaration art.rows i = .ok (some h) →
        DenotesName enc.input h (deps slot i.val)
  importedNodup :
    (enc.imported.val.filterMap fun art => strToUTF8? art.«name»).Nodup
  importSlotsOK : ∀ modIdx slot,
    KernelModel.FiniteMap.lookup enc.import_slots.contents modIdx = some slot →
    ∃ art, enc.imported.val[slot.val]? = some art ∧
      lookupArtifactMap enc.input.views.artifacts modIdx = .ok (some art) ∧
      ∃ mArt, k.artifactOf (UInt32.ofNat modIdx.val) = some mArt ∧
        strToUTF8? art.«name» = some mArt.name
  importSlotsComplete : ∀ (slot : Nat) (art : parse.artifact.Installed),
    enc.imported.val[slot]? = some art →
    ∃ modIdx : U32,
      UInt32.ofNat modIdx.val ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
      lookupArtifactMap enc.input.views.artifacts modIdx = .ok (some art) ∧
      KernelModel.FiniteMap.lookup enc.import_slots.contents modIdx =
        some ⟨BitVec.ofNat 32 slot⟩ ∧
      ∃ mArt, k.artifactOf (UInt32.ofNat modIdx.val) = some mArt ∧
        strToUTF8? art.«name» = some mArt.name
  nameIdsOK : ∀ h idx,
    KernelModel.FiniteMap.lookup enc.name_ids.contents h = some idx →
    enc.rows.names.val[idx.val]? = some h
  levelIdsOK :
    enc.rows.level_parameters.val.length = enc.rows.levels.val.length ∧
    ∀ h idx,
      KernelModel.FiniteMap.lookup enc.level_ids.contents h = some idx →
      enc.rows.levels.val[idx.val]? = some h
  namesTableOK :
    ∃ (recs : List ModuleWire.NameRec) (decNames : Array Model.Name),
      ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
        (bytesOfU8List enc.names.bytes.val) = some (recs, []) ∧
      Model.decodeNameTable recs = some decNames ∧
      List.Forall₂ (DenotesName enc.input) enc.rows.names.val decNames.toList
  levelsTableOK :
    ∃ (nRecs : List ModuleWire.NameRec) (decNames : Array Model.Name)
      (lRecs : List ModuleWire.LevelRec) (decLevels : Array Model.ULevel),
      ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
        (bytesOfU8List enc.names.bytes.val) = some (nRecs, []) ∧
      Model.decodeNameTable nRecs = some decNames ∧
      ModuleWire.readMany enc.rows.levels.val.length ModuleWire.readLevel
        (bytesOfU8List enc.levels.bytes.val) = some (lRecs, []) ∧
      Model.decodeLevelTable decNames lRecs = some decLevels ∧
      List.Forall₂ (DenotesLevel enc.input) enc.rows.levels.val decLevels.toList
  termsTableOK :
    ∃ (nRecs : List ModuleWire.NameRec) (decNames : Array Model.Name)
      (lRecs : List ModuleWire.LevelRec) (decLevels : Array Model.ULevel)
      (tRecs : List ModuleWire.TermRec) (decTerms : Array Model.STerm),
      ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
        (bytesOfU8List enc.names.bytes.val) = some (nRecs, []) ∧
      Model.decodeNameTable nRecs = some decNames ∧
      ModuleWire.readMany enc.rows.levels.val.length ModuleWire.readLevel
        (bytesOfU8List enc.levels.bytes.val) = some (lRecs, []) ∧
      Model.decodeLevelTable decNames lRecs = some decLevels ∧
      ModuleWire.readMany enc.rows.terms.val.length ModuleWire.readTerm
        (bytesOfU8List enc.terms.bytes.val) = some (tRecs, []) ∧
      Model.decodeTermTable decLevels tRecs = some decTerms ∧
      (∀ st ∈ decTerms.toList, STermRefsAllocated enc ownNames st) ∧
      List.Forall₂ (fun h st => DenotesTerm enc.input h (st.inst ownFn deps))
        enc.rows.terms.val decTerms.toList ∧
      (∀ h idx, KernelModel.FiniteMap.lookup enc.term_ids.contents h = some idx →
        ∃ st, decTerms[idx.val]? = some st ∧ DenotesTerm enc.input h (st.inst ownFn deps)) ∧
      (∀ key idx, KernelModel.FiniteMap.lookup enc.term_keys.contents key = some idx →
        ∃ h' view, enc.rows.terms.val[idx.val]? = some h' ∧
          scope_backend.Storage.view_node enc.input.t.scope h' = .ok view ∧
          parse.artifact.arena.Encoder.term_key enc h' view = .ok key)

/-- Writer helper W1 (`writer_decl_ref_exact`, `Encoder.declaration`): preserves `EncoderStateOK`
at an extended slot interpretation `deps'` (agreeing with `deps` on all previously allocated slots
`< enc.imported.val.length`) and maps every in-module declaration to `SELF_SLOT` and every imported
declaration in `closure(M) \ {M}` to `(slot, rowIdx)` in `enc'.imported[slot]`. -/
theorem encoder_declaration_exact {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {n : U32} {r : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic)}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hcall : parse.artifact.arena.Encoder.declaration enc n = .ok (r, enc')) :
    enc'.input = enc.input ∧
    enc.imported.val <+: enc'.imported.val ∧
    ∃ deps',
      (∀ slot < enc.imported.val.length, ∀ rowIdx, deps' slot rowIdx = deps slot rowIdx) ∧
      EncoderStateOK enc' k M g ctr ownNames ownFn deps' ∧
      ∀ row, r = .Ok row → EncoderResolvesDecl enc' ownNames row n := by
  sorry

/-- Writer helper W1a (`Encoder.name`): encodes a name tree into `enc`'s local name table,
returning a `SELF_SLOT` wire row whose index in `enc'.rows.names` is `root` and preserving
`EncoderStateOK`. -/
theorem encoder_name_self_only {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {root : U32} {row : parse.artifact.wire.Row}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hcall : parse.artifact.arena.Encoder.name enc root = .ok (.Ok row, enc')) :
    enc'.input = enc.input ∧
    EncoderStateOK enc' k M g ctr ownNames ownFn deps ∧
    row.slot = parse.artifact.wire.SELF_SLOT ∧
    enc'.rows.names.val[row.index.val]? = some root := by
  sorry

/-- Writer helper W1b (`Encoder.level`): encodes a universe level DAG into `enc`'s local level
table, returning a `SELF_SLOT` wire row whose index in `enc'.rows.levels` is `root` and preserving
`EncoderStateOK`. -/
theorem encoder_level_self_only {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {root : U32} {row : parse.artifact.wire.Row}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hcall : parse.artifact.arena.Encoder.level enc root = .ok (.Ok row, enc')) :
    enc'.input = enc.input ∧
    EncoderStateOK enc' k M g ctr ownNames ownFn deps ∧
    row.slot = parse.artifact.wire.SELF_SLOT ∧
    enc'.rows.levels.val[row.index.val]? = some root := by
  sorry

/-- Writer helper W1c (`Encoder.term`): encodes a term DAG in post-order into `enc`'s local term
table (deduplicating structurally equal `Node` keys via `term_keys`, `arena.rs:261-270`), returning
a `SELF_SLOT` wire row whose decoded `STerm` denotes `root` under `(ownFn, deps')` at an extended
slot interpretation `deps'` preserving all earlier slots `< enc.imported.val.length`. -/
theorem encoder_term_self_only {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {root : U32} {row : parse.artifact.wire.Row}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hcall : parse.artifact.arena.Encoder.term enc root = .ok (.Ok row, enc')) :
    enc'.input = enc.input ∧
    enc.imported.val <+: enc'.imported.val ∧
    ∃ deps',
      (∀ slot < enc.imported.val.length, ∀ rowIdx, deps' slot rowIdx = deps slot rowIdx) ∧
      EncoderStateOK enc' k M g ctr ownNames ownFn deps' ∧
      row.slot = parse.artifact.wire.SELF_SLOT ∧
      ∃ nRecs decNames lRecs decLevels tRecs decTerms st,
        ModuleWire.readMany enc'.rows.names.val.length ModuleWire.readName
          (bytesOfU8List enc'.names.bytes.val) = some (nRecs, []) ∧
        Model.decodeNameTable nRecs = some decNames ∧
        ModuleWire.readMany enc'.rows.levels.val.length ModuleWire.readLevel
          (bytesOfU8List enc'.levels.bytes.val) = some (lRecs, []) ∧
        Model.decodeLevelTable decNames lRecs = some decLevels ∧
        ModuleWire.readMany enc'.rows.terms.val.length ModuleWire.readTerm
          (bytesOfU8List enc'.terms.bytes.val) = some (tRecs, []) ∧
        Model.decodeTermTable decLevels tRecs = some decTerms ∧
        decTerms[row.index.val]? = some st ∧
        DenotesTerm enc'.input root (st.inst ownFn deps') := by
  sorry

/-- Writer helper W2 (`encoder_tables` / `writer_tables_self_only`, `Encoder.write_tables` —
closes Finding A): emits the name and level vectors into `w` so they decode via `ModuleWire`
using `SELF_SLOT` only, matching `enc.rows.names` and `enc.rows.levels`. -/
theorem encoder_tables_self_only {enc : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {w w' : parse.artifact.wire.Writer}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hcall : parse.artifact.arena.Encoder.write_tables enc w = .ok (.Ok (), w')) :
    ∃ suffix names levels decNames decLevels,
      bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      (do
        let (ns, rest) ← ModuleWire.readVec 1 ModuleWire.readName suffix
        let (ls, rest') ← ModuleWire.readVec 1 ModuleWire.readLevel rest
        guard rest'.isEmpty
        pure (ns, ls)) = some (names, levels) ∧
      Model.decodeNameTable names = some decNames ∧
      Model.decodeLevelTable decNames levels = some decLevels ∧
      List.Forall₂ (DenotesName enc.input) enc.rows.names.val decNames.toList ∧
      List.Forall₂ (DenotesLevel enc.input) enc.rows.levels.val decLevels.toList := by
  sorry

/-- Writer helper W3 (`Encoder.write_terms`): emits the first-use term DAG whose non-declaration
references (levels and child terms) decode via `ModuleWire` using `SELF_SLOT` only, while
declaration references match `EncoderResolvesDecl`, decoding via `Model.decodeTermTable` to
`decTerms` denoting `enc.rows.terms` under `(ownFn, deps)`. -/
theorem encoder_terms_self_only {enc : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {w w' : parse.artifact.wire.Writer}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hcall : parse.artifact.arena.Encoder.write_terms enc w = .ok (.Ok (), w')) :
    ∃ suffix terms decNames decLevels decTerms,
      bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      (do
        let (ts, rest) ← ModuleWire.readVec 1 ModuleWire.readTerm suffix
        guard rest.isEmpty
        pure ts) = some terms ∧
      (∃ nRecs lRecs,
        ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
          (bytesOfU8List enc.names.bytes.val) = some (nRecs, []) ∧
        Model.decodeNameTable nRecs = some decNames ∧
        ModuleWire.readMany enc.rows.levels.val.length ModuleWire.readLevel
          (bytesOfU8List enc.levels.bytes.val) = some (lRecs, []) ∧
        Model.decodeLevelTable decNames lRecs = some decLevels ∧
        Model.decodeTermTable decLevels terms = some decTerms ∧
        List.Forall₂ (fun h st => DenotesTerm enc.input h (st.inst ownFn deps))
          enc.rows.terms.val decTerms.toList) := by
  sorry

/-- Writer helper W4a (`write_decl_records`, `decls.write_decl`): encodes one declaration `d`
(denoting `r : Model.Row`) into `w`, preserving `EncoderStateOK` and appending a suffix that
decodes via `ModuleWire.readPayload` to `pl` whose `decodeKind` / `decodeIdentity` / `params` /
`ty` match `r` under `(ownFn, deps)`. -/
theorem write_decl_encodes {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {w w' : parse.artifact.wire.Writer} {d : env.Decl} {r : Model.Row}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hden : DenotesRow enc.input d r)
    (hcall : parse.artifact.decls.write_decl enc w d = .ok (.Ok (), enc', w')) :
    enc'.input = enc.input ∧
    enc.imported.val <+: enc'.imported.val ∧
    ∃ deps',
      (∀ slot < enc.imported.val.length, ∀ rowIdx, deps' slot rowIdx = deps slot rowIdx) ∧
      EncoderStateOK enc' k M g ctr ownNames ownFn deps' ∧
      ∃ suffix pl,
        bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
        ModuleWire.readPayload suffix = some (pl, []) ∧
        pl.unsafeFlag = r.unsafeFlag ∧
        pl.partialFlag = r.partialFlag ∧
        pl.params.length = r.params.length := by
  sorry

private theorem directRefAt_iff {art : alloc.sync.Arc parse.artifact.Installed}
    {p : String × ModuleWire.Digest} :
    Layered.Check.ModuleCodec.DirectRefAt art p ↔
      (strToUTF8? art.«name» = some p.1 ∧ digestOfArray art.hash = p.2) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa only [alloc.sync.Arc.as_ref] using h1
    · have h2' := h2
      simp only [alloc.sync.Arc.as_ref] at h2'
      apply Vector.toArray_inj.mp
      rw [h2']
      simp only [digestOfArray]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa only [alloc.sync.Arc.as_ref] using h1
    · rw [← h2]
      simp only [digestOfArray, alloc.sync.Arc.as_ref]

private theorem forall₂_translate {xs : List (alloc.sync.Arc parse.artifact.Installed)}
    {ps : List (String × ModuleWire.Digest)}
    (h : List.Forall₂ Layered.Check.ModuleCodec.DirectRefAt xs ps) :
    List.Forall₂ (fun art pair => strToUTF8? art.«name» = some pair.1 ∧
      digestOfArray art.hash = pair.2) xs ps :=
  h.imp fun _ _ h => directRefAt_iff.mp h

/-- Writer helper W4b (`manifest_written`, `manifest.write`): appends `MAGIC`, `VERSION`,
`toolchain`, `provenance`, `nm`, `direct`, and `refs` so the appended suffix decodes via
`ModuleWire.readManifestPrefix` followed by `ModuleWire.readVec 36 ModuleWire.readDependency`
to the exact manifest fields (requiring valid UTF-8 module names on `nm`, `direct`, and `refs`). -/
theorem manifest_write_encodes {w w' : parse.artifact.wire.Writer} {nm : Str} {nmStr : String}
    {toolchain : Array Std.U8 32#usize} {prov : parse.artifact.manifest.Provenance}
    {direct refs : Slice (alloc.sync.Arc parse.artifact.Installed)}
    (hnm : strToUTF8? nm = some nmStr)
    (hdirUtf8 : ∀ art ∈ direct.val, (strToUTF8? art.«name»).isSome)
    (hrefUtf8 : ∀ art ∈ refs.val, (strToUTF8? art.«name»).isSome)
    (hcall : parse.artifact.manifest.write w nm toolchain prov direct refs = .ok (.Ok (), w')) :
    ∃ suffix hd sparse,
      bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      (do
        let (mf, rest₁) ← ModuleWire.readManifestPrefix suffix
        let (sp, rest₂) ← ModuleWire.readVec 36 ModuleWire.readDependency rest₁
        guard rest₂.isEmpty
        pure (mf, sp)) = some (hd, sparse) ∧
      hd.toolchain = digestOfArray toolchain ∧
      Model.decodeProvenance hd.tag = provenanceOfRaw prov ∧
      hd.name = nmStr ∧
      List.Forall₂
        (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ digestOfArray art.hash = pair.2)
        direct.val hd.direct ∧
      List.Forall₂
        (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ digestOfArray art.hash = pair.2)
        refs.val sparse := by
  have names : ∀ entry ∈ direct.val ++ refs.val,
      ∃ text, Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).«name») = some text := by
    intro entry hmem
    have pick : ∀ {e : alloc.sync.Arc parse.artifact.Installed},
        (strToUTF8? e.«name»).isSome →
        ∃ text, Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref e).«name») = some text := by
      intro e he
      have he' : ∃ t, strToUTF8? e.«name» = some t := Option.isSome_iff_exists.mp he
      simpa only [alloc.sync.Arc.as_ref] using he'
    rcases List.mem_append.mp hmem with h | h
    · exact pick (hdirUtf8 entry h)
    · exact pick (hrefUtf8 entry h)
  obtain ⟨middle, header, references, hname, htag, htool, hdirect, hsparse, hOut1, hOut2⟩ :=
    Layered.Check.ModuleCodec.write_manifest_decoded hnm names hcall
  obtain ⟨e1, hmid, hread1⟩ := hOut1
  obtain ⟨e2, hfin, hread2⟩ := hOut2
  have h1 : ModuleWire.readManifestPrefix (e1 ++ e2) = some (header, e2) := hread1 e2
  have h2 : ModuleWire.readVec 36 ModuleWire.readDependency e2 = some (references, []) := by
    have hh := hread2 ([] : ModuleWire.WireBytes)
    rw [List.append_nil] at hh
    exact hh
  refine ⟨e1 ++ e2, header, references, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Layered.Check.ModuleCodec.writerBytes w' =
      Layered.Check.ModuleCodec.writerBytes w ++ (e1 ++ e2)
    rw [hfin, hmid, List.append_assoc]
  · simp only [h1, h2, Bind.bind, Option.bind_some, guard, List.isEmpty_nil,
      ↓reduceIte, Pure.pure]
  · refine Vector.toArray_inj.mp ?_
    rw [htool]
    simp only [digestOfArray]
  · rw [htag]
    cases prov <;> rfl
  · exact hname
  · exact forall₂_translate hdirect
  · exact forall₂_translate hsparse

/-- Writer helper W4 (`block_order`, `decls.write_block`): encodes one owned entry `e` of `k`
into `dir` (one `DirBlock` with `names.val.length` members, digest `addr`, and recursor parents
recorded) and `pay` (`names.val.length` `PayloadRec`s in exact entry order), preserving
`EncoderStateOK`. Requires `names` to match an actual entry `e ∈ k.entries` (so `0 < names.length`,
`Group.Single → names.length = 1`) and non-bootstrap identity unless `prov = .StockBootstrap`. -/
theorem write_block_encodes {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {prov : parse.artifact.manifest.Provenance}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {e : Model.MEntry} {names : Slice U32} {addr : Array Std.U8 32#usize}
    {enc enc' : parse.artifact.arena.Encoder}
    {dir dir' pay pay' : parse.artifact.wire.Writer}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps) (hinv : PrePublishInv k M) (hinput : enc.input = s)
    (he : e ∈ k.entries ∧ e.owner = some M.index ∧
      List.Forall₂ (fun h r => DenotesName s h r.name) names.val e.wireRows)
    (hboot : prov ≠ .StockBootstrap → ∀ h ∈ names.val, ∀ d, g.rows h = some d →
      NotBootstrapInductiveDecl d)
    (hcall : parse.artifact.decls.write_block s names addr enc dir pay =
      .ok (.Ok (), enc', dir', pay')) :
    enc'.input = s ∧
    enc.imported.val <+: enc'.imported.val ∧
    ∃ deps',
      (∀ slot < enc.imported.val.length, ∀ rowIdx, deps' slot rowIdx = deps slot rowIdx) ∧
      EncoderStateOK enc' k M g ctr ownNames ownFn deps' ∧
      ∃ dirSuffix paySuffix blk pls,
        bytesOfU8List dir'.bytes.val = bytesOfU8List dir.bytes.val ++ dirSuffix ∧
        bytesOfU8List pay'.bytes.val = bytesOfU8List pay.bytes.val ++ paySuffix ∧
        ModuleWire.readDirBlock (wireProvenanceOfRaw prov) dirSuffix = some (blk, []) ∧
        blk.digest = digestOfArray addr ∧
        blk.members.length = names.val.length ∧
        ModuleWire.readMany names.val.length ModuleWire.readPayload paySuffix = some (pls, []) ∧
        ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name := by
  sorry

/-- Writer helper W5 (`parse.artifact.encode`): assembles `manifest_write_encodes`,
`encoder_tables_self_only`, `write_block_encodes`, and `encoder_terms_self_only` into a
writer-shaped `ASection` satisfying `SectionOf k M σ`, `Encodes σ bytes`, and `blake3 bytes = h`.
Invoked by `commit_hashed_artifact` on the post-inner-commit state (`k.view = none`) with the
`imports` and `blocks` captured before committing the inner module checkpoint. -/
theorem artifact_encode_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)} {hasher : H}
    {sec : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    (hrep : RepMPrePublish s k M g ctr) (hinv : PrePublishInv k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (hnat : k.nativeNameOf M.index = some M.name ∧ k.artifactOf M.index = none)
    (hview : k.view = none)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ (idx32 : U32) (mArt : Model.Installed),
            UInt32.ofNat idx32.val = imp.1 ∧
            lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
            k.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hblks : List.Forall₂
      (fun blk e => List.Forall₂ (fun h r => DenotesName s h r.name) blk.val e.wireRows)
      blocks.val (k.entries.filter (·.owner == some M.index)))
    (hboot : rawProv ≠ .StockBootstrap →
      ∀ blk ∈ blocks.val, ∀ h ∈ blk.val, ∀ d, g.rows h = some d → NotBootstrapInductiveDecl d)
    (hhash : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hcall : parse.artifact.encode inst s rawMod rawProv imports blocks hasher =
      .ok (.Ok (sec, rows, addrs))) :
    ∃ σ : Model.ASection,
      Model.SectionOf k M σ ∧
      Model.Encodes σ (bytesOfU8List sec.bytes.val) ∧
      blake3 (bytesOfU8List sec.bytes.val) = digestOfArray sec.hash ∧
      (∀ e ∈ k.entries, e.owner = some M.index →
        ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      List.Forall₂ (fun h r => DenotesName s h r.name) rows.declarations.val
        ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)) ∧
      addrs.val.length = rows.declarations.val.length ∧
      (∀ h ∈ rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ rows.levels.val, h.val < arenaLen s.t.u.levels) := by
  sorry

/-- Writer helper W6 (`Input.commit_hashed_artifact`): owns-check, `commit_artifact_checkpoint`
(using `hwork`), `artifact_commit_imports`, `artifact_encode_sim`, and outer `publication`
commit/rollback, parameterized by `SectionHasher H`. -/
theorem commit_hashed_artifact_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance} {hasher : H}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hkind : s.transaction = some mcp.module.owner →
      ∃ mIn mOut ms smIn smOut srest,
        k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
        mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
        smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hboot : rawProv ≠ .StockBootstrap →
      ∀ h ∈ s.views.installed_blocks.val.flatMap (·.val),
        ∀ d, g.rows h = some d → NotBootstrapInductiveDecl d)
    (hhash : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hcall : parse.artifact.Input.commit_hashed_artifact inst s mcp rawMod rawProv hasher =
      .ok (r, s')) :
    ∃ k' g',
      (∀ sec, r = .Ok sec →
        let bytes := bytesOfU8List sec.bytes.val
        let h := digestOfArray sec.hash
        ∃ σ : Model.ASection,
          Model.SectionOf k.flushed M σ ∧ Model.Encodes σ bytes ∧ blake3 bytes = h ∧
          Model.KM.Step blake3 k (.commitModule M (provenanceOfRaw rawProv)) (.section bytes h) k' ∧
          ArenasExtend s s' ∧ RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.commitModule M (provenanceOfRaw rawProv)) .err k' ∧
        (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr)) := by
  sorry

/-- Writer lemma W (`commit_encodes`, `stateful-layer-m6.md` §5.2): instantiates
`commit_hashed_artifact_sim` with the extracted BLAKE3 section hasher `blake3M6`. -/
theorem commit_encodes
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hkind : s.transaction = some mcp.module.owner →
      ∃ mIn mOut ms smIn smOut srest,
        k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
        mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
        smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hboot : rawProv ≠ .StockBootstrap →
      ∀ h ∈ s.views.installed_blocks.val.flatMap (·.val),
        ∀ d, g.rows h = some d → NotBootstrapInductiveDecl d)
    (hcall : parse.artifact.io.Input.commit_module_artifact s mcp rawMod rawProv = .ok (r, s')) :
    ∃ k' g',
      (∀ sec, r = .Ok sec →
        let bytes := bytesOfU8List sec.bytes.val
        let h := digestOfArray sec.hash
        ∃ σ : Model.ASection,
          Model.SectionOf k.flushed M σ ∧
          Model.Encodes σ bytes ∧
          blake3M6 bytes = h ∧
          Model.KM.Step blake3M6 k (.commitModule M (provenanceOfRaw rawProv)) (.section bytes h) k' ∧
          ArenasExtend s s' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3M6 k (.commitModule M (provenanceOfRaw rawProv)) .err k' ∧
        (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr)) := by
  sorry

/-- Reader helper R1 (`manifest_read`, `manifest.read`): consumes `ModuleWire.readManifestPrefix`
from `rd.remaining`, verifying `MAGIC`, `VERSION`, `toolchain`, `provenance`, `module.name`, and
direct imports (names, hashes, order) against `rawMod` and `direct`. -/
theorem import_manifest_read_sim {rd rd' : parse.artifact.wire.Reader}
    {rawMod : parse.artifact.Module}
    {direct : Slice (alloc.sync.Arc parse.artifact.Installed)}
    {prov : parse.artifact.manifest.Provenance}
    (hcall : parse.artifact.manifest.read rd rawMod direct = .ok (.Ok prov, rd')) :
    ∃ hd,
      ModuleWire.readManifestPrefix (bytesOfU8List rd.remaining.val) =
        some (hd, bytesOfU8List rd'.remaining.val) ∧
      hd.toolchain = digestOfArray rawMod.toolchain ∧
      provenanceOfRaw prov = Model.decodeProvenance hd.tag ∧
      strToUTF8? rawMod.«name» = some hd.name ∧
      List.Forall₂
        (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ digestOfArray art.hash = pair.2)
        direct.val hd.direct := by
  obtain ⟨records, hreads, hname, htool, htag, _hsparse, hdirect⟩ :=
    Layered.Check.ModuleCodec.read_manifest_fields hcall
  refine ⟨records, ?_, ?_, ?_, ?_, ?_⟩
  · have := hreads
    rw [ModuleWire.reads] at this
    exact this
  · refine Vector.toArray_inj.mp ?_
    rw [htool]
    simp only [digestOfArray]
  · rw [htag]
    cases prov <;> rfl
  · exact hname
  · exact forall₂_translate hdirect

/-- Reader helper R4a (`decls.check_relocation`): read-only check that any relocated declaration
(`name ≠ display`) is neither a `fixedNames` entry nor a protected spelling (`FixedPreserving`). -/
theorem import_check_relocation_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {disp nm : U32} {dn : Model.Name}
    (hp : RepPacked s rows) (hden : DenotesName s disp dn)
    (hcall : parse.artifact.decls.check_relocation s disp nm = .ok (.Ok ())) :
    dn ∈ Model.fixedNames → nm = disp := by
  sorry

private theorem rows_level_getElem {rows : parse.artifact.arena.Rows} {idx : Usize}
    {key : U32} {flag : Bool}
    (h : rows.level idx = Result.ok (some (key, flag))) :
    rows.levels.val[idx.val]? = some key := by
  unfold parse.artifact.arena.Rows.level at h
  obtain ⟨o, ho, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  rw [Leap.Refinement.Models.slice_get_usize_spec] at ho
  cases o with
  | none => cases Result.ok_injective h
  | some k =>
    obtain ⟨o1, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases o1 with
    | none => cases Result.ok_injective h
    | some b =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using Result.ok_injective ho

private theorem wireRow_index_toNat (row : parse.artifact.wire.Row) :
    (Layered.Check.ModuleCodec.wireRow row).index.toNat = row.index.val := by
  simp only [Layered.Check.ModuleCodec.wireRow]
  exact Nat.mod_eq_of_lt row.index.bv.isLt

private theorem wireRow_slot_toNat (row : parse.artifact.wire.Row) :
    (Layered.Check.ModuleCodec.wireRow row).slot.toNat = row.slot.val := by
  simp only [Layered.Check.ModuleCodec.wireRow]
  exact Nat.mod_eq_of_lt row.slot.bv.isLt

private theorem wireRow_slot_self (row : parse.artifact.wire.Row)
    (h : row.slot = parse.artifact.wire.SELF_SLOT) :
    (Layered.Check.ModuleCodec.wireRow row).slot = Model.selfSlot := by
  have hv : row.slot.val = 4294967295 := by
    rw [h]
    simp [parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, UScalar.ofNat, U32.rMax]
  rw [show (Layered.Check.ModuleCodec.wireRow row).slot = UInt32.ofNat row.slot.val from rfl, hv]
  simp only [Model.selfSlot]
  decide

private theorem cast_index_val (row : parse.artifact.wire.Row) :
    (UScalar.cast .Usize row.index).val = (Layered.Check.ModuleCodec.wireRow row).index.toNat := by
  rw [wireRow_index_toNat]
  scalar_tac

private theorem lit_val (n : Nat) (hn : n < 2 ^ System.Platform.numBits) :
    (↑(⟨BitVec.ofNat System.Platform.numBits n⟩ : Usize) : Nat) = n := by
  show (BitVec.ofNat System.Platform.numBits n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem cast_index_eq (row : parse.artifact.wire.Row) :
    UScalar.cast .Usize row.index
      = (⟨BitVec.ofNat System.Platform.numBits (Layered.Check.ModuleCodec.wireRow row).index.toNat⟩ : Usize) := by
  apply UScalar.eq_of_val_eq
  rw [cast_index_val]
  rw [lit_val]
  have hlt : (Layered.Check.ModuleCodec.wireRow row).index.toNat < 2 ^ System.Platform.numBits := by
    rw [wireRow_index_toNat]
    scalar_tac
  exact hlt

/-- Reader helper R5a (`arena.read_level` & `arena.read_child`): consumes one `ModuleWire.readRow`
from `rd` and resolves `SELF_SLOT` in `arows` or `slot < imported.val.length` in `imported[slot]`. -/
theorem import_read_level_sim {rd rd' : parse.artifact.wire.Reader}
    {arows : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    {lvl : U32} {poly : Bool}
    (hcall : parse.artifact.arena.read_level rd arows imported = .ok (.Ok (lvl, poly), rd')) :
    ∃ wr : ModuleWire.WireRow,
      ModuleWire.readRow (bytesOfU8List rd.remaining.val) =
        some (wr, bytesOfU8List rd'.remaining.val) ∧
      ((wr.slot = Model.selfSlot ∧ arows.levels.val[wr.index.toNat]? = some lvl) ∨
        (∃ ir, imported.val[wr.slot.toNat]? = some ir ∧
          storage.packed.MappedArtifactRows.level ir
            ⟨BitVec.ofNat System.Platform.numBits wr.index.toNat⟩ = .ok (some (lvl, poly)))) := by
  obtain ⟨ref, hreads, hAt⟩ := Layered.Check.ModuleCodec.reader_level_fields hcall
  refine ⟨Layered.Check.ModuleCodec.wireRow ref, ?_, ?_⟩
  · have hrow := Layered.Check.ModuleCodec.readRow_of_raw hreads
    simpa only [bytesOfU8List, Layered.Check.ModuleCodec.remainingBytes] using hrow
  · unfold Layered.Check.ModuleCodec.LevelRowAt at hAt
    by_cases hSelf : ref.slot = parse.artifact.wire.SELF_SLOT
    · rw [ite_eq_left hSelf] at hAt
      have hidx := rows_level_getElem hAt
      rw [cast_index_val] at hidx
      exact Or.inl ⟨wireRow_slot_self ref hSelf, hidx⟩
    · rw [ite_eq_right hSelf] at hAt
      obtain ⟨installed, hat, hlv⟩ := hAt
      refine Or.inr ⟨installed, ?_, ?_⟩
      · rw [wireRow_slot_toNat]; exact hat
      · rw [cast_index_eq] at hlv
        simpa only [parse.artifact.InstalledRows.level, bind_ok] using hlv

theorem import_read_child_sim {rd rd' : parse.artifact.wire.Reader}
    {arows : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    {needs : Slice parse.artifact.arena.Needs} {req req' : parse.artifact.arena.Needs}
    {child : U32}
    (hcall : parse.artifact.arena.read_child rd arows imported needs req =
      .ok (.Ok child, rd', req')) :
    ∃ wr : ModuleWire.WireRow,
      ModuleWire.readRow (bytesOfU8List rd.remaining.val) =
        some (wr, bytesOfU8List rd'.remaining.val) ∧
      ((wr.slot = Model.selfSlot ∧ arows.terms.val[wr.index.toNat]? = some child) ∨
        (∃ ir, imported.val[wr.slot.toNat]? = some ir ∧
          storage.packed.MappedArtifactRows.term ir
            ⟨BitVec.ofNat System.Platform.numBits wr.index.toNat⟩ = .ok (some child))) := by
  obtain ⟨ref, hreads, hres, _⟩ := Layered.Check.ModuleCodec.reader_child_fields hcall
  have hps := Layered.Check.ModuleCodec.resolve_fields hres
  refine ⟨Layered.Check.ModuleCodec.wireRow ref, ?_, ?_⟩
  · have hrow := Layered.Check.ModuleCodec.readRow_of_raw hreads
    simpa only [bytesOfU8List, Layered.Check.ModuleCodec.remainingBytes] using hrow
  · rcases hps with ⟨hSelf, localRows, hTable, hAt⟩ | ⟨hSparse, installed, himp, hget⟩
    · refine Or.inl ⟨wireRow_slot_self ref hSelf, ?_⟩
      have hEq : localRows = alloc.vec.Vec.deref arows.terms := by
        have h' := hTable
        simp only [parse.artifact.arena.Rows.table] at h'
        exact (Result.ok_injective h').symm
      have htv : localRows.val = arows.terms.val := by
        rw [hEq]
        simp only [alloc.vec.Vec.deref, Slice.from_val]
      rw [htv] at hAt
      rw [wireRow_index_toNat]
      exact hAt
    · refine Or.inr ⟨installed, ?_, ?_⟩
      · rw [wireRow_slot_toNat]; exact himp
      · rw [cast_index_eq] at hget
        simpa only [parse.artifact.InstalledRows.get, bind_ok] using hget

/-! ### 5. Named simulation lemmas — F (`freeze_within` / `freeze` / `thaw` / `from_image`, `stateful-layer-m6.md` §5.2) -/

/-- Freeze helper F1a (`native.record`): calls `native.authorized` for each visible native
operation, preserving `TermsPhysOK`, `TermNamesIn`, `TermsCellsEq` (covering packed nodes,
metadata, and levels via rewind), and `HolderOK`. -/
theorem native_record_phys_frame {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs vs' : NativeVerdicts} {ops : Slice U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
    (hhold : HolderOK t ev ctx.known vs)
    (hcall : native.record t ev ctx vs ops = .ok (t', vs')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧
    TermsCellsEq t' t ∧
    HolderOK t' ev ctx.known vs' := by
  sorry

section

open Leap.Refinement.Fixpoint

private theorem pagesRenewedNew {T : Type} (inst : storage.PageRecord T)
    {p p' : storage.page_cache.Pages T}
    (call : storage.page_cache.Pages.renewed p = .ok p') :
    storage.page_cache.Pages.new inst p.cache.image p.cache.len = .ok p' := by
  simpa only [storage.page_cache.Pages.renewed, storage.page_cache.Pages.new, lift,
    alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] using call

private theorem baseShareFlat {T : Type} {b shared : storage.Base T} {flat : storage.Flat T}
    (backed : b.flat = some flat) (call : storage.Base.share b = .ok shared) : shared = b := by
  unfold storage.Base.share at call
  simp only [backed, alloc.vec.Vec.is_empty, bind_ok] at call
  obtain ⟨valuesOk, emptyValues, call⟩ := bind_eq_ok call
  cases valuesOk
  obtain ⟨tailOk, emptyTail, call⟩ := bind_eq_ok call
  cases tailOk
  have values : b.values = alloc.vec.Vec.new T := by
    apply alloc.vec.Vec.ext
    have := Layered.Terms.massert_ok emptyValues
    simpa [alloc.vec.Vec.new] using this
  have tail : flat.tail = alloc.vec.Vec.new T := by
    apply alloc.vec.Vec.ext
    have := Layered.Terms.massert_ok emptyTail
    simpa [alloc.vec.Vec.new] using this
  obtain ⟨iter, rawIter, call⟩ := bind_eq_ok call
  have rest := slice_iter_rest rawIter
  simp only [core.iter.traits.iterator.Iterator.map.default, bind_ok] at call
  obtain ⟨chunks, collect, call⟩ := bind_eq_ok call
  have chunkEq : chunks = flat.chunks := by
    apply alloc.vec.Vec.ext
    have mapped := collect_map_slice (inst := storage.Base.share.closure.Insts.CoreOpsFunctionFnMutTupleShared0ChunkChunk T)
      (g := id) (fun _ x => ⟨(), by
        cases x
        simp [storage.Base.share.closure.Insts.CoreOpsFunctionFnMutTupleShared0ChunkChunk.call_mut,
          lift, alloc.sync.Arc.clone]⟩) collect
    simpa [rest] using mapped
  have pages :
      core.option.Option.map (storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages T)
        flat.pages () = .ok flat.pages := by
    cases hp : flat.pages with
    | none => rfl
    | some pg =>
      cases pg
      simp [core.option.Option.map,
        storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once,
        storage.page_cache.Pages.share, lift, alloc.sync.Arc.clone]
  simp only [core.option.Option.as_ref, bind_ok] at call
  rw [pages] at call
  simp only [bind_ok] at call
  have equal := Result.ok_injective call
  rw [← equal, chunkEq]
  cases b
  simp only at backed ⊢
  cases backed
  cases flat
  simp only at values tail ⊢
  rw [values, tail]

private theorem getBaseLoopEq {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq Q)
    (B : core.borrow.Borrow K Q) (P : storage.PageRecord (K × V)) (key : Q)
    (flat flat' : storage.FlatMap K V)
    (read : ∀ i, storage.Base.get P flat'.entries i = storage.Base.get P flat.entries i)
    (slots : Slice U64) (hash : U32) (sl : storage.packed.HashSlots) :
    ∀ (n : Nat) (s remaining : Usize), remaining.val = n → ∀ m1 m2 : storage.Map K V,
      storage.Map.get_base_loop H E B P m1 key flat' slots hash s remaining flat'.entries sl =
      storage.Map.get_base_loop H E B P m2 key flat slots hash s remaining flat.entries sl := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s remaining hn m1 m2
    rw [storage.Map.get_base_loop.eq_1, storage.Map.get_base_loop.eq_1]
    by_cases positive : remaining > 0#usize
    · have hpos : (1#usize).val ≤ remaining.val := by
        change 0 < remaining.val at positive
        change 1 ≤ remaining.val
        omega
      have step (slot : Usize) :
          storage.Map.get_base_loop H E B P m1 key flat' slots hash slot
              (remaining.wrapping_sub 1#usize) flat'.entries sl =
          storage.Map.get_base_loop H E B P m2 key flat slots hash slot
              (remaining.wrapping_sub 1#usize) flat.entries sl := by
        apply ih _ _ _ _ rfl
        have sub := Leap.Refinement.Models.uscalar_wrapping_sub_val remaining 1#usize hpos
        change (UScalar.wrapping_sub remaining 1#usize).val < n
        rw [sub]
        change remaining.val - 1 < n
        change 1 ≤ remaining.val at hpos
        omega
      simp only [positive, ↓reduceIte]
      congr 1
      funext entry
      by_cases empty : entry = 0#u64
      · simp only [empty, ↓reduceIte, bind_ok]
      · simp only [empty, ↓reduceIte, lift, bind_ok]
        by_cases hit : UScalar.cast .U32 (UScalar.wrapping_shr_IScalar entry 32#i32) = hash
        · simp only [hit, ↓reduceIte]
          simp only [alloc.sync.Arc.deref,
            storage.Base.Insts.CoreOpsIndexIndexUsizeT.index, read]
          generalize (do
            let id ← core.option.Option.expect (U32.checked_sub (UScalar.cast .U32 entry) 1#u32)
              (toStr "invalid flat slot")
            let (k, v) ← (do
              let o ← storage.Base.get P flat.entries (UScalar.cast .Usize id)
              core.option.Option.expect o (toStr "base index out of bounds"))
            let t ← B.borrow k
            let eq ← core.cmp.impls.PartialEqShared.eq E.partialEqInst t key
            if eq then .ok (.inr (some v)) else .ok (.inl ()) :
              Result (Unit ⊕ Option V)) = found
          simp only [Aeneas.Std.bind_assoc]
          congr 1
          funext out
          cases out with
          | inl _ =>
            simp only [bind_ok]
            exact step _
          | inr _ => rfl
        · simp only [hit, ↓reduceIte, bind_ok]
          exact step _
    · simp only [positive, ↓reduceIte]


private theorem renewMapShape {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) {m m' : storage.Map K V}
    (call : storage.Map.renew_pages H E S m = .ok m') :
    m' = m ∨ ∃ flat entries,
      m.flat = some flat ∧ storage.Base.renew_pages flat.entries = .ok entries ∧
        m' = { m with flat := some { flat with entries := entries } } := by
  unfold storage.Map.renew_pages at call
  cases hflat : m.flat with
  | none =>
    simp only [hflat] at call
    exact .inl (Result.ok_injective call).symm
  | some flat =>
    simp only [hflat, lift, alloc.sync.Arc.deref, bind_ok] at call
    obtain ⟨pages, found, call⟩ := bind_eq_ok call
    cases pages with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at call
      exact .inl (Result.ok_injective call).symm
    | some pg =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at call
      obtain ⟨entries, shared, call⟩ := bind_eq_ok call
      obtain ⟨entries', renewed, call⟩ := bind_eq_ok call
      obtain ⟨idx, cloned, call⟩ := bind_eq_ok call
      have idxEq : idx = flat.lookup := by
        cases hidx : flat.lookup <;>
          simp [storage.Lookup.Insts.CoreCloneClone.clone, hidx,
            storage.packed.HashSlots.Insts.CoreCloneClone.clone,
            storage.packed.DenseIndex.Insts.CoreCloneClone.clone, Leap.Image.data_clone_eq] at cloned
        all_goals exact cloned.symm
      have hasFlat : ∃ f, flat.entries.flat = some f := by
        unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages at found
        cases hf : flat.entries.flat with
        | none => simp [hf, core.option.Option.as_ref] at found
        | some f => exact ⟨f, rfl⟩
      obtain ⟨f, hf⟩ := hasFlat
      have entriesEq := baseShareFlat hf shared
      exact .inr ⟨flat, entries', rfl, by simpa only [entriesEq] using renewed,
        by simpa only [lift, alloc.sync.Arc.new, bind_ok, idxEq] using (Result.ok_injective call).symm⟩

private theorem getAfterEntryChange {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) (Hq : core.hash.Hash Q) (Eq : core.cmp.Eq Q)
    (Sq : storage.StableHash Q) (B : core.borrow.Borrow K Q) (R : storage.PageRecord (K × V))
    {m : storage.Map K V} {flat : storage.FlatMap K V} {entries : storage.Base (K × V)}
    (old : m.flat = some flat)
    (read : ∀ i, storage.Base.get R entries i = storage.Base.get R flat.entries i) (q : Q) :
    storage.Map.get H E S Hq Eq Sq B R { m with flat := some { flat with entries := entries } } q =
      storage.Map.get H E S Hq Eq Sq B R m q := by
  have readIndex (i : Usize) :
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index R entries i =
        storage.Base.Insts.CoreOpsIndexIndexUsizeT.index R flat.entries i := by
    unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
    rw [read]
  have base :
      storage.Map.get_base H E S Hq Eq Sq B R { m with flat := some { flat with entries := entries } } q =
        storage.Map.get_base H E S Hq Eq Sq B R m q := by
    unfold storage.Map.get_base
    cases kind : flat.lookup with
    | MappedHash hs =>
      simp only [old, core.option.Option.as_ref, bind_ok, lift, alloc.sync.Arc.deref, kind]
      congr 1
      funext slots
      congr 1
      funext hash
      congr 1
      funext slot
      have loop := getBaseLoopEq H Eq B R q flat { flat with entries := entries } read slots hash hs
        (Slice.len slots).val slot (Slice.len slots) rfl { m with flat := some { flat with entries := entries } } m
      simp only [kind] at loop
      rw [loop]
    | MappedDense di =>
      simp only [old, core.option.Option.as_ref, bind_ok, lift, alloc.sync.Arc.deref, kind, readIndex]
  unfold storage.Map.get
  simp only [old, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte, base]


private theorem renewPageFields {T : Type} {p p' : storage.page_cache.Pages T}
    (call : storage.page_cache.Pages.renewed p = .ok p') :
    p'.cache.image = p.cache.image ∧ p'.cache.len = p.cache.len := by
  simp only [storage.page_cache.Pages.renewed, lift, alloc.sync.Arc.deref,
    alloc.sync.Arc.clone, alloc.sync.Arc.new, bind_ok] at call
  obtain ⟨cache, built, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold storage.page_cache.Cache.new at built
  iterate 8 obtain ⟨_, _, built⟩ := bind_eq_ok built
  cases Result.ok_injective built
  exact ⟨rfl, rfl⟩

private theorem baseGetAfterRenew {T : Type} (R : storage.PageRecord T)
    {b b' : storage.Base T} {flat : storage.Flat T} {p p' : storage.page_cache.Pages T}
    {i : Usize} (old : b.flat = some flat) (hp : flat.pages = some p)
    (new : b' = { b with flat := some { flat with pages := some p' } })
    (read : i.val < flat.prefix_len.val → storage.page_cache.Pages.get R p' i =
      storage.page_cache.Pages.get R p i) :
    storage.Base.get R b' i = storage.Base.get R b i := by
  rw [new]
  unfold storage.Base.get storage.Base.get_packed
  by_cases hpre : i.val < flat.prefix_len.val
  · have pre : i < flat.prefix_len := hpre
    simp only [old, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte, core.option.Option.as_ref, bind_ok, hp, pre, read hpre]
  · have pre : ¬ i < flat.prefix_len := hpre
    simp only [old, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte, core.option.Option.as_ref, bind_ok, pre]

private theorem renewBase {T : Type} {R : storage.PageRecord T}
    {b b' : storage.Base T} (valid : FlatBaseOK R b)
    (call : storage.Base.renew_pages b = .ok b') :
    FlatBaseOK R b' ∧ b'.len = b.len ∧
      ∀ i, storage.Base.get R b' i = storage.Base.get R b i := by
  unfold storage.Base.renew_pages at call
  cases hflat : b.flat with
  | none =>
    rw [hflat] at call
    cases Result.ok_injective call
    exact ⟨valid, rfl, fun _ => rfl⟩
  | some flat =>
    simp only [hflat] at call
    cases hp : flat.pages with
    | none =>
      rw [hp] at call
      cases Result.ok_injective call
      exact ⟨valid, rfl, fun _ => rfl⟩
    | some p =>
      rw [hp] at call
      obtain ⟨p', renewed, call⟩ := bind_eq_ok call
      have new := (Result.ok_injective call).symm
      obtain ⟨image, len⟩ := renewPageFields renewed
      obtain ⟨prefixLe, sealed, tail, values, _, pages, chunks⟩ := valid.flatOK flat hflat
      obtain ⟨pLen, pRead⟩ := pages p hp
      have pRead' := pRead.of_same image len
        (Leap.Host.Transfer.pages_new_layoutOK R (pagesRenewedNew R renewed))
      have read (i : Usize) : storage.Base.get R b' i = storage.Base.get R b i := by
        apply baseGetAfterRenew R hflat hp new
        intro hi
        obtain ⟨v, decoded, got⟩ := pRead.get (by omega : i.val < p.cache.len.val)
        obtain ⟨v', decoded', got'⟩ := pRead'.get (by rw [len]; omega : i.val < p'.cache.len.val)
        rw [image, decoded] at decoded'
        cases Result.ok_injective decoded'
        exact got'.trans got.symm
      refine ⟨⟨?_, ?_, ?_⟩, by rw [new], read⟩
      · rw [new]
        exact valid.valuesLe
      · intro none
        rw [new] at none
        cases none
      · intro next nextEq
        rw [new] at nextEq
        cases Option.some.inj nextEq
        refine ⟨prefixLe, by rw [new]; exact sealed, by rw [new]; exact tail,
          by rw [new]; exact values, fun _ => rfl, ?_, ?_⟩
        · intro pg hpg
          cases Option.some.inj hpg
          exact ⟨by rw [len]; exact pLen, pRead'⟩
        · intro i lo hi
          rw [read]
          exact chunks i lo hi

private theorem renewMatches {T : Type} [ArenaRecord T] {R : storage.PageRecord T}
    {b b' : storage.Base T} {a : verified_arena.Arena T} (valid : BaseMatchesArena R b a)
    (call : storage.Base.renew_pages b = .ok b') :
    BaseMatchesArena R b' a := by
  obtain ⟨hb, len, read⟩ := renewBase valid.1 call
  exact ⟨hb, by rw [len, valid.2.1], fun i hi => by
    rw [read]
    exact valid.2.2 i (by rwa [len] at hi)⟩

private theorem renewBaseImage {T : Type} {b b' : storage.Base T}
    {baseImg : Option (alloc.sync.Arc flat.Image)}
    (h : ∀ fl, b.flat = some fl → ∀ pg, fl.pages = some pg → baseImg = some pg.cache.image)
    (call : storage.Base.renew_pages b = .ok b') :
    ∀ fl, b'.flat = some fl → ∀ pg, fl.pages = some pg → baseImg = some pg.cache.image := by
  unfold storage.Base.renew_pages at call
  cases hflat : b.flat with
  | none =>
    rw [hflat] at call; cases Result.ok_injective call; exact h
  | some fl =>
    simp only [hflat] at call
    cases hp : fl.pages with
    | none =>
      rw [hp] at call; cases Result.ok_injective call; exact h
    | some p =>
      rw [hp] at call
      obtain ⟨p', renewed, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨image, _⟩ := renewPageFields renewed
      intro fl' hfl' pg' hpg'
      cases Option.some.inj hfl'
      cases Option.some.inj hpg'
      rw [image]
      exact h fl hflat p hp

private theorem renewBaseUncached {T : Type} (R : storage.PageRecord T)
    {b b' : storage.Base T} {i : Usize} {v : T}
    (call : storage.Base.renew_pages b = .ok b')
    (h : Leap.Image.BaseUncached R b i v) :
    Leap.Image.BaseUncached R b' i v := by
  unfold storage.Base.renew_pages at call
  cases hflat : b.flat with
  | none =>
    rw [hflat] at call; cases Result.ok_injective call; exact h
  | some fl =>
    simp only [hflat] at call
    cases hp : fl.pages with
    | none =>
      rw [hp] at call; cases Result.ok_injective call; exact h
    | some p =>
      rw [hp] at call
      obtain ⟨p', renewed, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨image, _⟩ := renewPageFields renewed
      obtain ⟨er, hget, href⟩ := h
      refine ⟨er, ?_, href⟩
      unfold storage.producer.Base.get_uncached at hget ⊢
      obtain ⟨o, ho, hget⟩ := bind_eq_ok hget
      dsimp only
      rw [ho, bind_ok]
      cases o with
      | some val => exact hget
      | none =>
        simp only [hflat, core.option.Option.as_ref, core.option.Option.expect, Result.ofOption,
          bind_ok] at hget ⊢
        split at hget
        · rename_i hge
          simp only [hge, ↓reduceIte]
          obtain ⟨o2, ho2, hget⟩ := bind_eq_ok hget
          have hpacked : storage.Base.get_packed R
              { b with flat := some { fl with pages := some p' } } i =
              storage.Base.get_packed R b i := by
            unfold storage.Base.get_packed
            simp only [hflat, core.option.Option.as_ref, bind_ok]
            split
            · rfl
            · have hnot : ¬ i < fl.prefix_len := Nat.not_lt_of_le hge
              simp only [hnot, ↓reduceIte]
          rw [hpacked, ho2, bind_ok]
          exact hget
        · rename_i hlt
          simp only [hlt, ↓reduceIte, hp, bind_ok,
            storage.page_cache.Pages.decode_uncached,
            storage.page_cache.Cache.decode_uncached, lift, alloc.sync.Arc.deref] at hget ⊢
          rwa [image]

private theorem renewMapImage {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) {m m' : storage.Map K V}
    {baseImg : Option (alloc.sync.Arc flat.Image)}
    (h : ∀ fa, m.flat = some fa → ∀ fl, fa.entries.flat = some fl →
      ∀ pg, fl.pages = some pg → baseImg = some pg.cache.image)
    (call : storage.Map.renew_pages H E S m = .ok m') :
    ∀ fa, m'.flat = some fa → ∀ fl, fa.entries.flat = some fl →
      ∀ pg, fl.pages = some pg → baseImg = some pg.cache.image := by
  rcases renewMapShape H E S call with rfl | ⟨flat, entries, hflat, renewed, rfl⟩
  · exact h
  intro fa hfa
  cases Option.some.inj hfa
  exact renewBaseImage (h flat hflat) renewed

private theorem renewMap {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) (Hq : core.hash.Hash K) (Eq : core.cmp.Eq K)
    (Sq : storage.StableHash K) (B : core.borrow.Borrow K K) (R : storage.PageRecord (K × V))
    {m m' : storage.Map K V} {unique : Bool} {keyOK : K → Prop}
    (valid : FlatMapOK R (storage.Map.get H E S Hq Eq Sq B R) m unique keyOK)
    (call : storage.Map.renew_pages H E S m = .ok m') :
    FlatMapOK R (storage.Map.get H E S Hq Eq Sq B R) m' unique keyOK ∧
      (∀ q, storage.Map.get H E S Hq Eq Sq B R m' q =
        storage.Map.get H E S Hq Eq Sq B R m q) ∧
      m'.undo = m.undo ∧
      storage.Map.impl.len H E S m' = storage.Map.impl.len H E S m := by
  rcases renewMapShape H E S call with rfl | ⟨flat, entries, hflat, renewed, rfl⟩
  · exact ⟨valid, fun _ => rfl, rfl, rfl⟩
  obtain ⟨base, xs, n, read, uniq, unshadowed, absent⟩ := valid.flatOK flat hflat
  obtain ⟨base', len, read'⟩ := renewBase base renewed
  have get := getAfterEntryChange H E S Hq Eq Sq B R hflat read'
  have hlen : storage.Map.impl.len H E S { m with flat := some { flat with entries := entries } } =
      storage.Map.impl.len H E S m := by
    unfold storage.Map.impl.len
    simp [core.option.Option.is_none, hflat]
  refine ⟨⟨?_, fun q hq => by rw [get]; exact valid.total q hq⟩, get, rfl, hlen⟩
  intro next found
  cases Option.some.inj found
  refine ⟨base', xs, n.trans (congrArg UScalar.val len).symm, ?_, uniq, ?_, ?_⟩
  · intro i hi
    rw [read']
    exact read i hi
  · intro i hi hfirst hl hr
    rw [get]
    exact unshadowed i hi hfirst hl hr
  · intro k hk hnot hl hr
    rw [get]
    exact absent k hk hnot hl hr


/-- Freeze helper F1b (`Frozen.renew_pages`): replaces only shared image page caches without
changing any logical record, preserving `RepFrozen fr k s₀`. -/
theorem frozen_renew_pages_eq {fr fr' : snapshot.thaw.Frozen} {k : Model.FrozenK} {s₀ : parse.Input}
    (hfr : RepFrozen fr k s₀)
    (hcall : snapshot.thaw.Frozen.renew_pages fr = .ok fr') :
    RepFrozen fr' k s₀ := by
  unfold snapshot.thaw.Frozen.renew_pages at hcall
  obtain ⟨storage, stored, hcall⟩ := bind_eq_ok hcall
  obtain ⟨levels, lev, hcall⟩ := bind_eq_ok hcall
  obtain ⟨names, nm, hcall⟩ := bind_eq_ok hcall
  obtain ⟨keys, nk, hcall⟩ := bind_eq_ok hcall
  obtain ⟨levelMap, lm, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nameMap, nmap, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nameIntern, ni, hcall⟩ := bind_eq_ok hcall
  obtain ⟨decls, decl, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold scope_backend.FrozenStorage.renew_pages at stored
  obtain ⟨packed, p, stored⟩ := bind_eq_ok stored
  obtain ⟨extra, e, stored⟩ := bind_eq_ok stored
  obtain ⟨levelArgs, l, stored⟩ := bind_eq_ok stored
  obtain ⟨wideMasks, w, stored⟩ := bind_eq_ok stored
  obtain ⟨nats, nat, stored⟩ := bind_eq_ok stored
  obtain ⟨strs, str, stored⟩ := bind_eq_ok stored
  obtain ⟨freeBounds, free, stored⟩ := bind_eq_ok stored
  cases Result.ok_injective stored
  have renewLevels := renewBase hfr.levels.1 lev
  obtain ⟨mapLevel, readLevel, _, _⟩ := renewMap _ _ _ _ _ _ _ _ hfr.levelMap.1 lm
  obtain ⟨mapName, readName, nmapUndo, _⟩ := renewMap _ _ _ _ _ _ _ _ hfr.nameMap.1 nmap
  obtain ⟨mapIntern, readIntern, niUndo, _⟩ := renewMap _ _ _ _ _ _ _ _ hfr.nameIntern.1 ni
  obtain ⟨rows, flatDecls, declReads, declSame, declLen, tail⟩ := hfr.declsMatch
  obtain ⟨mapDecls, readDecls, declUndo, declLen'⟩ := renewMap _ _ _ _ _ _ _ _ flatDecls decl
  obtain ⟨baseImg, ⟨hP, hE, hLA, hWM, hN, hS, hFB, hLv, hNm, hNK, hLM, hNM, hNI, hD, hHi⟩, hExt⟩ :=
    hfr.baseCoherence
  refine {
    hfr with
    packedNodes := renewMatches hfr.packedNodes p
    extra := renewMatches hfr.extra e
    levelArgs := renewMatches hfr.levelArgs l
    wideMasks := renewMatches hfr.wideMasks w
    nats := renewMatches hfr.nats nat
    strs := renewMatches hfr.strs str
    freeBounds := ?_
    levels := renewMatches hfr.levels lev
    names := renewMatches hfr.names nm
    nameKeys := renewMatches hfr.nameKeys nk
    levelMap := ⟨mapLevel, ?_⟩
    nameMap := ⟨mapName, ?_⟩
    nameIntern := ⟨mapIntern, ?_⟩
    declsMatch := ⟨rows, mapDecls, ?_, ?_, declLen'.trans declLen, tail⟩
    undoClear := ⟨nmapUndo.trans hfr.undoClear.1,
      niUndo.trans hfr.undoClear.2.1, declUndo.trans hfr.undoClear.2.2.1,
      hfr.undoClear.2.2.2⟩
    baseCoherence := ⟨baseImg,
      ⟨renewBaseImage hP p, renewBaseImage hE e, renewBaseImage hLA l, renewBaseImage hWM w,
       renewBaseImage hN nat, renewBaseImage hS str, renewBaseImage hFB free,
       renewBaseImage hLv lev, renewBaseImage hNm nm, renewBaseImage hNK nk,
       renewMapImage _ _ _ hLM lm, renewMapImage _ _ _ hNM nmap,
       renewMapImage _ _ _ hNI ni, renewMapImage _ _ _ hD decl, hHi⟩, ?_⟩
  }
  · obtain ⟨sc, flushed, kept⟩ := hfr.freeBounds
    exact ⟨sc, flushed, renewMatches kept free⟩
  · intro u id found
    have old := hfr.levelMap.2 u id ((readLevel u).symm.trans found)
    exact ⟨by simpa only [renewLevels.2.1] using old.1,
      (renewLevels.2.2 _).trans old.2⟩
  · intro key
    exact (readName key).trans (hfr.nameMap.2 key)
  · intro key
    exact (readIntern key).trans (hfr.nameIntern.2 key)
  · intro key
    exact (readDecls key).trans (declReads key)
  · intro key
    exact (readDecls key).trans (declSame key)
  · intro img hImg
    obtain ⟨wb, fa, hfa, hlen, hbi⟩ := hExt img hImg
    rcases renewMapShape _ _ _ decl with rfl | ⟨flat, entries, hflat, renewed, rfl⟩
    · exact ⟨wb, fa, hfa, hlen, hbi⟩
    · rw [hflat] at hfa; cases Option.some.inj hfa
      have hlen' : entries.len = fa.entries.len := by
        obtain ⟨base, -⟩ := flatDecls.flatOK fa hflat
        exact (renewBase base renewed).2.1
      refine ⟨wb, { fa with entries := entries }, rfl, by rw [hlen', hlen], fun bi hbiLt => ?_⟩
      obtain ⟨k, d, hk, hd, hbu⟩ := hbi bi hbiLt
      exact ⟨k, d, hk, hd, renewBaseUncached _ renewed hbu⟩


end

/-- Freeze/thaw helper F1c (`env.Environment.from_loaded`): installs the frozen or loaded
declaration map and name arenas in an environment with no checking cache. -/
theorem env_from_loaded_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {nameKeys : verified_arena.Arena env.NameKey}
    {nameMap : storage.Map (alloc.sync.Arc Str) U32}
    {nameIntern : storage.Map env.NameKey U32}
    {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {ev : env.Environment} {rows : U32 → Option env.Decl}
    (hdecls : ∀ n, lookupDeclInMap decls n = .ok (rows n))
    (hkeyName : ∀ n d, rows n = some d → d.«name» = n)
    (hcall : env.Environment.from_loaded names nameKeys nameMap nameIntern decls = .ok ev) :
    EnvRows ev rows ∧ ev.names = names ∧ ev.name_keys = nameKeys := by
  unfold env.Environment.from_loaded at hcall
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hcall
  obtain ⟨initial, created, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases Result.ok_injective hcall
  have noCache : initial.checking_cache = none := by
    unfold env.Environment.Insts.CoreDefaultDefault.default at created
    iterate 5 obtain ⟨_, _, created⟩ := Leap.Refinement.Fixpoint.bind_eq_ok created
    simp only [core.option.Option.Insts.CoreDefaultDefault.default, bind_ok] at created
    iterate 2 obtain ⟨_, _, created⟩ := Leap.Refinement.Fixpoint.bind_eq_ok created
    cases Result.ok_injective created
    rfl
  refine ⟨⟨hdecls, hkeyName, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  all_goals
    intro cache table found
    change initial.checking_cache = some cache at found
    rw [noCache] at found
    cases found

/-- Freeze helper F1 (`snapshot.thaw.freeze_within`): checks `ensure_quiescent`, `in_module`,
and lease absence before sealing; records visible native verdicts via `native_record_phys_frame`;
seals storage/tables/views and optionally calls `frozen_renew_pages_eq`. Accepts either `RepM`
or `RepMFailed` (a poisoned input is refused by `ensure_quiescent`, returning `s` unchanged). -/
theorem freeze_within_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {budget : Usize}
    {r : core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen)
      (core.io.error.Error × parse.Input)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : snapshot.thaw.freeze_within s budget = .ok r) :
    (∀ fr, r = .Ok fr → k.failed = false ∧ k.Quiescent ∧ RepFrozen fr k s) ∧
    (∀ err s', r = .Err (err, s') →
      (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧
      ArenasExtend s s' ∧ ArenasExtend s' s) := by
  sorry

/-- `snapshot.thaw.freeze`: delegates to `freeze_within` (`pages::LIMIT`). Accepts either `RepM`
or `RepMFailed`: on `.Ok fr`, guarantees `k.failed = false ∧ k.Quiescent ∧ RepFrozen fr k s`;
on `.Err (_, s')`, returns the input with `RepM`/`RepMFailed` and exact arenas intact. -/
theorem freeze_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen)
      (core.io.error.Error × parse.Input)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : snapshot.thaw.freeze s = .ok r) :
    (∀ fr, r = .Ok fr → k.failed = false ∧ k.Quiescent ∧ RepFrozen fr k s) ∧
    (∀ err s', r = .Err (err, s') →
      (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧
      ArenasExtend s s' ∧ ArenasExtend s' s) := by
  sorry

section

open Result Layered.Terms
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Models Leap.Refinement.Levels

private theorem shareFrozenBase {T : Type} {inst : storage.PageRecord T} {b shared : storage.Base T}
    (wf : FlatBaseOK inst b) (call : storage.Base.share b = .ok shared) :
    shared = b := by
  cases hflat : b.flat with
  | some fl => exact baseShareFlat hflat call
  | none =>
    unfold storage.Base.share at call
    simp only [hflat] at call
    obtain ⟨flag, checked, call⟩ := bind_eq_ok call
    obtain ⟨_, empty, call⟩ := bind_eq_ok call
    have vals : b.values.val = [] := by
      have flagTrue := Layered.Terms.massert_ok empty
      subst flag
      simp only [alloc.vec.Vec.is_empty] at checked
      exact List.isEmpty_iff.mp (Result.ok_injective checked)
    have length := wf.memLen hflat
    rw [vals, List.length_nil] at length
    have bLen : b.len = 0#usize := UScalar.eq_of_val_eq length.symm
    have vec : b.values = alloc.vec.Vec.new T := by
      apply alloc.vec.Vec.ext
      exact vals
    have shape : b = ⟨alloc.vec.Vec.new T, 0#usize, none⟩ := by cases b; simp_all
    rw [shape]
    change Result.ok (⟨alloc.vec.Vec.new T, 0#usize, none⟩ : storage.Base T) = Result.ok shared at call
    exact (Result.ok_injective call).symm

private def frozenArena {T : Type} (b : storage.Base T) : verified_arena.Arena T :=
  { base := b, tail := alloc.vec.Vec.new T, «private» := false, leases := 0#usize }

private theorem thawedArena {T : Type} {inst : storage.PageRecord T}
    {b shared : storage.Base T} {a : verified_arena.Arena T}
    (wf : FlatBaseOK inst b) (spread : storage.Base.share b = .ok shared)
    (converted : verified_arena.Arena.from_base shared = .ok a) :
    a = frozenArena b := by
  have eq := shareFrozenBase wf spread
  subst shared
  unfold verified_arena.Arena.from_base at converted
  simp only [lift, alloc.sync.Arc.new, bind_ok] at converted
  exact (Result.ok_injective converted).symm

private theorem thawedScope {f : snapshot.thaw.Frozen} {k : Model.KM} {s₀ : parse.Input}
    {sc : scope_backend.Storage} (hf : RepFrozen f k s₀)
    (call : scope_backend.Storage.from_frozen f.storage = .ok sc) :
    sc.packed = frozenArena f.storage.packed ∧ sc.extra = frozenArena f.storage.extra ∧
    sc.level_args = frozenArena f.storage.level_args ∧ sc.wide_masks = frozenArena f.storage.wide_masks ∧
    sc.nats = frozenArena f.storage.nats ∧ sc.strs = frozenArena f.storage.strs ∧
    sc.free_bounds = frozenArena f.storage.free_bounds ∧ sc.hints.packed = f.storage.hints ∧
    sc.free_names = f.storage.free_names ∧
    scope_backend.TermHints.Insts.CoreDefaultDefault.default =
      .ok { sc.hints with packed := none } ∧
    ∃ init, scope_backend.Storage.Insts.CoreDefaultDefault.default = .ok init ∧
      sc = { init with
        packed := sc.packed, extra := sc.extra, level_args := sc.level_args
        wide_masks := sc.wide_masks, nats := sc.nats, strs := sc.strs
        free_bounds := sc.free_bounds, hints := sc.hints, free_names := sc.free_names } := by
  unfold scope_backend.Storage.from_frozen at call
  obtain ⟨bp, hbp, call⟩ := bind_eq_ok call
  obtain ⟨p, hp, call⟩ := bind_eq_ok call
  obtain ⟨be, hbe, call⟩ := bind_eq_ok call
  obtain ⟨e, he, call⟩ := bind_eq_ok call
  obtain ⟨bl, hbl, call⟩ := bind_eq_ok call
  obtain ⟨l, hl, call⟩ := bind_eq_ok call
  obtain ⟨bw, hbw, call⟩ := bind_eq_ok call
  obtain ⟨w, hw, call⟩ := bind_eq_ok call
  obtain ⟨bn, hbn, call⟩ := bind_eq_ok call
  obtain ⟨n, hn, call⟩ := bind_eq_ok call
  obtain ⟨bs, hbs, call⟩ := bind_eq_ok call
  obtain ⟨st, hst, call⟩ := bind_eq_ok call
  obtain ⟨bf, hbf, call⟩ := bind_eq_ok call
  obtain ⟨fb, hfb, call⟩ := bind_eq_ok call
  obtain ⟨hints, clonedHints, call⟩ := bind_eq_ok call
  obtain ⟨th, initializedHints, call⟩ := bind_eq_ok call
  obtain ⟨freeNames, forkedNames, call⟩ := bind_eq_ok call
  obtain ⟨init, hin, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨_, _, frozenBounds⟩ := hf.freeBounds
  have hPacked : hints = f.storage.hints := by
    cases e : f.storage.hints with
    | none => exact (Result.ok_injective (by simpa [e, core.option.Option.Insts.CoreCloneClone.clone] using clonedHints)).symm
    | some hi => exact (Result.ok_injective (by simpa [e, core.option.Option.Insts.CoreCloneClone.clone,
        alloc.sync.Arc.clone, lift] using clonedHints)).symm
  have hCache : freeNames = f.storage.free_names := by
    unfold verified_cache.Cache.fork at forkedNames
    rw [Leap.Host.Transfer.hashMap_clone_eq core.clone.CloneU128 core.clone.CloneU32
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl),
      bind_ok] at forkedNames
    cases Result.ok_injective forkedNames
    cases f.storage.free_names
    rfl
  have hDefault : th.packed = none := by
    unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at initializedHints
    iterate 2 obtain ⟨_, _, initializedHints⟩ := bind_eq_ok initializedHints
    cases Result.ok_injective initializedHints
    rfl
  refine ⟨thawedArena hf.packedNodes.1 hbp hp, thawedArena hf.extra.1 hbe he,
    thawedArena hf.levelArgs.1 hbl hl, thawedArena hf.wideMasks.1 hbw hw,
    thawedArena hf.nats.1 hbn hn, thawedArena hf.strs.1 hbs hst,
    thawedArena frozenBounds.1 hbf hfb, hPacked, hCache, ?_, init, hin, rfl⟩
  rw [initializedHints]
  congr 1
  cases th
  simp_all

private theorem thawInputCalls {f : snapshot.thaw.Frozen} {k : Model.KM} {s₀ s' : parse.Input}
    {threads : NonZeroUsize} (hf : RepFrozen f k s₀)
    (call : snapshot.thaw.thaw f threads = .ok s') :
    ∃ (init : parse.Input) (terms : term.Terms) (scope : scope_backend.Storage)
      (levels : verified_arena.Arena level_ast.Univ) (levelMap : verified_interner.Interner level_ast.Univ U32)
      (names : verified_arena.Arena (alloc.sync.Arc Str))
      (keys : verified_arena.Arena env.NameKey) (ev : env.Environment),
      parse.Input.new threads = .ok init ∧ term.Terms.new = .ok terms ∧
      scope_backend.Storage.from_frozen f.storage = .ok scope ∧
      levels = frozenArena f.levels ∧ names = frozenArena f.names ∧ keys = frozenArena f.name_keys ∧
      verified_interner.Interner.from_base level_ast.Univ.Insts.CoreHashHash
        level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash f.level_map =
        .ok levelMap ∧
      env.Environment.from_loaded names keys f.name_map f.name_intern f.decls = .ok ev ∧
      parse.views.Input.refresh_context
        { init with
          t := { terms with scope := scope, u := { levels := levels, map := levelMap } }
          env := ev, count := f.count, views := f.views, base_verdicts := f.verdicts } false = .ok s' := by
  simp only [snapshot.thaw.thaw, lift, alloc.sync.Arc.deref, bind_ok] at call
  obtain ⟨terms, ht, call⟩ := bind_eq_ok call
  obtain ⟨scope, hsc, call⟩ := bind_eq_ok call
  obtain ⟨bl, hbl, call⟩ := bind_eq_ok call
  obtain ⟨levels, hl, call⟩ := bind_eq_ok call
  rw [Leap.Host.Transfer.map_clone_eq level_ast.Univ.Insts.CoreCloneClone core.clone.CloneU32
    (by intro u; cases u <;> rfl) (fun _ => rfl), bind_ok] at call
  obtain ⟨levelMap, hlm, call⟩ := bind_eq_ok call
  obtain ⟨init, hi, call⟩ := bind_eq_ok call
  obtain ⟨bn, hbn, call⟩ := bind_eq_ok call
  obtain ⟨names, hn, call⟩ := bind_eq_ok call
  obtain ⟨bk, hbk, call⟩ := bind_eq_ok call
  obtain ⟨keys, hk, call⟩ := bind_eq_ok call
  simp only [Leap.Host.Transfer.map_clone_eq (core.clone.CloneArc Str) core.clone.CloneU32
      (fun _ => rfl) (fun _ => rfl),
    Leap.Host.Transfer.map_clone_eq env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      nameKey_clone (fun _ => rfl),
    Leap.Host.Transfer.map_clone_eq core.clone.CloneU32 (core.clone.CloneArc env.Decl)
      (fun _ => rfl) (fun _ => rfl), bind_ok] at call
  obtain ⟨ev, hev, call⟩ := bind_eq_ok call
  simp only [parse.Input.thaw_views, hf.viewsShared, bind_ok, BuiltinClone] at call
  exact ⟨init, terms, scope, levels, levelMap, names, keys, ev, hi, ht, hsc,
    thawedArena hf.levels.1 hbl hl, thawedArena hf.names.1 hbn hn, thawedArena hf.nameKeys.1 hbk hk,
    hlm, hev, call⟩

private theorem arenaFromBase {T : Type} {b : storage.Base T} {a : verified_arena.Arena T}
    (call : verified_arena.Arena.from_base b = .ok a) :
    a = { base := b, tail := alloc.vec.Vec.new T, «private» := false, leases := 0#usize } := by
  simp only [verified_arena.Arena.from_base, lift, alloc.sync.Arc.new, bind_ok] at call
  exact (Result.ok_injective call).symm

private theorem tryGetFromBase {T : Type} [ArenaRecord T]
    {b : storage.Base T} {a : verified_arena.Arena T}
    (call : verified_arena.Arena.from_base b = .ok a) (i : Usize) :
    verified_arena.Arena.try_get ArenaRecord.record a i = storage.Base.get ArenaRecord.record b i := by
  rw [arenaFromBase call]
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail storage.Base.get
  simp only [lift, alloc.sync.Arc.deref, bind_ok]
  congr 1
  funext found
  cases found with
  | none =>
    cases h : b.flat <;>
      simp [storage.Base.get_packed, h, alloc.vec.Vec.deref, alloc.vec.Vec.new, Slice.from_val,
        slice_get_usize_spec, core.option.Option.as_ref, core.option.Option.is_none]
  | some v => rfl

private theorem flatBasePast {T : Type} {b : storage.Base T} {R : storage.PageRecord T}
    (wf : FlatBaseOK R b) (i : Usize) (hi : b.len.val ≤ i.val) :
    storage.Base.get R b i = .ok none := by
  have large : b.values.val.length ≤ i.val := Nat.le_trans wf.valuesLe hi
  unfold storage.Base.get
  simp only [alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, List.getElem?_eq_none large, bind_ok]
  cases hflat : b.flat with
  | none => rfl
  | some flat =>
    obtain ⟨_, sealed, tail, _, _, _, _⟩ := wf.flatOK flat hflat
    have pastSealed : flat.sealed_len.val ≤ i.val := by omega
    have sub := uscalar_wrapping_sub_val i flat.sealed_len pastSealed
    have pastTail : flat.tail.val.length ≤ (UScalar.wrapping_sub i flat.sealed_len).val := by
      rw [sub]
      omega
    simp only [hflat, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte, storage.Base.get_packed, core.option.Option.as_ref, bind_ok,
      ge_iff_le, UScalar.le_equiv, pastSealed, lift, alloc.vec.Vec.deref, Slice.from_val,
      slice_get_usize_spec]
    change Result.ok flat.tail.val[(UScalar.wrapping_sub i flat.sealed_len).val]? = _
    rw [List.getElem?_eq_none pastTail]

private theorem arenaCellPast {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    (wf : FlatBaseOK ArenaRecord.record a.base) {i : Nat} (hi : arenaLen a ≤ i) :
    arenaCell a i = none := by
  by_cases bound : i ≤ Usize.max
  · have fit : i < 2 ^ UScalarTy.Usize.numBits :=
      Nat.lt_of_le_of_lt bound Leap.Host.Transfer.usize_max_lt_pow
    let j := Usize.ofNatCore i fit
    have val : j.val = i := Usize.ofNatCore_val_eq fit
    have hlen : a.base.len.val ≤ j.val := by simp only [arenaLen] at hi; omega
    have large : a.base.values.val.length ≤ j.val := Nat.le_trans wf.valuesLe hlen
    have sub := uscalar_wrapping_sub_val j a.base.len hlen
    have pastTail : a.tail.val.length ≤ (UScalar.wrapping_sub j a.base.len).val := by
      rw [sub]
      simp only [arenaLen] at hi
      omega
    have base := flatBasePast wf j hlen
    unfold storage.Base.get at base
    simp only [alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, List.getElem?_eq_none large, bind_ok] at base
    have packed : storage.Base.get_packed ArenaRecord.record a.base j = .ok none := by
      cases hflat : a.base.flat with
      | none => simp [storage.Base.get_packed, hflat, core.option.Option.as_ref]
      | some fl => simpa [hflat, core.option.Option.is_none] using base
    have read : verified_arena.Arena.try_get ArenaRecord.record a j = .ok none := by
      simp only [verified_arena.Arena.try_get, storage.Base.get_with_tail, lift,
        alloc.sync.Arc.deref, bind_ok, alloc.vec.Vec.deref, Slice.from_val,
        slice_get_usize_spec, List.getElem?_eq_none large, core.num.Usize.wrapping_sub,
        List.getElem?_eq_none pastTail, packed]
    simpa only [val] using arenaCell_of_try_get read
  · exact arenaCell_of_gt_max _ bound

private theorem arenaFromBaseReads {T : Type} [ArenaRecord T]
    {b : storage.Base T} {a source : verified_arena.Arena T}
    (wf : FlatBaseOK ArenaRecord.record b) (sourceWF : FlatBaseOK ArenaRecord.record source.base)
    (len : b.len.val = arenaLen source)
    (reads : ∀ i : Usize, i.val < b.len.val →
      ∃ v, storage.Base.get ArenaRecord.record b i = .ok (some v) ∧ arenaCell source i.val = some v)
    (call : verified_arena.Arena.from_base b = .ok a) :
    arenaLen a = arenaLen source ∧ ∀ i, arenaCell a i = arenaCell source i := by
  refine ⟨by rw [arenaFromBase call]; simpa [arenaLen, alloc.vec.Vec.new] using len, ?_⟩
  intro i
  by_cases bound : i ≤ Usize.max
  · have fit : i < 2 ^ UScalarTy.Usize.numBits :=
      Nat.lt_of_le_of_lt bound Leap.Host.Transfer.usize_max_lt_pow
    let j := Usize.ofNatCore i fit
    have val : j.val = i := Usize.ofNatCore_val_eq fit
    by_cases small : i < b.len.val
    · obtain ⟨v, read, old⟩ := reads j (by rwa [val])
      have new := arenaCell_of_try_get ((tryGetFromBase call j).trans read)
      exact (by simpa only [val] using new.trans old.symm)
    · have new := arenaCell_of_try_get
        ((tryGetFromBase call j).trans (flatBasePast wf j (by omega)))
      have old := arenaCellPast sourceWF (i := i) (by omega)
      exact (by simpa only [val, old] using new)
  · rw [arenaCell_of_gt_max _ bound, arenaCell_of_gt_max _ bound]


private theorem frozenArenaReads {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    {b : storage.Base T} (wf : FlatBaseOK ArenaRecord.record a.base)
    (matchArena : BaseMatchesArena ArenaRecord.record b a) :
    ArenaReads a (frozenArena b) := by
  have build : verified_arena.Arena.from_base b = .ok (frozenArena b) := by
    simp [verified_arena.Arena.from_base, frozenArena, lift, alloc.sync.Arc.new]
  obtain ⟨len, cell⟩ := arenaFromBaseReads matchArena.1 wf matchArena.2.1 matchArena.2.2 build
  have eq := funext cell
  refine ⟨?_, eq, len⟩
  intro old
  exact ⟨fun i hi => by rw [eq]; exact old.cells i (by rwa [← len]),
    fun i hi => by rw [eq]; exact old.past i (by rwa [← len]), matchArena.1,
    by rw [len]; exact old.bounded⟩

private theorem loadedFreshInst {terms : term.Terms} (ht : term.Terms.new = .ok terms)
    (sc : scope_backend.Storage) (u : term.Universes) :
    InstOK { terms with scope := sc, u := u } := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  iterate 2 obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  obtain ⟨inst, hi, ht⟩ := bind_eq_ok ht
  obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  obtain ⟨lv, hl, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hl
  cases Result.ok_injective hl
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  unfold InstOK
  refine ⟨[], List.Forall₂.nil, ?_⟩
  intro e r got
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at got

private theorem thawedStore {f : snapshot.thaw.Frozen} {k : Model.KM} {s₀ : parse.Input}
    {sc : scope_backend.Storage} (hf : RepFrozen f k s₀)
    (call : scope_backend.Storage.from_frozen f.storage = .ok sc) :
    StoreOK (frozenArena f.levels) sc ∧ termCell sc = termCell s₀.t.scope := by
  obtain ⟨pEq, eEq, lEq, wEq, nEq, sEq, fbEq, _, fnEq, _, init, initialized, scEq⟩ := thawedScope hf call
  obtain ⟨_, _, hrep⟩ := hf.producerRep
  obtain ⟨flushed, flushedCall, frozenBounds⟩ := hf.freeBounds
  obtain ⟨shape, empty, oldStore⟩ := flush_free_tail_spec hrep.packed.terms.phys.store.terms flushedCall
  have packed := frozenArenaReads hrep.packed.packedNodesBase hf.packedNodes
  have extra := frozenArenaReads hrep.packed.extraBase hf.extra
  have lArgs := frozenArenaReads hrep.packed.levelArgsBase hf.levelArgs
  have masks := frozenArenaReads hrep.packed.wideMasksBase hf.wideMasks
  have nats := frozenArenaReads hrep.packed.natsBase hf.nats
  have strs := frozenArenaReads hrep.packed.strsBase hf.strs
  have level := frozenArenaReads hrep.packed.levelsBase hf.levels
  have bounds := frozenArenaReads oldStore.store.free_bounds.base frozenBounds
  rw [← pEq] at packed
  rw [← eEq] at extra
  rw [← lEq] at lArgs
  rw [← wEq] at masks
  rw [← nEq] at nats
  rw [← sEq] at strs
  rw [← fbEq] at bounds
  obtain ⟨_, _, tail, values, _, substCache, absCache, blockCache, _, baseLen, _⟩ :=
    storage_default_empty initialized
  have tail' : sc.free_tail.val = [] := by rw [scEq]; exact tail
  have values' : sc.values.val = [] := by rw [scEq]; exact values
  have subst' : sc.subst_cache.data.contents.entries = [] := by rw [scEq]; exact substCache
  have abs' : sc.abstract_cache.data.contents.entries = [] := by rw [scEq]; exact absCache
  have block' : sc.block_cache.data.contents.entries = [] := by rw [scEq]; exact blockCache
  have baseLen' : sc.base_len = 0#usize := by rw [scEq]; exact baseLen
  have tailVec : sc.free_tail = flushed.free_tail := by
    apply alloc.vec.Vec.ext
    exact tail'.trans empty.symm
  obtain ⟨fb, ft, ftb, hshape⟩ := shape
  have termReads : termCell sc = termCell s₀.t.scope := by
    funext i
    simp only [Leap.EndStatement.termCell, Leap.EndStatement.constLevels,
      packed.cell, extra.cell, lArgs.cell, nats.cell, strs.cell]
  have same : TermStoreSame flushed sc := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, bounds, tailVec, fun ne => False.elim (ne empty), ?_, ?_⟩
    · rw [hshape]; exact packed
    · rw [hshape]; exact extra
    · rw [hshape]; exact lArgs
    · rw [hshape]; exact masks
    · rw [hshape]; exact nats
    · rw [hshape]; exact strs
    · rw [baseLen']; exact Nat.zero_le _
    · exact fun ne => False.elim (ne tail')
  refine ⟨⟨oldStore.of_same level same, ?_, ?_, ?_, ?_, ?_⟩, termReads⟩
  · constructor
    · intro v idx known
      rw [fnEq] at known
      rw [termReads]
      exact (hf.freeNames v idx).mp known
    · intro e v known
      rw [termReads] at known
      rw [fnEq]
      exact (hf.freeNames v e).mpr known
  · exact fun _ _ _ _ got => (cache_has_of_empty abs' got).elim
  · exact fun _ _ _ _ got => (cache_has_of_empty subst' got).elim
  · exact fun _ _ _ got => (cache_has_of_empty block' got).elim
  · intro j mem
    rw [values'] at mem
    cases mem



private theorem arenaReadsExtend {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
    (h : ArenaReads a b) : ArenaExtends a b := fun i x hx => by rwa [h.cell]

private theorem arenaReadsSymm {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
    (h : ArenaReads a b) (ha : ArenaWF a) : ArenaReads b a :=
  ⟨fun _ => ha, h.cell.symm, h.len.symm⟩

private theorem arenasExtendFromReads {s s' : parse.Input}
    (packed : ArenaReads s.t.scope.packed s'.t.scope.packed)
    (extra : ArenaReads s.t.scope.extra s'.t.scope.extra)
    (args : ArenaReads s.t.scope.level_args s'.t.scope.level_args)
    (wide : ArenaReads s.t.scope.wide_masks s'.t.scope.wide_masks)
    (nats : ArenaReads s.t.scope.nats s'.t.scope.nats)
    (strs : ArenaReads s.t.scope.strs s'.t.scope.strs)
    (levels : ArenaReads s.t.u.levels s'.t.u.levels)
    (names : ArenaReads s.env.names s'.env.names)
    (keys : ArenaReads s.env.name_keys s'.env.name_keys)
    (store : TermStoreWF s.t.scope) (levelWF : ArenaWF s.t.u.levels)
    (nameWF : ArenaWF s.env.names) (keyWF : ArenaWF s.env.name_keys) :
    ArenasExtend s s' ∧ ArenasExtend s' s := by
  have prefixVals {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (h : ArenaReads a b) (wf : ArenaWF a) : arenaVals a <+: arenaVals b := by
    rw [h.vals wf]
  refine ⟨⟨⟨prefixVals packed store.packed, prefixVals extra store.extra, prefixVals args store.level_args,
    prefixVals wide store.wide_masks, prefixVals nats store.nats, prefixVals strs store.strs, prefixVals levels levelWF⟩,
    ⟨prefixVals names nameWF, prefixVals keys keyWF⟩,
    ⟨arenaReadsExtend packed, arenaReadsExtend extra, arenaReadsExtend args, arenaReadsExtend wide,
      arenaReadsExtend nats, arenaReadsExtend strs⟩,
    arenaReadsExtend levels, arenaReadsExtend names, arenaReadsExtend keys⟩, ?_⟩
  have p := arenaReadsSymm packed store.packed
  have e := arenaReadsSymm extra store.extra
  have a := arenaReadsSymm args store.level_args
  have w := arenaReadsSymm wide store.wide_masks
  have n := arenaReadsSymm nats store.nats
  have sLit := arenaReadsSymm strs store.strs
  have l := arenaReadsSymm levels levelWF
  have nm := arenaReadsSymm names nameWF
  have nk := arenaReadsSymm keys keyWF
  exact ⟨⟨prefixVals p (packed.wf store.packed), prefixVals e (extra.wf store.extra),
    prefixVals a (args.wf store.level_args), prefixVals w (wide.wf store.wide_masks), prefixVals n (nats.wf store.nats),
    prefixVals sLit (strs.wf store.strs), prefixVals l (levels.wf levelWF)⟩,
    ⟨prefixVals nm (names.wf nameWF), prefixVals nk (keys.wf keyWF)⟩,
    ⟨arenaReadsExtend p, arenaReadsExtend e, arenaReadsExtend a, arenaReadsExtend w,
      arenaReadsExtend n, arenaReadsExtend sLit⟩,
    arenaReadsExtend l, arenaReadsExtend nm, arenaReadsExtend nk⟩

private theorem loadedEnvReadFields {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {keys : verified_arena.Arena env.NameKey} {nameMap : storage.Map (alloc.sync.Arc Str) U32}
    {intern : storage.Map env.NameKey U32} {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {ev : env.Environment}
    (call : env.Environment.from_loaded names keys nameMap intern decls = .ok ev) :
    ev.names = names ∧ ev.name_keys = keys ∧ ev.name_map = nameMap ∧
      ev.name_intern = intern ∧ ev.decls = decls ∧ ev.compact_name_intern = none ∧
      ev.checking_cache = none ∧ ev.written = none ∧ ev.saved_decls_undo = 0#usize ∧
      ev.decls_ledger.holders.val = [] ∧ ev.names_ledger.holders.val = [] := by
  unfold env.Environment.from_loaded at call
  simp only [lift, alloc.sync.Arc.new, Std.bind_ok] at call
  obtain ⟨initial, created, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold env.Environment.Insts.CoreDefaultDefault.default at created
  iterate 5 obtain ⟨_, _, created⟩ := bind_eq_ok created
  simp only [core.option.Option.Insts.CoreDefaultDefault.default, bind_ok] at created
  obtain ⟨declLedger, dl, created⟩ := bind_eq_ok created
  obtain ⟨nameLedger, nl, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    mapLedger_default_holders dl, mapLedger_default_holders nl⟩

private theorem thawedNameKeys {ev ev' : env.Environment} (old : PackedNameKeysOK ev)
    (names : ArenaReads ev.names ev'.names) (keys : ArenaReads ev.name_keys ev'.name_keys)
    (nameMap : ∀ k, nameGet ev' k = nameGet ev k)
    (intern : ∀ k, internGet ev' k = internGet ev k) : PackedNameKeysOK ev' := by
  obtain ⟨⟨oldNames, oldKeys, len, root, rootDisplay, sound, internSound, internComplete, disp⟩,
    strParent, numParent, utf8, spelling⟩ := old.keys
  have newNames := names.wf oldNames
  have newKeys := keys.wf oldKeys
  refine ⟨⟨⟨newNames, newKeys, by rw [names.len, keys.len]; exact len, by rwa [keys.cell],
    by rwa [names.cell], ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q n h
    rw [nameMap] at h
    rw [names.cell]
    exact sound q n h
  · intro q n h
    rw [intern] at h
    rw [keys.cell]
    exact internSound q n h
  · intro i k cell
    rw [keys.cell] at cell
    obtain ⟨n, index, look⟩ := internComplete i k cell
    exact ⟨n, index, (intern _).trans look⟩
  · intro i k inside cell
    rw [keys.cell] at cell
    obtain ⟨d, build, read⟩ := disp i k inside cell
    exact ⟨d, (keyDisplay_agree oldNames newNames (names.vals oldNames) _).trans build,
      by rwa [names.cell]⟩
  · exact fun i p s h => strParent i p s (by rwa [keys.cell] at h)
  · exact fun i p k h => numParent i p k (by rwa [keys.cell] at h)
  · exact fun i p s h => utf8 i p s (by rwa [keys.cell] at h)
  · intro sp fixed n q denoted named
    rw [nameMap]
    exact spelling sp fixed n q (by simpa only [NameKeyDenotes, keys.cell] using denoted)
      (by rwa [names.cell] at named)
  · exact fun i q h => old.displayUtf8 i q (by rwa [names.cell] at h)

private theorem liveEnvOfReads {t t' : term.Terms} {ev ev' : env.Environment} {rows : U32 → Option env.Decl}
    (old : EnvOK t ev synthetic.Context.LIVE rows) (table : EnvRows ev' rows)
    (names : ArenaReads ev.names ev'.names) (nodes : termCell t'.scope = termCell t.scope)
    (levels : arenaLen t'.u.levels = arenaLen t.u.levels)
    (nameSound : ∀ text n, nameGet ev' text = .ok (some n) → arenaCell ev'.names n.val = some text) :
    EnvOK t' ev' synthetic.Context.LIVE rows := by
  exact {
    table
    tyClosed := fun n d h => by unfold TermClosed; rw [nodes]; exact old.tyClosed n d h
    valueClosed := fun n d v hs hd hk => by
      unfold TermClosed; rw [nodes]; exact old.valueClosed n d v hs hd hk
    rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr => by
      unfold TermClosed; rw [nodes]; exact old.rhsClosed n d np ni nm nmin rules k ind r hd hk hr
    resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
      rw [levels]; exact old.resLevel n d np ni ctors rec refl nst all res idx hd hk
    ctorFields := old.ctorFields
    reservedSafe := fun n d text hd hn ht => old.reservedSafe n d text hd (by rwa [names.cell] at hn) ht
    reservedNamed := fun text n _ hr => by
      rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
      obtain ⟨_, lookup, same⟩ := bind_eq_ok hr
      cases Result.ok_injective same
      exact nameSound text n lookup
    rowsNamed := fun n d hd => by rw [names.len]; exact old.rowsNamed n d hd
    namesWF := names.wf old.namesWF
    quotKind := old.quotKind
  }


private theorem artifactMatchesOfReads {s s' : parse.Input} {raw : parse.artifact.Installed}
    {art : Model.Installed} (h : InstalledArtifactMatches s raw art) (grow : ArenasExtend s s')
    (views : s'.views = s.views)
    (names : arenaLen s'.env.names = arenaLen s.env.names)
    (levels : arenaLen s'.t.u.levels = arenaLen s.t.u.levels) :
    InstalledArtifactMatches s' raw art := by
  obtain ⟨hn, hh, ht, hp, hd, ⟨cnt, hcnt, n, forward, backward, named, leveled⟩,
    bs, ns, ls, ts, rows, payload, decoded, rowCount, rowAt, closed⟩ := h
  refine ⟨hn, hh, ht, hp, hd, ⟨cnt, hcnt, n, ?_, ?_, ?_, ?_⟩,
    bs, ns, ls, ts, rows, payload, ?_, rowCount, ?_, ?_⟩
  · intro j nm inside row
    obtain ⟨h, atRow, dn⟩ := forward j nm inside row
    exact ⟨h, atRow, dn.mono grow⟩
  · intro j h atRow
    obtain ⟨nm, row, dn, inside⟩ := backward j h atRow
    rw [names]
    exact ⟨nm, row, dn.mono grow, inside⟩
  · intro i h get
    rw [names]
    exact named i h get
  · intro i h p get
    rw [levels]
    exact leveled i h p get
  · rwa [names]
  · rw [views]; exact rowAt
  · intro e mem zero
    obtain ⟨l, hl, hclosed⟩ := closed e mem zero
    exact ⟨l, hl, hclosed.mono grow.2.2.2.1⟩

private theorem thawedViewsOfReads {s s' : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (h : RepViews s k rows) (quiet : k.Quiescent)
    (views : s'.views = s.views) (root : s'.root = s.root)
    (ownerCount : parse.views.Input.has_unowned_declarations s' =
      parse.views.Input.has_unowned_declarations s)
    (names : arenaLen s'.env.names = arenaLen s.env.names)
    (levels : arenaLen s'.t.u.levels = arenaLen s.t.u.levels)
    (grow : ArenasExtend s s') (back : ArenasExtend s' s) :
    RepViews s' k rows := by
  have noView := quiet.2.2.2.1
  refine {
    rootEq := root.trans h.rootEq
    nativesByIdx := ?_
    nativesByName := ?_
    artifactsMatch := ?_
    registryMatch := ?_
    ownersMatch := ?_
    viewMatch := ?_
    displayRouting := ?_
    quotientDisplay := ?_
    effectiveForward := ?_
    effectiveBackward := ?_
    maskedExact := ?_
    maskOwners := h.maskOwners
    fixedUnrelocated := h.fixedUnrelocated
    writerDisplay := ?_
  }
  · intro idx
    simpa only [parse.views.Input.native_module_name, views] using h.nativesByIdx idx
  · intro raw nm showNm
    simpa only [parse.views.Input.native_module_index, views] using h.nativesByName raw nm showNm
  · intro idx
    obtain ⟨o, get, existsIff, matchesArt⟩ := h.artifactsMatch idx
    refine ⟨o, by rwa [views], existsIff, ?_⟩
    intro raw art got matched
    exact artifactMatchesOfReads (matchesArt raw art got matched) grow views names levels
  · rw [views]
    exact h.registryMatch
  · refine ⟨by rw [ownerCount]; exact h.ownersMatch.1, ?_⟩
    intro hd raw r row dr
    rw [views]
    exact h.ownersMatch.2 _ _ _ row (dr.mono back)
  · rw [views]
    refine ⟨h.viewMatch.1, h.viewMatch.2.1, ?_, ?_⟩
    · intro v current
      rw [noView] at current
      cases current
    · intro x nm row dn
      exact h.viewMatch.2.2.2 x nm row (dn.mono back)
  · rw [views, names]
    refine ⟨?_, h.displayRouting.2.1, ?_, h.displayRouting.2.2.2⟩
    · intro c disp get
      obtain ⟨h1, h2, cn, dn, n1, n2, place⟩ := h.displayRouting.1 c disp get
      exact ⟨h1, h2, cn, dn, n1.mono grow, n2.mono grow, place⟩
    · intro c disp get
      obtain ⟨h1, h2, cn, dn, n1, n2, place⟩ := h.displayRouting.2.2.1 c disp get
      exact ⟨h1, h2, cn, dn, n1.mono grow, n2.mono grow, place⟩
  · intro x raw r q fam eqNm row dr kind notType
    rw [views]
    rcases h.quotientDisplay x raw r q fam eqNm row (dr.mono back) kind notType with dn | ⟨ disp, cs, dn, val, mem ⟩
    · exact .inl (dn.mono grow)
    · exact .inr ⟨disp, cs, dn.mono grow, val, mem⟩
  · intro r hr
    obtain ⟨n, raw, hn, dr⟩ := h.effectiveForward r hr
    exact ⟨n, raw, hn, dr.mono grow⟩
  · intro n raw hr
    obtain ⟨r, mem, dr⟩ := h.effectiveBackward n raw hr
    exact ⟨r, mem, dr.mono grow⟩
  · rw [views]
    apply h.maskedExact.imp
    rintro raw m ⟨dr, d, row, dn, shape, hunsafe⟩
    exact ⟨dr.mono grow, d, row, dn.mono grow, shape, hunsafe⟩
  · intro v current
    rw [noView] at current
    cases current

private theorem loadedLevelMapFields {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {m : storage.Map K V} {out : verified_interner.Interner K V}
    (call : verified_interner.Interner.from_base H E S m = .ok out) :
    out.base = m ∧ out.leases = 0#usize := by
  simp only [verified_interner.Interner.from_base, lift, alloc.sync.Arc.new, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private theorem extendingBaseOfThaw {s s' : parse.Input} {img : flat.Image}
    (w : Layered.Check.ExtendingBaseWitness s img)
    (packed : ArenaReads s.t.scope.packed s'.t.scope.packed)
    (extra : ArenaReads s.t.scope.extra s'.t.scope.extra)
    (args : ArenaReads s.t.scope.level_args s'.t.scope.level_args)
    (wide : ArenaReads s.t.scope.wide_masks s'.t.scope.wide_masks)
    (nats : ArenaReads s.t.scope.nats s'.t.scope.nats)
    (strs : ArenaReads s.t.scope.strs s'.t.scope.strs)
    (levels : ArenaReads s.t.u.levels s'.t.u.levels)
    (names : ArenaReads s.env.names s'.env.names)
    (keys : ArenaReads s.env.name_keys s'.env.name_keys)
    (nodes : termCell s'.t.scope = termCell s.t.scope)
    (decls : ∃ fa, s'.env.decls.flat = some fa ∧
      fa.entries.len.val = w.baseDir.countOf Leap.Image.DECLS ∧
      ∀ (bi : Usize) (hbi : bi.val < w.baseV.decls.size),
        ∃ k d, k.val = (w.baseV.decls[bi.val]'hbi).name ∧
          Leap.Image.declK (w.baseV.decls[bi.val]'hbi) = some d ∧
          Leap.Image.BaseUncached Leap.Image.DeclInst fa.entries bi (k, d)) :
    Layered.Check.ExtendingBaseOK s' img := by
  exact ⟨{
    all := w.all
    baseFmt := w.baseFmt
    baseDir := w.baseDir
    baseV := w.baseV
    loaded := w.loaded
    decoded := w.decoded
    derived := w.derived
    tables := w.tables
    packedLe := by rw [packed.len]; exact w.packedLe
    extraLe := by rw [extra.len]; exact w.extraLe
    levelArgsLe := by rw [args.len]; exact w.levelArgsLe
    wideMasksLe := by rw [wide.len]; exact w.wideMasksLe
    natsLe := by rw [nats.len]; exact w.natsLe
    strsLe := by rw [strs.len]; exact w.strsLe
    levelsLe := by rw [levels.len]; exact w.levelsLe
    namesLe := by rw [names.len]; exact w.namesLe
    prefixKeys := by simp only [keys.cell]; exact w.prefixKeys
    prefixDisplay := by simp only [names.cell]; exact w.prefixDisplay
    prefixLevels := by simp only [levels.cell]; exact w.prefixLevels
    prefixNodes := by simp only [nodes]; exact w.prefixNodes
    prefixPacked := by simp only [packed.cell]; exact w.prefixPacked
    prefixExtra := by simp only [extra.cell]; exact w.prefixExtra
    prefixLevelArgs := by simp only [args.cell]; exact w.prefixLevelArgs
    prefixWideMasks := by simp only [wide.cell]; exact w.prefixWideMasks
    prefixNats := by simp only [nats.cell]; exact w.prefixNats
    prefixStrs := by simp only [strs.cell]; exact w.prefixStrs
    declsFlat := decls
  }⟩

private theorem thawedLevelWF {lv lv' : verified_arena.Arena level_ast.Univ}
    (old : LevelArenaWF lv) (reads : ArenaReads lv lv') : LevelArenaWF lv' := by
  exact ⟨reads.wf old.mem, by simpa only [LevelArenaEarlier, reads.cell] using old.earlier,
    by rw [reads.cell]; exact old.zeroAt0⟩

private theorem hintDefaultsReadFields {h : scope_backend.TermHints}
    (call : scope_backend.TermHints.Insts.CoreDefaultDefault.default = .ok {h with packed := none}) :
    h.heads.leases = 0#usize ∧ h.previous.leases = 0#usize := by
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at call
  obtain ⟨heads, hh, call⟩ := bind_eq_ok call
  obtain ⟨prev, hp, call⟩ := bind_eq_ok call
  have eq := Result.ok_injective call
  exact ⟨(congrArg (fun x : scope_backend.TermHints => x.heads.leases) eq).symm.trans
      (interner_default_leases hh),
    (congrArg (fun x : scope_backend.TermHints => x.previous.leases) eq).symm.trans
      (interner_default_leases hp)⟩

private theorem defaultHintInterner {m : verified_interner.Interner U32 U32}
    (call : verified_interner.Interner.Insts.CoreDefaultDefault.default U32 U32 = .ok m) :
    (∀ k, hintGet m k = .ok none) ∧
    ∀ v, verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m = .ok v → v.val = [] := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at call
  obtain ⟨base, hb, call⟩ := bind_eq_ok call
  simp only [lift, alloc.sync.Arc.new, bind_ok] at call
  obtain ⟨tail, ht, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold storage.Map.Insts.CoreDefaultDefault.default at hb
  obtain ⟨loc, hl, hb⟩ := bind_eq_ok hb
  obtain ⟨rem, _, hb⟩ := bind_eq_ok hb
  cases Result.ok_injective hb
  have empty {hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
      (h : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 U32
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = .ok hm) :
      hm.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  have locEntries := empty hl
  have tailEntries := empty ht
  refine ⟨fun k => ?_, fun v listed => ?_⟩
  · simp [hintGet, verified_interner.Interner.get, storage.Map.get, std.collections.hash.map.HashMap.get,
      locEntries, tailEntries, KernelModel.FiniteMap.search, lift, alloc.sync.Arc.deref,
      core.option.Option.is_none]
  · have locOrder : KernelModel.mapOrder loc = [] :=
      List.perm_nil.mp (locEntries ▸ KernelModel.mapOrder_perm loc)
    have tailOrder : KernelModel.mapOrder tail = [] :=
      List.perm_nil.mp (tailEntries ▸ KernelModel.mapOrder_perm tail)
    have baseLoop (v : alloc.vec.Vec (U32 × U32)) :
        storage.producer.Map.entries_cloned_loop1 core.clone.CloneU32 core.clone.CloneU32
          ⟨[]⟩ v = .ok v := by
      rw [storage.producer.Map.entries_cloned_loop1.eq_1]
      simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_ok]
      rfl
    have tailLoop (v : alloc.vec.Vec (U32 × U32)) :
        verified_interner.Interner.entries_loop1 core.clone.CloneU32 core.clone.CloneU32
          ⟨[]⟩ v = .ok v := by
      rw [verified_interner.Interner.entries_loop1.eq_1]
      simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_ok]
      rfl
    have loop0 (m : verified_interner.Interner U32 U32) (v : alloc.vec.Vec (U32 × U32)) :
        verified_interner.Interner.entries_loop0 U32.Insts.CoreHashHash core.cmp.EqU32
          (alloc.vec.Vec.new _) m v = .ok v := by
      have next : alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new (U32 × U32)) =
          .ok (none, alloc.vec.Vec.new (U32 × U32)) := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next
        split
        · rfl
        · rename_i h
          change ([] : List (U32 × U32)) = _ at h
          contradiction
      erw [verified_interner.Interner.entries_loop0.eq_1, next]
      simp only [bind_ok]
      rfl
    simp only [verified_interner.Interner.entries, storage.producer.Map.entries_cloned,
      lift, alloc.sync.Arc.deref, bind_ok, storage.Map.impl.len, core.option.Option.is_none,
      std.collections.hash.map.HashMap.len, locEntries, List.length_nil,
      SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
      std.collections.hash.map.HashMap.iter, locOrder, tailOrder, Option.isNone_none,
      ↓reduceIte, baseLoop, tailLoop, alloc.vec.IntoIteratorVec.into_iter,
      alloc.vec.Vec.with_capacity] at listed
    obtain ⟨it, hit, listed⟩ := bind_eq_ok listed
    cases Result.ok_injective hit
    erw [loop0] at listed
    simp only [bind_ok] at listed
    rw [← Result.ok_injective listed]
    rfl

private theorem hintChainsOfDefault {s : scope_backend.Storage}
    (call : scope_backend.TermHints.Insts.CoreDefaultDefault.default =
      .ok { s.hints with packed := none }) : HintChainsOK s := by
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at call
  obtain ⟨head, hh, call⟩ := bind_eq_ok call
  obtain ⟨prev, hp, call⟩ := bind_eq_ok call
  have eq := Result.ok_injective call
  have he : head = s.hints.heads := congrArg scope_backend.TermHints.heads eq
  have pe : prev = s.hints.previous := congrArg scope_backend.TermHints.previous eq
  subst head prev
  obtain ⟨heads, listed⟩ := defaultHintInterner hh
  have previous := (defaultHintInterner hp).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k n h; rw [heads] at h; cases Result.ok_injective h
  · intro n p h; rw [previous] at h; cases Result.ok_injective h
  · intro n p h; rw [previous] at h; cases Result.ok_injective h
  · intro n n' p h _; rw [previous] at h; cases Result.ok_injective h
  · intro k h n got; rw [heads] at got; cases Result.ok_injective got
  · intro k k' h got _; rw [heads] at got; cases Result.ok_injective got
  · intro v got
    rw [listed v got]
    simp

private theorem thawSeedFields {threads : NonZeroUsize} {init : parse.Input}
    (call : parse.Input.new threads = .ok init) :
    ContextBuilt init ∧ init.package_verdicts.2.contents.entries = [] ∧ init.string_package = false ∧
    init.dependencies.pages.val = [] ∧ init.clique = none ∧
    declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok init.fingerprints := by
  unfold parse.Input.new at call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨package, hp, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨ctx, hc, call⟩ := bind_eq_ok call
  obtain ⟨arc, ha, call⟩ := bind_eq_ok call
  obtain ⟨memo, hm, call⟩ := bind_eq_ok call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨fp, hfp, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simp only [lift, alloc.sync.Arc.new] at ha
  cases Result.ok_injective ha
  have ctxFields : ctx.generation = 1#u64 ∧ ctx.names = Array.repeat 25#usize none := by
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    exact ⟨rfl, rfl⟩
  have emptyPackage : package.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hp
    obtain ⟨_, _, hp⟩ := bind_eq_ok hp
    cases Result.ok_injective hp
    rfl
  simp only [node_memo.NodeMemo.Insts.CoreDefaultDefault.default] at hm
  cases Result.ok_injective hm
  exact ⟨⟨by rw [ctxFields.1, ctxFields.2]; exact hc, by rw [ctxFields.1]⟩,
    emptyPackage, rfl, rfl, rfl, hfp⟩

/-- `snapshot.thaw.thaw`: from structural `RepFrozen fr k s₀` produces a fresh unpoisoned
`parse.Input` satisfying `RepM s' k.thaw g' 0` with `TermsCellsEq` and `NamesCellsEq` agreeing
with `s₀`. -/
theorem thaw_sim {fr : alloc.sync.Arc snapshot.thaw.Frozen} {k : Model.FrozenK} {s₀ : parse.Input}
    {threads : NonZeroUsize} {s' : parse.Input}
    (hfr : RepFrozen fr k s₀)
    (hcall : snapshot.thaw.thaw fr threads = .ok s') :
    ∃ g', TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧ RepM s' k.thaw g' 0 := by
  obtain ⟨init, terms, sc, levels, lm, names, keys, ev, hi, ht, hsc, lvEq, nmEq, keyEq, hlm, hev, refresh⟩ :=
    thawInputCalls hfr hcall
  obtain ⟨pEq, eEq, lEq, wEq, nEq, sEq, fbEq, hintsEq, _, defaults, _⟩ := thawedScope hfr hsc
  obtain ⟨⟨oldRows, oldMarks⟩, _, oldRep⟩ := hfr.producerRep
  obtain ⟨rows, flatDecls, declReads, sameDecls, declLen, declName, quotValid, _, _, oldViews, ownerMap⟩ :=
    hfr.declsMatch
  obtain ⟨table, _, _⟩ := env_from_loaded_ok declReads declName hev
  obtain ⟨evNames, evKeys, evDisplay, evIntern, evDecls, compact, noCache, written, undo, declLeases, nameLeases⟩ :=
    loadedEnvReadFields hev
  obtain ⟨levelMap, mapLeases⟩ := loadedLevelMapFields hlm
  have rowsEq : oldRows = rows := funext fun n => Result.ok_injective
    ((oldRep.packed.envRows.map n).symm.trans ((sameDecls n).symm.trans (declReads n)))
  subst oldRows
  obtain ⟨ctx, gen, rfl⟩ := Leap.Image.refresh_context_shape refresh
  let out : parse.Input :=
    { init with t := { terms with scope := sc, u := { levels := levels, map := lm } }
                env := ev, count := fr.count, views := fr.views, base_verdicts := fr.verdicts,
                context := ctx, generations := gen }
  have tShape : out.t = { terms with scope := sc, u := { levels := levels, map := lm } } := rfl
  have eShape : out.env = ev := rfl
  have vShape : out.views = fr.views := rfl
  have pRead := frozenArenaReads oldRep.packed.packedNodesBase hfr.packedNodes
  have eRead := frozenArenaReads oldRep.packed.extraBase hfr.extra
  have aRead := frozenArenaReads oldRep.packed.levelArgsBase hfr.levelArgs
  have wRead := frozenArenaReads oldRep.packed.wideMasksBase hfr.wideMasks
  have nRead := frozenArenaReads oldRep.packed.natsBase hfr.nats
  have sRead := frozenArenaReads oldRep.packed.strsBase hfr.strs
  have lRead := frozenArenaReads oldRep.packed.levelsBase hfr.levels
  have nameRead := frozenArenaReads oldRep.packed.namesBase hfr.names
  have keyRead := frozenArenaReads oldRep.packed.nameKeysBase hfr.nameKeys
  rw [← pEq] at pRead
  rw [← eEq] at eRead
  rw [← lEq] at aRead
  rw [← wEq] at wRead
  rw [← nEq] at nRead
  rw [← sEq] at sRead
  rw [← lvEq] at lRead
  rw [← nmEq, ← evNames] at nameRead
  rw [← keyEq, ← evKeys] at keyRead
  obtain ⟨store, nodes⟩ := thawedStore hfr hsc
  rw [← lvEq] at store
  have oldStore := oldRep.packed.terms.phys.store.terms.store
  have oldL := oldRep.packed.terms.phys.levels
  have oldN := oldRep.packed.keys.keys.tables.1
  have oldK := oldRep.packed.keys.keys.tables.2.1
  have cells : TermsCellsEq out.t s₀.t :=
    ⟨fun i x h => by rwa [nodes] at h, fun i x h => by rwa [nodes],
      pRead.len, lRead.vals oldL.mem⟩
  have nameCells : NamesCellsEq out.env s₀.env := ⟨nameRead.vals oldN, keyRead.vals oldK⟩
  refine ⟨⟨rows, []⟩, cells, nameCells, ?_⟩
  change RepM out k.thaw ⟨rows, []⟩ 0
  have levelsWF := thawedLevelWF oldL lRead
  have displayLookup (n : Str) : nameGet ev n = nameGet s₀.env n := by
    change lookupStrU32 ev.name_map n = lookupStrU32 s₀.env.name_map n
    rw [evDisplay]; exact hfr.nameMap.2 n
  have internLookup (n : env.NameKey) : internGet ev n = internGet s₀.env n := by
    change lookupNameKeyMap ev.name_intern n = lookupNameKeyMap s₀.env.name_intern n
    rw [evIntern]; exact hfr.nameIntern.2 n
  have declLookup (n : U32) : lookupDeclInMap ev.decls n = lookupDeclInMap s₀.env.decls n := by
    rw [evDecls]; exact sameDecls n
  have newKeys := thawedNameKeys oldRep.packed.keys nameRead keyRead displayLookup internLookup
  have newLive : EnvOK out.t out.env synthetic.Context.LIVE rows :=
    liveEnvOfReads oldRep.live table nameRead nodes lRead.len
      newKeys.keys.tables.2.2.2.2.2.1
  have hterms : PackedTermsPhysOK out.t := by
    refine ⟨⟨store, levelsWF, loadedFreshInst ht sc _⟩, ?_, ?_⟩
    · intro u id found
      change lookupLevelMap lm.base u = .ok (some id) at found
      rw [levelMap] at found
      obtain ⟨inside, read⟩ := hfr.levelMap.2 u id found
      have lvlen : arenaLen levels = fr.levels.len.val := by rw [lvEq]; simp [frozenArena, arenaLen, alloc.vec.Vec.new]
      refine ⟨by change id.val < arenaLen levels; rwa [lvlen], ?_⟩
      have fromBase : verified_arena.Arena.from_base fr.levels = .ok levels := by
        rw [lvEq]; simp [verified_arena.Arena.from_base, frozenArena, lift, alloc.sync.Arc.new]
      have got := arenaCell_of_try_get ((tryGetFromBase fromBase _).trans read)
      change arenaCell levels id.val = some u
      have index : (⟨BitVec.ofNat System.Platform.numBits id.val⟩ : Usize).val = id.val := by
        change (BitVec.ofNat System.Platform.numBits id.val).toNat = id.val
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have idFit : id.val ≤ U32.max := by rw [Leap.Image.u32max_eq]; have h := id.hBounds; exact Nat.le_pred_of_lt h
        exact Nat.lt_of_le_of_lt (Nat.le_trans idFit Layered.Terms.u32_max_le_usize_max)
          Leap.Host.Transfer.usize_max_lt_pow
      rwa [index] at got
    · intro i str cell
      exact oldRep.packed.terms.strsUtf8 i str (by rwa [sRead.cell] at cell)
  have termsLen : termLen out.t.scope = termLen s₀.t.scope := pRead.len
  have hfrThaw : k.thaw = k := by
    have nonroot := hfr.quiescent.2.1
    cases k
    simpa [Model.KM.thaw] using nonroot
  have owned : parse.views.Input.has_unowned_declarations out =
      parse.views.Input.has_unowned_declarations {s₀ with views := fr.views} := by
    unfold parse.views.Input.has_unowned_declarations
    simp only [env.Environment.impl.decls, bind_ok, vShape, eShape, evDecls]
    change (Layered.Session.mapLen fr.decls >>= _) = (Layered.Session.mapLen s₀.env.decls >>= _)
    rw [declLen]
  obtain ⟨grow, back⟩ := arenasExtendFromReads (s := {s₀ with views := fr.views}) (s' := out)
    pRead eRead aRead wRead nRead sRead lRead nameRead keyRead oldStore oldL.mem oldN oldK
  have root := (input_new_fresh_facts hi).2.2.2.2.2.2.1
  have views : RepViews out k.thaw rows := by
    rw [hfrThaw]
    exact thawedViewsOfReads oldViews hfr.quiescent vShape
      (show out.root = s₀.root from root.trans (oldViews.rootEq.trans hfr.quiescent.2.1).symm)
      owned nameRead.len lRead.len grow back
  have coh : ∃ baseImg, SingleBaseImage out baseImg ∧
      ∀ img, baseImg = some img → Layered.Check.ExtendingBaseOK out img := by
    obtain ⟨img, shared, extending⟩ := hfr.baseCoherence
    refine ⟨img, ?_, ?_⟩
    · simpa only [SingleBaseImage, tShape, eShape, pEq, eEq, lEq, wEq, nEq, sEq, fbEq,
        lvEq, evNames, evKeys, nmEq, keyEq, levelMap, evDisplay, evIntern, evDecls,
        frozenArena, hintsEq] using shared
    · intro base hbase
      obtain ⟨w, d⟩ := extending base hbase
      exact extendingBaseOfThaw w pRead eRead aRead wRead nRead sRead lRead nameRead keyRead
        nodes (by simpa only [eShape, evDecls] using d)
  have bound : ArenasBounded out := by
    refine ⟨(pRead.wf oldStore.packed).bounded, (eRead.wf oldStore.extra).bounded,
      (aRead.wf oldStore.level_args).bounded, (wRead.wf oldStore.wide_masks).bounded,
      (nRead.wf oldStore.nats).bounded, (sRead.wf oldStore.strs).bounded, store.terms.store.free_bounds.bounded,
      levelsWF.mem.bounded, (nameRead.wf oldN).bounded, (keyRead.wf oldK).bounded⟩
  have noLease : Unleased out := by
    obtain ⟨heads, prev⟩ := hintDefaultsReadFields defaults
    simp only [Unleased, tShape, eShape, evNames, evKeys, nmEq, keyEq, lvEq, pEq, eEq, lEq, wEq,
      nEq, sEq, fbEq, frozenArena, declLeases, nameLeases, mapLeases, undo, heads, prev, and_self]
  have hPacked : RepPacked out rows := by
    refine {
      envRows := table
      keys := newKeys
      bounded := bound
      terms := hterms
      termNames := ⟨?_, ?_⟩
      envNames := by rw [nameRead.len]; exact oldRep.packed.envNames
      envHandles := ?_
      quotValid := quotValid
      unleased := noLease
      compactNone := compact
      packedNodesBase := by simpa only [tShape, pEq, frozenArena] using hfr.packedNodes.1
      extraBase := by simpa only [tShape, eEq, frozenArena] using hfr.extra.1
      levelArgsBase := by simpa only [tShape, lEq, frozenArena] using hfr.levelArgs.1
      wideMasksBase := by simpa only [tShape, wEq, frozenArena] using hfr.wideMasks.1
      natsBase := by simpa only [tShape, nEq, frozenArena] using hfr.nats.1
      strsBase := by simpa only [tShape, sEq, frozenArena] using hfr.strs.1
      freeBoundsBase := store.terms.store.free_bounds.base
      levelsBase := by simpa only [tShape, lvEq, frozenArena] using hfr.levels.1
      namesBase := by simpa only [eShape, evNames, nmEq, frozenArena] using hfr.names.1
      nameKeysBase := by simpa only [eShape, evKeys, keyEq, frozenArena] using hfr.nameKeys.1
      levelMapFlat := by simpa only [tShape, levelMap] using hfr.levelMap.1
      nameMapFlat := by simpa only [eShape, evDisplay] using hfr.nameMap.1
      nameInternFlat := by simpa only [eShape, evIntern] using hfr.nameIntern.1
      declsFlat := by simpa only [eShape, evDecls] using flatDecls
      baseCoherence := coh
      ownerMapOK := ownerMap
      hintsOK := ?_
      hintChains := ?_
    }
    · intro i u cell
      rw [nameRead.len]
      exact oldRep.packed.termNames.levels i u (by rwa [lRead.cell] at cell)
    · intro i n cell
      rw [nameRead.len]
      exact oldRep.packed.termNames.nodes i n (by rwa [nodes] at cell)
    · intro n d row
      unfold DeclHandlesIn
      rw [termsLen, lRead.len]
      exact oldRep.packed.envHandles n d row
    · intro h eq
      rw [termsLen, nameRead.len]
      exact hfr.hintsMatch.2 _ (by simpa only [tShape, hintsEq, hfr.hintsMatch.1] using eq)
    · exact hintChainsOfDefault defaults
  obtain ⟨_, _, failed, noTx, noUndo, _, nameReader, levelReader, exprReader, _, _, _,
    noStores, noJobs, _, _, notRecording⟩ := input_new_rep hi
  obtain ⟨built, emptyPackage, noString, noDeps, noClique, freshFp⟩ := thawSeedFields hi
  let before := { init with
    t := out.t
    env := out.env
    count := out.count
    views := out.views
    base_verdicts := out.base_verdicts }
  have refresh' : parse.views.Input.refresh_context before false = .ok out := refresh
  have cached : CachedContextOK out := (refresh_context_cached (inp := before) built refresh').2.2.2
  have noMark : k.thaw.toK.marks = [] := by simp [hfrThaw, Model.KM.toK, hfr.quiescent.2.2.1]
  obtain ⟨nameMapUndo, nameInternUndo, declsUndo, modulesUndo, ordinalsUndo, artifactsUndo,
    copiesUndo, copyOfUndo, ownerUndo⟩ := hfr.undoClear
  have environmentJournal : EnvJournaled out.env ([] : List _) :=
    EnvJournaled.nil (by simpa only [eShape, evDecls] using declsUndo)
      (by simpa only [eShape, evDisplay] using nameMapUndo)
      (by simpa only [eShape, evIntern] using nameInternUndo)
  have noMarkModel : RepMarksModel k.thaw.toK ⟨rows, []⟩ := by
    refine ⟨by simp [noMark], ?_, by simp [noMark], ?_, ?_⟩
    · simp [noMark]
    · intro i hi
      simp at hi
    · intro i hi
      simp at hi
  have marks : RepMarksM out k.thaw ⟨rows, []⟩ 0 := by
    refine {
      mark := ?_
      readers := ⟨nameReader, levelReader, exprReader⟩
      transaction := noTx
      parents := ?_
      owners := ?_
      journaled := environmentJournal
      modules := by simp [ViewMapJournaled, Journaled, vShape, modulesUndo]
      ordinals := by simp [ViewMapJournaled, Journaled, vShape, ordinalsUndo]
      artifacts := by simp [ViewMapJournaled, Journaled, vShape, artifactsUndo]
      copies := by simp [ViewMapJournaled, Journaled, vShape, copiesUndo]
      copyOf := by simp [ViewMapJournaled, Journaled, vShape, copyOfUndo]
      ownerUndo := ownerUndo
      viewChain := ?_
      chain := ?_
      nameChain := ?_
      depUndo := ?_
      outermost := fun _ => noUndo
      depUndoDesc := ?_
      outermostUndo := ?_
      constant := ?_
      model := noMarkModel
      markViews := ?_
    }
    all_goals simp
  have plain (u : U32) : ¬ MarkedB out.dependencies u := by
    change ¬ MarkedB init.dependencies u
    simp [MarkedB, memoFlag, noDeps]
  have entry : EntryPhys out := by
    have readerSound {P : U32 → Prop} {m : parse.IndexMap} {ids : List U32}
        (idle : IndexIdle m ids 0) (valid : ∀ i ∈ ids, P i) : IndexMapOK P m := by
      refine ⟨fun v mem => valid v ?_, fun j v read => ?_⟩
      · rw [idle.2.2.1] at mem
        exact List.mem_of_mem_drop mem
      · change KernelModel.FiniteMap.lookup m.sparse.contents j = some v at read
        rw [idle.2.2.2.1] at read
        cases read
    refine ⟨⟨⟨readerSound nameReader ?_, readerSound levelReader ?_, readerSound exprReader (by simp)⟩,
      notRecording, ?_⟩, noClique⟩
    · intro n mem
      simp only [List.mem_singleton] at mem
      subst n
      exact ⟨.Root, newKeys.rootKey⟩
    · intro l mem
      simp only [List.mem_singleton] at mem
      subst l
      exact ⟨.Zero, levelsWF.zeroAt0⟩
    · unfold DepClosed
      rw [show out.recording_deps = false from notRecording]
      exact ⟨fun u _ h _ => (plain u h).elim, fun u h => (plain u h).elim, fun _ _ => by change memoFlag init.dependencies _ = false; simp [memoFlag, noDeps]⟩
  have caches : RepCaches out ⟨rows, []⟩ := by
    refine {
      cached := cached
      packageHolder := ?_
      baseHolder := ?_
      pool := fun st mem => ?_
      poolPhys := fun st mem => ?_
      entry := entry
      literals := ⟨fun eq => ?_, fun u _ dep _ => ?_⟩
      fingerprints := FingerprintsValidFor.empty freshFp
      constant := ⟨notRecording, written⟩
    }
    · intro ctx known n mem
      change (n, true) ∈ init.package_verdicts.2.contents.entries at mem
      rw [emptyPackage] at mem
      cases mem
    · exact HolderOK.grow hfr.verdictsHolder grow.2.2.1 grow.2.2.2.1
        (IndexExtends.of_extends (arenaReadsExtend keyRead))
        (IndexExtends.of_extends (arenaReadsExtend nameRead))
        (fun n d read => ⟨d, by rwa [declLookup], RowKept.refl d⟩)
    · have : out.stores.val = [] := noStores
      simp [this] at mem
    · have : out.stores.val = [] := noStores
      simp [this] at mem
    · change init.string_package = true at eq
      rw [noString] at eq
      cases eq
    · unfold DepMarked at dep
      rw [show out.recording_deps = false from notRecording] at dep
      exact False.elim (plain u dep)
  have noJobs' : out.jobs.val = [] := noJobs
  have jobs : RepJobs out k.thaw.toK ⟨rows, []⟩ := by
    apply RepJobs.of_empty noJobs'
    apply RepJobsModel.of_all_checked noJobs'
    intro e mem
    rw [hfrThaw, Model.KM.toK] at mem
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
    exact hfr.quiescent.2.2.2.2 m hm
  exact {
    notFailed := ⟨failed, by rw [hfrThaw]; exact hfr.quiescent.1⟩
    packed := hPacked
    partialShape := fun n d h => oldRep.partialShape _ _ (by rwa [declLookup] at h)
    live := newLive
    views := views
    marks := marks
    caches := caches
    jobs := jobs
  }

end

/-- Certified flat-image encoding invariant relating an immutable format-v10 flat `Image` to the
quiescent source input `s₀` and bootstrap registry payload `bootstrap` it was encoded from
(`snapshot.encode.encode`, `snapshot/thaw.rs:151-200`, `stateful-layer-m6.md` §5.2 I):
carries the loader witness (`Loaded`), decoded projection (`decodeProjection`), derived section
agreement (`DerivedAgree`), inductive encoder table invariants (`EncoderTablesOK`), row-level
agreement with `s₀` (`WriterRowsWith`), and exact `BOOTSTRAP` section bytes (`bootstrapEq`). -/
structure ImageEncodesInput (img : flat.Image) (s₀ : parse.Input) (bootstrap : List UInt8) : Prop where
  certified : ∃ (all : Slice U8) (baseFmt : Leap.Image.ImageFormat)
      (baseDir : Leap.Image.Directory) (baseV : Leap.Image.ImageProjection),
    Leap.Image.Loaded all baseDir img ∧
    Leap.Image.decodeProjection baseFmt (Leap.Image.bytesOf all) = some baseV ∧
    Leap.Image.DerivedAgree baseFmt (Leap.Image.bytesOf all) baseV ∧
    Layered.Check.EncoderTablesOK (Leap.Image.bytesOf all) baseDir baseV ∧
    Leap.Image.WriterRowsWith s₀ baseV.rows.registry baseV.rows ∧
    Layered.Check.WriterSectionsAgree s₀ (Leap.Image.bytesOf all) baseDir bootstrap
  bootstrapEq : ∃ bs, flat.Image.bootstrap img = .ok bs ∧ bytesOfU8List bs.val = bootstrap

/-- The bytes a `ByteBuf` holds, as the file-sink model of `Image/Writer.lean` sees them. -/
def ByteBuf.sink (b : ByteBuf) : FileSink := ⟨b.bytes.map u8OfUInt8, b.pos⟩

private theorem roundtripSinkByte (b : U8) : u8OfUInt8 (UInt8.ofNat b.val) = b := by
  apply UScalar.eq_of_val_eq
  change (UInt8.ofNat b.val).toNat = b.val
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]

private theorem sinkWrite (buf : ByteBuf) (bs : List U8) :
    (buf.writeBytes (bytesOfU8List bs)).sink = buf.sink.put bs := by
  cases bs with
  | nil => simp [ByteBuf.writeBytes, bytesOfU8List, FileSink.put]
  | cons b tail =>
    have roundtrip : (bytesOfU8List (b :: tail)).map u8OfUInt8 = b :: tail := by
      unfold bytesOfU8List
      rw [List.map_map]
      change List.map (fun x : U8 => u8OfUInt8 (UInt8.ofNat x.val)) (b :: tail) = _
      rw [show (fun x : U8 => u8OfUInt8 (UInt8.ofNat x.val)) = id from funext roundtripSinkByte, List.map_id]
    unfold ByteBuf.writeBytes FileSink.put ByteBuf.sink
    simp only [bytesOfU8List, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.cons_ne_nil, List.length_map, List.map_append, List.map_take, List.map_drop,
      List.map_replicate]
    have zeroByte : u8OfUInt8 (0 : UInt8) = 0#u8 := by rfl
    have length : (buf.bytes.map u8OfUInt8).length = buf.bytes.length := by simp
    rw [zeroByte]
    simp only [List.length_cons, List.length_map]
    change FileSink.mk
      ((buf.bytes.map u8OfUInt8 ++ List.replicate (buf.pos - buf.bytes.length) 0#u8).take buf.pos ++
        (bytesOfU8List (b :: tail)).map u8OfUInt8 ++
        (buf.bytes.map u8OfUInt8 ++ List.replicate (buf.pos - buf.bytes.length) 0#u8).drop
          (buf.pos + (b :: tail).length))
      (buf.pos + (b :: tail).length) = _
    rw [roundtrip, List.take_append, List.drop_append, List.take_replicate, List.drop_replicate,
      length, Nat.min_self]
    have h : (buf.pos - buf.bytes.length) - (buf.pos + (b :: tail).length - buf.bytes.length) = 0 := by omega
    rw [h]
    simp only [List.replicate_zero, List.append_nil, List.length_cons]

private theorem u64OfPos (p : Nat) (bounded : p ≤ U64.max) :
    (UScalar.mk (BitVec.ofNat 64 p) : U64).val = p := by
  change (BitVec.ofNat 64 p).toNat = p
  rw [U64.max_eq] at bounded
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem seekSuccess {w w' : ByteBuf} {pos : Int} {n : U64} {ioErr : core.io.error.Error}
    (call : (if 0 ≤ pos ∧ pos ≤ (U64.max : Int) then
      Result.ok ((.Ok ⟨BitVec.ofNat 64 pos.toNat⟩ : core.result.Result U64 core.io.error.Error),
        { w with pos := pos.toNat })
      else Result.ok ((.Err ioErr : core.result.Result U64 core.io.error.Error), w)) = .ok (.Ok n, w')) :
    (0 ≤ pos ∧ pos < (2 ^ 64 : Int)) ∧ n.val = pos.toNat ∧ w' = { w with pos := pos.toNat } := by
  split at call
  next valid =>
    obtain ⟨number, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    cases core.result.Result.Ok.inj number
    have bound : pos.toNat ≤ U64.max := by omega
    refine ⟨⟨valid.1, ?_⟩, u64OfPos _ bound, rfl⟩
    rw [U64.max_eq] at valid
    norm_num at valid ⊢
    omega
  next _ => cases (Prod.mk.inj (Result.ok_injective call)).1

/-- `ByteBuf`'s writer and seeker follow the file-sink model. -/
theorem byteBuf_sinkFollows (ioErr : core.io.error.Error) :
    SinkFollows (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr) ByteBuf.sink where
  write_all := by
    intro w s w' h
    simp only [ByteBuf.writeInst] at h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact sinkWrite w s.val
    · cases (Prod.mk.inj (Result.ok_injective h)).1
  flush := by
    intro w w' h
    exact congrArg ByteBuf.sink (Prod.mk.inj (Result.ok_injective h)).2.symm
  seek := by
    intro w p n w' h
    cases p with
    | Start start =>
      obtain ⟨_, value, rfl⟩ := seekSuccess (pos := (start.val : Int)) h
      rw [value, Int.toNat_natCast]
      exact ⟨rfl, rfl⟩
    | Current delta =>
      obtain ⟨fit, value, rfl⟩ := seekSuccess (pos := (w.pos : Int) + delta.val) h
      rw [value]
      exact ⟨by simp only [FileSink.seekPos, ByteBuf.sink, fit, true_and, ↓reduceIte], rfl⟩
    | End delta =>
      obtain ⟨fit, value, rfl⟩ := seekSuccess (pos := (w.bytes.length : Int) + delta.val) h
      rw [value]
      exact ⟨by simp only [FileSink.seekPos, ByteBuf.sink, List.length_map, fit, true_and, ↓reduceIte], rfl⟩
  stream_position := by
    intro w n w' h
    simp only [ByteBuf.seekInst] at h
    split at h
    next valid =>
      obtain ⟨number, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj number
      exact ⟨u64OfPos _ valid, rfl⟩
    next _ => cases (Prod.mk.inj (Result.ok_injective h)).1

/-- O1: an image `flat.Image.load` accepts from a backing exposing `bytes` passes the directory reading on
those bytes, at either bootstrap flag (`loadDirectory` does not read it; `LoaderAgrees.load_spec`). -/
theorem loadDirectory_of_load {backing : Backing} {bytes : List UInt8} {src : U64 × U64}
    {img : alloc.sync.Arc flat.Image} {fp : U64} (boot : Bool) (w64 : System.Platform.numBits = 64)
    (hb : BackingBytes backing bytes) (hfp : _root_.flat.fingerprint = Result.ok fp)
    (h : flat.Image.load backing src = .ok (.Ok img)) :
    ∃ d, Leap.Image.loadDirectory (Leap.Image.formatOfWith boot src fp) ⟨bytes.toArray⟩ = .ok d := by
  let mapped : _root_.flat.mapped.Mapped := ⟨(alloc.sync.Arc.deref backing).inst.as_ref
    (alloc.sync.Arc.deref backing).value⟩
  have run : Kernel.flat.Image.from_mapped mapped src = .ok (.Ok img) := by
    simpa only [Kernel.flat.Image.load, _root_.flat.mapped.Mapped.new, bind_ok] using h
  unfold Kernel.flat.Image.from_mapped at run
  obtain ⟨⟨all, aligned⟩, observed, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  cases aligned with
  | false =>
    obtain ⟨_, _, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    cases Result.ok_injective run
  | true =>
    obtain ⟨read, hasBytes, rfl⟩ := hb
    have readSame := Leap.Image.observe_read observed
    change (alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value = .ok all at readSame
    have sameRead := Result.ok_injective (hasBytes.symm.trans readSame)
    subst read
    have accepted := Leap.Image.load_spec backing src all observed hfp w64
    rw [h] at accepted
    have image := (WP.spec_ok _).mp accepted
    change ∃ d, Leap.Image.loadDirectory (Leap.Image.formatOf src fp) (Leap.Image.bytesOf all) = .ok d
    cases dir : Leap.Image.loadDirectory (Leap.Image.formatOf src fp) (Leap.Image.bytesOf all) with
    | error err => rw [dir] at image; exact (False.elim image)
    | «ok» d => exact ⟨d, rfl⟩

section

open Result Layered.Terms
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Image (BaseUncached ArenaUncached WriterInputOK DeclRowsLookup DeclInst Shadowed
  NamesUTF8 keyView displayView)

private theorem arenaTryGetOfCell {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    {i : Usize} {x : T} (cell : arenaCell a i.val = some x) :
    verified_arena.Arena.try_get ArenaRecord.record a i = .ok (some x) := by
  have bound : i.val ≤ Usize.max := by scalar_tac
  have idx : Usize.ofNatCore i.val (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega) = i := UScalar.eq_of_val_eq rfl
  unfold arenaCell at cell
  simp only [bound, ↓reduceDIte] at cell
  rw [idx] at cell
  have existsRead : ∃ o, verified_arena.Arena.try_get ArenaRecord.record a i = .ok o := by
    by_contra no
    simp [no] at cell
  rw [dite_eq_left existsRead] at cell
  exact (Classical.choose_spec existsRead).trans (congrArg Result.ok cell)


private theorem baseUncachedOfGet {T : Type} {R : storage.PageRecord T}
    {b : storage.Base T} {i : Usize} {v : T} (wf : FlatBaseOK R b)
    (read : storage.Base.get R b i = .ok (some v)) : BaseUncached R b i v := by
  have original := read
  unfold storage.Base.get at read
  unfold BaseUncached storage.producer.Base.get_uncached
  simp only [alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, bind_ok] at read ⊢
  cases value : b.values.val[i.val]? with
  | some x =>
    simp only [value, bind_ok] at read ⊢
    cases Option.some.inj (Result.ok_injective read)
    exact ⟨.Borrowed v, rfl, rfl⟩
  | none =>
    simp only [value, bind_ok] at read ⊢
    cases bf : b.flat with
    | none => simp [bf, core.option.Option.is_none] at read
    | some fl =>
      simp only [bf, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at read
      simp only [bf, core.option.Option.as_ref, core.option.Option.expect, ofOption, bind_ok]
      by_cases inPrefix : i.val < fl.prefix_len.val
      · have hp := wf.flatOK fl bf
        have somePages : fl.pages.isSome := hp.2.2.2.2.1 (by omega)
        obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp somePages
        obtain ⟨v', hd, got⟩ := wf.get_prefix bf hpg inPrefix
        cases Option.some.inj (Result.ok_injective (got.symm.trans original))
        refine ⟨.Owned v, ?_, rfl⟩
        have below : ¬ i ≥ fl.prefix_len := by
          intro h
          change fl.prefix_len.val ≤ i.val at h
          omega
        simp only [below, ↓reduceIte, hpg, core.option.Option.as_ref, core.option.Option.expect, ofOption,
          bind_ok, storage.page_cache.Pages.decode_uncached, storage.page_cache.Cache.decode_uncached,
          lift, alloc.sync.Arc.deref, hd]
      · have past : i ≥ fl.prefix_len := Nat.le_of_not_gt inPrefix
        exact ⟨.Borrowed v, by simp only [past, ↓reduceIte, read,
          core.option.Option.expect, ofOption, bind_ok], rfl⟩

private theorem arenaUncachedOfCell {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    (wf : ArenaWF a) {i : Usize} {v : T} (cell : arenaCell a i.val = some v) :
    ArenaUncached ArenaRecord.record a i v := by
  have read := arenaTryGetOfCell cell
  unfold ArenaUncached storage.producer.Arena.get_uncached
  simp only [verified_arena.Arena.base_len, verified_arena.Arena.impl.base,
    storage.Base.impl.len, lift, alloc.sync.Arc.deref, bind_ok]
  by_cases hlt : i.val < a.base.len.val
  · have below : i < a.base.len := hlt
    simp only [below, ↓reduceIte]
    have hsize : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    have hiv : i.val ≤ Usize.max := by scalar_tac
    have hlv : a.base.len.val ≤ Usize.max := by scalar_tac
    have hb := wf.bounded
    unfold arenaLen at hb
    have hwrap : (core.num.Usize.wrapping_sub i a.base.len).val = i.val + (Usize.max + 1) - a.base.len.val := by
      rw [core.num.Usize.wrapping_sub_val_eq, hsize]
      rw [show i.val + (Usize.max + 1 - a.base.len.val) = i.val + (Usize.max + 1) - a.base.len.val by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have htail : a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none :=
      List.getElem?_eq_none (by rw [hwrap]; omega)
    have base : storage.Base.get ArenaRecord.record a.base i = .ok (some v) := by
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail at read
      unfold storage.Base.get
      simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val,
        htail] at read ⊢
      cases hval : a.base.values.val[i.val]? with
      | some x => simpa only [hval] using read
      | none =>
        cases flat : a.base.flat with
        | some f => simpa only [hval, flat, core.option.Option.is_none, Option.isNone_some,
            Bool.false_eq_true, ↓reduceIte] using read
        | none =>
          simp [hval, flat, storage.Base.get_packed, core.option.Option.as_ref] at read
    exact baseUncachedOfGet wf.base base
  · have past : ¬ i < a.base.len := hlt
    have index : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record a i = .ok v := by
      unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
      unfold verified_arena.Arena.try_get at read
      simp only [lift, bind_ok, alloc.sync.Arc.deref] at read ⊢
      rw [read, bind_ok]
      rfl
    exact ⟨.Borrowed v, by simp only [past, ↓reduceIte, index, bind_ok], rfl⟩


private theorem baseImagePrefix {T : Type} {b : storage.Base T} {image : flat.Image} {n : Usize}
    (call : storage.producer.Base.image_prefix b = .ok (some (image, n))) :
    ∃ fl pg, b.flat = some fl ∧ fl.pages = some pg ∧ pg.cache.image = image := by
  unfold storage.producer.Base.image_prefix at call
  simp only [alloc.vec.Vec.is_empty, bind_ok] at call
  by_cases empty : b.values.val.isEmpty = true
  · simp only [empty, ↓reduceIte] at call
    cases hf : b.flat with
    | none => simp [hf, core.option.Option.as_ref] at call
    | some fl =>
      cases hp : fl.pages with
      | none => simp [hf, hp, core.option.Option.as_ref] at call
      | some pg =>
        simp only [hf, hp, core.option.Option.as_ref, storage.page_cache.Pages.image,
          lift, alloc.sync.Arc.deref, bind_ok] at call
        exact ⟨fl, pg, rfl, hp, (Prod.mk.inj (Option.some.inj (Result.ok_injective call))).1⟩
  · simp [empty] at call

private theorem arenaImagePrefix {T : Type} {a : verified_arena.Arena T} {image : flat.Image} {n : Usize}
    (call : storage.producer.Arena.image_prefix a = .ok (some (image, n))) :
    ∃ fl pg, a.base.flat = some fl ∧ fl.pages = some pg ∧ pg.cache.image = image := by
  apply baseImagePrefix (n := n)
  simpa only [storage.producer.Arena.image_prefix, verified_arena.Arena.impl.base,
    lift, alloc.sync.Arc.deref, bind_ok] using call

private theorem mapImagePrefix {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) {m : storage.Map K V} {image : flat.Image} {n : Usize}
    (call : storage.producer.Map.image_prefix H E S m = .ok (some (image, n))) :
    ∃ fa fl pg, m.flat = some fa ∧ fa.entries.flat = some fl ∧ fl.pages = some pg ∧ pg.cache.image = image := by
  unfold storage.producer.Map.image_prefix at call
  cases hflat : m.flat with
  | none => simp [hflat, core.option.Option.as_ref] at call
  | some fa =>
    simp only [hflat, core.option.Option.as_ref, lift, alloc.sync.Arc.deref, bind_ok] at call
    obtain ⟨fl, pg, hfl, hpg, himg⟩ := baseImagePrefix call
    exact ⟨fa, fl, pg, rfl, hfl, hpg, himg⟩

private theorem uncachedMatches {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    (wf : ArenaWF a) : ArenaUncachedMatches a := by
  intro i hi
  obtain ⟨x, read⟩ := wf.cells i hi
  exact ⟨x, read, fun j hj => arenaUncachedOfCell wf (by rwa [hj])⟩

private theorem declRowsLookupOfFlat {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (wf : FlatMapOK DeclInst lookupDeclInMap m true (fun _ => True)) : DeclRowsLookup m := by
  intro fa hfa
  obtain ⟨base, rows, size, read, unique, found, absent⟩ := wf.flatOK fa hfa
  refine ⟨rows, size, fun i hi => baseUncachedOfGet base (read i hi), unique, fun k => ?_⟩
  have overlays (unshadowed : ¬ Shadowed m k) :
      m.«local».contents.lookup k = none ∧ m.removed.map.contents.lookup k = none := by
    refine ⟨(Leap.Image.finite_lookup_none _ _).mpr ?_, (Leap.Image.finite_lookup_none _ _).mpr ?_⟩
    · exact fun v mem => unshadowed (.inl ⟨v, mem⟩)
    · exact fun v mem => unshadowed (.inr (List.mem_map.mpr ⟨(k, v), mem, rfl⟩))
  constructor
  · intro d inRows no
    obtain ⟨i, hi, row⟩ := List.getElem_of_mem inRows
    have firstMatch : ∀ j (hj : j < i), (rows[j]'(by omega)).1 ≠ (rows[i]'hi).1 := by
      intro j hj same
      have jlt : j < (rows.map Prod.fst).length := by simpa using Nat.lt_trans hj hi
      have ilt : i < (rows.map Prod.fst).length := by simpa using hi
      have sameKey : (rows.map Prod.fst)[j]'jlt = (rows.map Prod.fst)[i]'ilt := by
        simpa only [List.getElem_map] using same
      exact Nat.ne_of_lt hj (unique.getElem_inj_iff.mp sameKey)
    simpa only [row] using found i hi firstMatch (by rw [row]; exact (overlays no).1)
      (by rw [row]; exact (overlays no).2)
  · intro noRow no
    exact absent k trivial noRow (overlays no).1 (overlays no).2

set_option backward.isDefEq.respectTransparency false in
private theorem storeCacheLookup (c : verified_cache.Cache) (v : U32) :
    ∃ k, verified_cache.pack v 0#u32 0#u32 = .ok k ∧
      verified_cache.Cache.get c (v, 0#u32, 0#u32) = .ok (c.data.contents.lookup k) := by
  have pack : ∃ k, verified_cache.pack v 0#u32 0#u32 = .ok k := by
    unfold verified_cache.pack
    simp only [lift, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := pack
  refine ⟨k, hk, ?_⟩
  change (do
    let packed ← verified_cache.pack v 0#u32 0#u32
    let o ← std.collections.hash.map.HashMap.get core.cmp.EqU128
      U128.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U128) U128.Insts.CoreHashHash core.cmp.EqU128 c.data packed
    match o with
    | none => Result.ok none
    | some _ => Result.ok o) = _
  rw [hk, bind_tc_ok]
  unfold std.collections.hash.map.HashMap.get
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u128⟩]
  simp only [bind_ok, bind_tc_ok]
  change (match c.data.contents.lookup k with
    | none => Result.ok none
    | some _ => Result.ok (c.data.contents.lookup k)) = _
  cases c.data.contents.lookup k <;> rfl

private theorem canonicalFreeOfStore {s : scope_backend.Storage} (wf : FreeNamesOK s) (v e : U32) :
    termCell s e.val = some (.Free v) ↔ scope_backend.Storage.is_canonical_free s v e = .ok true := by
  obtain ⟨packedKey, packed, read⟩ := storeCacheLookup s.free_names v
  have same : CacheHas s.free_names v 0#u32 0#u32 e ↔ s.free_names.data.contents.lookup packedKey = some e := by
    constructor
    · rintro ⟨k, hk, found⟩
      cases Result.ok_injective (packed.symm.trans hk)
      exact found
    · intro found
      exact ⟨packedKey, packed, found⟩
  have compared :
      scope_backend.Storage.is_canonical_free s v e = .ok true ↔ s.free_names.data.contents.lookup packedKey = some e := by
    unfold scope_backend.Storage.is_canonical_free
    rw [read, bind_ok]
    cases found : s.free_names.data.contents.lookup packedKey with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    | some x =>
      change Result.ok (decide (x = e)) = Result.ok true ↔ some x = some e
      simp
  exact ⟨fun h => compared.mpr (same.mp (wf.complete e v h)),
    fun h => wf.sound v e (same.mpr (compared.mp h))⟩

private theorem freeUniqueOfStore {s : scope_backend.Storage} (wf : TermStoreWF s) (free : FreeNamesOK s)
    (i j : Nat) (v : U32) (hi : i < arenaLen s.packed) (hj : j < arenaLen s.packed)
    (fromI : termCell s i = some (.Free v)) (fromJ : termCell s j = some (.Free v)) : i = j := by
  have bound := wf.packedBound
  have max : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max_eq, UScalarTy.numBits]
  let i' : U32 := UScalar.ofNatCore i (by omega)
  let j' : U32 := UScalar.ofNatCore j (by omega)
  have equal : i' = j' := free.unique (e1 := i') (e2 := j') (by simpa [i'] using fromI) (by simpa [j'] using fromJ)
  exact congrArg UScalar.val equal

private theorem writerStoreOfPacked {s : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPacked s rows) : WriterStoreOK s := by
  have term := h.terms.phys.store.terms
  have store := term.store
  have free := h.terms.phys.store.freeNames
  have key := h.keys.keys
  obtain ⟨namesWF, keysWF, nameLength, root, nameRoot, _, _, internAt, _⟩ := key.tables
  have viewText (text : Str) : displayView text = strToUTF8? text := by
    simp only [displayView, strToUTF8?, List.map_toArray]
  have rowsAt (n : U32) (d : env.Decl) (found : lookupDeclInMap s.env.decls n = .ok (some d)) :
      rows n = some d := Result.ok_injective ((h.envRows.map n).symm.trans found)
  refine {
    packedBound := store.packedBound
    termStoreWF := store
    extraBound := store.extraLe.trans store.packedBound
    levelArgsBound := store.levelArgsBound
    wideMasksBound := store.wideMasksBound
    natsBound := store.natsLe.trans store.packedBound
    strsBound := store.strsLe.trans store.packedBound
    levelsPos := h.terms.levelsPos
    levelsBound := h.bounded.levels
    levelsWF := term.levelsWF
    namesPos := namesWF.some_lt nameRoot
    namesBound := h.bounded.names
    namesLenEq := nameLength
    packedUncached := uncachedMatches store.packed
    extraUncached := uncachedMatches store.extra
    levelArgsUncached := uncachedMatches store.level_args
    wideMasksUncached := uncachedMatches store.wide_masks
    natsUncached := uncachedMatches store.nats
    strsUncached := uncachedMatches store.strs
    levelsUncached := uncachedMatches term.levelsWF
    namesUncached := uncachedMatches namesWF
    nameKeysUncached := uncachedMatches keysWF
    writerInput := ⟨fun n d found => h.envRows.names n d (rowsAt n d found), declRowsLookupOfFlat h.declsFlat⟩
    declNames := ?_
    utf8 := ?_
    nameKeysNodup := ?_
    termDecodes := ?_
    freeCanon := fun e v _ => canonicalFreeOfStore free v e
    freeUnique := freeUniqueOfStore store free
    hintChains := h.hintChains
  }
  · intro n d found
    have row := rowsAt n d found
    have bound := (h.envNames n d row).1
    rwa [h.envRows.names n d row] at bound
  · refine ⟨?_, ?_⟩
    · intro i nm cell
      simpa only [viewText] using h.keys.displayUtf8 i nm cell
    · intro i k cell
      cases k with
      | Root => rfl
      | Str p text =>
        obtain ⟨textValue, hname⟩ := key.utf8 i p text cell
        change (Option.map (Leap.SessionTheory.KeyView.str p.val) (displayView text)).isSome = true
        rw [viewText, hname]; rfl
      | Num p n => rfl
  · intro i j k _ _ hi hj
    obtain ⟨a, aVal, ha⟩ := internAt i k hi
    obtain ⟨b, bVal, hb⟩ := internAt j k hj
    cases Option.some.inj (Result.ok_injective (ha.symm.trans hb))
    exact aVal.symm.trans bVal
  · intro e hi
    obtain ⟨raw, read⟩ := term.decodes e hi
    obtain ⟨node, readNode⟩ := rawTermDenotes_cell read
    obtain ⟨p, readPacked⟩ := termCell_packed readNode
    have metadata := term.cells e p raw readPacked read
    refine ⟨p, raw, readPacked, read, raw_levels_in term.levelsIn read, metadata, ?_⟩
    intro saturated
    obtain ⟨n, readSlow, nEq, nBound⟩ := metadata.freeSat saturated
    rw [← free_bound_lookup_expect store.packed readPacked saturated] at readSlow
    obtain ⟨value, readValue, readSlow⟩ := bind_eq_ok readSlow
    cases value with
    | none => simp [core.option.Option.expect, ofOption] at readSlow
    | some f =>
      cases Result.ok_injective readSlow
      exact ⟨_, readValue, nBound, nEq⟩

private theorem writerImageOfPacked {s : parse.Input} {img : Option flat.Image}
    (coherent : SingleBaseImage s img) : SingleBaseImageCoherent s img := by
  obtain ⟨p, e, l, w, n, str, _, u, names, keys, _, _, _, decls, hints⟩ := coherent
  have arena {T : Type} {a : verified_arena.Arena T}
      (fact : ∀ fl, a.base.flat = some fl → ∀ pg, fl.pages = some pg → img = some pg.cache.image) :
      ∀ im count, storage.producer.Arena.image_prefix a = .ok (some (im, count)) → img = some im := by
    intro im count run
    obtain ⟨fl, pg, hfl, hpg, rfl⟩ := arenaImagePrefix run
    exact fact fl hfl pg hpg
  refine ⟨arena p, arena e, arena l, arena w, arena n, arena str, arena u, arena names, arena keys, ?_, hints⟩
  intro im count run
  obtain ⟨fa, fl, pg, hfa, hfl, hpg, rfl⟩ := mapImagePrefix _ _ _ run
  exact decls fa hfa fl hfl pg hpg

/-- A quiescent `RepM` input meets the writer's input invariants and the single-base-image premise. -/
theorem repM_writer_inputs {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (hq : k.Quiescent) :
    Layered.Check.WriterStoreOK s ∧
      ∃ baseOpt, Layered.Check.SingleBaseImageCoherent s baseOpt ∧
        ∀ img, baseOpt = some img → Layered.Check.ExtendingBaseOK s img := by
  obtain ⟨base, coherent, extending⟩ := hrep.packed.baseCoherence
  exact ⟨writerStoreOfPacked hrep.packed, base, writerImageOfPacked coherent, extending⟩

end

section

open Result Leap.Refinement.Fixpoint Leap.Refinement.Models

/-- A successful enumerated scan establishes the predicate at every remaining ordinal. -/
private theorem enumeratedSliceAll {T P : Type} {pred : core.ops.function.FnMut P (Usize × T) Bool}
    {Q : Nat → T → Prop} {p₀ : P}
    (correct : ∀ i x b p', pred.call_mut p₀ (i, x) = .ok (b, p') → p' = p₀ ∧ (b = true → Q i.val x)) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) (p : P) r,
      StdModel.all (core.iter.traits.iterator.IteratorEnumerate
        (core.iter.traits.iterator.IteratorSliceIter T)) pred it p = .ok (true, r) →
      p = p₀ → it.count.val + (sliceRest it.iter).length ≤ Usize.max →
      ∀ (i : Nat) (x : T), (sliceRest it.iter)[i]? = some x → Q (it.count.val + i) x := by
  partial_induct StdModel.all
  intro loop ih it p r call hp fits i x0 found
  subst p
  beta_reduce at call
  obtain ⟨⟨item, it'⟩, next, call⟩ := bind_eq_ok call
  change core.iter.adapters.enumerate.IteratorEnumerate.next
    (core.iter.traits.iterator.IteratorSliceIter T) it = .ok (item, it') at next
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next
  obtain ⟨⟨o, tail⟩, sliced, next⟩ := bind_eq_ok next
  change core.slice.iter.IteratorSliceIter.next it.iter = .ok (o, tail) at sliced
  obtain ⟨head, remainder⟩ := slice_next_rest sliced
  cases hrest : sliceRest it.iter with
  | nil => simp [hrest] at found
  | cons x xs =>
    rw [hrest] at head remainder fits found
    simp only [List.head?_cons, List.tail_cons, List.length_cons] at head remainder fits
    subst o
    obtain ⟨count, add, next⟩ := bind_eq_ok next
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
    have addBound : it.count.val + (1#usize).val ≤ Usize.max := by
      change it.count.val + 1 ≤ Usize.max
      omega
    have plus := Usize.add_spec addBound
    rw [add, WP.spec_ok] at plus
    have countVal : count.val = it.count.val + 1 := plus
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨keep, p'⟩, test, call⟩ := bind_eq_ok call
    obtain ⟨rfl, entails⟩ := correct it.count x keep p' test
    cases keep with
    | false => simp [uncurry_apply_pair] at call
    | true =>
      simp only [uncurry_apply_pair, ↓reduceIte] at call
      cases i with
      | zero =>
        cases Option.some.inj found
        simpa using entails rfl
      | succ j =>
        simp only [List.getElem?_cons_succ] at found
        have carried := ih ⟨tail, count⟩ _ r call rfl (by
          simp only [remainder]
          omega) j x0 (by rwa [remainder])
        simpa [countVal, Nat.add_assoc, Nat.add_comm 1] using carried

private theorem bootstrapLayoutAccepted {s : parse.Input}
    {sections : Slice (U32 × Array U8 32#usize)} {toolchain : Array U8 32#usize}
    {reg : alloc.vec.Vec U8}
    (call : parse.artifact.io.bootstrap.encode_bootstrap_registry s sections toolchain = .ok (.Ok reg)) :
    parse.views.bootstrap.Input.bootstrap_layout_writable s sections = .ok true := by
  unfold parse.artifact.io.bootstrap.encode_bootstrap_registry at call
  obtain ⟨b, checked, call⟩ := bind_eq_ok call
  cases b with
  | true => exact checked
  | false =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call

private theorem bootstrapSectionOrdinals {s : parse.Input} {sections : Slice (U32 × Array U8 32#usize)}
    (call : parse.views.bootstrap.Input.bootstrap_layout_writable s sections = .ok true) :
    parse.views.Input.has_unowned_declarations s = .ok false ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash s.views.artifacts = .ok sections.len ∧
      ∀ i p, sections.val[i]? = some p →
        ∃ o : U32, lookupModU32 s.views.modules p.1 = .ok (some o) ∧ o.val = i := by
  unfold parse.views.bootstrap.Input.bootstrap_layout_writable at call
  have base : s.views.base = 0#usize := by
    by_contra no
    simp [no] at call
  simp only [base, ↓reduceIte] at call
  have current : core.option.Option.is_none s.views.current = true := by
    by_contra no
    simp only [no, ite_false, Result.ok.injEq, Bool.false_eq_true] at call
  simp only [current, ↓reduceIte] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨native, _⟩, _, call⟩ := bind_eq_ok call
  have named : native = true := by
    cases native with
    | true => rfl
    | false => simp at call
  simp only [named] at call
  obtain ⟨moduleLen, _, call⟩ := bind_eq_ok call
  have modules : moduleLen = sections.len := by
    by_contra no
    simp only [no, ite_false, Result.ok.injEq, Bool.false_eq_true] at call
  simp only [modules, ↓reduceIte] at call
  obtain ⟨artifactLen, artifactCount, call⟩ := bind_eq_ok call
  have artifacts : artifactLen = sections.len := by
    by_contra no
    simp only [no, ite_false, Result.ok.injEq, Bool.false_eq_true] at call
  simp only [artifacts, ↓reduceIte] at call
  obtain ⟨unowned, foundUnowned, call⟩ := bind_eq_ok call
  have allOwned : unowned = false := by
    cases unowned with
    | true => simp at call
    | false => rfl
  simp only [allOwned, Bool.false_eq_true, ↓reduceIte] at call
  obtain ⟨iter, sliceCall, call⟩ := bind_eq_ok call
  have rest : sliceRest iter = sections.val := by
    unfold core.slice.Slice.iter at sliceCall
    cases Result.ok_injective sliceCall
    simp [sliceRest]
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, core.iter.traits.iterator.Iterator.all.default,
    bind_ok] at call
  obtain ⟨⟨all, remaining⟩, ordered, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨allOwned ▸ foundUnowned, artifacts ▸ artifactCount, ?_⟩
  let pred :=
    parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool
  have accepted (ord : Usize) (p : U32 × Array U8 32#usize) (b : Bool) (state : parse.Input)
      (run : pred.call_mut s (ord, p) = .ok (b, state)) :
      state = s ∧ (b = true → ∃ o : U32, lookupModU32 s.views.modules p.1 = .ok (some o) ∧
        o.val = ord.val) := by
    change parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
      s (ord, p) = .ok (b, state) at run
    unfold parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut at run
    obtain ⟨o, lookup, run⟩ := bind_eq_ok run
    have lookup' : lookupModU32 s.views.modules p.1 = .ok o := lookup
    cases o with
    | none =>
      simp only [core.option.Option.is_some_and, bind_ok] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, fun no => by cases no⟩
    | some o =>
      simp only [core.option.Option.is_some_and, bind_ok,
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once,
        lift] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      refine ⟨rfl, fun test => ⟨o, lookup', ?_⟩⟩
      have value : UScalar.cast .Usize o = ord := of_decide_eq_true test
      rw [← value]
      exact (Layered.Terms.cast_usize_val o).symm
  have extracted := enumeratedSliceAll (p₀ := s) (pred := pred)
    (Q := fun ord (p : U32 × Array U8 32#usize) =>
      ∃ o : U32, lookupModU32 s.views.modules p.1 = .ok (some o) ∧ o.val = ord) accepted ⟨iter, 0#usize⟩ s remaining ordered rfl (by
    change 0 + (sliceRest iter).length ≤ Usize.max
    simpa only [rest, Nat.zero_add] using sections.property)
  intro i p lookup
  obtain ⟨ord, mapped, value⟩ := extracted i p (by simpa only [rest] using lookup)
  change ord.val = 0 + i at value
  exact ⟨ord, mapped, by simpa only [Nat.zero_add] using value⟩

private def registryEncoded :
    Sum (alloc.vec.Vec U8) (core.result.Result (alloc.vec.Vec U8) (error_ast.Error error.Diagnostic)) → Prop
  | .inl _ | .inr (.Ok _) => True
  | .inr (.Err _) => False

private theorem u8_list_zip_eq_mod : ∀ (xs ys : List U8), xs.length = ys.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (List.zip xs ys) =
      Result.ok (decide (xs = ys))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
    simp only [List.zip_cons_cons, List.allM]
    have htl := u8_list_zip_eq_mod xs ys (by simpa using hlen)
    by_cases hxy : x = y
    · subst hxy
      have heq : liftFun2 core.cmp.impls.PartialEqU8.eq x x = Result.ok true := by
        simp [liftFun2, core.cmp.impls.PartialEqU8.eq]
      rw [heq]; simp only [bind_tc_ok]; simpa using htl
    · have hne : liftFun2 core.cmp.impls.PartialEqU8.eq x y = Result.ok false := by
        simp [liftFun2, core.cmp.impls.PartialEqU8.eq, hxy]
      rw [hne]; simp only [bind_tc_ok]; simp [hxy]; rfl

private theorem u8_array_ne_false {n : Usize} {a b : Array U8 n}
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = Result.ok false) :
    a = b := by
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq at h
  have hlen : a.val.length = b.val.length := a.property.trans b.property.symm
  simp only [hlen, ↓reduceIte] at h
  have compare :
      (fun p : U8 × U8 => match p with
        | (x, y) => do
          let different ← core.cmp.PartialEqU8.ne x y
          Result.ok (decide (different ≠ true))) =
      (fun (x, y) => core.cmp.PartialEqU8.eq x y) := by
    funext p
    rcases p with ⟨x, y⟩
    by_cases same : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU8.eq, same]
  rw [compare, u8_list_zip_eq_mod _ _ hlen] at h
  have htrue : decide (a.val = b.val) = true := by
    cases hd : decide (a.val = b.val) <;> simp [hd] at h
    rfl
  exact Std.Array.ext _ _ (of_decide_eq_true htrue)

private theorem identitiesReadArtifacts
    (sections : Slice (U32 × Array U8 32#usize)) :
    ∀ (iter : core.slice.iter.Iter (U32 × Array U8 32#usize)) (s : parse.Input)
      (toolchain : Array U8 32#usize) (writer : parse.artifact.wire.Writer) (magic : Slice U8) output,
      parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0 sections iter s toolchain writer magic =
        .ok output →
      registryEncoded output →
      ∀ p ∈ sliceRest iter,
        ∃ installed, lookupArtifactMap s.views.artifacts p.1 = .ok (some installed) ∧
          installed.hash = p.2 ∧ installed.toolchain = toolchain := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0
  intro loop ih iter s toolchain writer magic output call good p member
  beta_reduce at call
  obtain ⟨⟨o, iter'⟩, next, call⟩ := bind_eq_ok call
  obtain ⟨head, remainder⟩ := slice_next_rest next
  cases hrest : sliceRest iter with
  | nil => simp [hrest] at member
  | cons q qs =>
    rw [hrest] at head remainder member
    simp only [List.head?_cons, List.tail_cons] at head remainder
    subst o
    obtain ⟨installed, found, call⟩ := bind_eq_ok call
    have lookup : lookupArtifactMap s.views.artifacts q.1 = .ok (some installed) := by
      unfold storage.Map.Insts.CoreOpsIndexIndexShared0QV.index at found
      obtain ⟨o, get, found⟩ := bind_eq_ok found
      cases o with
      | none => simp [core.option.Option.expect, ofOption] at found
      | some a =>
        simp only [core.option.Option.expect, ofOption] at found
        cases Result.ok_injective found
        exact get
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at call
    obtain ⟨hashDiff, hhashDiff, call⟩ := bind_eq_ok call
    cases hashDiff with
    | true =>
      simp only [↓reduceIte, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact False.elim good
    | false =>
      have hhashEq : installed.hash = q.2 := u8_array_ne_false hhashDiff
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨_, checked, call⟩ := bind_eq_ok call
      obtain ⟨tcDiff, htcDiff, checked⟩ := bind_eq_ok checked
      cases tcDiff with
      | true =>
        simp only [↓reduceIte] at checked
        cases Result.ok_injective checked
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact False.elim good
      | false =>
        have htcEq : installed.toolchain = toolchain := u8_array_ne_false htcDiff
        rcases List.mem_cons.mp member with rfl | old
        · exact ⟨installed, lookup, hhashEq, htcEq⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at checked
          iterate 3 obtain ⟨_, _, checked⟩ := bind_eq_ok checked
          obtain ⟨byte, _, checked⟩ := bind_eq_ok checked
          cases Result.ok_injective checked
          exact ih _ _ _ _ _ _ call good p (by rwa [remainder])

private theorem bootstrapSectionArtifacts {s : parse.Input}
    {sections : Slice (U32 × Array U8 32#usize)} {toolchain : Array U8 32#usize} {reg : alloc.vec.Vec U8}
    (call : parse.artifact.io.bootstrap.encode_bootstrap_registry s sections toolchain = .ok (.Ok reg)) :
    ∀ p ∈ sections.val,
      ∃ installed, lookupArtifactMap s.views.artifacts p.1 = .ok (some installed) ∧
        installed.hash = p.2 ∧ installed.toolchain = toolchain := by
  have layout := bootstrapLayoutAccepted call
  unfold parse.artifact.io.bootstrap.encode_bootstrap_registry at call
  rw [layout, bind_ok] at call
  simp only [↓reduceIte, lift, bind_ok] at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨count, writer⟩, _, call⟩ := bind_eq_ok call
  cases count with
  | Err err => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨iter, hiter, call⟩ := bind_eq_ok call
    obtain ⟨output, wrote, call⟩ := bind_eq_ok call
    have good : registryEncoded output := by
      cases output with
      | inl v => trivial
      | inr out =>
        cases Result.ok_injective call
        trivial
    have rest : sliceRest iter = sections.val := by
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
      cases Result.ok_injective hiter
      simp [sliceRest]
    simpa only [rest] using identitiesReadArtifacts sections iter s toolchain writer _ output wrote good

private theorem artifactKey_value (i : U32) :
    (UInt32.ofNat i.val).toNat = i.val := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
  exact i.hBounds

private theorem artifactKey_injective :
    Function.Injective (fun i : U32 => UInt32.ofNat i.val) := by
  intro i j eq
  apply UScalar.eq_of_val_eq
  simpa only [artifactKey_value] using congrArg UInt32.toNat eq

/-- Every model artifact has a concrete entry, including when the registry uses its local hash map. -/
private theorem artifactCount_le {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) {len : Usize}
    (read : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.artifacts = .ok len) :
    k.artifacts.length ≤ len.val := by
  obtain ⟨n, hn, hval⟩ := hrep.views.registryMatch.2.2.2.1
  have eq := Result.ok_injective (hn.symm.trans read)
  subst eq
  exact Nat.le_of_eq hval.symm

private theorem artifactOfLookup {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (views : RepViews s k rows) {idx : U32} {inst : parse.artifact.Installed}
    (read : lookupArtifactMap s.views.artifacts idx = .ok (some inst)) :
    ∃ art, k.artifactOf (UInt32.ofNat idx.val) = some art ∧ InstalledArtifactMatches s inst art := by
  obtain ⟨o, found, existsArt, relate⟩ := views.artifactsMatch idx
  have eq := Result.ok_injective (found.symm.trans read)
  cases art : k.artifactOf (UInt32.ofNat idx.val) with
  | none =>
    have someArt := existsArt.mp (by rw [eq]; rfl)
    rw [art] at someArt
    cases someArt
  | some a => exact ⟨a, rfl, relate inst a eq art⟩

private theorem registryRowName {s : parse.Input} {inst : parse.artifact.Installed}
    {art : Model.Installed} {tbl : Slice U8} {ns ts : List Nat} {ls : List (Nat × Nat)}
    {rs : List Leap.Image.BootRow}
    (coupled : InstalledArtifactMatches s inst art)
    (bytes : storage.packed.MappedArtifactRows.encoded_tables inst.rows = .ok tbl)
    (decoded : Leap.Image.decodeArtifactTables (arenaLen s.env.names) (u8ListToUInt8 tbl.val) =
      some (ns, ls, ts, rs)) (i : Nat) (hi : i < rs.length) :
    ∃ (h : U32) (nm : Model.Name), h.val = (rs[i]'hi).name ∧ art.rows[i]? = some nm ∧ DenotesName s h nm := by
  obtain ⟨_, _, _, _, _, ⟨cnt, hcnt, cntLength, _, rowsBackward, _, _⟩,
    tbl', ns', ls', ts', rs', bytes', decoded', rowLength, physicalRow, _⟩ := coupled
  cases Result.ok_injective (bytes'.symm.trans bytes)
  cases Option.some.inj (decoded'.symm.trans decoded)
  have cntBound := cnt.hBounds
  let ru := Usize.ofNatCore i (by omega)
  have rv : ru.val = i := rfl
  obtain ⟨h, _, get, nameVal, _, _⟩ := physicalRow i hi ru rv
  obtain ⟨nm, read, denote, _⟩ := rowsBackward ru h get
  exact ⟨h, nm, nameVal, by simpa only [rv] using read, denote⟩

private theorem registryCoversModules {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {sections : Slice (U32 × Array U8 32#usize)}
    (hrep : RepM s k g ctr) (hinv : k.Inv) {toolchain : Array U8 32#usize}
    {reg : alloc.vec.Vec U8}
    (call : parse.artifact.io.bootstrap.encode_bootstrap_registry s sections toolchain = .ok (.Ok reg)) :
    ∀ idx, (k.artifactOf idx).isSome →
      ∃ (ord : Nat) (hord : ord < sections.val.length),
        UInt32.ofNat (sections.val[ord]'hord).1.val = idx := by
  obtain ⟨_, count, ordinals⟩ := bootstrapSectionOrdinals (bootstrapLayoutAccepted call)
  let ids := sections.val.map (fun p => UInt32.ofNat p.1.val)
  have subset : ids ⊆ k.artifacts.map Prod.fst := by
    intro idx mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨inst, read, _, _⟩ := bootstrapSectionArtifacts call p hp
    obtain ⟨art, ha, _⟩ := artifactOfLookup hrep.views read
    obtain ⟨ts, hm⟩ := Model.KM.artifactOf_some ha
    exact List.mem_map.mpr ⟨(_, ts, art), hm, rfl⟩
  have nodup : ids.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j eq
    have hi : i.val < sections.val.length := by simpa [ids] using i.isLt
    have hj : j.val < sections.val.length := by simpa [ids] using j.isLt
    have same : (sections.val[i.val]'hi).1 = (sections.val[j.val]'hj).1 := by
      apply artifactKey_injective
      simpa only [ids, List.get_eq_getElem, List.getElem_map] using eq
    obtain ⟨oi, ohi, vi⟩ := ordinals i.val _ (List.getElem?_eq_getElem hi)
    obtain ⟨oj, ohj, vj⟩ := ordinals j.val _ (List.getElem?_eq_getElem hj)
    rw [same] at ohi
    have oEq := Option.some.inj (Result.ok_injective (ohi.symm.trans ohj))
    apply Fin.ext
    rw [← vi, ← vj, oEq]
  intro idx existsArt
  have mem : idx ∈ ids := by
    by_contra absent
    have nodup' : (idx :: ids).Nodup := List.nodup_cons.mpr ⟨absent, nodup⟩
    have subset' : idx :: ids ⊆ k.artifacts.map Prod.fst := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · cases hArt : k.artifactOf j with
        | none => rw [hArt] at existsArt; cases existsArt
        | some a =>
          obtain ⟨ts, hm⟩ := Model.KM.artifactOf_some hArt
          exact List.mem_map.mpr ⟨(_, ts, a), hm, rfl⟩
      · exact subset hj
    have tooMany := nodup'.length_le_of_subset subset'
    have countLe := artifactCount_le hrep count
    simp only [ids, List.length_cons, List.length_map] at tooMany
    change k.artifacts.length ≤ sections.val.length at countLe
    omega
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact ⟨i, hi, rfl⟩

private theorem quiescentEffectiveRows {k : Model.KM} (inv : k.Inv) (hq : k.Quiescent) :
    k.effectiveRows = k.entries.flatMap (·.rows) := by
  have closed := inv.viewOK
  rw [hq.2.2.2.1] at closed
  change k.masked = [] at closed
  rw [Model.KM.effectiveRows, closed, Model.allRows_toK]
  change List.map id _ = _
  rw [List.map_id]

/-- A quiescent `RepM` input whose bootstrap registry encodes meets the registry writer's view invariants for
the encoded sections. -/
theorem repM_bootstrap_views {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawSecs : Slice (U32 × Array Std.U8 32#usize)} {rawTc : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (hreg : parse.artifact.io.bootstrap.encode_bootstrap_registry s rawSecs rawTc = .ok (.Ok reg)) :
    Layered.Check.BootstrapViewsOK s rawSecs := by
  obtain ⟨owned, _, ordinals⟩ := bootstrapSectionOrdinals (bootstrapLayoutAccepted hreg)
  have noUnowned := hrep.views.ownersMatch.1.mp owned
  have sectionsRead := bootstrapSectionArtifacts hreg
  have entryAt (i : Nat) (hi : i < rawSecs.val.length) :
      ∃ inst art, lookupArtifactMap s.views.artifacts (rawSecs.val[i]'hi).1 = .ok (some inst) ∧
        k.artifactOf (UInt32.ofNat (rawSecs.val[i]'hi).1.val) = some art ∧
        InstalledArtifactMatches s inst art := by
    obtain ⟨inst, read, _, _⟩ := sectionsRead _ (List.getElem_mem hi)
    obtain ⟨art, found, coupled⟩ := artifactOfLookup hrep.views read
    exact ⟨inst, art, read, found, coupled⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  case refine_5 =>
    intro i u cell
    apply Nat.lt_of_not_ge
    intro past
    rw [hrep.packed.terms.phys.levels.mem.past i past] at cell
    cases cell
  · intro i hi
    obtain ⟨inst, art, read, _, coupled⟩ := entryAt i hi
    obtain ⟨display, _, _, _, _, ⟨cnt, hcnt, cntLength, _, _, _, _⟩,
      tbl, ns, ls, ts, rs, bytes, decoded, rowLength, physicalRow, closed⟩ := coupled
    exact ⟨inst, art.name, tbl, ns, ls, ts, rs, read, by rwa [Leap.Image.displayView,
      ← List.map_toArray], bytes, decoded, ⟨cnt, hcnt, cntLength.trans rowLength.symm⟩,
      fun r hr ru hru => let ⟨h, _, hread, hnm, _, _⟩ := physicalRow r hr ru hru; ⟨h, hread, hnm⟩,
      closed⟩
  · intro ord hord inst tbl ns ls ts rs read bytes decoded row mem
    obtain ⟨art, fact, coupled⟩ := artifactOfLookup hrep.views read
    obtain ⟨stamp, hm⟩ := Model.KM.artifactOf_some fact
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨h, nm, hv, hn, denotes⟩ := registryRowName coupled bytes decoded i hi
    have nameMem := List.mem_of_getElem? hn
    obtain ⟨e, he, r, hr, hname, _⟩ := Model.KM.artifact_rows_owner hinv hm nm nameMem
    have eff : r ∈ k.effectiveRows := by
      rw [quiescentEffectiveRows hinv hq]
      exact List.mem_flatMap.mpr ⟨e, he, hr⟩
    obtain ⟨key, d, rowAt, dDen⟩ := hrep.views.effectiveForward r eff
    have dkey := hrep.packed.envRows.names key d rowAt
    have dn := dDen.name
    rw [dkey, hname] at dn
    have same := DenotesName.inj hrep.packed.keys.keys dn denotes
    subst h
    exact ⟨key, d, hv, by rw [hrep.packed.envRows.map, rowAt]⟩
  · intro o₁ o₂ ho₁ ho₂ i₁ i₂ tb₁ tb₂ ns₁ ns₂ ls₁ ls₂ ts₁ ts₂ rs₁ rs₂ r₁ r₂ hr₁ hr₂
      rd₁ rd₂ bytes₁ bytes₂ dec₁ dec₂ nameEq
    obtain ⟨art₁, fact₁, coupled₁⟩ := artifactOfLookup hrep.views rd₁
    obtain ⟨art₂, fact₂, coupled₂⟩ := artifactOfLookup hrep.views rd₂
    obtain ⟨stamp₁, mem₁⟩ := Model.KM.artifactOf_some fact₁
    obtain ⟨stamp₂, mem₂⟩ := Model.KM.artifactOf_some fact₂
    obtain ⟨h₁, nm₁, hv₁, hn₁, den₁⟩ := registryRowName coupled₁ bytes₁ dec₁ r₁ hr₁
    obtain ⟨h₂, nm₂, hv₂, hn₂, den₂⟩ := registryRowName coupled₂ bytes₂ dec₂ r₂ hr₂
    have eqH : h₁ = h₂ := UScalar.eq_of_val_eq (hv₁.trans (nameEq.trans hv₂.symm))
    subst h₂
    have eqN := DenotesName.functional den₁ den₂
    subst nm₂
    have mid₁ := Model.KM.artifact_rows_ownerOf hinv mem₁ nm₁ (List.mem_of_getElem? hn₁)
    have mid₂ := Model.KM.artifact_rows_ownerOf hinv mem₂ nm₁ (List.mem_of_getElem? hn₂)
    have keyEq := artifactKey_injective (Option.some.inj (mid₁.symm.trans mid₂))
    obtain ⟨ord₁, read₁, val₁⟩ := ordinals o₁ _ (List.getElem?_eq_getElem ho₁)
    obtain ⟨ord₂, read₂, val₂⟩ := ordinals o₂ _ (List.getElem?_eq_getElem ho₂)
    rw [keyEq] at read₁ fact₁
    have ordinalEq := Option.some.inj (Result.ok_injective (read₁.symm.trans read₂))
    have sameArt := Option.some.inj (fact₁.symm.trans fact₂)
    subst art₂
    obtain ⟨hi₁, e₁⟩ := List.getElem?_eq_some_iff.mp hn₁
    obtain ⟨hi₂, e₂⟩ := List.getElem?_eq_some_iff.mp hn₂
    exact ⟨val₁.symm.trans (congrArg UScalar.val ordinalEq |>.trans val₂),
      (Model.KM.artifact_rows_nodup hinv mem₁).getElem_inj_iff.mp (e₁.trans e₂.symm)⟩
  · intro key d read
    have rowAt := Result.ok_injective ((hrep.packed.envRows.map key).symm.trans read)
    obtain ⟨r, hr, den⟩ := hrep.views.effectiveBackward key d rowAt
    rw [quiescentEffectiveRows hinv hq] at hr
    obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp hr
    cases heo : e.owner with
    | none =>
      have no := noUnowned e he
      rw [heo] at no
      cases no
    | some mid =>
      have isArt : (k.artifactOf mid).isSome := by
        simpa [hq.2.2.2.1] using hinv.ownersClosed e he mid heo
      obtain ⟨ord, hord, oeq⟩ := registryCoversModules hrep hinv hreg mid isArt
      obtain ⟨inst, art, lookup, lookupArt, coupled⟩ := entryAt ord hord
      rw [oeq] at lookupArt
      obtain ⟨stamp, hm⟩ := Model.KM.artifactOf_some lookupArt
      have inside : e ∈ k.entries.take stamp := by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem he
        have jlt : j < stamp := Nat.lt_of_not_ge (fun ge =>
          (hinv.artifactRows _ hm).2 j e ge hj heo)
        exact List.mem_of_getElem? (i := j) (by simp [jlt, hj])
      have inRows : r.name ∈ art.rows := by
        rw [(hinv.artifactRows _ hm).1]
        apply List.mem_map.mpr
        exact ⟨r, List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨inside, by simp [heo]⟩,
          (e.wireRows_mem_iff r).mpr hr⟩, rfl⟩
      obtain ⟨i, getName⟩ := List.getElem?_of_mem inRows
      obtain ⟨_, _, _, _, _, ⟨cnt, hcnt, cntLength, rowsForward, _, _, _⟩,
        tbl, ns, ls, ts, rs, bytes, decoded, rowLength, physicalRow, _⟩ := coupled
      have iLt := (List.getElem?_eq_some_iff.mp getName).1
      have riLt : i < rs.length := by rw [rowLength]; exact iLt
      have cntBound := cnt.hBounds
      let ru := Usize.ofNatCore i (by omega)
      have rv : ru.val = i := rfl
      obtain ⟨h, _, hread, hn, _, _⟩ := physicalRow i riLt ru rv
      obtain ⟨h', hread', den'⟩ := rowsForward ru r.name (rv.symm ▸ iLt) (by rwa [rv])
      have hEq := Option.some.inj (Result.ok_injective (hread'.symm.trans hread))
      subst h'
      have dn := den.name
      rw [hrep.packed.envRows.names key d rowAt] at dn
      have keyEq := DenotesName.inj hrep.packed.keys.keys den' dn
      subst h
      exact ⟨ord, hord, inst, tbl, ns, ls, ts, rs, i, riLt, lookup, bytes, decoded, hn.symm⟩

end

section

open Leap.Image Leap.Refinement.Fixpoint

private theorem readStreamEntry (f : ImageFormat) (fp : U64) (source : U64 × U64) (count : U64)
    (secs : List (List U8)) (h20 : secs.length = 20)
    (hmax : (streamOf fp source count secs).length ≤ Usize.max) (i : Nat) (hi : i < 20)
    {before n off next pos : Nat}
    (call : readEntry f (bytesOfL (streamOf fp source count secs)) i before (88 + 32 * i) =
      .ok ((n, off, next), pos)) :
    n = (secs.getD i List.nil).length / widths.getD i 0 ∧ off = natOff secs i ∧
      pos = 88 + 32 * (i + 1) := by
  have hlen := streamOf_length fp source count secs h20
  have hb : natOff secs 20 < 2 ^ 64 := by have := usize_max_lt; omega
  have hsi : i < secs.length := by omega
  obtain ⟨h1, h2, h3, h4⟩ := dirWords_get (secLens secs) 0 (u64of 728) i (by simp [secLens, h20]; omega)
  have w1 := entry_word fp source count secs h20 hmax i 0 hi (by decide) _ h1
  have w2 := entry_word fp source count secs h20 hmax i 1 hi (by decide) _ h2
  have w3 := entry_word fp source count secs h20 hmax i 2 hi (by decide) _ h3
  have w4 := entry_word fp source count secs h20 hmax i 3 hi (by decide) _ h4
  have hW := widths_pos i hi
  have hWl := widths_le i hi
  have hle := natOff_mono secs (show i + 1 ≤ 20 by omega)
  rw [natOff_succ secs i hsi] at hle
  have hsec : secs[i].length ≤ natOff secs 20 := by simp only [alignUp8, alignDown8] at hle; omega
  have v1 : (u64of (0 + i + 1)).val = i + 1 := by
    rw [u64of_val, Nat.zero_add]; exact Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)
  have v2 : (u64of (widths.getD (0 + i) 0)).val = widths.getD i 0 := by
    rw [u64of_val, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have hli : ((secLens secs)[i]!).val = secs[i].length := by
    simp only [secLens, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hsi,
      Option.map_some, Option.getD_some, u64of_val]
    exact Nat.mod_eq_of_lt (by omega)
  have v3 : (u64of ((secLens secs)[i]!.val / widths.getD (0 + i) 0)).val = secs[i].length / widths.getD i 0 := by
    rw [u64of_val, hli, Nat.zero_add]; exact Nat.mod_eq_of_lt (by have := Nat.div_le_self secs[i].length (widths.getD i 0); omega)
  have v4 := offAt_val secs h20 hb i (by omega)
  rw [v1] at w1; rw [v2] at w2; rw [v3] at w3; rw [v4] at w4
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at w1 w2 w3 w4
  rw [show 88 + 32 * i + 8 * 1 = 88 + 32 * i + 8 by ring] at w2
  rw [show 88 + 32 * i + 8 * 2 = 88 + 32 * i + 8 + 8 by ring] at w3
  rw [show 88 + 32 * i + 8 * 3 = 88 + 32 * i + 8 + 8 + 8 by ring] at w4
  simp only [readEntry, readWord, w1, w2, w3, w4, except_ok_bind] at call
  have sectionAt : secs.getD i List.nil = secs[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi, Option.getD_some]
  rw [sectionAt]
  repeat (first | (split at call <;> try contradiction) | done)
  obtain ⟨fields, hp⟩ := Prod.mk.inj (Except.ok.inj call)
  obtain ⟨hn, coords⟩ := Prod.mk.inj fields
  obtain ⟨ho, _⟩ := Prod.mk.inj coords
  exact ⟨hn.symm, ho.symm, by omega⟩

private theorem readStreamEntries (f : ImageFormat) (fp : U64) (source : U64 × U64) (count : U64)
    (secs : List (List U8)) (h20 : secs.length = 20)
    (hmax : (streamOf fp source count secs).length ≤ Usize.max) :
    ∀ (m i before : Nat) (counts offsets : List Nat) (last : Nat), i + m = 20 →
      readEntries f (bytesOfL (streamOf fp source count secs)) m i before (88 + 32 * i) =
        .ok (counts, offsets, last) →
      counts = (List.range m).map (fun j => (secs.getD (i + j) List.nil).length / widths.getD (i + j) 0) ∧
      offsets = (List.range m).map (fun j => natOff secs (i + j)) := by
  intro m
  induction m with
  | zero =>
    intro i before counts offsets last _ call
    unfold readEntries at call
    cases Except.ok.inj call
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro i before counts offsets last hi call
    unfold readEntries at call
    obtain ⟨⟨⟨n, off, next⟩, p⟩, entry, call⟩ := Leap.Image.bind_ok call
    obtain ⟨rfl, rfl, rfl⟩ := readStreamEntry f fp source count secs h20 hmax i (by omega) entry
    obtain ⟨⟨ns, offList, remaining⟩, rest, call⟩ := Leap.Image.bind_ok call
    cases Except.ok.inj call
    obtain ⟨rfl, rfl⟩ := ih (i + 1) next ns offList last (by omega) rest
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    simp [Function.comp, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

private theorem readWordCursor {b : ByteArray} {pos word next : Nat}
    (call : readWord b pos = .ok (word, next)) :
    leNat b pos 8 = some word ∧ next = pos + 8 := by
  unfold readWord at call
  split at call
  · rename_i w read
    cases Except.ok.inj call
    exact ⟨read, rfl⟩
  · cases call

private theorem readBytesCursor {b : ByteArray} {pos len next : Nat} {bs : List UInt8}
    (call : readBytes b pos len = .ok (bs, next)) :
    next = pos + len := by
  unfold readBytes at call
  split at call
  · exact (Prod.mk.inj (Except.ok.inj call)).2.symm
  · cases call

/-- An accepted output stream has the directory dictated by its section lengths. -/
private theorem acceptedStreamDirectory {f : ImageFormat} {fp : U64} {source : U64 × U64} {count : U64}
    {secs : List (List U8)} {d : Directory}
    (h20 : secs.length = 20) (hmax : (streamOf fp source count secs).length ≤ Usize.max)
    (load : loadDirectory f (bytesOfL (streamOf fp source count secs)) = .ok d) :
    d = streamDir count.val secs := by
  let pre := Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
    Kernel.flat.HASH.val
  let words := [fp, source.1, source.2, count, u64of 20, (secLens secs).foldl alignStep (u64of 728)]
  let post := leBytes64 (dirWords (secLens secs) 0 (u64of 728)) ++ writerBody secs List.nil
  have stream : streamOf fp source count secs = pre ++ leBytes64 words ++ post := by
    simp [streamOf, headerBytes, pre, words, post, List.append_assoc]
  have preLen : pre.length = 40 := by
    simp only [pre, List.length_append, Kernel.flat.MAGIC.property, Kernel.flat.HASH.property,
      (core.num.U64.to_le_bytes Kernel.flat.VERSION).property]
    rfl
  have countWord : leNat (bytesOfL (streamOf fp source count secs)) 64 8 = some count.val := by
    have read := word_in pre post words 3 (by simp [words]) (by
      simpa only [stream, List.append_assoc] using hmax)
    rw [preLen] at read
    simpa [words, stream, List.append_assoc] using read
  unfold loadDirectory at load
  obtain ⟨⟨_, p⟩, got, load⟩ := Leap.Image.bind_ok load
  obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  replace got := readBytesCursor got
  subst p
  obtain ⟨⟨_, p⟩, got, load⟩ := Leap.Image.bind_ok load
  obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  obtain ⟨_, rfl⟩ := readWordCursor got
  obtain ⟨⟨_, p⟩, got, load⟩ := Leap.Image.bind_ok load
  obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  replace got := readBytesCursor got
  subst p
  obtain ⟨⟨_, p⟩, got, load⟩ := Leap.Image.bind_ok load
  obtain ⟨_, rfl⟩ := readWordCursor got
  obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  obtain ⟨⟨_, p⟩, got, load⟩ := Leap.Image.bind_ok load
  obtain ⟨_, rfl⟩ := readWordCursor got
  obtain ⟨⟨_, p⟩, got, load⟩ := Leap.Image.bind_ok load
  obtain ⟨_, rfl⟩ := readWordCursor got
  obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  obtain ⟨⟨c, p⟩, got, load⟩ := Leap.Image.bind_ok load
  obtain ⟨countEq, rfl⟩ := readWordCursor got
  have sameCount := Option.some.inj (countWord.symm.trans countEq)
  subst c
  obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  iterate 2
    obtain ⟨⟨_, p⟩, got, load⟩ := Leap.Image.bind_ok load
    obtain ⟨_, rfl⟩ := readWordCursor got
    obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  obtain ⟨⟨cs, off, last⟩, directory, load⟩ := Leap.Image.bind_ok load
  obtain ⟨rfl, rfl⟩ := readStreamEntries f fp source count secs h20 hmax 20 0 headerLen cs off last rfl directory
  iterate 4 obtain ⟨_, load⟩ := Leap.Image.ite_ok load
  exact (Except.ok.inj load).symm

private theorem loadedImageSource {backing : Backing} {img : flat.Image} {src : U64 × U64}
    {bytes : List UInt8} (backed : BackingBytes backing bytes)
    (call : flat.Image.load backing src = .ok (.Ok img)) (w64 : System.Platform.numBits = 64) :
    ∃ (all : Slice U8) (fp : U64) (d : Directory),
      bytesOfU8List all.val = bytes ∧ _root_.flat.fingerprint = .ok fp ∧
        loadDirectory (formatOf src fp) (bytesOf all) = .ok d ∧ Loaded all d img := by
  let mapped : _root_.flat.mapped.Mapped := ⟨(alloc.sync.Arc.deref backing).inst.as_ref
    (alloc.sync.Arc.deref backing).value⟩
  have fromMapped : Kernel.flat.Image.from_mapped mapped src = .ok (.Ok img) := by
    simpa only [Kernel.flat.Image.load, _root_.flat.mapped.Mapped.new, Std.bind_ok] using call
  have run := fromMapped
  unfold flat.Image.from_mapped at run
  obtain ⟨⟨all, aligned⟩, observed, run⟩ := bind_eq_ok run
  cases aligned with
  | false =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | true =>
    obtain ⟨fp, fingerprint, _⟩ := bind_eq_ok run
    obtain ⟨read, hasBytes, backBytes⟩ := backed
    have readSame := Leap.Image.observe_read observed
    change (alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value = .ok all at readSame
    have same := Result.ok_injective (hasBytes.symm.trans readSame)
    subst read
    obtain ⟨d, loaded, shape⟩ := loaded_of_from_mapped w64 observed fingerprint fromMapped
    exact ⟨all, fp, d, backBytes, fingerprint, loaded, shape⟩

private theorem sinkBytesOfBacking {buf : ByteBuf} {all : Slice U8}
    (bytes : bytesOfU8List all.val = buf.bytes) :
    bytesOf all = bytesOfL buf.sink.bytes ∧ buf.sink.bytes.length ≤ Usize.max := by
  have roundtrip (u : U8) : u8OfUInt8 (UInt8.ofNat u.val) = u := by
    apply UScalar.eq_of_val_eq
    change (UInt8.ofNat u.val).toNat = u.val
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]
  have equality : buf.sink.bytes = all.val := by
    unfold ByteBuf.sink
    rw [← bytes, bytesOfU8List, List.map_map]
    change List.map (fun x : U8 => u8OfUInt8 (UInt8.ofNat x.val)) all.val = _
    rw [show (fun x : U8 => u8OfUInt8 (UInt8.ofNat x.val)) = id from funext roundtrip, List.map_id]
  rw [equality]
  exact ⟨rfl, all.property⟩

private theorem loadedBootstrapBytes {all : Slice U8} {d : Directory} {img : flat.Image} {boot : List UInt8}
    (image : Loaded all d img) (written : sectionBytes (bytesOf all) d BOOTSTRAP = some boot) :
    ∃ bs, flat.Image.bootstrap img = .ok bs ∧ bytesOfU8List bs.val = boot := by
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := image
  have idVal : Kernel.flat.BOOTSTRAP.val = BOOTSTRAP := by simp [Kernel.flat.BOOTSTRAP, BOOTSTRAP]
  obtain ⟨bs, read, content⟩ := spec_eq_ok (section_bytes_spec mapped all observed directory
    fromMapped Kernel.flat.BOOTSTRAP (by rw [idVal]; decide) (by rw [idVal]; decide))
  refine ⟨bs, read, ?_⟩
  rw [idVal] at content
  unfold sectionBytes at written
  rw [bytesAt_bytesOf] at written
  have ord : d.lo BOOTSTRAP ≤ d.hi BOOTSTRAP := by
    simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have endFits : d.hi BOOTSTRAP ≤ all.val.length := by
    rw [← bytesOf_size]
    exact rangeOf_le directory (by decide) (by decide)
  have lengthEq : d.lo BOOTSTRAP + (d.hi BOOTSTRAP - d.lo BOOTSTRAP) = d.hi BOOTSTRAP :=
    Nat.add_sub_of_le ord
  rw [lengthEq, ite_eq_left endFits] at written
  rw [content, bytesOfU8List]
  exact Option.some.inj written

/-- Row 16's consumer, the proof route of `snapshot_encode_sim`: `WriteBootstrapDecodes` over
`repM_writer_inputs`, `repM_bootstrap_views` and `byteBuf_sinkFollows`, with the directory checks from the
loader's acceptance (`dirChecks_of_loadDirectory`), gives `ImageEncodesInput` with the registry as its
bootstrap payload. -/
theorem bootstrap_encode_sim_of_decodes (w64 : System.Platform.numBits = 64)
    (hkey : SortUnstableByKeyLaw) (hsort : SortUnstableByLaw)
    (hboot : Layered.Check.WriteBootstrapDecodes)
    {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawSecs : Slice (U32 × Array Std.U8 32#usize)} {rawTc : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8}
    {r : Layered.Check.PtrEqReplies} {ioErr : core.io.error.Error} {buf : ByteBuf}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (hreg : parse.artifact.io.bootstrap.encode_bootstrap_registry s rawSecs rawTc = .ok (.Ok reg))
    (hcall : Layered.Check.encodeReply r (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      s (alloc.vec.Vec.deref reg) snapshot.BOOTSTRAP_SOURCE ByteBuf.empty = .ok (.Ok buf)) :
    ∀ (backing : Backing) (img : flat.Image),
      BackingBytes backing buf.bytes →
      flat.Image.load backing snapshot.BOOTSTRAP_SOURCE = .ok (.Ok img) →
      ImageEncodesInput img s (bytesOfU8List reg.val) := by
  intro backing img hback hload
  obtain ⟨all, fp, d, bytes, fingerprint, accepted, image⟩ := loadedImageSource hback hload w64
  obtain ⟨sameBytes, length⟩ := sinkBytesOfBacking bytes
  have accepted' : loadDirectory (formatOfWith true snapshot.BOOTSTRAP_SOURCE fp)
      (bytesOfL buf.sink.bytes) = .ok d := by rw [← sameBytes]; exact accepted
  have checks (count : U64) (secs : List (List U8)) (h20 : secs.length = 20)
      (eq : buf.sink.bytes = streamOf fp snapshot.BOOTSTRAP_SOURCE count secs) :
      DirChecks (streamDir count.val secs) (bytesOfL buf.sink.bytes) := by
    have dEq := acceptedStreamDirectory h20 (by rw [← eq]; exact length) (by rwa [← eq])
    rw [← dEq]
    exact dirChecks_of_loadDirectory accepted'
  obtain ⟨hstore, hbase⟩ := repM_writer_inputs hrep hq
  have hviews := repM_bootstrap_views hrep hinv hq hreg
  obtain ⟨d', V, R, acceptedWriter, projection, derived, _, tables, rows, sections, _⟩ :=
    hboot hkey hsort r _ _ ByteBuf.sink s rawSecs rawTc reg ByteBuf.empty buf
      (byteBuf_sinkFollows ioErr) fingerprint hstore hviews hbase hreg hcall checks
  have sameDir := Except.ok.inj (accepted'.symm.trans acceptedWriter)
  subst d'
  rw [← sameBytes] at projection derived tables sections
  refine ⟨⟨all, _, d, V, image, projection, derived, tables, ?_, sections⟩,
    loadedBootstrapBytes image sections.bootstrap⟩
  rw [rows.registry]
  exact rows

/-- Bootstrap registry encoder (`parse.artifact.io.bootstrap.encode_bootstrap_registry`):
serializes `s`'s quiescent module views and artifact registry for `(sections, toolchain)` without
mutating `s`, establishing `Model.NoUnowned k ∧ Model.SectionsMatch k secs tc`. -/
theorem encode_bootstrap_registry_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawSecs : Slice (U32 × Array Std.U8 32#usize)} {rawTc : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (hcall : parse.artifact.io.bootstrap.encode_bootstrap_registry s rawSecs rawTc = .ok (.Ok reg)) :
    Model.NoUnowned k ∧
    Model.SectionsMatch k
      (rawSecs.val.map fun p => (UInt32.ofNat p.1.val, digestOfArray p.2))
      (digestOfArray rawTc) := by
  have _ := hq
  obtain ⟨owned, _, ordinals⟩ := bootstrapSectionOrdinals (bootstrapLayoutAccepted hcall)
  have noUnowned := hrep.views.ownersMatch.1.mp owned
  have sectionsRead := bootstrapSectionArtifacts hcall
  have hnodup : ((rawSecs.val.map fun p => (UInt32.ofNat p.1.val, digestOfArray p.2)).map Prod.fst).Nodup := by
    rw [List.map_map]
    apply List.nodup_iff_injective_get.mpr
    intro i j eq
    have hi : i.val < rawSecs.val.length := by simpa using i.isLt
    have hj : j.val < rawSecs.val.length := by simpa using j.isLt
    have same : (rawSecs.val[i.val]'hi).1 = (rawSecs.val[j.val]'hj).1 := by
      apply artifactKey_injective
      simpa only [Function.comp_apply, List.get_eq_getElem, List.getElem_map] using eq
    obtain ⟨oi, ohi, vi⟩ := ordinals i.val _ (List.getElem?_eq_getElem hi)
    obtain ⟨oj, ohj, vj⟩ := ordinals j.val _ (List.getElem?_eq_getElem hj)
    rw [same] at ohi
    have oEq := Option.some.inj (Result.ok_injective (ohi.symm.trans ohj))
    apply Fin.ext
    rw [← vi, ← vj, oEq]
  have hfwd : ∀ p ∈ rawSecs.val.map (fun p => (UInt32.ofNat p.1.val, digestOfArray p.2)),
      ∃ art, k.artifactOf p.1 = some art ∧ art.hash = p.2 ∧ art.toolchain = digestOfArray rawTc := by
    intro p hp
    obtain ⟨q, hqMem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨inst, read, hhash, htc⟩ := sectionsRead q hqMem
    obtain ⟨art, found, coupled⟩ := artifactOfLookup hrep.views read
    exact ⟨art, found, by rw [← coupled.2.1, hhash], by rw [← coupled.2.2.1, htc]⟩
  have hbwd : ∀ a ∈ k.artifacts,
      (a.1, a.2.2.hash) ∈ rawSecs.val.map (fun p => (UInt32.ofNat p.1.val, digestOfArray p.2)) := by
    intro a ha
    have hfind : k.artifactOf a.1 = some a.2.2 :=
      Model.KM.artifactOf_of_mem hinv.artifactsNodup.1 ha
    obtain ⟨ord, hord, hid⟩ := registryCoversModules hrep hinv hcall a.1 (by simp [hfind])
    let q := rawSecs.val[ord]'hord
    have hqMem : q ∈ rawSecs.val := List.getElem_mem hord
    obtain ⟨inst, read, hhash, _⟩ := sectionsRead q hqMem
    obtain ⟨art, found, coupled⟩ := artifactOfLookup hrep.views read
    have hartEq : art = a.2.2 := Option.some.inj (by rw [← hid] at hfind; exact found.symm.trans hfind)
    subst hartEq
    refine List.mem_map.mpr ⟨q, hqMem, ?_⟩
    exact Prod.ext hid (by rw [← hhash, coupled.2.1])
  exact ⟨noUnowned, hnodup, hfwd, hbwd⟩

/-- Snapshot writer (`Layered.Check.encodeReply r` on `ByteBuf`, `stateful-layer-m6.md` §5.2 I), on the one
call the kernel makes (`snapshot::write_bootstrap`): universally quantified over every 10-bit `PtrEqReplies`
record `r`, the registry `encode_bootstrap_registry` returns, encoded at `BOOTSTRAP_SOURCE` from a quiescent
`RepM` input by either the fresh or the extending path, is such that any `flat.Image.load` over a `Backing`
exposing `buf.bytes` satisfies `ImageEncodesInput img s (bytesOfU8List reg.val)`. -/
theorem snapshot_encode_sim (w64 : System.Platform.numBits = 64)
    (hkey : SortUnstableByKeyLaw) (hsort : SortUnstableByLaw)
    {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawSecs : Slice (U32 × Array Std.U8 32#usize)} {rawTc : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8}
    {r : Layered.Check.PtrEqReplies} {ioErr : core.io.error.Error} {buf : ByteBuf}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (hreg : parse.artifact.io.bootstrap.encode_bootstrap_registry s rawSecs rawTc = .ok (.Ok reg))
    (hcall : Layered.Check.encodeReply r (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      s (alloc.vec.Vec.deref reg) snapshot.BOOTSTRAP_SOURCE ByteBuf.empty = .ok (.Ok buf)) :
    ∀ (backing : Backing) (img : flat.Image),
      BackingBytes backing buf.bytes →
      flat.Image.load backing snapshot.BOOTSTRAP_SOURCE = .ok (.Ok img) →
      ImageEncodesInput img s (bytesOfU8List reg.val) :=
  bootstrap_encode_sim_of_decodes w64 hkey hsort Layered.Check.writeBootstrapDecodes_proved
    hrep hinv hq hreg hcall

/-- Source corollary of `snapshot_encode_sim` for `snapshot.encode.encode` via
`Layered.Check.encode_eq_some_reply`. -/
theorem snapshot_encode_sim_source (w64 : System.Platform.numBits = 64)
    (hkey : SortUnstableByKeyLaw) (hsort : SortUnstableByLaw)
    {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawSecs : Slice (U32 × Array Std.U8 32#usize)} {rawTc : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8} {ioErr : core.io.error.Error} {buf : ByteBuf}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (hreg : parse.artifact.io.bootstrap.encode_bootstrap_registry s rawSecs rawTc = .ok (.Ok reg))
    (hcall : snapshot.encode.encode (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      s (alloc.vec.Vec.deref reg) snapshot.BOOTSTRAP_SOURCE ByteBuf.empty = .ok (.Ok buf)) :
    ∀ (backing : Backing) (img : flat.Image),
      BackingBytes backing buf.bytes →
      flat.Image.load backing snapshot.BOOTSTRAP_SOURCE = .ok (.Ok img) →
      ImageEncodesInput img s (bytesOfU8List reg.val) := by
  obtain ⟨r, hr⟩ := Layered.Check.encode_eq_some_reply _ _ _ _ _ _ _ hcall
  exact snapshot_encode_sim w64 hkey hsort hrep hinv hq hreg hr

end

section

open Result Leap.SessionTheory Leap.Image Leap.Host.Transfer Layered.Terms
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Models

/-! ### Image directory and packed records -/

private theorem readEntry_unique {f g : ImageFormat} {b : ByteArray} {i e p : Nat}
    {a c : (Nat × Nat × Nat) × Nat}
    (ha : readEntry f b i e p = .ok a) (hc : readEntry g b i e p = .ok c) :
    a = c := by
  unfold readEntry at ha hc
  obtain ⟨⟨id, p₁⟩, h₁, ha⟩ := Leap.Image.bind_ok ha
  obtain ⟨v₁, v₁Read, hc⟩ := Leap.Image.bind_ok hc
  cases Except.ok.inj (h₁.symm.trans v₁Read)
  obtain ⟨⟨width, p₂⟩, h₂, ha⟩ := Leap.Image.bind_ok ha
  obtain ⟨v₂, v₂Read, hc⟩ := Leap.Image.bind_ok hc
  cases Except.ok.inj (h₂.symm.trans v₂Read)
  obtain ⟨⟨n, p₃⟩, h₃, ha⟩ := Leap.Image.bind_ok ha
  obtain ⟨v₃, v₃Read, hc⟩ := Leap.Image.bind_ok hc
  cases Except.ok.inj (h₃.symm.trans v₃Read)
  obtain ⟨⟨off, p₄⟩, h₄, ha⟩ := Leap.Image.bind_ok ha
  obtain ⟨v₄, v₄Read, hc⟩ := Leap.Image.bind_ok hc
  cases Except.ok.inj (h₄.symm.trans v₄Read)
  cases bytes : checkedU64 (n * width) with
  | none => simp [bytes] at ha
  | some bytesVal =>
    simp only [bytes] at ha hc
    obtain ⟨_, ha⟩ := Leap.Image.ite_ok ha
    obtain ⟨_, hc⟩ := Leap.Image.ite_ok hc
    cases sum : checkedU64 (off + bytesVal) with
    | none => simp [sum] at ha
    | some sumVal =>
      simp only [sum] at ha hc
      cases padded : checkedU64 (sumVal + 7) with
      | none => simp [padded] at ha
      | some pad =>
        simp only [padded] at ha hc
        iterate 2
          obtain ⟨_, ha⟩ := Leap.Image.ite_ok ha
          obtain ⟨_, hc⟩ := Leap.Image.ite_ok hc
        exact Except.ok.inj (ha.symm.trans hc)

private theorem readEntries_unique {f g : ImageFormat} {b : ByteArray} :
    ∀ (fuel i e p : Nat) {a c : List Nat × List Nat × Nat},
      readEntries f b fuel i e p = .ok a → readEntries g b fuel i e p = .ok c → a = c
  | 0, _, _, _, _, _, ha, hc => Except.ok.inj (ha.symm.trans hc)
  | fuel + 1, i, e, p, a, c, ha, hc => by
    unfold readEntries at ha hc
    obtain ⟨⟨⟨n, off, next⟩, pos⟩, entryA, ha⟩ := Leap.Image.bind_ok ha
    obtain ⟨value, entryC, hc⟩ := Leap.Image.bind_ok hc
    cases readEntry_unique entryA entryC
    obtain ⟨⟨ns, offs, last⟩, restA, ha⟩ := Leap.Image.bind_ok ha
    obtain ⟨tail, restC, hc⟩ := Leap.Image.bind_ok hc
    cases readEntries_unique fuel (i + 1) next pos restA restC
    exact Except.ok.inj (ha.symm.trans hc)

private theorem loadDirectory_unique {f g : ImageFormat} {b : ByteArray} {d₁ d₂ : Directory}
    (a : loadDirectory f b = .ok d₁) (b' : loadDirectory g b = .ok d₂) : d₁ = d₂ := by
  unfold loadDirectory at a b'
  iterate 4
    obtain ⟨x, hx, a⟩ := Leap.Image.bind_ok a
    obtain ⟨y, hy, b'⟩ := Leap.Image.bind_ok b'
    cases Except.ok.inj (hx.symm.trans hy)
    rcases x with ⟨_, _⟩
    obtain ⟨_, a⟩ := Leap.Image.ite_ok a
    obtain ⟨_, b'⟩ := Leap.Image.ite_ok b'
  obtain ⟨x, hx, a⟩ := Leap.Image.bind_ok a
  obtain ⟨y, hy, b'⟩ := Leap.Image.bind_ok b'
  cases Except.ok.inj (hx.symm.trans hy)
  rcases x with ⟨_, _⟩
  iterate 4
    obtain ⟨x, hx, a⟩ := Leap.Image.bind_ok a
    obtain ⟨y, hy, b'⟩ := Leap.Image.bind_ok b'
    cases Except.ok.inj (hx.symm.trans hy)
    rcases x with ⟨_, _⟩
    obtain ⟨_, a⟩ := Leap.Image.ite_ok a
    obtain ⟨_, b'⟩ := Leap.Image.ite_ok b'
  obtain ⟨⟨cs, off, last⟩, ha, a⟩ := Leap.Image.bind_ok a
  obtain ⟨rows, hb, b'⟩ := Leap.Image.bind_ok b'
  cases readEntries_unique _ _ _ _ ha hb
  iterate 4
    obtain ⟨_, a⟩ := Leap.Image.ite_ok a
    obtain ⟨_, b'⟩ := Leap.Image.ite_ok b'
  exact Except.ok.inj (a.symm.trans b')

private def packedMetaWord (tag flags : U8) (rng : U16) : U32 :=
  core.convert.num.FromU32U8.from tag |||
    UScalar.wrapping_shl_IScalar (UScalar.cast .U32 flags) 8#i32 |||
    UScalar.wrapping_shl_IScalar (UScalar.cast .U32 rng) 16#i32

private theorem packedKindTag (kind : scope_backend.PackedKind) :
    ∃ b, scope_backend.PackedKind.to_u8 kind = .ok b ∧
      scope_backend.PackedKind.from_u8 b = .ok (some kind) := by
  cases kind <;> exact ⟨_, rfl, rfl⟩

private def unaryPackedKind : scope_backend.PackedKind → Prop
  | .Bound | .Free | .Sort | .Nat | .Str => True
  | _ => False

private theorem packedMetaWord_val (tag flags : U8) (rng : U16) :
    (packedMetaWord tag flags rng).val = (tag.val + flags.val * 256) + rng.val * 65536 := by
  cases tag with
  | mk tag =>
    cases flags with
    | mk flags =>
      cases rng with
      | mk rng =>
        change BitVec 8 at tag flags
        change BitVec 16 at rng
        have ht : tag.toNat < 2 ^ 8 := tag.isLt
        have hf : flags.toNat < 2 ^ 8 := flags.isLt
        have hr : rng.toNat < 2 ^ 16 := rng.isLt
        change (tag.setWidth 32 ||| (flags.setWidth 32 <<< 8) ||| (rng.setWidth 32 <<< 16)).toNat =
          (tag.toNat + flags.toNat * 256) + rng.toNat * 65536
        simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),
          BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32), Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : flags.toNat * 2 ^ 8 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : rng.toNat * 2 ^ 16 < 2 ^ 32),
          Nat.or_comm tag.toNat (flags.toNat * 2 ^ 8), Nat.mul_comm flags.toNat (2 ^ 8),
          ← Nat.two_pow_add_eq_or_of_lt ht]
        have low : 2 ^ 8 * flags.toNat + tag.toNat < 2 ^ 16 := by omega
        rw [Nat.or_comm _ (rng.toNat * 2 ^ 16), Nat.mul_comm rng.toNat (2 ^ 16),
          ← Nat.two_pow_add_eq_or_of_lt low]
        omega

private theorem packedMetaWord_parts (tag flags : U8) (rng : U16) :
    UScalar.cast .U8 (packedMetaWord tag flags rng &&& 255#u32) = tag ∧
    UScalar.cast .U8 (UScalar.wrapping_shr_IScalar (packedMetaWord tag flags rng) 8#i32 &&& 255#u32) = flags ∧
    UScalar.cast .U16 (UScalar.wrapping_shr_IScalar (packedMetaWord tag flags rng) 16#i32) = rng := by
  have ht : tag.val < 256 := tag.hBounds
  have hf : flags.val < 256 := flags.hBounds
  have hr : rng.val < 65536 := rng.hBounds
  have sumFits : tag.val + flags.val * 256 < 65536 := by omega
  have and8 (x : U32) : (x &&& 255#u32).val = x.val % 256 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.val 8
  have shift8 (x : U32) : (UScalar.wrapping_shr_IScalar x 8#i32).val = x.val / 256 := by
    change (x.bv >>> 8).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have shift16 (x : U32) : (UScalar.wrapping_shr_IScalar x 16#i32).val = x.val / 65536 := by
    change (x.bv >>> 16).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨?_, ?_, ?_⟩ <;> apply UScalar.eq_of_val_eq
  · rw [UScalar.cast_val_eq, and8, packedMetaWord_val]
    change ((tag.val + flags.val * 256 + rng.val * 65536) % 256) % 256 = tag.val
    omega
  · rw [UScalar.cast_val_eq, and8, shift8, packedMetaWord_val]
    change (((tag.val + flags.val * 256 + rng.val * 65536) / 256) % 256) % 256 = flags.val
    omega
  · rw [UScalar.cast_val_eq, shift16, packedMetaWord_val]
    change ((tag.val + flags.val * 256 + rng.val * 65536) / 65536) % 65536 = rng.val
    omega

private theorem packedWordsRoundTrip (p : scope_backend.PackedNode)
    (wide : p.rng = core.num.U16.MAX →
      (p.u &&& 2147483648#u32) ≠ 0#u32 ∧ p.u ≠ scope_backend.U_ALL)
    (pad : unaryPackedKind p.kind → p.b = 0#u32) :
    ∃ raw, p.to_raw_words = .ok raw ∧
      scope_backend.PackedNode.from_raw_words raw = .ok (.Ok p) := by
  obtain ⟨tag, tagWrite, tagRead⟩ := packedKindTag p.kind
  obtain ⟨hTag, hFlags, hRng⟩ := packedMetaWord_parts tag p.flags p.rng
  let raw := Aeneas.Std.Array.make 4#usize ([p.a, p.b, p.u, packedMetaWord tag p.flags p.rng] : List U32)
  refine ⟨raw, ?_, ?_⟩
  · unfold scope_backend.PackedNode.to_raw_words
    simp only [tagWrite, lift, Std.bind_ok, raw, packedMetaWord]
  · have ra : Array.index_usize raw 0#usize = .ok p.a := rfl
    have rb : Array.index_usize raw 1#usize = .ok p.b := rfl
    have ru : Array.index_usize raw 2#usize = .ok p.u := rfl
    have rm : Array.index_usize raw 3#usize = .ok (packedMetaWord tag p.flags p.rng) := rfl
    unfold scope_backend.PackedNode.from_raw_words
    simp only [ra, rb, ru, rm, lift, Std.bind_ok, hTag, hFlags, hRng, tagRead, core.option.Option.ok_or]
    have wbit : scope_backend.WIDE_BIT = .ok 2147483648#u32 := by
      unfold scope_backend.WIDE_BIT
      rfl
    by_cases cap : p.rng = core.num.U16.MAX
    · obtain ⟨wideBit, notAll⟩ := wide cap
      simp only [cap, ↓reduceIte, wbit, Std.bind_ok, wideBit, notAll]
      cases p with
      | mk a b u kind flags rng =>
        cases kind <;> simp_all [unaryPackedKind]
    · simp only [cap, ↓reduceIte, Std.bind_ok]
      cases p with
      | mk a b u kind flags rng =>
        cases kind <;> simp_all [unaryPackedKind]

private def packedKindCode : scope_backend.PackedKind → Nat
  | .Bound => 0
  | .Free => 1
  | .Sort => 2
  | .Const => 3
  | .App => 4
  | .Lam => 5
  | .Pi => 6
  | .Let => 7
  | .Proj => 8
  | .Nat => 9
  | .Str => 10

private theorem packedKindTag_val {kind : scope_backend.PackedKind} {tag : U8}
    (read : scope_backend.PackedKind.to_u8 kind = .ok tag) :
    tag.val = packedKindCode kind := by
  cases kind <;> cases Result.ok_injective read <;> rfl

private theorem rawPackedMeta {p : scope_backend.PackedNode} {raw : Array U32 4#usize}
    (written : p.to_raw_words = .ok raw) :
    ∃ header : U32, raw.val = [p.a, p.b, p.u, header] ∧
      header.val % 256 = packedKindCode p.kind ∧
      header.val / 256 % 256 = p.flags.val ∧ header.val / 65536 = p.rng.val := by
  obtain ⟨tag, tagWrite, _⟩ := packedKindTag p.kind
  unfold scope_backend.PackedNode.to_raw_words at written
  simp only [tagWrite, lift, Std.bind_ok] at written
  cases Result.ok_injective written
  have ht : tag.val < 256 := tag.hBounds
  have hf : p.flags.val < 256 := p.flags.hBounds
  refine ⟨packedMetaWord tag p.flags p.rng, rfl, ?_, ?_, ?_⟩
  · rw [packedMetaWord_val, ← packedKindTag_val tagWrite]
    omega
  · rw [packedMetaWord_val]
    rw [show tag.val + p.flags.val * 256 + p.rng.val * 65536 =
        tag.val + (p.flags.val + p.rng.val * 256) * 256 by ring,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ht, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]
  · have fit : tag.val + p.flags.val * 256 < 65536 := by omega
    rw [packedMetaWord_val, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt fit, Nat.zero_add]

private theorem packedRawWriter (p : scope_backend.PackedNode) :
    ∃ raw, p.to_raw_words = .ok raw := by
  obtain ⟨tag, htag, _⟩ := packedKindTag p.kind
  unfold scope_backend.PackedNode.to_raw_words
  simp only [htag, lift, Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem rawPackedGuards {b : ByteArray} {d : Directory} {i : Nat}
    {p : scope_backend.PackedNode} {raw : Array U32 4#usize}
    (written : p.to_raw_words = .ok raw)
    (bytes : record b d PACKED_NODES 4 i = some (wordsN raw.val))
    (valid : (decodePacked b d i).isSome) :
    (p.rng = core.num.U16.MAX →
      (p.u &&& 2147483648#u32) ≠ 0#u32 ∧ p.u ≠ scope_backend.U_ALL) ∧
    (unaryPackedKind p.kind → p.b = 0#u32) := by
  obtain ⟨header, shape, kind, flags, rng⟩ := rawPackedMeta written
  have rmax : core.num.U16.MAX.val = u16Max := rfl
  have uall : scope_backend.U_ALL.val = uAll := Layered.Terms.u_all_val
  have codeBound : packedKindCode p.kind ≤ 10 := by cases p.kind <;> decide
  have hb : wideBit = 2 ^ 31 := rfl
  unfold decodePacked at valid
  simp only [Option.bind_eq_bind, bytes, wordsN, shape, List.map_cons, List.map_nil, idx,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, kind, flags, rng,
    show ¬ packedKindCode p.kind > 10 by omega] at valid
  have wide : ¬ (p.rng.val = u16Max ∧ (p.u.val / wideBit % 2 = 0 ∨ p.u.val = uAll)) := by
    intro rejected
    simp [rejected] at valid
  refine ⟨?_, ?_⟩
  · intro pRng
    have hu : p.u.val < 2 ^ 32 := p.u.hBounds
    have hrng : p.rng.val = u16Max := by rw [pRng, rmax]
    refine ⟨fun no => ?_, fun all => wide ⟨hrng, .inr (by rw [all, uall])⟩⟩
    have low := (wide_zero_iff p.u).mp no
    apply wide
    exact ⟨hrng, .inl (by rw [hb]; omega)⟩
  · intro unary
    apply UScalar.eq_of_val_eq
    change p.b.val = 0
    by_contra nonzero
    simp only [wide, ite_false] at valid
    cases hp : p.kind <;> simp [hp, packedKindCode, nonzero, unaryPackedKind] at unary valid

private theorem projectionPacked {fmt : ImageFormat} {b : ByteArray} {d : Directory} {v : ImageProjection}
    (directory : loadDirectory fmt b = .ok d) (accepted : decodeProjection fmt b = some v)
    {i : Nat} (inside : i < d.countOf PACKED_NODES) :
    (decodePacked b d i).isSome := by
  unfold decodeProjection at accepted
  simp only [Option.bind_eq_bind] at accepted
  obtain ⟨d', dir, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  rw [directory] at dir
  cases Option.some.inj dir
  iterate 6 obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · simp at accepted
  · obtain ⟨ns, nodes, _⟩ := Option.bind_eq_some_iff.mp accepted
    have read := (decodeAll_get nodes).2 i inside
    have inNodes : i < ns.size := by rwa [(decodeAll_get nodes).1]
    rw [_root_.Array.getElem?_eq_getElem inNodes] at read
    unfold decodeNode at read
    obtain ⟨row, got, _⟩ := Option.bind_eq_some_iff.mp read
    rw [got]
    rfl

private theorem packedHighBit (x : U32) :
    (x &&& 2147483648#u32) = 0#u32 ↔ x.val / wideBit % 2 = 0 := by
  rw [wide_zero_iff, wideBit]
  have bounded : x.val < 2 ^ 32 := x.hBounds
  omega

private theorem packedLowBits (x : U32) :
    (x &&& 2147483647#u32).val = x.val % wideBit := by
  rw [UScalar.val_and, wideBit]
  change x.val &&& (2 ^ 31 - 1) = x.val % 2 ^ 31
  exact Nat.and_two_pow_sub_one_eq_mod x.val 31

private theorem packedUAll (x : U32) : x = scope_backend.U_ALL ↔ x.val = uAll := by
  have aval : scope_backend.U_ALL.val = uAll := Layered.Terms.u_all_val
  rw [← aval]
  exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem packedRngMax (x : U16) : x = core.num.U16.MAX ↔ x.val = u16Max := by
  change x = core.num.U16.MAX ↔ x.val = core.num.U16.MAX.val
  exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private def packedMetaCheck {T : Type} (b : ByteArray) (d : Directory) (p : scope_backend.PackedNode)
    (tail : Option T) : Option T := do
  if p.rng.val = u16Max then
    let w ← u64At b d WIDE_MASKS (p.u.val % wideBit)
    if w < u16Max then none
  else if p.u.val = uAll then pure ()
  else if p.u.val / wideBit % 2 = 0 then pure ()
  else
    let mask ← u64At b d WIDE_MASKS (p.u.val % wideBit)
    if mask < 2 ^ 31 ∨ mask = 2 ^ 64 - 1 then none
    if p.rng.val > 64 then none
  tail

private def packedPayloadCheck (b : ByteArray) (d : Directory) (p : scope_backend.PackedNode) :
    Option PackedRecord := do
  match packedKindCode p.kind with
  | 7 | 8 =>
    if p.b.val ≥ d.countOf EXTRA then none
  | 3 =>
    if p.b.val = 0 ∨ p.b.val / wideBit % 2 = 1 then pure ()
    else
      let off := p.b.val - 1
      let len ← u32At b d LEVEL_ARGS off
      let _ ← u32Slice b d LEVEL_ARGS (off + 1) len
      pure ()
  | 9 =>
    if p.a.val ≥ d.countOf NATS then none
  | 10 =>
    if p.a.val ≥ d.countOf STRS then none
  | _ => pure ()
  pure ⟨p.a.val, p.b.val, p.u.val, packedKindCode p.kind, p.flags.val, p.rng.val⟩

private theorem packedWireGuards {b : ByteArray} {d : Directory} {i : Nat}
    {p : scope_backend.PackedNode} {raw : Array U32 4#usize}
    (written : p.to_raw_words = .ok raw)
    (bytes : record b d PACKED_NODES 4 i = some (wordsN raw.val))
    (valid : (decodePacked b d i).isSome) :
    (p.rng = core.num.U16.MAX →
      ∃ mask, u64At b d WIDE_MASKS (p.u &&& 2147483647#u32).val = some mask ∧ u16Max ≤ mask) ∧
    (p.rng ≠ core.num.U16.MAX → p.u ≠ scope_backend.U_ALL → (p.u &&& 2147483648#u32) ≠ 0#u32 →
      ∃ mask, u64At b d WIDE_MASKS (p.u &&& 2147483647#u32).val = some mask ∧
        2 ^ 31 ≤ mask ∧ mask ≠ 2 ^ 64 - 1 ∧ p.rng.val ≤ 64) ∧
    (p.kind = .Const → p.b ≠ 0#u32 → (p.b &&& 2147483648#u32) = 0#u32 →
      ∃ len, u32At b d LEVEL_ARGS (p.b.val - 1) = some len ∧ p.b.val + len ≤ d.countOf LEVEL_ARGS) ∧
    (p.kind = .Let ∨ p.kind = .Proj → p.b.val < d.countOf EXTRA) ∧
    (p.kind = .Nat → p.a.val < d.countOf NATS) ∧
    (p.kind = .Str → p.a.val < d.countOf STRS) := by
  obtain ⟨header, shape, kind, flags, rng⟩ := rawPackedMeta written
  obtain ⟨wide, pad⟩ := rawPackedGuards written bytes valid
  have codeBound : packedKindCode p.kind ≤ 10 := by cases p.kind <;> decide
  have guard : ¬ (p.rng.val = u16Max ∧ (p.u.val / wideBit % 2 = 0 ∨ p.u.val = uAll)) := by
    rintro ⟨rng, low | all⟩
    · exact (wide ((packedRngMax _).mpr rng)).1 ((packedHighBit _).mpr low)
    · exact (wide ((packedRngMax _).mpr rng)).2 ((packedUAll _).mpr all)
  unfold decodePacked at valid
  simp only [Option.bind_eq_bind, bytes, wordsN, shape, List.map_cons, List.map_nil, idx,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, kind, flags, rng,
    show ¬ packedKindCode p.kind > 10 by omega, guard, ite_false] at valid
  have residual : (packedMetaCheck b d p (packedPayloadCheck b d p)).isSome := by
    cases hp : p.kind <;> simp only [hp, packedKindCode] at valid
    all_goals
      first
      | simpa only [packedMetaCheck, packedPayloadCheck, hp, packedKindCode, Option.bind_eq_bind] using valid
      | (have bz : p.b.val = 0 := congrArg UScalar.val (pad (by rw [hp]; trivial))
         simpa only [packedMetaCheck, packedPayloadCheck, hp, packedKindCode,
           Option.bind_eq_bind, bz, ne_eq, not_true_eq_false, ite_false] using valid)
  have tail : (packedPayloadCheck b d p).isSome := by
    unfold packedMetaCheck at residual
    split at residual
    · simp only [Option.bind_eq_bind, Option.isSome_iff_exists] at residual ⊢
      obtain ⟨v, h⟩ := residual
      obtain ⟨mask, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · exact ⟨v, h⟩
    · split at residual
      · exact residual
      · split at residual
        · exact residual
        · simp only [Option.bind_eq_bind, Option.isSome_iff_exists] at residual ⊢
          obtain ⟨v, h⟩ := residual
          obtain ⟨mask, _, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · cases h
          · split at h
            · cases h
            · exact ⟨v, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr
    have hv := (packedRngMax _).mp hr
    simp only [packedMetaCheck, hv, ↓reduceIte, Option.bind_eq_bind, Option.isSome_iff_exists] at residual
    obtain ⟨v, hv⟩ := residual
    obtain ⟨mask, got, good⟩ := Option.bind_eq_some_iff.mp hv
    have ge : u16Max ≤ mask := by by_contra ng; simp [show mask < u16Max by omega] at good
    exact ⟨mask, by rwa [packedLowBits], ge⟩
  · intro hr hu hwide
    simp only [packedMetaCheck,
      show p.rng.val ≠ u16Max from fun e => hr ((packedRngMax _).mpr e),
      show p.u.val ≠ uAll from fun e => hu ((packedUAll _).mpr e),
      show p.u.val / wideBit % 2 ≠ 0 from fun e => hwide ((packedHighBit _).mpr e),
      ↓reduceIte, Option.bind_eq_bind, Option.isSome_iff_exists] at residual
    obtain ⟨v, hv⟩ := residual
    obtain ⟨mask, got, good⟩ := Option.bind_eq_some_iff.mp hv
    have holds : 2 ^ 31 ≤ mask ∧ ¬ mask = 2 ^ 64 - 1 ∧ p.rng.val ≤ 64 := by
      by_cases bad : mask < 2 ^ 31 ∨ mask = 2 ^ 64 - 1
      · simp only [bad, ite_true, Option.bind_none, reduceCtorEq] at good
      · by_cases rngBad : p.rng.val > 64
        · simp only [bad, ite_false, rngBad, ite_true, Option.bind_none, reduceCtorEq] at good
        · omega
    exact ⟨mask, by rwa [packedLowBits], holds⟩
  · intro hk zero bs
    have hi := (packedHighBit _).mp bs
    have nn : p.b.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    have good : ¬ (p.b.val = 0 ∨ p.b.val / wideBit % 2 = 1) := by omega
    simp only [packedPayloadCheck, hk, packedKindCode, good, ite_false, Option.bind_eq_bind,
      Option.isSome_iff_exists] at tail
    obtain ⟨out, h⟩ := tail
    obtain ⟨len, hlen, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hs, _⟩ := Option.bind_eq_some_iff.mp h
    unfold u32Slice at hs
    split at hs
    · rename_i fits
      have width : widths.getD (LEVEL_ARGS - 1) 0 = 4 := by decide
      have byteLength : d.hi LEVEL_ARGS - d.lo LEVEL_ARGS = d.countOf LEVEL_ARGS * 4 := by
        unfold Directory.hi Directory.lo Directory.rangeOf
        dsimp only
        rw [Nat.add_sub_cancel_left, width]
      rw [byteLength] at fits
      exact ⟨len, hlen, by omega⟩
    · cases hs
  · rintro (hk | hk) <;> by_contra no <;>
      simp [packedPayloadCheck, hk, packedKindCode, show d.countOf EXTRA ≤ p.b.val by omega] at tail
  · intro hk
    by_contra no
    simp [packedPayloadCheck, hk, packedKindCode, show d.countOf NATS ≤ p.a.val by omega] at tail
  · intro hk
    by_contra no
    simp [packedPayloadCheck, hk, packedKindCode, show d.countOf STRS ≤ p.a.val by omega] at tail

private theorem loadedRawRecord (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img)
    {sec width i : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ sectionCount)
    (aligned : widths.getD (sec.val - 1) 0 % 4 = 0)
    {values : List U32}
    (bytes : record (bytesOf all) d sec.val width.val i.val = some (wordsN values)) :
    ∃ r, snapshot.decode.record img sec width i = .ok r ∧ r.val = values := by
  obtain ⟨r, read, agree⟩ :=
    (record_matches w64 h sec h1 h20 (section_aligned d _ aligned) width i).2 _ bytes
  refine ⟨r, read, ?_⟩
  apply List.ext_getElem
  · simpa only [wordsN, List.length_map] using congrArg List.length agree
  · intro j hr hv
    apply UScalar.eq_of_val_eq
    have same := List.getElem_of_eq agree (by simpa using hr)
    simpa only [wordsN, List.getElem_map] using same

private theorem loadedCount {all : Slice U8} {d : Directory} {img : flat.Image} {sec : Usize}
    (image : Loaded all d img) (one : 1 ≤ sec.val) (count : sec.val ≤ sectionCount) :
    ∃ n, flat.Image.records img sec = .ok n ∧ n.val = d.countOf sec.val := by
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := image
  exact spec_eq_ok (records_spec mapped all observed directory fromMapped sec one count)

private theorem sectionSpan (d : Directory) (sec : Nat) :
    d.hi sec - d.lo sec = d.countOf sec * widths.getD (sec - 1) 0 :=
  Nat.add_sub_cancel_left _ _

private theorem loadedMaskAt {all : Slice U8} {d : Directory} {img : flat.Image}
    (image : Loaded all d img) (idx : Usize) {n : Nat}
    (read : u64At (bytesOf all) d WIDE_MASKS idx.val = some n) :
    ∃ count ws word, flat.Image.records img flat.WIDE_MASKS = .ok count ∧
      idx < count ∧ flat.Image.u64s img flat.WIDE_MASKS = .ok ws ∧
      Slice.index_usize ws idx = .ok word ∧ word.val = n := by
  have sec : Kernel.flat.WIDE_MASKS.val = WIDE_MASKS := by simp [Kernel.flat.WIDE_MASKS, WIDE_MASKS]
  have width : widths.getD (WIDE_MASKS - 1) 0 = 8 := by decide
  have span : d.hi WIDE_MASKS - d.lo WIDE_MASKS = d.countOf WIDE_MASKS * 8 := by
    rw [sectionSpan, width]
  obtain ⟨count, getCount, countVal⟩ := loadedCount image (sec := Kernel.flat.WIDE_MASKS)
    (by rw [sec]; decide) (by rw [sec]; decide)
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := image
  obtain ⟨ws, getWords, len, words⟩ := spec_eq_ok (u64s_spec mapped all observed directory fromMapped
    Kernel.flat.WIDE_MASKS (by rw [sec]; decide) (by rw [sec]; decide) (by rw [sec, span]; omega))
  have fits : d.lo WIDE_MASKS + 8 * (idx.val + 1) ≤ d.hi WIDE_MASKS := by
    by_contra no
    simp only [u64At, wordAt, no, ite_false, reduceCtorEq] at read
  have inside : idx.val < ws.val.length := by rw [len, sec, span]; omega
  have value := words idx.val inside
  rw [sec, read, getElem!_pos ws.val idx.val inside] at value
  refine ⟨count, ws, ws.val[idx.val], getCount, ?_, getWords, ?_, (Option.some.inj value).symm⟩
  · change idx.val < count.val
    rw [countVal, sec]
    omega
  · simp only [index_usize_eq, inside, ↓reduceDIte]

private theorem loadedPackedBase (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (image : Loaded all d img)
    (i : Usize) {p : scope_backend.PackedNode} {raw : Array U32 4#usize}
    (written : p.to_raw_words = .ok raw)
    (row : record (bytesOf all) d PACKED_NODES 4 i.val = some (wordsN raw.val))
    (valid : (decodePacked (bytesOf all) d i.val).isSome) :
    ∃ (r : Slice U32) (a b u tagWord : U32), snapshot.decode.record img flat.PACKED_NODES 4#usize i = .ok r ∧
      Slice.index_usize r 0#usize = .ok a ∧ Slice.index_usize r 1#usize = .ok b ∧
      Slice.index_usize r 2#usize = .ok u ∧ Slice.index_usize r 3#usize = .ok tagWord ∧
      scope_backend.PackedNode.from_raw_words (Array.make 4#usize ([a, b, u, tagWord] : List U32)) = .ok (.Ok p) := by
  have sec : Kernel.flat.PACKED_NODES.val = PACKED_NODES := by simp [Kernel.flat.PACKED_NODES, PACKED_NODES]
  obtain ⟨r, rec, words⟩ := loadedRawRecord w64 image (sec := Kernel.flat.PACKED_NODES)
    (width := 4#usize) (i := i) (by rw [sec]; decide) (by rw [sec]; decide)
    (by rw [sec]; decide) (by rwa [sec])
  obtain ⟨tagWord, rawShape, _⟩ := rawPackedMeta written
  obtain ⟨wide, pad⟩ := rawPackedGuards written row valid
  obtain ⟨raw', wrote, roundtrip⟩ := packedWordsRoundTrip p wide pad
  have same := Result.ok_injective (wrote.symm.trans written)
  rw [same] at roundtrip
  have rawEq : raw = Array.make 4#usize ([p.a, p.b, p.u, tagWord] : List U32) :=
    Aeneas.Std.Array.ext _ _ rawShape
  rw [rawEq] at roundtrip
  have e0 : (0#usize : Usize).val = 0 := rfl
  have e1 : (1#usize : Usize).val = 1 := rfl
  have e2 : (2#usize : Usize).val = 2 := rfl
  have e3 : (3#usize : Usize).val = 3 := rfl
  refine ⟨r, p.a, p.b, p.u, tagWord, rec, ?_, ?_, ?_, ?_, roundtrip⟩
  all_goals simp only [index_usize_eq, words, rawShape, e0, e1, e2, e3, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
    List.getElem_cons_zero, List.getElem_cons_succ]

private theorem loadedPackedMeta (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (image : Loaded all d img)
    (p : scope_backend.PackedNode)
    (wideBound : p.rng = core.num.U16.MAX →
      ∃ mask, u64At (bytesOf all) d WIDE_MASKS (p.u &&& 2147483647#u32).val = some mask ∧ u16Max ≤ mask)
    (wideMask : p.rng ≠ core.num.U16.MAX → p.u ≠ scope_backend.U_ALL → (p.u &&& 2147483648#u32) ≠ 0#u32 →
      ∃ mask, u64At (bytesOf all) d WIDE_MASKS (p.u &&& 2147483647#u32).val = some mask ∧
        2 ^ 31 ≤ mask ∧ mask ≠ 2 ^ 64 - 1 ∧ p.rng.val ≤ 64) :
    Std.bind (scope_backend.PackedNode.decode_meta_tag p) (fun mt =>
      match mt with
      | .WideMask idx =>
        Std.bind (flat.Image.records img flat.WIDE_MASKS) fun n =>
        Std.bind (massert (idx < n)) fun _ =>
        Std.bind (flat.Image.u64s img flat.WIDE_MASKS) fun ws =>
        Std.bind (Slice.index_usize ws idx) fun mask =>
        Std.bind (massert (mask ≥ (1#u64).wrapping_shl_IScalar 31#i32)) fun _ =>
        Std.bind (massert (mask != scope_backend.ALL_VARIABLES)) fun _ =>
        Std.bind (scope_backend.PackedNode.short_bound p) fun rng =>
        Std.bind (massert (rng ≤ 64#u16)) fun _ =>
        .ok img
      | .WideBound idx =>
        Std.bind (flat.Image.records img flat.WIDE_MASKS) fun n =>
        Std.bind (massert (idx < n)) fun _ =>
        Std.bind (flat.Image.u64s img flat.WIDE_MASKS) fun ws =>
        Std.bind (Slice.index_usize ws idx) fun mask =>
        Std.bind (massert (mask ≥ core.convert.num.FromU64U16.from core.num.U16.MAX)) fun _ =>
        .ok img
      | _ => .ok img) = .ok img := by
  let idx := UScalar.cast .Usize (p.u &&& 2147483647#u32)
  have idxVal := u32_usize_cast_val w64 (p.u &&& 2147483647#u32)
  unfold scope_backend.PackedNode.decode_meta_tag
  by_cases cap : p.rng = core.num.U16.MAX
  · obtain ⟨m, read, fits⟩ := wideBound cap
    obtain ⟨n, ws, word, getN, lt, getWS, getWord, value⟩ :=
      loadedMaskAt image idx (by change u64At _ _ _ (UScalar.cast .Usize _).val = _; rwa [idxVal])
    have bound : word ≥ core.convert.num.FromU64U16.from core.num.U16.MAX := by
      change 65535 ≤ word.val
      rw [value]
      exact fits
    dsimp only [idx] at lt getWord
    simp only [cap, ↓reduceIte, wide_bit_eq, lift, Std.bind_ok, not_wide_mask,
      getN, lt, getWS, getWord, bound, massert, ite_true]
  · by_cases all : p.u = scope_backend.U_ALL
    · simp only [cap, all, ↓reduceIte, Std.bind_ok]
    · by_cases high : (p.u &&& 2147483648#u32) = 0#u32
      · simp only [cap, all, high, ↓reduceIte, wide_bit_eq, lift, Std.bind_ok]
      · obtain ⟨m, read, fit, notAll, range⟩ := wideMask cap all high
        obtain ⟨n, ws, word, getN, lt, getWS, getWord, value⟩ :=
          loadedMaskAt image idx (by change u64At _ _ _ (UScalar.cast .Usize _).val = _; rwa [idxVal])
        have lower : word ≥ (1#u64).wrapping_shl_IScalar 31#i32 := by
          change 2147483648 ≤ word.val
          rwa [value]
        have distinct : (word != scope_backend.ALL_VARIABLES) = true := by
          rw [bne_iff_ne]
          intro eq
          apply notAll
          rw [← value, eq, all_val]
        have small : p.rng ≤ 64#u16 := range
        dsimp only [idx] at lt getWord
        simp only [cap, all, high, ↓reduceIte, wide_bit_eq, lift, Std.bind_ok, not_wide_mask,
          getN, lt, getWS, getWord, lower, distinct, small,
          scope_backend.PackedNode.short_bound, massert, ite_true]

private theorem loadedArgSlice {all : Slice U8} {d : Directory} {img : flat.Image}
    (image : Loaded all d img) :
    ∃ ws, flat.Image.u32s img flat.LEVEL_ARGS = .ok ws ∧
      ws.val.length = d.countOf LEVEL_ARGS ∧
      ∀ j (inside : j < ws.val.length), u32At (bytesOf all) d LEVEL_ARGS j = some (ws.val[j]'inside).val := by
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := image
  have sec : Kernel.flat.LEVEL_ARGS.val = LEVEL_ARGS := by simp [Kernel.flat.LEVEL_ARGS, LEVEL_ARGS]
  obtain ⟨ws, call, length, word⟩ := spec_eq_ok (u32s_spec mapped all observed directory fromMapped
    Kernel.flat.LEVEL_ARGS (by rw [sec]; decide) (by rw [sec]; decide)
    (section_aligned d _ (by rw [sec]; decide)))
  refine ⟨ws, call, ?_, ?_⟩
  · rw [sec, sectionSpan, show widths.getD (LEVEL_ARGS - 1) 0 = 4 by decide] at length
    omega
  · intro j inside
    simpa only [sec, getElem!_pos ws.val j inside] using word j inside

private theorem usizeCheckedAddFits (a b : Usize) (fits : a.val + b.val ≤ UScalar.max .Usize) :
    ∃ c, Usize.checked_add a b = some c ∧ c.val = a.val + b.val := by
  obtain ⟨c, call, value⟩ := spec_eq_ok (UScalar.add_spec (x := a) (y := b) fits)
  refine ⟨c, ?_, value⟩
  unfold Usize.checked_add core.num.checked_add_UScalar
  rw [call]
  rfl

private theorem loadedPackedPool (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (image : Loaded all d img)
    (p : scope_backend.PackedNode)
    (pool : p.kind = .Const → p.b ≠ 0#u32 → (p.b &&& 2147483648#u32) = 0#u32 →
      ∃ len, u32At (bytesOf all) d LEVEL_ARGS (p.b.val - 1) = some len ∧
        p.b.val + len ≤ d.countOf LEVEL_ARGS)
    (kind : p.kind = .Const) :
    Std.bind (scope_backend.PackedNode.decode_const_levels p) (fun clt =>
      match clt with
      | .Pooled off =>
        Std.bind (flat.Image.u32s img flat.LEVEL_ARGS) fun args =>
        Std.bind (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U32) args off) fun o =>
        Std.bind (core.option.Option.expect o (toStr "level_args offset out of bounds")) fun len =>
        Std.bind (core.option.Option.and_then
          snapshot.decode.decode_packed_node.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize
          (Usize.checked_add off 1#usize) (UScalar.cast .Usize len)) fun sum =>
        Std.bind (core.option.Option.expect sum (toStr "level_args range overflow")) fun stop =>
        Std.bind (massert (stop ≤ Slice.len args)) fun _ =>
        .ok p
      | _ => .ok p) = .ok p := by
  unfold scope_backend.PackedNode.decode_const_levels
  by_cases zero : p.b = 0#u32
  · simp only [zero, ↓reduceIte, Std.bind_ok]
  · have nz : p.b.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    by_cases wide : (p.b &&& 2147483648#u32) = 0#u32
    · obtain ⟨n, read, bound⟩ := pool kind zero wide
      obtain ⟨ws, getArgs, length, words⟩ := loadedArgSlice image
      let off := UScalar.cast .Usize (p.b.wrapping_sub 1#u32)
      have offVal : off.val = p.b.val - 1 := by
        dsimp only [off]
        rw [u32_usize_cast_val w64]
        exact uscalar_wrapping_sub_val p.b 1#u32 (by change 1 ≤ p.b.val; omega)
      have inside : off.val < ws.val.length := by rw [length, offVal]; omega
      let len := ws.val[off.val]
      have lenVal : len.val = n := by
        have atOff := words off.val inside
        have readAtOff : u32At (bytesOf all) d LEVEL_ARGS off.val = some n := by rwa [offVal]
        exact Option.some.inj (atOff.symm.trans readAtOff)
      have offRead : ws.val[off.val]? = some len := List.getElem?_eq_getElem inside
      have wsFit := Slice.length_ineq ws
      have maxEq : UScalar.max .Usize = Usize.max := by simp [UScalar.max, Usize.max, Usize.numBits]
      have oneVal : (1#usize : Usize).val = 1 := rfl
      have fitsBase : off.val + (1#usize : Usize).val ≤ UScalar.max .Usize := by
        rw [offVal, oneVal, maxEq]; omega
      obtain ⟨start, addOne, startVal⟩ := usizeCheckedAddFits off 1#usize fitsBase
      have endFits : start.val + (UScalar.cast .Usize len).val ≤ UScalar.max .Usize := by
        rw [startVal, offVal, u32_usize_cast_val w64, lenVal, oneVal, maxEq]
        omega
      obtain ⟨stop, addLen, stopVal⟩ := usizeCheckedAddFits start (UScalar.cast .Usize len) endFits
      have stopFits : stop ≤ Slice.len ws := by
        change stop.val ≤ ws.val.length
        rw [stopVal, startVal, offVal, u32_usize_cast_val w64, lenVal, length, oneVal]
        omega
      simp only [zero, ↓reduceIte, wide_bit_eq, lift, Std.bind_ok, wide, bne_self_eq_false, Bool.false_eq_true]
      dsimp only [off] at offRead addOne
      simp only [getArgs, core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok,
        Slice.getElem?_Usize_eq, offRead, core.option.Option.expect, Result.ofOption,
        addOne, core.option.Option.and_then,
        snapshot.decode.decode_packed_node.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize,
        snapshot.decode.decode_packed_node.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
        addLen, massert, stopFits, ↓reduceIte]
    · have nonZero : (p.b &&& 2147483648#u32 != 0#u32) = true := bne_iff_ne.mpr wide
      simp only [zero, wide_bit_eq, lift, Std.bind_ok, nonZero, ↓reduceIte]

private theorem loadedPackedRecord (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (image : Loaded all d img)
    (i : Usize) {p : scope_backend.PackedNode} {raw : Array U32 4#usize}
    (written : p.to_raw_words = .ok raw)
    (row : record (bytesOf all) d PACKED_NODES 4 i.val = some (wordsN raw.val))
    (valid : (decodePacked (bytesOf all) d i.val).isSome) :
    scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord.decode img i = .ok p := by
  obtain ⟨r, a, b, u, tagWord, rec, aRead, bRead, uRead, metaRead, parsed⟩ :=
    loadedPackedBase w64 image i written row valid
  obtain ⟨wideBound, wideMask, pool, extra, nat, str⟩ := packedWireGuards written row valid
  have imgEq := loadedPackedMeta w64 image p wideBound wideMask
  change snapshot.decode.decode_packed_node img i = .ok p
  unfold snapshot.decode.decode_packed_node
  simp only [rec, lift, Std.bind_ok, aRead, bRead, uRead, metaRead, parsed, core.result.Result.unwrap_or_else,
    scope_backend.PackedNode.impl.kind]
  rw [← Std.bind_assoc]
  conv =>
    lhs
    congr
    · exact imgEq
    · skip
  rw [Std.bind_ok]
  cases kind : p.kind
  all_goals try rfl
  · exact loadedPackedPool w64 image p pool kind
  · have sec : Kernel.flat.EXTRA.val = EXTRA := by simp [Kernel.flat.EXTRA, EXTRA]
    obtain ⟨n, read, value⟩ := loadedCount image (sec := Kernel.flat.EXTRA)
      (by rw [sec]; decide) (by rw [sec]; decide)
    have fits : UScalar.cast .Usize p.b < n := by
      change (UScalar.cast .Usize p.b).val < n.val
      rw [u32_usize_cast_val w64, value, sec]
      exact extra (.inl kind)
    simp only [scope_backend.PackedNode.extra_index, Std.bind_ok, read, fits, massert, ↓reduceIte]
  · have sec : Kernel.flat.EXTRA.val = EXTRA := by simp [Kernel.flat.EXTRA, EXTRA]
    obtain ⟨n, read, value⟩ := loadedCount image (sec := Kernel.flat.EXTRA)
      (by rw [sec]; decide) (by rw [sec]; decide)
    have fits : UScalar.cast .Usize p.b < n := by
      change (UScalar.cast .Usize p.b).val < n.val
      rw [u32_usize_cast_val w64, value, sec]
      exact extra (.inr kind)
    simp only [scope_backend.PackedNode.extra_index, Std.bind_ok, read, fits, massert, ↓reduceIte]
  · have sec : Kernel.flat.NATS.val = NATS := by simp [Kernel.flat.NATS, NATS]
    obtain ⟨n, read, value⟩ := loadedCount image (sec := Kernel.flat.NATS)
      (by rw [sec]; decide) (by rw [sec]; decide)
    have fits : UScalar.cast .Usize p.a < n := by
      change (UScalar.cast .Usize p.a).val < n.val
      rw [u32_usize_cast_val w64, value, sec]
      exact nat kind
    simp only [scope_backend.PackedNode.unary, Std.bind_ok, read, fits, massert, ↓reduceIte]
  · have sec : Kernel.flat.STRS.val = STRS := by simp [Kernel.flat.STRS, STRS]
    obtain ⟨n, read, value⟩ := loadedCount image (sec := Kernel.flat.STRS)
      (by rw [sec]; decide) (by rw [sec]; decide)
    have fits : UScalar.cast .Usize p.a < n := by
      change (UScalar.cast .Usize p.a).val < n.val
      rw [u32_usize_cast_val w64, value, sec]
      exact str kind
    simp only [scope_backend.PackedNode.unary, Std.bind_ok, read, fits, massert, ↓reduceIte]

/-! ### Mapped hash-table probing -/

private theorem slotIncrementVal {slots : Slice U64} {s : Usize} {lg : Nat}
    (power : slots.val.length = 2 ^ lg) (inside : s.val < slots.val.length) :
    (s.wrapping_add 1#usize &&& slots.len.wrapping_sub 1#usize).val =
      (s.val + 1) % slots.val.length := by
  have fits := slots.property
  have positive : 0 < slots.val.length := by omega
  have sub : (slots.len.wrapping_sub 1#usize).val = slots.val.length - 1 :=
    uscalar_wrapping_sub_val slots.len 1#usize (by change 1 ≤ slots.val.length; omega)
  rw [UScalar.val_and, usize_wrapping_add_val _ _ (by change s.val + 1 ≤ Usize.max; omega), sub]
  change (s.val + 1) &&& (slots.val.length - 1) = _
  rw [power, Nat.and_two_pow_sub_one_eq_mod]

private theorem slotHashVal (entry : U64) :
    (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar entry 32#i32)).val =
      entry.val / 2 ^ 32 := by
  have high : (UScalar.wrapping_shr_IScalar entry 32#i32).val = entry.val / 2 ^ 32 := by
    change (entry.bv >>> 32).toNat = entry.bv.toNat / 2 ^ 32
    rw [BitVec.toNat_ushiftRight]
    omega
  rw [UScalar.cast_val_eq, high, Nat.mod_eq_of_lt]
  have bounded : entry.val < 2 ^ 64 := entry.hBounds
  change entry.val / 2 ^ 32 < 2 ^ 32
  omega

private theorem slotID (w64 : System.Platform.numBits = 64) (entry : U64)
    (nonzero : 0 < entry.val % 2 ^ 32) :
    ∃ id, U32.checked_sub (UScalar.cast .U32 entry) 1#u32 = some id ∧
      (UScalar.cast .Usize id).val = entry.val % 2 ^ 32 - 1 := by
  let lo := UScalar.cast .U32 entry
  have loVal : lo.val = entry.val % 2 ^ 32 := by
    rw [UScalar.cast_val_eq]
    rfl
  have enough : (1#u32 : U32).val ≤ lo.val := by rw [loVal]; exact nonzero
  have spec := core.num.checked_sub_UScalar_bv_spec lo 1#u32
  cases result : U32.checked_sub lo 1#u32 with
  | none =>
    change core.num.checked_sub_UScalar lo 1#u32 = none at result
    rw [result] at spec
    exact False.elim (Nat.not_lt_of_ge enough spec)
  | some id =>
    have result' : core.num.checked_sub_UScalar lo 1#u32 = some id := result
    rw [result'] at spec
    exact ⟨id, rfl, by rw [u32_usize_cast_val w64, spec.2.1, loVal]; rfl⟩

private def probeReply (res : Sum (Option U32) Unit) : Readback Nat :=
  match res with
  | .inl (.some x) => .present x.val
  | .inl .none | .inr _ => .absent

private theorem mappedHashProbe (w64 : System.Platform.numBits = 64)
    {K Q A : Type} (H : core.hash.Hash K) (E : core.cmp.Eq Q)
    (B : core.borrow.Borrow K Q) (R : storage.PageRecord (K × U32))
    (m : storage.Map K U32) (key : Q) (fa : storage.FlatMap K U32)
    (slots : Slice U64) (hash : U32) (back : storage.packed.HashSlots)
    (bytes : ByteArray) (d : Directory) (sec n : Nat)
    (view : Nat → Option A) (same : A → Bool)
    (lg : Nat) (power : slots.val.length = 2 ^ lg) (count : d.countOf sec = slots.val.length)
    (words : ∀ (s : Nat) (hs : s < slots.val.length),
      u64At bytes d sec s = some (slots.val[s]'hs).val ∧
      ((slots.val[s]'hs).val ≠ 0 → 0 < (slots.val[s]'hs).val % 2 ^ 32 ∧
        (slots.val[s]'hs).val % 2 ^ 32 - 1 < n))
    (entries : ∀ (j : Usize), j.val < n →
      ∃ (k : K) (v : U32) (p : A) (q : Q),
        storage.Base.Insts.CoreOpsIndexIndexUsizeT.index R fa.entries j = .ok (k, v) ∧ v.val = j.val ∧
        pageGet view n j.val = some p ∧ B.borrow k = .ok q ∧
        core.cmp.impls.PartialEqShared.eq E.partialEqInst q key = .ok (same p)) :
    ∀ (fuel : Nat) (remaining s : Usize), remaining.val = fuel → s.val < slots.val.length →
      ∃ r, storage.Map.get_base_loop H E B R m key fa slots hash s remaining fa.entries back = .ok r ∧
        Leap.Image.probe bytes d sec view n hash.val same fuel s.val = probeReply r := by
  intro fuel
  induction fuel with
  | zero =>
    intro remaining s no _
    have empty : ¬ remaining > 0#usize := by change ¬ 0 < remaining.val; omega
    rw [storage.Map.get_base_loop.eq_1]
    simp only [empty, ite_false, Leap.Image.probe]
    exact ⟨.inr (), rfl, rfl⟩
  | succ fuel ih =>
    intro remaining s rem inside
    have positive : remaining > 0#usize := by change 0 < remaining.val; omega
    let entry := slots.val[s.val]'inside
    have get : Slice.index_usize slots s = .ok entry := by simp [index_usize_eq, inside, entry]
    obtain ⟨abstract, slotBound⟩ := words s.val inside
    change u64At bytes d sec s.val = some entry.val at abstract
    change entry.val ≠ 0 → 0 < entry.val % 2 ^ 32 ∧ entry.val % 2 ^ 32 - 1 < n at slotBound
    have rest : (remaining.wrapping_sub 1#usize).val = fuel := by
      have sub := uscalar_wrapping_sub_val remaining 1#usize (by change 1 ≤ remaining.val; omega)
      exact sub.trans (by change remaining.val - 1 = fuel; omega)
    let next : Usize := s.wrapping_add 1#usize &&& slots.len.wrapping_sub 1#usize
    have nextVal : next.val = (s.val + 1) % slots.val.length := slotIncrementVal power inside
    have nextIn : next.val < slots.val.length := by rw [nextVal]; exact Nat.mod_lt _ (by omega)
    rw [storage.Map.get_base_loop.eq_1, Leap.Image.probe]
    simp only [positive, ↓reduceIte, get, Std.bind_ok, abstract, lift]
    by_cases zero : entry = 0#u64
    · have hzero : entry.val = 0 := by rw [zero]; rfl
      simp only [zero, ↓reduceIte, Std.bind_ok, hzero]
      exact ⟨.inl none, rfl, rfl⟩
    · have notZero : entry.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      have equality : (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar entry 32#i32)) = hash ↔
          entry.val / 2 ^ 32 = hash.val := by
        rw [← slotHashVal entry]
        exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
      simp only [zero, ↓reduceIte, equality]
      obtain ⟨res, run, abstractRun⟩ := ih (remaining.wrapping_sub 1#usize) next rest nextIn
      have nextProbe : Leap.Image.probe bytes d sec view n hash.val same fuel ((s.val + 1) % d.countOf sec) =
          probeReply res := by rwa [count, ← nextVal]
      by_cases hit : entry.val / 2 ^ 32 = hash.val
      · simp only [hit, ↓reduceIte]
        obtain ⟨pos, idBound⟩ := slotBound notZero
        obtain ⟨id, checked, value⟩ := slotID w64 entry pos
        obtain ⟨k, v, p, q, getKV, vAt, dec, borrow, eq⟩ := entries
          (UScalar.cast .Usize id) (by rwa [value])
        have loNotZero : entry.val % 2 ^ 32 ≠ 0 := Nat.ne_of_gt pos
        have dec' : pageGet view n (entry.val % 2 ^ 32 - 1) = some p := by simpa only [value] using dec
        simp only [checked, core.option.Option.expect, Result.ofOption, Std.bind_ok, getKV,
          borrow, eq, loNotZero, ↓reduceIte, dec', alloc.sync.Arc.deref, uncurry_apply_pair]
        cases test : same p
        · refine ⟨res, ?_, ?_⟩
          · simp only [test, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
            exact run
          · simpa only [test, Bool.false_eq_true, ↓reduceIte] using nextProbe
        · refine ⟨.inl (some v), ?_, ?_⟩
          · simp only [test, ↓reduceIte, Std.bind_ok]
          · simp only [test, ↓reduceIte, probeReply, vAt, value]
      · simp only [hit, ↓reduceIte, Std.bind_ok]
        exact ⟨res, run, nextProbe⟩

private theorem loadedHashSlot (w64 : System.Platform.numBits = 64) (hash : U32) (sz : Usize)
    {lg : Nat} (power : sz.val = 2 ^ lg) :
    ∃ start, storage.slot hash sz = .ok start ∧ start.val = Leap.Image.slot hash.val sz.val ∧ start < sz := by
  let hashed := UScalar.cast .U64 hash
  let product := core.num.U64.wrapping_mul hashed 11400714819323198485#u64
  let hi := UScalar.wrapping_shr_IScalar product 32#i32
  let start := UScalar.cast .Usize hi &&& sz.wrapping_sub 1#usize
  have pos : 0 < sz.val := by rw [power]; exact Nat.two_pow_pos _
  have sourceHash : hashed.val = hash.val := by
    dsimp only [hashed]
    rw [UScalar.cast_val_eq]
    have fits : hash.val < 2 ^ 32 := hash.hBounds
    exact Nat.mod_eq_of_lt (by change hash.val < 2 ^ 64; omega)
  have outHi : hi.val = (hash.val * 11400714819323198485 % 2 ^ 64) / 2 ^ 32 := by
    have mul : product.val = hash.val * 11400714819323198485 % 2 ^ 64 := by
      dsimp only [product]
      change (U64.wrapping_mul hashed 11400714819323198485#u64).val = _
      rw [U64.wrapping_mul_val_eq, sourceHash]
      simp [U64.size, U64.numBits]
    change (product.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change product.val / 2 ^ 32 = _
    rw [mul]
  have hiCast : (UScalar.cast .Usize hi).val = hi.val := by
    rw [UScalar.cast_val_eq]
    have fits := hi.hBounds
    simp only [UScalarTy.numBits, w64]
    exact Nat.mod_eq_of_lt fits
  have enough : (1#usize : Usize).val ≤ sz.val := pos
  have sub : (sz.wrapping_sub 1#usize).val = sz.val - 1 :=
    uscalar_wrapping_sub_val sz 1#usize enough
  have mask : (sz.wrapping_sub 1#usize).val = 2 ^ lg - 1 := by rw [sub, power]
  have startVal : start.val = Leap.Image.slot hash.val sz.val := by
    dsimp only [start]
    rw [UScalar.val_and, hiCast, mask, Nat.and_two_pow_sub_one_eq_mod, outHi, ← power]
    rfl
  refine ⟨start, ?_, startVal, ?_⟩
  · simp only [storage.slot, lift, Std.bind_ok, start, hi, product, hashed]
  · change start.val < sz.val
    rw [startVal]
    exact Nat.mod_lt _ pos

private theorem loadedMappedHashGet (w64 : System.Platform.numBits = 64)
    {K Q A : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (HQ : core.hash.Hash Q) (EQ : core.cmp.Eq Q) (SQ : storage.StableHash Q)
    (B : core.borrow.Borrow K Q) (R : storage.PageRecord (K × U32))
    {m : storage.Map K U32} (key : Q) (b : storage.Base (K × U32))
    (index : storage.packed.HashSlots) (ws : Slice U64)
    (mapped : storage.Map.from_mapped_hash H E S b index = .ok m)
    (readSlots : storage.packed.HashSlots.as_slice index = .ok ws)
    (hash : U32) (hashRead : SQ.stable_hash key = .ok hash)
    (bytes : ByteArray) (d : Directory) (sec n : Nat)
    (view : Nat → Option A) (same : A → Bool)
    (lg : Nat) (power : ws.val.length = 2 ^ lg) (count : d.countOf sec = ws.val.length)
    (words : ∀ (s : Nat) (hs : s < ws.val.length),
      u64At bytes d sec s = some (ws.val[s]'hs).val ∧
      ((ws.val[s]'hs).val ≠ 0 → 0 < (ws.val[s]'hs).val % 2 ^ 32 ∧
        (ws.val[s]'hs).val % 2 ^ 32 - 1 < n))
    (entries : ∀ (j : Usize), j.val < n →
      ∃ (k : K) (v : U32) (p : A) (q : Q),
        storage.Base.Insts.CoreOpsIndexIndexUsizeT.index R b j = .ok (k, v) ∧ v.val = j.val ∧
        pageGet view n j.val = some p ∧ B.borrow k = .ok q ∧
        core.cmp.impls.PartialEqShared.eq EQ.partialEqInst q key = .ok (same p)) :
    ∃ ans, storage.Map.get H E S HQ EQ SQ B R m key = .ok ans ∧
      Leap.Image.hashLookup bytes d sec view n hash.val same = probeReply (.inl ans) := by
  let frame : storage.FlatMap K U32 := { entries := b, lookup := .MappedHash index }
  let remaining := ws.len
  obtain ⟨start, startRead, startVal, inside⟩ := loadedHashSlot w64 hash remaining power
  have inside' : start.val < ws.val.length := inside
  obtain ⟨reply, rawReply, semantic⟩ := mappedHashProbe w64 H EQ B R m key frame ws hash index
    bytes d sec n view same lg power count words entries ws.val.length remaining start rfl inside'
  have denote : Leap.Image.probe bytes d sec view n hash.val same (d.countOf sec)
      (Leap.Image.slot hash.val (d.countOf sec)) = probeReply reply := by
    rw [count]
    change Leap.Image.probe bytes d sec view n hash.val same ws.val.length
      (Leap.Image.slot hash.val remaining.val) = probeReply reply
    rw [← startVal]
    exact semantic
  unfold storage.Map.from_mapped_hash storage.Map.from_lookup at mapped
  simp only [storage.Base.impl.len, lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at mapped
  rw [← Result.ok_injective mapped] at rawReply ⊢
  unfold storage.Map.get
  simp only [std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty,
    KernelModel.FiniteMap.search, Std.bind_ok, Option.map_none, core.option.Option.is_none,
    std.collections.hash.set.HashSet.contains, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_some]
  unfold storage.Map.get_base
  simp only [core.option.Option.as_ref, Std.bind_ok, lift, alloc.sync.Arc.deref, readSlots, hashRead]
  dsimp only [remaining, frame, KernelModel.FiniteMap.empty] at startRead rawReply
  rw [startRead, Std.bind_ok, rawReply, Std.bind_ok]
  cases reply with
  | inl v => exact ⟨v, rfl, denote⟩
  | inr _ => exact ⟨none, rfl, denote⟩

private theorem loadedHashSlots {all : Slice U8} {d : Directory} {img : flat.Image}
    {sec : Usize} {slots : storage.packed.HashSlots}
    (image : Loaded all d img)
    (one : 1 ≤ sec.val) (within : sec.val ≤ sectionCount)
    (width : widths.getD (sec.val - 1) 0 = 8)
    (made : storage.packed.HashSlots.new img sec = .ok slots) :
    ∃ words, storage.packed.HashSlots.as_slice slots = .ok words ∧
      words.val.length = d.countOf sec.val ∧
      ∀ j (hj : j < words.val.length), u64At (bytesOf all) d sec.val j = some (words.val[j]'hj).val := by
  obtain ⟨mapped, fmt, backing, directory, fromMapped⟩ := image
  have align : (d.hi sec.val - d.lo sec.val) % 8 = 0 := by
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, Nat.add_sub_cancel_left, width]
    omega
  obtain ⟨ws, hw, length, reads⟩ := spec_eq_ok (u64s_spec mapped all backing directory fromMapped
    sec one within align)
  have size : ws.val.length = d.countOf sec.val := by
    rw [length]
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, Nat.add_sub_cancel_left, width]
    omega
  unfold storage.packed.HashSlots.new at made
  obtain ⟨s, sectionCall, equal⟩ := bind_eq_ok made
  cases Result.ok_injective equal
  have same : storage.packed.HashSlots.as_slice slots = flat.Image.u64s img sec := by
    unfold flat.Image.section at sectionCall
    simp only [lift, Std.bind_ok, Leap.Image.data_clone_eq] at sectionCall
    obtain ⟨data, get, eq⟩ := bind_eq_ok sectionCall
    cases Result.ok_injective eq
    unfold storage.packed.HashSlots.as_slice flat.Image.u64s
    simp only [lift, Std.bind_ok, get]
  exact ⟨ws, same.trans hw, size, fun j hj => by rw [reads j hj, getElem!_pos ws.val j hj]⟩

private theorem mapOKOfFirst {K : Type} [DecidableEq K]
    (record : storage.PageRecord (K × U32)) (lookup : storage.Map K U32 → K → Result (Option U32))
    {m : storage.Map K U32} {flat : storage.FlatMap K U32} {unique : Bool}
    (keyOK : K → Prop) (backing : m.flat = some flat)
    (base : FlatBaseOK record flat.entries) (entries : List (K × U32))
    (length : entries.length = flat.entries.len.val)
    (reads : ∀ (i : Usize) (hi : i.val < entries.length),
      storage.Base.get record flat.entries i = .ok (some (entries[i.val]'hi)))
    (uniqueKeys : (if unique then (entries.map Prod.fst).Nodup else True))
    (keyFits : ∀ (i : Nat) (hi : i < entries.length), keyOK (entries[i]'hi).1)
    (first : ∀ k, keyOK k → ∃ o, lookup m k = .ok o ∧
      (match o with | none => .absent | some n => .present n.val) =
        firstIndex entries.toArray (fun p => decide (p.1 = k)))
    (indices : ∀ (i : Nat) (hi : i < entries.length), (entries[i]'hi).2.val = i) :
    FlatMapOK record lookup m unique keyOK := by
  refine ⟨?_, fun k hk => let ⟨o, read, _⟩ := first k hk; ⟨o, read⟩⟩
  intro fa hfa
  rw [backing] at hfa
  cases Option.some.inj hfa
  refine ⟨base, entries, length, reads, uniqueKeys, ?_, ?_⟩
  · intro i hi before _ _
    let k := (entries[i]'hi).1
    have find : entries.toArray.findIdx? (fun p => decide (p.1 = k)) = some i := by
      apply _root_.Array.findIdx?_eq_some_iff_getElem.mpr
      refine ⟨by simpa, by simp [k], ?_⟩
      intro j hj
      simpa [k] using before j hj
    obtain ⟨o, got, obs⟩ := first k (keyFits i hi)
    simp only [firstIndex, find] at obs
    cases o with
    | none => cases obs
    | some id =>
      have eq : id.val = (entries[i]'hi).2.val := (Readback.present.inj obs).trans (indices i hi).symm
      exact got.trans (congrArg (fun x => Result.ok (some x)) (UScalar.eq_of_val_eq eq))
  · intro k hk absent _ _
    have find : entries.toArray.findIdx? (fun p => decide (p.1 = k)) = none := by
      apply _root_.Array.findIdx?_eq_none_iff.mpr
      intro p mem
      have h : p ∈ entries := by simpa using mem
      apply decide_eq_false
      intro key
      exact absent p.2 (by simpa [← key] using h)
    obtain ⟨o, got, obs⟩ := first k hk
    simp only [firstIndex, find] at obs
    cases o with
    | none => exact got
    | some id => cases obs

private theorem probeFalseNeverPresent {A : Type} (b : ByteArray) (d : Directory)
    (sec : Nat) (decode : Nat → Option A) (n hash : Nat) :
    ∀ remaining s index,
      Leap.Image.probe b d sec decode n hash (fun _ => false) remaining s ≠ .present index := by
  intro remaining
  induction remaining with
  | zero => intro s i; simp [Leap.Image.probe]
  | succ k ih =>
    intro s i h
    rw [Leap.Image.probe] at h
    split at h
    · cases h
    · cases h
    · split at h
      · split at h
        · cases h
        · simp only [Bool.false_eq_true, ite_false] at h
          split at h
          · cases h
          · exact ih _ _ h
      · exact ih _ _ h

private theorem firstIndexOfProjection {K A : Type} [DecidableEq K] [DecidableEq A]
    (keys : List (K × U32)) (values : _root_.Array A) (view : K → Option A)
    (length : values.size = keys.length)
    (related : ∀ i (hi : i < keys.length), view (keys[i]'hi).1 = some (values[i]'(length.symm ▸ hi)))
    (injective : ∀ x y v, view x = some v → view y = some v → x = y)
    (k : K) :
    firstIndex values (fun x => decide (some x = view k)) =
      firstIndex keys.toArray (fun x => decide (x.1 = k)) := by
  unfold firstIndex
  have prop (i : Nat) (hi : i < keys.length) :
      some (values[i]'(length.symm ▸ hi)) = view k ↔ (keys[i]'hi).1 = k := by
    constructor
    · intro same
      exact injective _ _ _ (related i hi) same.symm
    · intro same
      rw [← same, related]
  cases idx : keys.toArray.findIdx? (fun x => decide (x.1 = k)) with
  | none =>
    have other : values.findIdx? (fun x => decide (some x = view k)) = none := by
      apply _root_.Array.findIdx?_eq_none_iff.mpr
      intro x mem
      obtain ⟨i, hi, rfl⟩ := _root_.Array.mem_iff_getElem.mp mem
      have inside : i < keys.length := length ▸ hi
      have miss := (_root_.Array.findIdx?_eq_none_iff.mp idx) (keys[i]'inside)
        (by simpa using List.getElem_mem inside)
      simp only [decide_eq_false_iff_not] at miss ⊢
      exact fun he => miss ((prop i inside).mp he)
    rw [other]
  | some i =>
    obtain ⟨inArray, isKey, earlier⟩ := _root_.Array.findIdx?_eq_some_iff_getElem.mp idx
    have inside : i < keys.length := by simpa using inArray
    have other : values.findIdx? (fun x => decide (some x = view k)) = some i := by
      apply _root_.Array.findIdx?_eq_some_iff_getElem.mpr
      refine ⟨length.symm ▸ inside, decide_eq_true ((prop i inside).mpr (by simpa using isKey)), ?_⟩
      intro j hj
      have jIn : j < keys.length := Nat.lt_trans hj inside
      intro hit
      apply earlier j hj
      have key := (prop j jIn).mp (of_decide_eq_true hit)
      simpa using key
    rw [other]

private theorem mappedHashFirst (w64 : System.Platform.numBits = 64)
    {K A : Type} [DecidableEq K] [DecidableEq A]
    (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (HQ : core.hash.Hash K) (EQ : core.cmp.Eq K) (SQ : storage.StableHash K)
    (B : core.borrow.Borrow K K) (R : storage.PageRecord (K × U32))
    (borrowEq : ∀ k, B.borrow k = .ok k)
    (eqLaw : ∀ x y, core.cmp.impls.PartialEqShared.eq EQ.partialEqInst x y = .ok (decide (x = y)))
    {m : storage.Map K U32} (base : storage.Base (K × U32)) (slots : storage.packed.HashSlots)
    (mapped : storage.Map.from_mapped_hash H E S base slots = .ok m)
    {all : Slice U8} {d : Directory} {img : flat.Image} {sec : Usize}
    (image : Loaded all d img) (one : 1 ≤ sec.val) (within : sec.val ≤ sectionCount)
    (width : widths.getD (sec.val - 1) 0 = 8)
    (made : storage.packed.HashSlots.new img sec = .ok slots)
    (cap : (d.countOf sec.val).isPowerOfTwo)
    (keyOK : K → Prop) (view : K → Option A) (viewHash : A → Nat)
    (hashTotal : ∀ k, keyOK k → ∃ h, SQ.stable_hash k = .ok h)
    (hashSound : ∀ k x h, view k = some x → SQ.stable_hash k = .ok h → h.val = viewHash x)
    (injective : ∀ x y a, view x = some a → view y = some a → x = y)
    (entries : List (K × U32)) (values : _root_.Array A)
    (length : values.size = entries.length)
    (related : ∀ i (hi : i < entries.length),
      view (entries[i]'hi).1 = some (values[i]'(length.symm ▸ hi)))
    (reads : ∀ (i : Usize) (hi : i.val < entries.length),
      storage.Base.get R base i = .ok (some (entries[i.val]'hi)) ∧ (entries[i.val]'hi).2.val = i.val)
    (table : BaseHashTableOK (bytesOf all) d sec.val values viewHash)
    (wire : Nat → Option A)
    (wireRows : ∀ j (hi : j < entries.length),
      pageGet wire entries.length j = some (values[j]'(length.symm ▸ hi)))
    (wireFirst : ∀ k, hashLookup (bytesOf all) d sec.val wire entries.length (viewHash k)
      (fun a => decide (a = k)) = firstIndex values (fun a => decide (a = k))) :
    ∀ k, keyOK k →
      ∃ o, storage.Map.get H E S HQ EQ SQ B R m k = .ok o ∧
        (match o with | none => .absent | some n => .present n.val) =
          firstIndex entries.toArray (fun r => decide (r.1 = k)) := by
  intro k hk
  obtain ⟨words, slotsRead, size, readSlots⟩ := loadedHashSlots image one within width made
  obtain ⟨lg, power⟩ := cap
  obtain ⟨hash, hashRead⟩ := hashTotal k hk
  have tableWords (j : Nat) (hj : j < words.val.length) :
      u64At (bytesOf all) d sec.val j = some (words.val[j]'hj).val ∧
      ((words.val[j]'hj).val ≠ 0 → 0 < (words.val[j]'hj).val % 2 ^ 32 ∧
        (words.val[j]'hj).val % 2 ^ 32 - 1 < entries.length) := by
    refine ⟨readSlots j hj, ?_⟩
    obtain ⟨word, wireRead, valid⟩ := table.1 j (by rwa [size] at hj)
    rw [readSlots j hj] at wireRead
    cases Option.some.inj wireRead
    intro nonzero
    obtain ⟨positive, pos, _⟩ := valid nonzero
    exact ⟨positive, length ▸ pos⟩
  let same : A → Bool := fun x => decide (some x = view k)
  have readEntries (j : Usize) (inside : j.val < entries.length) :
      ∃ (key : K) (value : U32) (a : A) (q : K),
        storage.Base.Insts.CoreOpsIndexIndexUsizeT.index R base j = .ok (key, value) ∧ value.val = j.val ∧
        pageGet wire entries.length j.val = some a ∧ B.borrow key = .ok q ∧
        core.cmp.impls.PartialEqShared.eq EQ.partialEqInst q k = .ok (same a) := by
    let row := entries[j.val]'inside
    let repr := values[j.val]'(length.symm ▸ inside)
    obtain ⟨get, index⟩ := reads j inside
    have equiv : row.1 = k ↔ some repr = view k := by
      constructor
      · intro same
        rw [← same]
        exact (related j.val inside).symm
      · intro same
        exact injective _ _ _ (related j.val inside) same.symm
    refine ⟨row.1, row.2, repr, row.1, ?_, index, wireRows j.val inside, borrowEq row.1, ?_⟩
    · unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      rw [get, Std.bind_ok]
      exact rfl
    · have test : decide (row.1 = k) = same repr := by
        simp only [same, equiv]
      exact (eqLaw row.1 k).trans (congrArg Result.ok test)
  obtain ⟨o, answer, observed⟩ := loadedMappedHashGet w64 H E S HQ EQ SQ B R k base slots words
    mapped slotsRead hash hashRead (bytesOf all) d sec.val entries.length wire same
    lg (size.trans power) size.symm tableWords readEntries
  refine ⟨o, answer, ?_⟩
  have projection := firstIndexOfProjection entries values view length related injective k
  rw [← projection]
  cases vk : view k with
  | none =>
    have noneSame : same = fun _ => false := by funext a; simp [same, vk]
    have find : values.findIdx? (fun x => decide (some x = (none : Option A))) = none := by
      apply _root_.Array.findIdx?_eq_none_iff.mpr
      simp
    rw [firstIndex, find]
    cases o with
    | none => rfl
    | some id =>
      rw [noneSame] at observed
      exact (probeFalseNeverPresent _ _ _ _ _ _ _ _ id.val observed).elim
  | some value =>
    have eqTest : same = fun a => decide (a = value) := by
      funext a; simp [same, vk]
    rw [hashSound k value hash vk hashRead, eqTest, wireFirst] at observed
    cases o <;> simpa only [probeReply, Option.some.injEq] using observed.symm

private theorem loadedBaseReads {T : Type} {R : storage.PageRecord T}
    {img : flat.Image} {n : Usize} {b : storage.Base T}
    (call : snapshot.thaw.base R img n = .ok b)
    (decodes : ∀ i : Usize, i.val < n.val → ∃ v, R.decode img i = .ok v)
    (endFits : ∀ i : Usize, i.val < n.val → i.val / 64 * 64 + 64 ≤ Usize.max)
    (charges : ∀ s : Slice T, (∀ v ∈ s.val, ∃ i, R.decode img i = .ok v) →
       ∃ bytes, R.decoded_bytes s = .ok bytes) :
    FlatBaseOK R b ∧ b.len = n ∧
    (∀ fl, b.flat = some fl → ∀ pg, fl.pages = some pg → pg.cache.image = img) ∧
    ∀ i : Usize, i.val < n.val → ∀ v, R.decode img i = .ok v →
      storage.Base.get R b i = .ok (some v) ∧ BaseUncached R b i v := by
  have wf := FlatBaseOK.thaw_base call decodes endFits charges
  unfold snapshot.thaw.base at call
  obtain ⟨pages, new, call⟩ := bind_eq_ok call
  unfold storage.Base.from_packed at call
  have shape := (Result.ok_injective call).symm
  have image : pages.cache.image = img := by
    unfold storage.page_cache.Pages.new at new
    obtain ⟨cache, built, new⟩ := bind_eq_ok new
    simp only [lift, Std.bind_ok, alloc.sync.Arc.new] at new
    cases Result.ok_injective new
    unfold storage.page_cache.Cache.new at built
    iterate 8 obtain ⟨_, _, built⟩ := bind_eq_ok built
    cases Result.ok_injective built
    rfl
  refine ⟨wf, by rw [shape], ?_, ?_⟩
  · intro flat flatEq pg pgEq
    rw [shape] at flatEq
    cases Option.some.inj flatEq
    cases Option.some.inj pgEq
    exact image
  · intro i inside v decode
    let flat : storage.Flat T := ⟨n, alloc.vec.Vec.new _, n, alloc.vec.Vec.new _, some pages⟩
    have flatEq : b.flat = some flat := by rw [shape]
    obtain ⟨v', got, read⟩ := wf.get_prefix flatEq (show flat.pages = some pages from rfl)
      (show i.val < flat.prefix_len.val from inside)
    rw [image] at got
    cases Result.ok_injective (got.symm.trans decode)
    refine ⟨read, ⟨.Owned v, ?_, rfl⟩⟩
    rw [shape]
    unfold storage.producer.Base.get_uncached
    have notPast : ¬ i ≥ n := by exact Nat.not_le_of_lt inside
    simp only [alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, alloc.vec.Vec.new,
      alloc.vec.Vec.from_val, List.getElem?_nil, Std.bind_ok, core.option.Option.as_ref,
      core.option.Option.expect, Result.ofOption, notPast, ite_false,
      storage.page_cache.Pages.decode_uncached, storage.page_cache.Cache.decode_uncached,
      lift, alloc.sync.Arc.deref, image, decode]

private theorem loadedHashMapOK (w64 : System.Platform.numBits = 64)
    {K A : Type} [DecidableEq K] [DecidableEq A]
    (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (HQ : core.hash.Hash K) (EQ : core.cmp.Eq K) (SQ : storage.StableHash K)
    (B : core.borrow.Borrow K K) (R : storage.PageRecord (K × U32))
    (borrowEq : ∀ k, B.borrow k = .ok k)
    (eqLaw : ∀ x y, core.cmp.impls.PartialEqShared.eq EQ.partialEqInst x y = .ok (decide (x = y)))
    {m : storage.Map K U32} {base : storage.Base (K × U32)} {slots : storage.packed.HashSlots}
    (mapped : storage.Map.from_mapped_hash H E S base slots = .ok m)
    {all : Slice U8} {d : Directory} {img : flat.Image} {sec n : Usize}
    (image : Loaded all d img) (one : 1 ≤ sec.val) (within : sec.val ≤ sectionCount)
    (width : widths.getD (sec.val - 1) 0 = 8)
    (made : storage.packed.HashSlots.new img sec = .ok slots)
    (cap : (d.countOf sec.val).isPowerOfTwo)
    (baseCall : snapshot.thaw.base R img n = .ok base)
    (endFits : ∀ i : Usize, i.val < n.val → i.val / 64 * 64 + 64 ≤ Usize.max)
    (charges : ∀ s : Slice (K × U32), (∀ v ∈ s.val, ∃ i, R.decode img i = .ok v) →
       ∃ bytes, R.decoded_bytes s = .ok bytes)
    (unique : Bool) (keyOK : K → Prop) (view : K → Option A) (viewHash : A → Nat)
    (hashTotal : ∀ k, keyOK k → ∃ h, SQ.stable_hash k = .ok h)
    (hashSound : ∀ k x h, view k = some x → SQ.stable_hash k = .ok h → h.val = viewHash x)
    (injective : ∀ x y a, view x = some a → view y = some a → x = y)
    (values : _root_.Array A) (len : values.size = n.val)
    (uniqueValues : unique = true → values.toList.Nodup)
    (decode : ∀ i : Usize, ∀ hi : i.val < n.val,
      ∃ (k : K) (id : U32), R.decode img i = .ok (k, id) ∧ id.val = i.val ∧ keyOK k ∧
        view k = some (values[i.val]'(len.symm ▸ hi)))
    (table : BaseHashTableOK (bytesOf all) d sec.val values viewHash)
    (wire : Nat → Option A)
    (wireRows : ∀ j (hi : j < n.val), pageGet wire n.val j = some (values[j]'(len.symm ▸ hi)))
    (wireFirst : ∀ k, hashLookup (bytesOf all) d sec.val wire n.val (viewHash k)
      (fun a => decide (a = k)) = firstIndex values (fun a => decide (a = k))) :
    FlatMapOK R (storage.Map.get H E S HQ EQ SQ B R) m unique keyOK ∧
    (∀ k, keyOK k → ∃ o, storage.Map.get H E S HQ EQ SQ B R m k = .ok o ∧
      (match o with | none => .absent | some n => .present n.val) =
        firstIndex values (fun x => decide (some x = view k))) := by
  classical
  let ix (j : Fin n.val) : Usize := Usize.ofNatCore j.val (Nat.lt_trans j.isLt n.hBounds)
  have ixVal (j : Fin n.val) : (ix j).val = j.val := Usize.ofNatCore_val_eq _
  have existsRow (j : Fin n.val) :
      ∃ row : K × U32, R.decode img (ix j) = .ok row ∧ row.2.val = j.val ∧ keyOK row.1 ∧
        view row.1 = some (values[j.val]'(len.symm ▸ j.isLt)) := by
    obtain ⟨k, id, read, index, fits, views⟩ := decode (ix j) (by rw [ixVal]; exact j.isLt)
    refine ⟨(k, id), read, by rwa [ixVal] at index, fits, ?_⟩
    simpa only [ixVal] using views
  let rows := List.ofFn fun j => Classical.choose (existsRow j)
  have rowLen : rows.length = n.val := List.length_ofFn
  have rowSpec (i : Usize) (hi : i.val < rows.length) :
      R.decode img i = .ok (rows[i.val]'hi) ∧ (rows[i.val]'hi).2.val = i.val ∧
      keyOK (rows[i.val]'hi).1 ∧
      ∀ hii : i.val < n.val, view (rows[i.val]'hi).1 = some (values[i.val]'(len.symm ▸ hii)) := by
    let j : Fin n.val := ⟨i.val, rowLen ▸ hi⟩
    have same : ix j = i := UScalar.eq_of_val_eq (ixVal j)
    have elem : rows[i.val]'hi = Classical.choose (existsRow j) := List.getElem_ofFn hi
    obtain ⟨h, atIndex, fits, related⟩ := Classical.choose_spec (existsRow j)
    exact ⟨by rwa [elem, ← same], elem ▸ atIndex, elem ▸ fits, fun _ => elem ▸ related⟩
  have num (i : Nat) (hi : i < rows.length) : i < 2 ^ UScalarTy.Usize.numBits :=
    Nat.lt_trans (rowLen ▸ hi) n.hBounds
  have rel (i : Nat) (hi : i < rows.length) :
      view (rows[i]'hi).1 = some (values[i]'((len.trans rowLen.symm).symm ▸ hi)) := by
    let j : Fin n.val := ⟨i, rowLen ▸ hi⟩
    have elem : rows[i]'hi = Classical.choose (existsRow j) := List.getElem_ofFn hi
    rw [elem]
    exact (Classical.choose_spec (existsRow j)).2.2.2
  obtain ⟨baseOK, nEq, _, atBase⟩ :=
    loadedBaseReads baseCall (fun i hi => by obtain ⟨k, id, read, _⟩ := decode i hi; exact ⟨(k,id), read⟩)
      endFits charges
  have reads (i : Usize) (hi : i.val < rows.length) :
      storage.Base.get R base i = .ok (some (rows[i.val]'hi)) ∧ (rows[i.val]'hi).2.val = i.val :=
    ⟨(atBase i (rowLen ▸ hi) _ (rowSpec i hi).1).1, (rowSpec i hi).2.1⟩
  have first := mappedHashFirst w64 H E S HQ EQ SQ B R borrowEq eqLaw base slots mapped image
    one within width made cap keyOK view viewHash hashTotal hashSound injective rows values
    (len.trans rowLen.symm) rel reads table wire
    (fun j hj => by simpa only [rowLen] using wireRows j (rowLen ▸ hj))
    (by simpa only [rowLen] using wireFirst)
  have flatEq : m.flat = some ⟨base, .MappedHash slots⟩ := by
    unfold storage.Map.from_mapped_hash storage.Map.from_lookup at mapped
    simp only [storage.Base.impl.len, lift, alloc.sync.Arc.new, Std.bind_ok] at mapped
    iterate 2 obtain ⟨_, -, mapped⟩ := bind_eq_ok mapped
    cases Result.ok_injective mapped
    rfl
  have uniqueRows : if unique then (rows.map Prod.fst).Nodup else True := by
    cases hu : unique with
    | false => trivial
    | true =>
      simp only [↓reduceIte]
      apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro i j hi hj eq
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at eq
      have tied := (rel i hi).symm.trans ((congrArg view eq).trans (rel j hj))
      apply (uniqueValues hu).eq_of_getElem_eq (by simpa [len, ← rowLen] using hi)
        (by simpa [len, ← rowLen] using hj)
      simpa using Option.some.inj tied
  refine ⟨mapOKOfFirst R _ keyOK flatEq baseOK rows (rowLen.trans (congrArg UScalar.val nEq).symm)
    (fun i hi => (reads i hi).1) uniqueRows ?_ first ?_, ?_⟩
  · intro i hi
    have h := (rowSpec (Usize.ofNatCore i (num i hi)) (by simpa using hi)).2.2.1
    simpa using h
  · intro i hi
    have h := (rowSpec (Usize.ofNatCore i (num i hi)) (by simpa using hi)).2.1
    simpa using h
  · intro k hKey
    obtain ⟨o, got, semantic⟩ := first k hKey
    exact ⟨o, got, semantic.trans (firstIndexOfProjection rows values view
      (len.trans rowLen.symm) rel injective k).symm⟩

private theorem loadedHashSound {K A : Type} [DecidableEq A] (lookup : K → Result (Option U32))
    (keyOK : K → Prop) (view : K → Option A) (values : _root_.Array A)
    (first : ∀ k, keyOK k → ∃ o, lookup k = .ok o ∧
      (match o with | none => .absent | some n => .present n.val) =
        firstIndex values (fun x => decide (some x = view k)))
    {k : K} {id : U32}
    (hKey : keyOK k) (read : lookup k = .ok (some id)) :
    ∃ hi : id.val < values.size, view k = some (values[id.val]'hi) := by
  obtain ⟨o, got, semantic⟩ := first k hKey
  have equal : o = some id := Result.ok_injective (got.symm.trans read)
  rw [equal] at semantic
  change Readback.present id.val = firstIndex values (fun x => decide (some x = view k)) at semantic
  unfold firstIndex at semantic
  cases find : values.findIdx? (fun x => decide (some x = view k)) with
  | none => rw [find] at semantic; cases semantic
  | some j =>
    rw [find] at semantic
    have index : id.val = j := Readback.present.inj semantic
    obtain ⟨hi, hval, _⟩ := _root_.Array.findIdx?_eq_some_iff_getElem.mp find
    have related : some (values[j]'hi) = view k := of_decide_eq_true hval
    exact ⟨by rwa [index], by simpa only [index] using related.symm⟩

private theorem loadedHashComplete {K A : Type} [DecidableEq A] (lookup : K → Result (Option U32))
    (keyOK : K → Prop) (view : K → Option A) (values : _root_.Array A)
    (first : ∀ k, keyOK k → ∃ o, lookup k = .ok o ∧
      (match o with | none => .absent | some n => .present n.val) =
        firstIndex values (fun x => decide (some x = view k)))
    {k : K} {j : Nat} (hi : j < values.size) (viewAt : view k = some (values[j]'hi))
    (hKey : keyOK k) :
    ∃ id : U32, lookup k = .ok (some id) ∧ (values.toList.Nodup → id.val = j) := by
  obtain ⟨o, got, semantic⟩ := first k hKey
  have find := _root_.Array.findIdx?_eq_some_of_exists
    (p := fun x => decide (some x = view k))
    ⟨values[j]'hi, _root_.Array.getElem_mem hi, decide_eq_true viewAt.symm⟩
  unfold firstIndex at semantic
  rw [find] at semantic
  cases o with
  | none => cases semantic
  | some id =>
    have index := Readback.present.inj semantic
    obtain ⟨inRange, hval, _⟩ := _root_.Array.findIdx?_eq_some_iff_getElem.mp find
    have tied :=
      Option.some.inj ((of_decide_eq_true hval).trans viewAt)
    refine ⟨id, got, fun nodup => index.trans (nodup.eq_of_getElem_eq ?_ ?_ ?_)⟩
    · simpa using inRange
    · simpa using hi
    · simpa using tied

private def ImageHashMap {K : Type} (R : storage.PageRecord (K × U32)) (H : core.hash.Hash K)
    (E : core.cmp.Eq K) (S : storage.StableHash K) (img : flat.Image) (entries table : Usize)
    (m : storage.Map K U32) : Prop :=
  ∃ n b slots, flat.Image.records img entries = .ok n ∧ snapshot.thaw.base R img n = .ok b ∧
    storage.packed.HashSlots.new img table = .ok slots ∧ storage.Map.from_mapped_hash H E S b slots = .ok m

private theorem loadedSectionCount {all : Slice U8} {d : Directory} {img : flat.Image} {sec n : Usize}
    (image : Loaded all d img) (one : 1 ≤ sec.val) (count : sec.val ≤ sectionCount)
    (read : flat.Image.records img sec = .ok n) :
    n.val = d.countOf sec.val := by
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := image
  obtain ⟨n', returned, value⟩ := spec_eq_ok (records_spec mapped all observed directory fromMapped sec one count)
  cases Result.ok_injective (returned.symm.trans read)
  exact value

private theorem hashMapOfImage (w64 : System.Platform.numBits = 64)
    {K A : Type} [DecidableEq K] [DecidableEq A]
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    (HQ : core.hash.Hash K) (EQ : core.cmp.Eq K) (SQ : storage.StableHash K)
    (B : core.borrow.Borrow K K) (R : storage.PageRecord (K × U32))
    (borrowEq : ∀ k, B.borrow k = .ok k)
    (eqLaw : ∀ x y, core.cmp.impls.PartialEqShared.eq EQ.partialEqInst x y = .ok (decide (x = y)))
    {img : flat.Image} {all : Slice U8} {d : Directory} {body sec : Usize}
    {m : storage.Map K U32}
    (image : Loaded all d img)
    (oneBody : 1 ≤ body.val) (withinBody : body.val ≤ sectionCount)
    (one : 1 ≤ sec.val) (within : sec.val ≤ sectionCount)
    (width : widths.getD (sec.val - 1) 0 = 8)
    (cap : (d.countOf sec.val).isPowerOfTwo)
    (shape : ImageHashMap R H E S img body sec m)
    (bodyFits : d.countOf body.val ≤ U32.max)
    (charges : ∀ s : Slice (K × U32), (∀ v ∈ s.val, ∃ i, R.decode img i = .ok v) →
       ∃ bytes, R.decoded_bytes s = .ok bytes)
    (unique : Bool) (keyOK : K → Prop) (view : K → Option A) (viewHash : A → Nat)
    (hashTotal : ∀ k, keyOK k → ∃ h, SQ.stable_hash k = .ok h)
    (hashSound : ∀ k x h, view k = some x → SQ.stable_hash k = .ok h → h.val = viewHash x)
    (injective : ∀ x y a, view x = some a → view y = some a → x = y)
    (values : _root_.Array A)
    (uniqueValues : unique = true → values.toList.Nodup)
    (wire : Nat → Option A)
    (decoded : decodeAll wire (d.countOf body.val) = some values)
    (decode : ∀ i : Usize, ∀ hi : i.val < values.size,
      ∃ (k : K) (id : U32), R.decode img i = .ok (k, id) ∧ id.val = i.val ∧ keyOK k ∧
        view k = some (values[i.val]'hi))
    (table : BaseHashTableOK (bytesOf all) d sec.val values viewHash)
    (wireFirst : ∀ k, hashLookup (bytesOf all) d sec.val wire (d.countOf body.val) (viewHash k)
      (fun a => decide (a = k)) = firstIndex values (fun a => decide (a = k))) :
    FlatMapOK R (storage.Map.get H E S HQ EQ SQ B R) m unique keyOK ∧
    (∀ k, keyOK k → ∃ o, storage.Map.get H E S HQ EQ SQ B R m k = .ok o ∧
      (match o with | none => .absent | some n => .present n.val) =
        firstIndex values (fun x => decide (some x = view k))) := by
  obtain ⟨n, base, slots, count, hbase, hslots, mapped⟩ := shape
  have nVal := loadedSectionCount image oneBody withinBody count
  have len := (decodeAll_get decoded).1.trans nVal.symm
  have endFits (i : Usize) (hi : i.val < n.val) : i.val / 64 * 64 + 64 ≤ Usize.max := by
    have low := Nat.div_mul_le_self i.val 64
    rw [usize_max_64 w64]
    rw [Leap.Image.u32max_eq] at bodyFits
    omega
  have wireRows (i : Nat) (hi : i < n.val) :
      pageGet wire n.val i = some (values[i]'(len.symm ▸ hi)) := by
    rw [pageGet_of_all hi, (decodeAll_get decoded).2 i (nVal ▸ hi),
      _root_.Array.getElem?_eq_getElem (len.symm ▸ hi)]
    intro j hj
    rw [(decodeAll_get decoded).2 j (nVal ▸ hj), _root_.Array.getElem?_eq_getElem (len.symm ▸ hj)]
    rfl
  exact loadedHashMapOK w64 H E S HQ EQ SQ B R borrowEq eqLaw mapped image one within width
    hslots cap hbase endFits charges unique keyOK view viewHash hashTotal hashSound injective values
    len uniqueValues (fun i hi => decode i (len.symm ▸ hi)) table wire wireRows
    (by simpa only [nVal] using wireFirst)

/-! ### Page-backed arena reads -/

private theorem loadedArenaReads {T : Type} [ArenaRecord T] {a source : verified_arena.Arena T}
    {image : flat.Image} {n : Usize} {b : storage.Base T}
    (sourceWf : FlatBaseOK ArenaRecord.record source.base)
    (len : n.val = arenaLen source)
    (decode : ∀ i : Usize, i.val < n.val →
      ∃ v, ArenaRecord.record.decode image i = .ok v ∧ arenaCell source i.val = some v)
    (pageEnd : ∀ i : Usize, i.val < n.val → (i.val / 64) * 64 + 64 ≤ Usize.max)
    (pageBytes : ∀ s : Slice T, (∀ v ∈ s.val, ∃ i, ArenaRecord.record.decode image i = .ok v) →
      ∃ bytes, ArenaRecord.record.decoded_bytes s = .ok bytes)
    (base : snapshot.thaw.base ArenaRecord.record image n = .ok b)
    (arena : verified_arena.Arena.from_base b = .ok a) :
    FlatBaseOK ArenaRecord.record a.base ∧ arenaLen a = arenaLen source ∧
      ∀ i, arenaCell a i = arenaCell source i := by
  have mapped := FlatBaseOK.thaw_base base (fun i hi => by
    obtain ⟨v, hd, _⟩ := decode i hi
    exact ⟨v, hd⟩) pageEnd pageBytes
  have makeBase := base
  unfold snapshot.thaw.base at makeBase
  obtain ⟨page, created, makeBase⟩ := bind_eq_ok makeBase
  unfold storage.Base.from_packed at makeBase
  have shape := (Result.ok_injective makeBase).symm
  have imageEq : page.cache.image = image := by
    unfold storage.page_cache.Pages.new at created
    obtain ⟨cache, built, created⟩ := bind_eq_ok created
    simp only [lift, alloc.sync.Arc.new, Std.bind_ok] at created
    cases Result.ok_injective created
    unfold storage.page_cache.Cache.new at built
    iterate 8 obtain ⟨_, _, built⟩ := bind_eq_ok built
    cases Result.ok_injective built
    rfl
  refine ⟨by rw [arenaFromBase arena]; exact mapped,
    arenaFromBaseReads mapped sourceWf (by simpa only [shape] using len) ?_ arena⟩
  intro i hi
  have hi' : i.val < n.val := by simpa only [shape] using hi
  obtain ⟨v, decoded, original⟩ := decode i hi'
  have flat : b.flat = some {
    prefix_len := n
    chunks := alloc.vec.Vec.new (storage.Chunk T)
    sealed_len := n
    tail := alloc.vec.Vec.new T
    pages := some page
  } := by rw [shape]
  obtain ⟨v', decoded', found⟩ := mapped.get_prefix flat rfl (by exact hi')
  rw [imageEq, decoded] at decoded'
  cases Result.ok_injective decoded'
  exact ⟨v, found, original⟩

private theorem loadedArenaWF {T : Type} [ArenaRecord T] {a source : verified_arena.Arena T}
    (valid : FlatBaseOK ArenaRecord.record a.base) (old : ArenaWF source)
    (len : arenaLen a = arenaLen source) (reads : ∀ i, arenaCell a i = arenaCell source i) :
    ArenaWF a :=
  ⟨fun i hi => by rw [reads]; exact old.cells i (by rwa [← len]),
    fun i hi => by rw [reads]; exact old.past i (by rwa [← len]), valid,
    by rw [len]; exact old.bounded⟩

private def PageCharges {T : Type} (R : storage.PageRecord T) (img : flat.Image) : Prop :=
  ∀ s : Slice T, (∀ x ∈ s.val, ∃ i, R.decode img i = .ok x) →
    ∃ b, R.decoded_bytes s = .ok b

private def ImageArena {T : Type} (R : storage.PageRecord T)
    (img : flat.Image) (sec : Usize) (a : verified_arena.Arena T) : Prop :=
  ∃ n b, flat.Image.records img sec = .ok n ∧
    snapshot.thaw.base R img n = .ok b ∧ verified_arena.Arena.from_base b = .ok a

private theorem certifiedArenaReads (w64 : System.Platform.numBits = 64)
    {T : Type} [ArenaRecord T] {a source : verified_arena.Arena T}
    {all : Slice U8} {d : Directory} {img : flat.Image} {sec : Usize}
    (image : Loaded all d img) (one : 1 ≤ sec.val) (count : sec.val ≤ sectionCount)
    (shape : ImageArena ArenaRecord.record img sec a)
    (old : ArenaWF source)
    (size : d.countOf sec.val = arenaLen source)
    (recordBound : d.countOf sec.val ≤ U32.max)
    (decode : ∀ i : Usize, i.val < d.countOf sec.val →
      ∃ v, ArenaRecord.record.decode img i = .ok v ∧ arenaCell source i.val = some v)
    (charges : PageCharges (ArenaRecord.record (α := T)) img) :
    ArenaReads source a := by
  obtain ⟨n, b, countCall, base, arena⟩ := shape
  have countValue := loadedSectionCount image one count countCall
  have pageEnd (i : Usize) (hi : i.val < n.val) : (i.val / 64) * 64 + 64 ≤ Usize.max := by
    have low := Nat.div_mul_le_self i.val 64
    rw [usize_max_64 w64]
    simp only [U32.max_eq, UScalarTy.numBits] at recordBound
    omega
  obtain ⟨physical, len, cells⟩ :=
    loadedArenaReads old.base (countValue.trans size)
      (fun i hi => decode i (by rwa [← countValue])) pageEnd charges base arena
  exact ⟨fun old => loadedArenaWF physical old len cells, funext cells, len⟩

private theorem loadedPackedArena (w64 : System.Platform.numBits = 64)
    {s : parse.Input} {all : Slice U8} {d : Directory} {img : flat.Image} {boot : List UInt8}
    {fmt : ImageFormat} {v : ImageProjection} {packed : verified_arena.Arena scope_backend.PackedNode}
    (image : Loaded all d img) (directory : loadDirectory fmt (bytesOf all) = .ok d)
    (accepted : decodeProjection fmt (bytesOf all) = some v)
    (sections : WriterSectionsAgree s (bytesOf all) d boot) (source : TermStoreWF s.t.scope)
    (loaded : ImageArena scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord img flat.PACKED_NODES packed) :
    ArenaReads s.t.scope.packed packed := by
  have sec : Kernel.flat.PACKED_NODES.val = PACKED_NODES := by simp [Kernel.flat.PACKED_NODES, PACKED_NODES]
  apply certifiedArenaReads w64 image (by rw [sec]; decide) (by rw [sec]; decide) loaded
    source.packed (by rw [sec, sections.countPacked])
    (by rw [sec, sections.countPacked]; exact source.packedBound)
  · intro i hi
    rw [sec] at hi
    have inside : i.val < arenaLen s.t.scope.packed := by rwa [sections.countPacked] at hi
    obtain ⟨p, read⟩ := source.packed.cells i.val inside
    obtain ⟨raw, words⟩ := packedRawWriter p
    have record := sections.packed i.val inside p raw read words
    have valid := projectionPacked directory accepted hi
    exact ⟨p, loadedPackedRecord w64 image i words record valid, read⟩
  · intro ws _
    exact decoded_bytes_total _ ws (fun _ _ => ⟨_, rfl⟩)

private theorem loadedExtraRecord (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img)
    (i : Usize) (x : Array U32 2#usize)
    (read : record (bytesOf all) d EXTRA 2 i.val = some (wordsN x.val)) :
    ArrayU322.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x := by
  have sec : Kernel.flat.EXTRA.val = EXTRA := by simp [Kernel.flat.EXTRA, EXTRA]
  obtain ⟨sc, call, contents⟩ :=
    loadedRawRecord w64 h (sec := Kernel.flat.EXTRA) (width := 2#usize) (i := i)
      (by rw [sec]; decide) (by rw [sec]; decide) (by rw [sec]; decide) (by rwa [sec])
  have len : x.val.length = 2 := x.property
  obtain ⟨a, b, elems⟩ := List.length_eq_two.mp len
  change snapshot.decode.decode_extra img i = .ok x
  unfold snapshot.decode.decode_extra
  have i0 : (0#usize : Usize).val = 0 := rfl
  have i1 : (1#usize : Usize).val = 1 := rfl
  simp only [call, Std.bind_ok, index_usize_eq, contents, elems, i0, i1,
    List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
  apply congrArg Result.ok
  exact Aeneas.Std.Array.ext _ _ elems.symm

private theorem loadedLevelArgRecord {all : Slice U8} {d : Directory} {img : flat.Image}
    (h : Loaded all d img) (i : Usize) (iBound : i.val < d.countOf LEVEL_ARGS) {x : U32}
    (read : u32At (bytesOf all) d LEVEL_ARGS i.val = some x.val) :
    U32.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x := by
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := h
  have sec : Kernel.flat.LEVEL_ARGS.val = LEVEL_ARGS := by simp [Kernel.flat.LEVEL_ARGS, LEVEL_ARGS]
  obtain ⟨ws, call, len, word⟩ := spec_eq_ok (u32s_spec mapped all observed directory fromMapped
    Kernel.flat.LEVEL_ARGS (by rw [sec]; decide) (by rw [sec]; decide)
    (section_aligned d _ (by rw [sec]; decide)))
  have width : widths.getD (LEVEL_ARGS - 1) 0 = 4 := by decide
  have len' : ws.val.length = d.countOf LEVEL_ARGS := by
    rw [sec] at len
    have size : d.hi LEVEL_ARGS - d.lo LEVEL_ARGS = d.countOf LEVEL_ARGS * 4 := by
      unfold Directory.lo Directory.hi Directory.rangeOf
      dsimp only
      rw [Nat.add_sub_cancel_left, width]
    rw [size] at len
    omega
  have hi : i.val < ws.val.length := by rwa [len']
  have same := word i.val hi
  rw [sec, read, getElem!_pos ws.val i.val hi] at same
  have sameWord := UScalar.eq_of_val_eq (Option.some.inj same)
  change snapshot.decode.decode_level_arg img i = .ok x
  unfold snapshot.decode.decode_level_arg
  simp only [call, Std.bind_ok, index_usize_eq, hi, ↓reduceDIte, ← sameWord]

private theorem loadedWideMaskRecord {all : Slice U8} {d : Directory} {img : flat.Image}
    (h : Loaded all d img) (i : Usize) (iBound : i.val < d.countOf WIDE_MASKS) {x : U64}
    (read : u64At (bytesOf all) d WIDE_MASKS i.val = some x.val) :
    U64.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x := by
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := h
  have sec : Kernel.flat.WIDE_MASKS.val = WIDE_MASKS := by simp [Kernel.flat.WIDE_MASKS, WIDE_MASKS]
  have width : widths.getD (WIDE_MASKS - 1) 0 = 8 := by decide
  have size : d.hi WIDE_MASKS - d.lo WIDE_MASKS = d.countOf WIDE_MASKS * 8 := by
    unfold Directory.lo Directory.hi Directory.rangeOf
    dsimp only
    rw [Nat.add_sub_cancel_left, width]
  obtain ⟨ws, call, len, word⟩ := spec_eq_ok (u64s_spec mapped all observed directory fromMapped
    Kernel.flat.WIDE_MASKS (by rw [sec]; decide) (by rw [sec]; decide)
    (by rw [sec, size]; omega))
  have hi : i.val < ws.val.length := by rw [len, sec, size]; omega
  have same := word i.val hi
  rw [sec, read, getElem!_pos ws.val i.val hi] at same
  have sameWord := UScalar.eq_of_val_eq (Option.some.inj same)
  change snapshot.decode.decode_wide_mask img i = .ok x
  unfold snapshot.decode.decode_wide_mask
  simp only [call, Std.bind_ok, index_usize_eq, hi, ↓reduceDIte, ← sameWord]

private theorem loadedPoolTriple (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img)
    {sec i : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ sectionCount)
    (aligned : widths.getD (sec.val - 1) 0 % 4 = 0)
    {xs : List Nat} (rec : record (bytesOf all) d sec.val 3 i.val = some xs) :
    ∃ (r : Slice U32) (lo hi len : U32),
      snapshot.decode.record img sec 3#usize i = .ok r ∧ r.val = [lo, hi, len] ∧
      xs = [lo.val, hi.val, len.val] := by
  obtain ⟨r, returned, values⟩ :=
    (record_matches w64 h sec h1 h20 (section_aligned d _ aligned) 3#usize i).2 xs rec
  have count : r.val.length = 3 := by
    have lengthEq : (r.val.map (·.val)).length = xs.length := congrArg List.length values
    rw [List.length_map] at lengthEq
    exact lengthEq.trans (record_length rec)
  have lengthThree {T : Type} (l : List T) (len : l.length = 3) : ∃ a b c, l = [a, b, c] := by
    cases l with
    | nil => cases len
    | cons a tl =>
      have two : tl.length = 2 := by simp at len; omega
      obtain ⟨b, c, rfl⟩ := List.length_eq_two.mp two
      exact ⟨a, b, c, rfl⟩
  obtain ⟨lo, hi, len, elems⟩ := lengthThree r.val count
  rw [elems] at values
  exact ⟨r, lo, hi, len, returned, elems, values.symm⟩

private theorem poolTripleReads {r : Slice U32} {lo hi len : U32} (elems : r.val = [lo, hi, len]) :
    Slice.index_usize r 0#usize = .ok lo ∧
      Slice.index_usize r 1#usize = .ok hi ∧
      Slice.index_usize r 2#usize = .ok len := by
  have z : (0#usize : Usize).val = 0 := rfl
  have o : (1#usize : Usize).val = 1 := rfl
  have t : (2#usize : Usize).val = 2 := rfl
  simp only [index_usize_eq, elems, z, o, t, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, and_self]

private theorem loadedLevelRecord (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img)
    (i : Usize) (x : level_ast.Univ) (read : decodeLevel (bytesOf all) d i.val = some (levelView x)) :
    level_ast.Univ.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x := by
  unfold decodeLevel at read
  obtain ⟨xs, rec, read⟩ := Option.bind_eq_some_iff.mp read
  have idVal : Kernel.flat.LEVELS.val = LEVELS := by simp [Kernel.flat.LEVELS, LEVELS]
  obtain ⟨r, tag, l, u, recRead, elems, rfl⟩ :=
    loadedPoolTriple w64 h (sec := Kernel.flat.LEVELS) (i := i)
      (by rw [idVal]; decide) (by rw [idVal]; decide) (by rw [idVal]; decide) (by rwa [idVal])
  obtain ⟨tagRead, leftRead, rightRead⟩ := poolTripleReads elems
  change snapshot.decode.decode_level img i = .ok x
  unfold snapshot.decode.decode_level
  simp only [recRead, Std.bind_ok, tagRead]
  simp only [idx, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some] at read
  split at read
  · rename_i htag
    have eq : tag = 0#u32 := UScalar.eq_of_val_eq htag
    have same : x = .Zero := by cases x <;> simp [levelView] at read ⊢
    subst x
    subst tag
    rfl
  · rename_i htag
    have eq : tag = 1#u32 := UScalar.eq_of_val_eq htag
    change (some (.param l.val) : Option (Leap.SessionTheory.LevelView Nat)) = some (levelView x) at read
    have same : x = .Param l := by
      cases x <;> simp [levelView] at read
      rename_i p
      exact congrArg level_ast.Univ.Param (UScalar.eq_of_val_eq read.symm)
    subst x
    subst tag
    first | rfl | (change (r.index_usize 1#usize >>= _) = _; rw [leftRead, bind_tc_ok])
  · rename_i htag
    have eq : tag = 2#u32 := UScalar.eq_of_val_eq htag
    change (some (.succ l.val) : Option (Leap.SessionTheory.LevelView Nat)) = some (levelView x) at read
    have same : x = .Succ l := by
      cases x <;> simp [levelView] at read
      rename_i p
      exact congrArg level_ast.Univ.Succ (UScalar.eq_of_val_eq read.symm)
    subst x
    subst tag
    first | rfl | (change (r.index_usize 1#usize >>= _) = _; rw [leftRead, bind_tc_ok])
  · rename_i htag
    have eq : tag = 3#u32 := UScalar.eq_of_val_eq htag
    change (some (.max l.val u.val) : Option (Leap.SessionTheory.LevelView Nat)) = some (levelView x) at read
    have same : x = .Max l u := by
      cases x <;> simp [levelView] at read
      obtain ⟨r, s⟩ := read
      rw [UScalar.eq_of_val_eq r.symm, UScalar.eq_of_val_eq s.symm]
    subst x
    subst tag
    change (r.index_usize 1#usize >>= _) = _
    rw [leftRead, bind_tc_ok, rightRead]
    simp only [Std.bind_ok, bind_tc_ok]
  · rename_i htag
    have eq : tag = 4#u32 := UScalar.eq_of_val_eq htag
    change (some (.imax l.val u.val) : Option (Leap.SessionTheory.LevelView Nat)) = some (levelView x) at read
    have same : x = .IMax l u := by
      cases x <;> simp [levelView] at read
      obtain ⟨r, s⟩ := read
      rw [UScalar.eq_of_val_eq r.symm, UScalar.eq_of_val_eq s.symm]
    subst x
    subst tag
    change (r.index_usize 1#usize >>= _) = _
    rw [leftRead, bind_tc_ok, rightRead]
    simp only [Std.bind_ok, bind_tc_ok]
  · cases read

private theorem writerDecodedAt {T V : Type} [ArenaRecord T]
    {a : verified_arena.Arena T} {v : _root_.Array V} {view : T → Option V} {decode : Nat → Option V}
    {n : Nat}
    (written : (arenaList a).map (fun c => c.bind view) = v.toList.map some)
    (image : decodeAll decode n = some v) (count : n = arenaLen a)
    {i : Nat} {raw : T} (inside : i < arenaLen a) (cell : arenaCell a i = some raw) :
    decode i = view raw := by
  have observed := congrArg (fun (l : List (Option V)) => l[i]?) written
  simp only [arenaList, List.getElem?_map, List.getElem?_range inside, Option.map_some, cell,
    Option.bind_some, _root_.Array.getElem?_toList] at observed
  have decoded := (decodeAll_get image).2 i (count.symm ▸ inside)
  rw [← decoded] at observed
  cases value : decode i with
  | none => rw [value] at observed; cases observed
  | some x => rw [value] at observed; exact Option.some.inj observed |>.symm

private theorem certifiedLevels {s : parse.Input} {all : Slice U8} {img : flat.Image}
    {d : Directory} {baseFmt : ImageFormat} {baseV : ImageProjection} {boot : List UInt8}
    (w64 : System.Platform.numBits = 64)
    (loaded : Loaded all d img) (directory : loadDirectory baseFmt (bytesOf all) = .ok d)
    (projection : decodeProjection baseFmt (bytesOf all) = some baseV)
    (rows : WriterRowsWith s baseV.rows.registry baseV.rows)
    (sections : WriterSectionsAgree s (bytesOf all) d boot)
    (wf : Leap.Refinement.Terms.ArenaWF s.t.u.levels) (i : Usize)
    (inside : i.val < d.countOf LEVELS) :
    ∃ x, level_ast.Univ.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x ∧
      arenaCell s.t.u.levels i.val = some x := by
  obtain ⟨d', dir', _, _, levels⟩ := decodeProjection_rows projection
  cases Except.ok.inj (dir'.symm.trans directory)
  rw [sections.countLevels] at inside
  obtain ⟨x, read⟩ := wf.cells i.val inside
  have decoded : decodeLevel (bytesOf all) d i.val = some (levelView x) :=
    writerDecodedAt (view := fun x => some (levelView x))
      (by
        change _ = List.map some baseV.rows.levels.toList
        rw [← rows.levels]
        apply List.map_congr_left
        intro o _
        cases o <;> rfl) levels sections.countLevels inside read
  exact ⟨x, loadedLevelRecord w64 loaded i x decoded, read⟩

private theorem foldLEBytes (l : List U8) :
    l.foldr (fun b n => b.val + 256 * n) 0 = natOfBytesLE (l.map (fun b => UInt8.ofNat b.val)) := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    have bfit : b.val < 256 := b.hBounds
    simp only [List.foldr_cons, List.map_cons, natOfBytesLE, ih, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt bfit]

private theorem readNatBytes (bs : Slice U8) (x : num_bigint.biguint.BigUint)
    (value : natOfBytesLE (bs.val.map fun b => UInt8.ofNat b.val) = x.val) :
    num_bigint.biguint.BigUint.from_bytes_le bs = .ok x := by
  have v : (⟨bs.val.foldr (fun b n => b.val + 256 * n) 0⟩ : num_bigint.biguint.BigUint) = x := by
    apply num_bigint.biguint.BigUint.ext
    dsimp only
    rw [foldLEBytes]
    exact value
  unfold num_bigint.biguint.BigUint.from_bytes_le
  exact congrArg Result.ok v

private theorem loadedNatMatches (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img) (i : Usize) :
    Matches (snapshot.decode.decode_nat img i) (decodeNat (bytesOf all) d i.val)
      (fun x n => x.val = n) := by
  have sec : Kernel.flat.NATS.val = NATS := by simp [Kernel.flat.NATS, NATS]
  unfold snapshot.decode.decode_nat decodeNat
  have recordAgreement := record_matches w64 h Kernel.flat.NATS (by rw [sec]; decide) (by rw [sec]; decide)
    (section_aligned d _ (by rw [sec]; decide)) 3#usize i
  rw [sec] at recordAgreement
  apply recordAgreement.bind
  intro r xs _ shape
  apply (index_matches r xs shape 0#usize).bind
  intro lo _ _ rfl
  apply (index_matches r xs shape 1#usize).bind
  intro hi _ _ rfl
  apply (index_matches r xs shape 2#usize).bind
  intro len _ _ rfl
  apply (bytes_matches w64 h lo hi len).bind
  intro bs payload _ bytes
  let val : num_bigint.biguint.BigUint := ⟨natOfBytesLE payload⟩
  have call := readNatBytes bs val (congrArg natOfBytesLE bytes)
  rw [call, Std.bind_ok, alloc.sync.Arc.new]
  exact Matches.pure rfl

private theorem loadedStrMatches (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img) (i : Usize) :
    Matches (snapshot.decode.decode_str img i) (decodeStr (bytesOf all) d i.val) Eq := by
  have sec : Kernel.flat.STRS.val = STRS := by simp [Kernel.flat.STRS, STRS]
  unfold snapshot.decode.decode_str decodeStr
  have recordAgreement := record_matches w64 h Kernel.flat.STRS (by rw [sec]; decide) (by rw [sec]; decide)
    (section_aligned d _ (by rw [sec]; decide)) 3#usize i
  rw [sec] at recordAgreement
  apply recordAgreement.bind
  intro r xs _ shape
  apply (index_matches r xs shape 0#usize).bind
  intro lo _ _ rfl
  apply (index_matches r xs shape 1#usize).bind
  intro hi _ _ rfl
  apply (index_matches r xs shape 2#usize).bind
  intro len _ _ rfl
  apply (bytes_matches w64 h lo hi len).bind
  intro bs payload _ bytes
  have read := utf8_matches (γ := String) (δ := String) (S := Eq)
    (f := fun t => .ok (alloc.sync.Arc.new t)) (g := fun t => some t)
    bs (toStr "base literal UTF-8") (fun t => Matches.pure rfl)
  rw [bytes] at read
  refine Matches.congr_o ?_ read
  change utf8 payload = (utf8 payload).bind some
  cases utf8 payload <;> rfl

open Leap.SessionTheory
private def DecodesFrom {A B : Type} (r : Result A) (v : Option B) (rel : A → B → Prop) : Prop :=
  ∀ y, v = some y → ∃ x, r = .ok x ∧ rel x y

private theorem DecodesFrom.bind {A B C D : Type} {r : Result A} {v : Option B}
    {rel : A → B → Prop} {rel' : C → D → Prop} {f : A → Result C} {g : B → Option D}
    (h : DecodesFrom r v rel)
    (next : ∀ a b, rel a b → DecodesFrom (f a) (g b) rel') :
    DecodesFrom (do let a ← r; f a) (do let b ← v; g b) rel' := by
  intro d read
  obtain ⟨b, hb, hd⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨a, ha, related⟩ := h b hb
  obtain ⟨c, hc, returned⟩ := next a b related d hd
  exact ⟨c, by rw [ha, Std.bind_ok]; exact hc, returned⟩

private theorem DecodesFrom.pure {A B : Type} {r : A} {v : B} {rel : A → B → Prop}
    (h : rel r v) : DecodesFrom (.ok r) (some v) rel := by
  intro y read
  cases Option.some.inj read
  exact ⟨r, rfl, h⟩

private theorem displayOfBytes (bs : Slice U8) (msg : Str) :
    DecodesFrom (do
      let r ← core.str.converts.from_utf8 bs
      let s ← core.result.Result.expect core.str.error.Utf8Error.Insts.CoreFmtDebug r msg
      core.convert.IntoFrom.into alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str s)
      (utf8 (bs.val.map fun b => UInt8.ofNat b.val)) (fun s label => displayView s = some label) := by
  intro label bytes
  have raw : String.fromUTF8? ⟨(bs.val.map fun b => UInt8.ofNat b.val).toArray⟩ = some label := bytes
  have decode := utf8Error_of_fromUTF8 _ raw 0
  refine ⟨bs, ?_, ?_⟩
  · simp only [core.str.converts.from_utf8, decode, Std.bind_ok, core.result.Result.expect,
      core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from]
    erw [Std.bind_ok]
  · change String.fromUTF8? ⟨(bs.val.map fun b => b.val.toUInt8).toArray⟩ = some label
    exact raw

private theorem decodeDisplayFromWire (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img) (i : Usize) :
    DecodesFrom (snapshot.decode.decode_display img i) (decodeDisplay (bytesOf all) d i.val)
      (fun s label => displayView s = some label) := by
  have sec : Kernel.flat.NAMES.val = NAMES := by simp [Kernel.flat.NAMES, NAMES]
  unfold snapshot.decode.decode_display decodeDisplay
  have recordRead := record_matches w64 h Kernel.flat.NAMES (by rw [sec]; decide) (by rw [sec]; decide)
    (section_aligned d _ (by rw [sec]; decide)) 8#usize i
  rw [sec] at recordRead
  apply DecodesFrom.bind recordRead.2
  intro r xs shape
  apply DecodesFrom.bind (index_matches r xs shape 5#usize).2
  intro lo _ rfl
  apply DecodesFrom.bind (index_matches r xs shape 6#usize).2
  intro hi _ rfl
  apply DecodesFrom.bind (index_matches r xs shape 7#usize).2
  intro len _ rfl
  apply DecodesFrom.bind (bytes_matches w64 h lo hi len).2
  intro bs payload bytes
  rw [← bytes]
  exact displayOfBytes bs _

private theorem decodeKeyFromWire (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img) (i : Usize) :
    DecodesFrom (snapshot.decode.decode_name img i) (Leap.Image.decodeName (bytesOf all) d i.val)
      (fun k key => keyView k = some key) := by
  have sec : Kernel.flat.NAMES.val = NAMES := by simp [Kernel.flat.NAMES, NAMES]
  unfold snapshot.decode.decode_name Leap.Image.decodeName
  have recordRead := record_matches w64 h Kernel.flat.NAMES (by rw [sec]; decide) (by rw [sec]; decide)
    (section_aligned d _ (by rw [sec]; decide)) 8#usize i
  rw [sec] at recordRead
  apply DecodesFrom.bind recordRead.2
  intro r xs shape
  apply DecodesFrom.bind (index_matches r xs shape 0#usize).2
  intro tag _ rfl
  generalize htag : tag.val = value
  match value with
  | 0 =>
    have eq : tag = 0#u32 := UScalar.eq_of_val_eq htag
    subst tag
    exact DecodesFrom.pure rfl
  | 1 =>
    have eq : tag = 1#u32 := UScalar.eq_of_val_eq htag
    subst tag
    apply DecodesFrom.bind (index_matches r xs shape 1#usize).2
    intro p _ rfl
    apply DecodesFrom.bind (index_matches r xs shape 2#usize).2
    intro lo _ rfl
    apply DecodesFrom.bind (index_matches r xs shape 3#usize).2
    intro hi _ rfl
    apply DecodesFrom.bind (index_matches r xs shape 4#usize).2
    intro len _ rfl
    apply DecodesFrom.bind (bytes_matches w64 h lo hi len).2
    intro bs payload bytes
    rw [← bytes]
    intro key read
    obtain ⟨label, hl, eq⟩ := Option.bind_eq_some_iff.mp read
    change some (.str p.val label) = some key at eq
    cases Option.some.inj eq
    obtain ⟨s, run, agree⟩ := displayOfBytes bs (toStr "base name UTF-8") label hl
    obtain ⟨utf, hf, run⟩ := bind_eq_ok run
    obtain ⟨part, he, run⟩ := bind_eq_ok run
    refine ⟨.Str p s, ?_, ?_⟩
    · rw [hf, Std.bind_ok, he, Std.bind_ok, run, Std.bind_ok]
    · change (displayView s).map (Leap.SessionTheory.KeyView.str p.val ·) = _
      rw [agree]
      rfl
  | 2 =>
    have eq : tag = 2#u32 := UScalar.eq_of_val_eq htag
    subst tag
    apply DecodesFrom.bind (index_matches r xs shape 1#usize).2
    intro p _ rfl
    apply DecodesFrom.bind (index_matches r xs shape 2#usize).2
    intro lo _ rfl
    apply DecodesFrom.bind (index_matches r xs shape 3#usize).2
    intro hi _ rfl
    apply DecodesFrom.bind (index_matches r xs shape 4#usize).2
    intro len _ rfl
    apply DecodesFrom.bind (bytes_matches w64 h lo hi len).2
    intro bs payload bytes
    let x : num_bigint.biguint.BigUint := ⟨natOfBytesLE payload⟩
    rw [readNatBytes bs x (congrArg natOfBytesLE bytes), Std.bind_ok]
    exact DecodesFrom.pure rfl
  | _ + 3 =>
    intro _ impossible
    cases impossible

private theorem loadedDisplayRecord (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img)
    (i : Usize) (x : Str) (read : decodeDisplay (bytesOf all) d i.val = displayView x)
    (valid : (displayView x).isSome) :
    alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x := by
  obtain ⟨label, hl⟩ := Option.isSome_iff_exists.mp valid
  rw [hl] at read
  obtain ⟨v, run, agree⟩ := decodeDisplayFromWire w64 h i label read
  have displayInj (a b : Str) (h1 : displayView a = some label) (h2 : displayView b = some label) :
      a = b := by
    apply Layered.Sim.strToUTF8?_inj
    · simpa only [strToUTF8?, displayView, List.map_toArray] using h1
    · simpa only [strToUTF8?, displayView, List.map_toArray] using h2
  cases displayInj v x agree hl
  exact run

private theorem keyViewInj {x y : env.NameKey} {view : KeyView Nat}
    (hx : keyView x = some view) (hy : keyView y = some view) : x = y := by
  cases x <;> cases y <;> simp only [keyView, Option.some.injEq, Option.map_eq_some_iff] at hx hy
  case Root.Root => rfl
  case Root.Str =>
    obtain ⟨_, _, h⟩ := hy
    rw [← hx] at h
    cases h
  case Root.Num => rw [← hx] at hy; cases hy
  case Str.Root =>
    obtain ⟨_, _, h⟩ := hx
    rw [← hy] at h
    cases h
  case Str.Str p a q b =>
    obtain ⟨label, ha, rfl⟩ := hx
    obtain ⟨label', hb, eq⟩ := hy
    injection eq with parent textEq
    cases UScalar.eq_of_val_eq parent
    subst label'
    have hstr : a = b := by
      apply Layered.Sim.strToUTF8?_inj
      · simpa only [strToUTF8?, List.map_toArray] using ha
      · simpa only [strToUTF8?, List.map_toArray] using hb
    rw [hstr]
  case Str.Num =>
    obtain ⟨_, _, h⟩ := hx
    rw [← hy] at h
    cases h
  case Num.Root => rw [← hx] at hy; cases hy
  case Num.Str =>
    obtain ⟨_, _, h⟩ := hy
    rw [← hx] at h
    cases h
  case Num.Num =>
    rw [← hx] at hy
    injection hy with p n
    rw [UScalar.eq_of_val_eq p, num_bigint.biguint.BigUint.ext n]

private theorem loadedNameKeyRecord (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} (h : Loaded all d img)
    (i : Usize) (x : env.NameKey) (read : Leap.Image.decodeName (bytesOf all) d i.val = keyView x)
    (valid : (keyView x).isSome) :
    env.NameKey.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x := by
  obtain ⟨key, hk⟩ := Option.isSome_iff_exists.mp valid
  rw [hk] at read
  obtain ⟨v, run, agree⟩ := decodeKeyFromWire w64 h i key read
  cases keyViewInj agree hk
  exact run

private theorem loadedArcHeader
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize) :
    ∃ n, snapshot.pages.ARC_HEADER = .ok n := by
  rw [snapshot.pages.ARC_HEADER, hsizeUsize, Std.bind_ok]
  obtain ⟨n, spec, _⟩ := spec_eq_ok (UScalar.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))
  exact ⟨n, spec⟩

private theorem certifiedNames {s : parse.Input} {all : Slice U8} {img : flat.Image}
    {d : Directory} {fmt : ImageFormat} {v : ImageProjection} {boot : List UInt8}
    (w64 : System.Platform.numBits = 64)
    (loaded : Loaded all d img) (directory : loadDirectory fmt (bytesOf all) = .ok d)
    (projection : decodeProjection fmt (bytesOf all) = some v)
    (rows : WriterRowsWith s v.rows.registry v.rows)
    (sections : WriterSectionsAgree s (bytesOf all) d boot)
    (wf : PackedNameKeysOK s.env) (i : Usize)
    (inside : i.val < d.countOf NAMES) :
    (∃ disp, alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord.decode img i = .ok disp ∧
      arenaCell s.env.names i.val = some disp ∧ decodeDisplay (bytesOf all) d i.val = displayView disp) ∧
    (∃ key, env.NameKey.Insts.Leap_kernelStoragePageRecord.decode img i = .ok key ∧
      arenaCell s.env.name_keys i.val = some key ∧ Leap.Image.decodeName (bytesOf all) d i.val = keyView key) := by
  obtain ⟨d', dir', keyDec, dispDec, _⟩ := decodeProjection_rows projection
  cases Except.ok.inj (dir'.symm.trans directory)
  have sizeKeys : d.countOf NAMES = arenaLen s.env.name_keys := sections.countNames.trans wf.lenEq
  have insideDisp : i.val < arenaLen s.env.names := sections.countNames ▸ inside
  have insideKey : i.val < arenaLen s.env.name_keys := sizeKeys ▸ inside
  obtain ⟨disp, dc⟩ := wf.keys.tables.1.cells i.val insideDisp
  obtain ⟨key, kc⟩ := wf.keys.tables.2.1.cells i.val insideKey
  have dDec := writerDecodedAt rows.display dispDec sections.countNames insideDisp dc
  have kDec := writerDecodedAt rows.keys keyDec sizeKeys insideKey kc
  have validKey : (keyView key).isSome := by
    rw [← kDec]
    rw [(decodeAll_get keyDec).2 _ inside, _root_.Array.getElem?_eq_getElem
      (by rw [(decodeAll_get keyDec).1]; exact inside)]
    rfl
  have validDisp : (displayView disp).isSome := by
    rw [← dDec]
    rw [(decodeAll_get dispDec).2 _ inside, _root_.Array.getElem?_eq_getElem
      (by rw [(decodeAll_get dispDec).1]; exact inside)]
    rfl
  exact ⟨⟨disp, loadedDisplayRecord w64 loaded i disp dDec validDisp, dc, dDec⟩,
    ⟨key, loadedNameKeyRecord w64 loaded i key kDec validKey, kc, kDec⟩⟩

private theorem loadedDisplayFootprint
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize) (s : alloc.sync.Arc Str) :
    ∃ n, alloc.sync.ArcStr.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes s = .ok n := by
  obtain ⟨header, hh⟩ := loadedArcHeader hsizeUsize
  unfold alloc.sync.ArcStr.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok, core.str.Str.len, hh]
  exact ⟨_, rfl⟩

private theorem loadedKeyFootprint
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize)
    {img : flat.Image} {i : Usize} {k : env.NameKey}
    (h : env.NameKey.Insts.Leap_kernelStoragePageRecord.decode img i = .ok k) :
    ∃ n, env.NameKey.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes k = .ok n := by
  have fits := decode_name_fits (show snapshot.decode.decode_name img i = .ok k from h)
  cases k with
  | Root => exact ⟨_, rfl⟩
  | Str _ s => exact loadedDisplayFootprint hsizeUsize s
  | Num _ n =>
    obtain ⟨bits, hb⟩ := bits_total n fits
    obtain ⟨bytes, hs⟩ := div_ceil_total bits
    refine ⟨UScalar.cast .Usize bytes, ?_⟩
    change Std.bind (num_bigint.biguint.BigUint.bits n) (fun i =>
      Std.bind (core.num.U64.div_ceil i 8#u64) (fun x => .ok (UScalar.cast .Usize x))) = .ok _
    exact (congrArg (fun r => Std.bind r _) hb).trans
      ((Std.bind_ok _ _).trans ((congrArg (fun r => Std.bind r _) hs).trans (Std.bind_ok _ _)))

private theorem loadedNatCharges
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = .ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize) (img : flat.Image) :
    PageCharges alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord img := by
  intro s h
  apply decoded_bytes_total
  intro x mem
  obtain ⟨i, decoded⟩ := h x mem
  have fits := decode_elementFits .ArcBigUint decoded
  obtain ⟨n, sn⟩ := hsize num_bigint.biguint.BigUint
  obtain ⟨header, sh⟩ := loadedArcHeader hsizeUsize
  obtain ⟨bits, sb⟩ := bits_total (alloc.sync.Arc.deref x) fits
  obtain ⟨bytes, sbytes⟩ := div_ceil_total bits
  change ∃ n, alloc.sync.ArcBigUint.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = .ok n
  unfold alloc.sync.ArcBigUint.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  simp only [sn, sh, sb, sbytes, lift, Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem loadedStrCharges
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = .ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize) (img : flat.Image) :
    PageCharges alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord img := by
  intro s _
  apply decoded_bytes_total
  intro x _
  obtain ⟨n, sn⟩ := hsize String
  obtain ⟨header, sh⟩ := loadedArcHeader hsizeUsize
  change ∃ n, alloc.sync.ArcString.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = .ok n
  unfold alloc.sync.ArcString.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  simp only [sn, sh, lift, Std.bind_ok, alloc.string.String.capacity.eq_source,
    alloc.string.String.capacity.source]
  exact ⟨_, rfl⟩

private theorem loadedAuxiliaryArenas (w64 : System.Platform.numBits = 64)
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = .ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize)
    {s : parse.Input} {all : Slice U8} {d : Directory} {img : flat.Image} {boot : List UInt8}
    {extra : verified_arena.Arena (Array U32 2#usize)}
    {args : verified_arena.Arena U32} {masks : verified_arena.Arena U64}
    {nats : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {strs : verified_arena.Arena (alloc.sync.Arc String)}
    (image : Loaded all d img) (sections : WriterSectionsAgree s (bytesOf all) d boot)
    (source : TermStoreWF s.t.scope)
    (extraCall : ImageArena ArrayU322.Insts.Leap_kernelStoragePageRecord img flat.EXTRA extra)
    (argsCall : ImageArena U32.Insts.Leap_kernelStoragePageRecord img flat.LEVEL_ARGS args)
    (masksCall : ImageArena U64.Insts.Leap_kernelStoragePageRecord img flat.WIDE_MASKS masks)
    (natsCall : ImageArena alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord img flat.NATS nats)
    (strsCall : ImageArena alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord img flat.STRS strs) :
    ArenaReads s.t.scope.extra extra ∧ ArenaReads s.t.scope.level_args args ∧
      ArenaReads s.t.scope.wide_masks masks ∧ ArenaReads s.t.scope.nats nats ∧ ArenaReads s.t.scope.strs strs := by
  have extraID : Kernel.flat.EXTRA.val = EXTRA := by simp [Kernel.flat.EXTRA, EXTRA]
  have argsID : Kernel.flat.LEVEL_ARGS.val = LEVEL_ARGS := by simp [Kernel.flat.LEVEL_ARGS, LEVEL_ARGS]
  have masksID : Kernel.flat.WIDE_MASKS.val = WIDE_MASKS := by simp [Kernel.flat.WIDE_MASKS, WIDE_MASKS]
  have natsID : Kernel.flat.NATS.val = NATS := by simp [Kernel.flat.NATS, NATS]
  have strsID : Kernel.flat.STRS.val = STRS := by simp [Kernel.flat.STRS, STRS]
  have plainCharges {T : Type} (s : Slice T) :
      ∃ bytes, snapshot.pages.decoded_bytes ⟨snapshot.pages.Footprint.indirect_bytes.default⟩ s = .ok bytes :=
    decoded_bytes_total _ s (fun _ _ => ⟨_, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply certifiedArenaReads w64 image (by rw [extraID]; decide) (by rw [extraID]; decide) extraCall
      source.extra (by rw [extraID, sections.countExtra])
      (by rw [extraID, sections.countExtra]; exact source.extraLe.trans source.packedBound)
      ?_ (fun s _ => plainCharges s)
    intro i hi
    rw [extraID, sections.countExtra] at hi
    obtain ⟨x, read⟩ := source.extra.cells i.val hi
    exact ⟨x, loadedExtraRecord w64 image i x (sections.extra i.val hi x read), read⟩
  · apply certifiedArenaReads w64 image (by rw [argsID]; decide) (by rw [argsID]; decide) argsCall
      source.level_args (by rw [argsID, sections.countLevelArgs]) ?_ ?_ (fun s _ => plainCharges s)
    · rw [argsID, sections.countLevelArgs, U32.max_eq]
      have := source.levelArgsBound
      omega
    · intro i hi
      rw [argsID, sections.countLevelArgs] at hi
      obtain ⟨x, read⟩ := source.level_args.cells i.val hi
      exact ⟨x, loadedLevelArgRecord image i (by rwa [sections.countLevelArgs])
        (sections.levelArgs i.val hi x read), read⟩
  · apply certifiedArenaReads w64 image (by rw [masksID]; decide) (by rw [masksID]; decide) masksCall
      source.wide_masks (by rw [masksID, sections.countWideMasks]) ?_ ?_ (fun s _ => plainCharges s)
    · rw [masksID, sections.countWideMasks, U32.max_eq]
      have := source.wideMasksBound
      omega
    · intro i hi
      rw [masksID, sections.countWideMasks] at hi
      obtain ⟨x, read⟩ := source.wide_masks.cells i.val hi
      exact ⟨x, loadedWideMaskRecord image i (by rwa [sections.countWideMasks])
        (sections.wideMasks i.val hi x read), read⟩
  · apply certifiedArenaReads w64 image (by rw [natsID]; decide) (by rw [natsID]; decide) natsCall
      source.nats (by rw [natsID, sections.countNats])
      (by rw [natsID, sections.countNats]; exact source.natsLe.trans source.packedBound)
      ?_ (loadedNatCharges hsize hsizeUsize img)
    intro i hi
    rw [natsID, sections.countNats] at hi
    obtain ⟨x, read⟩ := source.nats.cells i.val hi
    obtain ⟨v, hv, value⟩ := (loadedNatMatches w64 image i).2 x.val (sections.nats i.val hi x read)
    cases num_bigint.biguint.BigUint.ext value
    exact ⟨x, hv, read⟩
  · apply certifiedArenaReads w64 image (by rw [strsID]; decide) (by rw [strsID]; decide) strsCall
      source.strs (by rw [strsID, sections.countStrs])
      (by rw [strsID, sections.countStrs]; exact source.strsLe.trans source.packedBound)
      ?_ (loadedStrCharges hsize hsizeUsize img)
    intro i hi
    rw [strsID, sections.countStrs] at hi
    obtain ⟨x, read⟩ := source.strs.cells i.val hi
    obtain ⟨v, hv, value⟩ := (loadedStrMatches w64 image i).2 x (sections.strs i.val hi x read)
    cases value
    exact ⟨x, hv, read⟩

/-! ### Level, name-key, and display maps -/

private theorem mixSliceReturns {T : Type} (word : T → U64)
    (loop : core.slice.iter.Iter T → U64 → Result U64)
    (step : ∀ it acc, loop it acc = (do
      let (o, next) ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => .ok acc
      | some x =>
        let i ← lift (word x)
        let h ← storage.mix acc i
        loop next h)) :
    ∀ it acc, ∃ h, loop it acc = .ok h := by
  intro it
  let size := it.slice.val.length - it.i
  have aux : ∀ n (it : core.slice.iter.Iter T) acc, it.slice.val.length - it.i = n →
      ∃ h, loop it acc = .ok h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro it acc count
      rw [step]
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i inside
        simp only [lift, Std.bind_ok, storage_mix_image_eq]
        exact ih (it.slice.val.length - (it.i + 1)) (by
          change it.i < it.slice.val.length at inside; omega) _ _ rfl
      · exact ⟨acc, Std.bind_ok _ _⟩
  exact fun acc => aux size it acc rfl

private theorem mixVecReturns : ∀ (it : alloc.vec.into_iter.IntoIter U32) acc,
    ∃ h, env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1 it acc = .ok h := by
  intro it acc
  let size := it.val.length
  have aux : ∀ n (it : alloc.vec.into_iter.IntoIter U32) acc, it.val.length = n →
      ∃ h, env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1 it acc = .ok h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro it acc count
      rw [env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1.eq_1]
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · exact ⟨acc, Std.bind_ok _ _⟩
      · rename_i x xs shape
        simp only [lift, Std.bind_ok, storage_mix_image_eq]
        exact ih xs.length (by simp only [shape, List.length_cons] at count; omega) _ _
          (congrArg List.length (alloc.vec.Vec.from_val _ _))
  exact aux size it acc rfl

private theorem displayHashReturns (s : Str) :
    ∃ hash, Str.Insts.Leap_kernelStorageStableHash.stable_hash s = .ok hash := by
  unfold Str.Insts.Leap_kernelStorageStableHash.stable_hash
  unfold core.str.Str.as_bytes
  erw [Std.bind_ok]
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  obtain ⟨acc, hc⟩ := mixSliceReturns (UScalar.cast .U64)
    Str.Insts.Leap_kernelStorageStableHash.stable_hash_loop
    (by
        intro it acc
        rw [Str.Insts.Leap_kernelStorageStableHash.stable_hash_loop.eq_1]
        congr 1
        funext read
        obtain ⟨obj, next⟩ := read
        cases obj <;> rfl)
    ⟨s, 0⟩ 0#u64
  rw [hc, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem levelHashReturns (u : level_ast.Univ) :
    ∃ hash, level_ast.Univ.Insts.Leap_kernelStorageStableHash.stable_hash u = .ok hash := by
  have words (s : Slice U32) : ∃ hash, storage.words_hash s = .ok hash := by
    unfold storage.words_hash
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
    obtain ⟨acc, hc⟩ := mixSliceReturns (UScalar.cast .U64) storage.words_hash_loop
      (by
        intro it acc
        rw [storage.words_hash_loop.eq_1]
        congr 1
        funext read
        obtain ⟨obj, next⟩ := read
        cases obj <;> rfl) ⟨s, 0⟩ 0#u64
    rw [hc, Std.bind_ok]
    simp only [lift, Std.bind_ok]
    exact ⟨_, rfl⟩
  cases u <;> simpa [level_ast.Univ.Insts.Leap_kernelStorageStableHash.stable_hash, term.level_record, lift,
    Std.bind_ok] using words _

private theorem nameHashReturns (k : env.NameKey) (bounded : NameKeyHashable k) :
    ∃ hash, env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash k = .ok hash := by
  cases k with
  | Root => exact ⟨0#u32, by simp [env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash]⟩
  | Str p s =>
    let init : U64 := ⟨(Leap.Image.mix ⟨(1#u64 : U64).bv⟩ ⟨(UScalar.cast .U64 p).bv⟩).toBitVec⟩
    obtain ⟨acc, hc⟩ := mixSliceReturns (UScalar.cast .U64)
      env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0
      (by
        intro it acc
        rw [env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0.eq_1]
        congr 1
        funext read
        obtain ⟨obj, next⟩ := read
        cases obj <;> rfl)
      ⟨s, 0⟩ init
    refine ⟨UScalar.cast .U32 (UScalar.wrapping_shr_IScalar acc 32#i32), ?_⟩
    unfold env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash
    simp only [lift, Std.bind_ok, storage_mix_image_eq, alloc.sync.Arc.deref]
    change (do let s3 ← core.str.Str.as_bytes s
               let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s3
               let h1 ← env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0 iter init
               Result.ok (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar h1 32#i32))) = .ok _
    change Std.bind (Result.ok (s : Slice U8)) (fun s3 =>
      Std.bind (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s3) (fun iter =>
        Std.bind (env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0 iter init)
          (fun h => .ok (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar h 32#i32))))) = .ok _
    rw [Std.bind_ok]
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok, hc]
  | Num p n =>
    let init : U64 := ⟨(Leap.Image.mix ⟨(2#u64 : U64).bv⟩ ⟨(UScalar.cast .U64 p).bv⟩).toBitVec⟩
    let words : alloc.vec.Vec U32 := alloc.vec.Vec.from _ bounded
    obtain ⟨acc, hc⟩ := mixVecReturns words init
    refine ⟨UScalar.cast .U32 (UScalar.wrapping_shr_IScalar acc 32#i32), ?_⟩
    unfold env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash
    simp only [lift, Std.bind_ok, storage_mix_image_eq]
    change (do let v ← num_bigint.biguint.BigUint.to_u32_digits n
               let it ← alloc.vec.IntoIteratorVec.into_iter v
               let h1 ← env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1 it init
               Result.ok (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar h1 32#i32))) = .ok _
    have hv : num_bigint.biguint.BigUint.to_u32_digits n = .ok words := by
      exact dite_eq_left bounded
    change Std.bind (num_bigint.biguint.BigUint.to_u32_digits n) (fun v =>
      Std.bind (Result.ok (v : alloc.vec.into_iter.IntoIter U32)) (fun it =>
        Std.bind (env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1 it init)
          (fun h => .ok (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar h 32#i32))))) = .ok _
    rw [hv, Std.bind_ok, Std.bind_ok, hc, Std.bind_ok]

open Classical in
private theorem loadedLevelEq : LawfulEq level_ast.Univ.Insts.CoreCmpEq := by
  intro x y
  cases x <;> cases y <;> simp [level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq,
    level_ast.Univ.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift, Std.bind_ok]
  all_goals split <;> simp_all

private theorem levelViewInj : Function.Injective levelView := by
  intro x y e
  cases x <;> cases y <;> simp only [levelView, reduceCtorEq] at e
  all_goals first
    | rfl
    | (injection e with a b; rw [UScalar.eq_of_val_eq a, UScalar.eq_of_val_eq b])
    | (injection e with a; rw [UScalar.eq_of_val_eq a])

private theorem levelMapOfImage (w64 : System.Platform.numBits = 64)
    {img : flat.Image} {all : Slice U8} {d : Directory} {fmt : ImageFormat}
    {v : ImageProjection} {boot : List UInt8} {src : parse.Input}
    {m : storage.Map level_ast.Univ U32}
    (image : Loaded all d img) (directory : loadDirectory fmt (bytesOf all) = .ok d)
    (projection : decodeProjection fmt (bytesOf all) = some v)
    (rows : WriterRowsWith src v.rows.registry v.rows)
    (sections : WriterSectionsAgree src (bytesOf all) d boot)
    (derived : DerivedAgree fmt (bytesOf all) v)
    (table : BaseHashTableOK (bytesOf all) d LEVEL_TABLE v.levels levelHash)
    (wf : ArenaWF src.t.u.levels)
    (shape : ImageHashMap PairUnivU32.Insts.Leap_kernelStoragePageRecord
      level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash img flat.LEVELS flat.LEVEL_TABLE m) :
    FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m false (fun _ => True) ∧
    ∀ u id, lookupLevelMap m u = .ok (some id) → arenaCell src.t.u.levels id.val = some u := by
  classical
  obtain ⟨d', hd', _, _, decoded⟩ := decodeProjection_rows projection
  cases Except.ok.inj (hd'.symm.trans directory)
  obtain ⟨dd, hd, _, _, _, lookup, _⟩ := derived.1
  cases Except.ok.inj (hd.symm.trans directory)
  obtain ⟨_, _, countOK, _, cap, _, _⟩ := loadDirectory_ok directory
  have capPower : (d.countOf LEVEL_TABLE).isPowerOfTwo := (of_decide_eq_true cap).2.1
  have count : d.countOf LEVELS ≤ U32.max := by
    rw [Leap.Image.u32max_eq]
    exact (of_decide_eq_true countOK).2.2.2.2.2.2.2.2.2.2.2.2
  have levelsSec : Kernel.flat.LEVELS.val = LEVELS := by simp [Kernel.flat.LEVELS, LEVELS]
  have tableSec : Kernel.flat.LEVEL_TABLE.val = LEVEL_TABLE := by simp [Kernel.flat.LEVEL_TABLE, LEVEL_TABLE]
  have charges (s : Slice (level_ast.Univ × U32)) :
      ∃ bytes, PairUnivU32.Insts.Leap_kernelStoragePageRecord.decoded_bytes s = .ok bytes :=
    Leap.Host.Transfer.decoded_bytes_total _ s (fun _ _ => ⟨_, rfl⟩)
  have read (i : Usize) (hi : i.val < v.levels.size) :
      ∃ (k : level_ast.Univ) (id : U32),
        PairUnivU32.Insts.Leap_kernelStoragePageRecord.decode img i = .ok (k, id) ∧
        id.val = i.val ∧ True ∧ some (levelView k) = some (v.levels[i.val]'hi) := by
    have inside : i.val < d.countOf LEVELS := (decodeAll_get decoded).1 ▸ hi
    obtain ⟨u, run, cell⟩ := certifiedLevels w64 image directory projection rows sections wf i inside
    let id := UScalar.cast .U32 i
    have val := Layered.Terms.cast_u32_val (show i.val ≤ U32.max from
      Nat.le_trans (Nat.le_of_lt inside) count)
    have rwv : decodeLevel (bytesOf all) d i.val = some (levelView u) := writerDecodedAt
      (view := fun x => some (levelView x)) (by
        change _ = List.map some v.rows.levels.toList
        rw [← rows.levels]
        apply List.map_congr_left
        intro o _
        cases o <;> rfl) decoded sections.countLevels (sections.countLevels ▸ inside) cell
    have dec : decodeLevel (bytesOf all) d i.val = some (v.levels[i.val]'hi) := by
      rw [(decodeAll_get decoded).2 i.val inside, _root_.Array.getElem?_eq_getElem hi]
    refine ⟨u, id, ?_, val, True.intro, rwv.symm.trans dec⟩
    change snapshot.decode.decode_level img i = .ok u at run
    simp only [PairUnivU32.Insts.Leap_kernelStoragePageRecord.decode,
      snapshot.decode.decode_level_entry, run, lift, Std.bind_ok]
    rfl
  obtain ⟨mapOK, first⟩ := hashMapOfImage w64 level_ast.Univ.Insts.CoreHashHash
    level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket level_ast.Univ) PairUnivU32.Insts.Leap_kernelStoragePageRecord
    (fun _ => rfl) loadedLevelEq image (by rw [levelsSec]; decide) (by rw [levelsSec]; decide)
    (by rw [tableSec]; decide) (by rw [tableSec]; decide) (by rw [tableSec]; decide)
    (by rwa [tableSec]) shape (by rwa [levelsSec]) (fun s _ => charges s) false (fun _ => True)
    (fun u => some (levelView u)) levelHash (fun u _ => levelHashReturns u)
    (fun _ _ _ a b => by cases Option.some.inj a; exact level_stable_hash_eq b)
    (fun _ _ _ a b => levelViewInj (Option.some.inj (a.trans b.symm)))
    v.levels (by simp) (decodeLevel (bytesOf all) d) (by rwa [levelsSec]) read
    (by rwa [tableSec]) (by simpa only [levelsSec, tableSec, lookupLevel] using lookup)
  refine ⟨mapOK, ?_⟩
  intro u id got
  obtain ⟨hi, key⟩ := loadedHashSound _ _ _ _ first (k := u) (id := id) trivial got
  have hi' : id.val < d.countOf LEVELS := (decodeAll_get decoded).1 ▸ hi
  let i := UScalar.cast .Usize id
  have idVal : i.val = id.val := u32_usize_cast_val w64 id
  obtain ⟨raw, _, cell⟩ := certifiedLevels w64 image directory projection rows sections wf i (by rwa [idVal])
  have decodedRaw : decodeLevel (bytesOf all) d id.val = some (levelView raw) := writerDecodedAt
    (view := fun x => some (levelView x)) (by
      change _ = List.map some v.rows.levels.toList
      rw [← rows.levels]
      apply List.map_congr_left
      intro o _
      cases o <;> rfl) decoded sections.countLevels (sections.countLevels ▸ hi')
      (by simpa only [idVal] using cell)
  have val := (decodeAll_get decoded).2 id.val hi'
  rw [_root_.Array.getElem?_eq_getElem hi] at val
  cases levelViewInj (Option.some.inj (decodedRaw.symm.trans (val.trans key.symm)))
  simpa only [idVal] using cell

private theorem digitsLengthOfBound (m : Nat) :
    ∀ n : Nat, n < 4294967296 ^ m → (num_bigint.biguint.BigUint.digits n).length ≤ m := by
  induction m with
  | zero =>
    intro n h
    have hz : n = 0 := by simp at h; omega
    simp [hz]
  | succ m ih =>
    intro n h
    by_cases hz : n = 0
    · simp [hz]
    rw [num_bigint.biguint.BigUint.digits, dif_neg hz, List.length_cons]
    apply Nat.succ_le_succ
    apply ih
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4294967296)]
    exact (pow_succ 4294967296 m) ▸ h

private theorem loadedKeyHashable (w64 : System.Platform.numBits = 64)
    {img : flat.Image} {i : Usize} {k : env.NameKey}
    (read : env.NameKey.Insts.Leap_kernelStoragePageRecord.decode img i = .ok k) :
    NameKeyHashable k := by
  have fits := decode_name_fits (show snapshot.decode.decode_name img i = .ok k from read)
  cases k with
  | Root => trivial
  | Str => trivial
  | Num p n =>
    change BitsFit n at fits
    change (num_bigint.biguint.BigUint.digits n.val).length ≤ Usize.max
    by_cases hz : n.val = 0
    · simp [hz]
    unfold BitsFit at fits
    rw [if_neg hz, U64.max_eq] at fits
    apply digitsLengthOfBound
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← pow_mul]
    apply (Nat.log2_lt hz).1
    rw [usize_max_64 w64]
    omega

private theorem loadedNameHashable {k : env.NameKey} {h : U32}
    (call : env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash k = .ok h) :
    NameKeyHashable k := by
  cases k with
  | Root => trivial
  | Str => trivial
  | Num p n =>
    unfold env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash at call
    simp only [lift, Std.bind_ok, storage_mix_image_eq] at call
    obtain ⟨words, digits, _⟩ := bind_eq_ok call
    change (num_bigint.biguint.BigUint.digits n.val).length ≤ Usize.max
    rw [← (num_bigint.biguint.BigUint.to_u32_digits_value n words digits).1]
    exact words.property

private theorem loadedPositiveHash {K : Type} {H HQ : core.hash.Hash K} {E EQ : core.cmp.Eq K}
    {S SQ : storage.StableHash K} {B : core.borrow.Borrow K K} {R : storage.PageRecord (K × U32)}
    {m : storage.Map K U32} {base : storage.Base (K × U32)} {slots : storage.packed.HashSlots}
    (mapped : storage.Map.from_mapped_hash H E S base slots = .ok m) {k : K} {id : U32}
    (read : storage.Map.get H E S HQ EQ SQ B R m k = .ok (some id)) :
    ∃ h, SQ.stable_hash k = .ok h := by
  unfold storage.Map.from_mapped_hash storage.Map.from_lookup at mapped
  simp only [storage.Base.impl.len, lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at mapped
  rw [← Result.ok_injective mapped] at read
  unfold storage.Map.get at read
  simp only [std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty,
    KernelModel.FiniteMap.search, Std.bind_ok, Option.map_none, core.option.Option.is_none,
    std.collections.hash.set.HashSet.contains, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_some] at read
  unfold storage.Map.get_base at read
  simp only [core.option.Option.as_ref, Std.bind_ok, lift, alloc.sync.Arc.deref] at read
  obtain ⟨_, _, read⟩ := bind_eq_ok read
  obtain ⟨h, hash, _⟩ := bind_eq_ok read
  exact ⟨h, hash⟩

private theorem loadedNameMapOfImage (w64 : System.Platform.numBits = 64)
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize)
    {img : flat.Image} {all : Slice U8} {d : Directory} {fmt : ImageFormat}
    {v : ImageProjection} {boot : List UInt8} {src : parse.Input}
    {m : storage.Map env.NameKey U32}
    (image : Loaded all d img) (directory : loadDirectory fmt (bytesOf all) = .ok d)
    (projection : decodeProjection fmt (bytesOf all) = some v)
    (rows : WriterRowsWith src v.rows.registry v.rows)
    (sections : WriterSectionsAgree src (bytesOf all) d boot)
    (derived : DerivedAgree fmt (bytesOf all) v)
    (table : BaseHashTableOK (bytesOf all) d NAME_TABLE v.keys keyHash)
    (wf : PackedNameKeysOK src.env)
    (shape : ImageHashMap PairNameKeyU32.Insts.Leap_kernelStoragePageRecord
      env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash img flat.NAMES flat.NAME_TABLE m) :
    FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap m true NameKeyHashable ∧
    (∀ k id, lookupNameKeyMap m k = .ok (some id) → arenaCell src.env.name_keys id.val = some k) ∧
    ∀ i k, arenaCell src.env.name_keys i = some k →
      ∃ id : U32, id.val = i ∧ lookupNameKeyMap m k = .ok (some id) := by
  classical
  obtain ⟨d', hd', decoded, _, _⟩ := decodeProjection_rows projection
  cases Except.ok.inj (hd'.symm.trans directory)
  obtain ⟨dd, hd, nodup, lookup, _⟩ := derived.1
  cases Except.ok.inj (hd.symm.trans directory)
  obtain ⟨_, _, countOK, _, _, cap, _⟩ := loadDirectory_ok directory
  have capPower := (of_decide_eq_true cap).2.1
  have count : d.countOf NAMES ≤ U32.max := by
    rw [Leap.Image.u32max_eq]
    exact (of_decide_eq_true countOK).2.2.2.2.2.2.2.2.2.2.2.1
  have namesSec : Kernel.flat.NAMES.val = NAMES := by simp [Kernel.flat.NAMES, NAMES]
  have tableSec : Kernel.flat.NAME_TABLE.val = NAME_TABLE := by simp [Kernel.flat.NAME_TABLE, NAME_TABLE]
  have keyCount := sections.countNames.trans wf.lenEq
  have readCell (i : Usize) (hi : i.val < v.keys.size) :
      ∃ k, env.NameKey.Insts.Leap_kernelStoragePageRecord.decode img i = .ok k ∧
        arenaCell src.env.name_keys i.val = some k ∧ keyView k = some (v.keys[i.val]'hi) := by
    have inside : i.val < d.countOf NAMES := (decodeAll_get decoded).1 ▸ hi
    obtain ⟨_, k, read, cell, view⟩ :=
      certifiedNames w64 image directory projection rows sections wf i inside
    rw [(decodeAll_get decoded).2 i.val inside, _root_.Array.getElem?_eq_getElem hi] at view
    exact ⟨k, read, cell, view.symm⟩
  have read (i : Usize) (hi : i.val < v.keys.size) :
      ∃ (k : env.NameKey) (id : U32),
        PairNameKeyU32.Insts.Leap_kernelStoragePageRecord.decode img i = .ok (k, id) ∧
        id.val = i.val ∧ NameKeyHashable k ∧ keyView k = some (v.keys[i.val]'hi) := by
    obtain ⟨k, run, _, view⟩ := readCell i hi
    have inside : i.val < d.countOf NAMES := (decodeAll_get decoded).1 ▸ hi
    refine ⟨k, UScalar.cast .U32 i, ?_,
      Layered.Terms.cast_u32_val (Nat.le_trans (Nat.le_of_lt inside) count),
      loadedKeyHashable w64 run, view⟩
    change snapshot.decode.decode_name img i = .ok k at run
    simp only [PairNameKeyU32.Insts.Leap_kernelStoragePageRecord.decode,
      snapshot.decode.decode_name_entry, run, lift, Std.bind_ok]
  have charges (s : Slice (env.NameKey × U32))
      (hs : ∀ x ∈ s.val, ∃ i, PairNameKeyU32.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x) :
      ∃ bytes, PairNameKeyU32.Insts.Leap_kernelStoragePageRecord.decoded_bytes s = .ok bytes := by
    apply Leap.Host.Transfer.decoded_bytes_total
    intro x hx
    obtain ⟨i, run⟩ := hs x hx
    have entry : snapshot.decode.decode_name_entry img i = .ok x := run
    unfold snapshot.decode.decode_name_entry at entry
    obtain ⟨k, read, out⟩ := bind_eq_ok entry
    simp only [lift, Std.bind_ok] at out
    have eq : k = x.1 := congrArg Prod.fst (Result.ok_injective (show
      Result.ok (k, UScalar.cast .U32 i) = .ok x from out))
    subst k
    exact loadedKeyFootprint hsizeUsize
      (show env.NameKey.Insts.Leap_kernelStoragePageRecord.decode img i = .ok x.1 from read)
  obtain ⟨mapOK, first⟩ := hashMapOfImage w64 env.NameKey.Insts.CoreHashHash
    env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket env.NameKey) PairNameKeyU32.Insts.Leap_kernelStoragePageRecord
    (fun _ => rfl) lawfulEq_nameKey image (by rw [namesSec]; decide) (by rw [namesSec]; decide)
    (by rw [tableSec]; decide) (by rw [tableSec]; decide) (by rw [tableSec]; decide)
    (by rwa [tableSec]) shape (by rwa [namesSec]) charges true NameKeyHashable
    keyView keyHash nameHashReturns (fun _ _ _ a b => name_key_stable_hash_eq b a)
    (fun _ _ _ a b => keyViewInj a b)
    v.keys (fun _ => nodup) (Leap.Image.decodeName (bytesOf all) d) (by rwa [namesSec]) read
    (by rwa [tableSec]) (by simpa only [namesSec, tableSec, lookupName] using lookup)
  refine ⟨mapOK, ?_, ?_⟩
  · intro k id got
    obtain ⟨_, _, _, _, _, _, mapped⟩ := shape
    obtain ⟨hash, hHash⟩ := loadedPositiveHash mapped got
    obtain ⟨hi, key⟩ := loadedHashSound _ _ _ _ first (loadedNameHashable hHash) got
    let i := UScalar.cast .Usize id
    have iVal : i.val = id.val := u32_usize_cast_val w64 id
    obtain ⟨raw, _, cell, view⟩ := readCell i (by rwa [iVal])
    have view' : keyView raw = some (v.keys[id.val]'hi) := by simpa only [iVal] using view
    have tied := keyViewInj view' key
    cases tied
    simpa only [iVal] using cell
  · intro j k cell
    have inside : j < v.keys.size := by
      rw [(decodeAll_get decoded).1, keyCount]
      exact wf.keys.tables.2.1.some_lt cell
    have fits : j < 2 ^ UScalarTy.Usize.numBits := by
      have bounded := wf.keys.tables.2.1.bounded
      have present := wf.keys.tables.2.1.some_lt cell
      simp only [UScalarTy.numBits, w64]
      rw [usize_max_64 w64] at bounded
      omega
    let i := Usize.ofNatCore j fits
    obtain ⟨raw, run, rawCell, view⟩ := readCell i inside
    change arenaCell src.env.name_keys j = some raw at rawCell
    cases Option.some.inj (rawCell.symm.trans cell)
    obtain ⟨id, got, position⟩ := loadedHashComplete _ _ _ _ first inside view (loadedKeyHashable w64 run)
    exact ⟨id, position nodup, got⟩

private theorem loadedDisplayInj {x y : Str} {t : String}
    (hx : displayView x = some t) (hy : displayView y = some t) : x = y := by
  apply Layered.Sim.strToUTF8?_inj
  · simpa only [strToUTF8?, displayView, List.map_toArray] using hx
  · simpa only [strToUTF8?, displayView, List.map_toArray] using hy

private theorem loadedDisplayMapOfImage (w64 : System.Platform.numBits = 64)
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize)
    {img : flat.Image} {all : Slice U8} {d : Directory} {fmt : ImageFormat}
    {v : ImageProjection} {boot : List UInt8} {src : parse.Input}
    {m : storage.Map (alloc.sync.Arc Str) U32}
    (image : Loaded all d img) (directory : loadDirectory fmt (bytesOf all) = .ok d)
    (projection : decodeProjection fmt (bytesOf all) = some v)
    (rows : WriterRowsWith src v.rows.registry v.rows)
    (sections : WriterSectionsAgree src (bytesOf all) d boot)
    (derived : DerivedAgree fmt (bytesOf all) v)
    (table : BaseHashTableOK (bytesOf all) d DISPLAY_TABLE v.display strHash)
    (wf : PackedNameKeysOK src.env)
    (shape : ImageHashMap PairArcStrU32.Insts.Leap_kernelStoragePageRecord
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash img flat.NAMES flat.DISPLAY_TABLE m) :
    FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 m false (fun _ => True) ∧
    (∀ k id, lookupStrU32 m k = .ok (some id) → arenaCell src.env.names id.val = some k) ∧
    ∀ i k, arenaCell src.env.names i = some k → ∃ id : U32, lookupStrU32 m k = .ok (some id) := by
  obtain ⟨d', hd', _, decoded, _⟩ := decodeProjection_rows projection
  cases Except.ok.inj (hd'.symm.trans directory)
  obtain ⟨dd, hd, _, _, lookup, _⟩ := derived.1
  cases Except.ok.inj (hd.symm.trans directory)
  obtain ⟨_, _, countOK, _, _, _, cap⟩ := loadDirectory_ok directory
  have capPower := (of_decide_eq_true cap).2.1
  have count : d.countOf NAMES ≤ U32.max := by
    rw [Leap.Image.u32max_eq]
    exact (of_decide_eq_true countOK).2.2.2.2.2.2.2.2.2.2.2.1
  have namesSec : Kernel.flat.NAMES.val = NAMES := by simp [Kernel.flat.NAMES, NAMES]
  have tableSec : Kernel.flat.DISPLAY_TABLE.val = DISPLAY_TABLE := by simp [Kernel.flat.DISPLAY_TABLE, DISPLAY_TABLE]
  have readCell (i : Usize) (hi : i.val < v.display.size) :
      ∃ k, alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord.decode img i = .ok k ∧
        arenaCell src.env.names i.val = some k ∧ displayView k = some (v.display[i.val]'hi) := by
    have inside : i.val < d.countOf NAMES := (decodeAll_get decoded).1 ▸ hi
    obtain ⟨⟨k, read, cell, view⟩, _⟩ :=
      certifiedNames w64 image directory projection rows sections wf i inside
    rw [(decodeAll_get decoded).2 i.val inside, _root_.Array.getElem?_eq_getElem hi] at view
    exact ⟨k, read, cell, view.symm⟩
  have read (i : Usize) (hi : i.val < v.display.size) :
      ∃ (k : Str) (id : U32),
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord.decode img i = .ok (k, id) ∧
        id.val = i.val ∧ True ∧ displayView k = some (v.display[i.val]'hi) := by
    obtain ⟨k, run, _, view⟩ := readCell i hi
    have inside : i.val < d.countOf NAMES := (decodeAll_get decoded).1 ▸ hi
    refine ⟨k, UScalar.cast .U32 i, ?_,
      Layered.Terms.cast_u32_val (Nat.le_trans (Nat.le_of_lt inside) count), trivial, view⟩
    change snapshot.decode.decode_display img i = .ok k at run
    simp only [PairArcStrU32.Insts.Leap_kernelStoragePageRecord.decode,
      snapshot.decode.decode_display_entry, run, lift, Std.bind_ok]
  have charges (s : Slice (Str × U32)) :
      ∃ bytes, PairArcStrU32.Insts.Leap_kernelStoragePageRecord.decoded_bytes s = .ok bytes :=
    Leap.Host.Transfer.decoded_bytes_total _ s (fun x _ => loadedDisplayFootprint hsizeUsize x.1)
  obtain ⟨mapOK, first⟩ := hashMapOfImage w64 Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord
    (fun _ => rfl) lawfulEq_str image (by rw [namesSec]; decide) (by rw [namesSec]; decide)
    (by rw [tableSec]; decide) (by rw [tableSec]; decide) (by rw [tableSec]; decide)
    (by rwa [tableSec]) shape (by rwa [namesSec]) (fun s _ => charges s) false (fun _ => True)
    displayView strHash (fun k _ => displayHashReturns k)
    (fun k text h same run => by
      apply arc_str_stable_hash_eq (s := k) (ds := text)
      · simpa only [alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash,
          alloc.sync.Arc.deref, lift, Std.bind_ok] using run
      · exact same)
    (fun _ _ _ a b => loadedDisplayInj a b)
    v.display (by simp) (decodeDisplay (bytesOf all) d) (by rwa [namesSec]) read
    (by rwa [tableSec]) (by simpa only [namesSec, tableSec, lookupDisplay] using lookup)
  refine ⟨mapOK, ?_, ?_⟩
  · intro k id got
    obtain ⟨hi, key⟩ := loadedHashSound _ _ _ _ first trivial got
    let i := UScalar.cast .Usize id
    have iVal : i.val = id.val := u32_usize_cast_val w64 id
    obtain ⟨raw, _, cell, view⟩ := readCell i (by rwa [iVal])
    have view' : displayView raw = some (v.display[id.val]'hi) := by simpa only [iVal] using view
    cases loadedDisplayInj view' key
    simpa only [iVal] using cell
  · intro j k cell
    have inside : j < v.display.size := by
      rw [(decodeAll_get decoded).1, sections.countNames]
      exact wf.keys.tables.1.some_lt cell
    have fits : j < 2 ^ UScalarTy.Usize.numBits := by
      have bounded := wf.keys.tables.1.bounded
      have present := wf.keys.tables.1.some_lt cell
      simp only [UScalarTy.numBits, w64]
      rw [usize_max_64 w64] at bounded
      omega
    let i := Usize.ofNatCore j fits
    obtain ⟨raw, _, rawCell, view⟩ := readCell i inside
    change arenaCell src.env.names j = some raw at rawCell
    cases Option.some.inj (rawCell.symm.trans cell)
    obtain ⟨id, got, _⟩ := loadedHashComplete _ _ _ _ first inside view trivial
    exact ⟨id, got⟩

/-! ### Dense declaration map -/

private theorem loadedDenseRead (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} {v : ImageProjection}
    {base : storage.Base (U32 × alloc.sync.Arc env.Decl)} {index : storage.packed.DenseIndex}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (image : Loaded all d img)
    (created : storage.packed.DenseIndex.new img flat.DECL_INDEX = .ok index)
    (mapped : storage.Map.from_mapped_dense U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash base index = .ok m)
    (bounds : ∀ row ∈ v.decls, row.name < d.countOf DECL_INDEX)
    (dense : ∀ k < d.countOf DECL_INDEX, u32At (bytesOf all) d DECL_INDEX k = some (declIndexWord v.decls k))
    (reads : ∀ i : Usize, ∀ h : i.val < v.decls.size,
      ∃ k x, storage.Base.get DeclInst base i = .ok (some (k, x)) ∧
        k.val = (v.decls[i.val]'h).name ∧ declK (v.decls[i.val]'h) = some x)
    (key : U32) :
    lookupDeclInMap m key = .ok ((v.decls.find? (fun row => row.name = key.val)).bind declK) := by
  obtain ⟨mapping, f, backing, directory, fromMapped⟩ := image
  obtain ⟨idx, hidx, slotsSpec⟩ := spec_eq_ok (denseIndex_spec mapping all backing directory fromMapped)
  cases Result.ok_injective (hidx.symm.trans created)
  obtain ⟨slots, checked, slotLen, slotWords⟩ := spec_eq_ok slotsSpec
  have count : (d.hi DECL_INDEX - d.lo DECL_INDEX) / 4 = d.countOf DECL_INDEX := by
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, Nat.add_sub_cancel_left]
    rw [show widths.getD (DECL_INDEX - 1) 0 = 4 from rfl]
    omega
  rw [count] at slotLen
  unfold storage.Map.from_mapped_dense storage.Map.from_lookup at mapped
  simp only [storage.Base.impl.len, lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at mapped
  rw [← Result.ok_injective mapped]
  unfold lookupDeclInMap storage.Map.get
  simp only [std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty,
    KernelModel.FiniteMap.search, Std.bind_ok, Option.map_none, core.option.Option.is_none,
    std.collections.hash.set.HashSet.contains, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_some]
  unfold storage.Map.get_base
  simp only [core.option.Option.as_ref, Std.bind_ok, lift, alloc.sync.Arc.deref, checked,
    U32.Insts.Leap_kernelStorageStableHash.dense_id, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, u32_usize_cast_val w64]
  rw [_root_.Array.find?_eq_bind_findIdx?_getElem?]
  let pred : RowView Nat → Bool := fun row => decide (row.name = key.val)
  have readSlot (h : key.val < slots.val.length) :
      (slots.val[key.val]'h).val = declIndexWord v.decls key.val := by
    have read := slotWords key.val h
    rw [getElem!_pos slots.val key.val h, dense key.val (by rwa [← slotLen])] at read
    exact (Option.some.inj read).symm
  cases hidx : v.decls.findIdx? pred with
  | none =>
    have word : declIndexWord v.decls key.val = 0 := by
      unfold declIndexWord
      rw [show v.decls.findIdx? (fun row => decide (row.name = key.val)) = none from hidx]
    change _ = Result.ok (none : Option env.Decl)
    by_cases h : key.val < slots.val.length
    · have value : slots.val[key.val] = 0#u32 := UScalar.eq_of_val_eq ((readSlot h).trans word)
      rw [List.getElem?_eq_getElem h, value]
      rfl
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  | some i =>
    obtain ⟨hi, hit, _⟩ := _root_.Array.findIdx?_eq_some_iff_getElem.mp hidx
    have nameAt : (v.decls[i]'hi).name = key.val := of_decide_eq_true hit
    have inRange : key.val < slots.val.length := by
      rw [slotLen, ← nameAt]
      exact bounds (v.decls[i]'hi) (_root_.Array.getElem_mem hi)
    have word : declIndexWord v.decls key.val = i + 1 := by
      unfold declIndexWord
      rw [show v.decls.findIdx? (fun row => decide (row.name = key.val)) = some i from hidx]
    have val := (readSlot inRange).trans word
    rw [List.getElem?_eq_getElem inRange]
    let slot := slots.val[key.val]'inRange
    have nonzero : slot ≠ 0#u32 := fun h => by
      have zero := congrArg UScalar.val h
      change slot.val = 0 at zero
      change slot.val = i + 1 at val
      omega
    have indexVal : ((UScalar.cast .Usize slot).wrapping_sub 1#usize).val = i := by
      rw [uscalar_wrapping_sub_val, u32_usize_cast_val w64]
      · change slot.val - 1 = i
        change slot.val = i + 1 at val
        omega
      · rw [u32_usize_cast_val w64]
        change slot.val = i + 1 at val
        change 1 ≤ slot.val
        omega
    let j := (UScalar.cast .Usize slot).wrapping_sub 1#usize
    obtain ⟨k, row, atBase, keyEq, rowEq⟩ := reads j (by rwa [indexVal])
    have jVal : j.val = i := indexVal
    have atKey : k = key := UScalar.eq_of_val_eq (by simpa only [jVal, nameAt] using keyEq)
    change slots.val[key.val]'inRange ≠ 0#u32 at nonzero
    simp only [nonzero, ite_false, lift, Std.bind_ok]
    have indexRead :
        storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
          PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord base j = .ok (k, row) := by
      unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      erw [atBase, Std.bind_ok]
      rfl
    change storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord base
      (Usize.wrapping_sub (UScalar.cast .Usize (slots.val[key.val]'inRange)) 1#usize) = .ok (k, row) at indexRead
    rw [indexRead, Std.bind_ok]
    change (do
      let t ← (core.borrow.Borrow.Blanket U32).borrow k
      let b ← core.cmp.impls.PartialEqShared.eq core.cmp.PartialEqU32 t key
      if b = true then Result.ok (some row) else Result.ok none) =
        Result.ok ((v.decls[i]?).bind declK)
    subst k
    have compare : core.cmp.impls.PartialEqShared.eq core.cmp.PartialEqU32 key key =
        Result.ok true := by simpa [core.cmp.impls.PartialEqShared.eq] using lawfulEq_u32 key key
    have borrow : (core.borrow.Borrow.Blanket U32).borrow key = .ok key := rfl
    rw [borrow, Std.bind_ok, compare, Std.bind_ok, if_pos rfl]
    rw [_root_.Array.getElem?_eq_getElem hi, Option.bind_some]
    simpa only [jVal] using (congrArg Result.ok rowEq.symm)

private theorem thenReturns {α β : Type} {m : Result α} {f : α → Result β}
    (hm : ∃ a, m = .ok a) (hf : ∀ a, m = .ok a → ∃ b, f a = .ok b) :
    ∃ b, Std.bind m f = .ok b := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hf a ha
  exact ⟨b, by rw [ha]; erw [Std.bind_ok]; exact hb⟩

private theorem nextReturns {α β : Type} {m : Result α} {a : α} {f : α → Result β}
    (hm : m = .ok a) (hf : ∃ b, f a = .ok b) : ∃ b, Std.bind m f = .ok b :=
  thenReturns ⟨a, hm⟩ fun _ h => by rw [hm] at h; cases Result.ok_injective h; exact hf

local macro "footprint_returns" : tactic => `(tactic| repeat (first
  | exact ⟨_, rfl⟩
  | assumption
  | rw [alloc.string.String.capacity.eq_source]
  | rw [core.mem.size_of_val.eq_source]
  | (refine nextReturns rfl ?_; try beta_reduce)
  | refine thenReturns (by assumption) fun _ _ => ?_
  | split))

private theorem loadedDeclFootprint
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = .ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize)
    (x : U32 × alloc.sync.Arc env.Decl) :
    ∃ n, PairU32ArcDecl.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = .ok n := by
  obtain ⟨_, d⟩ := x
  have headerTotal : ∃ n, snapshot.pages.ARC_HEADER = .ok n := by
    rw [snapshot.pages.ARC_HEADER, hsizeUsize, Std.bind_ok]
    obtain ⟨n, spec, _⟩ := spec_eq_ok (UScalar.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))
    exact ⟨n, spec⟩
  have := hsize env.Decl
  have := hsize env.Identity
  unfold PairU32ArcDecl.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  simp only [core.mem.size_of_val.eq_source, alloc.string.String.capacity.eq_source]
  refine thenReturns (by assumption) fun _ _ => thenReturns (by assumption) fun _ _ =>
    nextReturns rfl <| nextReturns rfl <| nextReturns rfl <|
    nextReturns rfl <| nextReturns rfl <| nextReturns rfl <|
    thenReturns ?_ fun _ _ => ?_
  · split <;> footprint_returns
  · footprint_returns

private theorem declProjectionDecode (w64 : System.Platform.numBits = 64)
    {all : Slice U8} {d : Directory} {img : flat.Image} {v : ImageProjection}
    {pairs : _root_.Array (Nat × RowView Nat)}
    (image : Loaded all d img)
    (project : v.decls = pairs.map Prod.snd)
    (decoded : decodeAll (decodeDecl (bytesOf all) d) (d.countOf DECLS) = some pairs)
    (i : Usize) (inside : i.val < v.decls.size) :
    ∃ key decl, DeclInst.decode img i = .ok (key, decl) ∧
      key.val = (v.decls[i.val]'inside).name ∧ declK (v.decls[i.val]'inside) = some decl := by
  have len : pairs.size = d.countOf DECLS := (decodeAll_get decoded).1
  have pInside : i.val < pairs.size := by simpa only [project, _root_.Array.size_map] using inside
  have read : decodeDecl (bytesOf all) d i.val = some (pairs[i.val]'pInside) := by
    rw [(decodeAll_get decoded).2 i.val (len ▸ pInside), _root_.Array.getElem?_eq_getElem pInside]
  have atRow : (pairs[i.val]'pInside).2 = v.decls[i.val]'inside := by
    simp only [project, _root_.Array.getElem_map]
  have atKey : (pairs[i.val]'pInside).1 = (v.decls[i.val]'inside).name := by
    rw [← atRow]; exact DeclsExtendingProof.decodeDecl_fst_eq_name read
  obtain ⟨decl, hdecl⟩ := (declK_total w64 _ d i.val).holds _ read
  obtain ⟨⟨key, value⟩, run, hk, hv⟩ := (decl_matches w64 image i).2
    ((pairs[i.val]'pInside).1, decl) (by rw [read]; simp [hdecl])
  refine ⟨key, value, run, hk.trans atKey, ?_⟩
  have same : value = decl := hv
  simpa only [← atRow, same] using hdecl

private def ImageDenseMap (img : flat.Image) (m : storage.Map U32 (alloc.sync.Arc env.Decl)) : Prop :=
  ∃ n b slots, flat.Image.records img flat.DECLS = .ok n ∧ snapshot.thaw.base DeclInst img n = .ok b ∧
    storage.packed.DenseIndex.new img flat.DECL_INDEX = .ok slots ∧
    storage.Map.from_mapped_dense U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash b slots = .ok m

private theorem loadedDenseMapOfImage (w64 : System.Platform.numBits = 64)
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = .ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = .ok 8#usize)
    {img : flat.Image} {all : Slice U8} {d : Directory} {fmt : ImageFormat}
    {v : ImageProjection} {src : parse.Input}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)} {rows : U32 → Option env.Decl}
    (image : Loaded all d img) (directory : loadDirectory fmt (bytesOf all) = .ok d)
    (projection : decodeProjection fmt (bytesOf all) = some v)
    (written : WriterRowsWith src v.rows.registry v.rows)
    (derived : DerivedAgree fmt (bytesOf all) v)
    (source : EnvRows src.env rows) (shape : ImageDenseMap img m) :
    FlatMapOK DeclInst lookupDeclInMap m true (fun _ => True) ∧
    (∀ k, lookupDeclInMap m k = .ok (rows k)) ∧
    (∀ fa, m.flat = some fa → ∀ fl, fa.entries.flat = some fl →
      ∀ pg, fl.pages = some pg → pg.cache.image = img) ∧
    (∃ fa, m.flat = some fa ∧ fa.entries.len.val = d.countOf DECLS ∧
      ∀ i : Usize, ∀ h : i.val < v.decls.size,
        ∃ k x, k.val = (v.decls[i.val]'h).name ∧ declK (v.decls[i.val]'h) = some x ∧
          BaseUncached DeclInst fa.entries i (k, x)) := by
  classical
  obtain ⟨d', pairs, hd', decoded, project⟩ := DeclsExtendingProof.decodeProjection_decls projection
  cases Except.ok.inj (hd'.symm.trans directory)
  obtain ⟨dd, hd, _, _, _, _, sorted, bounds, dense, _⟩ := derived.1
  cases Except.ok.inj (hd.symm.trans directory)
  obtain ⟨n, base, slots, count, makeBase, makeSlots, mapped⟩ := shape
  have declSection : Kernel.flat.DECLS.val = DECLS := by simp [Kernel.flat.DECLS, DECLS]
  have nVal := loadedSectionCount image (sec := flat.DECLS) (by rw [declSection]; decide)
    (by rw [declSection]; decide) count
  rw [declSection] at nVal
  have len : v.decls.size = n.val := by rw [project, _root_.Array.size_map, (decodeAll_get decoded).1, nVal]
  obtain ⟨_, _, countOK, _⟩ := loadDirectory_ok directory
  have cap := of_decide_eq_true countOK
  have nLe : n.val ≤ 2 ^ 32 - 1 :=
    nVal ▸ Nat.le_trans cap.2.2.2.2.2.2.2.2.2.1 cap.2.2.2.2.2.2.2.2.2.2.2.1
  have endFits (i : Usize) (hi : i.val < n.val) : i.val / 64 * 64 + 64 ≤ Usize.max := by
    have low := Nat.div_mul_le_self i.val 64
    rw [usize_max_64 w64]
    omega
  have raw (i : Usize) (hi : i.val < n.val) :=
    declProjectionDecode w64 image project decoded i (len.symm ▸ hi)
  obtain ⟨wf, baseLen, pages, getBase⟩ := loadedBaseReads makeBase
    (fun i hi => let ⟨key, row, run, _⟩ := raw i hi; ⟨(key, row), run⟩) endFits
    (fun s _ => Leap.Host.Transfer.decoded_bytes_total _ s (fun x _ => loadedDeclFootprint hsize hsizeUsize x))
  let frame : storage.FlatMap U32 (alloc.sync.Arc env.Decl) := ⟨base, .MappedDense slots⟩
  have frameEq : m.flat = some frame := by
    unfold storage.Map.from_mapped_dense storage.Map.from_lookup at mapped
    simp only [storage.Base.impl.len, lift, Std.bind_ok, alloc.sync.Arc.new,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at mapped
    rw [← Result.ok_injective mapped]
  have get (i : Usize) (hi : i.val < v.decls.size) :
      ∃ (k : U32) (row : alloc.sync.Arc env.Decl),
        storage.Base.get DeclInst base i = .ok (some (k, row)) ∧
        k.val = (v.decls[i.val]'hi).name ∧ declK (v.decls[i.val]'hi) = some row := by
    obtain ⟨k, row, run, hitName, decl⟩ := raw i (len ▸ hi)
    exact ⟨k, row, (getBase i (len ▸ hi) (k, row) run).1, hitName, decl⟩
  have look := loadedDenseRead w64 image makeSlots mapped bounds dense get
  have agrees (k : U32) : lookupDeclInMap m k = .ok (rows k) := by
    have w := written.decls k
    simp only [ImageProjection.rows] at w
    rw [source.map k] at w
    rw [look k]
    cases found : v.decls.find? (fun row => row.name = k.val) with
    | none =>
      rw [found] at w
      change observe (Result.ok (rows k)) = .absent at w
      cases h : rows k
      · rfl
      · simp [h, observe] at w
    | some row =>
      rw [found] at w
      change observe (Result.ok (rows k)) =
        (match declK row with | some v => Readback.present v | none => Readback.nonreturn) at w
      cases hk : declK row <;> cases hs : rows k <;> simp_all [observe]
  refine ⟨⟨?_, fun k _ => ⟨rows k, agrees k⟩⟩, agrees, ?_, ?_⟩
  · intro fa hfa
    rw [frameEq] at hfa
    cases Option.some.inj hfa
    let idx (j : Fin v.decls.size) : Usize :=
      Usize.ofNatCore j.val (Nat.lt_trans (len ▸ j.isLt) n.hBounds)
    have rowFor (j : Fin v.decls.size) :
        ∃ e : U32 × alloc.sync.Arc env.Decl,
          storage.Base.get DeclInst base (idx j) = .ok (some e) ∧
          e.1.val = (v.decls[j.val]'j.isLt).name ∧ declK (v.decls[j.val]'j.isLt) = some e.2 := by
      obtain ⟨k, row, read, hitName, decl⟩ := get (idx j) j.isLt
      exact ⟨(k, row), read, hitName, decl⟩
    let entry (j : Fin v.decls.size) := (rowFor j).choose
    let entries := List.ofFn entry
    have length : entries.length = v.decls.size := List.length_ofFn
    have atRow (j : Nat) (hj : j < v.decls.size) :
        entries[j]'(length.symm ▸ hj) = entry ⟨j, hj⟩ := List.getElem_ofFn ..
    have props (j : Nat) (hj : j < entries.length) :
        (entries[j]'hj).1.val = (v.decls[j]'(length ▸ hj)).name ∧
          declK (v.decls[j]'(length ▸ hj)) = some (entries[j]'hj).2 := by
      rw [atRow j (length ▸ hj)]
      exact (rowFor ⟨j, length ▸ hj⟩).choose_spec.2
    refine ⟨wf, entries, length.trans (len.trans (congrArg UScalar.val baseLen).symm), ?_, ?_, ?_, ?_⟩
    · intro i hi
      have idxEq : idx ⟨i.val, length ▸ hi⟩ = i := UScalar.eq_of_val_eq rfl
      rw [atRow i.val (length ▸ hi)]
      change storage.Base.get DeclInst base i = .ok (some (entry ⟨i.val, length ▸ hi⟩))
      simpa only [idxEq, entry] using (rowFor ⟨i.val, length ▸ hi⟩).choose_spec.1
    · simp only [↓reduceIte, List.nodup_iff_pairwise_ne]
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt eq
      rw [List.getElem_map] at eq
      rw [List.getElem_map] at eq
      have hi' : i < v.decls.size := by simpa only [List.length_map, length] using hi
      have hj' : j < v.decls.size := by simpa only [List.length_map, length] using hj
      have lt' := List.pairwise_iff_getElem.mp sorted i j (by simpa using hi') (by simpa using hj') lt
      simp only [_root_.Array.getElem_toList] at lt'
      exact (Nat.ne_of_lt lt') ((props i (length.symm ▸ hi')).1.symm.trans
        ((congrArg UScalar.val eq).trans (props j (length.symm ▸ hj')).1))
    · intro i hi _ _ _
      rw [look]
      have means : v.decls.find? (fun row => row.name = (entries[i]'hi).1.val) =
          some (v.decls[i]'(length ▸ hi)) := by
        rw [(props i hi).1, ← _root_.Array.find?_toList]
        apply find?_name_of_mem sorted
        simpa using _root_.Array.getElem_mem (length ▸ hi)
      rw [means, Option.bind_some, (props i hi).2]
    · intro k _ absent _ _
      rw [look]
      change Result.ok (_ : Option (alloc.sync.Arc env.Decl)) = .ok none
      congr 1
      have miss : v.decls.find? (fun row => row.name = k.val) = none := by
        rw [_root_.Array.find?_eq_bind_findIdx?_getElem?]
        suffices h : v.decls.findIdx? (fun row => row.name = k.val) = none by rw [h]; rfl
        apply _root_.Array.findIdx?_eq_none_iff.mpr
        intro row mem
        obtain ⟨j, hj, atJ⟩ := _root_.Array.mem_iff_getElem.mp mem
        apply decide_eq_false
        intro eq
        have hj' : j < entries.length := length.symm ▸ hj
        have key : (entries[j]'hj').1 = k :=
          UScalar.eq_of_val_eq ((props j hj').1.trans (atJ ▸ eq))
        exact absent (entries[j]'hj').2 (by rw [← key]; exact List.getElem_mem hj')
      rw [miss, Option.bind_none]
  · intro fa hfa
    rw [frameEq] at hfa
    cases Option.some.inj hfa
    exact pages
  · refine ⟨frame, frameEq, by change base.len.val = _; rwa [baseLen], ?_⟩
    intro i hi
    obtain ⟨k, row, run, hit, decl⟩ := raw i (len ▸ hi)
    exact ⟨k, row, hit, decl, (getBase i (len ▸ hi) (k, row) run).2⟩

private theorem loadedBaseImage {T : Type} {R : storage.PageRecord T}
    {img : flat.Image} {n : Usize} {b : storage.Base T}
    (call : snapshot.thaw.base R img n = .ok b) :
    ∀ fl, b.flat = some fl → ∀ pg, fl.pages = some pg → pg.cache.image = img := by
  unfold snapshot.thaw.base at call
  obtain ⟨pages, new, call⟩ := bind_eq_ok call
  unfold storage.Base.from_packed at call
  cases Result.ok_injective call
  intro fl eq pg eqPg
  cases Option.some.inj eq.symm
  cases Option.some.inj eqPg.symm
  unfold storage.page_cache.Pages.new at new
  obtain ⟨cache, built, new⟩ := bind_eq_ok new
  simp only [lift, Std.bind_ok, alloc.sync.Arc.new] at new
  cases Result.ok_injective new
  unfold storage.page_cache.Cache.new at built
  iterate 8 obtain ⟨_, _, built⟩ := bind_eq_ok built
  cases Result.ok_injective built
  rfl

private theorem loadedArenaFrame {T : Type} {R : storage.PageRecord T}
    {img : flat.Image} {a : verified_arena.Arena T} {sec : Usize}
    (call : ImageArena R img sec a) :
    a.leases = 0#usize ∧ ∀ fl, a.base.flat = some fl → ∀ pg, fl.pages = some pg → img = pg.cache.image := by
  obtain ⟨_, _, _, base, made⟩ := call
  unfold verified_arena.Arena.from_base at made
  simp only [lift, Std.bind_ok, alloc.sync.Arc.new] at made
  cases Result.ok_injective made
  exact ⟨rfl, fun fl hf pg hp => (loadedBaseImage base fl hf pg hp).symm⟩

private theorem loadedHashMapFrame {T : Type} {R : storage.PageRecord (T × U32)}
    {H : core.hash.Hash T} {E : core.cmp.Eq T} {S : storage.StableHash T}
    {img : flat.Image} {b t : Usize} {m : storage.Map T U32}
    (call : ImageHashMap R H E S img b t m) :
    ∀ fa, m.flat = some fa → ∀ fl, fa.entries.flat = some fl →
      ∀ pg, fl.pages = some pg → img = pg.cache.image := by
  obtain ⟨_, base, _, _, baseCall, _, built⟩ := call
  unfold storage.Map.from_mapped_hash storage.Map.from_lookup at built
  simp only [storage.Base.impl.len, lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at built
  rw [← Result.ok_injective built]
  intro fa eq
  cases Option.some.inj eq.symm
  exact fun fl hf pg hp => (loadedBaseImage baseCall fl hf pg hp).symm

private theorem loadedHintCast {i : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError}
    {n : U32} {msg : Str}
    (call : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = .ok r)
    (expect : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = .ok n) :
    n.val = i.val := by
  have spec := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i
  rw [call, WP.spec_ok] at spec
  cases r with
  | Err _ => simp [core.result.Result.expect] at expect
  | Ok x =>
    simp only [core.result.Result.expect] at expect
    cases Result.ok_injective expect
    by_cases valid : i.val ≤ U32.max
    · obtain ⟨_, eq, value⟩ := spec.1 valid
      cases eq
      exact value
    · cases spec.2 (by omega)

private theorem loadedHintFields {all : Slice U8} {d : Directory} {img : flat.Image}
    {h : hint_index.HintIndex} (image : Loaded all d img) (make : hint_index.HintIndex.new img = .ok h) :
    h.image = img ∧ h.nodes.val = d.countOf PACKED_NODES ∧
      h.names.val = d.countOf NAMES ∧ h.image.sections.val.length = 20 := by
  unfold hint_index.HintIndex.new at make
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at make
  obtain ⟨n, nRead, make⟩ := bind_eq_ok make
  obtain ⟨r, nr, make⟩ := bind_eq_ok make
  obtain ⟨nodes, hn, make⟩ := bind_eq_ok make
  obtain ⟨m, mRead, make⟩ := bind_eq_ok make
  obtain ⟨q, qr, make⟩ := bind_eq_ok make
  obtain ⟨names, hm, make⟩ := bind_eq_ok make
  cases Result.ok_injective make
  have pn : Kernel.flat.PACKED_NODES.val = PACKED_NODES := by simp [Kernel.flat.PACKED_NODES, PACKED_NODES]
  have nm : Kernel.flat.NAMES.val = NAMES := by simp [Kernel.flat.NAMES, NAMES]
  refine ⟨rfl, (loadedHintCast nr hn).trans ?_, (loadedHintCast qr hm).trans ?_, ?_⟩
  · rw [← pn]; exact loadedSectionCount image (by rw [pn]; decide) (by rw [pn]; decide) nRead
  · rw [← nm]; exact loadedSectionCount image (by rw [nm]; decide) (by rw [nm]; decide) mRead
  · obtain ⟨_, _, _, _, loaded⟩ := image
    exact loaded.2.1

private theorem freshOwnerMapOK {init : parse.Input} {threads : NonZeroUsize}
    (call : parse.Input.new threads = .ok init) : OwnerMapOK init.views.owners := by
  unfold parse.Input.new at call
  iterate 16 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨views, madeViews, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at madeViews
  iterate 5 obtain ⟨_, _, madeViews⟩ := bind_eq_ok madeViews
  obtain ⟨om, madeOwners, madeViews⟩ := bind_eq_ok madeViews
  iterate 14 obtain ⟨_, _, madeViews⟩ := bind_eq_ok madeViews
  cases Result.ok_injective madeViews
  obtain ⟨base, localEmpty, _, _⟩ := Layered.Session.owner_default_idle madeOwners
  intro n
  have read : storage.packed.OwnerMap.lookup_entry om n = .ok none := by
    simp [storage.packed.OwnerMap.lookup_entry, std.collections.hash.map.HashMap.get,
      KernelModel.FiniteMap.search, localEmpty, base, core.option.Option.as_ref]
  simp [storage.packed.OwnerMap.owner, storage.packed.OwnerMap.declaration_row, read,
    core.option.Option.map, core.option.Option.and_then]

/-! ### Loaded free-variable and free-bound tables -/

private def ImageFreeNamePairs (pairs : Slice U32) (R : U32 → U32 → Prop) : Prop :=
  ∀ j (inside : 2 * j + 1 < pairs.val.length),
    R (pairs.val[2 * j]'(by omega)) (pairs.val[2 * j + 1]'inside)

private theorem freeNamesPairLoad {pairs : Slice U32} {n : Nat}
    (length : pairs.val.length = 2 * n) (lengthFits : pairs.val.length < Usize.max)
    (R : U32 → U32 → Prop) (functional : ∀ a b c, R a b → R a c → b = c)
    (wire : ImageFreeNamePairs pairs R) :
    ∀ (fuel k : Nat) (i : Usize) (s out : scope_backend.Storage),
      k + fuel = n → i.val = 2 * k →
      (∀ a b, CacheHas s.free_names a 0#u32 0#u32 b → R a b) →
      scope_backend.Storage.from_image_parts_loop0 pairs s i = .ok out →
        (∃ c, out = { s with free_names := c }) ∧
        (∀ a b, CacheHas out.free_names a 0#u32 0#u32 b → R a b) ∧
        (∀ a b, CacheHas s.free_names a 0#u32 0#u32 b →
          CacheHas out.free_names a 0#u32 0#u32 b) ∧
        (∀ j (inside : 2 * j + 1 < pairs.val.length), k ≤ j →
          CacheHas out.free_names (pairs.val[2 * j]'(by omega)) 0#u32 0#u32 (pairs.val[2 * j + 1]'inside)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k i s out counter iVal sound call
    have here : i.val = pairs.val.length := by omega
    have fit : i.val + 1 ≤ Usize.max := by omega
    have iOne : (i.wrapping_add 1#usize).val = i.val + 1 := by
      exact usize_wrapping_add_val i 1#usize fit
    have done : ¬ i.wrapping_add 1#usize < pairs.len := by
      change ¬ (i.wrapping_add 1#usize).val < pairs.val.length
      omega
    rw [scope_backend.Storage.from_image_parts_loop0.eq_1] at call
    simp only [lift, Std.bind_ok, done, ↓reduceIte] at call
    cases Result.ok_injective call
    exact ⟨⟨s.free_names, by cases s; rfl⟩, sound, fun _ _ h => h, fun j inside h => by omega⟩
  | succ fuel ih =>
    intro k i s out counter iVal sound call
    have inside : 2 * k + 1 < pairs.val.length := by omega
    have fit1 : i.val + 1 ≤ Usize.max := by omega
    have fit2 : i.val + 2 ≤ Usize.max := by omega
    have iOne : (i.wrapping_add 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize fit1
    have iNext : (i.wrapping_add 2#usize).val = 2 * (k + 1) := by
      rw [usize_wrapping_add_val i 2#usize fit2, iVal]
      rfl
    have enter : i.wrapping_add 1#usize < pairs.len := by
      change (i.wrapping_add 1#usize).val < pairs.val.length
      omega
    let var := pairs.val[2 * k]'(by omega)
    let id := pairs.val[2 * k + 1]'inside
    have readVar : pairs.index_usize i = .ok var := by
      have fits : i.val < pairs.val.length := by omega
      have step : 2 * k < pairs.val.length := by omega
      simp only [index_usize_eq, var, iVal, step, ↓reduceDIte]
    have readID : pairs.index_usize (i.wrapping_add 1#usize) = .ok id := by
      have fits : (i.wrapping_add 1#usize).val < pairs.val.length := enter
      simp only [index_usize_eq, id, iOne, iVal, inside, ↓reduceDIte]
    rw [scope_backend.Storage.from_image_parts_loop0.eq_1] at call
    simp only [lift, Std.bind_ok, enter, ↓reduceIte, readVar, readID] at call
    obtain ⟨next, insert, call⟩ := bind_eq_ok call
    have correct : R var id := wire k inside
    have stepSound : ∀ a b, CacheHas next a 0#u32 0#u32 b → R a b := by
      intro a b h
      rcases cache_insert_has insert h with ⟨rfl, _, _, rfl⟩ | keep
      · exact correct
      · exact sound _ _ keep
    have stepKeep : ∀ a b, CacheHas s.free_names a 0#u32 0#u32 b →
        CacheHas next a 0#u32 0#u32 b := by
      intro a b h
      by_cases eq : a = var
      · subst a
        have same := functional var b id (sound _ _ h) correct
        rw [same]
        exact cache_insert_self insert
      · exact cache_insert_other insert (fun h => eq h.1) h
    obtain ⟨⟨c, outEq⟩, finalSound, keep, recorded⟩ := ih (k + 1)
      (i.wrapping_add 2#usize) { s with free_names := next } out (by omega) iNext stepSound call
    refine ⟨⟨c, outEq⟩, finalSound, fun a b h => keep a b (stepKeep a b h), ?_⟩
    intro j fit after
    by_cases same : j = k
    · subst j
      exact keep _ _ (cache_insert_self insert)
    · exact recorded j fit (by omega)

private def wordPair (ws : Slice U32) (j : Nat) : U32 × U32 :=
  (ws.val[2 * j]!, ws.val[2 * j + 1]!)

private theorem loadedPairWords {all : Slice U8} {d : Directory} {img : flat.Image} {sec : Usize}
    (image : Loaded all d img)
    (one : 1 ≤ sec.val) (count : sec.val ≤ sectionCount)
    (width : widths.getD (sec.val - 1) 0 = 8)
    {words : Slice U32} (read : flat.Image.u32s img sec = .ok words) :
    words.val.length = 2 * d.countOf sec.val ∧
      (List.range (d.countOf sec.val)).mapM
        (fun j => (u32At (bytesOf all) d sec.val (2 * j)).bind fun a =>
          (u32At (bytesOf all) d sec.val (2 * j + 1)).map fun b => (a, b)) =
        some ((List.range (d.countOf sec.val)).map fun j => ((wordPair words j).1.val, (wordPair words j).2.val)) := by
  obtain ⟨mapped, fmt, observed, directory, fromMapped⟩ := image
  obtain ⟨ws, got, len, values⟩ := spec_eq_ok (u32s_spec mapped all observed directory fromMapped
    sec one count (section_aligned d _ (by rw [width])))
  have eq := Result.ok_injective (got.symm.trans read)
  subst words
  have length : ws.val.length = 2 * d.countOf sec.val := by
    rw [len]
    change (d.lo sec.val + d.countOf sec.val * widths.getD (sec.val - 1) 0 - d.lo sec.val) / 4 = _
    rw [Nat.add_sub_cancel_left, width]
    omega
  refine ⟨length, mapM_some_map _ _ _ ?_⟩
  intro j hj
  have inside := List.mem_range.mp hj
  simp only [values (2 * j) (by omega), values (2 * j + 1) (by omega), Option.bind_some, Option.map_some, wordPair]

private def boundPair (words : Slice U32) (j : Nat) : Array U32 2#usize :=
  Array.make 2#usize ([(wordPair words j).1, (wordPair words j).2] : List U32)

private theorem freeBoundsPairLoad {words : Slice U32} {n : Nat}
    (length : words.val.length = 2 * n) (lengthFits : words.val.length < Usize.max)
    (packedLen : Usize) :
    ∀ (fuel k : Nat) (i : Usize) (s out : scope_backend.Storage) (prev : Option U32),
      k + fuel = n → i.val = 2 * k →
      InMemoryArenaWF s.free_bounds → arenaLen s.free_bounds + fuel ≤ Usize.max →
      scope_backend.Storage.from_image_parts_loop1 words packedLen s prev i = .ok (.Ok out) →
        (∃ arena, out = { s with free_bounds := arena }) ∧
        InMemoryArenaWF out.free_bounds ∧ out.free_bounds.leases = s.free_bounds.leases ∧
        ArenaExtends s.free_bounds out.free_bounds ∧
        arenaLen out.free_bounds = arenaLen s.free_bounds + fuel ∧
        ∀ j, k ≤ j → j < n →
          arenaCell out.free_bounds (arenaLen s.free_bounds + (j - k)) = some (boundPair words j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k i s out prev counter iVal wf room call
    have fit : i.val + 1 ≤ Usize.max := by omega
    have iOne : (i.wrapping_add 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize fit
    have done : ¬ i.wrapping_add 1#usize < words.len := by
      change ¬ (i.wrapping_add 1#usize).val < words.val.length
      omega
    rw [scope_backend.Storage.from_image_parts_loop1.eq_1] at call
    simp only [lift, Std.bind_ok, done, ↓reduceIte] at call
    obtain ⟨⟨frozen, arena⟩, freeze, call⟩ := bind_eq_ok call
    cases frozen with
    | false => simp [massert] at call
    | true =>
      change Std.bind (massert (true = true)) (fun _ =>
        Result.ok (core.result.Result.Ok { s with free_bounds := arena })) = .ok (core.result.Result.Ok out) at call
      have yes : massert (true = true) = .ok () := rfl
      rw [yes, Std.bind_ok] at call
      cases core.result.Result.Ok.inj (Result.ok_injective call)
      obtain ⟨wf', len, _, cells⟩ := arena_freeze_spec wf Layered.Check.arcGetMutLaw freeze
      exact ⟨⟨arena, rfl⟩, wf', (arena_freeze_backing freeze).1,
        (fun j x old => by rw [cells]; exact old),
        by omega, fun j lower upper => by omega⟩
  | succ fuel ih =>
    intro k i s out prev counter iVal wf room call
    have firstFits : 2 * k < words.val.length := by omega
    have secondFits : 2 * k + 1 < words.val.length := by omega
    have fit1 : i.val + 1 ≤ Usize.max := by omega
    have fit2 : i.val + 2 ≤ Usize.max := by omega
    have iOne : (i.wrapping_add 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize fit1
    have iNext : (i.wrapping_add 2#usize).val = 2 * (k + 1) := by
      rw [usize_wrapping_add_val i 2#usize fit2, iVal]
      rfl
    have enter : i.wrapping_add 1#usize < words.len := by
      change (i.wrapping_add 1#usize).val < words.val.length
      omega
    let rowId := (wordPair words k).1
    let free := (wordPair words k).2
    have readID : words.index_usize i = .ok rowId := by
      have get : words.val[2 * k]! = words.val[2 * k]'firstFits := getElem!_pos words.val (2 * k) firstFits
      simp only [index_usize_eq, iVal, firstFits, ↓reduceDIte, rowId, wordPair, get]
    have readFree : words.index_usize (i.wrapping_add 1#usize) = .ok free := by
      have get : words.val[2 * k + 1]! = words.val[2 * k + 1]'secondFits :=
        getElem!_pos words.val (2 * k + 1) secondFits
      simp only [index_usize_eq, iOne, iVal, secondFits, ↓reduceDIte, free, wordPair, get]
    rw [scope_backend.Storage.from_image_parts_loop1.eq_1] at call
    simp only [lift, Std.bind_ok, enter, ↓reduceIte, readID, readFree] at call
    iterate 2
      split at call
      · obtain ⟨_, _, failure⟩ := bind_eq_ok call
        cases Result.ok_injective failure
    obtain ⟨previousTooLarge, _, call⟩ := bind_eq_ok call
    cases previousTooLarge
    swap
    · simp only [↓reduceIte] at call
      obtain ⟨_, _, failure⟩ := bind_eq_ok call
      cases Result.ok_injective failure
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨arena, push, call⟩ := bind_eq_ok call
    change verified_arena.Arena.push s.free_bounds (boundPair words k) = .ok arena at push
    obtain ⟨wf', kept, len, read, _⟩ := arena_push_spec wf (by omega) push
    have leases : arena.leases = s.free_bounds.leases := by
      unfold verified_arena.Arena.push at push
      obtain ⟨_, _, out⟩ := bind_eq_ok push
      cases Result.ok_injective out
      rfl
    obtain ⟨⟨final, outEq⟩, finalWF, finalLease, finalExt, l, reads⟩ :=
      ih (k + 1) (i.wrapping_add 2#usize) { s with free_bounds := arena }
        out (some rowId) (by omega) iNext wf' (by simp only; omega) call
    change ArenaExtends arena out.free_bounds at finalExt
    change arenaLen out.free_bounds = arenaLen arena + fuel at l
    refine ⟨⟨final, outEq⟩, finalWF, finalLease.trans leases, kept.trans finalExt, by omega, ?_⟩
    intro j lower upper
    by_cases atStart : j = k
    · subst j
      simp only [Nat.sub_self, Nat.add_zero]
      exact finalExt _ _ read
    · have value := reads j (by omega) upper
      convert value using 2
      simp only
      omega

private theorem freeBoundsWireSpec {total : Nat} {ps : List (Nat × Nat)}
    (good : freeBoundsOK total ps = true) :
    ps.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ ps, p.1 < total ∧ freeSat ≤ p.2 := by
  unfold freeBoundsOK at good
  suffices general : ∀ prev, freeBoundsOK.go total prev ps = true →
      ps.Pairwise (fun a b => a.1 < b.1) ∧
        ∀ p ∈ ps, p.1 < total ∧ freeSat ≤ p.2 ∧ ∀ j, prev = some j → j < p.1 by
    obtain ⟨pairwise, every⟩ := general none good
    exact ⟨pairwise, fun p hp => ⟨(every p hp).1, (every p hp).2.1⟩⟩
  clear good
  induction ps with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨id, bound⟩ := p
    intro prev pass
    simp only [freeBoundsOK.go, Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨⟨inRange, minBound, after⟩, tail⟩ := pass
    obtain ⟨order, allRest⟩ := ih (some id) tail
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => (allRest p hp).2.2 _ rfl, order⟩, ?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact ⟨inRange, minBound, after⟩
    · obtain ⟨hin, hmin, hprevious⟩ := allRest p inRest
      exact ⟨hin, hmin, fun prior eq => (after prior eq).trans (hprevious id rfl)⟩

private theorem imageMetaFields {fmt : ImageFormat} {b : ByteArray} {d : Directory}
    {v : ImageProjection} (directory : loadDirectory fmt b = .ok d)
    (accepted : decodeProjection fmt b = some v) :
    ∃ bounds, freeBoundPairs b d = some bounds ∧
      freeBoundsOK (d.countOf PACKED_NODES) bounds = true ∧
      decodeAll (decodeNode b d) (d.countOf PACKED_NODES) = some v.nodes ∧
      decodeAll (decodeMeta b d) (d.countOf PACKED_NODES) = some v.metadata := by
  unfold decodeProjection at accepted
  simp only [Option.bind_eq_bind, directory, Except.toOption, Option.bind_some] at accepted
  iterate 5 obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨bounds, hb, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases good : freeBoundsOK (d.countOf PACKED_NODES) bounds = true
  · simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
    obtain ⟨nodes, hn, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨metadata, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    iterate 2 obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    split at accepted
    · obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      exact ⟨bounds, hb, good, hn, hm⟩
    · split at accepted
      · cases Option.some.inj accepted
        exact ⟨bounds, hb, good, hn, hm⟩
      · simp at accepted
  · have no : freeBoundsOK (d.countOf PACKED_NODES) bounds = false := Bool.eq_false_iff.mpr good
    simp [no] at accepted

private theorem freeSlowOfMappedBound {s : scope_backend.Storage} {e : U32}
    {i : Nat} {a : Array U32 2#usize} {f : U32}
    (wf : ArenaWF s.free_bounds) (shape : FreeBoundsOK s) (empty : s.free_tail.val = [])
    (cell : arenaCell s.free_bounds i = some a) (key : boundId a = e.val)
    (value : a.val.getD 1 0#u32 = f) :
    scope_backend.Storage.free_slow s e = .ok f := by
  have inside := wf.some_lt cell
  unfold scope_backend.Storage.free_slow
  have lookup : scope_backend.Storage.free_bound_lookup_base s e = .ok (some f) := by
    unfold scope_backend.Storage.free_bound_lookup_base
    have readLen : ∃ n, verified_arena.Arena.len s.free_bounds = .ok n := by
      unfold verified_arena.Arena.len storage.Base.impl.len
      simp only [lift, alloc.sync.Arc.deref, Std.bind_ok]
      exact ⟨_, rfl⟩
    obtain ⟨n, len⟩ := readLen
    have size := arena_len_of_bounded wf.bounded len
    have nonzero : n ≠ 0#usize := by
      intro contra
      rw [contra] at size
      change 0 = arenaLen s.free_bounds at size
      omega
    have read := lookup_loop_complete wf shape.sorted cell key n.val 0#usize n (by omega)
      (by change 0 ≤ i; omega) (by omega) (by omega)
    rw [value] at read
    simp only [len, Std.bind_ok, nonzero, ↓reduceIte, read]
  have no : ∀ i : Usize, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U32)
      (alloc.vec.Vec.deref s.free_tail) i = .ok none := by
    intro i
    simp [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref,
      Slice.from_val, Slice.getElem?_Usize_eq, empty]
  simp only [lift, Std.bind_ok, no, lookup, core.option.Option.expect, Result.ofOption]
  split <;> rfl

private def rawImageTree : RawTerm → Tree
  | .bound idx => .bound idx
  | .free var => .free var.val
  | .sort lvl => .sort lvl.val
  | .const nm us => .const nm.val (us.map (·.val))
  | .app f a => .app (rawImageTree f) (rawImageTree a)
  | .lam d b => .lam (rawImageTree d) (rawImageTree b)
  | .pi d b => .pi (rawImageTree d) (rawImageTree b)
  | .letE t v b => .letE (rawImageTree t) (rawImageTree v) (rawImageTree b)
  | .proj n i e => .proj n.val i.val (rawImageTree e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

private theorem rawImageTreeFree (t : RawTerm) : (rawImageTree t).freeBound = t.freeBound := by
  induction t <;> simp only [rawImageTree, Tree.freeBound, RawTerm.freeBound, *]

private theorem rawUnfoldsImage {nodes : Nat → Option expr_ast.Node}
    {v : _root_.Array (NodeView Nat)} {e : U32} {t : RawTerm}
    (read : ∀ i nd, nodes i = some nd → nodeView nd = v[i]?)
    (denotes : RawTermDenotes nodes e t) :
    Unfolds v e.val (rawImageTree t) := by
  induction denotes with
  | bound h => exact .bound (read _ _ h).symm
  | free h => exact .free (read _ _ h).symm
  | sort h => exact .sort (read _ _ h).symm
  | @const _ _ us h =>
    apply Unfolds.const
    have same := (read _ _ h).symm
    cases us <;> exact same
  | app h _ _ f a => exact .app (read _ _ h).symm f a
  | lam h _ _ d b => exact .lam (read _ _ h).symm d b
  | pi h _ _ d b => exact .pi (read _ _ h).symm d b
  | letE h _ _ _ a b c => exact .letE (read _ _ h).symm a b c
  | proj h _ s => exact .proj (read _ _ h).symm s
  | natLit h => exact .natLit (read _ _ h).symm
  | strLit h => exact .strLit (read _ _ h).symm

private theorem imageUnfoldUnique {v : _root_.Array (NodeView Nat)} {i : Nat} {t s : Tree}
    (first : Unfolds v i t) (second : Unfolds v i s) : t = s := by
  induction first generalizing s <;> cases second <;> simp_all
  all_goals
    first
    | solve_by_elim
    | exact ⟨by solve_by_elim, by solve_by_elim, by solve_by_elim⟩
    | exact ⟨by solve_by_elim, by solve_by_elim⟩

private theorem exactFreeFromImage {s : parse.Input} {v : ImageProjection} {e : U32} {t : RawTerm}
    {m : WireMeta} (derived : MetadataAgrees v)
    (read : ∀ i nd, termCell s.t.scope i = some nd → nodeView nd = v.nodes[i]?)
    (inside : e.val < v.nodes.size) (md : v.metadata[e.val]? = some m)
    (raw : RawTermDenotes (termCell s.t.scope) e t) :
    m.free = t.freeBound := by
  obtain ⟨tree, value, unfolds, matched, spec⟩ := derived.2.2 _ inside
  have sameMeta := Option.some.inj (md.symm.trans matched)
  subst value
  have sameTree := imageUnfoldUnique unfolds (rawUnfoldsImage read raw)
  rw [spec.1, sameTree, rawImageTreeFree]

private theorem loadedNodeTable {s : parse.Input} {v : ImageProjection}
    (rows : WriterRowsWith s v.rows.registry v.rows) (wf : ArenaWF s.t.scope.packed) :
    (∀ i nd, termCell s.t.scope i = some nd → nodeView nd = v.nodes[i]?) ∧
    ∀ i w, v.nodes[i]? = some w → ∃ nd, termCell s.t.scope i = some nd ∧ nodeView nd = some w := by
  have length : arenaLen s.t.scope.packed = v.nodes.size := by
    simpa [termList, ImageProjection.rows] using congrArg List.length rows.nodes
  have relates (i : Nat) (hi : i < v.nodes.size) :
      (termCell s.t.scope i).bind nodeView = v.nodes[i]? := by
    have read := congrArg (fun (l : List (Option (NodeView Nat))) => l[i]?) rows.nodes
    rw [_root_.Array.getElem?_eq_getElem hi]
    apply Option.some.inj
    simpa only [termList, ImageProjection.rows, List.getElem?_map, List.getElem?_range (length.symm ▸ hi),
      Option.map_some, _root_.Array.getElem?_toList, _root_.Array.getElem?_eq_getElem hi] using read
  refine ⟨?_, ?_⟩
  · intro i nd ndRead
    obtain ⟨p, hp⟩ := termCell_packed ndRead
    have hi : i < v.nodes.size := length ▸ wf.some_lt hp
    simpa only [ndRead, Option.bind_some] using relates i hi
  · intro i w wRead
    have hi : i < v.nodes.size := by
      by_contra outside
      rw [_root_.Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at wRead
      cases wRead
    obtain ⟨nd, read, eq⟩ := Option.bind_eq_some_iff.mp ((relates i hi).trans wRead)
    exact ⟨nd, read, eq⟩

private theorem freeSpecMem {v : _root_.Array (NodeView Nat)} {x i : Nat} :
    (x, i) ∈ freeSpec v ↔ v[i]? = some (.free x) := by
  unfold freeSpec
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, _, eq⟩
    split at eq
    · rename_i val read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact read
    · cases eq
  · intro read
    have hi : i < v.size := by
      by_contra outside
      rw [_root_.Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at read
      cases read
    exact ⟨i, List.mem_range.mpr hi, by rw [read]⟩

private theorem pairWordsFit {s : Slice U32} (w64 : System.Platform.numBits = 64)
    {n : Nat} (h : s.val.length = 2 * n) : s.val.length < Usize.max := by
  have fits := s.property
  rw [usize_max_64 w64] at fits ⊢
  omega

private theorem loadedFreeNames (w64 : System.Platform.numBits = 64)
    {s : parse.Input} {v : ImageProjection}
    (rows : WriterRowsWith s v.rows.registry v.rows) (wf : ArenaWF s.t.scope.packed)
    (old : FreeNamesOK s.t.scope)
    {wire : Slice U32} {n : Nat} (length : wire.val.length = 2 * n)
    (agree : ((List.range n).map fun j => ((wordPair wire j).1.val, (wordPair wire j).2.val)).Perm
      (freeSpec v.nodes))
    {start out : scope_backend.Storage} (empty : start.free_names.data.contents.entries = [])
    (call : scope_backend.Storage.from_image_parts_loop0 wire start 0#usize = .ok out) :
    (∃ cache, out = { start with free_names := cache }) ∧
    ∀ x e, CacheHas out.free_names x 0#u32 0#u32 e ↔ termCell s.t.scope e.val = some (.Free x) := by
  obtain ⟨read, existsNode⟩ := loadedNodeTable rows wf
  let R (x e : U32) := termCell s.t.scope e.val = some (.Free x)
  have functional (x a b : U32) (ha : R x a) (hb : R x b) : a = b :=
    old.unique ha hb
  have pairSpec (j : Nat) (inside : 2 * j + 1 < wire.val.length) :
      wordPair wire j = (wire.val[2 * j]'(by omega), wire.val[2 * j + 1]'inside) := by
    simp only [wordPair, getElem!_pos wire.val (2 * j) (by omega), getElem!_pos wire.val (2 * j + 1) inside]
  have wireRead (j : Nat) (inside : 2 * j + 1 < wire.val.length) :
      R (wire.val[2 * j]'(by omega)) (wire.val[2 * j + 1]'inside) := by
    have hit : ((wordPair wire j).1.val, (wordPair wire j).2.val) ∈ freeSpec v.nodes :=
      agree.mem_iff.mp (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
    rw [pairSpec j inside] at hit
    obtain ⟨node, cell, view⟩ := existsNode _ _ (freeSpecMem.mp hit)
    cases node <;> simp only [nodeView, Option.some.injEq, reduceCtorEq] at view
    case Free x =>
      injection view with equal
      cases UScalar.eq_of_val_eq equal
      exact cell
  obtain ⟨shape, sound, _, complete⟩ := freeNamesPairLoad length (pairWordsFit w64 length) R
    functional wireRead n 0 0#usize start out (by omega) rfl
    (fun _ _ h => (Layered.Check.cache_has_of_empty empty h).elim) call
  refine ⟨shape, fun x e => ⟨sound x e, ?_⟩⟩
  intro reads
  have hit : (x.val, e.val) ∈ freeSpec v.nodes := freeSpecMem.mpr ((read _ _ reads).symm)
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp (agree.mem_iff.mpr hit)
  have inside : 2 * j + 1 < wire.val.length := by have := List.mem_range.mp hj; omega
  rw [pairSpec j inside] at eq
  obtain ⟨sameX, sameE⟩ := Prod.mk.inj eq
  change wire.val[2 * j].val = x.val at sameX
  change wire.val[2 * j + 1].val = e.val at sameE
  have got := complete j inside (Nat.zero_le _)
  rw [UScalar.eq_of_val_eq sameX, UScalar.eq_of_val_eq sameE] at got
  exact got

private theorem packedDecodedFlags {b : ByteArray} {d : Directory} {i : Nat}
    {p : scope_backend.PackedNode} {raw : Array U32 4#usize} {wire : PackedRecord}
    (written : p.to_raw_words = .ok raw)
    (bytes : record b d PACKED_NODES 4 i = some (wordsN raw.val))
    (decoded : decodePacked b d i = some wire) :
    wire.flags = p.flags.val := by
  obtain ⟨header, shape, kind, flags, rng⟩ := rawPackedMeta written
  have valid : (decodePacked b d i).isSome := by rw [decoded]; rfl
  obtain ⟨wide, pad⟩ := rawPackedGuards written bytes valid
  have codeBound : packedKindCode p.kind ≤ 10 := by cases p.kind <;> decide
  have guard : ¬ (p.rng.val = u16Max ∧ (p.u.val / wideBit % 2 = 0 ∨ p.u.val = uAll)) := by
    rintro ⟨rng, low | all⟩
    · exact (wide ((packedRngMax _).mpr rng)).1 ((packedHighBit _).mpr low)
    · exact (wide ((packedRngMax _).mpr rng)).2 ((packedUAll _).mpr all)
  unfold decodePacked at decoded
  simp only [Option.bind_eq_bind, bytes, wordsN, shape, List.map_cons, List.map_nil, idx,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, kind, flags, rng,
    show ¬ packedKindCode p.kind > 10 by omega, guard, ite_false] at decoded
  have residual : packedMetaCheck b d p (packedPayloadCheck b d p) = some wire := by
    cases hp : p.kind <;> simp only [hp, packedKindCode] at decoded
    all_goals
      first
      | simpa only [packedMetaCheck, packedPayloadCheck, hp, packedKindCode, Option.bind_eq_bind] using decoded
      | (have bz : p.b.val = 0 := congrArg UScalar.val (pad (by rw [hp]; trivial))
         simpa only [packedMetaCheck, packedPayloadCheck, hp, packedKindCode,
           Option.bind_eq_bind, bz, ne_eq, not_true_eq_false, ite_false] using decoded)
  have tail : packedPayloadCheck b d p = some wire := by
    unfold packedMetaCheck at residual
    split at residual
    · simp only [Option.bind_eq_bind] at residual
      obtain ⟨mask, _, h⟩ := Option.bind_eq_some_iff.mp residual
      split at h
      · cases h
      · exact h
    · split at residual
      · exact residual
      · split at residual
        · exact residual
        · simp only [Option.bind_eq_bind] at residual
          obtain ⟨mask, _, h⟩ := Option.bind_eq_some_iff.mp residual
          split at h
          · cases h
          · split at h
            · cases h
            · exact h
  unfold packedPayloadCheck at tail
  cases h : p.kind <;> simp only [h, packedKindCode, Option.bind_eq_bind] at tail
  all_goals
    repeat first
      | exact (congrArg PackedRecord.flags (Option.some.inj tail)).symm
      | split at tail
      | cases tail
      | obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail

private theorem saturatedReadFree {b : ByteArray} {d : Directory} {i : Nat}
    {p : scope_backend.PackedNode} {raw : Array U32 4#usize} {md : WireMeta}
    (written : p.to_raw_words = .ok raw)
    (bytes : record b d PACKED_NODES 4 i = some (wordsN raw.val))
    (read : decodeMeta b d i = some md)
    (wide : ¬ p.flags.val / 2 < freeSat) :
    ∃ fb, freeBoundPairs b d = some fb ∧ fb.lookup i = some md.free := by
  unfold decodeMeta at read
  obtain ⟨wp, hw, read⟩ := Option.bind_eq_some_iff.mp read
  have flag := packedDecodedFlags written bytes hw
  simp only [flag, wide, ↓reduceIte, Option.bind_eq_bind] at read
  obtain ⟨bounds, bRead, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨free, fRead, stored⟩ := Option.bind_eq_some_iff.mp read
  have eq : free = md.free := by
    split at stored
    · obtain ⟨_, _, final⟩ := Option.bind_eq_some_iff.mp stored
      exact congrArg WireMeta.free (Option.some.inj final)
    · split at stored
      · exact congrArg WireMeta.free (Option.some.inj stored)
      · split at stored
        · exact congrArg WireMeta.free (Option.some.inj stored)
        · obtain ⟨_, _, final⟩ := Option.bind_eq_some_iff.mp stored
          exact congrArg WireMeta.free (Option.some.inj final)
  exact ⟨bounds, bRead, eq ▸ fRead⟩

private theorem loadedBoundShape {out : scope_backend.Storage} {wire : Slice U32} {n : Nat}
    (wf : ArenaWF out.free_bounds) (len : arenaLen out.free_bounds = n)
    (tail : out.free_tail.val = []) (base : out.base_len = 0#usize)
    (cells : ∀ i < n, arenaCell out.free_bounds i = some (boundPair wire i))
    (valid : freeBoundsOK (termLen out)
      ((List.range n).map fun i => ((wordPair wire i).1.val, (wordPair wire i).2.val)) = true) :
    FreeBoundsOK out := by
  obtain ⟨ordered, entries⟩ := freeBoundsWireSpec valid
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [base]; exact Nat.zero_le _, ?_⟩
  · intro i j a b ij ha hb
    have hi : i < n := len ▸ wf.some_lt ha
    have hj : j < n := len ▸ wf.some_lt hb
    rw [cells i hi] at ha
    rw [cells j hj] at hb
    cases Option.some.inj ha
    cases Option.some.inj hb
    have h := List.pairwise_iff_getElem.mp ordered i j (by simpa) (by simpa) ij
    simp only [List.getElem_map, List.getElem_range] at h
    exact h
  · intro i a ha
    have hi : i < n := len ▸ wf.some_lt ha
    rw [cells i hi] at ha
    cases Option.some.inj ha
    exact (entries _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).1
  all_goals intro h; exact (h tail).elim

private theorem listLookupMember {α β : Type} [BEq α] [LawfulBEq α]
    {pairs : List (α × β)} {a : α} {b : β}
    (h : pairs.lookup a = some b) : (a, b) ∈ pairs := by
  induction pairs with
  | nil => cases h
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    by_cases eq : a = k
    · subst k
      simp only [List.lookup, beq_self_eq_true, ↓reduceIte] at h
      cases Option.some.inj h
      exact List.mem_cons_self
    · have diff : (a == k) = false := Bool.eq_false_iff.mpr (fun x => eq (eq_of_beq x))
      simp only [List.lookup, diff, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem loadedSaturatedRead {src : parse.Input} {out : scope_backend.Storage}
    {d : Directory} {b : ByteArray} {fmt : ImageFormat} {v : ImageProjection} {boot : List UInt8}
    {wire : Slice U32} {n : Nat}
    (sections : WriterSectionsAgree src b d boot) (directory : loadDirectory fmt b = .ok d)
    (projection : decodeProjection fmt b = some v) (derived : DerivedAgree fmt b v)
    (rows : WriterRowsWith src v.rows.registry v.rows)
    (old : TermStoreOK src.t.u.levels src.t.scope)
    (rep : freeBoundPairs b d = some ((List.range n).map
      fun j => ((wordPair wire j).1.val, (wordPair wire j).2.val)))
    (wf : ArenaWF out.free_bounds) (shape : FreeBoundsOK out) (tail : out.free_tail.val = [])
    (cells : ∀ i < n, arenaCell out.free_bounds i = some (boundPair wire i)) :
    ∀ e p, arenaCell src.t.scope.packed e.val = some p → ¬ inlineFree p < scope_backend.FREE_SAT →
      ∀ f, scope_backend.Storage.free_slow src.t.scope e = .ok f →
        scope_backend.Storage.free_slow out e = .ok f := by
  intro e p pCell saturated f sourceRead
  obtain ⟨fb, _, _, nodes, metadata⟩ := imageMetaFields directory projection
  have inside := old.store.packed.some_lt pCell
  have wireInside : e.val < d.countOf PACKED_NODES := sections.countPacked.symm ▸ inside
  have projected : e.val < v.nodes.size := (decodeAll_get nodes).1.symm ▸ wireInside
  obtain ⟨raw, read⟩ := old.decodes e inside
  obtain ⟨correct, hCorrect, correctVal, _⟩ := (old.cells e p raw pCell read).freeSat saturated
  have fVal : f.val = raw.freeBound := by cases Result.ok_injective (sourceRead.symm.trans hCorrect); exact correctVal
  obtain ⟨_, md, _, atMeta, _⟩ := derived.2.1.2.2 _ projected
  have metaRead : decodeMeta b d e.val = some md :=
    ((decodeAll_get metadata).2 e.val wireInside).trans atMeta
  have free := exactFreeFromImage derived.2.1 (loadedNodeTable rows old.store.packed).1 projected atMeta read
  obtain ⟨words, wrote⟩ := packedRawWriter p
  have divSat : ¬ p.flags.val / 2 < freeSat := by
    intro h
    apply saturated
    change (inlineFree p).val < scope_backend.FREE_SAT.val
    unfold inlineFree
    rw [free_shift_val, UScalar.val, UScalar.wrapping_shr_UScalar_bv_eq]
    rw [free_sat_val]
    change (p.flags.bv.ushiftRight 1).toNat < freeSat
    have shift : (p.flags.bv.ushiftRight 1).toNat = p.flags.bv.toNat >>> (1 : Nat) :=
      BitVec.toNat_ushiftRight p.flags.bv 1
    rw [shift, Nat.shiftRight_eq_div_pow]
    exact h
  obtain ⟨_, pairs, hread⟩ := saturatedReadFree wrote
    (sections.packed e.val inside p words pCell wrote) metaRead divSat
  rw [rep] at pairs
  cases Option.some.inj pairs
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp (listLookupMember hread)
  have hi := List.mem_range.mp hj
  obtain ⟨key, value⟩ := Prod.mk.inj eq
  have bound : boundId (boundPair wire j) = e.val := key
  have atValue : (boundPair wire j).val.getD 1 0#u32 = f :=
    UScalar.eq_of_val_eq (value.trans (free.trans fVal.symm))
  exact freeSlowOfMappedBound wf shape tail (cells j hi) bound atValue

private theorem loadedCacheEmpty {c : verified_cache.Cache}
    (call : verified_cache.Cache.Insts.CoreDefaultDefault.default = .ok c) :
    c.data.contents.entries = [] := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default at call
  obtain ⟨hm, default, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at default
  obtain ⟨_, _, default⟩ := bind_eq_ok default
  cases Result.ok_injective default
  rfl

private theorem loadedScopeDefault {s : scope_backend.Storage}
    (call : scope_backend.Storage.Insts.CoreDefaultDefault.default = .ok s) :
    InMemoryArenaWF s.free_bounds ∧ arenaLen s.free_bounds = 0 ∧ s.free_bounds.leases = 0#usize ∧
    s.free_tail.val = [] ∧ s.base_len = 0#usize ∧ s.values.val = [] ∧
    s.free_names.data.contents.entries = [] ∧ s.abstract_cache.data.contents.entries = [] ∧
    s.subst_cache.data.contents.entries = [] ∧ s.block_cache.data.contents.entries = [] := by
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨b, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨names, nm, call⟩ := bind_eq_ok call
  obtain ⟨substCache, sc, call⟩ := bind_eq_ok call
  obtain ⟨abstractCache, ac, call⟩ := bind_eq_ok call
  obtain ⟨block, bc, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at made
  simp only [lift, Std.bind_ok] at made
  cases Result.ok_injective made
  have len : arenaLen (⟨alloc.sync.Arc.new ⟨alloc.vec.Vec.new _, 0#usize, none⟩,
      alloc.vec.Vec.new _, false, 0#usize⟩ : verified_arena.Arena (Array U32 2#usize)) = 0 := by
    simp [arenaLen, alloc.sync.Arc.new, alloc.vec.Vec.new]
  exact ⟨⟨rfl, rfl, by rw [len]; exact Nat.zero_le _⟩, len, rfl, rfl, rfl, rfl,
    loadedCacheEmpty nm, loadedCacheEmpty ac, loadedCacheEmpty sc, loadedCacheEmpty bc⟩

private structure LoadedScopeFacts (src : parse.Input) (s : scope_backend.Storage)
    (packed : verified_arena.Arena scope_backend.PackedNode)
    (extra : verified_arena.Arena (Array U32 2#usize))
    (args : verified_arena.Arena U32) (masks : verified_arena.Arena U64)
    (nats : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint))
    (strs : verified_arena.Arena (alloc.sync.Arc String)) (hints : hint_index.HintIndex) : Prop where
  packed_eq : s.packed = packed
  extra_eq : s.extra = extra
  args_eq : s.level_args = args
  masks_eq : s.wide_masks = masks
  nats_eq : s.nats = nats
  strs_eq : s.strs = strs
  hints_eq : s.hints.packed = some hints
  hints_default : scope_backend.TermHints.Insts.CoreDefaultDefault.default =
    .ok { s.hints with packed := none }
  bounds_wf : InMemoryArenaWF s.free_bounds
  bounds_unleased : s.free_bounds.leases = 0#usize
  bounds : FreeBoundsOK s
  bound_reads : ∀ (e : U32) (p : scope_backend.PackedNode),
     arenaCell src.t.scope.packed e.val = some p → ¬ inlineFree p < scope_backend.FREE_SAT →
     ∀ f, scope_backend.Storage.free_slow src.t.scope e = .ok f →
       scope_backend.Storage.free_slow s e = .ok f
  names : ∀ v id, CacheHas s.free_names v 0#u32 0#u32 id ↔ termCell src.t.scope id.val = some (.Free v)
  abstract_empty : s.abstract_cache.data.contents.entries = []
  subst_empty : s.subst_cache.data.contents.entries = []
  block_empty : s.block_cache.data.contents.entries = []
  values_empty : s.values.val = []

private theorem loadedScopeFacts (w64 : System.Platform.numBits = 64)
    {src : parse.Input} {all : Slice U8} {d : Directory} {fmt : ImageFormat}
    {img : flat.Image} {v : ImageProjection} {boot : List UInt8}
    {s : scope_backend.Storage} {packed : verified_arena.Arena scope_backend.PackedNode}
    {extra : verified_arena.Arena (Array U32 2#usize)}
    {args : verified_arena.Arena U32} {masks : verified_arena.Arena U64}
    {nats : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {strs : verified_arena.Arena (alloc.sync.Arc String)} {hints : hint_index.HintIndex}
    {names bounds : Slice U32}
    (image : Loaded all d img) (directory : loadDirectory fmt (bytesOf all) = .ok d)
    (projection : decodeProjection fmt (bytesOf all) = some v)
    (derived : DerivedAgree fmt (bytesOf all) v)
    (rows : WriterRowsWith src v.rows.registry v.rows)
    (sections : WriterSectionsAgree src (bytesOf all) d boot)
    (source : StoreOK src.t.u.levels src.t.scope)
    (packedRead : ArenaReads src.t.scope.packed packed)
    (namesRead : flat.Image.u32s img flat.FREE_NAMES = .ok names)
    (boundsRead : flat.Image.u32s img flat.FREE_BOUNDS = .ok bounds)
    (call : scope_backend.Storage.from_image_parts packed extra args masks nats strs hints names bounds =
      .ok (.Ok s)) :
    LoadedScopeFacts src s packed extra args masks nats strs hints := by
  have fn : Kernel.flat.FREE_NAMES.val = FREE_NAMES := by simp [Kernel.flat.FREE_NAMES, FREE_NAMES]
  have fb : Kernel.flat.FREE_BOUNDS.val = FREE_BOUNDS := by simp [Kernel.flat.FREE_BOUNDS, FREE_BOUNDS]
  obtain ⟨nameLen, nameWire⟩ := loadedPairWords image (by rw [fn]; decide)
    (by rw [fn]; decide) (by rw [fn]; decide) namesRead
  obtain ⟨boundLen, boundWire⟩ := loadedPairWords image (by rw [fb]; decide)
    (by rw [fb]; decide) (by rw [fb]; decide) boundsRead
  rw [fn] at nameLen nameWire
  rw [fb] at boundLen boundWire
  have nameWire' : freeNamePairs (bytesOf all) d = some
      ((List.range (d.countOf FREE_NAMES)).map fun j => ((wordPair names j).1.val, (wordPair names j).2.val)) := by
    unfold freeNamePairs
    convert nameWire using 2
    funext j
    cases u32At (bytesOf all) d FREE_NAMES (2 * j) <;>
      cases u32At (bytesOf all) d FREE_NAMES (2 * j + 1) <;> rfl
  have boundWire' : freeBoundPairs (bytesOf all) d = some
      ((List.range (d.countOf FREE_BOUNDS)).map fun j => ((wordPair bounds j).1.val, (wordPair bounds j).2.val)) := by
    unfold freeBoundPairs
    convert boundWire using 2
    funext j
    cases u32At (bytesOf all) d FREE_BOUNDS (2 * j) <;>
      cases u32At (bytesOf all) d FREE_BOUNDS (2 * j + 1) <;> rfl
  obtain ⟨hd, hdRead, _, _, _, _, _, _, _, _, _, freeRows, freeRead, freePerm⟩ := derived.1
  cases Except.ok.inj (hdRead.symm.trans directory)
  rw [nameWire'] at freeRead
  cases Option.some.inj freeRead
  unfold scope_backend.Storage.from_image_parts at call
  obtain ⟨packedLen, _, call⟩ := bind_eq_ok call
  obtain ⟨th, madeHints, call⟩ := bind_eq_ok call
  obtain ⟨init, madeInit, call⟩ := bind_eq_ok call
  obtain ⟨start, loadNames, loadBounds⟩ := bind_eq_ok call
  obtain ⟨defaultBound, defaultLen, noBoundLease, noTail, zeroBase, noVals, noNames,
    noAbstract, noSubst, noBlock⟩ := loadedScopeDefault madeInit
  let seed : scope_backend.Storage := { init with
    packed := packed
    extra := extra
    level_args := args
    wide_masks := masks
    nats := nats
    strs := strs
    hints := th }
  have loadNames' : scope_backend.Storage.from_image_parts_loop0 names seed 0#usize = .ok start := loadNames
  obtain ⟨⟨nameCache, eqStart⟩, namesOK⟩ := loadedFreeNames w64 rows source.terms.store.packed
    source.freeNames nameLen freePerm (start := seed) noNames loadNames'
  have startLen : arenaLen start.free_bounds = 0 := by rw [eqStart]; exact defaultLen
  have stepRoom : arenaLen start.free_bounds + d.countOf FREE_BOUNDS ≤ Usize.max := by
    have length := bounds.property
    omega
  obtain ⟨⟨boundArena, eqFinal⟩, memory, lease, _, count, cell⟩ := freeBoundsPairLoad
    boundLen (pairWordsFit w64 boundLen) packedLen (d.countOf FREE_BOUNDS) 0 0#usize start s none
    (by omega) rfl (by rw [eqStart]; exact defaultBound) stepRoom loadBounds
  have sz : arenaLen s.free_bounds = d.countOf FREE_BOUNDS := by simpa only [startLen, Nat.zero_add] using count
  have readCell : ∀ i < d.countOf FREE_BOUNDS, arenaCell s.free_bounds i = some (boundPair bounds i) := by
    intro i hi
    simpa only [startLen, Nat.zero_add, Nat.sub_zero] using cell i (Nat.zero_le _) hi
  have emptyTail : s.free_tail.val = [] := by rw [eqFinal, eqStart]; exact noTail
  have base : s.base_len = 0#usize := by rw [eqFinal, eqStart]; exact zeroBase
  have termCount : termLen s = d.countOf PACKED_NODES := by
    change arenaLen s.packed = _
    rw [eqFinal, eqStart]
    exact packedRead.len.trans sections.countPacked.symm
  obtain ⟨fb' , fbRead, valid, _, _⟩ := imageMetaFields directory projection
  rw [boundWire'] at fbRead
  cases Option.some.inj fbRead
  rw [← termCount] at valid
  have shape := loadedBoundShape (ArenaWF.of_inMemory memory) sz emptyTail base readCell valid
  have hintsMade : th.packed = some hints ∧
      scope_backend.TermHints.Insts.CoreDefaultDefault.default = .ok { th with packed := none } := by
    unfold scope_backend.TermHints.from_packed at madeHints
    simp only [lift, alloc.sync.Arc.new, Std.bind_ok] at madeHints
    obtain ⟨_, made, madeHints⟩ := bind_eq_ok madeHints
    cases Result.ok_injective madeHints
    unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at made
    obtain ⟨_, _, rest⟩ := bind_eq_ok made
    obtain ⟨_, _, rest⟩ := bind_eq_ok rest
    cases Result.ok_injective rest
    exact ⟨rfl, made⟩
  refine ⟨by rw [eqFinal, eqStart], by rw [eqFinal, eqStart], by rw [eqFinal, eqStart],
    by rw [eqFinal, eqStart], by rw [eqFinal, eqStart], by rw [eqFinal, eqStart],
    by rw [eqFinal, eqStart]; exact hintsMade.1,
    by rw [eqFinal, eqStart]; exact hintsMade.2, memory, ?_, shape, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lease, eqStart]; exact noBoundLease
  · exact loadedSaturatedRead sections directory projection derived rows source.terms
      boundWire' (ArenaWF.of_inMemory memory) shape emptyTail readCell
  · rw [eqFinal]; exact namesOK
  · rw [eqFinal, eqStart]; exact noAbstract
  · rw [eqFinal, eqStart]; exact noSubst
  · rw [eqFinal, eqStart]; exact noBlock
  · rw [eqFinal, eqStart]; exact noVals

/-! ### Loader representation -/

private theorem fromImageTermStore {u u' : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} (old : TermStoreOK u s) (levels : ArenaReads u u')
    (packed : ArenaReads s.packed s'.packed)
    (extra : ArenaReads s.extra s'.extra)
    (args : ArenaReads s.level_args s'.level_args)
    (masks : ArenaReads s.wide_masks s'.wide_masks)
    (nats : ArenaReads s.nats s'.nats) (strs : ArenaReads s.strs s'.strs)
    (bounds : ArenaWF s'.free_bounds) (boundShape : FreeBoundsOK s')
    (boundReads : ∀ (e : U32) (p : scope_backend.PackedNode),
      arenaCell s.packed e.val = some p → ¬ inlineFree p < scope_backend.FREE_SAT →
      ∀ f, scope_backend.Storage.free_slow s e = .ok f → scope_backend.Storage.free_slow s' e = .ok f) :
    TermStoreOK u' s' ∧ termCell s' = termCell s := by
  have cells : termCell s' = termCell s := by
    funext j
    simp only [Leap.EndStatement.termCell, Leap.EndStatement.constLevels,
      packed.cell, extra.cell, args.cell, nats.cell, strs.cell]
  have length : termLen s' = termLen s := packed.len
  have wf := old.store
  have wf' : TermStoreWF s' :=
    ⟨packed.wf wf.packed, extra.wf wf.extra, args.wf wf.level_args, masks.wf wf.wide_masks,
      nats.wf wf.nats, strs.wf wf.strs, bounds,
      packed.len.symm ▸ wf.packedBound,
      by rw [extra.len, packed.len]; exact wf.extraLe,
      by rw [nats.len, packed.len]; exact wf.natsLe,
      by rw [strs.len, packed.len]; exact wf.strsLe,
      args.len.symm ▸ wf.levelArgsBound, masks.len.symm ▸ wf.wideMasksBound⟩
  refine ⟨⟨levels.wf old.levelsWF, wf', ?_, ?_, ?_, ?_, boundShape⟩, cells⟩
  · intro e inside
    rw [cells]
    exact old.decodes e (length ▸ inside)
  · intro e p raw cell denotes
    rw [packed.cell] at cell
    rw [cells] at denotes
    have metaOK := old.cells e p raw cell denotes
    refine { metaOK with
      freeSat := ?_
      wideBound := ?_
      mask := ?_
      poly := fun h => by rw [levels.cell]; exact metaOK.poly h
    }
    · intro sat
      obtain ⟨f, read, value, large⟩ := metaOK.freeSat sat
      exact ⟨f, boundReads e p cell sat f read, value, large⟩
    · intro lim
      rw [masks.cell]
      exact metaOK.wideBound lim
    · exact fun lim => (metaOK.mask lim).mono (fun i x v => by rw [masks.cell]; exact v)
  · intro e n present
    rw [cells] at present
    rw [levels.len]
    exact old.levelsIn e n present
  · intro tail
    have finishes := boundShape.tailEnd tail
    omega

private theorem fromImageStore {u u' : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} (old : StoreOK u s) (levels : ArenaReads u u')
    (packed : ArenaReads s.packed s'.packed)
    (extra : ArenaReads s.extra s'.extra)
    (args : ArenaReads s.level_args s'.level_args)
    (masks : ArenaReads s.wide_masks s'.wide_masks)
    (nats : ArenaReads s.nats s'.nats) (strs : ArenaReads s.strs s'.strs)
    (bounds : ArenaWF s'.free_bounds) (boundShape : FreeBoundsOK s')
    (boundReads : ∀ (e : U32) (p : scope_backend.PackedNode),
      arenaCell s.packed e.val = some p → ¬ inlineFree p < scope_backend.FREE_SAT →
      ∀ f, scope_backend.Storage.free_slow s e = .ok f → scope_backend.Storage.free_slow s' e = .ok f)
    (names : ∀ v id, CacheHas s'.free_names v 0#u32 0#u32 id ↔ termCell s id.val = some (.Free v))
    (abstract : s'.abstract_cache.data.contents.entries = [])
    (subst : s'.subst_cache.data.contents.entries = [])
    (block : s'.block_cache.data.contents.entries = [])
    (values : s'.values.val = []) :
    StoreOK u' s' ∧ termCell s' = termCell s := by
  obtain ⟨terms, cells⟩ :=
    fromImageTermStore old.terms levels packed extra args masks nats strs bounds boundShape boundReads
  refine ⟨⟨terms, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, cells⟩
  · intro v id cached
    rw [cells]
    exact (names v id).mp cached
  · intro id v present
    rw [cells] at present
    exact (names v id).mpr present
  · exact fun _ _ _ _ got => (cache_has_of_empty abstract got).elim
  · exact fun _ _ _ _ got => (cache_has_of_empty subst got).elim
  · exact fun _ _ _ got => (cache_has_of_empty block got).elim
  · intro j mem
    rw [values] at mem
    cases mem

private theorem loadedNameRep {src out : env.Environment}
    (old : PackedNameKeysOK src)
    (names : ArenaReads src.names out.names) (keys : ArenaReads src.name_keys out.name_keys)
    (nameSound : ∀ q n, nameGet out q = .ok (some n) → arenaCell out.names n.val = some q)
    (internSound : ∀ q n, internGet out q = .ok (some n) → arenaCell out.name_keys n.val = some q)
    (internComplete : ∀ i q, arenaCell out.name_keys i = some q →
      ∃ n : U32, n.val = i ∧ internGet out q = .ok (some n))
    (nameComplete : ∀ i q, arenaCell out.names i = some q →
      ∃ n : U32, nameGet out q = .ok (some n)) :
    PackedNameKeysOK out := by
  obtain ⟨⟨oldNames, oldKeys, len, root, rootDisplay, _, _, _, display⟩,
    strParent, numParent, utf8, _⟩ := old.keys
  have wfNames := names.wf oldNames
  have wfKeys := keys.wf oldKeys
  have tables : NameTablesOK out := by
    refine ⟨wfNames, wfKeys, by rwa [names.len, keys.len], by rwa [keys.cell], by rwa [names.cell],
      nameSound, internSound, internComplete, ?_⟩
    intro i k nonroot atKey
    rw [keys.cell] at atKey
    obtain ⟨d, format, found⟩ := display i k nonroot atKey
    exact ⟨d, (keyDisplay_agree oldNames wfNames (names.vals oldNames) _).trans format,
      by rwa [names.cell]⟩
  refine ⟨⟨tables, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i p s h => strParent i p s (by rwa [keys.cell] at h)
  · exact fun i p k h => numParent i p k (by rwa [keys.cell] at h)
  · exact fun i p s h => utf8 i p s (by rwa [keys.cell] at h)
  · intro sp fixed n q denotes named
    obtain ⟨m, hm⟩ := nameComplete n.val q named
    rwa [Layered.Session.spelling_of_mapped tables fixed denotes named hm] at hm
  · exact fun i q h => old.displayUtf8 i q (by rwa [names.cell] at h)

private theorem cellsOfWriterTable {T V : Type} (cell : Nat → Option T) (n : Nat)
    (view : T → Option V) (vals : _root_.Array V)
    (table : ((List.range n).map cell).map (·.bind view) = vals.toList.map some) :
    ∀ (i : Nat) (hi : i < vals.size), (cell i).bind view = some (vals[i]'hi) := by
  have count := congrArg List.length table
  simp only [List.length_map, List.length_range, _root_.Array.length_toList] at count
  intro i hi
  have inside : i < n := count.symm ▸ hi
  have read := congrArg (fun (l : List (Option V)) => l[i]?) table
  simp only [List.getElem?_map, List.getElem?_range inside, Option.map_some,
    _root_.Array.getElem?_toList, _root_.Array.getElem?_eq_getElem hi] at read
  exact Option.some.inj read

private theorem extendingBaseOfLoaded {src inp : parse.Input} {img : flat.Image} {boot : List UInt8}
    {all : Slice U8} {fmt : ImageFormat} {d : Directory} {v : ImageProjection}
    (image : Loaded all d img)
    (decoded : decodeProjection fmt (bytesOf all) = some v)
    (derived : DerivedAgree fmt (bytesOf all) v)
    (tables : EncoderTablesOK (bytesOf all) d v)
    (rows : WriterRowsWith src v.rows.registry v.rows)
    (sections : WriterSectionsAgree src (bytesOf all) d boot)
    (packed : ArenaReads src.t.scope.packed inp.t.scope.packed)
    (extra : ArenaReads src.t.scope.extra inp.t.scope.extra)
    (args : ArenaReads src.t.scope.level_args inp.t.scope.level_args)
    (wide : ArenaReads src.t.scope.wide_masks inp.t.scope.wide_masks)
    (nats : ArenaReads src.t.scope.nats inp.t.scope.nats)
    (strs : ArenaReads src.t.scope.strs inp.t.scope.strs)
    (levels : ArenaReads src.t.u.levels inp.t.u.levels)
    (names : ArenaReads src.env.names inp.env.names)
    (keys : ArenaReads src.env.name_keys inp.env.name_keys)
    (nodes : termCell inp.t.scope = termCell src.t.scope)
    (decls : ∃ fa, inp.env.decls.flat = some fa ∧ fa.entries.len.val = d.countOf DECLS ∧
      ∀ i : Usize, ∀ h : i.val < v.decls.size,
        ∃ k x, k.val = (v.decls[i.val]'h).name ∧ declK (v.decls[i.val]'h) = some x ∧
          BaseUncached DeclInst fa.entries i (k, x)) : ExtendingBaseOK inp img := by
  refine ⟨{
    all := all
    baseFmt := fmt
    baseDir := d
    baseV := v
    loaded := image
    decoded := decoded
    derived := derived
    tables := tables
    packedLe := by rw [packed.len, sections.countPacked]
    extraLe := by rw [extra.len, sections.countExtra]
    levelArgsLe := by rw [args.len, sections.countLevelArgs]
    wideMasksLe := by rw [wide.len, sections.countWideMasks]
    natsLe := by rw [nats.len, sections.countNats]
    strsLe := by rw [strs.len, sections.countStrs]
    levelsLe := by rw [levels.len, sections.countLevels]
    namesLe := by rw [names.len, sections.countNames]
    prefixKeys := by simp only [keys.cell]; exact cellsOfWriterTable _ _ _ _ rows.keys
    prefixDisplay := by simp only [names.cell]; exact cellsOfWriterTable _ _ _ _ rows.display
    prefixLevels := ?_
    prefixNodes := by simp only [nodes]; exact cellsOfWriterTable _ _ _ _ rows.nodes
    prefixPacked := ?_
    prefixExtra := ?_
    prefixLevelArgs := ?_
    prefixWideMasks := ?_
    prefixNats := ?_
    prefixStrs := ?_
    declsFlat := decls
  }⟩
  · intro i hi
    rw [levels.cell]
    have bindMap (o : Option level_ast.Univ) :
        (o.bind fun x => some (levelView x)) = o.map levelView := by cases o <;> rfl
    have h := cellsOfWriterTable (arenaCell src.t.u.levels) (arenaLen src.t.u.levels)
      (fun x => some (levelView x)) v.levels
      (by simpa only [bindMap, arenaList, ImageProjection.rows] using rows.levels) i hi
    simpa only [bindMap] using h
  · intro i hi p w read raw
    exact sections.packed i (by rwa [← sections.countPacked]) p w (by rwa [packed.cell] at read) raw
  · intro i hi x read
    exact sections.extra i (by rwa [← sections.countExtra]) x (by rwa [extra.cell] at read)
  · intro i hi x read
    exact sections.levelArgs i (by rwa [← sections.countLevelArgs]) x (by rwa [args.cell] at read)
  · intro i hi x read
    exact sections.wideMasks i (by rwa [← sections.countWideMasks]) x (by rwa [wide.cell] at read)
  · intro i hi x read
    exact sections.nats i (by rwa [← sections.countNats]) x (by rwa [nats.cell] at read)
  · intro i hi x read
    exact sections.strs i (by rwa [← sections.countStrs]) x (by rwa [strs.cell] at read)

private theorem fromImageCalls {img : flat.Image} {s : parse.Input} {threads : NonZeroUsize}
    (call : snapshot.thaw.from_image img threads = .ok (.Ok s)) :
    ∃ (init : parse.Input) (terms : term.Terms) (scope : scope_backend.Storage)
      (levels : verified_arena.Arena level_ast.Univ) (levelMap : verified_interner.Interner level_ast.Univ U32)
      (names : verified_arena.Arena (alloc.sync.Arc Str))
      (keys : verified_arena.Arena env.NameKey) (ev : env.Environment)
      (packed : verified_arena.Arena scope_backend.PackedNode)
      (extra : verified_arena.Arena (Array U32 2#usize))
      (args : verified_arena.Arena U32) (masks : verified_arena.Arena U64)
      (nats : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint))
      (strs : verified_arena.Arena (alloc.sync.Arc String))
      (hints : hint_index.HintIndex) (freeNames freeBounds : Slice U32)
      (levelTable : storage.Map level_ast.Univ U32)
      (displayTable : storage.Map (alloc.sync.Arc Str) U32)
      (nameTable : storage.Map env.NameKey U32) (decls : storage.Map U32 (alloc.sync.Arc env.Decl)),
      parse.Input.new threads = .ok init ∧ term.Terms.new = .ok terms ∧
      ImageArena scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord img flat.PACKED_NODES packed ∧
      ImageArena ArrayU322.Insts.Leap_kernelStoragePageRecord img flat.EXTRA extra ∧
      ImageArena U32.Insts.Leap_kernelStoragePageRecord img flat.LEVEL_ARGS args ∧
      ImageArena U64.Insts.Leap_kernelStoragePageRecord img flat.WIDE_MASKS masks ∧
      ImageArena alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord img flat.NATS nats ∧
      ImageArena alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord img flat.STRS strs ∧
      hint_index.HintIndex.new img = .ok hints ∧
      ImageArena level_ast.Univ.Insts.Leap_kernelStoragePageRecord img flat.LEVELS levels ∧
      flat.Image.u32s img flat.FREE_NAMES = .ok freeNames ∧
      flat.Image.u32s img flat.FREE_BOUNDS = .ok freeBounds ∧
      scope_backend.Storage.from_image_parts packed extra args masks nats strs hints freeNames freeBounds =
        .ok (.Ok scope) ∧
      ImageArena alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord img flat.NAMES names ∧
      ImageArena env.NameKey.Insts.Leap_kernelStoragePageRecord img flat.NAMES keys ∧
      ImageHashMap PairUnivU32.Insts.Leap_kernelStoragePageRecord level_ast.Univ.Insts.CoreHashHash
        level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash img
        flat.LEVELS flat.LEVEL_TABLE levelTable ∧
      ImageHashMap PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash img flat.NAMES flat.DISPLAY_TABLE displayTable ∧
      ImageHashMap PairNameKeyU32.Insts.Leap_kernelStoragePageRecord env.NameKey.Insts.CoreHashHash
        env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.Leap_kernelStorageStableHash img
        flat.NAMES flat.NAME_TABLE nameTable ∧
      verified_interner.Interner.from_base level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
        level_ast.Univ.Insts.Leap_kernelStorageStableHash levelTable = .ok levelMap ∧
      ImageDenseMap img decls ∧
      env.Environment.from_loaded names keys displayTable nameTable decls = .ok ev ∧
      parse.views.Input.refresh_context
        { init with t := { terms with scope := scope, u := { levels := levels, map := levelMap } }
                    env := ev, count := img.count } false = .ok s := by
  simp only [snapshot.thaw.from_image, lift, alloc.sync.Arc.clone, alloc.sync.Arc.deref, Std.bind_ok] at call
  obtain ⟨npacked, countpacked, call⟩ := bind_eq_ok call
  obtain ⟨bpacked, basepacked, call⟩ := bind_eq_ok call
  obtain ⟨packed, arenapacked, call⟩ := bind_eq_ok call
  obtain ⟨nextra, countextra, call⟩ := bind_eq_ok call
  obtain ⟨bextra, baseextra, call⟩ := bind_eq_ok call
  obtain ⟨extra, arenaextra, call⟩ := bind_eq_ok call
  obtain ⟨nargs, countargs, call⟩ := bind_eq_ok call
  obtain ⟨bargs, baseargs, call⟩ := bind_eq_ok call
  obtain ⟨args, arenaargs, call⟩ := bind_eq_ok call
  obtain ⟨nmasks, countmasks, call⟩ := bind_eq_ok call
  obtain ⟨bmasks, basemasks, call⟩ := bind_eq_ok call
  obtain ⟨masks, arenamasks, call⟩ := bind_eq_ok call
  obtain ⟨nnats, countnats, call⟩ := bind_eq_ok call
  obtain ⟨bnats, basenats, call⟩ := bind_eq_ok call
  obtain ⟨nats, arenanats, call⟩ := bind_eq_ok call
  obtain ⟨nstrs, countstrs, call⟩ := bind_eq_ok call
  obtain ⟨bstrs, basestrs, call⟩ := bind_eq_ok call
  obtain ⟨strs, arenastrs, call⟩ := bind_eq_ok call
  obtain ⟨hints, hHints, call⟩ := bind_eq_ok call
  obtain ⟨nlevels, countlevels, call⟩ := bind_eq_ok call
  obtain ⟨blevels, baselevels, call⟩ := bind_eq_ok call
  obtain ⟨levels, arenalevels, call⟩ := bind_eq_ok call
  obtain ⟨nlevelTable, levelCount, call⟩ := bind_eq_ok call
  obtain ⟨blevelTable, levelBase, call⟩ := bind_eq_ok call
  obtain ⟨levelSlots, levelSlotsRead, call⟩ := bind_eq_ok call
  obtain ⟨levelTable, levelMapRead, call⟩ := bind_eq_ok call
  obtain ⟨terms, ht, call⟩ := bind_eq_ok call
  obtain ⟨freeNames, hfn, call⟩ := bind_eq_ok call
  obtain ⟨freeBounds, hfb, call⟩ := bind_eq_ok call
  obtain ⟨r, hr, call⟩ := bind_eq_ok call
  cases r with
  | Err err => cases Result.ok_injective call
  | Ok sc =>
    obtain ⟨levelMap, hlm, call⟩ := bind_eq_ok call
    obtain ⟨nnames, countnames, call⟩ := bind_eq_ok call
    obtain ⟨bnames, basenames, call⟩ := bind_eq_ok call
    obtain ⟨names, arenanames, call⟩ := bind_eq_ok call
    obtain ⟨nkeys, countkeys, call⟩ := bind_eq_ok call
    obtain ⟨bkeys, basekeys, call⟩ := bind_eq_ok call
    obtain ⟨keys, arenakeys, call⟩ := bind_eq_ok call
    obtain ⟨ndisplayTable, displayCount, call⟩ := bind_eq_ok call
    obtain ⟨bdisplayTable, displayBase, call⟩ := bind_eq_ok call
    obtain ⟨displaySlots, displaySlotsRead, call⟩ := bind_eq_ok call
    obtain ⟨displayTable, displayMapRead, call⟩ := bind_eq_ok call
    obtain ⟨nnameTable, nameCount, call⟩ := bind_eq_ok call
    obtain ⟨bnameTable, nameBase, call⟩ := bind_eq_ok call
    obtain ⟨nameSlots, nameSlotsRead, call⟩ := bind_eq_ok call
    obtain ⟨nameTable, nameMapRead, call⟩ := bind_eq_ok call
    obtain ⟨nd, declCount, call⟩ := bind_eq_ok call
    obtain ⟨bd, declBase, call⟩ := bind_eq_ok call
    obtain ⟨ixd, declIndex, call⟩ := bind_eq_ok call
    obtain ⟨decls, declMap, call⟩ := bind_eq_ok call
    obtain ⟨init, hi, call⟩ := bind_eq_ok call
    obtain ⟨ev, he, call⟩ := bind_eq_ok call
    obtain ⟨out, hc, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨init, terms, sc, levels, levelMap, names, keys, ev, packed, extra, args, masks,
      nats, strs, hints, freeNames, freeBounds, levelTable, displayTable, nameTable, decls, hi, ht,
      ⟨_, _, countpacked, basepacked, arenapacked⟩, ⟨_, _, countextra, baseextra, arenaextra⟩,
      ⟨_, _, countargs, baseargs, arenaargs⟩, ⟨_, _, countmasks, basemasks, arenamasks⟩,
      ⟨_, _, countnats, basenats, arenanats⟩, ⟨_, _, countstrs, basestrs, arenastrs⟩, hHints,
      ⟨_, _, countlevels, baselevels, arenalevels⟩, hfn, hfb, hr,
      ⟨_, _, countnames, basenames, arenanames⟩, ⟨_, _, countkeys, basekeys, arenakeys⟩,
      ⟨_, _, _, levelCount, levelBase, levelSlotsRead, levelMapRead⟩,
      ⟨_, _, _, displayCount, displayBase, displaySlotsRead, displayMapRead⟩,
      ⟨_, _, _, nameCount, nameBase, nameSlotsRead, nameMapRead⟩, hlm,
      ⟨nd, bd, ixd, declCount, declBase, declIndex, declMap⟩, he, hc⟩



/-- Successful flat loading retains the producer's declaration and arena relations.
The bootstrap registry is restored on top of these physical tables. -/
private structure FromImageRep (s₀ s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  packed : RepPacked s rows
  terms : TermsCellsEq s.t s₀.t
  names : NamesCellsEq s.env s₀.env
  failed : s.transaction_failed = false
  transaction : s.transaction = none
  jobs : s.jobs.val = []
  live : EnvOK s.t s.env synthetic.Context.LIVE rows
  partialShape : PartialShape s.env
  extend : ArenasExtend s₀ s
  reverse : ArenasExtend s s₀
  initialContext : ContextBuilt s

private theorem fromImageRepOfRead (w64 : System.Platform.numBits = 64)
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = Result.ok 8#usize)
    {img : alloc.sync.Arc flat.Image} {s₀ s' : parse.Input}
    {k₀ : Model.KM} {g₀ : RepGhost} {ctr₀ : Nat} {bootstrap : List UInt8}
    {threads : NonZeroUsize}
    (hrep₀ : RepM s₀ k₀ g₀ ctr₀) (hq₀ : k₀.Quiescent)
    (henc : ImageEncodesInput img s₀ bootstrap)
    (hcall : snapshot.thaw.from_image img threads = .ok (.Ok s')) :
    FromImageRep s₀ s' g₀.rows := by
  obtain ⟨all, fmt, d, v, image, projected, derived, tables, written, sections⟩ := henc.certified
  have checked := image
  obtain ⟨_, _, _, decodedDir, _⟩ := checked
  obtain ⟨d', projectionDir, _, _, _⟩ := decodeProjection_rows projected
  have directory := (loadDirectory_unique decodedDir projectionDir).symm ▸ projectionDir
  have old := hrep₀.packed
  have oldStore := old.terms.phys.store
  have oldL := old.terms.phys.levels
  have oldN := old.keys.keys.tables.1
  have oldK := old.keys.keys.tables.2.1
  obtain ⟨init, terms, sc, levels, lm, names, keys, ev, packed, extra, args, masks,
    nats, strs, hints, freeNames, freeBounds, levelTable, displayTable, nameTable, decls,
    hi, ht, hp, he, ha, hw, hn, hs, hh, hl, hfn, hfb, hsc, hd, hk, hlevelTable,
    hdisplayTable, hnameTable, hlm, hdecls, hev, refresh⟩ := fromImageCalls hcall
  have pRead := loadedPackedArena w64 image directory projected sections oldStore.terms.store hp
  obtain ⟨eRead, aRead, wRead, nRead, sRead⟩ :=
    loadedAuxiliaryArenas w64 hsize hsizeUsize image sections oldStore.terms.store he ha hw hn hs
  have scFacts := loadedScopeFacts w64 image directory projected derived written sections
    oldStore pRead hfn hfb hsc
  have ndRead := pRead
  rw [← scFacts.packed_eq] at ndRead
  rw [← scFacts.extra_eq] at eRead
  rw [← scFacts.args_eq] at aRead
  rw [← scFacts.masks_eq] at wRead
  rw [← scFacts.nats_eq] at nRead
  rw [← scFacts.strs_eq] at sRead
  have lvSec : Kernel.flat.LEVELS.val = LEVELS := by simp [Kernel.flat.LEVELS, LEVELS]
  have nmSec : Kernel.flat.NAMES.val = NAMES := by simp [Kernel.flat.NAMES, NAMES]
  obtain ⟨_, _, countOK, _⟩ := loadDirectory_ok directory
  have levelMax : d.countOf LEVELS ≤ U32.max := by
    rw [Leap.Image.u32max_eq]
    exact (of_decide_eq_true countOK).2.2.2.2.2.2.2.2.2.2.2.2
  have namesMax : d.countOf NAMES ≤ U32.max := by
    rw [Leap.Image.u32max_eq]
    exact (of_decide_eq_true countOK).2.2.2.2.2.2.2.2.2.2.2.1
  have levelRead : ArenaReads s₀.t.u.levels levels := by
    refine certifiedArenaReads w64 image (by rw [lvSec]; decide) (by rw [lvSec]; decide)
      hl oldL.mem (by rw [lvSec, sections.countLevels]) (by rwa [lvSec]) ?_ ?_
    · intro i fit
      exact certifiedLevels w64 image directory projected written sections oldL.mem i (by rwa [lvSec] at fit)
    · intro s _
      exact Leap.Host.Transfer.decoded_bytes_total _ s (fun _ _ => ⟨_, rfl⟩)
  have namesRead : ArenaReads s₀.env.names names := by
    refine certifiedArenaReads w64 image (by rw [nmSec]; decide) (by rw [nmSec]; decide)
      hd oldN (by rw [nmSec, sections.countNames]) (by rwa [nmSec]) ?_ ?_
    · intro i fit
      obtain ⟨⟨text, hd, cell, _⟩, _⟩ := certifiedNames w64 image directory projected
        written sections old.keys i (by rwa [nmSec] at fit)
      exact ⟨text, hd, cell⟩
    · intro s _
      exact Leap.Host.Transfer.decoded_bytes_total _ s (fun text _ => loadedDisplayFootprint hsizeUsize text)
  have keysRead : ArenaReads s₀.env.name_keys keys := by
    refine certifiedArenaReads w64 image (by rw [nmSec]; decide) (by rw [nmSec]; decide)
      hk oldK (by rw [nmSec, sections.countNames, old.keys.lenEq]) (by rwa [nmSec]) ?_ ?_
    · intro i fit
      obtain ⟨_, ⟨key, read, cell, _⟩⟩ := certifiedNames w64 image directory projected
        written sections old.keys i (by rwa [nmSec] at fit)
      exact ⟨key, read, cell⟩
    · intro s hs
      apply Leap.Host.Transfer.decoded_bytes_total
      intro key mem
      obtain ⟨i, run⟩ := hs key mem
      exact loadedKeyFootprint hsizeUsize run
  obtain ⟨levelMapOK, levelSound⟩ :=
    levelMapOfImage w64 image directory projected written sections derived tables.1 oldL.mem hlevelTable
  obtain ⟨nameMapOK, nameSound, nameComplete⟩ :=
    loadedDisplayMapOfImage w64 hsizeUsize image directory projected written sections derived
      tables.2.2.1 old.keys hdisplayTable
  obtain ⟨internMapOK, internSound, internComplete⟩ :=
    loadedNameMapOfImage w64 hsizeUsize image directory projected written sections derived
      tables.2.1 old.keys hnameTable
  obtain ⟨declMapOK, declSound, declImage, declRecords⟩ :=
    loadedDenseMapOfImage w64 hsize hsizeUsize image directory projected written derived old.envRows hdecls
  obtain ⟨evRows, _, _⟩ := env_from_loaded_ok declSound old.envRows.names hev
  obtain ⟨evNames, evKeys, evDisplay, evIntern, evDecls, compact, _, _, undo, declLeases, nameLeases⟩ :=
    loadedEnvReadFields hev
  obtain ⟨levelEq, levelLease⟩ := loadedLevelMapFields hlm
  obtain ⟨ctx, gen, rfl⟩ := Leap.Image.refresh_context_shape refresh
  let out : parse.Input :=
    { init with t := { terms with scope := sc, u := { levels := levels, map := lm } }
                env := ev, count := img.count, context := ctx, generations := gen }
  have tShape : out.t = { terms with scope := sc, u := { levels := levels, map := lm } } := rfl
  have eShape : out.env = ev := rfl
  rw [← evNames] at namesRead
  rw [← evKeys] at keysRead
  have keysOK : PackedNameKeysOK out.env := by
    apply loadedNameRep old.keys namesRead keysRead
    · intro q idx h
      rw [namesRead.cell]
      change lookupStrU32 ev.name_map q = .ok (some idx) at h
      rw [evDisplay] at h
      exact nameSound _ _ h
    · intro q idx h
      rw [keysRead.cell]
      change lookupNameKeyMap ev.name_intern q = .ok (some idx) at h
      rw [evIntern] at h
      exact internSound _ _ h
    · intro i q h
      rw [keysRead.cell] at h
      change ∃ n : U32, n.val = i ∧ lookupNameKeyMap ev.name_intern q = .ok (some n)
      rw [evIntern]
      exact internComplete _ _ h
    · intro i q h
      rw [namesRead.cell] at h
      change ∃ n : U32, lookupStrU32 ev.name_map q = .ok (some n)
      rw [evDisplay]
      exact nameComplete _ _ h
  obtain ⟨store, nodes⟩ := fromImageStore oldStore levelRead ndRead eRead aRead wRead nRead sRead
    (ArenaWF.of_inMemory scFacts.bounds_wf) scFacts.bounds scFacts.bound_reads scFacts.names
    scFacts.abstract_empty scFacts.subst_empty scFacts.block_empty scFacts.values_empty
  have levelWF := thawedLevelWF oldL levelRead
  have hterms : PackedTermsPhysOK out.t := by
    refine ⟨⟨store, levelWF, loadedFreshInst ht sc _⟩, ?_, ?_⟩
    · intro u id h
      change lookupLevelMap lm.base u = .ok (some id) at h
      rw [levelEq] at h
      have cell := levelSound _ _ h
      refine ⟨?_, ?_⟩
      · change id.val < arenaLen levels
        rw [levelRead.len]
        exact oldL.mem.some_lt cell
      · change arenaCell levels id.val = some u
        rwa [levelRead.cell]
    · intro i str cell
      exact old.terms.strsUtf8 i str (by rwa [sRead.cell] at cell)
  have termLenEq : termLen out.t.scope = termLen s₀.t.scope := ndRead.len
  have cells : TermsCellsEq out.t s₀.t :=
    ⟨fun i x h => by rwa [nodes] at h, fun i x h => by rwa [nodes],
      termLenEq, levelRead.vals oldL.mem⟩
  have nameCells : NamesCellsEq out.env s₀.env := ⟨namesRead.vals oldN, keysRead.vals oldK⟩
  obtain ⟨hintImage, hintNodes, hintNames, hintLength⟩ := loadedHintFields image hh
  have extended : ExtendingBaseOK out img := by
    apply extendingBaseOfLoaded image projected derived tables written sections
      ndRead eRead aRead wRead nRead sRead levelRead namesRead keysRead nodes
    simpa only [eShape, evDecls] using declRecords
  have noLease : Unleased out := by
    obtain ⟨heads, prev⟩ := hintDefaultsReadFields scFacts.hints_default
    simp only [Unleased, tShape, eShape, evNames, evKeys, declLeases, nameLeases, undo, levelLease,
      scFacts.packed_eq, scFacts.extra_eq, scFacts.args_eq, scFacts.masks_eq, scFacts.nats_eq, scFacts.strs_eq,
      (loadedArenaFrame hd).1, (loadedArenaFrame hk).1, (loadedArenaFrame hp).1, (loadedArenaFrame he).1,
      (loadedArenaFrame ha).1, (loadedArenaFrame hw).1, (loadedArenaFrame hn).1, (loadedArenaFrame hs).1,
      (loadedArenaFrame hl).1, scFacts.bounds_unleased, heads, prev, and_self]
  have shared : SingleBaseImage out (some img) := by
    unfold SingleBaseImage
    simp only [tShape, eShape, evNames, evKeys, evDisplay, evIntern, evDecls, levelEq, scFacts.packed_eq,
      scFacts.extra_eq, scFacts.args_eq, scFacts.masks_eq, scFacts.nats_eq, scFacts.strs_eq,
      scFacts.hints_eq, Option.some.injEq]
    refine ⟨(loadedArenaFrame hp).2, (loadedArenaFrame he).2, (loadedArenaFrame ha).2,
      (loadedArenaFrame hw).2, (loadedArenaFrame hn).2, (loadedArenaFrame hs).2, ?_,
      (loadedArenaFrame hl).2, (loadedArenaFrame hd).2, (loadedArenaFrame hk).2,
      loadedHashMapFrame hlevelTable, loadedHashMapFrame hdisplayTable,
      loadedHashMapFrame hnameTable, (fun fa hf fl hfl pg hpg => (declImage fa hf fl hfl pg hpg).symm), ?_⟩
    · intro fl read
      rw [scFacts.bounds_wf.unpacked] at read
      cases read
    · intro h eq
      cases eq
      exact hintImage.symm
  have outWF := store.terms.store
  have hPacked : RepPacked out g₀.rows := by
    refine {
      envRows := evRows
      keys := keysOK
      bounded := ⟨outWF.packed.bounded, outWF.extra.bounded, outWF.level_args.bounded,
        outWF.wide_masks.bounded, outWF.nats.bounded, outWF.strs.bounded, outWF.free_bounds.bounded,
        levelWF.mem.bounded, (namesRead.wf oldN).bounded, (keysRead.wf oldK).bounded⟩
      terms := hterms
      termNames := ⟨?_, ?_⟩
      envNames := by rw [namesRead.len]; exact old.envNames
      envHandles := ?_
      quotValid := old.quotValid
      unleased := noLease
      compactNone := compact
      packedNodesBase := outWF.packed.base
      extraBase := outWF.extra.base
      levelArgsBase := outWF.level_args.base
      wideMasksBase := outWF.wide_masks.base
      natsBase := outWF.nats.base
      strsBase := outWF.strs.base
      freeBoundsBase := outWF.free_bounds.base
      levelsBase := levelWF.mem.base
      namesBase := (namesRead.wf oldN).base
      nameKeysBase := (keysRead.wf oldK).base
      levelMapFlat := by simpa only [tShape, levelEq] using levelMapOK
      nameMapFlat := by simpa only [eShape, evDisplay] using nameMapOK
      nameInternFlat := by simpa only [eShape, evIntern] using internMapOK
      declsFlat := by simpa only [eShape, evDecls] using declMapOK
      baseCoherence := ⟨some img, shared, fun other eq => Option.some.inj eq ▸ extended⟩
      ownerMapOK := show OwnerMapOK init.views.owners from freshOwnerMapOK hi
      hintsOK := ?_
      hintChains := hintChainsOfDefault scFacts.hints_default
    }
    · intro i u h
      rw [namesRead.len]
      exact old.termNames.levels i u (by rwa [levelRead.cell] at h)
    · intro i n h
      rw [namesRead.len]
      exact old.termNames.nodes i n (by rwa [nodes] at h)
    · intro n decl h
      unfold DeclHandlesIn
      rw [termLenEq, levelRead.len]
      exact old.envHandles n decl h
    · intro h eq
      change sc.hints.packed = some h at eq
      rw [scFacts.hints_eq] at eq
      cases Option.some.inj eq
      rw [termLenEq, namesRead.len, hintNodes, hintNames, sections.countPacked, sections.countNames]
      exact ⟨le_rfl, le_rfl, hintLength⟩
  obtain ⟨_, _, failed, noTx, _, _, _, _, _, _, _, _, _, noJobs, _, _, _⟩ := input_new_rep hi
  have live := liveEnvOfReads (t' := out.t) hrep₀.live evRows namesRead nodes levelRead.len
    keysOK.keys.tables.2.2.2.2.2.1
  have partialShape : PartialShape out.env := by
    intro handle decl call
    rw [evRows.map] at call
    apply hrep₀.partialShape handle decl
    rwa [old.envRows.map]
  have ⟨grow, back⟩ := arenasExtendFromReads (s := s₀) (s' := out)
    ndRead eRead aRead wRead nRead sRead levelRead namesRead keysRead oldStore.terms.store oldL.mem oldN oldK
  have initialContext : ContextBuilt out := by
    have built := (thawSeedFields hi).1
    exact (refresh_context_cached (inp := { init with
      t := out.t
      env := out.env
      count := out.count }) built refresh).2.2.1
  exact ⟨hPacked, cells, nameCells, failed, noTx, noJobs, live, partialShape, grow, back, initialContext⟩

/-- Bootstrap image helper (`snapshot.thaw.from_image`): decodes a flat image satisfying
certified `ImageEncodesInput img s₀ bootstrap` (from a quiescent `RepM s₀ k₀ g₀ ctr₀` producer)
into a fresh `parse.Input` satisfying `RepPacked s' g₀.rows`, `TermsCellsEq`, `NamesCellsEq`,
`s'.transaction_failed = false`, `s'.transaction = none`, and `s'.jobs.val = []`. -/
theorem from_image_sim (w64 : System.Platform.numBits = 64)
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = Result.ok 8#usize)
    {img : alloc.sync.Arc flat.Image} {s₀ s' : parse.Input}
    {k₀ : Model.KM} {g₀ : RepGhost} {ctr₀ : Nat} {bootstrap : List UInt8}
    {threads : NonZeroUsize}
    (hrep₀ : RepM s₀ k₀ g₀ ctr₀) (hq₀ : k₀.Quiescent)
    (henc : ImageEncodesInput img s₀ bootstrap)
    (hcall : snapshot.thaw.from_image img threads = .ok (.Ok s')) :
    RepPacked s' g₀.rows ∧ TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧
      s'.transaction_failed = false ∧ s'.transaction = none ∧ s'.jobs.val = [] := by
  have loaded := fromImageRepOfRead w64 hsize hsizeUsize hrep₀ hq₀ henc hcall
  exact ⟨loaded.packed, loaded.terms, loaded.names, loaded.failed, loaded.transaction, loaded.jobs⟩

end


section

open Result Leap.SessionTheory Leap.Image Leap.Host.Transfer Layered.Terms
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Models
/-! ### Bootstrap wire decoding -/

private theorem identityWordValue (xs : List UInt8) :
    Leap.EndStatement.ModuleWire.leValue xs = natOfBytesLE xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.toNat + 256 * Leap.EndStatement.ModuleWire.leValue xs = _
    rw [ih]
    rfl

private theorem imageReaderU32 (input : List UInt8) :
    Leap.EndStatement.ModuleWire.readU32 input = Leap.Image.readU32 input := by
  unfold Leap.EndStatement.ModuleWire.readU32 Leap.Image.readU32
  by_cases fits : 4 ≤ input.length
  · have take : Leap.Image.take 4 input = some (input.take 4, input.drop 4) := by
      simp only [Leap.Image.take, fits, ↓reduceIte]
    rw [cursor_bind_some take]
    simp only [Leap.EndStatement.ModuleWire.takeBytes, fits, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, identityWordValue]
    rfl
  · have take : Leap.Image.take 4 input = none := by simp only [Leap.Image.take, fits, ↓reduceIte]
    rw [cursor_bind_apply, take]
    simp [Leap.EndStatement.ModuleWire.takeBytes, fits]

private theorem restoredNameBound {tbl : storage.packed.MappedArtifactRows} {i : Usize} {n : U32}
    (call : tbl.name i = .ok (some n)) : n.val < tbl.name_bound.val := by
  unfold storage.packed.MappedArtifactRows.name at call
  obtain ⟨raw, _, call⟩ := bind_eq_ok call
  cases raw with
  | none => cases Result.ok_injective call
  | some raw =>
    obtain ⟨id, _, call⟩ := bind_eq_ok call
    simp only [lift, Std.bind_ok, core.bool.Bool.then_some] at call
    by_cases inside : (UScalar.cast .Usize id) < tbl.name_bound
    · simp [inside] at call
      subst n
      change ((UScalar.cast .Usize id).val < _) at inside
      rwa [U32.cast_Usize_val_eq] at inside
    · simp [inside] at call

private theorem restoredLevelBound {tbl : storage.packed.MappedArtifactRows} {i : Usize} {n : U32} {p : Bool}
    (call : tbl.level i = .ok (some (n, p))) : n.val < tbl.level_bound.val := by
  unfold storage.packed.MappedArtifactRows.level at call
  simp only [lift, Std.bind_ok] at call
  unwind call
  all_goals
    cases Result.ok_injective call <;> scalar_tac

private theorem bootstrapReadId {r r' : parse.artifact.wire.Reader} {nb : Usize} {id : U32}
    (call : parse.artifact.io.bootstrap.read_id r nb = .ok (.Ok id, r')) :
    id.val < nb.val ∧ Leap.Image.readU32 (ModuleCodec.remainingBytes r) =
      some (id.val, ModuleCodec.remainingBytes r') := by
  unfold parse.artifact.io.bootstrap.read_id at call
  obtain ⟨⟨wordResult, after⟩, wordRead, call⟩ := bind_eq_ok call
  cases wordResult with
  | Err err => cases Result.ok_injective call
  | Ok word =>
    simp only [lift, Std.bind_ok] at call
    change (if (UScalar.cast .Usize word) ≥ nb then _ else _) = _ at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · obtain ⟨wordEq, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj wordEq
      refine ⟨by scalar_tac, ?_⟩
      have parsed := ModuleCodec.reader_u32_fields wordRead
      change Leap.EndStatement.ModuleWire.readU32 (ModuleCodec.remainingBytes r) = _ at parsed
      rwa [imageReaderU32] at parsed

private theorem bootstrapCountDecode {r r' : parse.artifact.wire.Reader} {width count : Usize}
    (positive : 0 < width.val)
    (call : parse.artifact.wire.Reader.count r width = .ok (.Ok count, r')) :
    Leap.Image.readCount width.val (ModuleCodec.remainingBytes r) =
      some (count.val, ModuleCodec.remainingBytes r') ∧
    count.val * width.val ≤ r'.remaining.val.length ∧
    ModuleCodec.remainingBytes r' = (ModuleCodec.remainingBytes r).drop 4 := by
  have parsed := ModuleCodec.reader_count_fields positive call
  change Leap.EndStatement.ModuleWire.readCount width.val (ModuleCodec.remainingBytes r) =
    some (count.val, ModuleCodec.remainingBytes r') at parsed
  unfold Leap.EndStatement.ModuleWire.readCount at parsed
  simp only [Option.bind_eq_bind, imageReaderU32] at parsed
  cases reads : Leap.Image.readU32 (ModuleCodec.remainingBytes r) with
  | none => simp [reads] at parsed
  | some word =>
    obtain ⟨n, xs⟩ := word
    rw [reads, Option.bind_some] at parsed
    have le : n ≤ xs.length / width.val := by
      by_contra no
      simp [guard, positive, no] at parsed
    have values := Option.some.inj (by simpa only [guard, positive, le, and_self, ↓reduceIte,
      Option.bind_some, Option.pure_def] using parsed : some (n, xs) = some (count.val, ModuleCodec.remainingBytes r'))
    cases values
    refine ⟨?_, ?_, ?_⟩
    · unfold Leap.Image.readCount
      rw [cursor_bind_some reads]
      rw [cursor_bind_some (show (get : Cursor (List UInt8)) (ModuleCodec.remainingBytes r') =
        some (ModuleCodec.remainingBytes r', ModuleCodec.remainingBytes r') from rfl)]
      rw [if_neg (Nat.not_lt.mpr le)]
      rfl
    · have bounded := (Nat.le_div_iff_mul_le positive).mp le
      simpa only [ModuleCodec.remainingBytes, List.length_map] using bounded
    · unfold Leap.Image.readU32 at reads
      by_cases fits : 4 ≤ (ModuleCodec.remainingBytes r).length
      · have take : Leap.Image.take 4 (ModuleCodec.remainingBytes r) =
            some ((ModuleCodec.remainingBytes r).take 4, (ModuleCodec.remainingBytes r).drop 4) :=
          by simp only [Leap.Image.take, fits, ↓reduceIte]
        rw [cursor_bind_some take] at reads
        exact (Prod.mk.inj (Option.some.inj reads)).2.symm
      · have take : Leap.Image.take 4 (ModuleCodec.remainingBytes r) = none := by
          simp only [Leap.Image.take, fits, ↓reduceIte]
        rw [cursor_bind_apply, take] at reads
        cases reads

private theorem tableRangeSource {r tail : parse.artifact.wire.Reader} {width length : Usize}
    {rg : core.ops.range.Range Usize}
    (positive : 0 < width.val) (inside : r.remaining.val.length ≤ length.val)
    (call : parse.artifact.io.bootstrap.table_range r length width = .ok (.Ok rg, tail)) :
    ∃ (count : Nat) (remaining : List UInt8) (bytes : Slice U8),
      Leap.Image.readCount width.val (ModuleCodec.remainingBytes r) = some (count, remaining) ∧
      Leap.Image.take (count * width.val) remaining =
        some (bytesOfU8List bytes.val, ModuleCodec.remainingBytes tail) ∧
      rg.start.val = length.val - remaining.length ∧
      rg.end.val = rg.start.val + count * width.val := by
  unfold parse.artifact.io.bootstrap.table_range at call
  obtain ⟨⟨read, afterCount⟩, gotCount, call⟩ := bind_eq_ok call
  cases read with
  | Err err => cases Result.ok_injective call
  | Ok count =>
    have ⟨readCount, fits, remaining⟩ := bootstrapCountDecode positive gotCount
    have dropBytes : afterCount.remaining.val.length ≤ r.remaining.val.length := by
      have lengths := congrArg List.length remaining
      simp only [ModuleCodec.remainingBytes, List.length_map, List.length_drop] at lengths
      omega
    simp only [parse.artifact.wire.Reader.remaining_len, lift, Std.bind_ok] at call
    obtain ⟨⟨content, after⟩, readBytes, call⟩ := bind_eq_ok call
    cases content with
    | Err err => cases Result.ok_injective call
    | Ok bytes =>
      cases Result.ok_injective call
      have positiveFits : count.val * width.val < UScalar.size .Usize := by
        exact lt_of_le_of_lt (fits.trans (dropBytes.trans inside)) (by rw [UScalar.size_def]; exact length.hBounds)
      have mul : (count.wrapping_mul width).val = count.val * width.val := by
        rw [Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt positiveFits]
      obtain ⟨readLen, file, rest⟩ := ModuleCodec.bytes_split readBytes
      have dataLen : bytes.val.length = count.val * width.val := by
        rw [file, List.length_take, mul, Nat.min_eq_left fits]
      have start : (length.wrapping_sub (Slice.len afterCount.remaining)).val =
          length.val - afterCount.remaining.val.length := by
        change (UScalar.wrapping_sub length (Slice.len afterCount.remaining)).val = _
        have fit : (Slice.len afterCount.remaining).val ≤ length.val := by
          rw [Slice.len_val]
          exact dropBytes.trans inside
        simpa only [Slice.len_val] using uscalar_wrapping_sub_val length (Slice.len afterCount.remaining) fit
      have bytesLen : (Slice.len bytes).val = count.val * width.val := dataLen
      have endFits : (length.wrapping_sub (Slice.len afterCount.remaining)).val + (Slice.len bytes).val <
          UScalar.size .Usize := by
        rw [start, bytesLen]
        have below : length.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact length.hBounds
        exact lt_of_le_of_lt (b := length.val) (by omega) below
      refine ⟨count.val, ModuleCodec.remainingBytes afterCount, bytes, readCount, ?_, ?_, ?_⟩
      · unfold Leap.Image.take
        rw [if_pos (by simpa [ModuleCodec.remainingBytes] using fits)]
        simp only [ModuleCodec.remainingBytes, bytesOfU8List, file, rest, mul, List.map_take, List.map_drop]
      · simpa only [ModuleCodec.remainingBytes, List.length_map] using start
      · change ((length.wrapping_sub (Slice.len afterCount.remaining)).wrapping_add (Slice.len bytes)).val = _
        rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt endFits, bytesLen]

private theorem bootstrapRowRead {r r₁ r₂ r₃ : parse.artifact.wire.Reader}
    {nb : Usize} {nm disp : U32} {field : Slice U8}
    (readName : parse.artifact.io.bootstrap.read_id r nb = .ok (.Ok nm, r₁))
    (readDisplay : parse.artifact.io.bootstrap.read_id r₁ nb = .ok (.Ok disp, r₂))
    (readTail : r₂.bytes 36#usize = .ok (.Ok field, r₃)) :
    ∃ row : BootRow, row.name = nm.val ∧ row.display = disp.val ∧
      Leap.Image.readRow nb.val (ModuleCodec.remainingBytes r) =
        some (row, ModuleCodec.remainingBytes r₃) := by
  have asId {before after : parse.artifact.wire.Reader} {key : U32}
      (read : parse.artifact.io.bootstrap.read_id before nb = .ok (.Ok key, after)) :
      Leap.Image.readId nb.val (ModuleCodec.remainingBytes before) =
        some (key.val, ModuleCodec.remainingBytes after) := by
    obtain ⟨inside, got⟩ := bootstrapReadId read
    unfold Leap.Image.readId
    rw [cursor_bind_some got, ite_eq_right (not_le_of_gt inside)]
    rfl
  obtain ⟨bound, head, tail⟩ := ModuleCodec.bytes_split readTail
  have whole : ModuleCodec.remainingBytes r₂ =
      bytesOfU8List field.val ++ ModuleCodec.remainingBytes r₃ := by
    unfold ModuleCodec.remainingBytes bytesOfU8List
    rw [head, tail, List.map_take, List.map_drop, List.take_append_drop]
  have length : (bytesOfU8List field.val).length = 36 := by
    rw [bytesOfU8List, List.length_map, head, List.length_take, Nat.min_eq_left bound]
    rfl
  let digest := (bytesOfU8List field.val).take 32
  let member := (bytesOfU8List field.val).drop 32
  have lenDigest : digest.length = 32 := by simp [digest, length]
  have lenMember : member.length = 4 := by simp [member, length]
  have pieces : bytesOfU8List field.val = digest ++ member := (List.take_append_drop _ _).symm
  rw [pieces, List.append_assoc] at whole
  refine ⟨⟨nm.val, disp.val, digest, natOfBytesLE member⟩, rfl, rfl, ?_⟩
  unfold Leap.Image.readRow
  rw [cursor_bind_some (asId readName), cursor_bind_some (asId readDisplay), whole,
    cursor_bind_some (take_append_of_length lenDigest _)]
  have memberRead : Leap.Image.readU32 (member ++ ModuleCodec.remainingBytes r₃) =
      some (natOfBytesLE member, ModuleCodec.remainingBytes r₃) := by
    unfold Leap.Image.readU32
    rw [cursor_bind_some (take_append_of_length lenMember _)]
    rfl
  rw [cursor_bind_some memberRead]
  rfl

private def readBootstrapRows (bound : Nat) : Nat → Cursor (List BootRow)
  | 0 => pure []
  | n + 1 => do
    let row ← Leap.Image.readRow bound
    let rows ← readBootstrapRows bound n
    pure (row :: rows)

private inductive BootstrapCopyTrace : List BootRow → parse.Input → parse.Input → Prop
  | nil (s : parse.Input) : BootstrapCopyTrace [] s s
  | push {r : BootRow} {rs : List BootRow} {s mid out : parse.Input} {nm disp : U32} {seen : Bool}
      (nameAt : r.name = nm.val) (displayAt : r.display = disp.val)
      (restored : parse.views.bootstrap.Input.restore_bootstrap_copy s nm disp seen = .ok mid)
      (rest : BootstrapCopyTrace rs mid out) :
      BootstrapCopyTrace (r :: rs) s out

private abbrev BootstrapReadStep :=
  parse.artifact.Installed × parse.Input × parse.artifact.wire.Reader × Slice U64 × Usize

private abbrev BootstrapReadResult :=
  core.result.Result parse.artifact.Installed (error_ast.Error error.Diagnostic) ×
    parse.Input × parse.artifact.wire.Reader × Slice U64 × Usize

private def BootstrapRowOwner (decls owners : Slice U32) (ordinal : U32) (row : Usize)
    (key : U32) : Prop :=
  ∃ (record slot member : U32),
    Slice.index_usize decls (UScalar.cast .Usize key) = .ok slot ∧
    slot.checked_sub 1#u32 = some record ∧
    parse.artifact.wire.index32 row = .ok (.Ok member) ∧
    Slice.index_usize owners ((UScalar.cast .Usize record).wrapping_mul 2#usize) = .ok ordinal ∧
    Slice.index_usize owners (((UScalar.cast .Usize record).wrapping_mul 2#usize).wrapping_add 1#usize) = .ok member

private theorem bootstrapRowOwnerOfChecks {decls owners : Slice U32} {ordinal key slot record member
    actualOrdinal actualMember : U32} {row : Usize}
    (getDecl : Slice.index_usize decls (UScalar.cast .Usize key) = .ok slot)
    (selected : slot.checked_sub 1#u32 = some record)
    (index : parse.artifact.wire.index32 row = .ok (.Ok member))
    (getOrdinal : Slice.index_usize owners ((UScalar.cast .Usize record).wrapping_mul 2#usize) = .ok actualOrdinal)
    (getMember : Slice.index_usize owners (((UScalar.cast .Usize record).wrapping_mul 2#usize).wrapping_add 1#usize) = .ok actualMember)
    (sameOrdinal : ¬ (actualOrdinal != ordinal) = true)
    (sameMember : ¬ (actualMember != member) = true) : BootstrapRowOwner decls owners ordinal row key := by
  have ordEq : actualOrdinal = ordinal := UScalar.eq_of_val_eq (by simpa using sameOrdinal)
  have memEq : actualMember = member := UScalar.eq_of_val_eq (by simpa using sameMember)
  exact ⟨record, slot, member, getDecl, selected, index, ordEq ▸ getOrdinal, memEq ▸ getMember⟩

private def BootstrapOwnersForRows (decls owners : Slice U32) (ordinal : U32) (start : Usize)
    (rows : List BootRow) : Prop :=
  ∀ (i : Nat) (inside : i < rows.length), ∃ (key : U32) (row : Usize),
    (rows[i]'inside).name = key.val ∧ row.val = start.val + i ∧ BootstrapRowOwner decls owners ordinal row key

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- The declarations accepted by the packed reader and the copies it restores use the same wire rows. -/
private theorem bootstrapReadRowsOwned (owners : Slice U32) :
    ∀ (iter : core.ops.range.Range Usize) (input : parse.Input) (image : flat.Image)
      (reader : parse.artifact.wire.Reader) (seen : Slice U64)
      (seenCount : Usize) (module : U32) (hash toolchain : Array U8 32#usize)
      (provenance : parse.artifact.manifest.Provenance) (nm : Str)
      (count : Usize) (direct : alloc.vec.Vec U32) (ordinal : U32) (length : Usize)
      (names levels terms : core.ops.range.Range Usize) (nameBound rowCount start : Usize)
      (decls : Slice U32) (i i₁ : Usize) (s s₁ s₂ s₃ s₄ s₅ : Slice U8)
      (reply : Sum BootstrapReadStep BootstrapReadResult),
      parse.artifact.io.bootstrap.read_module_loop0_loop0 owners iter input image reader seen seenCount
        module hash toolchain provenance nm count direct ordinal length names levels terms nameBound
        rowCount start decls i i₁ s s₁ s₂ s₃ s₄ s₅ = .ok reply →
      match reply with
      | .inl (art, out, tail, _, _) =>
        ∃ rows, readBootstrapRows nameBound.val (iter.end.val - iter.start.val) (ModuleCodec.remainingBytes reader) =
          some (rows, ModuleCodec.remainingBytes tail) ∧ BootstrapOwnersForRows decls owners ordinal iter.start rows ∧ BootstrapCopyTrace rows input out ∧
          art.name = nm ∧ art.hash = hash ∧ art.toolchain = toolchain ∧ art.provenance = provenance ∧
          art.direct = direct ∧
          flat.Image.section image flat.BOOTSTRAP = .ok art.rows.data ∧
          art.rows.names = names ∧ art.rows.levels = levels ∧ art.rows.terms = terms ∧
          art.rows.declarations = ⟨start, length.wrapping_sub (Slice.len tail.remaining)⟩ ∧
          art.rows.name_bound = nameBound ∧
          flat.Image.records image flat.LEVELS = .ok art.rows.level_bound
      | .inr _ => True := by
  partial_induct parse.artifact.io.bootstrap.read_module_loop0_loop0
  intro loop ih iter input image reader seen seenCount module hash tc provenance nm count direct
    ordinal length names levels terms nameBound rowCount start decls i i₁ s s₁ s₂ s₃ s₄ s₅ reply call
  cases reply with
  | inr bad => trivial
  | inl good =>
    obtain ⟨art, out, tail, seen', count'⟩ := good
    dsimp only at call ⊢
    obtain ⟨⟨step, it⟩, stepped, call⟩ := bind_eq_ok call
    rcases range_next_cases stepped with ⟨past, rfl, rfl⟩ | ⟨inside, rfl, nextStart, nextEnd⟩
    · simp only [parse.artifact.wire.Reader.remaining_len, lift, Std.bind_ok] at call
      unwind call
      cases Result.ok_injective call
      have empty : iter.end.val - iter.start.val = 0 := by omega
      exact ⟨[], by rw [empty]; rfl, (by simp [BootstrapOwnersForRows]), .nil _, rfl, rfl, rfl, rfl, rfl, by assumption,
        rfl, rfl, rfl, rfl, rfl, by assumption⟩
    · simp only [lift, Std.bind_ok] at call
      unwind call
      all_goals first | (cases Result.ok_injective call <;> done) | skip
      all_goals
        have rest := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
        obtain ⟨rows, parsed, readOwners, copies, fields⟩ := rest
        obtain ⟨row, nmEq, dispEq, head⟩ := bootstrapRowRead (r := reader) (nb := nameBound)
          (by assumption) (by assumption) (by assumption)
        have stepLeft : iter.end.val - iter.start.val = (it.end.val - it.start.val) + 1 := by
          rw [nextEnd, nextStart]
          omega
        refine ⟨row :: rows, ?_, ?_, .push nmEq dispEq (by assumption) copies, fields⟩
        · rw [stepLeft, readBootstrapRows, cursor_bind_some head, cursor_bind_some parsed]
          rfl
        · intro i within
          cases i with
          | zero =>
            refine ⟨_, iter.start, nmEq, by simp only [Nat.add_zero], ?_⟩
            exact bootstrapRowOwnerOfChecks (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) (by assumption)
          | succ i =>
            obtain ⟨key, row, nameAt, rowAt, h⟩ := readOwners i (by simpa using within)
            refine ⟨key, row, nameAt, ?_, h⟩
            rw [rowAt, nextStart]
            omega


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem bootstrapReadRowsExit (owners : Slice U32) :
    ∀ (iter : core.ops.range.Range Usize) (input : parse.Input) (image : flat.Image)
      (reader : parse.artifact.wire.Reader) (seen : Slice U64)
      (seenCount : Usize) (module : U32) (hash toolchain : Array U8 32#usize)
      (provenance : parse.artifact.manifest.Provenance) (nm : Str)
      (count : Usize) (direct : alloc.vec.Vec U32) (ordinal : U32) (length : Usize)
      (names levels terms : core.ops.range.Range Usize) (nameBound rowCount start : Usize)
      (decls : Slice U32) (i i₁ : Usize) (s s₁ s₂ s₃ s₄ s₅ : Slice U8)
      (reply : Sum BootstrapReadStep BootstrapReadResult),
      parse.artifact.io.bootstrap.read_module_loop0_loop0 owners iter input image reader seen seenCount
        module hash toolchain provenance nm count direct ordinal length names levels terms nameBound
        rowCount start decls i i₁ s s₁ s₂ s₃ s₄ s₅ = .ok reply →
      match reply with
      | .inl _ => True
      | .inr bad => ∃ err, bad.1 = .Err err := by
  partial_induct parse.artifact.io.bootstrap.read_module_loop0_loop0
  intro loop ih iter input image reader seen seenCount module hash tc provenance nm count direct
    ordinal length names levels terms nameBound rowCount start decls i i₁ s s₁ s₂ s₃ s₄ s₅ reply call
  unwind call
  all_goals
    first
    | cases Result.ok_injective call
      first | exact True.intro | exact ⟨_, rfl⟩
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call

private def readBootstrapDirect : Nat → Cursor (List Nat)
  | 0 => pure []
  | n + 1 => do
    let index ← Leap.Image.readU32
    let rest ← readBootstrapDirect n
    pure (index :: rest)

private def BootstrapImageOwnerReads (image : flat.Image) (owners : Slice U32)
    (ordinal : U32) (rows : List BootRow) : Prop :=
  ∃ indices : Slice U32, image.u32s flat.DECL_INDEX = .ok indices ∧
    BootstrapOwnersForRows indices owners ordinal 0#usize rows

/-- The module table reads fill ranges into the common image and restore the row display routing. -/
private def BootstrapReadTables (image : flat.Image) (input out : parse.Input) (module : U32) (owners : Slice U32)
    (nm : Str) (direct : Slice U32) (rowInput tail : parse.artifact.wire.Reader)
    (art : parse.artifact.Installed) : Prop :=
  ∃ (named : parse.Input) (ordinal : U32) (boot : Slice U8)
    (names levels terms decls : parse.artifact.wire.Reader)
    (nameBound rowCount : Usize) (rows : List BootRow),
    parse.views.bootstrap.Input.restore_bootstrap_module input module nm direct = .ok (.Ok ordinal, named) ∧
    flat.Image.bootstrap image = .ok boot ∧
    parse.artifact.io.bootstrap.table_range rowInput (Slice.len boot) 4#usize = .ok (.Ok art.rows.names, names) ∧
    parse.artifact.io.bootstrap.table_range names (Slice.len boot) 5#usize = .ok (.Ok art.rows.levels, levels) ∧
    parse.artifact.io.bootstrap.table_range levels (Slice.len boot) 4#usize = .ok (.Ok art.rows.terms, terms) ∧
    terms.count 44#usize = .ok (.Ok rowCount, decls) ∧
    flat.Image.records image flat.NAMES = .ok nameBound ∧
    readBootstrapRows nameBound.val rowCount.val (ModuleCodec.remainingBytes decls) =
      some (rows, ModuleCodec.remainingBytes tail) ∧
    BootstrapCopyTrace rows named out ∧ BootstrapImageOwnerReads image owners ordinal rows ∧
    flat.Image.section image flat.BOOTSTRAP = .ok art.rows.data ∧
    art.rows.declarations.start = (Slice.len boot).wrapping_sub (Slice.len decls.remaining) ∧
    art.rows.declarations.end = (Slice.len boot).wrapping_sub (Slice.len tail.remaining) ∧
    art.rows.name_bound = nameBound ∧ flat.Image.records image flat.LEVELS = .ok art.rows.level_bound

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem bootstrapReadDirectSpec (owners : Slice U32) :
    ∀ (input : parse.Input) (image : flat.Image) (reader : parse.artifact.wire.Reader) (seen : Slice U64)
      (seenCount : Usize) (module : U32) (hash toolchain : Array U8 32#usize)
      (provenance : parse.artifact.manifest.Provenance) (nm : Str)
      (count : Usize) (direct : alloc.vec.Vec U32) (iter : core.ops.range.Range Usize) (s : Slice U8)
      (reply : Sum BootstrapReadResult BootstrapReadStep),
      parse.artifact.io.bootstrap.read_module_loop0 owners input image reader seen seenCount module
        hash toolchain provenance nm count direct iter s = .ok reply →
      match reply with
      | .inr (art, out, tail, _, _) =>
        ∃ newDirect afterDirect,
          readBootstrapDirect (iter.end.val - iter.start.val) (ModuleCodec.remainingBytes reader) =
            some (newDirect, ModuleCodec.remainingBytes afterDirect) ∧
          art.direct.val.map (·.val) = direct.val.map (·.val) ++ newDirect ∧
          art.name = nm ∧ art.hash = hash ∧ art.toolchain = toolchain ∧ art.provenance = provenance ∧
          BootstrapReadTables image input out module owners nm art.direct.deref afterDirect tail art
      | .inl _ => True := by
  partial_induct parse.artifact.io.bootstrap.read_module_loop0
  intro loop ih input image reader seen seenCount module hash tc provenance nm count direct iter s reply call
  cases reply with
  | inl bad => trivial
  | inr good =>
    obtain ⟨art, out, tail, seen', count'⟩ := good
    dsimp only at call ⊢
    obtain ⟨⟨step, it⟩, stepped, call⟩ := bind_eq_ok call
    rcases range_next_cases stepped with ⟨past, rfl, rfl⟩ | ⟨inside, rfl, nextStart, nextEnd⟩
    · simp only [parse.artifact.wire.Reader.remaining_len, lift, alloc.sync.Arc.deref, Std.bind_ok] at call
      unwind call
      all_goals first | (cases Result.ok_injective call <;> done) | skip
      all_goals cases Result.ok_injective call
      all_goals
        subst_vars
        have empty : iter.end.val - iter.start.val = 0 := by omega
        have rowSpec := bootstrapReadRowsOwned (owners := owners) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
        obtain ⟨rows, parses, ownerReads, copies, nameEq, hashEq, tcEq, provEq, directEq, bytesEq,
          namesEq, levelsEq, termsEq, declEq, nameBoundEq, levelRead⟩ := rowSpec
        refine ⟨[], reader, by rw [empty]; rfl, by rw [directEq, List.append_nil],
          nameEq, hashEq, tcEq, provEq, ?_⟩
        unfold BootstrapReadTables
        exact ⟨_, _, _, _, _, _, _, _, _, rows,
          (by rw [directEq]; assumption),
          (by assumption),
          (by rw [namesEq]; assumption),
          (by rw [levelsEq]; assumption),
          (by rw [termsEq]; assumption),
          (by assumption),
          (by assumption),
          (by simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] using parses),
          copies, ⟨_, by assumption, ownerReads⟩, bytesEq, (by rw [declEq]), (by rw [declEq]), nameBoundEq, levelRead⟩
    · unwind call
      all_goals first | (cases Result.ok_injective call <;> done) | skip
      all_goals
        have extend : ∃ (w : U32) (after : parse.artifact.wire.Reader) (direct' : alloc.vec.Vec U32),
            parse.artifact.wire.Reader.u32 reader = .ok (.Ok w, after) ∧
            alloc.vec.Vec.push direct w = .ok direct' ∧
            loop input image after seen seenCount module hash tc provenance nm count direct' it s =
              .ok (Sum.inr (art, out, tail, seen', count')) :=
          ⟨_, _, _, by assumption, by assumption, call⟩
        obtain ⟨word, after, extended, hword, hvec, more⟩ := extend
        have rest := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more
        obtain ⟨newDirect, afterDirect, parsed, stored, nameEq, hashEq, tcEq, provEq, tables⟩ := rest
        have afterWord := ModuleCodec.reader_u32_fields hword
        unfold Leap.EndStatement.ModuleWire.reads at afterWord
        rw [imageReaderU32] at afterWord
        have stepLeft : iter.end.val - iter.start.val = it.end.val - it.start.val + 1 := by
          rw [nextEnd, nextStart]
          omega
        refine ⟨word.val :: newDirect, afterDirect, ?_, ?_, nameEq, hashEq, tcEq, provEq, tables⟩
        · rw [stepLeft, readBootstrapDirect, cursor_bind_some afterWord, cursor_bind_some parsed]
          rfl
        · rw [stored, Layered.Check.vec_push_val hvec, List.map_append, List.append_assoc]
          rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem bootstrapReadDirectExit (owners : Slice U32) :
    ∀ (input : parse.Input) (image : flat.Image) (reader : parse.artifact.wire.Reader) (seen : Slice U64)
      (seenCount : Usize) (module : U32) (hash toolchain : Array U8 32#usize)
      (provenance : parse.artifact.manifest.Provenance) (nm : Str)
      (count : Usize) (direct : alloc.vec.Vec U32) (iter : core.ops.range.Range Usize) (s : Slice U8)
      (reply : Sum BootstrapReadResult BootstrapReadStep),
      parse.artifact.io.bootstrap.read_module_loop0 owners input image reader seen seenCount module
        hash toolchain provenance nm count direct iter s = .ok reply →
      match reply with
      | .inr _ => True
      | .inl bad => ∃ err, bad.1 = .Err err := by
  partial_induct parse.artifact.io.bootstrap.read_module_loop0
  intro loop ih input image reader seen seenCount module hash tc provenance nm count direct iter s reply call
  unwind call
  all_goals
    first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
    | cases Result.ok_injective call
      first
      | exact True.intro
      | exact ⟨_, rfl⟩
      | subst_vars
        exact bootstrapReadRowsExit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

/-- The runtime module reader consumes a UTF-8 module name, its ordered direct imports,
and the table payload corresponding to the installed artifact. -/
private theorem bootstrapReadModuleSpec {input out : parse.Input} {image : flat.Image} {module : U32}
    {reader tail : parse.artifact.wire.Reader} {owners : Slice U32} {seen seen' : Slice U64}
    {seenCount seenCount' : Usize} {hash toolchain : Array U8 32#usize}
    {provenance : parse.artifact.manifest.Provenance} {art : parse.artifact.Installed}
    (call : parse.artifact.io.bootstrap.read_module input image reader owners seen seenCount module
      hash toolchain provenance = .ok (.Ok art, out, tail, seen', seenCount')) :
    ∃ (nm : Str) (text : String) (directCount : Usize) (afterText startDirect startTables : parse.artifact.wire.Reader),
      Leap.EndStatement.strToUTF8? nm = some text ∧
      Leap.EndStatement.ModuleWire.reads Leap.EndStatement.ModuleWire.readText
        (ModuleCodec.remainingBytes reader) text (ModuleCodec.remainingBytes afterText) ∧
      art.name = nm ∧ art.hash = hash ∧ art.toolchain = toolchain ∧ art.provenance = provenance ∧
      afterText.count 4#usize = .ok (.Ok directCount, startDirect) ∧
      readBootstrapDirect directCount.val (ModuleCodec.remainingBytes startDirect) =
        some (art.direct.val.map (·.val), ModuleCodec.remainingBytes startTables) ∧
      BootstrapReadTables image input out module owners nm art.direct.deref startTables tail art := by
  unfold parse.artifact.io.bootstrap.read_module at call
  obtain ⟨⟨nameResult, afterName⟩, gotName, call⟩ := bind_eq_ok call
  cases nameResult with
  | Err err => cases Result.ok_injective call
  | Ok nm =>
    obtain ⟨stored, allocated, call⟩ := bind_eq_ok call
    obtain ⟨⟨countResult, startDirect⟩, gotCount, call⟩ := bind_eq_ok call
    cases countResult with
    | Err err => cases Result.ok_injective call
    | Ok count =>
      obtain ⟨stage, body, call⟩ := bind_eq_ok call
      cases stage with
      | inl bad =>
        obtain ⟨err, errEq⟩ := bootstrapReadDirectExit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ body
        have firstEq := congrArg Prod.fst (Result.ok_injective call)
        change bad.1 = .Ok art at firstEq
        rw [errEq] at firstEq
        cases firstEq
      | inr good =>
        obtain ⟨actual, nextInput, rest, afterSeen, afterCount⟩ := good
        obtain ⟨ids, startTables, parsed, directEq, nameEq, hashEq, tcEq, provEq, tables⟩ :=
          bootstrapReadDirectSpec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ body
        cases Result.ok_injective call
        obtain ⟨text, named, readName⟩ := ModuleCodec.reader_text_fields gotName
        have raw : stored = nm := by
          unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at allocated
          exact (Result.ok_injective allocated).symm
        have proofParsed :
            readBootstrapDirect count.val (ModuleCodec.remainingBytes startDirect) =
              some (actual.direct.val.map (·.val), ModuleCodec.remainingBytes startTables) := by
          simpa [alloc.vec.Vec.with_capacity] using (directEq.symm ▸ parsed)
        exact ⟨nm, text, count, afterName, startDirect, startTables, named, readName,
          nameEq.trans raw, hashEq, tcEq, provEq, gotCount, proofParsed, raw ▸ tables⟩

private def readsExactly {α : Type} (p : Cursor α) (width : Nat) : Prop :=
  ∀ input x tail, p input = some (x, tail) → width ≤ input.length ∧ tail = input.drop width

private theorem readTakeExactly (n : Nat) : readsExactly (Leap.Image.take n) n := by
  intro input x tail parsed
  unfold Leap.Image.take at parsed
  split at parsed
  · rename_i fits
    exact ⟨fits, (Prod.mk.inj (Option.some.inj parsed)).2.symm⟩
  · cases parsed

private theorem readPureExactly {α : Type} (x : α) : readsExactly (pure x : Cursor α) 0 := by
  intro input y tail parsed
  rw [← (Prod.mk.inj (Option.some.inj parsed)).2]
  simp

private theorem readBindExactly {α β : Type} {p : Cursor α} {f : α → Cursor β} {m n : Nat}
    (initial : readsExactly p m) (after : ∀ x, readsExactly (f x) n) :
    readsExactly (p >>= f) (m + n) := by
  intro input y tail parsed
  rw [cursor_bind_apply] at parsed
  obtain ⟨⟨x, xs⟩, got, left⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨mFits, rem₁⟩ := initial input x xs got
  obtain ⟨nFits, rem₂⟩ := after x xs y tail left
  rw [rem₁, List.length_drop] at nFits
  exact ⟨by omega, by rw [rem₂, rem₁, List.drop_drop]⟩

private theorem readU32Exactly : readsExactly Leap.Image.readU32 4 := by
  unfold Leap.Image.readU32
  simpa only [Nat.add_zero] using readBindExactly (readTakeExactly 4) (fun _ => readPureExactly _)

private theorem readCountExactly (width : Nat) : readsExactly (Leap.Image.readCount width) 4 := by
  intro source count rest parsed
  unfold Leap.Image.readCount at parsed
  rw [cursor_bind_apply] at parsed
  obtain ⟨⟨word, after⟩, read, sized⟩ := Option.bind_eq_some_iff.mp parsed
  change (if word > after.length / width then (do (failure : Cursor PUnit); pure word)
    else pure word : Cursor Nat) after = _ at sized
  by_cases tooLarge : word > after.length / width
  · rw [ite_eq_left tooLarge] at sized
    cases sized
  · rw [ite_eq_right tooLarge] at sized
    cases Option.some.inj sized
    exact readU32Exactly _ _ _ read

private theorem readByteExactly : readsExactly Leap.Image.readByte 1 := by
  intro xs x rest got
  cases xs with
  | nil => cases got
  | cons b bs =>
    rw [readByte_cons] at got
    cases Option.some.inj got
    simp

private theorem readIdExactly (bound : Nat) : readsExactly (Leap.Image.readId bound) 4 := by
  unfold Leap.Image.readId
  have step (x : Nat) :
      readsExactly (if x ≥ bound then (do (failure : Cursor PUnit); pure x) else pure x) 0 := by
    split
    · intro xs v tail bad
      cases bad
    · exact readPureExactly _
  simpa only [Nat.add_zero] using readBindExactly readU32Exactly step

private theorem readRowExactly (bound : Nat) : readsExactly (Leap.Image.readRow bound) 44 := by
  unfold Leap.Image.readRow
  exact readBindExactly (readIdExactly bound) fun _ =>
    readBindExactly (readIdExactly bound) fun _ =>
    readBindExactly (readTakeExactly 32) fun _ =>
    readBindExactly readU32Exactly fun _ => readPureExactly _

private theorem readLevelExactly :
    readsExactly (do let l ← Leap.Image.readU32; let param ← Leap.Image.readByte; pure (l, param)) 5 := by
  exact readBindExactly readU32Exactly fun _ => readBindExactly readByteExactly fun _ => readPureExactly _

private def readBootstrapN {α : Type} (reader : Cursor α) : Nat → Cursor (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← reader
    let tail ← readBootstrapN reader n
    pure (x :: tail)

private theorem readBootstrapN_mapM {α : Type} (reader : Cursor α) (n : Nat) :
    readBootstrapN reader n = (List.range n).mapM (fun _ => reader) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [readBootstrapN, List.mapM_cons, List.mapM_map, Function.comp_def, ih]

private theorem readBootstrapNExactly {α : Type} {reader : Cursor α} {width : Nat}
    (one : readsExactly reader width) (n : Nat) :
    readsExactly (readBootstrapN reader n) (n * width) := by
  induction n with
  | zero => simpa only [readBootstrapN, Nat.zero_mul] using (readPureExactly ([] : List α))
  | succ n ih =>
    have step := readBindExactly one (fun x =>
      readBindExactly ih (fun xs => readPureExactly (x :: xs)))
    simpa only [readBootstrapN, Nat.succ_mul, Nat.add_zero, Nat.add_comm] using step

private theorem tablePayloadWithSuffix {bound : Nat} {bs suffix : List UInt8}
    {names : List Nat} {levels : List (Nat × Nat)} {terms : List Nat} {rows : List BootRow}
    (decoded : decodeArtifactTables bound bs = some (names, levels, terms, rows)) :
    ∃ (nn nl nt nd : Nat) (afterNamesCount afterNames afterLevelsCount afterLevels afterTermsCount afterTerms
        afterDeclsCount : List UInt8),
      Leap.Image.readCount 4 (bs ++ suffix) = some (nn, afterNamesCount) ∧
      Leap.Image.take (nn * 4) afterNamesCount = some (afterNamesCount.take (nn * 4), afterNames) ∧
      Leap.Image.readCount 5 afterNames = some (nl, afterLevelsCount) ∧
      Leap.Image.take (nl * 5) afterLevelsCount = some (afterLevelsCount.take (nl * 5), afterLevels) ∧
      Leap.Image.readCount 4 afterLevels = some (nt, afterTermsCount) ∧
      Leap.Image.take (nt * 4) afterTermsCount = some (afterTermsCount.take (nt * 4), afterTerms) ∧
      Leap.Image.readCount 44 afterTerms = some (nd, afterDeclsCount) ∧
      readBootstrapN (Leap.Image.readRow bound) nd afterDeclsCount = some (rows, suffix) := by
  have body := decodeArtifactTables_go decoded suffix
  unfold tablesGo at body
  rw [cursor_bind_apply] at body
  obtain ⟨⟨readNames, remNames⟩, namesRead, body⟩ := Option.bind_eq_some_iff.mp body
  rw [cursor_bind_apply] at body
  obtain ⟨⟨readLevels, remLevels⟩, levelsRead, body⟩ := Option.bind_eq_some_iff.mp body
  rw [cursor_bind_apply] at body
  obtain ⟨⟨readTerms, remTerms⟩, termsRead, body⟩ := Option.bind_eq_some_iff.mp body
  rw [cursor_bind_apply] at body
  obtain ⟨⟨nd, declsAfterCount⟩, declsCount, body⟩ := Option.bind_eq_some_iff.mp body
  rw [cursor_bind_apply] at body
  obtain ⟨⟨decls, endBytes⟩, declsRead, body⟩ := Option.bind_eq_some_iff.mp body
  cases Option.some.inj body
  have readTable (source leftover : List UInt8) (values : List Nat)
      (parsed : Leap.Image.readU32Table source = some (values, leftover)) :
      ∃ n afterCount, Leap.Image.readCount 4 source = some (n, afterCount) ∧
        Leap.Image.take (n * 4) afterCount = some (afterCount.take (n * 4), leftover) := by
    unfold Leap.Image.readU32Table at parsed
    rw [cursor_bind_apply] at parsed
    obtain ⟨⟨n, afterCount⟩, count, rest⟩ := Option.bind_eq_some_iff.mp parsed
    rw [← readBootstrapN_mapM] at rest
    obtain ⟨inside, remains⟩ := readBootstrapNExactly readU32Exactly n _ _ _ rest
    exact ⟨n, afterCount, count, by simp only [Leap.Image.take, inside, ↓reduceIte, remains]⟩
  obtain ⟨nn, afterNamesCount, readNamesCount, tookNames⟩ := readTable _ _ _ namesRead
  obtain ⟨nt, afterTermsCount, readTermsCount, tookTerms⟩ := readTable _ _ _ termsRead
  unfold Leap.Image.readLevelTable at levelsRead
  rw [cursor_bind_apply] at levelsRead
  obtain ⟨⟨nl, afterLevelsCount⟩, readLevelsCount, levelsRead⟩ := Option.bind_eq_some_iff.mp levelsRead
  rw [← readBootstrapN_mapM] at levelsRead
  obtain ⟨fits, remains⟩ := readBootstrapNExactly readLevelExactly nl _ _ _ levelsRead
  refine ⟨nn, nl, nt, nd, afterNamesCount, remNames, afterLevelsCount, remLevels, afterTermsCount, remTerms,
    declsAfterCount, readNamesCount, tookNames, readLevelsCount, ?_, readTermsCount, tookTerms, declsCount, ?_⟩
  · simp only [Leap.Image.take, fits, remains, ↓reduceIte]
  · rwa [readBootstrapN_mapM]



private theorem bootstrapRangeMatch {start tail : parse.artifact.wire.Reader} {width length : Usize}
    {rg : core.ops.range.Range Usize} {count : Nat} {afterCount after : List UInt8}
    (positive : 0 < width.val) (inside : start.remaining.val.length ≤ length.val)
    (call : parse.artifact.io.bootstrap.table_range start length width = .ok (.Ok rg, tail))
    (countRead : Leap.Image.readCount width.val (ModuleCodec.remainingBytes start) =
      some (count, afterCount))
    (payloadRead : Leap.Image.take (count * width.val) afterCount =
      some (afterCount.take (count * width.val), after)) :
    ModuleCodec.remainingBytes tail = after ∧ tail.remaining.val.length ≤ start.remaining.val.length ∧
      rg.start.val = length.val - afterCount.length ∧ rg.end.val = rg.start.val + count * width.val := by
  obtain ⟨actual, rest, bytes, actualCount, actualPayload, rangeStart, rangeEnd⟩ :=
    tableRangeSource positive inside call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actualCount.symm.trans countRead))
  have afterEq := (Prod.mk.inj (Option.some.inj (actualPayload.symm.trans payloadRead))).2
  have countLen := (readCountExactly _ _ _ _ countRead).2
  have payloadLen := (readTakeExactly _ _ _ _ payloadRead).2
  have tailLen := congrArg List.length (afterEq.trans (payloadLen.trans (congrArg (List.drop _) countLen)))
  simp only [ModuleCodec.remainingBytes, List.length_map, List.length_drop] at tailLen
  exact ⟨afterEq, by omega, rangeStart, rangeEnd⟩

private theorem readBootstrapRows_eq (bound n : Nat) :
    readBootstrapRows bound n = readBootstrapN (Leap.Image.readRow bound) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [readBootstrapRows, readBootstrapN, ih]

private theorem bootstrapSubslice {raw : Slice U8} {start stop : Usize} {written before after : List UInt8}
    (wire : bytesOfU8List raw.val = before ++ written ++ after)
    (lo : start.val = before.length) (hi : stop.val = before.length + written.length) :
    ∃ bytes, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) raw
      { start, «end» := stop } = .ok bytes ∧ bytesOfU8List bytes.val = written := by
  have lf := congrArg List.length wire
  simp only [bytesOfU8List, List.length_map, List.length_append] at lf
  have valid : start ≤ stop := by change start.val ≤ stop.val; omega
  have inside : stop.val ≤ raw.val.length := by omega
  have read := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start, «end» := stop } raw valid inside
  obtain ⟨bytes, call, contents, _⟩ := spec_eq_ok read
  refine ⟨bytes, call, ?_⟩
  simp only [contents, bytesOfU8List, List.slice, List.map_take, List.map_drop]
  change ((bytesOfU8List raw.val).drop start.val).take (stop.val - start.val) = written
  rw [lo, hi, wire, Nat.add_sub_cancel_left, List.append_assoc, List.drop_left, List.take_left]

private theorem bootstrapDataRead {image : flat.Image} {data : flat.Data} {raw : Slice U8}
    (hSection : flat.Image.section image flat.BOOTSTRAP = .ok data)
    (hBootstrap : flat.Image.bootstrap image = .ok raw) : flat.Data.bytes data = .ok raw := by
  unfold flat.Image.section at hSection
  unfold flat.Image.bootstrap at hBootstrap
  simp only [lift, Std.bind_ok] at hSection hBootstrap
  obtain ⟨selected, read, hSection⟩ := bind_eq_ok hSection
  rw [data_clone_eq] at hSection
  cases Result.ok_injective hSection
  rwa [read, Std.bind_ok] at hBootstrap

private theorem remainingLength {r : parse.artifact.wire.Reader} :
    (ModuleCodec.remainingBytes r).length = r.remaining.val.length := List.length_map ..

private theorem bootstrapSuffixSplit {full xs y z : List UInt8}
    (anchor : xs = full.drop (full.length - xs.length)) (written : xs = y ++ z) :
    full = full.take (full.length - xs.length) ++ y ++ z := by
  calc
    full = full.take (full.length - xs.length) ++ full.drop (full.length - xs.length) :=
      (List.take_append_drop _ _).symm
    _ = _ := by rw [← anchor, written, List.append_assoc]

private structure BootstrapTablesLayout (image : flat.Image) (nameBound : Nat) (table : storage.packed.MappedArtifactRows)
    (encoded : List UInt8) (rows : List BootRow) : Prop where
  nameBound : table.name_bound.val = nameBound
  levelBound : flat.Image.records image flat.LEVELS = .ok table.level_bound
  encoded : ∃ raw, table.encoded_tables = .ok raw ∧ bytesOfU8List raw.val = encoded
  declarationBytes : ∃ raw : Slice U8, ∃ bound : Nat, ∃ suffix : List UInt8,
    flat.Data.bytes table.data = .ok raw ∧
    table.declarations.start.val + rows.length * 44 = table.declarations.end.val ∧
    table.declarations.end.val ≤ raw.val.length ∧
    readBootstrapRows bound rows.length ((bytesOfU8List raw.val).drop table.declarations.start.val) =
      some (rows, suffix)

private theorem readBootstrapRows_length {bound n : Nat} {xs ys : List UInt8} {rows : List BootRow}
    (read : readBootstrapRows bound n xs = some (rows, ys)) : n = rows.length := by
  induction n generalizing xs ys rows with
  | zero =>
    have shape := (Prod.mk.inj (Option.some.inj read)).1
    subst rows
    rfl
  | succ n ih =>
    unfold readBootstrapRows at read
    rw [cursor_bind_apply] at read
    obtain ⟨⟨head, bytes⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
    rw [cursor_bind_apply] at read
    obtain ⟨⟨rest, remaining⟩, hrest, read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj read
    exact congrArg Nat.succ (ih hrest)

private theorem bootstrapTablesMatch {image : flat.Image} {input out : parse.Input} {module : U32}
    {nm : Str} {direct : Slice U32} {rowInput tail : parse.artifact.wire.Reader}
    {art : parse.artifact.Installed} {owners : Slice U32} {encoded suffix : List UInt8}
    {bound : Nat} {contents : List Nat × List (Nat × Nat) × List Nat × List BootRow}
    (read : BootstrapReadTables image input out module owners nm direct rowInput tail art)
    (anchored : ∀ data, flat.Image.bootstrap image = .ok data →
      ModuleCodec.remainingBytes rowInput = (bytesOfU8List data.val).drop
        (data.val.length - rowInput.remaining.val.length))
    (boundEq : ∀ n : Usize, flat.Image.records image flat.NAMES = .ok n → n.val = bound)
    (initial : ModuleCodec.remainingBytes rowInput = encoded ++ suffix)
    (decoded : decodeArtifactTables bound encoded = some contents) :
    ∃ (named : parse.Input) (ord : U32),
        parse.views.bootstrap.Input.restore_bootstrap_module input module nm direct = .ok (.Ok ord, named) ∧
        BootstrapCopyTrace contents.2.2.2 named out ∧ BootstrapImageOwnerReads image owners ord contents.2.2.2 ∧
          ModuleCodec.remainingBytes tail = suffix ∧
          BootstrapTablesLayout image bound art.rows encoded contents.2.2.2 := by
  obtain ⟨named, ord, boot, names, levels, terms, decls, nameBound, rowCount, rows, registered, bootRead,
    readNames, readLevels, readTerms, readCount, nameCount, readRows, copied, ownerReads, data, declStart, declEnd, namesBound, levelsBound⟩ := read
  obtain ⟨nn, nl, nt, nd, afterNamesCount, afterNames, afterLevelsCount, afterLevels, afterTermsCount,
    afterTerms, afterDeclsCount, namesCount, namesPayload, levelsCount, levelsPayload, termsCount,
    termsPayload, declsCount, declsPayload⟩ := tablePayloadWithSuffix (suffix := suffix) decoded
  have boundActual := boundEq nameBound nameCount
  have anchor := anchored boot bootRead
  have rowLen := congrArg List.length anchor
  simp only [remainingLength, bytesOfU8List, List.length_drop, List.length_map] at rowLen
  have rowWithin : rowInput.remaining.val.length ≤ (Slice.len boot).val := by
    change rowInput.remaining.val.length ≤ boot.val.length
    omega
  rw [← initial] at namesCount
  obtain ⟨namesTail, namesWithin, namesStart, _⟩ := bootstrapRangeMatch (by decide) rowWithin readNames namesCount namesPayload
  rw [← namesTail] at levelsCount
  obtain ⟨levelsTail, levelsWithin, _, _⟩ := bootstrapRangeMatch (by decide) (namesWithin.trans rowWithin)
    readLevels levelsCount levelsPayload
  rw [← levelsTail] at termsCount
  obtain ⟨termsTail, termsWithin, _, _⟩ := bootstrapRangeMatch (by decide) (levelsWithin.trans (namesWithin.trans rowWithin))
    readTerms termsCount termsPayload
  rw [← termsTail] at declsCount
  have countFound := (bootstrapCountDecode (by decide) readCount).1
  have fields := Prod.mk.inj (Option.some.inj (countFound.symm.trans declsCount))
  rw [← fields.1, ← fields.2, ← boundActual] at declsPayload
  change readBootstrapN (Leap.Image.readRow nameBound.val) rowCount.val (ModuleCodec.remainingBytes decls) = _ at declsPayload
  rw [← readBootstrapRows_eq, readRows] at declsPayload
  obtain ⟨rfl, suffixEq⟩ := Prod.mk.inj (Option.some.inj declsPayload)
  have startDrop := (readCountExactly _ _ _ _ namesCount).2
  have startLen := congrArg List.length startDrop
  simp only [remainingLength, List.length_drop] at startLen
  have atLeast : 4 ≤ rowInput.remaining.val.length := by
    have h := (readCountExactly _ _ _ _ namesCount).1
    rw [remainingLength] at h
    exact h
  have tableStart : (art.rows.names.start.wrapping_sub 4#usize).val =
      boot.val.length - rowInput.remaining.val.length := by
    have enough : (4#usize : Usize).val ≤ art.rows.names.start.val := by
      change 4 ≤ art.rows.names.start.val
      rw [namesStart]
      change rowInput.remaining.val.length ≤ boot.val.length at rowWithin
      change 4 ≤ boot.val.length - afterNamesCount.length
      omega
    change (UScalar.wrapping_sub art.rows.names.start 4#usize).val = _
    rw [Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ enough, namesStart]
    change boot.val.length - afterNamesCount.length - 4 = _
    change rowInput.remaining.val.length ≤ boot.val.length at rowWithin
    omega
  have rawLen := congrArg List.length initial
  have suffixLen := congrArg List.length suffixEq
  simp only [remainingLength, List.length_append] at rawLen suffixLen
  have tailWithin : tail.remaining.val.length ≤ boot.val.length := by
    change rowInput.remaining.val.length ≤ boot.val.length at rowWithin
    omega
  have declarationEnd : art.rows.declarations.end.val = boot.val.length - tail.remaining.val.length := by
    rw [declEnd]
    change (UScalar.wrapping_sub boot.len tail.remaining.len).val = _
    exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ tailWithin
  have tableEnd : art.rows.declarations.end.val =
      ((bytesOfU8List boot.val).take (boot.val.length - rowInput.remaining.val.length)).length + encoded.length := by
    rw [declarationEnd, List.length_take]
    simp only [bytesOfU8List, List.length_map]
    change rowInput.remaining.val.length ≤ boot.val.length at rowWithin
    omega
  have wire : bytesOfU8List boot.val =
      (bytesOfU8List boot.val).take (boot.val.length - rowInput.remaining.val.length) ++ encoded ++ suffix := by
    have exactAnchor : ModuleCodec.remainingBytes rowInput =
        (bytesOfU8List boot.val).drop ((bytesOfU8List boot.val).length - (ModuleCodec.remainingBytes rowInput).length) := by
      simpa only [bytesOfU8List, List.length_map, remainingLength] using anchor
    simpa only [bytesOfU8List, List.length_map, remainingLength] using bootstrapSuffixSplit exactAnchor initial
  have readData := bootstrapDataRead data bootRead
  have fullTables : ∃ slice, art.rows.encoded_tables = .ok slice ∧ bytesOfU8List slice.val = encoded := by
    have subStart : (art.rows.names.start.wrapping_sub 4#usize).val =
        ((bytesOfU8List boot.val).take (boot.val.length - rowInput.remaining.val.length)).length := by
      rw [tableStart, List.length_take]
      simp only [bytesOfU8List, List.length_map]
      omega
    obtain ⟨slice, call, same⟩ := bootstrapSubslice wire subStart tableEnd
    refine ⟨slice, ?_, same⟩
    unfold storage.packed.MappedArtifactRows.encoded_tables
    simpa only [readData, Std.bind_ok, lift] using call
  have namesDrop := (readTakeExactly _ _ _ _ namesPayload).2
  have levelsDrop := (readTakeExactly _ _ _ _ levelsPayload).2
  have termsDrop := (readTakeExactly _ _ _ _ termsPayload).2
  have levelCountDrop := (readCountExactly _ _ _ _ levelsCount).2
  have termCountDrop := (readCountExactly _ _ _ _ termsCount).2
  have declCountDrop := (readCountExactly _ _ _ _ declsCount).2
  have declDrop : ModuleCodec.remainingBytes decls = (ModuleCodec.remainingBytes rowInput).drop
      (4 + nn * 4 + 4 + nl * 5 + 4 + nt * 4 + 4) := by
    rw [fields.2, declCountDrop, termsTail, termsDrop, termCountDrop, levelsTail, levelsDrop,
      levelCountDrop, namesTail, namesDrop, startDrop]
    simp only [List.drop_drop]
  have declDrops : ModuleCodec.remainingBytes decls = (bytesOfU8List boot.val).drop
      (boot.val.length - rowInput.remaining.val.length + (4 + nn * 4 + 4 + nl * 5 + 4 + nt * 4 + 4)) := by
    rw [declDrop, anchor, List.drop_drop]
  have countFits := (bootstrapCountDecode (by decide) readCount).2.1
  change rowCount.val * 44 ≤ decls.remaining.val.length at countFits
  have countEnd : 4 ≤ terms.remaining.val.length := by
    have h := (readCountExactly _ _ _ _ declsCount).1
    rw [remainingLength] at h
    exact h
  have declLen := congrArg List.length declCountDrop
  simp only [remainingLength, List.length_drop] at declLen
  have declWithin : decls.remaining.val.length ≤ boot.val.length := by
    change rowInput.remaining.val.length ≤ boot.val.length at rowWithin
    rw [← fields.2, remainingLength] at declLen
    omega
  have declOffset : art.rows.declarations.start.val = boot.val.length - decls.remaining.val.length := by
    rw [declStart]
    change (UScalar.wrapping_sub boot.len decls.remaining.len).val = _
    exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ declWithin
  have declAnchor : ModuleCodec.remainingBytes decls = (bytesOfU8List boot.val).drop art.rows.declarations.start.val := by
    rw [declOffset]
    have lens := congrArg List.length declDrops
    simp only [remainingLength, List.length_drop, bytesOfU8List, List.length_map] at lens
    by_cases zero : decls.remaining.val.length = 0
    · have h0 := List.eq_nil_of_length_eq_zero (remainingLength.trans zero)
      rw [h0, zero, Nat.sub_zero]
      apply (List.drop_eq_nil_of_le _).symm
      simp [bytesOfU8List]
    · rw [declDrops]
      congr 1
      omega
  have declFinal := readBootstrapNExactly (readRowExactly nameBound.val) rowCount.val _ _ _
    (by rwa [← readBootstrapRows_eq])
  have declCountLen : rowCount.val = contents.2.2.2.length := by
    exact readBootstrapRows_length readRows
  refine ⟨named, ord, registered, copied, ownerReads, suffixEq, ⟨by rw [namesBound, boundActual], levelsBound, fullTables, ?_⟩⟩
  refine ⟨boot, nameBound.val, ModuleCodec.remainingBytes tail, readData, ?_, by omega, ?_⟩
  · have lens := congrArg List.length declFinal.2
    simp only [remainingLength, List.length_drop] at lens
    rw [declarationEnd, declOffset, ← declCountLen]
    omega
  · rwa [← declAnchor, ← declCountLen]

private theorem restoreBootstrapNameFrame {s s' : parse.Input} {modIdx : U32}
    {nm : Str} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : parse.views.Input.name_native_module s modIdx nm = .ok (r, s')) :
    s' = { s with views := s'.views } := by
  unfold parse.views.Input.name_native_module at call
  unwind call
  all_goals
    cases (Prod.mk.inj (Result.ok_injective call)).2
    rfl

private theorem restoreBootstrapModuleFrame {s s' : parse.Input} {modIdx : U32}
    {nm : Str} {direct : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (call : parse.views.bootstrap.Input.restore_bootstrap_module s modIdx nm direct = .ok (r, s')) :
    s' = { s with views := s'.views } := by
  unfold parse.views.bootstrap.Input.restore_bootstrap_module at call
  obtain ⟨⟨r₁, named⟩, nameCall, call⟩ := bind_eq_ok call
  have nameShape := restoreBootstrapNameFrame nameCall
  cases r₁ with
  | Err err =>
    cases (Prod.mk.inj (Result.ok_injective call)).2
    exact nameShape
  | Ok u =>
    obtain ⟨⟨r₂, views⟩, made, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).2
    conv_lhs => rw [nameShape]

private theorem restoreBootstrapCopyFrame {s s' : parse.Input} {n disp : U32} {seen : Bool}
    (call : parse.views.bootstrap.Input.restore_bootstrap_copy s n disp seen = .ok s') :
    s' = { s with views := s'.views } := by
  unfold parse.views.bootstrap.Input.restore_bootstrap_copy at call
  unwind call
  all_goals
    cases Result.ok_injective call
    rfl

private theorem finishBootstrapFrame {s s' : parse.Input} {owners : storage.packed.OwnerMap}
    (call : parse.views.bootstrap.Input.finish_bootstrap_declarations s owners = .ok s') :
    s' = { s with
      views := { s.views with owners }
      context := s'.context
      generations := s'.generations
      fingerprints := s'.fingerprints } := by
  unfold parse.views.bootstrap.Input.finish_bootstrap_declarations at call
  obtain ⟨mid, forget, refresh⟩ := bind_eq_ok call
  unfold declaration.identical.Input.forget_fingerprints at forget
  obtain ⟨fp, _, forget⟩ := bind_eq_ok forget
  cases Result.ok_injective forget
  obtain ⟨_, _, rfl⟩ := Leap.Image.refresh_context_shape refresh
  rfl

private def BootstrapOnlyViews (s s' : parse.Input) : Prop :=
  s' = { s with views := s'.views }

private theorem BootstrapOnlyViews.trans {a b c : parse.Input}
    (ab : BootstrapOnlyViews a b) (bc : BootstrapOnlyViews b c) : BootstrapOnlyViews a c := by
  unfold BootstrapOnlyViews at ab bc ⊢
  conv_lhs => rw [bc, ab]

private def bootstrapRowsInput : Sum BootstrapReadStep BootstrapReadResult → parse.Input
  | .inl r => r.2.1
  | .inr r => r.2.1

private def bootstrapDirectInput : Sum BootstrapReadResult BootstrapReadStep → parse.Input
  | .inl r => r.2.1
  | .inr r => r.2.1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem bootstrapReadRowsFrame (owners : Slice U32) :
    ∀ (iter : core.ops.range.Range Usize) (input : parse.Input) (image : flat.Image)
      (reader : parse.artifact.wire.Reader) (seen : Slice U64)
      (seenCount : Usize) (module : U32) (hash toolchain : Array U8 32#usize)
      (provenance : parse.artifact.manifest.Provenance) (nm : Str)
      (count : Usize) (direct : alloc.vec.Vec U32) (ordinal : U32) (length : Usize)
      (names levels terms : core.ops.range.Range Usize) (nameBound rowCount start : Usize)
      (decls : Slice U32) (i i₁ : Usize) (s s₁ s₂ s₃ s₄ s₅ : Slice U8)
      (reply : Sum BootstrapReadStep BootstrapReadResult),
      parse.artifact.io.bootstrap.read_module_loop0_loop0 owners iter input image reader seen seenCount
        module hash toolchain provenance nm count direct ordinal length names levels terms nameBound
        rowCount start decls i i₁ s s₁ s₂ s₃ s₄ s₅ = .ok reply →
      BootstrapOnlyViews input (bootstrapRowsInput reply) := by
  partial_induct parse.artifact.io.bootstrap.read_module_loop0_loop0
  intro loop ih iter input image reader seen seenCount module hash tc provenance nm count direct
    ordinal length names levels terms nameBound rowCount start decls i i₁ s s₁ s₂ s₃ s₄ s₅
    reply call
  unwind call using [restoreBootstrapCopyFrame]
  all_goals
    first
    | cases Result.ok_injective call
      first | rfl | exact (by assumption : BootstrapOnlyViews input _)
    | have frames := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
      exact BootstrapOnlyViews.trans (by assumption) frames

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem bootstrapReadDirectFrame (owners : Slice U32) :
    ∀ (input : parse.Input) (image : flat.Image) (reader : parse.artifact.wire.Reader) (seen : Slice U64)
      (seenCount : Usize) (module : U32) (hash toolchain : Array U8 32#usize)
      (provenance : parse.artifact.manifest.Provenance) (nm : Str)
      (count : Usize) (direct : alloc.vec.Vec U32) (iter : core.ops.range.Range Usize) (s : Slice U8)
      (reply : Sum BootstrapReadResult BootstrapReadStep),
      parse.artifact.io.bootstrap.read_module_loop0 owners input image reader seen seenCount module
        hash toolchain provenance nm count direct iter s = .ok reply →
      BootstrapOnlyViews input (bootstrapDirectInput reply) := by
  partial_induct parse.artifact.io.bootstrap.read_module_loop0
  intro loop ih input image reader seen seenCount module hash tc provenance nm count direct iter s reply call
  unwind call using [restoreBootstrapModuleFrame]
  all_goals
    first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
    | cases Result.ok_injective call
      first
      | rfl
      | apply BootstrapOnlyViews.trans (by assumption)
        subst_vars
        exact bootstrapReadRowsFrame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
      | exact (by assumption : BootstrapOnlyViews input _)

private theorem readBootstrapModuleFrame {s s' : parse.Input} {img : flat.Image}
    {reader tail : parse.artifact.wire.Reader} {owners : Slice U32}
    {seen seen' : Slice U64} {seenCount seenCount' : Usize} {module : U32}
    {hash toolchain : Array U8 32#usize} {provenance : parse.artifact.manifest.Provenance}
    {art : parse.artifact.Installed}
    (call : parse.artifact.io.bootstrap.read_module s img reader owners seen seenCount module hash
      toolchain provenance = .ok (.Ok art, s', tail, seen', seenCount')) : BootstrapOnlyViews s s' := by
  unfold parse.artifact.io.bootstrap.read_module at call
  unwind call
  all_goals cases Result.ok_injective call
  all_goals
    first
    | rfl
    | subst_vars
      exact bootstrapReadDirectFrame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

/-! ### Registry restore trace -/

/-- The decoder rebuilds module views before installing the mapped ownership table and
refreshing the checker context. -/
private def BootstrapCoreKept (s out : parse.Input) : Prop :=
  ∃ (staged : parse.Input) (owners : storage.packed.OwnerMap),
    BootstrapOnlyViews s staged ∧
    parse.views.bootstrap.Input.finish_bootstrap_declarations staged owners = .ok out

private theorem BootstrapCoreKept.prepend {a b c : parse.Input}
    (ab : BootstrapOnlyViews a b) (bc : BootstrapCoreKept b c) : BootstrapCoreKept a c := by
  obtain ⟨mid, owners, kept, finish⟩ := bc
  exact ⟨mid, owners, ab.trans kept, finish⟩

private theorem bootstrapViewArtifacts {a b : parse.Input}
    (h : BootstrapOnlyViews a b) (arts : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)) :
    BootstrapOnlyViews a {b with views := {b.views with artifacts := arts}} := by
  unfold BootstrapOnlyViews at h ⊢
  conv_lhs => rw [h]

private theorem BootstrapCoreKept.finish {a b : parse.Input} {owners : storage.packed.OwnerMap}
    (call : parse.views.bootstrap.Input.finish_bootstrap_declarations a owners = .ok b) :
    BootstrapCoreKept a b :=
  ⟨a, owners, rfl, call⟩

private theorem BootstrapCoreKept.shape {a b : parse.Input} (h : BootstrapCoreKept a b) :
    b = { a with
      views := b.views
      context := b.context
      generations := b.generations
      fingerprints := b.fingerprints } := by
  obtain ⟨staged, owners, kept, finish⟩ := h
  have shape := finishBootstrapFrame finish
  have views := congrArg parse.Input.views shape
  change b.views = { staged.views with owners } at views
  unfold BootstrapOnlyViews at kept
  conv_lhs => rw [shape, kept]
  rw [views]

private theorem BootstrapCoreKept.caches {seed out : parse.Input}
    (h : BootstrapCoreKept seed out) (built : ContextBuilt seed) :
    CachedContextOK out ∧ declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok out.fingerprints := by
  obtain ⟨staged, owners, kept, finish⟩ := h
  unfold parse.views.bootstrap.Input.finish_bootstrap_declarations at finish
  obtain ⟨ready, forgot, refreshed⟩ := bind_eq_ok finish
  unfold declaration.identical.Input.forget_fingerprints at forgot
  obtain ⟨fp, fresh, forgot⟩ := bind_eq_ok forgot
  cases Result.ok_injective forgot
  have context : ContextBuilt staged := by
    unfold BootstrapOnlyViews at kept
    unfold ContextBuilt
    rw [kept]
    exact built
  have rebuilt : ContextBuilt { staged with
      views := { staged.views with owners }
      fingerprints := fp } := context
  have cache := refresh_context_cached rebuilt refreshed
  have fpEq := congrArg parse.Input.fingerprints cache.1
  change out.fingerprints = fp at fpEq
  exact ⟨cache.2.2.2, fpEq.symm ▸ fresh⟩

private theorem BootstrapCoreKept.packed {seed out : parse.Input} {rows : U32 → Option env.Decl}
    (h : BootstrapCoreKept seed out) (packed : RepPacked seed rows)
    (owner : OwnerMapOK out.views.owners) : RepPacked out rows := by
  rw [h.shape]
  have lengths := packed.bounded
  refine { packed with
    bounded := ⟨lengths.packed, lengths.extra, lengths.levelArgs, lengths.wideMasks,
      lengths.nats, lengths.strs, lengths.freeBounds, lengths.levels, lengths.names, lengths.nameKeys⟩
    baseCoherence := ?_
    ownerMapOK := owner }
  obtain ⟨img, shared, extending⟩ := packed.baseCoherence
  refine ⟨img, shared, ?_⟩
  intro image same
  obtain ⟨witness⟩ := extending image same
  exact ⟨{ witness with }⟩

/-- The registration calls executed by the decoder in the order of the verified sections. -/
private inductive BootstrapRestoreTrace (img : flat.Image) (toolchain : Array U8 32#usize)
    (mapping : Slice U32) (range : core.ops.range.Range Usize) (count : Usize)
    (sections : Slice (U32 × Array U8 32#usize)) :
    List (U32 × Array U8 32#usize) → List Nat → parse.Input → parse.artifact.wire.Reader → parse.Input → Prop
  | finish {input out : parse.Input} {reader : parse.artifact.wire.Reader}
      {idx : storage.packed.DenseIndex} {data : flat.Data} {owners : storage.packed.OwnerMap}
      (index : storage.packed.DenseIndex.new img flat.DECL_INDEX = .ok idx)
      (bytes : flat.Image.section img flat.BOOTSTRAP = .ok data)
      (made : storage.packed.OwnerMap.from_mapped idx data range count = .ok owners)
      (finalize : parse.views.bootstrap.Input.finish_bootstrap_declarations input owners = .ok out)
      (layout : parse.views.bootstrap.Input.bootstrap_layout_matches out sections = .ok true)
      (endOfBytes : reader.end = .ok (.Ok ())) :
      BootstrapRestoreTrace img toolchain mapping range count sections (List.nil : List (U32 × Array U8 32#usize)) ([] : List Nat) input reader out
  | next {items : List (U32 × Array U8 32#usize)} {tags : List Nat} {idx : U32} {digest : Array U8 32#usize}
      {input afterRows out : parse.Input} {reader rest : parse.artifact.wire.Reader}
      {seen seen' : Slice U64} {size size' : Usize} {provenance : parse.artifact.manifest.Provenance}
      {actual : parse.artifact.Installed} {arts : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
      (read : parse.artifact.io.bootstrap.read_module input img reader mapping seen size idx digest
        toolchain provenance = .ok (.Ok actual, afterRows, rest, seen', size'))
      (stored : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord afterRows.views.artifacts idx actual = .ok arts)
      (next : BootstrapRestoreTrace img toolchain mapping range count sections items tags
        { afterRows with views := { afterRows.views with artifacts := arts } } rest out) :
      BootstrapRestoreTrace img toolchain mapping range count sections ((idx, digest) :: items) (provenanceByte provenance :: tags) input reader out

private theorem BootstrapRestoreTrace.core {img : flat.Image} {tc : Array U8 32#usize}
    {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × Array U8 32#usize)}
    {items : List (U32 × Array U8 32#usize)} {tags : List Nat} {input out : parse.Input} {reader : parse.artifact.wire.Reader}
    (trace : BootstrapRestoreTrace img tc mapping range count sections items tags input reader out) :
    BootstrapCoreKept input out := by
  induction trace with
  | finish _ _ _ finalize _ => exact .finish finalize
  | next read _ _ ih => exact ih.prepend (bootstrapViewArtifacts (readBootstrapModuleFrame read) _)

private theorem readBootstrapIdentity {r r₁ r₂ r₃ : parse.artifact.wire.Reader}
    {module : U32} {hash : Slice U8} {tag : U8}
    (readModule : parse.artifact.wire.Reader.u32 r = .ok (.Ok module, r₁))
    (readHash : parse.artifact.wire.Reader.bytes r₁ 32#usize = .ok (.Ok hash, r₂))
    (readTag : parse.artifact.wire.Reader.byte r₂ = .ok (.Ok tag, r₃)) (valid : tag.val ≤ 2) :
    readIdentity (ModuleCodec.remainingBytes r) =
      some (⟨module.val, hash.val.map (fun x => UInt8.ofNat x.val), tag.val⟩,
        ModuleCodec.remainingBytes r₃) := by
  have moduleRead := ModuleCodec.reader_u32_fields readModule
  unfold Leap.EndStatement.ModuleWire.reads at moduleRead
  rw [imageReaderU32] at moduleRead
  have digestRead := ModuleCodec.reader_bytes_fields readHash
  change Leap.Image.take 32 (ModuleCodec.remainingBytes r₁) =
    some (hash.val.map (fun x => UInt8.ofNat x.val), ModuleCodec.remainingBytes r₂) at digestRead
  have byteRead := ModuleCodec.reader_byte_fields readTag
  unfold Leap.EndStatement.ModuleWire.reads Leap.EndStatement.ModuleWire.readByte at byteRead
  have tagNat : (UInt8.ofNat tag.val).toNat = tag.val := by
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by have := tag.hBounds; exact this)
  have readByte : Leap.Image.readByte (ModuleCodec.remainingBytes r₂) =
      some (tag.val, ModuleCodec.remainingBytes r₃) := by
    cases contents : ModuleCodec.remainingBytes r₂ with
    | nil =>
      rw [contents] at byteRead
      cases byteRead
    | cons b rest =>
      rw [contents] at byteRead
      change some (b, rest) = _ at byteRead
      cases Option.some.inj byteRead
      rw [readByte_cons, tagNat]
  unfold Leap.Image.readIdentity
  rw [cursor_bind_some moduleRead, cursor_bind_some digestRead, cursor_bind_some readByte,
    ite_eq_right (not_lt.mpr valid)]
  rfl

private def readBootstrapIdentities : Nat → Cursor (List BootIdentity)
  | 0 => pure []
  | n + 1 => do
    let row ← readIdentity
    let tail ← readBootstrapIdentities n
    pure (row :: tail)

private def sectionIdentity (p : U32 × Array U8 32#usize) : Nat × List UInt8 :=
  (p.1.val, p.2.val.map (fun x => UInt8.ofNat x.val))

private def bootIdentityBytes (i : BootIdentity) : Nat × List UInt8 :=
  (i.module, i.digest)

private theorem bootstrapSectionStep {it : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    (inside : it.i < it.slice.val.length) {fuel : Nat} (succFuel : fuel = it.slice.val.length - (it.i + 1) + 1)
    {r r₁ r₂ r₃ : parse.artifact.wire.Reader} {tail : List BootIdentity} {rest : List UInt8}
    (readTail : readBootstrapIdentities (it.slice.val.length - (it.i + 1))
      (ModuleCodec.remainingBytes r₃) = some (tail, rest))
    (agreeTail : tail.map bootIdentityBytes = (it.slice.val.drop (it.i + 1)).map sectionIdentity)
    {m idx : U32} {raw : Slice U8} {hash : Array U8 32#usize} {tag : U8} {b : Bool}
    (hMod : parse.artifact.wire.Reader.u32 r = .ok (.Ok m, r₁))
    (hHash : parse.artifact.wire.Reader.bytes r₁ 32#usize = .ok (.Ok raw, r₂))
    (hTag : parse.artifact.wire.Reader.byte r₂ = .ok (.Ok tag, r₃))
    (checkMod : ¬ (m != idx) = true)
    (sameHash : Shared0Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 raw hash = .ok b)
    (checkHash : ¬ b = true) (pairRead : it.slice[it.i] = (idx, hash)) (valid : tag.val ≤ 2) :
    let id : BootIdentity := ⟨m.val, raw.val.map (fun x => UInt8.ofNat x.val), tag.val⟩
    readBootstrapIdentities fuel (ModuleCodec.remainingBytes r) = some (id :: tail, rest) ∧
      (id :: tail).map bootIdentityBytes = (it.slice.val.drop it.i).map sectionIdentity := by
  have sameMod : m = idx := UScalar.eq_of_val_eq (by simpa using checkMod)
  have compare := Leap.Image.ne_array_spec raw hash
  have tested :
      core.cmp.impls.PartialEqShared.ne
        (Kernel.Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)
        raw hash = .ok b := sameHash
  rw [tested, WP.spec_ok] at compare
  have digest : raw.val = hash.val := of_not_not (fun neq => checkHash (by simpa [neq] using compare))
  have firstRow := readBootstrapIdentity hMod hHash hTag valid
  dsimp only
  constructor
  · rw [succFuel, readBootstrapIdentities, cursor_bind_some firstRow, cursor_bind_some readTail]
    rfl
  · have pair : (it.slice.val[it.i]'inside) = (idx, hash) := pairRead
    rw [List.drop_eq_getElem_cons inside, List.map_cons, List.map_cons, agreeTail, pair]
    simp only [bootIdentityBytes, sectionIdentity, sameMod, digest]

private abbrev BootstrapResult :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input

private abbrev BootstrapSectionReply :=
  Sum BootstrapResult (Sum BootstrapResult (error_ast.Error error.Diagnostic × parse.Input))

private def BootstrapSectionReply.accepts : BootstrapSectionReply → parse.Input → Prop
  | .inl r | .inr (.inl r) => fun out => r.1 = .Ok () ∧ r.2 = out
  | .inr (.inr _) => fun _ => False

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem bootstrapSectionLoop (sections : Slice (U32 × Array U8 32#usize))
    (iter : core.slice.iter.Iter (U32 × Array U8 32#usize))
    (input : parse.Input) (image : flat.Image)
    (toolchain : Array U8 32#usize) (bootstrap : Slice U8)
    (length : Usize) (reader : parse.artifact.wire.Reader) (value : Usize)
    (identities : parse.artifact.wire.Reader) (pad count : Usize)
    (ownersStart : Usize) (ownerBytes : Slice U8)
    (ownerRange : core.ops.range.Range Usize) (mappedOwners : Slice U32)
    (records : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U32))
    (seen : alloc.vec.Vec U64) (seenCount : Usize) (s s₁ : Slice U8)
    (i i₁ i₂ i₃ i₄ : Usize) (s₂ s₃ s₄ s₅ s₆ val₃ s₇ s₈ s₉ : Slice U8)
    (s₁₀ : Slice U32) (s₁₁ : Slice U8) (out : parse.Input) {reply : BootstrapSectionReply}
    (accepted : reply.accepts out)
    (call : parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0 sections iter
      input image toolchain bootstrap length reader value identities pad count ownersStart ownerBytes
      ownerRange mappedOwners records seen seenCount s s₁ i i₁ i₂ i₃ i₄
      s₂ s₃ s₄ s₅ s₆ val₃ s₇ s₈ s₉ s₁₀ s₁₁ = .ok reply) :
    ∃ ids rest,
      readBootstrapIdentities (iter.slice.val.length - iter.i) (ModuleCodec.remainingBytes identities) =
        some (ids, rest) ∧ ids.map bootIdentityBytes =
          (iter.slice.val.drop iter.i).map sectionIdentity ∧
        BootstrapRestoreTrace image toolchain mappedOwners ownerRange count sections
          (iter.slice.val.drop iter.i) (ids.map BootIdentity.provenance) input reader out := by
  generalize counter : iter.slice.val.length - iter.i = fuel
  induction fuel using Nat.strong_induction_on generalizing iter input reader identities seen seenCount with
  | h fuel ih =>
    rw [parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0.eq_1] at call
    unfold core.slice.iter.IteratorSliceIter.next at call
    split at call
    · rename_i inside
      rw [Slice.len_val] at inside
      dsimp only at call
      generalize found : iter.slice[iter.i] = pair at call
      obtain ⟨idx, digest⟩ := pair
      simp only [lift, alloc.sync.Arc.new, Std.bind_ok] at call
      unwind call
      all_goals first | (cases Result.ok_injective call; simp [BootstrapSectionReply.accepts] at accepted) | skip
      all_goals
        have inList : iter.i < iter.slice.val.length := inside
        have smaller : iter.slice.val.length - (iter.i + 1) < fuel := by omega
        have succFuel : fuel = (iter.slice.val.length - (iter.i + 1)) + 1 := by omega
        obtain ⟨tail, rest, readTail, agreeTail, traceTail⟩ :=
          ih _ smaller ⟨iter.slice, iter.i + 1⟩ _ _ _ _ _ call rfl
        obtain ⟨read, agree⟩ :=
          bootstrapSectionStep inList succFuel readTail agreeTail
            (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by decide)
        refine ⟨_, rest, read, agree, ?_⟩
        rw [List.drop_eq_getElem_cons inList]
        rw [show (iter.slice.val[iter.i]'inList) = (idx, digest) from found]
        exact .next (by assumption) (by assumption) traceTail
    · rename_i past
      rw [Slice.len_val] at past
      have past' : iter.slice.val.length ≤ iter.i := Nat.le_of_not_lt past
      have empty : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le past'
      refine ⟨[], ModuleCodec.remainingBytes identities, ?_, by simp [empty], ?_⟩
      · have noneLeft : fuel = 0 := by omega
        rw [noneLeft]
        rfl
      · simp only [Std.bind_ok] at call
        unwind call
        all_goals cases Result.ok_injective call
        all_goals simp only [BootstrapSectionReply.accepts] at accepted
        all_goals
          first
          | cases accepted.1
            cases accepted.2
            rw [empty]
            refine .finish (by assumption) (by assumption) (by assumption) (by assumption) ?_ (by assumption)
            obtain ⟨b, h, yes⟩ : ∃ b, parse.views.bootstrap.Input.bootstrap_layout_matches _ sections = .ok b ∧
                b = true := ⟨_, by assumption, by assumption⟩
            exact yes ▸ h
          | cases accepted.1

private abbrev BootstrapIndexReply :=
  Sum (error_ast.Error error.Diagnostic) (Sum BootstrapResult BootstrapResult)

private def BootstrapIndexReply.accepts : BootstrapIndexReply → parse.Input → Prop
  | .inr (.inl r) | .inr (.inr r) => fun out => r.1 = .Ok () ∧ r.2 = out
  | .inl _ => fun _ => False

private theorem sectionAcceptsOfIndex (left : Bool) (p : BootstrapResult) (out : parse.Input)
    (accepted : BootstrapIndexReply.accepts (Sum.inr (if left then Sum.inl p else Sum.inr p)) out) :
    BootstrapSectionReply.accepts (if left then Sum.inl p else Sum.inr (Sum.inl p)) out := by
  cases left <;> exact accepted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem bootstrapIndexLoop (sections : Slice (U32 × Array U8 32#usize))
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
    (input : parse.Input) (image : flat.Image)
    (toolchain : Array U8 32#usize) (bootstrap : Slice U8)
    (length : Usize) (reader : parse.artifact.wire.Reader) (value : Usize)
    (identities : parse.artifact.wire.Reader) (pad count : Usize)
    (ownersStart : Usize) (ownerBytes : Slice U8)
    (ownerRange : core.ops.range.Range Usize) (mappedOwners : Slice U32)
    (records : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U32))
    (s s₁ : Slice U8) (i i₁ i₂ i₃ i₄ : Usize)
    (s₂ s₃ s₄ s₅ s₆ val₃ s₇ s₈ : Slice U8) (s₉ : Slice U32)
    (out : parse.Input) {reply : BootstrapIndexReply} (accepted : reply.accepts out)
    (call : parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0 sections iter
      input image toolchain bootstrap length reader value identities pad count ownersStart ownerBytes
      ownerRange mappedOwners records s s₁ i i₁ i₂ i₃ i₄ s₂ s₃ s₄ s₅ s₆ val₃ s₇ s₈ s₉ = .ok reply) :
    ∃ ids rest,
      readBootstrapIdentities sections.val.length (ModuleCodec.remainingBytes identities) =
        some (ids, rest) ∧ ids.map bootIdentityBytes = sections.val.map sectionIdentity ∧
      BootstrapRestoreTrace image toolchain mappedOwners ownerRange count sections sections.val (ids.map BootIdentity.provenance) input reader out := by
  generalize counter : iter.iter.slice.val.length - iter.iter.i = fuel
  induction fuel using Nat.strong_induction_on generalizing iter records with
  | h fuel ih =>
    rw [parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0.eq_1] at call
    have initial := call
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next core.iter.traits.iterator.IteratorSliceIter
      core.slice.iter.IteratorSliceIter.next at call
    dsimp only at call
    split at call
    · rename_i inside
      have inside' : iter.iter.i < iter.iter.slice.val.length := inside
      simp only [Std.bind_ok] at call
      unwind call
      all_goals first | (cases Result.ok_injective call; simp [BootstrapIndexReply.accepts] at accepted) | skip
      all_goals
        have smaller : iter.iter.slice.val.length - (iter.iter.i + 1) < fuel := by omega
        exact ih _ smaller _ _ call rfl
    · rename_i past
      have emptyIndex :
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter U32) iter = .ok (none, iter) := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next core.iter.traits.iterator.IteratorSliceIter
          core.slice.iter.IteratorSliceIter.next
        dsimp only
        rw [dif_neg past, Std.bind_ok]
        cases iter
        rfl
      rw [emptyIndex, Std.bind_ok] at initial
      dsimp only at initial
      obtain ⟨⟨found, afterRecords⟩, _, call⟩ := bind_eq_ok initial
      cases found with
      | some row =>
        simp only [core.option.Option.is_some, ↓reduceIte] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact (by simpa [BootstrapIndexReply.accepts] using accepted : False).elim
      | none =>
        simp only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte,
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok] at call
        unwind call
        all_goals first | (cases Result.ok_injective call; simp [BootstrapIndexReply.accepts] at accepted) | skip
        all_goals
          have evidence : ∃ (inner : BootstrapSectionReply) (seen : alloc.vec.Vec U64),
              BootstrapSectionReply.accepts inner out ∧
              parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0 sections ⟨sections, 0⟩
                input image toolchain bootstrap length reader value identities pad count ownersStart ownerBytes
                ownerRange mappedOwners afterRecords seen 0#usize s s₁ i i₁ i₂ i₃ i₄
                s₂ s₃ s₄ s₅ s₆ val₃ identities.remaining s₇ s₈ s₉ reader.remaining = .ok inner := by
            first
            | exact ⟨Sum.inl _, _, sectionAcceptsOfIndex true _ _ accepted, by assumption⟩
            | exact ⟨Sum.inr (Sum.inl _), _, sectionAcceptsOfIndex false _ _ accepted, by assumption⟩
          obtain ⟨r, seen, rOK, run⟩ := evidence
          simpa only [Nat.sub_zero, List.drop_zero] using
            bootstrapSectionLoop sections ⟨sections, 0⟩ input image toolchain bootstrap length reader value
              identities pad count ownersStart ownerBytes ownerRange mappedOwners afterRecords seen 0#usize
              s s₁ i i₁ i₂ i₃ i₄ s₂ s₃ s₄ s₅ s₆ val₃ identities.remaining s₇ s₈ s₉ reader.remaining out rOK run

private theorem bootstrapIdentityWidth :
    parse.artifact.io.bootstrap.IDENTITY_WIDTH = .ok 37#usize := by
  unfold parse.artifact.io.bootstrap.IDENTITY_WIDTH
  obtain ⟨sum, hsum, value⟩ := spec_eq_ok (UScalar.add_spec
    (x := 4#usize) (y := 32#usize) (by scalar_tac))
  rw [hsum, Std.bind_ok]
  obtain ⟨total, htotal, value'⟩ := spec_eq_ok (UScalar.add_spec
    (x := sum) (y := 1#usize) (by scalar_tac))
  rw [htotal]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [value', value]
  decide

private theorem bootstrapCountAfter {r r' : parse.artifact.wire.Reader} {n : Usize}
    (call : parse.artifact.wire.Reader.count r 37#usize = .ok (.Ok n, r')) :
    ModuleCodec.remainingBytes r' = (ModuleCodec.remainingBytes r).drop 4 := by
  have parsed := ModuleCodec.reader_count_fields (by decide : 0 < (37#usize).val) call
  unfold Leap.EndStatement.ModuleWire.reads Leap.EndStatement.ModuleWire.readCount
    Leap.EndStatement.ModuleWire.readU32 at parsed
  simp only [Option.bind_eq_bind, Leap.EndStatement.ModuleWire.takeBytes] at parsed
  split at parsed
  · simp only [Option.bind_some, Option.pure_def] at parsed
    by_cases valid : Leap.EndStatement.ModuleWire.leValue ((ModuleCodec.remainingBytes r).take 4) ≤
          ((ModuleCodec.remainingBytes r).length - 4) / 37
    · simp [guard, valid] at parsed
      exact parsed.2.symm
    · simp [guard, valid] at parsed
  · simp at parsed

/-! ### Owner payload and module table decoding -/

private theorem bootstrapSectionPayload {boot : Slice U8} {after afterPad afterCount modules : parse.artifact.wire.Reader}
    {start rest padded : Usize} {count : Usize} {padding ownerRaw : Slice U8}
    {header tail : List UInt8} {owners : List (Nat × Nat)}
    (wire : bytesOfU8List boot.val =
      header ++ List.replicate ((4 - header.length % 4) % 4) 0 ++ encOwners owners ++ tail)
    (remaining : ModuleCodec.remainingBytes after = (bytesOfU8List boot.val).drop header.length)
    (consumed : after.remaining_len = .ok start)
    (remainder : boot.len.wrapping_sub start % 4#usize = Result.ok rest)
    (padWidth : (4#usize : Usize).wrapping_sub rest % 4#usize = Result.ok padded)
    (getPadding : after.bytes padded = .ok (.Ok padding, afterPad))
    (getCount : afterPad.count 8#usize = .ok (.Ok count, afterCount))
    (getOwners : afterCount.bytes (count.wrapping_mul 8#usize) = .ok (.Ok ownerRaw, modules))
    (fits : owners.length < 2 ^ 32) :
    count.val = owners.length ∧
      bytesOfU8List ownerRaw.val = owners.flatMap (fun p => le32 p.1 ++ le32 p.2) ∧
      ModuleCodec.remainingBytes modules = tail ∧
      modules.remaining.val.length ≤ boot.val.length ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) boot
        { start := boot.len.wrapping_sub afterCount.remaining.len,
          «end» := (boot.len.wrapping_sub afterCount.remaining.len).wrapping_add ownerRaw.len } = .ok ownerRaw := by
  have startEq : start = after.remaining.len := (Result.ok_injective consumed).symm
  have lens := congrArg List.length remaining
  rw [wire] at remaining
  simp only [List.append_assoc, List.drop_left] at remaining
  have le : start.val ≤ boot.len.val := by
    rw [startEq]
    change after.remaining.val.length ≤ boot.val.length
    simp only [ModuleCodec.remainingBytes, bytesOfU8List, List.length_map, List.length_drop] at lens
    omega
  have readSoFar : (boot.len.wrapping_sub start).val = header.length := by
    change (UScalar.wrapping_sub boot.len start).val = _
    rw [Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ le, startEq]
    change boot.val.length - after.remaining.val.length = _
    have total := congrArg List.length wire
    simp only [ModuleCodec.remainingBytes, bytesOfU8List, List.length_map, List.length_drop] at lens total
    simp only [List.length_append] at total
    omega
  have r := Usize.rem_spec (x := boot.len.wrapping_sub start) (y := 4#usize) (by decide)
  rw [remainder, WP.spec_ok, readSoFar] at r
  change rest.val = header.length % 4 at r
  have leFour : rest.val ≤ (4#usize : Usize).val := by
    change rest.val ≤ 4
    omega
  have p := Usize.rem_spec (x := (4#usize : Usize).wrapping_sub rest) (y := 4#usize) (by decide)
  rw [padWidth, WP.spec_ok] at p
  change padded.val = (UScalar.wrapping_sub (4#usize) rest).val % (4#usize : Usize).val at p
  rw [Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ leFour, r] at p
  change padded.val = (4 - header.length % 4) % 4 at p
  obtain ⟨_, _, padRest⟩ := ModuleCodec.bytes_split getPadding
  have afterPadEq : ModuleCodec.remainingBytes afterPad = encOwners owners ++ tail := by
    unfold ModuleCodec.remainingBytes
    rw [padRest, List.map_drop]
    change (ModuleCodec.remainingBytes after).drop padded.val = _
    rw [remaining, p]
    simpa only [List.length_replicate] using
      (List.drop_left (l₁ := List.replicate ((4 - header.length % 4) % 4) (0 : UInt8))
        (l₂ := encOwners owners ++ tail))
  have parsed := ModuleCodec.reader_count_fields (by decide : 0 < (8#usize).val) getCount
  change Leap.EndStatement.ModuleWire.readCount 8 (ModuleCodec.remainingBytes afterPad) = _ at parsed
  rw [afterPadEq] at parsed
  let records := owners.flatMap fun p => le32 p.1 ++ le32 p.2
  have restLen : records.length = owners.length * 8 := by
    rw [flatMap_pair_length, Nat.mul_comm]
  have parsedPure : Leap.EndStatement.ModuleWire.readCount 8 (encOwners owners ++ tail) =
      some (owners.length, records ++ tail) := by
    have bound : owners.length ≤ (records.length + tail.length) / 8 := by
      rw [Nat.le_div_iff_mul_le (by decide), restLen]
      omega
    unfold Leap.EndStatement.ModuleWire.readCount
    change (do let (n, remaining) ← Leap.EndStatement.ModuleWire.readU32 (le32 owners.length ++ records ++ tail)
               guard (0 < 8 ∧ n ≤ remaining.length / 8)
               pure (n, remaining)) = _
    simp [List.append_assoc, imageReaderU32, readU32_le32 fits, guard, bound]
  obtain ⟨countEq, afterCountEq⟩ := Prod.mk.inj (Option.some.inj (parsed.symm.trans parsedPure))
  have noWrap : (count.wrapping_mul 8#usize).val = records.length := by
    rw [Usize.wrapping_mul_val_eq, countEq]
    change (owners.length * 8) % UScalar.size .Usize = records.length
    rw [← restLen]
    have lengthEq := congrArg List.length afterCountEq
    simp only [ModuleCodec.remainingBytes, List.length_map, List.length_append] at lengthEq
    have positive : afterCount.remaining.val.length < UScalar.size .Usize := by
      rw [UScalar.size_def]
      exact (Slice.len afterCount.remaining).hBounds
    apply Nat.mod_eq_of_lt
    omega
  obtain ⟨_, rawEq, tailEq⟩ := ModuleCodec.bytes_split getOwners
  have ownersEq : bytesOfU8List ownerRaw.val = records := by
    rw [rawEq, noWrap, bytesOfU8List, List.map_take]
    change (ModuleCodec.remainingBytes afterCount).take records.length = records
    rw [afterCountEq, List.take_left]
  have modulesEq : ModuleCodec.remainingBytes modules = tail := by
    unfold ModuleCodec.remainingBytes
    rw [tailEq, noWrap, List.map_drop]
    change (ModuleCodec.remainingBytes afterCount).drop records.length = tail
    rw [afterCountEq, List.drop_left]
  have suffixLen := congrArg List.length modulesEq
  have total := congrArg List.length wire
  simp only [ModuleCodec.remainingBytes, bytesOfU8List, List.length_map, List.length_append] at suffixLen total
  have prefixWire : bytesOfU8List boot.val =
      (header ++ List.replicate ((4 - header.length % 4) % 4) 0 ++ le32 owners.length) ++ records ++ tail := by
    rw [wire]
    simp only [encOwners, records, List.append_assoc]
  let first := header ++ List.replicate ((4 - header.length % 4) % 4) 0 ++ le32 owners.length
  have atCountLen := congrArg List.length afterCountEq
  have fullLen := congrArg List.length prefixWire
  simp only [remainingLength, bytesOfU8List, List.length_map, List.length_append] at atCountLen fullLen
  have full : boot.val.length = first.length + records.length + tail.length := by
    simpa only [first, List.length_append] using fullLen
  have ownerLen := congrArg List.length ownersEq
  simp only [bytesOfU8List, List.length_map] at ownerLen
  have startFits : afterCount.remaining.len.val ≤ boot.len.val := by
    change afterCount.remaining.val.length ≤ boot.val.length
    omega
  let offset := boot.len.wrapping_sub afterCount.remaining.len
  have offsetEq : offset.val = first.length := by
    change (UScalar.wrapping_sub boot.len afterCount.remaining.len).val = _
    rw [Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ startFits]
    change boot.val.length - afterCount.remaining.val.length = _
    omega
  have endEq : (offset.wrapping_add ownerRaw.len).val = first.length + records.length := by
    change (Usize.wrapping_add offset ownerRaw.len).val = _
    rw [Usize.wrapping_add_val_eq, offsetEq]
    change (first.length + ownerRaw.val.length) % UScalar.size .Usize = _
    rw [ownerLen]
    have maxBound : boot.val.length < UScalar.size .Usize := by
      rw [UScalar.size_def]
      exact boot.len.hBounds
    apply Nat.mod_eq_of_lt
    omega
  obtain ⟨backed, didRead, actualBytes⟩ := bootstrapSubslice prefixWire offsetEq endEq
  have rawEq : backed = ownerRaw := by
    apply Slice.ext
    have injective : Function.Injective (fun b : U8 => UInt8.ofNat b.val) := by
      intro a b eq
      have aWide : a.val < 2 ^ 8 := a.bv.isLt
      have bWide : b.val < 2 ^ 8 := b.bv.isLt
      exact UScalar.eq_of_val_eq (by
        simpa only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt aWide, Nat.mod_eq_of_lt bWide] using congrArg UInt8.toNat eq)
    exact (List.map_inj_right (fun _ _ h => injective h)).mp (actualBytes.trans ownersEq.symm)
  exact ⟨countEq, ownersEq, modulesEq, by omega, rawEq ▸ didRead⟩



set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem loadedIdentitiesAndPayload (w64 : System.Platform.numBits = 64)
    {img : flat.Image} {s s' : parse.Input}
    {sections : Slice (U32 × Array U8 32#usize)} {toolchain : Array U8 32#usize}
    {boot : Slice U8} {header tail : List UInt8} {ownersList : List (Nat × Nat)}
    (bytes : flat.Image.bootstrap img = .ok boot) (length : sections.val.length < 2 ^ 32)
    (wire : bytesOfU8List boot.val = header ++ List.replicate ((4 - header.length % 4) % 4) 0 ++ encOwners ownersList ++ tail)
    (headerLen : header.length = bootMagic.length + 32 + 4 + sections.val.length * 37)
    (ownerFits : ownersList.length < 2 ^ 32)
    (call : parse.artifact.io.bootstrap.decode_bootstrap_registry s img sections toolchain = .ok (.Ok (), s')) :
    ∃ ids rest,
      readBootstrapIdentities sections.val.length
        (((bytesOfU8List boot.val).drop (bootMagic.length + 32 + 4)).take (sections.val.length * 37)) =
        some (ids, rest) ∧ ids.map bootIdentityBytes = sections.val.map sectionIdentity ∧
      ∃ (owners : Slice U32) (rg : core.ops.range.Range Usize) (count : Usize)
        (modules : parse.artifact.wire.Reader),
        BootstrapRestoreTrace img toolchain owners rg count sections sections.val (ids.map BootIdentity.provenance) s modules s' ∧
          ∃ ownerRaw : Slice U8, count.val = ownersList.length ∧
            bytesOfU8List ownerRaw.val = ownersList.flatMap (fun p => le32 p.1 ++ le32 p.2) ∧
            ModuleCodec.remainingBytes modules = tail ∧ modules.remaining.val.length ≤ boot.val.length ∧
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) boot rg = .ok ownerRaw ∧
            bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
              (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) ownerRaw = .ok owners := by
  unfold parse.artifact.io.bootstrap.decode_bootstrap_registry at call
  rw [bytes, Std.bind_ok] at call
  obtain ⟨r, start, call⟩ := bind_eq_ok call
  have initial : r.remaining = boot := by
    unfold parse.artifact.wire.Reader.new at start
    cases Result.ok_injective start
    rfl
  obtain ⟨⟨rm, r₁⟩, gotMagic, call⟩ := bind_eq_ok call
  cases rm with
  | Err err => cases Result.ok_injective call
  | Ok magic =>
    obtain ⟨badMagic, _, call⟩ := bind_eq_ok call
    cases badMagic
    swap
    · simp only [↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨⟨rd, r₂⟩, gotTc, call⟩ := bind_eq_ok call
    cases rd with
    | Err err => cases Result.ok_injective call
    | Ok digest =>
      obtain ⟨badTc, _, call⟩ := bind_eq_ok call
      cases badTc
      swap
      · simp only [↓reduceIte] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      simp only [Bool.false_eq_true, ↓reduceIte, bootstrapIdentityWidth, Std.bind_ok] at call
      obtain ⟨⟨rc, r₃⟩, gotCount, call⟩ := bind_eq_ok call
      cases rc with
      | Err err => cases Result.ok_injective call
      | Ok count =>
        have countEq : count = Slice.len sections := by
          by_contra diff
          have unequal : count.val ≠ sections.val.length := fun eq =>
            diff (UScalar.eq_of_val_eq eq)
          simp [unequal] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
        have equal : count.val = sections.val.length := congrArg UScalar.val countEq
        have fits : (Usize.wrapping_mul count 37#usize).val = sections.val.length * 37 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def, UScalarTy.Usize_numBits_eq, w64, equal]
          change sections.val.length * 37 % 2 ^ 64 = sections.val.length * 37
          apply Nat.mod_eq_of_lt
          omega
        change (if (count != Slice.len sections) = true then _ else _) = _ at call
        have compare : (count != Slice.len sections) = false := by
          rw [countEq]
          exact bne_self_eq_false _
        simp only [compare, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok] at call
        obtain ⟨⟨read, after⟩, readRaw, call⟩ := bind_eq_ok call
        cases read with
        | Err err => cases Result.ok_injective call
        | Ok raw =>
          obtain ⟨_, ra, afterRaw⟩ := ModuleCodec.bytes_split readRaw
          obtain ⟨_, _, rem₁⟩ := ModuleCodec.bytes_split gotMagic
          obtain ⟨_, _, rem₂⟩ := ModuleCodec.bytes_split gotTc
          have dropCount := bootstrapCountAfter gotCount
          have hdrLen : (Slice.len parse.artifact.io.bootstrap.MAGIC).val = bootMagic.length := by
            unfold parse.artifact.io.bootstrap.MAGIC bootMagic
            rfl
          have rem : ModuleCodec.remainingBytes r₃ = (bytesOfU8List boot.val).drop (bootMagic.length + 32 + 4) := by
            rw [dropCount]
            unfold ModuleCodec.remainingBytes
            rw [rem₂, rem₁, initial]
            simp [bytesOfU8List, List.map_drop, List.drop_drop, hdrLen]
          have afterAnchor : ModuleCodec.remainingBytes after = (bytesOfU8List boot.val).drop header.length := by
            unfold ModuleCodec.remainingBytes
            rw [afterRaw, List.map_drop, fits]
            change (ModuleCodec.remainingBytes r₃).drop (sections.val.length * 37) = _
            rw [rem, List.drop_drop, headerLen]
          obtain ⟨reader, created, call⟩ := bind_eq_ok call
          have buffer : ModuleCodec.remainingBytes reader =
              (((bytesOfU8List boot.val).drop (bootMagic.length + 32 + 4)).take (sections.val.length * 37)) := by
            unfold parse.artifact.wire.Reader.new at created
            cases Result.ok_injective created
            change bytesOfU8List raw.val = _
            rw [ra, fits, bytesOfU8List, List.map_take]
            exact congrArg (List.take (sections.val.length * 37)) rem
          rw [← buffer]
          unwind call
          all_goals cases Result.ok_injective call
          all_goals
            rename_i run
            obtain ⟨rows, rest, read, agrees, trace⟩ :=
              bootstrapIndexLoop _ _ _ _ _ _ _ _ _ reader _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (by exact ⟨rfl, rfl⟩) run
            refine ⟨rows, rest, read, agrees, _, _, _, _, trace, ?_⟩
            have payload := bootstrapSectionPayload wire afterAnchor (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) ownerFits
            obtain ⟨ownCount, ownBytes, modulesEq, within, sliced⟩ := payload
            refine ⟨_, ownCount, ownBytes, modulesEq, within, ?_, by assumption⟩
            simp only [parse.artifact.wire.Reader.remaining_len, Result.ok.injEq] at *
            simpa only [*] using sliced

private theorem readBootstrapFirstWord {bound : Nat} {xs ys : List UInt8} {row : BootRow}
    (read : Leap.Image.readRow bound xs = some (row, ys)) :
    row.name = u32LE (xs.take 4) := by
  unfold Leap.Image.readRow at read
  rw [cursor_bind_apply] at read
  obtain ⟨⟨nm, tail⟩, got, read⟩ := Option.bind_eq_some_iff.mp read
  iterate 2
    rw [cursor_bind_apply] at read
    obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  rw [cursor_bind_apply] at read
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj read
  unfold Leap.Image.readId at got
  rw [cursor_bind_apply] at got
  obtain ⟨⟨word, further⟩, wordRead, got⟩ := Option.bind_eq_some_iff.mp got
  by_cases outside : word ≥ bound
  · simp [outside] at got
    cases got
  · simp only [outside, ↓reduceIte] at got
    cases Option.some.inj got
    unfold Leap.Image.readU32 at wordRead
    rw [cursor_bind_apply] at wordRead
    obtain ⟨⟨bs, last⟩, kept, wordRead⟩ := Option.bind_eq_some_iff.mp wordRead
    cases Option.some.inj wordRead
    unfold Leap.Image.take at kept
    split at kept
    · cases Option.some.inj kept
      rfl
    · cases kept

private theorem readBootstrapRowNameAt {bound n : Nat} {xs ys : List UInt8} {rows : List BootRow}
    (read : readBootstrapRows bound n xs = some (rows, ys)) :
    ∀ (i : Nat) (inside : i < rows.length),
      (rows[i]'inside).name = u32LE ((xs.drop (i * 44)).take 4) := by
  induction n generalizing xs ys rows with
  | zero =>
    have shape := (Prod.mk.inj (Option.some.inj read)).1
    subst rows
    simp
  | succ n ih =>
    unfold readBootstrapRows at read
    rw [cursor_bind_apply] at read
    obtain ⟨⟨head, bytes⟩, hfirst, read⟩ := Option.bind_eq_some_iff.mp read
    rw [cursor_bind_apply] at read
    obtain ⟨⟨rest, remaining⟩, hrest, read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj read
    intro i hi
    cases i with
    | zero => exact readBootstrapFirstWord hfirst
    | succ i =>
      have rem := (readRowExactly bound _ _ _ hfirst).2
      have inner := ih hrest i (by simpa using hi)
      rw [rem, List.drop_drop] at inner
      have inRest : i < rest.length := by simpa using hi
      change (rest[i]'inRest).name = _
      rw [Nat.succ_mul, Nat.add_comm (i * 44)]
      exact inner

private theorem bootstrapArtifactId {raw : Slice U8} (within : 4 ≤ raw.val.length) :
    ∃ k, storage.packed.artifact_id raw = .ok k ∧
      k.val = u32LE ((bytesOfU8List raw.val).take 4) := by
  have atByte (n : Usize) (h : n.val < raw.val.length) :
      Slice.index_usize raw n = .ok (raw.val[n.val]'h) := by
    unfold Slice.index_usize
    simp only [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  unfold storage.packed.artifact_id
  rw [atByte 0#usize (by change 0 < raw.val.length; omega), Std.bind_ok,
    atByte 1#usize (by change 1 < raw.val.length; omega), Std.bind_ok,
    atByte 2#usize (by change 2 < raw.val.length; omega), Std.bind_ok,
    atByte 3#usize (by change 3 < raw.val.length; omega), Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [Leap.Image.from_le_bytes_u32_val]
  have exactFour : raw.val.take 4 = [raw.val[0], raw.val[1], raw.val[2], raw.val[3]] := by
    apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left within]
    · intro i hi hj
      simp only [List.getElem_take, List.length_cons, List.length_nil] at hi hj ⊢
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have value : ∀ bs : List U8, leValue (bs.map U8.bv) =
      Leap.EndStatement.ModuleWire.leValue (bytesOfU8List bs) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, leValue, bytesOfU8List, Leap.EndStatement.ModuleWire.leValue,
        List.foldr_cons, UInt8.toNat_ofNat'] at ih ⊢
      have hb : b.val < 2 ^ 8 := b.bv.isLt
      rw [← ih, Nat.mod_eq_of_lt hb]
      rfl
  rw [value]
  change Leap.EndStatement.ModuleWire.leValue (bytesOfU8List [raw.val[0], raw.val[1], raw.val[2], raw.val[3]]) = _
  rw [← exactFour, u32LE, identityWordValue, bytesOfU8List, List.map_take]
  rfl

private def bootstrapRangeLength (range : core.ops.range.Range Usize) : Usize :=
  UScalar.ofNatCore (range.end.val - range.start.val)
    (lt_of_le_of_lt (Nat.sub_le ..) range.end.hBounds)

private theorem bootstrapRangeCount {range : core.ops.range.Range Usize} (n : Nat)
    (shape : range.start.val + n * 44 = range.end.val) :
    ∃ count : Usize,
      (bootstrapRangeLength range / 44#usize : Result Usize) = .ok count ∧ count.val = n := by
  have hdiv := Usize.div_spec (x := bootstrapRangeLength range) (y := 44#usize) (by decide)
  obtain ⟨word, divided, nval⟩ := spec_eq_ok hdiv
  refine ⟨word, divided, ?_⟩
  rw [nval]
  change (range.end.val - range.start.val) / 44 = n
  rw [← shape, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by decide)]

private theorem bootstrapTableDeclaration {image : flat.Image} {nameBound : Nat} {table : storage.packed.MappedArtifactRows}
    {encoded : List UInt8} {rows : List BootRow} (layout : BootstrapTablesLayout image nameBound table encoded rows) :
    (∃ n, table.declaration_count = .ok n ∧ n.val = rows.length) ∧
    ∀ i : Usize, ∃ out, table.declaration i = .ok out ∧ out.map (·.val) = (rows[i.val]?).map (·.name) := by
  obtain ⟨raw, bound, suffix, data, declRange, endFits, parsed⟩ := layout.declarationBytes
  obtain ⟨count, word, countVal⟩ := bootstrapRangeCount _ declRange
  have declCount : table.declaration_count = .ok count := by
    unfold storage.packed.MappedArtifactRows.declaration_count
      core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len
    simpa only [Std.bind_ok, bootstrapRangeLength] using word
  refine ⟨⟨count, declCount, countVal⟩, ?_⟩
  intro i
  unfold storage.packed.MappedArtifactRows.declaration storage.packed.MappedArtifactRows.row
    core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len
  have divided := word
  unfold bootstrapRangeLength at divided
  simp only [Std.bind_ok, divided]
  by_cases inside : i.val < rows.length
  · have within : ¬ i ≥ count := by change ¬ i.val ≥ count.val; omega
    rw [ite_eq_right within]
    simp only [lift, Std.bind_ok]
    let offset := i.wrapping_mul 44#usize
    let lo := table.declarations.start.wrapping_add offset
    let hi := lo.wrapping_add 44#usize
    have boundWord : table.declarations.end.val < UScalar.size .Usize := by
      rw [UScalar.size_def]
      exact table.declarations.end.hBounds
    have mulBound : i.val * 44 + 44 ≤ rows.length * 44 := by omega
    have offsetEq : offset.val = i.val * 44 := by
      dsimp only [offset]
      rw [Usize.wrapping_mul_val_eq]
      change i.val * 44 % UScalar.size .Usize = _
      exact Nat.mod_eq_of_lt (by omega)
    have loEq : lo.val = table.declarations.start.val + i.val * 44 := by
      dsimp only [lo]
      rw [Usize.wrapping_add_val_eq, offsetEq]
      exact Nat.mod_eq_of_lt (by omega)
    have hiEq : hi.val = lo.val + 44 := by
      dsimp only [hi]
      rw [Usize.wrapping_add_val_eq]
      change (lo.val + 44) % UScalar.size .Usize = _
      exact Nat.mod_eq_of_lt (by omega)
    have valid : lo ≤ hi := by change lo.val ≤ hi.val; omega
    have inImage : hi.val ≤ raw.val.length := by omega
    obtain ⟨bytes, read, contents, size⟩ := spec_eq_ok
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := lo, «end» := hi } raw valid inImage)
    have readAt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) raw
        {start := lo, «end» := hi} = .ok bytes := read
    rw [data, Std.bind_ok, readAt, Std.bind_ok]
    have enough : 4 ≤ bytes.val.length := by
      change 4 ≤ bytes.length
      change bytes.length = hi.val - lo.val at size
      omega
    obtain ⟨key, keyRead, keyValue⟩ := bootstrapArtifactId enough
    simp only [Std.bind_ok, keyRead]
    refine ⟨some key, rfl, ?_⟩
    rw [List.getElem?_eq_getElem inside, Option.map_some, Option.map_some]
    congr 1
    rw [keyValue, readBootstrapRowNameAt parsed i inside, contents]
    congr 1
    simp only [bytesOfU8List, List.slice, List.map_take, List.map_drop, List.drop_drop,
      hiEq, Nat.add_sub_cancel_left, List.take_take, loEq]
    rfl
  · have past : i ≥ count := by change i.val ≥ count.val; omega
    rw [ite_eq_left past, Std.bind_ok, List.getElem?_eq_none (by omega)]
    exact ⟨none, rfl, rfl⟩

private theorem bootstrapSuffixOfSuffix {full xs pref ys : List UInt8}
    (anchor : xs = full.drop (full.length - xs.length)) (split : xs = pref ++ ys) :
    ys = full.drop (full.length - ys.length) := by
  have atMost : xs.length ≤ full.length := by
    have := congrArg List.length anchor
    simp only [List.length_drop] at this
    omega
  have lengths := congrArg List.length split
  simp only [List.length_append] at lengths
  calc
    ys = xs.drop pref.length := by rw [split, List.drop_left]
    _ = full.drop (full.length - ys.length) := by
      conv_lhs => rw [anchor]
      rw [List.drop_drop]
      congr 1
      omega

private theorem bootstrapWireText {bytes : List UInt8} {text : String}
    (named : Leap.Image.utf8 bytes = some text) (len : bytes.length < 2 ^ 32) (suffix : List UInt8) :
    Leap.EndStatement.ModuleWire.readText (encBlob bytes ++ suffix) = some (text, suffix) := by
  have within : bytes.length ≤ (bytes ++ suffix).length / 1 := by simp
  have count : Leap.EndStatement.ModuleWire.readCount 1 (encBlob bytes ++ suffix) =
      some (bytes.length, bytes ++ suffix) := by
    unfold Leap.EndStatement.ModuleWire.readCount encBlob
    simp only [List.append_assoc, Option.bind_eq_bind, imageReaderU32, readU32_le32 len,
      Option.bind_some, guard, Nat.one_pos, within, and_self, ↓reduceIte, Option.pure_def]
  unfold Leap.EndStatement.ModuleWire.readText
  rw [cursor_bind_some count]
  rw [cursor_bind_some (show Leap.EndStatement.ModuleWire.takeBytes bytes.length (bytes ++ suffix) =
    some (bytes, suffix) from take_append bytes suffix)]
  unfold Leap.Image.utf8 at named
  rw [named]
  rfl

private theorem readBootstrapDirect_eq (n : Nat) :
    readBootstrapDirect n = readBootstrapN Leap.Image.readU32 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [readBootstrapDirect, readBootstrapN, ih]

private theorem bootstrapModuleMatchesWriter {input out : parse.Input} {image : flat.Image} {module : U32}
    {reader tail : parse.artifact.wire.Reader} {owners : Slice U32} {seen seen' : Slice U64}
    {seenCount seenCount' : Usize} {hash toolchain : Array U8 32#usize}
    {provenance : parse.artifact.manifest.Provenance} {art : parse.artifact.Installed}
    {textBytes : List UInt8} {expectedText : String} {direct : List Nat} {encoded suffix : List UInt8}
    {bound : Nat} {contents : List Nat × List (Nat × Nat) × List Nat × List BootRow}
    (call : parse.artifact.io.bootstrap.read_module input image reader owners seen seenCount module
      hash toolchain provenance = .ok (.Ok art, out, tail, seen', seenCount'))
    (decoded : decodeArtifactTables bound encoded = some contents)
    (textRead : Leap.Image.utf8 textBytes = some expectedText) (textBound : textBytes.length < 2 ^ 32)
    (directLen : direct.length < 2 ^ 32) (directBound : ∀ i ∈ direct, i < 2 ^ 32)
    (anchored : ∀ data, flat.Image.bootstrap image = .ok data →
      ModuleCodec.remainingBytes reader = (bytesOfU8List data.val).drop (data.val.length - reader.remaining.val.length))
    (boundEq : ∀ n : Usize, flat.Image.records image flat.NAMES = .ok n → n.val = bound)
    (initial : ModuleCodec.remainingBytes reader = encModule textBytes direct encoded ++ suffix) :
    Leap.EndStatement.strToUTF8? art.name = some expectedText ∧ art.direct.val.map (·.val) = direct ∧
    art.hash = hash ∧ art.toolchain = toolchain ∧ art.provenance = provenance ∧
    ∃ (named : parse.Input) (ord : U32),
      parse.views.bootstrap.Input.restore_bootstrap_module input module art.name art.direct.deref = .ok (.Ok ord, named) ∧
      BootstrapCopyTrace contents.2.2.2 named out ∧ BootstrapImageOwnerReads image owners ord contents.2.2.2 ∧
        ModuleCodec.remainingBytes tail = suffix ∧
        BootstrapTablesLayout image bound art.rows encoded contents.2.2.2 := by
  obtain ⟨nm, text, count, afterText, startDirect, startTables, parsedText, parsedWireText,
    nameEq, hashEq, tcEq, provEq, countRead, parsedDirect, tables⟩ := bootstrapReadModuleSpec call
  have encodedText := bootstrapWireText textRead textBound (encU32Table direct ++ encoded ++ suffix)
  unfold Leap.EndStatement.ModuleWire.reads at parsedWireText
  simp only [initial, encModule, List.append_assoc] at parsedWireText encodedText
  obtain ⟨rfl, afterTextEq⟩ := Prod.mk.inj (Option.some.inj (parsedWireText.symm.trans encodedText))
  have encodedDirect := readU32Table_enc directBound directLen (encoded ++ suffix)
  have readCount := (bootstrapCountDecode (by decide : 0 < (4#usize).val) countRead).1
  change Leap.Image.readCount 4 _ = _ at readCount
  rw [afterTextEq] at readCount
  have directRun := encodedDirect
  unfold Leap.Image.readU32Table at directRun
  rw [cursor_bind_some (by simpa only [encU32Table, List.append_assoc] using readCount)] at directRun
  rw [← readBootstrapN_mapM, ← readBootstrapDirect_eq, parsedDirect] at directRun
  obtain ⟨directEq, startTablesEq⟩ := Prod.mk.inj (Option.some.inj directRun)
  have tableAnchor (data : Slice U8) (loaded : flat.Image.bootstrap image = .ok data) :
      ModuleCodec.remainingBytes startTables = (bytesOfU8List data.val).drop (data.val.length - startTables.remaining.val.length) := by
    have initial' : ModuleCodec.remainingBytes reader =
        (bytesOfU8List data.val).drop ((bytesOfU8List data.val).length - (ModuleCodec.remainingBytes reader).length) := by
      simpa only [bytesOfU8List, List.length_map, remainingLength] using anchored data loaded
    have splits : ModuleCodec.remainingBytes reader =
        (encBlob textBytes ++ encU32Table direct) ++ ModuleCodec.remainingBytes startTables := by
      rw [startTablesEq, initial, encModule]
      simp only [List.append_assoc]
    simpa only [bytesOfU8List, List.length_map, remainingLength] using bootstrapSuffixOfSuffix initial' splits
  obtain ⟨named, ord, registered, copied, ownerReads, suffixEq, tbl⟩ := bootstrapTablesMatch tables tableAnchor boundEq startTablesEq decoded
  exact ⟨nameEq ▸ parsedText, directEq, hashEq, tcEq, provEq, named, ord, nameEq ▸ registered, copied, ownerReads, suffixEq, tbl⟩

/-! ### Writer correspondence and registry replay -/

private structure BootstrapExpected (input : parse.Input) (idx : U32) (code : Nat)
    (bits : List UInt8) : Type where
  original : parse.artifact.Installed
  text : String
  tbl : Slice U8
  contents : List Nat × List (Nat × Nat) × List Nat × List BootRow
  read : lookupArtifactMap input.views.artifacts idx = .ok (some original)
  textEq : strToUTF8? original.name = some text
  tblRead : original.rows.encoded_tables = .ok tbl
  parsed : decodeArtifactTables (arenaLen input.env.names) (bytesOfU8List tbl.val) = some contents
  provenance : provenanceByte original.provenance = code
  wire : bits = encModule text.toUTF8.toList (original.direct.val.map (·.val)) (bytesOfU8List tbl.val)
  textBound : text.toUTF8.toList.length < 2 ^ 32
  importsBound : original.direct.val.length < 2 ^ 32

private structure BootstrapReplayedArtifact (image : flat.Image) (mapping : Slice U32) (old : parse.Input) (idx : U32)
    (hash tc : Array U8 32#usize) (before after : parse.Input) (actual : parse.artifact.Installed) : Type where
  original : parse.artifact.Installed
  oldLookup : lookupArtifactMap old.views.artifacts idx = .ok (some original)
  spelling : strToUTF8? actual.name = strToUTF8? original.name
  imports : actual.direct.val = original.direct.val
  hashEq : actual.hash = hash
  toolchainEq : actual.toolchain = tc
  provenanceEq : actual.provenance = original.provenance
  tbl : Slice U8
  contents : List Nat × List (Nat × Nat) × List Nat × List BootRow
  oldTbl : original.rows.encoded_tables = .ok tbl
  parsed : decodeArtifactTables (arenaLen old.env.names) (bytesOfU8List tbl.val) = some contents
  newTbl : BootstrapTablesLayout image (arenaLen old.env.names) actual.rows (bytesOfU8List tbl.val) contents.2.2.2
  named : parse.Input
  ordinal : U32
  register : parse.views.bootstrap.Input.restore_bootstrap_module before idx actual.name actual.direct.deref = .ok (.Ok ordinal, named)
  copied : BootstrapCopyTrace contents.2.2.2 named after
  ownerReads : BootstrapImageOwnerReads image mapping ordinal contents.2.2.2

private inductive BootstrapRegistryReplay (old : parse.Input) (image : flat.Image) (tc : Array U8 32#usize)
    (mapping : Slice U32) (range : core.ops.range.Range Usize) (count : Usize)
    (sections : Slice (U32 × Array U8 32#usize)) :
    List (U32 × Array U8 32#usize) → parse.Input → parse.Input → Prop
  | done {input out : parse.Input} {idx : storage.packed.DenseIndex} {data : flat.Data}
      {owners : storage.packed.OwnerMap}
      (index : storage.packed.DenseIndex.new image flat.DECL_INDEX = .ok idx)
      (bytes : flat.Image.section image flat.BOOTSTRAP = .ok data)
      (made : storage.packed.OwnerMap.from_mapped idx data range count = .ok owners)
      (finalize : parse.views.bootstrap.Input.finish_bootstrap_declarations input owners = .ok out)
      (layout : parse.views.bootstrap.Input.bootstrap_layout_matches out sections = .ok true) :
      BootstrapRegistryReplay old image tc mapping range count sections (List.nil : List (U32 × Array U8 32#usize)) input out
  | next {items : List (U32 × Array U8 32#usize)} {idx : U32} {hash : Array U8 32#usize}
      {input afterRows out : parse.Input} {actual : parse.artifact.Installed}
      {arts : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
      (artifact : BootstrapReplayedArtifact image mapping old idx hash tc input afterRows actual)
      (stored : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord afterRows.views.artifacts idx actual = .ok arts)
      (next : BootstrapRegistryReplay old image tc mapping range count sections items
        { afterRows with views := { afterRows.views with artifacts := arts } } out) :
      BootstrapRegistryReplay old image tc mapping range count sections ((idx, hash) :: items) input out

set_option maxHeartbeats 2000000 in
private theorem bootstrapReplayOfTrace {old : parse.Input} {image : flat.Image} {tc : Array U8 32#usize}
    {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × Array U8 32#usize)}
    {items : List (U32 × Array U8 32#usize)} {tags : List Nat}
    {input out : parse.Input} {reader : parse.artifact.wire.Reader} {blocks : List (List UInt8)}
    (trace : BootstrapRestoreTrace image tc mapping range count sections items tags input reader out)
    (sameLength : blocks.length = items.length)
    (corresponds : ∀ (i : Nat) (idx : U32) (hash : Array U8 32#usize) (code : Nat) (wire : List UInt8),
        items[i]? = some (idx, hash) → tags[i]? = some code → blocks[i]? = some wire →
        Nonempty (BootstrapExpected old idx code wire))
    (anchor : ∀ data, flat.Image.bootstrap image = .ok data →
      ModuleCodec.remainingBytes reader = (bytesOfU8List data.val).drop (data.val.length - reader.remaining.val.length))
    (bytes : ModuleCodec.remainingBytes reader = blocks.flatten)
    (nameBound : ∀ n : Usize, flat.Image.records image flat.NAMES = .ok n → n.val = arenaLen old.env.names) :
    BootstrapRegistryReplay old image tc mapping range count sections items input out := by
  induction trace generalizing blocks with
  | finish index data made finalize layout ended => exact .done index data made finalize layout
  | @next rest tags idx digest input afterRows out reader tail seen seen' size size' provenance actual arts
      read stored more ih =>
    cases blocks with
    | nil => simp at sameLength
    | cons wire blocks =>
      have expected := corresponds 0 idx digest (provenanceByte provenance) wire rfl rfl rfl
      obtain ⟨expected⟩ := expected
      have inputBytes : ModuleCodec.remainingBytes reader = encModule expected.text.toUTF8.toList
          (expected.original.direct.val.map (·.val)) (bytesOfU8List expected.tbl.val) ++ blocks.flatten := by
        rw [bytes, List.flatten_cons]
        exact congrArg (· ++ blocks.flatten) expected.wire
      have importsLen : (expected.original.direct.val.map (·.val)).length < 2 ^ 32 := by
        simpa only [List.length_map] using expected.importsBound
      have importsVal : ∀ x ∈ expected.original.direct.val.map (·.val), x < 2 ^ 32 := by
        rintro _ h
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
        exact y.hBounds
      obtain ⟨text, imports, hashEq, tcEq, prov, named, ordinal, register, copied, ownerReads, suffix, tbl⟩ :=
        bootstrapModuleMatchesWriter read expected.parsed (utf8_toUTF8 expected.text) expected.textBound
          importsLen importsVal anchor nameBound inputBytes
      have importEq : actual.direct.val = expected.original.direct.val :=
        (List.map_inj_right (fun _ _ h => UScalar.eq_of_val_eq h)).mp imports
      have provEq : actual.provenance = expected.original.provenance := by
        have injective : Function.Injective provenanceByte := by
          intro x y heq
          cases x <;> cases y <;> simp only [provenanceByte, Nat.reduceEqDiff] at heq <;> first | rfl | contradiction
        exact injective ((congrArg provenanceByte prov).trans expected.provenance.symm)
      have anchorTail (data : Slice U8) (loaded : flat.Image.bootstrap image = .ok data) :
          ModuleCodec.remainingBytes tail = (bytesOfU8List data.val).drop (data.val.length - tail.remaining.val.length) := by
        have initial := anchor data loaded
        have initial' : ModuleCodec.remainingBytes reader =
            (bytesOfU8List data.val).drop ((bytesOfU8List data.val).length - (ModuleCodec.remainingBytes reader).length) := by
          simpa only [bytesOfU8List, List.length_map, remainingLength] using initial
        have same : ModuleCodec.remainingBytes reader =
            encModule expected.text.toUTF8.toList (expected.original.direct.val.map (·.val))
              (bytesOfU8List expected.tbl.val) ++ ModuleCodec.remainingBytes tail := by rw [suffix]; exact inputBytes
        simpa only [bytesOfU8List, List.length_map, remainingLength] using bootstrapSuffixOfSuffix initial' same
      refine .next (⟨expected.original, expected.read, text.trans expected.textEq.symm, importEq, hashEq, tcEq,
        provEq, expected.tbl, expected.contents, expected.tblRead, expected.parsed, tbl, named, ordinal, register, copied, ownerReads⟩)
        stored (ih (by simpa only [List.length_cons, Nat.succ.injEq] using sameLength) ?_ anchorTail suffix)
      intro i idx hash tag block left mid right
      exact corresponds (i + 1) idx hash tag block (by simpa using left) (by simpa using mid) (by simpa using right)

private theorem bootstrapArtifactMatches {image : flat.Image} {old out before after : parse.Input} {mapping : Slice U32}
    {idx : U32} {hash tc : Array U8 32#usize} {actual : parse.artifact.Installed} {art : Model.Installed}
    (restored : BootstrapReplayedArtifact image mapping old idx hash tc before after actual)
    (prior : InstalledArtifactMatches old restored.original art)
    (oldHash : restored.original.hash = hash) (tcEq : digestOfArray tc = digestOfArray restored.original.toolchain)
    (grow : ArenasExtend old out) (names : arenaLen out.env.names = arenaLen old.env.names)
    (levels : arenaCell out.t.u.levels = arenaCell old.t.u.levels)
    (levelBound : actual.rows.level_bound.val = arenaLen out.t.u.levels)
    (copies : ∀ (r : Nat) (inside : r < restored.contents.2.2.2.length) (h d : U32),
      h.val = (restored.contents.2.2.2[r]'inside).name → d.val = (restored.contents.2.2.2[r]'inside).display →
        ∃ o, lookupModU32 out.views.copy_of h = .ok o ∧ o.getD h = d) :
    InstalledArtifactMatches out actual art := by
  obtain ⟨nm, digest, toolchain, provenance, imports, ⟨count, countRead, countLength, fwd, back, _, _⟩,
    sourceBytes, sourceNames, sourceLevels, sourceTerms, sourceRows, sourceRead, sourceParsed,
    rowLength, sourceRow, levelClosed⟩ := prior
  have sameBytes := Result.ok_injective (sourceRead.symm.trans restored.oldTbl)
  subst sourceBytes
  change decodeArtifactTables (arenaLen old.env.names) (bytesOfU8List restored.tbl.val) = _ at sourceParsed
  have decoded := Option.some.inj (sourceParsed.symm.trans restored.parsed)
  obtain ⟨sameNames, rest⟩ := Prod.mk.inj decoded
  obtain ⟨sameLevels, rest⟩ := Prod.mk.inj rest
  obtain ⟨sameTerms, sameRows⟩ := Prod.mk.inj rest
  subst sourceNames
  subst sourceLevels
  subst sourceTerms
  subst sourceRows
  obtain ⟨⟨size, sizeRead, sizeLength⟩, readDecl⟩ := bootstrapTableDeclaration restored.newTbl
  have callRow (i : Usize) (inside : i.val < restored.contents.2.2.2.length) (h : U32)
      (hn : h.val = (restored.contents.2.2.2[i.val]'inside).name) :
      actual.rows.declaration i = .ok (some h) := by
    obtain ⟨v, got, agrees⟩ := readDecl i
    rw [List.getElem?_eq_getElem inside, Option.map_some, ← hn] at agrees
    cases v with
    | none => cases agrees
    | some v =>
      rw [Option.map_some] at agrees
      cases UScalar.eq_of_val_eq (Option.some.inj agrees)
      exact got
  refine ⟨restored.spelling.trans nm, ?_, ?_, ?_, ?_, ⟨size, sizeRead, sizeLength.trans rowLength,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · rwa [restored.hashEq, ← oldHash]
  · rwa [restored.toolchainEq, tcEq]
  · rwa [restored.provenanceEq]
  · rwa [restored.imports]
  · intro i nm inside hnm
    have bound : i.val < restored.contents.2.2.2.length := by simpa only [rowLength] using inside
    obtain ⟨h, oldRead, denotes⟩ := fwd i nm inside hnm
    obtain ⟨h', _, oldRead', oldName, _, _⟩ := sourceRow i.val bound i rfl
    cases Option.some.inj (Result.ok_injective (oldRead.symm.trans oldRead'))
    exact ⟨h, callRow i bound h oldName, denotes.mono grow⟩
  · intro i h call
    obtain ⟨v, got, agrees⟩ := readDecl i
    cases Result.ok_injective (got.symm.trans call)
    have bound : i.val < restored.contents.2.2.2.length := by
      by_contra outside
      rw [List.getElem?_eq_none (Nat.le_of_not_gt outside)] at agrees
      cases agrees
    obtain ⟨h', _, oldRead, oldName, _, _⟩ := sourceRow i.val bound i rfl
    rw [List.getElem?_eq_getElem bound, Option.map_some, Option.map_some, ← oldName] at agrees
    cases UScalar.eq_of_val_eq (Option.some.inj agrees)
    obtain ⟨nm, val, denotes, inside⟩ := back i h oldRead
    exact ⟨nm, val, denotes.mono grow, names.symm ▸ inside⟩
  · intro i h call
    have bound := restoredNameBound call
    simpa only [restored.newTbl.nameBound, names] using bound
  · intro i h poly call
    simpa only [levelBound] using restoredLevelBound call
  · obtain ⟨raw, atRaw, exactBytes⟩ := restored.newTbl.encoded
    refine ⟨raw, restored.contents.1, restored.contents.2.1, restored.contents.2.2.1, restored.contents.2.2.2,
      atRaw, ?_, rowLength, ?_, ?_⟩
    · rw [names]
      change decodeArtifactTables (arenaLen old.env.names) (bytesOfU8List raw.val) = _
      rw [exactBytes]
      exact restored.parsed
    · intro r within ru eq
      obtain ⟨h, d, _, hVal, dVal, _⟩ := sourceRow r within ru eq
      have ruWithin : ru.val < restored.contents.2.2.2.length := eq.symm ▸ within
      exact ⟨h, d, callRow ru ruWithin h (by simpa only [eq] using hVal), hVal, dVal, copies r within h d hVal dVal⟩
    · intro e mem zero
      obtain ⟨l, val, closed⟩ := levelClosed e mem zero
      exact ⟨l, val, levels.symm ▸ closed⟩

private theorem restoreBootstrapCopyFields {s out : parse.Input} {nm display : U32} {seen : Bool}
    (call : parse.views.bootstrap.Input.restore_bootstrap_copy s nm display seen = .ok out) :
    out = { s with views := { s.views with
      copies := out.views.copies, copy_of := out.views.copy_of, repeated := out.views.repeated } } ∧
      (s.views.copy_of.undo = none → out.views.copy_of.undo = none) := by
  unfold parse.views.bootstrap.Input.restore_bootstrap_copy at call
  unwind call
  all_goals
    cases Result.ok_injective call
    refine ⟨rfl, ?_⟩
    intro cleared
    first
    | exact cleared
    | exact (map_insert_undo_none _ _ _ _ cleared (by assumption)).1

private theorem BootstrapCopyTrace.fields {s out : parse.Input} {rows : List BootRow}
    (trace : BootstrapCopyTrace rows s out) :
    out = { s with views := { s.views with
      copies := out.views.copies, copy_of := out.views.copy_of, repeated := out.views.repeated } } := by
  induction trace with
  | nil => rfl
  | push _ _ call rest ih =>
    have first := (restoreBootstrapCopyFields call).1
    rw [ih]
    conv_lhs => rw [first]

private theorem restoreBootstrapRegistration {s out : parse.Input} {idx ord : U32}
    {nm : Str} {imports : Slice U32}
    (call : parse.views.bootstrap.Input.restore_bootstrap_module s idx nm imports = .ok (.Ok ord, out)) :
    ∃ named,
      parse.views.Input.name_native_module s idx nm = .ok (.Ok (), named) ∧
      parse.views.ModuleViews.add_module named.views idx nm imports = .ok (.Ok ord, out.views) ∧
      out = { named with views := out.views } := by
  unfold parse.views.bootstrap.Input.restore_bootstrap_module at call
  obtain ⟨⟨r, named⟩, registered, call⟩ := bind_eq_ok call
  cases r with
  | Err err => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
    obtain ⟨⟨r, views⟩, added, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨named, registered, added, rfl⟩

private theorem bootstrapNativeCalls {s out : parse.Input} {idx : U32} {nm : Str}
    (call : parse.views.Input.name_native_module s idx nm = .ok (.Ok (), out)) :
    ∃ stored,
      alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from nm = .ok stored ∧
      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        core.clone.CloneU32 PairU32ArcStr.Insts.Leap_kernelStoragePageRecord
        s.views.native_modules idx stored = .ok out.views.native_modules ∧
      storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        s.views.native_indices stored idx = .ok out.views.native_indices ∧
      out = { s with views := { s.views with
        native_modules := out.views.native_modules
        native_indices := out.views.native_indices } } := by
  unfold parse.views.Input.name_native_module at call
  simp only [lift, alloc.sync.Arc.clone, Std.bind_ok] at call
  unwind call
  all_goals cases Result.ok_injective call
  exact ⟨_, by assumption, by assumption, by assumption, rfl⟩

private theorem bootstrapNativeLookup {s out : parse.Input} {idx : U32} {nm : Str}
    (call : parse.views.Input.name_native_module s idx nm = .ok (.Ok (), out)) :
    (∀ q, parse.views.Input.native_module_name out q =
      if q = idx then .ok (some nm) else parse.views.Input.native_module_name s q) ∧
    (∀ q, parse.views.Input.native_module_index out q =
      if q = nm then .ok (some idx) else parse.views.Input.native_module_index s q) ∧
    out = { s with views := { s.views with
      native_modules := out.views.native_modules
      native_indices := out.views.native_indices } } := by
  obtain ⟨stored, copied, wroteModule, wroteIndex, shape⟩ := bootstrapNativeCalls call
  have text : alloc.sync.Arc.as_ref stored = nm := by
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at copied
    exact congrArg alloc.sync.Arc.as_ref (Result.ok_injective copied).symm
  refine ⟨?_, ?_, shape⟩
  · intro q
    unfold parse.views.Input.native_module_name
    have read := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      PairU32ArcStr.Insts.Leap_kernelStoragePageRecord core.clone.CloneU32 lawfulEq_u32
      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32
      (m := s.views.native_modules) (k := idx) (v := stored) wroteModule q
    rw [read]
    by_cases same : q = idx
    · simp [same, alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once,
        core.option.Option.map]
      unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at copied
      exact (Result.ok_injective copied).symm
    · simp only [same, id_eq, ↓reduceIte]
  · intro q
    unfold parse.views.Input.native_module_index
    have read := map_get_insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      Str.Insts.Leap_kernelStorageStableHash PairArcStrU32.Insts.Leap_kernelStoragePageRecord
      (core.clone.CloneArc Str) lawfulEq_arcStr
      (B := core.borrow.BorrowArc Str) (f := alloc.sync.Arc.as_ref) (fun _ => rfl)
      lawfulEq_str (m := s.views.native_indices) (k := stored) (v := idx) wroteIndex q
    rw [read, text]
    by_cases same : q = nm <;> simp only [same, ↓reduceIte, Std.bind_ok, core.option.OptionShared0T.copied]

private theorem bootstrapAddModuleFrame {before after : parse.views.ModuleViews}
    {idx ord : U32} {nm : Str} {imports : Slice U32}
    (call : before.add_module idx nm imports = Result.ok (.Ok ord, after)) :
    after = { before with
      closures := after.closures
      identities := after.identities
      modules := after.modules
      names := after.names
      ordinals_by_name := after.ordinals_by_name
      parents := after.parents } := by
  unfold parse.views.ModuleViews.add_module at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨status, _, call⟩ := bind_eq_ok call
      cases status with
      | Err _ =>
        dsimp only at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      | Ok _ =>
        dsimp only at call
        simp only [lift, Std.bind_ok] at call
        iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨finished, loop, call⟩ := bind_eq_ok call
        cases finished with
        | inl pair =>
          rcases pair with ⟨_, _⟩
          cases Result.ok_injective call
        | inr triple =>
          obtain ⟨views, _, _⟩ := triple
          have kept := Layered.Check.ModuleCodec.add_module_loop_views _ _ _ _ loop
          dsimp only at call
          iterate 9 obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          change views = before at kept
          subst views
          rfl

private theorem bootstrapRestoredArtifactsKept {before after : parse.Input} {idx ord : U32}
    {nm : Str} {imports : Slice U32}
    (restored : parse.views.bootstrap.Input.restore_bootstrap_module before idx nm imports = .ok (.Ok ord, after)) :
    after.views.artifacts = before.views.artifacts := by
  obtain ⟨named, nameRead, add, shape⟩ := restoreBootstrapRegistration restored
  have ⟨_, _, _, _, namedShape⟩ := bootstrapNativeCalls nameRead
  have stored := bootstrapAddModuleFrame add
  rw [stored, namedShape]

private theorem BootstrapRegistryReplay.layout {old input out : parse.Input} {image : flat.Image} {tc : Array U8 32#usize}
    {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × Array U8 32#usize)} {items : List (U32 × Array U8 32#usize)}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections items input out) :
    parse.views.bootstrap.Input.bootstrap_layout_matches out sections = .ok true := by
  induction replay with
  | done _ _ _ _ accepted => exact accepted
  | next _ _ _ ih => exact ih

private theorem bootstrapLayoutWritable {s : parse.Input} {sections : Slice (U32 × Array U8 32#usize)}
    (accepted : parse.views.bootstrap.Input.bootstrap_layout_matches s sections = .ok true) :
    parse.views.bootstrap.Input.bootstrap_layout_writable s sections = .ok true := by
  unfold parse.views.bootstrap.Input.bootstrap_layout_matches at accepted
  obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
  dsimp only at accepted
  split at accepted
  · exact accepted
  · cases Result.ok_injective accepted

private abbrev BootstrapDigest := Array U8 32#usize

private theorem BootstrapRegistryReplay.artifactReads {old input out : parse.Input} {image : flat.Image}
    {tc : BootstrapDigest} {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × BootstrapDigest)} {items : List (U32 × BootstrapDigest)}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections items input out) :
    (∀ idx, idx ∉ items.map Prod.fst → lookupArtifactMap out.views.artifacts idx = lookupArtifactMap input.views.artifacts idx) ∧
    (∀ idx, idx ∈ items.map Prod.fst →
      ∃ (hash : BootstrapDigest) (before after : parse.Input) (actual : parse.artifact.Installed),
        (idx, hash) ∈ items ∧ lookupArtifactMap out.views.artifacts idx = .ok (some actual) ∧
          Nonempty (BootstrapReplayedArtifact image mapping old idx hash tc before after actual)) ∧
    (input.views.artifacts.undo = none → out.views.artifacts.undo = none) := by
  induction replay with
  | done _ _ _ final _ =>
    have kept := congrArg (fun s : parse.Input => s.views.artifacts) (finishBootstrapFrame final)
    refine ⟨?_, ?_, ?_⟩
    · intro q _
      exact congrArg (fun m => lookupArtifactMap m q) kept
    · exact fun q mem => False.elim (List.not_mem_nil mem)
    · intro undo
      exact kept.symm ▸ undo
  | @next rest idx digest input afterRows out actual written replayed stored next ih =>
    have oldTable : afterRows.views.artifacts = input.views.artifacts :=
      (congrArg (·.views.artifacts) replayed.copied.fields).trans (bootstrapRestoredArtifactsKept replayed.register)
    obtain ⟨untouched, located, clear⟩ := ih
    have routed (q : U32) : lookupArtifactMap written q =
        if q = idx then .ok (some actual) else lookupArtifactMap input.views.artifacts q := by
      have read := map_get_insert _ _ _ U32.Insts.CoreHashHash _ U32.Insts.Leap_kernelStorageStableHash _ core.clone.CloneU32 lawfulEq_u32 (B := core.borrow.Borrow.Blanket U32)
        (f := id) (fun _ => rfl) lawfulEq_u32 stored q
      change lookupArtifactMap written q =
        (if q = idx then .ok (some actual) else lookupArtifactMap afterRows.views.artifacts q) at read
      simpa only [oldTable] using read
    refine ⟨?_, ?_, ?_⟩
    · intro q outside
      have ne : q ≠ idx := fun same => outside (List.mem_cons.mpr (.inl same))
      have later : q ∉ rest.map Prod.fst := fun present => outside (List.mem_cons_of_mem _ present)
      exact (untouched q later).trans ((routed q).trans (ite_eq_right ne))
    · intro q inside
      by_cases last : q ∈ rest.map Prod.fst
      · obtain ⟨hash, b, a, art, key, read, proof⟩ := located q last
        exact ⟨hash, b, a, art, List.mem_cons_of_mem _ key, read, proof⟩
      · rw [List.map_cons, List.mem_cons, or_iff_left last] at inside
        subst q
        exact ⟨digest, input, afterRows, actual, List.mem_cons_self,
          (untouched idx last).trans ((routed idx).trans (ite_eq_left rfl)), ⟨replayed⟩⟩
    · intro before
      apply clear
      exact (map_insert_undo_none _ _ _ _ (oldTable.symm ▸ before) stored).1

/-! ### Module closures, names, and native indices -/

private theorem bootstrapClosureSingleton {k : Model.KM} {root dst : Model.ModIdx}
    {stamp : Nat} {original : Model.Installed} (h : Model.KM.Inv k)
    (atRoot : (root, stamp, original) ∈ k.artifacts) :
    dst ∈ Model.closureReach k.artifacts ([root]) ↔
      dst = root ∨ ∃ dependency ∈ original.direct, dst ∈ Model.closureReach k.artifacts ([dependency]) := by
  constructor
  · intro reached
    refine Model.closureReach_ind (P := fun x =>
      x = root ∨ ∃ dependency ∈ original.direct, x ∈ Model.closureReach k.artifacts ([dependency])) ?_ ?_ dst reached
    · intro x seed
      exact .inl (List.mem_singleton.mp seed)
    · intro src ts art d record prior direct
      rcases prior with rfl | ⟨parent, atParent, inParent⟩
      · have same := Model.eq_of_mem_of_key_nodup h.artifactsNodup.1 record atRoot rfl
        cases same
        exact .inr ⟨d, direct, Model.closureReach_self _ _ (List.mem_singleton_self _)⟩
      · exact .inr ⟨parent, atParent, Model.closureReach_closed inParent record direct⟩
  · rintro (rfl | ⟨parent, atParent, reached⟩)
    · exact Model.closureReach_self _ _ (List.mem_singleton_self _)
    · have parentReached := Model.closureReach_closed
        (Model.closureReach_self _ _ (List.mem_singleton_self root)) atRoot atParent
      exact Model.closureReach_trans parentReached reached

private theorem bootstrapClosureKept {before after : parse.views.ModuleViews}
    {idx ord cur owner : U32} {nm : Str} {imports : Slice U32}
    (registered : ModuleRegistration before after idx nm imports ord)
    (order : ClosureOrder before) (inside : cur.val < before.closures.len.val) :
    parse.views.ModuleViews.includes after cur owner = parse.views.ModuleViews.includes before cur owner := by
  obtain ⟨beforeBits, beforeRead⟩ := order.stored cur inside
  obtain ⟨keep, _⟩ := base_push_extends_and_index (r := alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord)
    order.length registered.closureAppend
  have afterRead := keep.index beforeRead
  unfold parse.views.ModuleViews.includes
  simp only [lift, Std.bind_ok, beforeRead, afterRead]

private theorem bootstrapPrefixClosed {k : Model.KM} {seen : List Model.ModIdx}
    (closed : ∀ i stamp art, (i, stamp, art) ∈ k.artifacts → i ∈ seen → ∀ d ∈ art.direct, d ∈ seen)
    {i d : Model.ModIdx} (known : i ∈ seen) (reachable : d ∈ Model.closureReach k.artifacts ([i])) :
    d ∈ seen :=
  Model.closureReach_ind (fun _ atSeed => List.mem_singleton.mp atSeed ▸ known)
    (fun m ts art dst mem reached dep => closed m ts art mem reached dst dep) d reachable

private theorem bootstrapForall₂Left {a b : Type} {rel : a → b → Prop} {xs : List a} {ys : List b}
    (both : List.Forall₂ rel xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, rel x y := by
  induction both with
  | nil => simp
  | cons h _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, mem, pr⟩ := ih x later
      exact ⟨y, List.mem_cons_of_mem _ mem, pr⟩

private theorem bootstrapForall₂Right {a b : Type} {rel : a → b → Prop} {xs : List a} {ys : List b}
    (both : List.Forall₂ rel xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, rel x y := by
  induction both with
  | nil => simp
  | cons h _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, mem, pr⟩ := ih y later
      exact ⟨x, List.mem_cons_of_mem _ mem, pr⟩

private structure BootstrapClosureInv (k : Model.KM) (views : parse.views.ModuleViews) (keys : List U32) : Prop where
  order : ClosureOrder views
  ordinals : ModuleOrdinals views
  read : ∀ idx, ∃ o, lookupModU32 views.modules idx = .ok o ∧ (o.isSome ↔ idx ∈ keys)
  closed : ∀ i stamp art, (i, stamp, art) ∈ k.artifacts →
    i ∈ keys.map (fun x => UInt32.ofNat x.val) → ∀ d ∈ art.direct, d ∈ keys.map (fun x => UInt32.ofNat x.val)
  includes : ∀ idx other cur target,
    lookupModU32 views.modules idx = .ok (some cur) →
    lookupModU32 views.modules other = .ok (some target) →
    (parse.views.ModuleViews.includes views cur target = .ok true ↔
      UInt32.ofNat other.val ∈ Model.closureReach k.artifacts ([UInt32.ofNat idx.val]))

private theorem BootstrapClosureInv.of_registration {k : Model.KM} {before after : parse.views.ModuleViews}
    {keys : List U32} {idx ord : U32} {nm : Str} {imports : Slice U32} {art : Model.Installed}
    (inv : Model.KM.Inv k) (prior : BootstrapClosureInv k before keys)
    (added : ModuleRegistration before after idx nm imports ord)
    (found : k.artifactOf (UInt32.ofNat idx.val) = some art)
    (deps : imports.val.map (fun x => UInt32.ofNat x.val) = art.direct) :
    BootstrapClosureInv k after (idx :: keys) := by
  have lookup (q : U32) : lookupModU32 after.modules q =
      if q = idx then .ok (some ord) else lookupModU32 before.modules q := by
    exact map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 added.moduleIndexInsert q
  have beforeRead {q o : U32} (got : lookupModU32 before.modules q = .ok (some o)) : q ∈ keys := by
    obtain ⟨priorO, priorCall, mem⟩ := prior.read q
    cases Result.ok_injective (priorCall.symm.trans got)
    exact mem.mp rfl
  have atIdx : lookupModU32 after.modules idx = .ok (some ord) := by rw [lookup, ite_eq_left rfl]
  have afterOrd := added.ordinals prior.ordinals
  have afterOrder := added.closureOrder prior.order
  obtain ⟨stamp, oldArt⟩ := Model.KM.artifactOf_some found
  let parentRel := fun (q : U32) (record : U32 × alloc.vec.Vec U64) =>
    lookupModU32 before.modules q = .ok (some record.1) ∧
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord before.closures
        (UScalar.cast .Usize record.1) = .ok record.2
  have parents : List.Forall₂ parentRel imports.val added.parentClosures := added.orderedImports
  have leftParent := bootstrapForall₂Left parents
  have rightParent := bootstrapForall₂Right parents
  have parenting : ∀ d ∈ art.direct, d ∈ keys.map (fun x => UInt32.ofNat x.val) := by
    intro d contains
    rw [← deps] at contains
    obtain ⟨key, present, rfl⟩ := List.mem_map.mp contains
    obtain ⟨p, _, hp⟩ := leftParent key present
    exact List.mem_map_of_mem (beforeRead hp.1)
  refine ⟨afterOrder, afterOrd, ?_, ?_, ?_⟩
  · intro j
    by_cases same : j = idx
    · subst j
      exact ⟨some ord, atIdx, by simp⟩
    · obtain ⟨o, got, iff⟩ := prior.read j
      refine ⟨o, ?_, ?_⟩
      · rwa [lookup, ite_eq_right same]
      · simpa only [List.mem_cons, same, false_or] using iff
  · intro i stamp₁ art₁ entry present d dep
    rw [List.map_cons, List.mem_cons] at present
    rcases present with rfl | prev
    · have eq := Model.eq_of_mem_of_key_nodup inv.artifactsNodup.1 entry oldArt rfl
      cases eq
      exact List.mem_cons_of_mem _ (parenting d dep)
    · exact List.mem_cons_of_mem _ (prior.closed i stamp₁ art₁ entry prev d dep)
  · intro i j oi oj gotI gotJ
    by_cases iNew : i = idx <;> by_cases jNew : j = idx
    · subst i
      subst j
      cases Option.some.inj (Result.ok_injective (gotI.symm.trans atIdx))
      cases Option.some.inj (Result.ok_injective (gotJ.symm.trans atIdx))
      have lo : ord.val < after.closures.len.val := afterOrd.1 _ _ atIdx
      simp only [afterOrder.refl _ lo, true_iff]
      exact Model.closureReach_self _ _ (List.mem_singleton_self _)
    · subst i
      cases Option.some.inj (Result.ok_injective (gotI.symm.trans atIdx))
      rw [lookup, ite_eq_right jNew] at gotJ
      rw [added.includes_iff prior.order.length, bootstrapClosureSingleton inv oldArt]
      have keysInjective : Function.Injective (fun a : U32 => UInt32.ofNat a.val) := by
        intro a b same
        apply UScalar.eq_of_val_eq
        simpa [UInt32.toNat_ofNat, Nat.mod_eq_of_lt a.hBounds, Nat.mod_eq_of_lt b.hBounds] using congrArg UInt32.toNat same
      have neqOrd : ord ≠ oj := by
        intro same
        have h := prior.ordinals.1 j oj gotJ
        rw [← same, added.ordinalAtEnd] at h
        omega
      rw [or_iff_right neqOrd, or_iff_right (fun test => jNew (keysInjective test))]
      constructor
      · rintro ⟨p, mp, hbits⟩
        obtain ⟨q, hq, hp⟩ := rightParent p mp
        refine ⟨UInt32.ofNat q.val, ?_, ?_⟩
        · rw [← deps]
          exact List.mem_map_of_mem hq
        · apply (prior.includes q j p.1 oj hp.1 gotJ).mp
          exact (includes_iff_closureHas hp.2).mpr hbits
      · rintro ⟨d, hd, reachable⟩
        rw [← deps] at hd
        obtain ⟨q, occurs, rfl⟩ := List.mem_map.mp hd
        obtain ⟨p, mp, hp⟩ := leftParent q occurs
        refine ⟨p, mp, (includes_iff_closureHas hp.2).mp ?_⟩
        exact (prior.includes q j p.1 oj hp.1 gotJ).mpr reachable
    · subst j
      cases Option.some.inj (Result.ok_injective (gotJ.symm.trans atIdx))
      rw [lookup, ite_eq_right iNew] at gotI
      have old := prior.ordinals.1 i oi gotI
      have notConcrete : parse.views.ModuleViews.includes after oi ord ≠ .ok true := by
        intro yes
        have bound := afterOrder.earlier yes
        rw [added.ordinalAtEnd] at bound
        omega
      have notModel : UInt32.ofNat idx.val ∉ Model.closureReach k.artifacts ([UInt32.ofNat i.val]) := by
        intro reach
        have reached := bootstrapPrefixClosed prior.closed (List.mem_map_of_mem (beforeRead gotI)) reach
        obtain ⟨q, hq, eq⟩ := List.mem_map.mp reached
        have rawEq : q = idx := by
          apply UScalar.eq_of_val_eq
          simpa [UInt32.toNat_ofNat, Nat.mod_eq_of_lt q.hBounds, Nat.mod_eq_of_lt idx.hBounds] using congrArg UInt32.toNat eq
        subst q
        obtain ⟨o, h, yes⟩ := prior.read idx
        change moduleMapGet before.modules idx = _ at h
        rw [added.indexFresh] at h
        cases Result.ok_injective h
        cases yes.mpr hq
      exact iff_of_false notConcrete notModel
    · rw [lookup, ite_eq_right iNew] at gotI
      rw [lookup, ite_eq_right jNew] at gotJ
      rw [bootstrapClosureKept added prior.order (prior.ordinals.1 i oi gotI)]
      exact prior.includes _ _ _ _ gotI gotJ

private theorem bootstrapAddedNameFresh {s out : parse.views.ModuleViews} {idx ord : U32}
    {nm : Str} {imports : Slice U32} (added : s.add_module idx nm imports = .ok (.Ok ord, out)) :
    lookupStrU32 s.ordinals_by_name nm = .ok none := by
  unfold parse.views.ModuleViews.add_module at added
  obtain ⟨already, _, added⟩ := bind_eq_ok added
  cases already
  swap
  · simp only [↓reduceIte] at added
    iterate 5 obtain ⟨_, _, added⟩ := bind_eq_ok added
    cases Result.ok_injective added
  simp only [Bool.false_eq_true, ↓reduceIte] at added
  obtain ⟨b, hasName, added⟩ := bind_eq_ok added
  cases b
  swap
  · simp only [↓reduceIte] at added
    iterate 5 obtain ⟨_, _, added⟩ := bind_eq_ok added
    cases Result.ok_injective added
  unfold storage.Map.contains_key at hasName
  obtain ⟨old, read, hasName⟩ := bind_eq_ok hasName
  cases old with
  | none => exact read
  | some _ => cases Result.ok_injective hasName

private theorem bootstrapBaseGetOfIndex {α : Type} {inst : storage.PageRecord α}
    {table : storage.Base α} {i : Usize} {x : α}
    (read : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index inst table i = .ok x) :
    storage.Base.get inst table i = .ok (some x) := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index at read
  obtain ⟨o, got, read⟩ := bind_eq_ok read
  cases o with
  | none => simp [core.option.Option.expect, ofOption] at read
  | some y => cases Result.ok_injective read; exact got

private structure BootstrapNameSlots (k : Model.KM) (views : parse.views.ModuleViews) : Prop where
  nameLen : views.names.len = views.closures.len
  parentLen : views.parents.len = views.closures.len
  identityLen : views.identities.len = views.closures.len
  namesWell : BaseLenWF views.names
  find : ∀ (idx ord : U32) (artifact : Model.Installed),
    lookupModU32 views.modules idx = .ok (some ord) →
    k.artifactOf (UInt32.ofNat idx.val) = some artifact →
    ∃ rawNm,
      storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        views.names (UScalar.cast .Usize ord) = .ok (some rawNm) ∧
      strToUTF8? rawNm = some artifact.name ∧ lookupStrU32 views.ordinals_by_name rawNm = .ok (some ord)

private theorem BootstrapNameSlots.of_registration {k : Model.KM} {before after : parse.views.ModuleViews}
    {idx ord : U32} {nm : Str} {imports : Slice U32} {art : Model.Installed}
    (prior : BootstrapNameSlots k before) (add : before.add_module idx nm imports = .ok (.Ok ord, after))
    (registration : ModuleRegistration before after idx nm imports ord)
    (model : k.artifactOf (UInt32.ofNat idx.val) = some art) (text : strToUTF8? nm = some art.name) :
    BootstrapNameSlots k after := by
  have freshText := bootstrapAddedNameFresh add
  have storedText : registration.storedName = nm := by
    have read := registration.ownedName
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at read
    exact (Result.ok_injective read).symm
  have ⟨nameGrowth, newName⟩ := base_push_extends_and_index
    (r := alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord) prior.namesWell registration.nameAppend
  have byIndex (q : U32) : lookupModU32 after.modules q =
      if q = idx then .ok (some ord) else lookupModU32 before.modules q := by
    exact map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 registration.moduleIndexInsert q
  have byName (q : Str) : lookupStrU32 after.ordinals_by_name q =
      if q = nm then .ok (some ord) else lookupStrU32 before.ordinals_by_name q := by
    have writes := registration.nameInsert
    rw [storedText] at writes
    exact map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
      (B := core.borrow.BorrowArc Str) (f := alloc.sync.Arc.as_ref) (fun _ => rfl) lawfulEq_str writes q
  have lengthClosure := base_push_len_succ registration.closureAppend
  have lengthName := base_push_len_succ registration.nameAppend
  have lengthParent := base_push_len_succ registration.parentAppend
  have lengthIdentity := base_push_len_succ registration.identityAppend
  refine ⟨UScalar.eq_of_val_eq (by rw [lengthName, lengthClosure, prior.nameLen]),
    UScalar.eq_of_val_eq (by rw [lengthParent, lengthClosure, prior.parentLen]),
    UScalar.eq_of_val_eq (by rw [lengthIdentity, lengthClosure, prior.identityLen]), nameGrowth.2.1, ?_⟩
  intro j o jart lookup coupled
  by_cases same : j = idx
  · subst j
    rw [byIndex, ite_eq_left rfl] at lookup
    cases Option.some.inj (Result.ok_injective lookup)
    rw [model] at coupled
    cases Option.some.inj coupled
    have val := registration.ordinalAtEnd
    have atSlot : UScalar.cast .Usize ord = before.names.len := by
      apply UScalar.eq_of_val_eq
      rw [U32.cast_Usize_val_eq, val, prior.nameLen]
    refine ⟨nm, ?_, text, by rw [byName, ite_eq_left rfl]⟩
    rw [atSlot, ← storedText]
    exact bootstrapBaseGetOfIndex newName
  · rw [byIndex, ite_eq_right same] at lookup
    obtain ⟨oldText, got, spelling, priorOrdinal⟩ := prior.find j o jart lookup coupled
    have nameNe : oldText ≠ nm := by
      rintro rfl
      rw [freshText] at priorOrdinal
      cases Result.ok_injective priorOrdinal
    exact ⟨oldText, nameGrowth.get_some got, spelling, by rwa [byName, ite_eq_right nameNe]⟩

private theorem bootstrapFindOfKeyNodup {a b : Type} [BEq b] [LawfulBEq b] (key : a → b)
    {xs : List a} {value : a} (nd : (xs.map key).Nodup) (mem : value ∈ xs) :
    xs.find? (fun row => key row == key value) = some value := by
  induction xs with
  | nil => cases mem
  | cons head tail ih =>
    simp only [List.find?_cons]
    by_cases same : key head = key value
    · have eq := List.inj_on_of_nodup_map nd (List.mem_cons_self (a := head) (l := tail)) mem same
      simp [eq]
    · have tailMem := List.mem_of_ne_of_mem (fun eq => same (congrArg key eq).symm) mem
      simp only [beq_eq_false_iff_ne.mpr same]
      exact ih (List.nodup_cons.mp (by simpa only [List.map_cons] using nd)).2 tailMem

private structure BootstrapNativeInv (k : Model.KM) (s : parse.Input) (keys : List U32) : Prop where
  byIndex : ∀ q : U32, ∃ o, parse.views.Input.native_module_name s q = .ok o ∧
    ∀ text, o.bind strToUTF8? = some text ↔ q ∈ keys ∧ (UInt32.ofNat q.val, text) ∈ k.natives
  byText : ∀ q : Str, ∀ text, strToUTF8? q = some text →
    ∃ o, parse.views.Input.native_module_index s q = .ok o ∧
      ∀ idx, o = some idx ↔ idx ∈ keys ∧ (UInt32.ofNat idx.val, text) ∈ k.natives

private theorem BootstrapNativeInv.register {k : Model.KM} {s out : parse.Input} {keys : List U32}
    {idx : U32} {nameRaw : Str} {nm : String} (inv : Model.KM.Inv k)
    (prior : BootstrapNativeInv k s keys)
    (registered : parse.views.Input.name_native_module s idx nameRaw = .ok (.Ok (), out))
    (parsed : strToUTF8? nameRaw = some nm) (model : k.nativeNameOf (UInt32.ofNat idx.val) = some nm) :
    BootstrapNativeInv k out (idx :: keys) := by
  obtain ⟨indexRead, textRead, _⟩ := bootstrapNativeLookup registered
  have modelMem : (UInt32.ofNat idx.val, nm) ∈ k.natives := by
    change ((k.natives.find? fun p => p.1 == UInt32.ofNat idx.val).map Prod.snd) = some nm at model
    obtain ⟨p, found, text⟩ := Option.map_eq_some_iff.mp model
    have key : p.1 = UInt32.ofNat idx.val := by simpa using List.find?_some found
    have original := List.mem_of_find?_eq_some found
    have same : p = (UInt32.ofNat idx.val, nm) := Prod.ext key text
    rwa [same] at original
  refine ⟨?_, ?_⟩
  · intro q
    by_cases key : q = idx
    · subst q
      refine ⟨some nameRaw, by rw [indexRead, ite_eq_left rfl], ?_⟩
      intro text
      change strToUTF8? nameRaw = some text ↔ _
      rw [parsed, Option.some.injEq]
      simp only [List.mem_cons_self, true_and]
      refine ⟨fun h => h ▸ modelMem, fun old => ?_⟩
      exact congrArg Prod.snd (List.inj_on_of_nodup_map inv.nativesNodup.1 modelMem old rfl)
    · obtain ⟨o, got, iff⟩ := prior.byIndex q
      refine ⟨o, by rwa [indexRead, ite_eq_right key], ?_⟩
      simpa only [List.mem_cons, key, false_or] using iff
  · intro q text htext
    rw [textRead]
    by_cases rawEq : q = nameRaw
    · subst q
      have textEq := Option.some.inj (htext.symm.trans parsed)
      subst text
      refine ⟨some idx, by rw [ite_eq_left rfl], ?_⟩
      intro j
      simp only [Option.some.injEq]
      refine ⟨fun eq => eq ▸ ⟨List.mem_cons_self, modelMem⟩, fun h => ?_⟩
      have same := congrArg Prod.fst (List.inj_on_of_nodup_map inv.nativesNodup.2.1 modelMem h.2 rfl)
      apply UScalar.eq_of_val_eq
      simpa [UInt32.toNat_ofNat, Nat.mod_eq_of_lt idx.hBounds, Nat.mod_eq_of_lt j.hBounds] using congrArg UInt32.toNat same
    · obtain ⟨o, got, iff⟩ := prior.byText q text htext
      refine ⟨o, by rwa [ite_eq_right rawEq], ?_⟩
      intro j
      rw [iff j, List.mem_cons]
      refine ⟨fun h => ⟨.inr h.1, h.2⟩, ?_⟩
      rintro ⟨same | before, h⟩
      · subst j
        have same : text = nm := congrArg Prod.snd (List.inj_on_of_nodup_map inv.nativesNodup.1 h modelMem rfl)
        exact (rawEq (Layered.Sim.strToUTF8?_inj (same ▸ htext) parsed)).elim
      · exact ⟨before, h⟩

private theorem BootstrapNativeInv.to_rep {k : Model.KM} {s : parse.Input} {keys : List U32} {root : Bool}
    (prior : BootstrapNativeInv k s keys) (inv : Model.KM.Inv k)
    (covered : ∀ idx : U32, idx ∈ keys ↔ (k.artifactOf (UInt32.ofNat idx.val)).isSome) :
    (∀ idx : U32, ∃ o, parse.views.Input.native_module_name s idx = .ok o ∧
      o.bind strToUTF8? = (k.loadBootstrap root).nativeNameOf (UInt32.ofNat idx.val)) ∧
    (∀ (raw : Str) (nm : String), strToUTF8? raw = some nm →
      ∃ o, parse.views.Input.native_module_index s raw = .ok o ∧
        o.map (fun i => UInt32.ofNat i.val) = (k.loadBootstrap root).nativeIdxOf nm) := by
  let filtered := k.natives.filter fun p => (k.artifactOf p.1).isSome
  have idxNodup : (filtered.map Prod.fst).Nodup := (List.filter_sublist.map _).nodup inv.nativesNodup.1
  have nameNodup : (filtered.map Prod.snd).Nodup := (List.filter_sublist.map _).nodup inv.nativesNodup.2.1
  constructor
  · intro idx
    obtain ⟨o, read, correct⟩ := prior.byIndex idx
    refine ⟨o, read, ?_⟩
    apply Option.ext
    intro text
    change o.bind strToUTF8? = some text ↔
      (filtered.find? (fun p => p.1 == UInt32.ofNat idx.val)).map Prod.snd = some text
    rw [correct, covered, Option.map_eq_some_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hasArt, contains⟩
      have mem : (UInt32.ofNat idx.val, text) ∈ filtered := List.mem_filter.mpr ⟨contains, hasArt⟩
      exact ⟨_, bootstrapFindOfKeyNodup Prod.fst idxNodup mem, rfl⟩
    · rintro ⟨p, found, textEq⟩
      have key := List.find?_some found
      have mem := List.mem_filter.mp (List.mem_of_find?_eq_some found)
      have same : p = (UInt32.ofNat idx.val, text) := Prod.ext (beq_iff_eq.mp key) textEq
      rw [same] at mem
      exact ⟨mem.2, mem.1⟩
  · intro raw nm parsed
    obtain ⟨o, read, correct⟩ := prior.byText raw nm parsed
    refine ⟨o, read, ?_⟩
    apply Option.ext
    intro key
    change o.map (fun i => UInt32.ofNat i.val) = some key ↔
      (filtered.find? (fun p => p.2 == nm)).map Prod.fst = some key
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨registered, mem⟩ := (correct i).mp hi
      have here : (UInt32.ofNat i.val, nm) ∈ filtered := List.mem_filter.mpr ⟨mem, (covered i).mp registered⟩
      exact ⟨_, bootstrapFindOfKeyNodup Prod.snd nameNodup here, rfl⟩
    · rintro ⟨p, found, rfl⟩
      let i : U32 := ⟨p.1.toBitVec⟩
      have point : UInt32.ofNat i.val = p.1 := by
        exact UInt32.ofNat_toNat
      have mem := List.mem_filter.mp (List.mem_of_find?_eq_some found)
      have nameEq : p.2 = nm := by
        have h : (p.2 == nm) = true := List.find?_some (p := fun p : Model.ModIdx × String => p.2 == nm) found
        exact beq_iff_eq.mp h
      have pairEq : p = (UInt32.ofNat i.val, nm) := Prod.ext point.symm nameEq
      rw [pairEq] at mem
      exact ⟨i, (correct i).mpr ⟨(covered i).mpr mem.2, mem.1⟩, point⟩

private theorem BootstrapClosureInv.transfer {k : Model.KM} {keys : List U32} {before after : parse.views.ModuleViews}
    (prior : BootstrapClosureInv k before keys) (mods : after.modules = before.modules)
    (closure : after.closures = before.closures) : BootstrapClosureInv k after keys := by
  have includes (a b : U32) : parse.views.ModuleViews.includes after a b =
      parse.views.ModuleViews.includes before a b := by
    unfold parse.views.ModuleViews.includes
    rw [closure]
  refine ⟨prior.order.of_closures_eq closure, prior.ordinals.congr (congrArg (·.len) closure) (by intro; change lookupModU32 after.modules _ = lookupModU32 before.modules _; rw [mods]), ?_, prior.closed, ?_⟩
  · simpa only [mods] using prior.read
  · intro idx other cur target left right
    rw [mods] at left right
    rw [includes]
    exact prior.includes _ _ _ _ left right

private theorem BootstrapNameSlots.transfer {k : Model.KM} {before after : parse.views.ModuleViews}
    (prior : BootstrapNameSlots k before) (mods : after.modules = before.modules)
    (closure : after.closures = before.closures) (names : after.names = before.names)
    (parents : after.parents = before.parents) (identities : after.identities = before.identities)
    (ordinals : after.ordinals_by_name = before.ordinals_by_name) : BootstrapNameSlots k after := by
  refine ⟨by rw [names, closure, prior.nameLen], by rw [parents, closure, prior.parentLen],
    by rw [identities, closure, prior.identityLen], names.symm ▸ prior.namesWell, ?_⟩
  simpa only [mods, names, ordinals] using prior.find

private theorem BootstrapNativeInv.transfer {k : Model.KM} {keys : List U32} {before after : parse.Input}
    (prior : BootstrapNativeInv k before keys) (byIdx : after.views.native_modules = before.views.native_modules)
    (byRaw : after.views.native_indices = before.views.native_indices) : BootstrapNativeInv k after keys := by
  exact ⟨by simpa only [parse.views.Input.native_module_name, byIdx] using prior.byIndex,
    by simpa only [parse.views.Input.native_module_index, byRaw] using prior.byText⟩

private structure BootstrapRegistryView (k : Model.KM) (s : parse.Input) (keys : List U32) : Prop where
  closures : BootstrapClosureInv k s.views keys
  names : BootstrapNameSlots k s.views
  natives : BootstrapNativeInv k s keys
  modulesUndo : s.views.modules.undo = none
  namesUndo : s.views.ordinals_by_name.undo = none

private theorem BootstrapRegistryView.transfer {k : Model.KM} {keys : List U32} {before after : parse.Input}
    (prior : BootstrapRegistryView k before keys) (mods : after.views.modules = before.views.modules)
    (closure : after.views.closures = before.views.closures) (names : after.views.names = before.views.names)
    (parents : after.views.parents = before.views.parents) (identities : after.views.identities = before.views.identities)
    (ordinals : after.views.ordinals_by_name = before.views.ordinals_by_name)
    (byIdx : after.views.native_modules = before.views.native_modules)
    (byRaw : after.views.native_indices = before.views.native_indices) : BootstrapRegistryView k after keys := by
  refine ⟨prior.closures.transfer mods closure,
    prior.names.transfer mods closure names parents identities ordinals,
    prior.natives.transfer byIdx byRaw, ?_, ?_⟩
  · simpa only [mods] using prior.modulesUndo
  · simpa only [ordinals] using prior.namesUndo

private theorem BootstrapRegistryView.register {k : Model.KM} {keys : List U32} {before after : parse.Input}
    {idx ord : U32} {nm : Str} {imports : Slice U32} {art : Model.Installed}
    (prior : BootstrapRegistryView k before keys) (inv : Model.KM.Inv k)
    (added : parse.views.bootstrap.Input.restore_bootstrap_module before idx nm imports = .ok (.Ok ord, after))
    (model : k.artifactOf (UInt32.ofNat idx.val) = some art) (spelling : strToUTF8? nm = some art.name)
    (deps : imports.val.map (fun x => UInt32.ofNat x.val) = art.direct) :
    BootstrapRegistryView k after (idx :: keys) := by
  obtain ⟨named, nameRead, add, shape⟩ := restoreBootstrapRegistration added
  have ⟨_, _, _, _, rename⟩ := bootstrapNativeCalls nameRead
  obtain ⟨register⟩ := add_module_registration add
  have viewFrame := bootstrapAddModuleFrame add
  have ⟨stamp, item⟩ := Model.KM.artifactOf_some model
  have native := inv.artifactsNodup.2.2 _ item
  have heldNative := prior.natives.register inv nameRead spelling native
  exact ⟨(prior.closures.transfer (by rw [rename]) (by rw [rename])).of_registration inv register model deps,
    (prior.names.transfer (by rw [rename]) (by rw [rename]) (by rw [rename])
      (by rw [rename]) (by rw [rename]) (by rw [rename])).of_registration add register model spelling,
    heldNative.transfer (by rw [viewFrame]) (by rw [viewFrame]),
    (map_insert_undo_none _ _ _ _ (by rw [rename]; exact prior.modulesUndo) register.moduleIndexInsert).1,
    (map_insert_undo_none _ _ _ _ (by rw [rename]; exact prior.namesUndo) register.nameInsert).1⟩

private theorem BootstrapRegistryReplay.views {old input out : parse.Input} {image : flat.Image} {k : Model.KM}
    {tc : BootstrapDigest} {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × BootstrapDigest)} {items : List (U32 × BootstrapDigest)} {keys : List U32}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections items input out)
    (model : ∀ idx actual, lookupArtifactMap old.views.artifacts idx = .ok (some actual) →
      ∃ art, k.artifactOf (UInt32.ofNat idx.val) = some art ∧ InstalledArtifactMatches old actual art)
    (inv : Model.KM.Inv k) (start : BootstrapRegistryView k input keys) :
    BootstrapRegistryView k out ((items.map Prod.fst).reverse ++ keys) := by
  induction replay generalizing keys with
  | done _ _ _ finalized _ =>
    have frame := finishBootstrapFrame finalized
    exact start.transfer (by rw [frame]) (by rw [frame]) (by rw [frame]) (by rw [frame]) (by rw [frame])
      (by rw [frame]) (by rw [frame]) (by rw [frame])
  | @next rest idx digest input afterRows out actual written replayed stored next ih =>
    obtain ⟨art, found, fits⟩ := model idx replayed.original replayed.oldLookup
    have first := start.register inv replayed.register found
      (replayed.spelling.trans fits.1) (by rw [alloc.vec.Vec.deref, Slice.from_val, replayed.imports]; exact fits.2.2.2.2.1)
    have frame := replayed.copied.fields
    have carried : BootstrapRegistryView k { afterRows with views := {afterRows.views with artifacts := written} } (idx :: keys) :=
      first.transfer (congrArg (·.views.modules) frame) (congrArg (·.views.closures) frame)
        (congrArg (·.views.names) frame) (congrArg (·.views.parents) frame)
        (congrArg (·.views.identities) frame) (congrArg (·.views.ordinals_by_name) frame)
        (congrArg (·.views.native_modules) frame) (congrArg (·.views.native_indices) frame)
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using ih carried

/-! ### Display routing -/

private theorem restoreBootstrapCopyRoute {s out : parse.Input} {nm display : U32} {seen : Bool}
    (call : parse.views.bootstrap.Input.restore_bootstrap_copy s nm display seen = .ok out) :
    ∀ q, lookupModU32 out.views.copy_of q =
      if nm ≠ display ∧ q = nm then .ok (some display) else lookupModU32 s.views.copy_of q := by
  intro q
  unfold parse.views.bootstrap.Input.restore_bootstrap_copy at call
  by_cases same : nm = display
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at call
    unwind call
    all_goals
      cases Result.ok_injective call
      simp only [same, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  · have cmp : (nm != display) = true := by simpa using same
    simp only [cmp, ↓reduceIte] at call
    unwind call
    all_goals
      cases Result.ok_injective call
      simpa only [same, ne_eq, not_false_eq_true, true_and, id_eq, lookupModU32] using
        (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
          (f := id) (fun _ => rfl) lawfulEq_u32 (by assumption) q)

private theorem restoreBootstrapCopyBucket {s out : parse.Input} {nm display : U32} {seen : Bool}
    (distinct : nm ≠ display)
    (call : parse.views.bootstrap.Input.restore_bootstrap_copy s nm display seen = .ok out) :
    ∃ cs, lookupCopiesMap out.views.copies display = .ok (some cs) ∧ nm ∈ cs.val := by
  unfold parse.views.bootstrap.Input.restore_bootstrap_copy at call
  have cmp : (nm != display) = true := by simpa using distinct
  simp only [cmp, ↓reduceIte] at call
  unwind call
  all_goals
    cases Result.ok_injective call
    have read := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      PairU32VecU32.Insts.Leap_kernelStoragePageRecord
      core.clone.CloneU32 lawfulEq_u32 (B := core.borrow.Borrow.Blanket U32)
      (f := id) (fun _ => rfl) lawfulEq_u32 (m := s.views.copies) (k := display) (by assumption) display
    simp only [id_eq, ↓reduceIte] at read
    refine ⟨_, read, ?_⟩
    rw [Layered.Check.vec_push_val (by assumption)]
    exact List.mem_append_right _ List.mem_cons_self

private def BootstrapBucketMember (s : parse.Input) (display nm : U32) : Prop :=
  ∃ cs, lookupCopiesMap s.views.copies display = .ok (some cs) ∧ nm ∈ cs.val

private theorem restoreBootstrapCopyBucketFrame {s out : parse.Input} {nm display : U32} {seen : Bool}
    (call : parse.views.bootstrap.Input.restore_bootstrap_copy s nm display seen = .ok out) :
    (∀ d c, BootstrapBucketMember s d c → BootstrapBucketMember out d c) ∧
    (∀ d c, BootstrapBucketMember out d c →
      BootstrapBucketMember s d c ∨ d = display ∧ (c = nm ∨ c = display)) ∧
    (s.views.copies.undo = none → out.views.copies.undo = none) := by
  let insert := fun (bucket : alloc.vec.Vec U32) (outMap : storage.Map U32 (alloc.vec.Vec U32)) =>
    storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32VecU32.Insts.Leap_kernelStoragePageRecord
      s.views.copies display bucket = .ok outMap
  have inserted {out : parse.Input} {bucket : alloc.vec.Vec U32}
      (stored : insert bucket out.views.copies)
      (before : ∀ cs, lookupCopiesMap s.views.copies display = .ok (some cs) →
        ∀ c ∈ cs.val, c ∈ bucket.val)
      (after : ∀ c ∈ bucket.val,
        BootstrapBucketMember s display c ∨ c = nm ∨ c = display) :
      (∀ d c, BootstrapBucketMember s d c → BootstrapBucketMember out d c) ∧
      (∀ d c, BootstrapBucketMember out d c →
        BootstrapBucketMember s d c ∨ d = display ∧ (c = nm ∨ c = display)) ∧
      (s.views.copies.undo = none → out.views.copies.undo = none) := by
    have read (d : U32) : lookupCopiesMap out.views.copies d =
        if d = display then .ok (some bucket) else lookupCopiesMap s.views.copies d := by
      exact map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        PairU32VecU32.Insts.Leap_kernelStoragePageRecord core.clone.CloneU32 lawfulEq_u32
        (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 stored d
    refine ⟨?_, ?_, fun h => (map_insert_undo_none _ _ _ _ h stored).1⟩
    · rintro d c ⟨xs, got, member⟩
      by_cases same : d = display
      · subst d
        exact ⟨bucket, by simp only [read, ↓reduceIte], before xs got c member⟩
      · exact ⟨xs, by rwa [read, ite_eq_right same], member⟩
    · rintro d c ⟨xs, got, member⟩
      by_cases same : d = display
      · subst d
        rw [read, ite_eq_left rfl] at got
        cases Option.some.inj (Result.ok_injective got)
        rcases after c member with old | new
        · exact .inl old
        · exact .inr ⟨rfl, new⟩
      · exact .inl ⟨xs, by rwa [read, ite_eq_right same] at got, member⟩
  have afterPush {state : parse.Input} {old : Option (alloc.vec.Vec U32)} {seed bucket : alloc.vec.Vec U32}
      {extra : List U32} (found : lookupCopiesMap s.views.copies display = .ok old)
      (seedVal : seed.val = (old.map (·.val)).getD [] ++ extra)
      (extraDisplay : ∀ c ∈ extra, c = display)
      (pushed : alloc.vec.Vec.push seed nm = .ok bucket)
      (wrote : insert bucket state.views.copies) :
      (∀ d c, BootstrapBucketMember s d c → BootstrapBucketMember state d c) ∧
      (∀ d c, BootstrapBucketMember state d c →
        BootstrapBucketMember s d c ∨ d = display ∧ (c = nm ∨ c = display)) ∧
      (s.views.copies.undo = none → state.views.copies.undo = none) := by
    have bucketVal := (Layered.Check.vec_push_val pushed).trans (congrArg (· ++ [nm]) seedVal)
    apply inserted wrote
    · intro cs was c here
      have eq := Result.ok_injective (was.symm.trans found)
      rw [bucketVal, ← eq]
      exact List.mem_append_left _ (List.mem_append_left extra here)
    · intro c member
      rw [bucketVal] at member
      rcases List.mem_append.mp member with older | newest
      · rcases List.mem_append.mp older with earlier | fresh
        · cases old with
          | none => cases earlier
          | some old => exact .inl ⟨old, found, earlier⟩
        · exact .inr (.inr (extraDisplay c fresh))
      · exact .inr (.inl (List.mem_singleton.mp newest))
  unfold parse.views.bootstrap.Input.restore_bootstrap_copy at call
  by_cases distinct : nm ≠ display
  · have cmp : (nm != display) = true := by simpa using distinct
    simp only [cmp, ↓reduceIte] at call
    obtain ⟨old, found, call⟩ := bind_eq_ok call
    cases old with
    | none =>
      dsimp only at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases seen <;> simp only [↓reduceIte, lift, Std.bind_ok] at call
      all_goals
        obtain ⟨bucket, hp, call⟩ := bind_eq_ok call
        obtain ⟨_, wrote, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        first
        | exact afterPush (extra := []) found rfl (by simp) hp wrote
        | exact afterPush (extra := [display]) found rfl (by simp) hp wrote
    | some old =>
      dsimp only at call
      obtain ⟨seed, cloned, call⟩ := bind_eq_ok call
      obtain ⟨bucket, hp, call⟩ := bind_eq_ok call
      obtain ⟨_, wrote, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      have clone := vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) old
      have same := Result.ok_injective (clone.symm.trans cloned)
      refine afterPush (extra := []) found ?_ (by simp) hp wrote
      simp [← same]
  · have cmp : (nm != display) = false := by simp [not_not.mp distinct]
    simp only [cmp, Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨old, found, call⟩ := bind_eq_ok call
    cases old with
    | none =>
      cases Result.ok_injective call
      exact ⟨fun _ _ h => h, fun _ _ h => .inl h, id⟩
    | some old =>
      dsimp only at call
      obtain ⟨seed, cloned, call⟩ := bind_eq_ok call
      obtain ⟨b, _, call⟩ := bind_eq_ok call
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at call
        obtain ⟨bucket, hp, call⟩ := bind_eq_ok call
        obtain ⟨_, wrote, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have clone := vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) old
        have same := Result.ok_injective (clone.symm.trans cloned)
        refine afterPush (extra := []) found ?_ (by simp) hp wrote
        simp [← same]
      · simp only [↓reduceIte] at call
        cases Result.ok_injective call
        exact ⟨fun _ _ h => h, fun _ _ h => .inl h, id⟩

private structure BootstrapCopyInv (s : parse.Input) (rows : List BootRow) : Prop where
  total : ∀ h : U32, ∃ d, lookupModU32 s.views.copy_of h = .ok d
  route : ∀ h d : U32, lookupModU32 s.views.copy_of h = .ok (some d) →
    h ≠ d ∧ ∃ r ∈ rows, r.name = h.val ∧ r.display = d.val
  forced : ∀ r ∈ rows, ∀ h d : U32, r.name = h.val → r.display = d.val → h ≠ d →
    lookupModU32 s.views.copy_of h = .ok (some d) ∧ BootstrapBucketMember s d h
  bucket : ∀ d h, BootstrapBucketMember s d h →
    (∃ r ∈ rows, r.display = d.val) ∧ (h = d ∨ lookupModU32 s.views.copy_of h = .ok (some d))
  copiesUndo : s.views.copies.undo = none
  routesUndo : s.views.copy_of.undo = none

private theorem BootstrapCopyInv.congr {s out : parse.Input} {rows : List BootRow}
    (prior : BootstrapCopyInv s rows) (bucket : out.views.copies = s.views.copies)
    (routes : out.views.copy_of = s.views.copy_of) : BootstrapCopyInv out rows := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [routes] using prior.total
  · simpa only [routes] using prior.route
  · simpa only [BootstrapBucketMember, routes, bucket] using prior.forced
  · simpa only [BootstrapBucketMember, routes, bucket] using prior.bucket
  · simpa only [bucket] using prior.copiesUndo
  · simpa only [routes] using prior.routesUndo

private theorem BootstrapCopyInv.push {s out : parse.Input} {rows : List BootRow} {r : BootRow}
    {nm display : U32} {seen : Bool} (prior : BootstrapCopyInv s rows)
    (call : parse.views.bootstrap.Input.restore_bootstrap_copy s nm display seen = .ok out)
    (fresh : r.name ∉ rows.map BootRow.name) (atName : r.name = nm.val) (atDisplay : r.display = display.val) :
    BootstrapCopyInv out (r :: rows) := by
  have rule := restoreBootstrapCopyRoute call
  obtain ⟨bucketGrow, bucketRead, noUndo⟩ := restoreBootstrapCopyBucketFrame call
  have oldOther {p : BootRow} (hp : p ∈ rows) {h : U32} (hh : p.name = h.val) : h ≠ nm := by
    rintro rfl
    exact fresh (List.mem_map.mpr ⟨p, hp, hh.trans atName.symm⟩)
  refine ⟨?_, ?_, ?_, ?_, noUndo prior.copiesUndo, (restoreBootstrapCopyFields call).2 prior.routesUndo⟩
  · intro h
    rw [rule]
    split
    · exact ⟨_, rfl⟩
    · exact prior.total h
  · intro h d hd
    rw [rule] at hd
    split at hd
    · rename_i hnew
      cases hnew.2
      cases Option.some.inj (Result.ok_injective hd)
      exact ⟨hnew.1, r, List.mem_cons_self, atName, atDisplay⟩
    · obtain ⟨ne, p, mem, named, displayed⟩ := prior.route h d hd
      exact ⟨ne, p, List.mem_cons_of_mem _ mem, named, displayed⟩
  · intro p present h d named shown distinct
    rcases List.mem_cons.mp present with rfl | earlier
    · have hEq : h = nm := UScalar.eq_of_val_eq (named.symm.trans atName)
      have dEq : d = display := UScalar.eq_of_val_eq (shown.symm.trans atDisplay)
      subst h
      subst d
      exact ⟨by rw [rule, ite_eq_left ⟨distinct, rfl⟩], restoreBootstrapCopyBucket distinct call⟩
    · obtain ⟨oldRoute, oldBucket⟩ := prior.forced p earlier h d named shown distinct
      refine ⟨?_, bucketGrow _ _ oldBucket⟩
      rw [rule, ite_eq_right (fun test => oldOther earlier named test.2)]
      exact oldRoute
  · intro d h found
    rcases bucketRead d h found with earlier | ⟨displayEq, added⟩
    · obtain ⟨⟨p, mem, target⟩, same | routing⟩ := prior.bucket d h earlier
      · exact ⟨⟨p, List.mem_cons_of_mem _ mem, target⟩, .inl same⟩
      · obtain ⟨_, u, occurs, uh, _⟩ := prior.route _ _ routing
        refine ⟨⟨p, List.mem_cons_of_mem _ mem, target⟩, .inr ?_⟩
        rw [rule, ite_eq_right (fun test => oldOther occurs uh test.2)]
        exact routing
    · subst d
      refine ⟨⟨r, List.mem_cons_self, atDisplay⟩, ?_⟩
      rcases added with hn | hd
      · subst h
        by_cases eq : nm = display
        · exact .inl eq
        · exact .inr (by rw [rule, ite_eq_left ⟨eq, rfl⟩])
      · exact .inl hd

private theorem BootstrapCopyTrace.replay {s out : parse.Input} {now done : List BootRow}
    (trace : BootstrapCopyTrace now s out) (prior : BootstrapCopyInv s done)
    (fresh : ((now.reverse ++ done).map BootRow.name).Nodup) :
    BootstrapCopyInv out (now.reverse ++ done) := by
  induction trace generalizing done with
  | nil => exact prior
  | @push r rs s mid out nm disp seen atName atDisplay call rest ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at fresh ⊢
    have noRepeat : r.name ∉ done.map BootRow.name := by
      have nd : ((r :: done).map BootRow.name).Nodup := by
        exact List.Nodup.of_append_right (by simpa only [List.map_append] using fresh)
      exact (List.nodup_cons.mp nd).1
    exact ih (prior.push call noRepeat atName atDisplay) fresh

private theorem BootstrapCopyInv.committed {s : parse.Input} {rows : List BootRow} (replayed : BootstrapCopyInv s rows)
    (unique : (rows.map BootRow.name).Nodup) {r : BootRow} (mem : r ∈ rows)
    {h d : U32} (hname : r.name = h.val) (hdisp : r.display = d.val) :
    ∃ o, lookupModU32 s.views.copy_of h = .ok o ∧ o.getD h = d := by
  by_cases same : h = d
  · subst d
    obtain ⟨o, lookup⟩ := replayed.total h
    cases o with
    | none => exact ⟨none, lookup, rfl⟩
    | some dest =>
      obtain ⟨neq, other, otherMem, key, displayed⟩ := replayed.route h dest lookup
      have identical : r = other := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem otherMem
        have ii : i < (rows.map BootRow.name).length := by simpa using hi
        have jj : j < (rows.map BootRow.name).length := by simpa using hj
        have equal : (rows.map BootRow.name)[i] = (rows.map BootRow.name)[j] := by
          simpa only [List.getElem_map] using hname.trans key.symm
        have eq := List.nodup_iff_injective_get.mp unique (a₁ := ⟨i, ii⟩) (a₂ := ⟨j, jj⟩) equal
        cases congrArg Fin.val eq
        rfl
      subst other
      exact (neq (UScalar.eq_of_val_eq (hdisp.symm.trans displayed))).elim
  · exact ⟨some d, (replayed.forced r mem h d hname hdisp same).1, rfl⟩

private def BootstrapSourceRows (old : parse.Input) (idx : U32) (rows : List BootRow) : Prop :=
  ∃ (art : parse.artifact.Installed) (tbl : Slice U8) (names : List Nat)
    (levels : List (Nat × Nat)) (terms : List Nat),
    lookupArtifactMap old.views.artifacts idx = .ok (some art) ∧ art.rows.encoded_tables = .ok tbl ∧
      decodeArtifactTables (arenaLen old.env.names) (bytesOfU8List tbl.val) = some (names, levels, terms, rows)

private theorem BootstrapSourceRows.unique {old : parse.Input} {idx : U32} {first second : List BootRow}
    (one : BootstrapSourceRows old idx first) (two : BootstrapSourceRows old idx second) : first = second := by
  obtain ⟨a, ta, _, _, _, ra, tsa, pa⟩ := one
  obtain ⟨b, tb, _, _, _, rb, tsb, pb⟩ := two
  cases Option.some.inj (Result.ok_injective (ra.symm.trans rb))
  cases Result.ok_injective (tsa.symm.trans tsb)
  exact congrArg (·.2.2.2) (Option.some.inj (pa.symm.trans pb))

private theorem bootstrapSourceNamesUnique {old : parse.Input} {sections : Slice (U32 × BootstrapDigest)}
    (source : BootstrapViewsOK old sections) {idx jdx : U32} {rows₁ rows₂ : List BootRow}
    (idxMem : idx ∈ sections.val.map (·.1)) (jdxMem : jdx ∈ sections.val.map (·.1))
    (first : BootstrapSourceRows old idx rows₁) (second : BootstrapSourceRows old jdx rows₂)
    (i j : Nat) (hi : i < rows₁.length) (hj : j < rows₂.length)
    (names : (rows₁[i]'hi).name = (rows₂[j]'hj).name) : idx = jdx ∧ i = j := by
  obtain ⟨entry₁, mem₁, ep₁⟩ := List.mem_map.mp idxMem
  obtain ⟨entry₂, mem₂, ep₂⟩ := List.mem_map.mp jdxMem
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem mem₁
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem mem₂
  obtain ⟨p, tp, ns₁, ls₁, es₁, rp, etp, d₁⟩ := first
  obtain ⟨q, tq, ns₂, ls₂, es₂, rq, etq, d₂⟩ := second
  have ⟨ordinal, sameRow⟩ := source.ownersUnique a b ha hb p q tp tq ns₁ ns₂ ls₁ ls₂ es₁ es₂
    rows₁ rows₂ i j hi hj (by rw [ep₁]; exact rp) (by rw [ep₂]; exact rq) etp etq d₁ d₂ names
  subst b
  exact ⟨ep₁.symm.trans ep₂, sameRow⟩

private theorem bootstrapSourceNodup {old : parse.Input} {sections : Slice (U32 × BootstrapDigest)}
    (source : BootstrapViewsOK old sections) {idx : U32} {rows : List BootRow}
    (idxMem : idx ∈ sections.val.map Prod.fst) (read : BootstrapSourceRows old idx rows) :
    (rows.map BootRow.name).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j names
  have hi : i.val < rows.length := by simpa using i.isLt
  have hj : j.val < rows.length := by simpa using j.isLt
  have equal : (rows[i.val]'hi).name = (rows[j.val]'hj).name := by simpa only [List.get_eq_getElem, List.getElem_map] using names
  exact Fin.ext (bootstrapSourceNamesUnique source idxMem idxMem read read _ _ hi hj equal).2

private theorem BootstrapReplayedArtifact.sourceRows {image : flat.Image} {mapping : Slice U32} {old before after : parse.Input}
    {idx : U32} {hash tc : BootstrapDigest} {actual : parse.artifact.Installed}
    (seen : BootstrapReplayedArtifact image mapping old idx hash tc before after actual) :
    BootstrapSourceRows old idx seen.contents.2.2.2 :=
  ⟨seen.original, seen.tbl, seen.contents.1, seen.contents.2.1, seen.contents.2.2.1,
    seen.oldLookup, seen.oldTbl, seen.parsed⟩

private def BootstrapRowsAcross (old : parse.Input) (keys : List U32) (rows : List BootRow) : Prop :=
  ∀ r, r ∈ rows ↔ ∃ idx ∈ keys, ∃ group, BootstrapSourceRows old idx group ∧ r ∈ group

private theorem BootstrapRegistryReplay.copies {old input out : parse.Input} {image : flat.Image}
    {tc : BootstrapDigest} {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × BootstrapDigest)} {items : List (U32 × BootstrapDigest)}
    {keys : List U32} {rows : List BootRow}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections items input out)
    (source : BootstrapViewsOK old sections)
    (uniqueKeys : (items.map Prod.fst ++ keys).Nodup)
    (inside : items.map Prod.fst ++ keys ⊆ sections.val.map Prod.fst)
    (prior : BootstrapCopyInv input rows) (norepeat : (rows.map BootRow.name).Nodup)
    (across : BootstrapRowsAcross old keys rows) :
    ∃ all, BootstrapCopyInv out all ∧ (all.map BootRow.name).Nodup ∧
      BootstrapRowsAcross old ((items.map Prod.fst).reverse ++ keys) all := by
  induction replay generalizing keys rows with
  | done _ _ _ final _ =>
    have frame := finishBootstrapFrame final
    exact ⟨rows, prior.congr (by rw [frame]) (by rw [frame]), norepeat, across⟩
  | @next rest idx digest input afterRows out actual written replayed stored next ih =>
    let now := replayed.contents.2.2.2
    have readNow : BootstrapSourceRows old idx now := replayed.sourceRows
    have origin : idx ∈ sections.val.map Prod.fst := inside (List.mem_cons_self (a := idx))
    have localNd : (now.map BootRow.name).Nodup := bootstrapSourceNodup source origin readNow
    have fresh : ∀ key ∈ now.map BootRow.name, key ∉ rows.map BootRow.name := by
      intro key keyNow keyBefore
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp keyNow
      obtain ⟨p, hp, nameEq⟩ := List.mem_map.mp keyBefore
      obtain ⟨other, belongs, group, read, hgroup⟩ := (across p).mp hp
      have otherOrig : other ∈ sections.val.map Prod.fst := inside (List.mem_cons_of_mem _ (List.mem_append_right _ belongs))
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hgroup
      have eq := (bootstrapSourceNamesUnique source origin otherOrig readNow read _ _ hi hj nameEq.symm).1
      subst other
      exact (List.nodup_cons.mp uniqueKeys).1 (List.mem_append_right _ belongs)
    have nd : ((now.reverse ++ rows).map BootRow.name).Nodup := by
      rw [List.map_append, List.map_reverse, List.nodup_append]
      exact ⟨List.nodup_reverse.mpr localNd, norepeat, fun x mem y hy eq => fresh x (List.mem_reverse.mp mem) (eq.symm ▸ hy)⟩
    obtain ⟨named, nameRead, add, shape⟩ := restoreBootstrapRegistration replayed.register
    have ⟨_, _, _, _, rename⟩ := bootstrapNativeCalls nameRead
    have reg := bootstrapAddModuleFrame add
    have beginning : BootstrapCopyInv replayed.named rows := prior.congr
      ((congrArg (·.copies) reg).trans (congrArg (·.views.copies) rename))
      ((congrArg (·.copy_of) reg).trans (congrArg (·.views.copy_of) rename))
    have extended := replayed.copied.replay beginning nd
    have outInv : BootstrapCopyInv { afterRows with views := {afterRows.views with artifacts := written} } (now.reverse ++ rows) :=
      extended.congr rfl rfl
    have nextNd : (rest.map Prod.fst ++ idx :: keys).Nodup :=
      (List.perm_middle (a := idx) (l₁ := rest.map Prod.fst) (l₂ := keys)).nodup_iff.mpr uniqueKeys
    have nextInside : rest.map Prod.fst ++ idx :: keys ⊆ sections.val.map Prod.fst := by
      intro item mem
      apply inside
      exact (List.perm_middle (a := idx) (l₁ := rest.map Prod.fst) (l₂ := keys)).mem_iff.mp mem
    have nextAcross : BootstrapRowsAcross old (idx :: keys) (now.reverse ++ rows) := by
      intro r
      rw [List.mem_append, List.mem_reverse, across r]
      constructor
      · rintro (inNow | ⟨j, jmem, group, read, mem⟩)
        · exact ⟨idx, List.mem_cons_self, now, readNow, inNow⟩
        · exact ⟨j, List.mem_cons_of_mem _ jmem, group, read, mem⟩
      · rintro ⟨j, jmem, group, read, mem⟩
        rcases List.mem_cons.mp jmem with rfl | earlier
        · exact .inl ((read.unique readNow) ▸ mem)
        · exact .inr ⟨j, earlier, group, read, mem⟩
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih nextNd nextInside outInv nd nextAcross

private theorem bootstrapSourceDisplay {old : parse.Input} {k : Model.KM} {g : RepGhost} {idx : U32}
    {rows : List BootRow} {r : BootRow} (views : RepViews old k g.rows)
    (source : BootstrapSourceRows old idx rows) (here : r ∈ rows) :
    ∃ h d : U32, r.name = h.val ∧ r.display = d.val ∧ h.val < arenaLen old.env.names ∧
      (∃ value, lookupModU32 old.views.copy_of h = .ok value ∧ value.getD h = d) := by
  obtain ⟨inst, tbl, _, _, _, read, table, parsed⟩ := source
  obtain ⟨o, lookup, present, represents⟩ := views.artifactsMatch idx
  have actual := Result.ok_injective (lookup.symm.trans read)
  cases hart : k.artifactOf (UInt32.ofNat idx.val) with
  | none =>
    have impossible := present.mp (by rw [actual]; rfl)
    rw [hart] at impossible
    cases impossible
  | some art =>
    obtain ⟨_, _, _, _, _, ⟨count, _, countLen, _, back, _, _⟩, raw, _, _, _, declared, rawRead,
      decode, rowsLen, spell, _⟩ := represents inst art actual hart
    cases Result.ok_injective (rawRead.symm.trans table)
    change decodeArtifactTables (arenaLen old.env.names) (bytesOfU8List tbl.val) = _ at decode
    have same : declared = rows := congrArg (·.2.2.2) (Option.some.inj (decode.symm.trans parsed))
    subst declared
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem here
    let ri : Usize := UScalar.ofNatCore i (by have h := count.hBounds; omega)
    obtain ⟨h, d, saw, hn, hd, o', route, dst⟩ := spell i hi ri rfl
    obtain ⟨_, _, _, hb⟩ := back ri h saw
    exact ⟨h, d, hn.symm, hd.symm, hb, o', route, dst⟩

private theorem bootstrapNontrivialRoute {s : parse.Input} {h d : U32}
    (route : ∃ value, lookupModU32 s.views.copy_of h = .ok value ∧ value.getD h = d)
    (neq : h ≠ d) : lookupModU32 s.views.copy_of h = .ok (some d) := by
  obtain ⟨o, got, destination⟩ := route
  cases o with
  | none => exact (neq destination).elim
  | some v => cases destination; exact got

private theorem bootstrapAllRowsCover {old : parse.Input} {sections : Slice (U32 × BootstrapDigest)}
    {all : List BootRow} (writer : BootstrapViewsOK old sections)
    (rowSource : BootstrapRowsAcross old (sections.val.map Prod.fst) all) {h : U32} {d : env.Decl}
    (inEnv : lookupDeclInMap old.env.decls h = .ok (some d)) : ∃ r ∈ all, r.name = h.val := by
  obtain ⟨ord, bound, art, tbl, ns, ls, ts, rows, i, hi, artRead, rawRead, decoded, key⟩ := writer.ownersComplete h d inEnv
  refine ⟨rows[i], ?_, key⟩
  exact (rowSource _).mpr ⟨(sections.val[ord]'bound).1, List.mem_map_of_mem (List.getElem_mem bound),
    rows, ⟨art, tbl, ns, ls, ts, artRead, rawRead, decoded⟩, List.getElem_mem hi⟩

private theorem bootstrapDisplayReplay {old out : parse.Input} {k : Model.KM} {g : RepGhost}
    {keys : List U32} {all : List BootRow} (oldViews : RepViews old k g.rows)
    (routing : BootstrapCopyInv out all) (rowSource : BootstrapRowsAcross old keys all)
    (grow : ArenasExtend old out) (sameNames : arenaLen out.env.names = arenaLen old.env.names) :
    (∀ c disp, lookupModU32 out.views.copy_of c = .ok (some disp) →
      c.val < arenaLen out.env.names ∧ disp.val < arenaLen out.env.names ∧
      ∃ cn dn, DenotesName out c cn ∧ DenotesName out disp dn ∧ ViewNamePlacement dn cn) ∧
    (∀ disp cs, lookupCopiesMap out.views.copies disp = .ok (some cs) →
      ∀ c ∈ cs.val, c.val < arenaLen out.env.names ∧
        (c = disp ∨ lookupModU32 out.views.copy_of c = .ok (some disp))) := by
  have oldRoute : ∀ h d, lookupModU32 out.views.copy_of h = .ok (some d) →
      lookupModU32 old.views.copy_of h = .ok (some d) := by
    intro h d hd
    obtain ⟨neq, r, here, rowName, display⟩ := routing.route h d hd
    obtain ⟨idx, _, group, src, mem⟩ := (rowSource r).mp here
    obtain ⟨h', d', hn, hd', _, r⟩ := bootstrapSourceDisplay oldViews src mem
    have eh : h' = h := UScalar.eq_of_val_eq (hn.symm.trans rowName)
    have ed : d' = d := UScalar.eq_of_val_eq (hd'.symm.trans display)
    subst h'
    subst d'
    exact bootstrapNontrivialRoute r neq
  have first : ∀ c disp, lookupModU32 out.views.copy_of c = .ok (some disp) →
      c.val < arenaLen out.env.names ∧ disp.val < arenaLen out.env.names ∧
      ∃ cn dn, DenotesName out c cn ∧ DenotesName out disp dn ∧ ViewNamePlacement dn cn := by
    intro c disp route
    obtain ⟨hc, hd, cn, dn, denC, denD, pos⟩ := oldViews.displayRouting.1 c disp (oldRoute c disp route)
    exact ⟨sameNames.symm ▸ hc, sameNames.symm ▸ hd, cn, dn, denC.mono grow, denD.mono grow, pos⟩
  refine ⟨first, ?_⟩
  intro d cs got c here
  obtain ⟨⟨r, mem, named⟩, same | rd⟩ := routing.bucket d c ⟨cs, got, here⟩
  · subst c
    obtain ⟨idx, _, group, src, member⟩ := (rowSource r).mp mem
    obtain ⟨h', d', _, hd', hBound, route⟩ := bootstrapSourceDisplay oldViews src member
    have eq : d' = d := UScalar.eq_of_val_eq (hd'.symm.trans named)
    subst d'
    refine ⟨?_, .inl rfl⟩
    rw [sameNames]
    by_cases self : h' = d
    · exact self ▸ hBound
    · exact (oldViews.displayRouting.1 h' d (bootstrapNontrivialRoute route self)).2.1
  · exact ⟨(first c d rd).1, .inr rd⟩

private theorem bootstrapQuotientDisplay {old out : parse.Input} {k : Model.KM} {g : RepGhost}
    {keys : List U32} {all : List BootRow} (oldViews : RepViews old k g.rows)
    (routing : BootstrapCopyInv out all) (rowSource : BootstrapRowsAcross old keys all)
    (grow : ArenasExtend old out) (back : ArenasExtend out old)
    (covers : ∀ n d, g.rows n = some d → ∃ r ∈ all, r.name = n.val) :
    ∀ h raw r qk fam eqName, g.rows h = some raw → DenotesRow out raw r →
      r.kind = .quotient qk fam eqName → qk ≠ .type →
      DenotesName out h (Model.quotName qk) ∨ ∃ disp cs,
        DenotesName out disp (Model.quotName qk) ∧
          lookupCopiesMap out.views.copies disp = .ok (some cs) ∧ h ∈ cs.val := by
  intro h raw model qk fam eqName atRow denotes qkind other
  rcases oldViews.quotientDisplay h raw model qk fam eqName atRow (denotes.mono back) qkind other with
    observed | ⟨disp, cs, display, bucket, member⟩
  · exact .inl (observed.mono grow)
  · by_cases eq : h = disp
    · exact .inl (eq.symm ▸ display.mono grow)
    · have route := (oldViews.displayRouting.2.2.2 disp cs bucket h member).2.resolve_left eq
      obtain ⟨b, found, bh⟩ := covers h raw atRow
      obtain ⟨idx, _, group, src, rowMem⟩ := (rowSource b).mp found
      obtain ⟨h', d', atName, atDisplay, _, givesRoute⟩ := bootstrapSourceDisplay oldViews src rowMem
      have keyEq : h' = h := UScalar.eq_of_val_eq (atName.symm.trans bh)
      subst h'
      obtain ⟨value, read, endOfRoute⟩ := givesRoute
      have actualValue := Result.ok_injective (read.symm.trans route)
      rw [actualValue] at endOfRoute
      have dEq : d' = disp := endOfRoute.symm
      subst d'
      obtain ⟨outBucket, got, member⟩ := (routing.forced b found h disp bh atDisplay eq).2
      exact .inr ⟨disp, outBucket, display.mono grow, got, member⟩
private theorem bootstrapWritableShape {s : parse.Input} {sections : Slice (U32 × BootstrapDigest)}
    (call : parse.views.bootstrap.Input.bootstrap_layout_writable s sections = .ok true) :
    Layered.Session.mapLen s.views.modules = .ok sections.len ∧
      Layered.Session.mapLen s.views.artifacts = .ok sections.len ∧
      parse.views.Input.has_unowned_declarations s = .ok false := by
  unfold parse.views.bootstrap.Input.bootstrap_layout_writable at call
  have base : s.views.base = 0#usize := by
    by_contra no
    simp [no] at call
  simp only [base, ↓reduceIte] at call
  have current : core.option.Option.is_none s.views.current = true := by
    by_contra no
    simp only [no, ite_false, Result.ok.injEq, Bool.false_eq_true] at call
  simp only [current, ↓reduceIte] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨native, _⟩, _, call⟩ := bind_eq_ok call
  have named : native = true := by
    cases native with
    | true => rfl
    | false => simp at call
  simp only [named] at call
  obtain ⟨moduleLen, moduleCount, call⟩ := bind_eq_ok call
  have modules : moduleLen = sections.len := by
    by_contra no
    simp only [no, ite_false, Result.ok.injEq, Bool.false_eq_true] at call
  simp only [modules, ↓reduceIte] at call
  obtain ⟨artifactLen, artifactCount, call⟩ := bind_eq_ok call
  have artifacts : artifactLen = sections.len := by
    by_contra no
    simp only [no, ite_false, Result.ok.injEq, Bool.false_eq_true] at call
  simp only [artifacts, ↓reduceIte] at call
  obtain ⟨unowned, foundUnowned, call⟩ := bind_eq_ok call
  have allOwned : unowned = false := by
    cases unowned with
    | true => simp at call
    | false => rfl
  simp only [allOwned, Bool.false_eq_true, ↓reduceIte] at call
  exact ⟨moduleCount.trans (congrArg Result.ok modules), artifactCount.trans (congrArg Result.ok artifacts),
    allOwned ▸ foundUnowned⟩

private structure BootstrapInactive (s : parse.Input) : Prop where
  current : s.views.current = none
  direct : s.views.direct_imports.val = []
  blocks : s.views.installed_blocks.val = []
  masked : s.views.partial_definitions.val = []
  localEmpty : ∀ n : U32, lookupModU32 s.views.«local» n = .ok none
  mintedEmpty : ∀ n : U32, lookupModU32 s.views.minted n = .ok none

private theorem BootstrapInactive.kept {s out : parse.Input} (prior : BootstrapInactive s)
    (current : out.views.current = s.views.current) (direct : out.views.direct_imports = s.views.direct_imports)
    (blocks : out.views.installed_blocks = s.views.installed_blocks)
    (mask : out.views.partial_definitions = s.views.partial_definitions)
    (localEmpty : out.views.«local» = s.views.«local») (mintedEmpty : out.views.minted = s.views.minted) : BootstrapInactive out := by
  exact ⟨current.trans prior.current, direct ▸ prior.direct, blocks ▸ prior.blocks, mask ▸ prior.masked,
    by simpa only [localEmpty] using prior.localEmpty, by simpa only [mintedEmpty] using prior.mintedEmpty⟩

private theorem BootstrapRegistryReplay.inactive {old input out : parse.Input} {image : flat.Image}
    {tc : BootstrapDigest} {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × BootstrapDigest)} {items : List (U32 × BootstrapDigest)}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections items input out)
    (initial : BootstrapInactive input) : BootstrapInactive out := by
  induction replay with
  | done _ _ _ final _ =>
    have frame := finishBootstrapFrame final
    exact initial.kept (by rw [frame]) (by rw [frame]) (by rw [frame])
      (by rw [frame]) (by rw [frame]) (by rw [frame])
  | @next rest idx digest input afterRows out actual written replayed stored next ih =>
    obtain ⟨named, namedCall, added, shape⟩ := restoreBootstrapRegistration replayed.register
    have ⟨_, _, _, _, rename⟩ := bootstrapNativeCalls namedCall
    have frame := bootstrapAddModuleFrame added
    have copied := replayed.copied.fields
    apply ih
    exact initial.kept (by dsimp only; rw [copied, frame, rename]) (by dsimp only; rw [copied, frame, rename])
      (by dsimp only; rw [copied, frame, rename]) (by dsimp only; rw [copied, frame, rename])
      (by dsimp only; rw [copied, frame, rename]) (by dsimp only; rw [copied, frame, rename])

/-! ### Fresh registry and writer header agreement -/

private theorem bootstrapDefaultViews {threads : NonZeroUsize} {init : parse.Input}
    (made : parse.Input.new threads = .ok init) :
    parse.views.ModuleViews.Insts.CoreDefaultDefault.default = .ok init.views := by
  unfold parse.Input.new at made
  iterate 16 obtain ⟨_, _, made⟩ := bind_eq_ok made
  obtain ⟨views, hv, made⟩ := bind_eq_ok made
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  cases Result.ok_injective made
  exact hv

private theorem bootstrapStrMapEmpty {K V : Type} [DecidableEq K]
    (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (BH : core.hash.Hash Str) (BE : core.cmp.Eq Str) (BS : storage.StableHash Str)
    (borrow : core.borrow.Borrow K Str) (page : storage.PageRecord (K × V))
    (f : K → Str) (borrowOk : ∀ k, borrow.borrow k = .ok (f k)) (law : LawfulEq BE)
    {m : storage.Map K V} (empty : Layered.Session.MapEmpty m) (nameRaw : Str) :
    storage.Map.get H E S BH BE BS borrow page m nameRaw = .ok none := by
  unfold storage.Map.get
  rw [hashmap_get _ _ _ (B := borrow) (f := f) borrowOk _ law]
  simp [empty.1, empty.2, core.option.Option.is_none, KernelModel.FiniteMap.search]

private structure BootstrapSeedRegistry (k : Model.KM) (s : parse.Input) : Prop where
  registry : BootstrapRegistryView k s (List.nil : List U32)
  copies : BootstrapCopyInv s (List.nil : List BootRow)
  inactive : BootstrapInactive s
  blank : ∀ idx, lookupArtifactMap s.views.artifacts idx = .ok none
  artifactUndo : s.views.artifacts.undo = none

private theorem bootstrapSeedRegistry {k : Model.KM} {s : parse.Input}
    (fresh : parse.views.ModuleViews.Insts.CoreDefaultDefault.default = .ok s.views) :
    BootstrapSeedRegistry k s := by
  have mask := Layered.Session.views_default_partial fresh
  obtain ⟨current, localEmpty, mintedEmpty, copy, copyUndo, route, routeUndo, _⟩ := Layered.Session.views_default_idle fresh
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at fresh
  obtain ⟨modules, moduleMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨ordinals, ordinalsMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨names, namesMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨parents, parentsMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨closures, closuresMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨_, _, fresh⟩ := bind_eq_ok fresh
  obtain ⟨nativeNames, nativeMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨nativeKeys, nativeKeyMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨artifacts, artifactMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨identity, identityMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨direct, directMade, fresh⟩ := bind_eq_ok fresh
  obtain ⟨blocks, blocksMade, fresh⟩ := bind_eq_ok fresh
  iterate 8 obtain ⟨_, _, fresh⟩ := bind_eq_ok fresh
  have shape := (Result.ok_injective fresh).symm
  have initModule : ∀ idx : U32, lookupModU32 s.views.modules idx = .ok none := by
    intro idx
    rw [shape]
    exact (Layered.Session.mapEmpty_default moduleMade).1.get idx
  have absName : ∀ idx, parse.views.Input.native_module_name s idx = .ok none := by
    intro idx
    unfold parse.views.Input.native_module_name
    rw [shape]
    change (do let found ← Leap.EndStatement.lookupU32Key nativeNames idx; _) = _
    rw [(Layered.Session.mapEmpty_default nativeMade).1.get idx]
    simp [core.option.Option.map]
  have absIndex : ∀ raw, parse.views.Input.native_module_index s raw = .ok none := by
    intro raw
    unfold parse.views.Input.native_module_index
    rw [shape]
    rw [bootstrapStrMapEmpty _ _ _ _ _ _ _ _ alloc.sync.Arc.as_ref (fun _ => rfl) lawfulEq_str
      (Layered.Session.mapEmpty_default nativeKeyMade).1 raw]
    simp [core.option.Option.map, core.option.OptionShared0T.copied]
  have closureEmpty : s.views.closures.len.val = 0 := by
    rw [shape]
    unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at closuresMade
    cases Result.ok_injective closuresMade
    rfl
  have nmLen : s.views.names.len = s.views.closures.len := by
    apply UScalar.eq_of_val_eq
    rw [closureEmpty, shape]
    unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at namesMade
    cases Result.ok_injective namesMade
    rfl
  have parentLen : s.views.parents.len = s.views.closures.len := by
    apply UScalar.eq_of_val_eq
    rw [closureEmpty, shape]
    unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at parentsMade
    cases Result.ok_injective parentsMade
    rfl
  have idLen : s.views.identities.len = s.views.closures.len := by
    apply UScalar.eq_of_val_eq
    rw [closureEmpty, shape]
    unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at identityMade
    cases Result.ok_injective identityMade
    rfl
  have order : ClosureOrder s.views := ClosureOrder.empty (by rw [shape]; exact BaseLenWF.default closuresMade) closureEmpty
  have ordinals : ModuleOrdinals s.views := by
    have no (idx o : U32) (call : moduleMapGet s.views.modules idx = .ok (some o)) : False := by
      change lookupModU32 s.views.modules idx = _ at call
      rw [initModule] at call
      cases Result.ok_injective call
    exact ⟨fun i o call => (no i o call).elim, fun {a b o} call _ => (no a o call).elim⟩
  have observed : BootstrapClosureInv k s.views (List.nil : List U32) := by
    refine ⟨order, ordinals, fun idx => ⟨none, initModule idx, by simp⟩, ?_, ?_⟩
    · intro _ _ _ _ inEmpty
      cases inEmpty
    · intro idx _ _ _ found _
      rw [initModule] at found
      cases Result.ok_injective found
  have slots : BootstrapNameSlots k s.views := by
    refine ⟨nmLen, parentLen, idLen, by rw [shape]; exact BaseLenWF.default namesMade, ?_⟩
    intro idx _ _ found _
    rw [initModule] at found
    cases Result.ok_injective found
  have natives : BootstrapNativeInv k s (List.nil : List U32) := by
    exact ⟨fun idx => ⟨none, absName idx, by simp⟩, fun raw _ _ => ⟨none, absIndex raw, by simp⟩⟩
  have copyState : BootstrapCopyInv s (List.nil : List BootRow) := by
    refine ⟨fun h => ⟨none, route.get h⟩, ?_, by simp, ?_, copyUndo, routeUndo⟩
    · intro h d hd
      have empty := route.get h
      change lookupModU32 s.views.copy_of h = _ at empty
      rw [empty] at hd
      cases Result.ok_injective hd
    · rintro d h ⟨b, found, _⟩
      have empty := copy.get d
      change lookupCopiesMap s.views.copies d = _ at empty
      rw [empty] at found
      cases Result.ok_injective found
  have inactive : BootstrapInactive s := by
    refine ⟨current, ?_, ?_, mask, localEmpty.get, mintedEmpty.get⟩
    · rw [shape]
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at directMade
      cases Result.ok_injective directMade
      rfl
    · rw [shape]
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at blocksMade
      cases Result.ok_injective blocksMade
      rfl
  exact ⟨⟨observed, slots, natives, by rw [shape]; exact (Layered.Session.mapEmpty_default moduleMade).2,
    by rw [shape]; exact (Layered.Session.mapEmpty_default ordinalsMade).2⟩, copyState, inactive,
    fun idx => by rw [shape]; exact (Layered.Session.mapEmpty_default artifactMade).1.get idx,
    by rw [shape]; exact (Layered.Session.mapEmpty_default artifactMade).2⟩


private theorem loadedBootstrapHeaderCount {img : flat.Image} {s s' : parse.Input}
    {sections : Slice (U32 × BootstrapDigest)} {toolchain : BootstrapDigest}
    {boot : Slice U8}
    (bytes : flat.Image.bootstrap img = .ok boot)
    (call : parse.artifact.io.bootstrap.decode_bootstrap_registry s img sections toolchain = .ok (.Ok (), s')) :
    ((bytesOfU8List boot.val).drop bootMagic.length).take 32 = bytesOfU8List toolchain.val ∧
    Leap.EndStatement.ModuleWire.leValue (((bytesOfU8List boot.val).drop (bootMagic.length + 32)).take 4) =
      sections.val.length := by
  unfold parse.artifact.io.bootstrap.decode_bootstrap_registry at call
  rw [bytes, Std.bind_ok] at call
  peel call as ⟨reader, created⟩
  have start : reader.remaining = boot := by
    unfold parse.artifact.wire.Reader.new at created
    cases Result.ok_injective created
    rfl
  peel call as ⟨magicRead, gotMagic⟩
  obtain ⟨magicResult, afterMagic⟩ := magicRead
  cases magicResult with
  | Err err => cases Result.ok_injective call
  | Ok magic =>
    peel call as ⟨badMagic, badMagicRead⟩
    cases badMagic
    swap
    · simp only [↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    peel call as ⟨readDigest, gotTc⟩
    obtain ⟨tc, afterTc⟩ := readDigest
    cases tc with
    | Err err => cases Result.ok_injective call
    | Ok digest =>
      peel call as ⟨diff, checked⟩
      cases diff
      swap
      · simp only [↓reduceIte] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      have spec := ne_array_spec digest toolchain
      have hSpec :
          core.cmp.impls.PartialEqShared.ne
            (Kernel.Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)
            digest toolchain = .ok false := checked
      rw [hSpec, WP.spec_ok] at spec
      have equal : digest.val = toolchain.val := by simpa using spec.symm
      obtain ⟨_, _, remaining⟩ := ModuleCodec.bytes_split gotMagic
      obtain ⟨_, seen, afterDigest⟩ := ModuleCodec.bytes_split gotTc
      have hdrLen : (Slice.len parse.artifact.io.bootstrap.MAGIC).val = bootMagic.length := by
        unfold parse.artifact.io.bootstrap.MAGIC bootMagic
        rfl
      have seen' : (boot.val.drop bootMagic.length).take 32 = toolchain.val := by
        rw [← start, ← hdrLen, ← remaining]
        exact seen.symm.trans equal
      refine ⟨?_, ?_⟩
      · simpa only [bytesOfU8List, List.map_take, List.map_drop] using
          congrArg bytesOfU8List seen'
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      peel call as ⟨width, gotWidth⟩
      have positive : 0 < width.val := by
        unfold parse.artifact.io.bootstrap.IDENTITY_WIDTH at gotWidth
        obtain ⟨sum, hsum, gotWidth⟩ := bind_eq_ok gotWidth
        obtain ⟨n, spec, value⟩ := spec_eq_ok (UScalar.add_spec
          (x := 4#usize) (y := 32#usize) (by scalar_tac))
        cases Result.ok_injective (spec.symm.trans hsum)
        obtain ⟨n', spec', value'⟩ := spec_eq_ok (UScalar.add_spec
          (x := sum) (y := 1#usize) (by scalar_tac))
        have eq := Result.ok_injective (spec'.symm.trans gotWidth)
        rw [← eq]
        have positive' : 0 < n'.val := by
          rw [value']
          change 0 < sum.val + 1
          omega
        exact positive'
      peel call as ⟨countRead, gotCount⟩
      obtain ⟨r, afterCount⟩ := countRead
      cases r with
      | Err err => cases Result.ok_injective call
      | Ok count =>
        have countEq : count = Slice.len sections := by
          by_contra diff
          have unequal : count.val ≠ sections.val.length := fun eq =>
            diff (UScalar.eq_of_val_eq eq)
          simp [diff, unequal] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
        have counts := ModuleCodec.reader_count_fields positive gotCount
        unfold Leap.EndStatement.ModuleWire.reads Leap.EndStatement.ModuleWire.readCount
          Leap.EndStatement.ModuleWire.readU32 at counts
        simp only [Option.bind_eq_bind, Leap.EndStatement.ModuleWire.takeBytes] at counts
        split at counts
        · rename_i fits
          simp only [Option.bind_some, Option.pure_def] at counts
          have read : Leap.EndStatement.ModuleWire.leValue ((ModuleCodec.remainingBytes afterTc).take 4) =
              count.val := by
            by_cases allowed :
                Leap.EndStatement.ModuleWire.leValue ((ModuleCodec.remainingBytes afterTc).take 4) ≤
                  ((ModuleCodec.remainingBytes afterTc).length - 4) / width.val
            · simp [guard, positive, allowed] at counts
              exact counts.1
            · simp [guard, positive, allowed] at counts
          have same : ModuleCodec.remainingBytes afterTc = (bytesOfU8List boot.val).drop (bootMagic.length + 32) := by
            unfold ModuleCodec.remainingBytes
            rw [afterDigest, remaining, start, hdrLen, List.drop_drop]
            simp [bytesOfU8List, List.map_drop, Nat.add_comm]
          simpa only [same, countEq, Slice.len_val] using read
        · simp at counts

private theorem loadedSectionCountMatches {img : flat.Image} {s₀ s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {secsW secsL : Slice (U32 × BootstrapDigest)} {tcW tcL : BootstrapDigest}
    {reg : alloc.vec.Vec U8}
    (hkey : SortUnstableByKeyLaw)
    (hrep : RepM s₀ k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (enc : parse.artifact.io.bootstrap.encode_bootstrap_registry s₀ secsW tcW = .ok (.Ok reg))
    (image : ImageEncodesInput img s₀ (bytesOfU8List reg.val))
    (dec : parse.artifact.io.bootstrap.decode_bootstrap_registry s img secsL tcL = .ok (.Ok (), s')) :
    secsL.val.length = secsW.val.length := by
  obtain ⟨bs, bootRead, wire⟩ := image.bootstrapEq
  have loader := (loadedBootstrapHeaderCount bootRead dec).2
  have views := repM_bootstrap_views hrep hinv hq enc
  obtain ⟨ids, owners, modules, layout, lengths, _, _, _, _, fits, _⟩ :=
    encodeBootstrapLayoutSpec s₀ secsW tcW reg hkey views enc
  let pre := bootMagic ++ bytesOfU8List tcW.val
  have preLen : pre.length = bootMagic.length + 32 := by simp [pre, bytesOfU8List, tcW.property]
  change bytesOfU8List reg.val = bootLayout (bytesOfU8List tcW.val) ids
    (owners.map fun (t : Nat × Nat × Nat) => (t.2.1, t.2.2)) modules at layout
  rw [wire, layout] at loader
  have writer :
      List.take 4 (List.drop (bootMagic.length + 32)
        (bootLayout (bytesOfU8List tcW.val) ids (owners.map fun (t : Nat × Nat × Nat) => (t.2.1, t.2.2)) modules)) =
      le32 ids.length := by
    unfold bootLayout bootHeader
    rw [← preLen]
    simp only [List.append_assoc]
    have splitPrefix : ∀ l : List UInt8, bootMagic ++ (bytesOfU8List tcW.val ++ l) = pre ++ l :=
      fun l => (List.append_assoc _ _ l).symm
    rw [splitPrefix, List.drop_left]
    exact List.take_left' (le32_length ids.length)
  rw [writer] at loader
  have endian (words : List UInt8) :
      Leap.EndStatement.ModuleWire.leValue words = Leap.Image.u32LE words := by
    induction words with
    | nil => rfl
    | cons h t ih =>
      change h.toNat + 256 * Leap.EndStatement.ModuleWire.leValue t =
        h.toNat + 256 * Leap.Image.u32LE t
      rw [ih]
  rw [endian, u32LE_le32 fits, lengths] at loader
  exact loader.symm

private theorem readBootstrapIdentities_enc (ids : List BootIdentity)
    (bounds : ∀ i ∈ ids, i.digest.length = 32 ∧ i.provenance ≤ 2 ∧ i.module < 2 ^ 32) :
    readBootstrapIdentities ids.length (ids.flatMap encIdentity) = some (ids, []) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨len, prov, mod⟩ := bounds i (by simp)
    have tail := ih (fun i hi => bounds i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons, List.length_cons, readBootstrapIdentities]
    rw [cursor_bind_some (readIdentity_enc mod len prov _), cursor_bind_some tail]
    rfl

private theorem loadedBootstrapHeader {img : flat.Image} {s s' : parse.Input}
    {sections : Slice (U32 × BootstrapDigest)} {toolchain : BootstrapDigest}
    {boot : Slice U8}
    (bytes : flat.Image.bootstrap img = .ok boot)
    (call : parse.artifact.io.bootstrap.decode_bootstrap_registry s img sections toolchain = .ok (.Ok (), s')) :
    ((bytesOfU8List boot.val).drop bootMagic.length).take 32 = bytesOfU8List toolchain.val := by
  unfold parse.artifact.io.bootstrap.decode_bootstrap_registry at call
  rw [bytes, Std.bind_ok] at call
  peel call as ⟨reader, created⟩
  have start : reader.remaining = boot := by
    unfold parse.artifact.wire.Reader.new at created
    cases Result.ok_injective created
    rfl
  peel call as ⟨magicRead, gotMagic⟩
  obtain ⟨magicResult, afterMagic⟩ := magicRead
  cases magicResult with
  | Err err => cases Result.ok_injective call
  | Ok magic =>
    peel call as ⟨badMagic, badMagicRead⟩
    cases badMagic
    swap
    · simp only [↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    peel call as ⟨readDigest, gotTc⟩
    obtain ⟨tc, afterTc⟩ := readDigest
    cases tc with
    | Err err => cases Result.ok_injective call
    | Ok digest =>
      peel call as ⟨diff, checked⟩
      cases diff
      swap
      · simp only [↓reduceIte] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      have spec := ne_array_spec digest toolchain
      have hSpec :
          core.cmp.impls.PartialEqShared.ne
            (Kernel.Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)
            digest toolchain = .ok false := checked
      rw [hSpec, WP.spec_ok] at spec
      have equal : digest.val = toolchain.val := by simpa using spec.symm
      obtain ⟨_, _, remaining⟩ := ModuleCodec.bytes_split gotMagic
      obtain ⟨_, seen, _⟩ := ModuleCodec.bytes_split gotTc
      have hdrLen : (Slice.len parse.artifact.io.bootstrap.MAGIC).val = bootMagic.length := by
        unfold parse.artifact.io.bootstrap.MAGIC bootMagic
        rfl
      have seen' : (boot.val.drop bootMagic.length).take 32 = toolchain.val := by
        rw [← start, ← hdrLen, ← remaining]
        exact seen.symm.trans equal
      simpa only [bytesOfU8List, List.map_take, List.map_drop] using
        congrArg bytesOfU8List seen'

private theorem loadedToolchainMatches {img : flat.Image} {s₀ s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {secsW secsL : Slice (U32 × BootstrapDigest)} {tcW tcL : BootstrapDigest}
    {reg : alloc.vec.Vec U8}
    (hkey : SortUnstableByKeyLaw)
    (hrep : RepM s₀ k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (enc : parse.artifact.io.bootstrap.encode_bootstrap_registry s₀ secsW tcW = .ok (.Ok reg))
    (image : ImageEncodesInput img s₀ (bytesOfU8List reg.val))
    (dec : parse.artifact.io.bootstrap.decode_bootstrap_registry s img secsL tcL = .ok (.Ok (), s')) :
    digestOfArray tcL = digestOfArray tcW := by
  obtain ⟨bs, bootRead, wire⟩ := image.bootstrapEq
  have loader := loadedBootstrapHeader bootRead dec
  have views := repM_bootstrap_views hrep hinv hq enc
  obtain ⟨ids, owners, modules, layout, _⟩ :=
    encodeBootstrapLayoutSpec s₀ secsW tcW reg hkey views enc
  have tcLen : (bytesOfU8List tcW.val).length = 32 := by simp [bytesOfU8List, tcW.property]
  change bytesOfU8List reg.val = _ at layout
  rw [wire, layout] at loader
  have writer :
      List.take 32 (List.drop bootMagic.length
        (bootLayout (bytesOfU8List tcW.val) ids (owners.map fun (t : Nat × Nat × Nat) => (t.2.1, t.2.2)) modules)) =
      bytesOfU8List tcW.val := by
    unfold bootLayout bootHeader
    simp only [List.append_assoc]
    rw [List.drop_left]
    exact List.take_left' tcLen
  refine Vector.toArray_inj.mp ?_
  exact congrArg List.toArray (loader.symm.trans writer)

private theorem bootstrapSectionIdentityInjective : Function.Injective sectionIdentity := by
  intro a b same
  obtain ⟨index, bytes⟩ := Prod.mk.inj same
  refine Prod.ext (UScalar.eq_of_val_eq index) ?_
  apply Std.Array.ext
  have sameValues : Function.Injective (fun w : U8 => UInt8.ofNat w.val) := by
    intro a b eq
    have aWide : a.val < 2 ^ 8 := a.bv.isLt
    have bWide : b.val < 2 ^ 8 := b.bv.isLt
    exact UScalar.eq_of_val_eq (by
      simpa only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt aWide, Nat.mod_eq_of_lt bWide] using congrArg UInt8.toNat eq)
  exact (List.map_inj_right (fun _ _ h => sameValues h)).mp bytes

set_option maxHeartbeats 3000000 in
private theorem bootstrapReplayOfWriter (w64 : System.Platform.numBits = 64)
    {img : flat.Image} {s₀ s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {secsW secsL : Slice (U32 × BootstrapDigest)} {tcW tcL : BootstrapDigest}
    {reg : alloc.vec.Vec U8}
    (hkey : SortUnstableByKeyLaw)
    (hrep : RepM s₀ k g ctr) (hinv : Model.KM.Inv k) (hq : k.Quiescent)
    (enc : parse.artifact.io.bootstrap.encode_bootstrap_registry s₀ secsW tcW = .ok (.Ok reg))
    (image : ImageEncodesInput img s₀ (bytesOfU8List reg.val))
    (dec : parse.artifact.io.bootstrap.decode_bootstrap_registry s img secsL tcL = .ok (.Ok (), s')) :
    secsL = secsW ∧ digestOfArray tcL = digestOfArray tcW ∧ BootstrapCoreKept s s' ∧
      ∃ (owners : Slice U32) (rg : core.ops.range.Range Usize) (count : Usize),
        BootstrapRegistryReplay s₀ img tcL owners rg count secsL secsL.val s s' ∧
        ∃ (boot rawOwners : Slice U8), flat.Image.bootstrap img = .ok boot ∧
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) boot rg = .ok rawOwners ∧
          bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
            (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) rawOwners = .ok owners ∧
          rawOwners.val.length = count.val * 8 := by
  obtain ⟨boot, bootRead, wire⟩ := image.bootstrapEq
  have sectionsCount := loadedSectionCountMatches hkey hrep hinv hq enc image dec
  have views := repM_bootstrap_views hrep hinv hq enc
  obtain ⟨ids, triples, modules, layout, idLength, moduleLen, _, _, _, fits, ownerFits, _, atIndex⟩ :=
    encodeBootstrapLayoutSpec s₀ secsW tcW reg hkey views enc
  have count : secsL.val.length = ids.length := sectionsCount.trans idLength.symm
  have fields (i : Nat) (hi : i < ids.length) :
      ∃ (hw : i < secsW.val.length) (art : parse.artifact.Installed),
        (ids[i]'hi) = ⟨(secsW.val[i]'hw).1.val, bytesOfU8List (secsW.val[i]'hw).2.val,
          provenanceByte art.provenance⟩ := by
    have hw : i < secsW.val.length := by rwa [idLength] at hi
    obtain ⟨art, _, _, _, _, _, id, _, _, _⟩ := atIndex i hw
    exact ⟨hw, art, Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans id)⟩
  have idsBounds : ∀ i ∈ ids, i.digest.length = 32 ∧ i.provenance ≤ 2 ∧ i.module < 2 ^ 32 := by
    intro id mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨hw, art, fields⟩ := fields i hi
    rw [fields]
    exact ⟨by simp [bytesOfU8List, (secsW.val[i]'hw).2.property],
      by change provenanceByte art.provenance ≤ 2; cases art.provenance <;> decide, (secsW.val[i]'hw).1.hBounds⟩
  let first := bootMagic ++ bytesOfU8List tcW.val ++ le32 ids.length
  let bootHeaderBytes := first ++ ids.flatMap encIdentity
  let pairs := triples.map fun (p : Nat × Nat × Nat) => (p.2.1, p.2.2)
  have firstLen : first.length = bootMagic.length + 32 + 4 := by
    simp [first, bytesOfU8List, tcW.property, le32_length]
  have idsLen := flatMap_encIdentity_length (fun i hi => (idsBounds i hi).1)
  have prefixLen : bootHeaderBytes.length = bootMagic.length + 32 + 4 + secsL.val.length * 37 := by
    rw [List.length_append, firstLen, idsLen, count, Nat.mul_comm ids.length]
  have format : bytesOfU8List boot.val = bootHeaderBytes ++ List.replicate ((4 - bootHeaderBytes.length % 4) % 4) 0 ++
      encOwners pairs ++ modules.flatten := by
    rw [wire]
    exact layout
  have pairBound : pairs.length < 2 ^ 32 := by simpa only [pairs, List.length_map] using ownerFits
  obtain ⟨loaderIds, rest, idsRead, idsAgree, owners, rg, ownerCount, reader, trace,
    rawOwners, ownerLen, rawBytes, modulesRead, modulesFits, ownerSlice, ownerCast⟩ :=
    loadedIdentitiesAndPayload w64 bootRead (count ▸ fits) format prefixLen pairBound dec
  have idBytes : (((bytesOfU8List boot.val).drop (bootMagic.length + 32 + 4)).take (secsL.val.length * 37)) =
      ids.flatMap encIdentity := by
    rw [format, ← firstLen, count]
    simp only [bootHeaderBytes, List.append_assoc]
    rw [List.drop_left]
    exact List.take_left' (by rw [idsLen, Nat.mul_comm])
  rw [idBytes, count, readBootstrapIdentities_enc ids idsBounds] at idsRead
  cases Option.some.inj idsRead
  have tagIdx : ids.map bootIdentityBytes = secsW.val.map sectionIdentity := by
    apply List.ext_getElem
    · simpa only [List.length_map] using idLength
    · intro i hi hw
      simp only [List.getElem_map]
      obtain ⟨h, art, id⟩ := fields i (by simpa only [List.length_map] using hi)
      rw [id]
      rfl
  have sameSections : secsL = secsW := by
    apply Slice.ext
    exact (List.map_inj_right (fun _ _ h => bootstrapSectionIdentityInjective h)).mp (idsAgree.symm.trans tagIdx)
  have sameToolchain := loadedToolchainMatches hkey hrep hinv hq enc image dec
  have anchor (data : Slice U8) (loaded : flat.Image.bootstrap img = .ok data) :
      ModuleCodec.remainingBytes reader = (bytesOfU8List data.val).drop (data.val.length - reader.remaining.val.length) := by
    cases Result.ok_injective (loaded.symm.trans bootRead)
    have wireLen := congrArg List.length format
    have length := congrArg List.length modulesRead
    simp only [bytesOfU8List, List.length_map, List.length_append, remainingLength] at wireLen length
    have pos : boot.val.length - reader.remaining.val.length =
        ((bootHeaderBytes ++ List.replicate ((4 - bootHeaderBytes.length % 4) % 4) 0) ++ encOwners pairs).length := by
      simp only [List.length_append]
      omega
    rw [pos, modulesRead, format, List.drop_left]
  have bound (n : Usize) (seen : flat.Image.records img flat.NAMES = .ok n) : n.val = arenaLen s₀.env.names := by
    obtain ⟨all, _, d, _, loaded, _, _, _, _, sectionAgree⟩ := image.certified
    obtain ⟨mapped, _, observed, good, eq⟩ := loaded
    have nameCount := records_spec mapped all observed good eq flat.NAMES (by simp [flat.NAMES]) (by simp [flat.NAMES, sectionCount])
    rw [seen, WP.spec_ok] at nameCount
    rwa [show flat.NAMES.val = NAMES from by simp [flat.NAMES, NAMES], sectionAgree.countNames] at nameCount
  have sameModules : modules.length = secsL.val.length := moduleLen.trans sectionsCount.symm
  have replay : BootstrapRegistryReplay s₀ img tcL owners rg ownerCount secsL secsL.val s s' := by
    apply bootstrapReplayOfTrace trace sameModules _ anchor modulesRead bound
    intro i idx hash code item atSection tag atItem
    rw [sameSections] at atSection
    have inside := (List.getElem?_eq_some_iff.mp atSection).1
    have atKey := (List.getElem?_eq_some_iff.mp atSection).2
    obtain ⟨inst, text, tbl, read, rawText, oldTbl, atId, atModule, textBound, importsBound⟩ := atIndex i inside
    obtain ⟨inst', _, tbl', ns, ls, ts, rs, read', _, oldTbl', decode, _⟩ := views.modulesOK i inside
    cases Option.some.inj (Result.ok_injective (read'.symm.trans read))
    cases Result.ok_injective (oldTbl'.symm.trans oldTbl)
    have tagEq : provenanceByte inst.provenance = code := by
      rw [List.getElem?_map, atId] at tag
      exact Option.some.inj tag
    have wireEq : item = encModule text.toUTF8.toList (inst.direct.val.map (·.val)) (bytesOfU8List tbl.val) :=
      Option.some.inj (atItem.symm.trans atModule)
    exact ⟨⟨inst, text, tbl, (ns, ls, ts, rs), by change lookupArtifactInMap s₀.views.artifacts _ = _; simpa only [atKey] using read,
      by simpa only [displayView, strToUTF8?, List.map_toArray] using rawText, oldTbl, decode, tagEq, wireEq, textBound, importsBound⟩⟩
  refine ⟨sameSections, sameToolchain, trace.core, owners, rg, ownerCount, replay,
    boot, rawOwners, bootRead, ownerSlice, ownerCast, ?_⟩
  have length := congrArg List.length rawBytes
  rw [flatMap_pair_length, ← ownerLen] at length
  simpa only [bytesOfU8List, List.length_map, Nat.mul_comm 8] using length


/-! ### Mapped ownership -/

private theorem mappedOwnerGetReturns {di : storage.packed.DenseIndex} {data : flat.Data}
    {rg : core.ops.range.Range Usize} {count : Usize} {indices words : Slice U32}
    {bytes part : Slice U8}
    (index : storage.packed.DenseIndex.as_slice di = .ok indices)
    (read : flat.Data.bytes data = .ok bytes)
    (copied : core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize rg = .ok rg)
    (sliced : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes rg = .ok part)
    (castWords : bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) part = .ok words)
    (key : U32) :
    ∃ out, storage.packed.MappedOwnerBase.get ⟨di, data, rg, count⟩ key = .ok out := by
  unfold storage.packed.MappedOwnerBase.get
  simp only [index, lift, Std.bind_ok, core.slice.Slice.get, core.slice.index.Usize.get]
  split
  · split
    · exact ⟨none, rfl⟩
    · split
      · exact ⟨none, rfl⟩
      · rw [read, Std.bind_ok, copied, Std.bind_ok, sliced, Std.bind_ok, castWords, Std.bind_ok]
        split
        · split
          · split
            · split <;> exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  · exact ⟨none, rfl⟩

private theorem loadedOwnerFromMapped {di : storage.packed.DenseIndex} {data : flat.Data}
    {rg : core.ops.range.Range Usize} {count : Usize} {indices : Slice U32}
    {out : storage.packed.OwnerMap}
    (index : storage.packed.DenseIndex.as_slice di = .ok indices)
    (call : storage.packed.OwnerMap.from_mapped di data rg count = .ok out) :
    OwnerMapOK out ∧ out.undo = none := by
  have cloned : core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize rg = .ok rg := by
    cases rg
    simp [core.ops.range.Range.Insts.CoreCloneClone.clone, core.clone.CloneUsize, Std.bind_ok]
  unfold storage.packed.OwnerMap.from_mapped at call
  simp only [cloned, lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault] at call
  unwind call
  have shape := (Result.ok_injective call).symm
  have clear := congrArg storage.packed.OwnerMap.undo shape
  have hasBase := congrArg storage.packed.OwnerMap.base shape
  have empty := congrArg (fun m : storage.packed.OwnerMap => m.local.contents.entries) shape
  refine ⟨?_, clear⟩
  intro key
  obtain ⟨v, atKey⟩ := mappedOwnerGetReturns (count := count) index (by assumption) cloned
    (by assumption) (by assumption) key
  have looked : storage.packed.OwnerMap.lookup_entry out key = .ok v := by
    change out.base = some ⟨di, data, rg, count⟩ at hasBase
    change out.local.contents.entries = [] at empty
    simp only [storage.packed.OwnerMap.lookup_entry, std.collections.hash.map.HashMap.get,
      core.option.Option.as_ref, hasBase, empty, KernelModel.FiniteMap.search, Option.map_none,
      Std.bind_ok, lift, alloc.sync.Arc.deref]
    exact atKey
  constructor
  · unfold storage.packed.OwnerMap.owner
    rw [looked, Std.bind_ok]
    cases v with
    | none => exact ⟨none, rfl⟩
    | some value =>
      obtain ⟨ord, row⟩ := value
      exact ⟨some ord, by
        simp [core.option.Option.map,
          storage.packed.OwnerMap.owner.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32U32,
          storage.packed.OwnerMap.owner.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32U32.call_once]⟩
  · unfold storage.packed.OwnerMap.declaration_row
    rw [looked, Std.bind_ok]
    cases v with
    | none => exact ⟨none, rfl⟩
    | some value =>
      obtain ⟨ord, row⟩ := value
      exact ⟨if (row != storage.packed.NO_DECLARATION_ROW) = true then some (ord, row) else none, by
        simp [core.option.Option.and_then,
          storage.packed.OwnerMap.declaration_row.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32OptionPairU32U32,
          storage.packed.OwnerMap.declaration_row.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32OptionPairU32U32.call_once,
          core.bool.Bool.then_some]⟩

private theorem mappedOwnerGetAt {di : storage.packed.DenseIndex} {data : flat.Data}
    {rg : core.ops.range.Range Usize} {count : Usize} {indices words : Slice U32}
    {bytes part : Slice U8}
    (index : storage.packed.DenseIndex.as_slice di = .ok indices)
    (read : flat.Data.bytes data = .ok bytes)
    (copied : core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize rg = .ok rg)
    (sliced : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes rg = .ok part)
    (castWords : bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) part = .ok words)
    {key slot ord row : U32} {record : Nat}
    (atIndex : indices.val[key.val]? = some slot)
    (nonzero : slot.val = record + 1) (inside : record < count.val)
    (atOwner : words.val[record * 2]? = some ord)
    (atRow : words.val[record * 2 + 1]? = some row) :
    storage.packed.MappedOwnerBase.get ⟨di, data, rg, count⟩ key = .ok (some (ord, row)) := by
  unfold storage.packed.MappedOwnerBase.get
  simp only [index, lift, Std.bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq, atIndex]
  have nez : slot ≠ 0#u32 := by
    intro eq
    have := congrArg UScalar.val eq
    change slot.val = 0 at this
    omega
  rw [ite_eq_right nez]
  let recIdx := UScalar.cast .Usize (slot.wrapping_sub 1#u32)
  have recordVal : recIdx.val = record := by
    change (UScalar.cast .Usize (slot.wrapping_sub 1#u32)).val = _
    rw [U32.cast_Usize_val_eq]
    change (UScalar.wrapping_sub slot 1#u32).val = _
    have fit : (1#u32 : U32).val ≤ slot.val := by change 1 ≤ slot.val; omega
    rw [uscalar_wrapping_sub_val _ _ fit, nonzero]
    rfl
  change (if recIdx ≥ count then _ else _) = _
  rw [ite_eq_right (show ¬ recIdx ≥ count from by change ¬ recIdx.val ≥ count.val; omega)]
  rw [read, Std.bind_ok, copied, Std.bind_ok, sliced, Std.bind_ok, castWords, Std.bind_ok]
  try simp only [lift, Std.bind_ok, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  have within := (List.getElem?_eq_some_iff.mp atRow).1
  have maxBound := Slice.length_ineq words
  have scale := Usize.checked_mul_bv_spec recIdx 2#usize
  cases stepped : Usize.checked_mul recIdx 2#usize with
  | none =>
    rw [stepped] at scale
    change recIdx.val * 2 > Usize.max at scale
    omega
  | some off =>
    rw [stepped] at scale
    obtain ⟨_, value, _⟩ := scale
    have offset : off.val = record * 2 := by rw [recordVal] at value; exact value
    simp only [offset, atOwner, Std.bind_ok]
    have plus := Usize.checked_add_bv_spec off 1#usize
    cases bumped : Usize.checked_add off 1#usize with
    | none =>
      rw [bumped] at plus
      change off.val + 1 > Usize.max at plus
      omega
    | some next =>
      rw [bumped] at plus
      obtain ⟨_, value, _⟩ := plus
      have nextVal : next.val = record * 2 + 1 := by rw [offset] at value; exact value
      simp only [nextVal, atRow, Std.bind_ok]


private theorem bootstrapOwnerAtRead (w64 : System.Platform.numBits = 64)
    {di : storage.packed.DenseIndex} {data : flat.Data} {rg : core.ops.range.Range Usize} {count : Usize}
    {indices words : Slice U32} {bytes part : Slice U8}
    (index : storage.packed.DenseIndex.as_slice di = .ok indices)
    (read : flat.Data.bytes data = .ok bytes)
    (copied : core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize rg = .ok rg)
    (sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes rg = .ok part)
    (castWords : bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) part = .ok words)
    (wordLength : words.val.length = count.val * 2)
    {ord key : U32} {row : Usize}
    (checks : BootstrapRowOwner indices words ord row key) :
    ∃ member : U32, member.val = row.val ∧
      storage.packed.MappedOwnerBase.get ⟨di, data, rg, count⟩ key = .ok (some (ord, member)) := by
  obtain ⟨record, slot, member, getDecl, selected, castMember, getOrdinal, getMember⟩ := checks
  have sub := U32.checked_sub_bv_spec slot 1#u32
  rw [selected] at sub
  have recordVal : slot.val = record.val + 1 := by
    change slot.val ≥ 1 ∧ record.val = slot.val - 1 ∧ _ at sub
    omega
  have indexWord := Leap.Refinement.Models.slice_index_val getDecl
  obtain ⟨keyBound, keyRead⟩ := indexWord
  have atKey : indices.val[key.val]? = some slot := by
    have prev : indices.val[(UScalar.cast .Usize key).val]? = some slot := by
      rw [List.getElem?_eq_getElem keyBound, ← keyRead]
    rwa [U32.cast_Usize_val_eq] at prev
  let word := (UScalar.cast .Usize record).wrapping_mul 2#usize
  have wideBound : 2 ^ 64 = UScalar.size .Usize := by rw [UScalar.size_def, UScalarTy.Usize_numBits_eq, w64]
  have w32 := record.hBounds
  change record.val < 2 ^ 32 at w32
  have wordVal : word.val = record.val * 2 := by
    change (Usize.wrapping_mul (UScalar.cast .Usize record) 2#usize).val = _
    rw [Usize.wrapping_mul_val_eq, U32.cast_Usize_val_eq, ← wideBound]
    change (record.val * 2) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have nextVal : (word.wrapping_add 1#usize).val = record.val * 2 + 1 := by
    change (Usize.wrapping_add word 1#usize).val = _
    rw [Usize.wrapping_add_val_eq, wordVal, ← wideBound]
    change (record.val * 2 + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i0, atOrd⟩ := Leap.Refinement.Models.slice_index_val getOrdinal
  obtain ⟨i1, atRow⟩ := Leap.Refinement.Models.slice_index_val getMember
  change word.val < words.val.length at i0
  change (word.wrapping_add 1#usize).val < words.val.length at i1
  rw [wordVal, wordLength] at i0
  have recordBound : record.val < count.val := by omega
  have wOrd : words.val[record.val * 2]? = some ord := by
    change ord = words.val[word.val]'(by rw [wordVal, wordLength]; omega) at atOrd
    have readAt : words.val[word.val]? = some ord := by
      rw [List.getElem?_eq_getElem (by rw [wordVal, wordLength]; omega), ← atOrd]
    rwa [wordVal] at readAt
  have wRow : words.val[record.val * 2 + 1]? = some member := by
    change member = words.val[(word.wrapping_add 1#usize).val]'i1 at atRow
    have readAt : words.val[(word.wrapping_add 1#usize).val]? = some member := by
      rw [List.getElem?_eq_getElem i1, ← atRow]
    rwa [nextVal] at readAt
  exact ⟨member, ModuleCodec.index32_value castMember,
    mappedOwnerGetAt index read copied sliced castWords atKey recordVal recordBound wOrd wRow⟩

private theorem bootstrapOwnerIndex {image : flat.Image} {di : storage.packed.DenseIndex} {words : Slice U32}
    (made : storage.packed.DenseIndex.new image flat.DECL_INDEX = .ok di)
    (read : image.u32s flat.DECL_INDEX = .ok words) : di.as_slice = .ok words := by
  unfold storage.packed.DenseIndex.new at made
  obtain ⟨index, call, made⟩ := bind_eq_ok made
  cases Result.ok_injective made
  unfold flat.Image.section at call
  simp only [lift, Std.bind_ok] at call
  obtain ⟨selected, readSection, clone⟩ := bind_eq_ok call
  rw [data_clone_eq] at clone
  cases Result.ok_injective clone
  unfold storage.packed.DenseIndex.as_slice
  rwa [Leap.Image.u32s_eq, flat.Image.section_bytes, lift, Std.bind_ok, readSection, Std.bind_ok] at read

private theorem bootstrapOwnerLength {part : Slice U8} {words : Slice U32} {count : Usize}
    (bytes : part.val.length = count.val * 8)
    (castWords : bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) part = .ok words) :
    words.val.length = count.val * 2 := by
  have mod : part.val.length % 4 = 0 := by omega
  have fits : part.val.length / 4 ≤ Usize.max := (Nat.div_le_self _ _).trans (Slice.length_ineq _)
  obtain ⟨actual, decode, length, _⟩ := Leap.Image.decode_u32 part.val mod fits
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32, decode] at castWords
  cases Result.ok_injective castWords
  rw [length, bytes]
  omega

private theorem bootstrapOwnerMapReads {di : storage.packed.DenseIndex} {data : flat.Data}
    {rg : core.ops.range.Range Usize} {count : Usize} {out : storage.packed.OwnerMap}
    (made : storage.packed.OwnerMap.from_mapped di data rg count = .ok out) :
    (∀ key, storage.packed.OwnerMap.lookup_entry out key =
      storage.packed.MappedOwnerBase.get ⟨di, data, rg, count⟩ key) := by
  unfold storage.packed.OwnerMap.from_mapped at made
  simp only [lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault] at made
  unwind made
  cases Result.ok_injective made
  intro key
  unfold storage.packed.OwnerMap.lookup_entry
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp only [
    core.option.Option.as_ref, KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, List.find?_nil, Option.map_none,
    Std.bind_ok, lift, alloc.sync.Arc.deref]

private theorem bootstrapFinalOwners (w64 : System.Platform.numBits = 64)
    {image : flat.Image} {range : core.ops.range.Range Usize} {count : Usize} {mapping : Slice U32}
    {boot rawOwners : Slice U8} {di : storage.packed.DenseIndex} {data : flat.Data}
    {out : storage.packed.OwnerMap}
    (index : storage.packed.DenseIndex.new image flat.DECL_INDEX = .ok di)
    (sectionRead : flat.Image.section image flat.BOOTSTRAP = .ok data)
    (made : storage.packed.OwnerMap.from_mapped di data range count = .ok out)
    (bootRead : flat.Image.bootstrap image = .ok boot)
    (ownerSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) boot range = .ok rawOwners)
    (ownerCast : bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) rawOwners = .ok mapping)
    (ownerLen : rawOwners.val.length = count.val * 8) :
    ∀ (ord : U32) (rows : List BootRow), BootstrapImageOwnerReads image mapping ord rows →
      ∀ (i : Nat) (inside : i < rows.length) (h : U32), (rows[i]'inside).name = h.val →
        storage.packed.OwnerMap.owner out h = .ok (some ord) := by
  have bytes := bootstrapDataRead sectionRead bootRead
  have clone : core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize range = .ok range := by
    cases range
    simp [core.ops.range.Range.Insts.CoreCloneClone.clone, core.clone.CloneUsize, Std.bind_ok]
  have wordsLen := bootstrapOwnerLength ownerLen ownerCast
  have layout := bootstrapOwnerMapReads made
  intro ord rows readRows i inside h hval
  obtain ⟨words, exactIndex, readRows⟩ := readRows
  obtain ⟨h', row, h'val, _, checked⟩ := readRows i inside
  have eq : h' = h := UScalar.eq_of_val_eq (h'val.symm.trans hval)
  subst h'
  have hasIndex := bootstrapOwnerIndex index exactIndex
  obtain ⟨member, _, entry⟩ := bootstrapOwnerAtRead w64 hasIndex bytes clone ownerSlice ownerCast wordsLen checked
  unfold storage.packed.OwnerMap.owner
  rw [layout, entry, Std.bind_ok]
  simp [core.option.Option.map,
    storage.packed.OwnerMap.owner.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32U32.call_once]


/-! ### Loaded input representation -/

private theorem bootstrapInputSeedFields {threads : NonZeroUsize} {init : parse.Input}
    (call : parse.Input.new threads = .ok init) :
    ContextBuilt init ∧ init.package_verdicts.2.contents.entries = [] ∧
    init.base_verdicts.2.contents.entries = [] ∧ init.string_package = false ∧
    init.dependencies.pages.val = [] ∧ init.clique = none ∧
    declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok init.fingerprints := by
  unfold parse.Input.new at call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨package, hp, call⟩ := bind_eq_ok call
  obtain ⟨base, hb, call⟩ := bind_eq_ok call
  obtain ⟨ctx, hc, call⟩ := bind_eq_ok call
  obtain ⟨arc, ha, call⟩ := bind_eq_ok call
  obtain ⟨memo, hm, call⟩ := bind_eq_ok call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨fp, hfp, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simp only [lift, alloc.sync.Arc.new] at ha
  cases Result.ok_injective ha
  have ctxFields : ctx.generation = 1#u64 ∧ ctx.names = Array.repeat 25#usize none := by
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    exact ⟨rfl, rfl⟩
  have emptyPackage : package.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hp
    obtain ⟨_, _, hp⟩ := bind_eq_ok hp
    cases Result.ok_injective hp
    rfl
  have emptyBase : base.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    cases Result.ok_injective hb
    rfl
  simp only [node_memo.NodeMemo.Insts.CoreDefaultDefault.default] at hm
  cases Result.ok_injective hm
  exact ⟨⟨by rw [ctxFields.1, ctxFields.2]; exact hc, by rw [ctxFields.1]⟩,
    emptyPackage, emptyBase, rfl, rfl, rfl, hfp⟩

private def FreshLoadedFields (init out : parse.Input) : Prop :=
  out = { init with
    t := out.t
    env := out.env
    count := out.count
    context := out.context
    generations := out.generations
    views := out.views
    fingerprints := out.fingerprints
    root := out.root }

private structure BootstrapViewUndoClear (out : parse.Input) : Prop where
  modules : out.views.modules.undo = none
  ordinals : out.views.ordinals_by_name.undo = none
  artifacts : out.views.artifacts.undo = none
  copies : out.views.copies.undo = none
  copyOf : out.views.copy_of.undo = none
  owners : out.views.owners.undo = none

private theorem bootstrapRepAfterViews {init out : parse.Input} {threads : NonZeroUsize}
    {k : Model.KM} {rows : U32 → Option env.Decl} {root : Bool}
    (initial : parse.Input.new threads = .ok init)
    (fresh : FreshLoadedFields init out) (quiet : k.Quiescent)
    (packed : RepPacked out rows) (live : EnvOK out.t out.env synthetic.Context.LIVE rows)
    (partialShape : PartialShape out.env) (views : RepViews out (k.loadBootstrap root) rows)
    (cached : CachedContextOK out) (fp : FingerprintsValidFor out out.fingerprints)
    (journal : EnvJournaled out.env (List.nil : List env.Environment)) (undo : BootstrapViewUndoClear out)
    (written : out.env.written = none) :
    RepM out (k.loadBootstrap root) ⟨rows, []⟩ 0 := by
  obtain ⟨_, _, failed, noTx, noUndo, _, nameReader, levelReader, exprReader, _, _, _,
    noStores, noJobs, _, _, notRecording⟩ := input_new_rep initial
  obtain ⟨_, emptyPackage, emptyBase, noString, noDeps, noClique, _⟩ := bootstrapInputSeedFields initial
  let loaded := k.loadBootstrap root
  have noMark : loaded.toK.marks = [] := rfl
  have noMarkModel : RepMarksModel loaded.toK ⟨rows, []⟩ := by
    refine ⟨by simp [noMark], ?_, by simp [noMark], ?_, ?_⟩
    · simp [noMark]
    · intro i hi
      simp at hi
    · intro i hi
      simp at hi
  have readers : IndexIdle out.names ([0#u32]) 0 ∧ IndexIdle out.levels ([0#u32]) 0 ∧
      IndexIdle out.exprs (List.nil : List U32) 0 := by
    rw [fresh]
    exact ⟨nameReader, levelReader, exprReader⟩
  have marks : RepMarksM out loaded ⟨rows, []⟩ 0 := by
    refine {
      mark := ?_
      readers := readers
      transaction := by rw [fresh]; exact noTx
      parents := ?_
      owners := ?_
      journaled := journal
      modules := by simp [ViewMapJournaled, Journaled, undo.modules]
      ordinals := by simp [ViewMapJournaled, Journaled, undo.ordinals]
      artifacts := by simp [ViewMapJournaled, Journaled, undo.artifacts]
      copies := by simp [ViewMapJournaled, Journaled, undo.copies]
      copyOf := by simp [ViewMapJournaled, Journaled, undo.copyOf]
      ownerUndo := undo.owners
      viewChain := ?_
      chain := ?_
      nameChain := ?_
      depUndo := ?_
      outermost := fun _ => by rw [fresh]; exact noUndo
      depUndoDesc := ?_
      outermostUndo := ?_
      constant := ?_
      model := noMarkModel
      markViews := ?_
    }
    all_goals simp
  have notRecordingOut : out.recording_deps = false := by rw [fresh]; exact notRecording
  have noDep (n : Nat) : memoFlag out.dependencies n = false := by
    rw [fresh]
    simp [memoFlag, noDeps]
  have plain (u : U32) : ¬ MarkedB out.dependencies u := by simp [MarkedB, noDep]
  have entry : EntryPhys out := by
    have readerSound {P : U32 → Prop} {m : parse.IndexMap} {ids : List U32}
        (idle : IndexIdle m ids 0) (valid : ∀ i ∈ ids, P i) : IndexMapOK P m := by
      refine ⟨fun v mem => valid v ?_, fun j v read => ?_⟩
      · rw [idle.2.2.1] at mem
        exact List.mem_of_mem_drop mem
      · change KernelModel.FiniteMap.lookup m.sparse.contents j = some v at read
        rw [idle.2.2.2.1] at read
        cases read
    refine ⟨⟨⟨readerSound readers.1 ?_, readerSound readers.2.1 ?_, readerSound readers.2.2 (by simp)⟩,
      notRecordingOut, ?_⟩, ?_⟩
    · intro n mem
      simp only [List.mem_singleton] at mem
      subst n
      exact ⟨.Root, packed.keys.rootKey⟩
    · intro l mem
      simp only [List.mem_singleton] at mem
      subst l
      exact ⟨.Zero, packed.terms.levelZero⟩
    · unfold DepClosed
      rw [notRecordingOut]
      exact ⟨fun u _ h _ => (plain u h).elim, fun u h => (plain u h).elim, fun n _ => noDep n⟩
    · rw [fresh]
      exact noClique
  have caches : RepCaches out ⟨rows, []⟩ := by
    have stores : out.stores.val = [] := by rw [fresh]; exact noStores
    refine {
      cached := cached
      packageHolder := ?_
      baseHolder := ?_
      pool := fun st mem => by simp [stores] at mem
      poolPhys := fun st mem => by simp [stores] at mem
      entry := entry
      literals := ⟨fun eq => ?_, fun u _ dep _ => ?_⟩
      fingerprints := fp
      constant := ⟨notRecordingOut, written⟩
    }
    · intro ctx known n mem
      rw [fresh] at mem
      exact (by simpa only [emptyPackage, List.mem_nil_iff] using mem : False).elim
    · intro ctx known n mem
      rw [fresh] at mem
      exact (by simpa only [emptyBase, List.mem_nil_iff] using mem : False).elim
    · rw [fresh, noString] at eq
      cases eq
    · unfold DepMarked at dep
      rw [notRecordingOut] at dep
      exact False.elim (plain u dep)
  have noJobsOut : out.jobs.val = [] := by rw [fresh]; exact noJobs
  have jobs : RepJobs out loaded.toK ⟨rows, []⟩ := by
    apply RepJobs.of_empty noJobsOut
    apply RepJobsModel.of_all_checked noJobsOut
    intro e mem
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (show e ∈ k.entries.map (·.toEntry) from mem)
    exact quiet.2.2.2.2 m hm
  exact {
    notFailed := ⟨by rw [fresh]; exact failed, quiet.1⟩
    packed := packed
    partialShape := partialShape
    live := live
    views := views
    marks := marks
    caches := caches
    jobs := jobs }


private theorem mappedBootstrapCalls {backing : Backing}
    {sections : Slice (U32 × BootstrapDigest)} {toolchain : BootstrapDigest}
    {threads : NonZeroUsize} {out : parse.Input}
    (h : snapshot.load_bootstrap_mapped backing sections toolchain threads = .ok (.Ok out)) :
    ∃ (img : flat.Image) (input : parse.Input),
      flat.Image.load backing snapshot.BOOTSTRAP_SOURCE = .ok (.Ok img) ∧
      snapshot.thaw.from_image img threads = .ok (.Ok input) ∧
      parse.artifact.io.bootstrap.decode_bootstrap_registry input img sections toolchain = .ok (.Ok (), out) ∧
      parse.views.Input.check_quotient_members out = .ok (.Ok ()) := by
  unfold snapshot.load_bootstrap_mapped at h
  simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.deref, Std.bind_ok] at h
  unwind h
  all_goals first | (cases Result.ok_injective h; exact ⟨_, _, by assumption, by assumption, by assumption, by assumption⟩) |
    (cases Result.ok_injective h)

private theorem mappedBootstrapRootCalls {backing : Backing}
    {sections : Slice (U32 × BootstrapDigest)} {toolchain : BootstrapDigest}
    {threads : NonZeroUsize} {out : parse.Input} {root : Bool}
    (h : (if root then snapshot.load_bootstrap_mapped_root else snapshot.load_bootstrap_mapped)
      backing sections toolchain threads = .ok (.Ok out)) :
    ∃ (plain : parse.Input),
      snapshot.load_bootstrap_mapped backing sections toolchain threads = .ok (.Ok plain) ∧
      out = if root then { plain with root := true } else plain := by
  cases root
  · exact ⟨out, h, rfl⟩
  · simp only [↓reduceIte] at h
    unfold snapshot.load_bootstrap_mapped_root at h
    obtain ⟨r, loaded, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok inp =>
      simp only [core.result.Result.map, parse.Input.into_root.Insts.CoreOpsFunctionFnOnceTupleInputInput,
        parse.Input.into_root.Insts.CoreOpsFunctionFnOnceTupleInputInput.call_once, parse.Input.into_root,
        Std.bind_ok] at h
      exact ⟨inp, loaded, (core.result.Result.Ok.inj (Result.ok_injective h)).symm⟩


private theorem BootstrapRegistryReplay.ownerTable
    {old input out : parse.Input} {image : flat.Image} {tc : BootstrapDigest}
    {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × BootstrapDigest)} {items : List (U32 × BootstrapDigest)}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections items input out) :
    ∃ (di : storage.packed.DenseIndex) (data : flat.Data),
      storage.packed.DenseIndex.new image flat.DECL_INDEX = .ok di ∧
      flat.Image.section image flat.BOOTSTRAP = .ok data ∧
      storage.packed.OwnerMap.from_mapped di data range count = .ok out.views.owners := by
  induction replay with
  | done index data made finish _ =>
    rw [finishBootstrapFrame finish]
    exact ⟨_, _, index, data, made⟩
  | next _ _ _ ih => exact ih

private theorem BootstrapReplayedArtifact.moduleRead
    {image : flat.Image} {mapping : Slice U32} {old before after : parse.Input}
    {idx : U32} {hash tc : BootstrapDigest} {actual : parse.artifact.Installed}
    (entry : BootstrapReplayedArtifact image mapping old idx hash tc before after actual) :
    ∀ q, lookupModU32 after.views.modules q =
      if q = idx then .ok (some entry.ordinal) else lookupModU32 before.views.modules q := by
  obtain ⟨named, call, added, _⟩ := restoreBootstrapRegistration entry.register
  obtain ⟨_, _, _, _, rename⟩ := bootstrapNativeCalls call
  obtain ⟨registration⟩ := add_module_registration added
  intro q
  rw [congrArg (·.views.modules) entry.copied.fields]
  have frame := map_get_insert _ _ _ U32.Insts.CoreHashHash _ U32.Insts.Leap_kernelStorageStableHash _ core.clone.CloneU32 lawfulEq_u32
    (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 registration.moduleIndexInsert q
  change lookupModU32 entry.named.views.modules q =
    (if q = idx then .ok (some entry.ordinal) else lookupModU32 named.views.modules q) at frame
  rwa [rename] at frame

private theorem BootstrapRegistryReplay.moduleReads
    {old input out : parse.Input} {image : flat.Image} {tc : BootstrapDigest}
    {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × BootstrapDigest)} {items : List (U32 × BootstrapDigest)}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections items input out) :
    (∀ i, i ∉ items.map Prod.fst →
      lookupModU32 out.views.modules i = lookupModU32 input.views.modules i) ∧
    (∀ i, i ∈ items.map Prod.fst →
      ∃ (digest : BootstrapDigest) (b a : parse.Input) (art : parse.artifact.Installed)
        (step : BootstrapReplayedArtifact image mapping old i digest tc b a art),
        lookupModU32 out.views.modules i = .ok (some step.ordinal)) := by
  induction replay with
  | done _ _ _ finish _ =>
    refine ⟨?_, fun _ mem => (List.not_mem_nil mem).elim⟩
    intro i _
    rw [finishBootstrapFrame finish]
  | @next rest idx digest input afterRows out actual written replayed stored next ih =>
    obtain ⟨miss, hit⟩ := ih
    refine ⟨?_, ?_⟩
    · intro i absent
      have ne : i ≠ idx := fun same => absent (List.mem_cons.mpr (.inl same))
      have later : i ∉ rest.map Prod.fst := fun present => absent (List.mem_cons_of_mem _ present)
      rw [miss i later]
      exact (replayed.moduleRead i).trans (ite_eq_right ne)
    · intro i present
      by_cases later : i ∈ rest.map Prod.fst
      · exact hit i later
      · rw [List.map_cons, List.mem_cons, or_iff_left later] at present
        subst i
        refine ⟨_, _, _, _, replayed, ?_⟩
        rw [miss idx later]
        exact (replayed.moduleRead idx).trans (ite_eq_left rfl)

private theorem BootstrapRegistryReplay.ownerRead
    {old input out : parse.Input} {image : flat.Image} {tc : BootstrapDigest}
    {mapping : Slice U32} {range : core.ops.range.Range Usize} {count : Usize}
    {sections : Slice (U32 × BootstrapDigest)} {k : Model.KM} {g : RepGhost}
    (replay : BootstrapRegistryReplay old image tc mapping range count sections sections.val input out)
    (source : BootstrapViewsOK old sections) (rep : RepViews old k g.rows) (envRows : EnvRows old.env g.rows)
    (inv : Model.KM.Inv k) (back : ArenasExtend out old)
    (readOwner : ∀ (ord : U32) (rows : List BootRow), BootstrapImageOwnerReads image mapping ord rows →
      ∀ (j : Nat) (inside : j < rows.length) (h : U32), (rows[j]'inside).name = h.val →
        storage.packed.OwnerMap.owner out.views.owners h = .ok (some ord)) :
    ∀ h raw r, g.rows h = some raw → DenotesRow out raw r →
      ∃ ord idx, storage.packed.OwnerMap.owner out.views.owners h = .ok (some ord) ∧
        lookupModU32 out.views.modules idx = .ok (some ord) ∧
        k.ownerOf r.name = some (UInt32.ofNat idx.val) := by
  intro h raw r row denotes
  obtain ⟨i, hi, inst, tbl, ns, ls, ts, rows, j, hj, oldRead, oldBytes, oldParsed, nameVal⟩ :=
    source.ownersComplete h raw ((envRows.map h).trans (congrArg Result.ok row))
  let idx := (sections.val[i]'hi).1
  have inside : idx ∈ sections.val.map Prod.fst := List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
  obtain ⟨_, _, _, _, step, ord⟩ := replay.moduleReads.2 idx inside
  change lookupArtifactMap old.views.artifacts idx = _ at oldRead
  cases Option.some.inj (Result.ok_injective (step.oldLookup.symm.trans oldRead))
  cases Result.ok_injective (step.oldTbl.symm.trans oldBytes)
  have rowEq : step.contents.2.2.2 = rows := congrArg (·.2.2.2) (Option.some.inj (step.parsed.symm.trans oldParsed))
  have inStep : j < step.contents.2.2.2.length := by simpa only [rowEq] using hj
  have nameAt : (step.contents.2.2.2[j]'inStep).name = h.val := by simpa only [rowEq] using nameVal
  obtain ⟨art, artAt, coupled⟩ := artifactOfLookup rep step.oldLookup
  obtain ⟨stamp, installed⟩ := Model.KM.artifactOf_some artAt
  obtain ⟨hn, nm, nmVal, nmAt, spelling⟩ := registryRowName coupled step.oldTbl step.parsed j inStep
  have handle : hn = h := UScalar.eq_of_val_eq (nmVal.trans nameAt)
  subst hn
  have nameEq : nm = r.name := DenotesName.functional spelling
    (by simpa only [envRows.names h raw row] using (denotes.mono back).name)
  refine ⟨step.ordinal, idx, readOwner _ _ step.ownerReads _ inStep h nameAt, ord, ?_⟩
  rw [← nameEq]
  exact Model.KM.artifact_rows_ownerOf inv installed nm (List.mem_of_getElem? nmAt)

private theorem bootstrapSectionKeys
    {old : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {secs : Slice (U32 × BootstrapDigest)} {tc : BootstrapDigest} {reg : alloc.vec.Vec U8}
    (rep : RepM old k g ctr) (inv : Model.KM.Inv k)
    (enc : parse.artifact.io.bootstrap.encode_bootstrap_registry old secs tc = .ok (.Ok reg)) :
    (secs.val.map Prod.fst).Nodup ∧ secs.val.length = k.artifacts.length ∧ Model.NoUnowned k ∧
    (∀ idx : U32, idx ∈ secs.val.map Prod.fst ↔ (k.artifactOf (UInt32.ofNat idx.val)).isSome) := by
  obtain ⟨noUnowned, len, atOrd⟩ := bootstrapSectionOrdinals (bootstrapLayoutAccepted enc)
  have nodup : (secs.val.map Prod.fst).Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j eq
    have hi : i.val < secs.val.length := by simpa only [List.length_map] using i.isLt
    have hj : j.val < secs.val.length := by simpa only [List.length_map] using j.isLt
    have same : (secs.val[i.val]'hi).1 = (secs.val[j.val]'hj).1 := by
      simpa only [List.get_eq_getElem, List.getElem_map] using eq
    obtain ⟨a, aRead, aVal⟩ := atOrd i.val _ (List.getElem?_eq_getElem hi)
    obtain ⟨b, bRead, bVal⟩ := atOrd j.val _ (List.getElem?_eq_getElem hj)
    rw [same] at aRead
    have ab := Option.some.inj (Result.ok_injective (aRead.symm.trans bRead))
    exact Fin.ext (aVal.symm.trans ((congrArg UScalar.val ab).trans bVal))
  refine ⟨nodup, ?_, rep.views.ownersMatch.1.mp noUnowned, ?_⟩
  · obtain ⟨n, nRead, nVal⟩ := rep.views.registryMatch.2.2.2.1
    have same := Result.ok_injective (nRead.symm.trans len)
    exact (Slice.len_val secs).symm.trans ((congrArg UScalar.val same).symm.trans nVal)
  · intro idx
    constructor
    · intro inside
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp inside
      obtain ⟨art, read, _, _⟩ := bootstrapSectionArtifacts enc p mem
      obtain ⟨a, found, _⟩ := artifactOfLookup rep.views read
      rw [found]
      rfl
    · intro present
      obtain ⟨i, hi, eq⟩ := registryCoversModules rep inv enc _ present
      exact List.mem_map.mpr ⟨_, List.getElem_mem hi, artifactKey_injective eq⟩

set_option maxHeartbeats 1500000 in
private theorem bootstrapRepViewsFromReplay (w64 : System.Platform.numBits = 64) {old out : parse.Input} {k : Model.KM} {g : RepGhost}
    {image : flat.Image} {tc : BootstrapDigest} {mapping : Slice U32}
    {range : core.ops.range.Range Usize} {count : Usize} {bootInput : parse.Input}
    {secs : Slice (U32 × BootstrapDigest)} {all : List BootRow} {root : Bool}
    (replay : BootstrapRegistryReplay old image tc mapping range count secs secs.val bootInput out)
    (registry : BootstrapRegistryView k out ((secs.val.map Prod.fst).reverse))
    (copies : BootstrapCopyInv out all) (unique : (all.map BootRow.name).Nodup)
    (across : BootstrapRowsAcross old (secs.val.map Prod.fst) all)
    (inactive : BootstrapInactive out) (rep : RepViews old k g.rows) (inv : Model.KM.Inv k) (quiet : k.Quiescent)
    (source : BootstrapViewsOK old secs) (envRows : EnvRows old.env g.rows) (noExtra : ∀ idx : U32, idx ∈ secs.val.map Prod.fst ↔
      (k.artifactOf (UInt32.ofNat idx.val)).isSome)
    (hashes : ∀ p ∈ secs.val, ∀ art, lookupArtifactMap old.views.artifacts p.1 = .ok (some art) →
      art.hash = p.2 ∧ digestOfArray art.toolchain = digestOfArray tc)
    (grow : ArenasExtend old out) (back : ArenasExtend out old) (rootAt : out.root = root)
    (names : arenaLen out.env.names = arenaLen old.env.names)
    (levels : arenaCell out.t.u.levels = arenaCell old.t.u.levels)
    (levelBound : ∀ n, flat.Image.records image flat.LEVELS = .ok n → n.val = arenaLen out.t.u.levels)
    (blank : ∀ idx, lookupArtifactMap bootInput.views.artifacts idx = .ok none)
    (countArtifacts : secs.val.length = k.artifacts.length)
    (noUnowned : Model.NoUnowned k)
    (ownerRead : ∀ h raw r, g.rows h = some raw → DenotesRow out raw r →
      ∃ (ord idx : U32), storage.packed.OwnerMap.owner out.views.owners h = .ok (some ord) ∧
        lookupModU32 out.views.modules idx = .ok (some ord) ∧ k.ownerOf r.name = some (UInt32.ofNat idx.val)) :
    RepViews out (k.loadBootstrap root) g.rows := by
  have covered : ∀ idx : U32, idx ∈ (secs.val.map Prod.fst).reverse ↔ (k.artifactOf (UInt32.ofNat idx.val)).isSome := by
    intro idx
    rw [List.mem_reverse, noExtra]
  obtain ⟨nativeIdx, nativeByName⟩ := registry.natives.to_rep inv covered (root := root)
  obtain ⟨unused, replayed, _⟩ := replay.artifactReads
  have active := bootstrapLayoutWritable replay.layout
  have masked : k.masked = [] := by
    have view := inv.viewOK
    change Model.ViewOK k k.entries.length k.view k.masked at view
    rw [quiet.2.2.2.1] at view
    exact view
  have loadedRows : (k.loadBootstrap root).effectiveRows = k.effectiveRows := by
    simp only [Model.KM.effectiveRows, Model.allRows_toK, masked, Model.KM.loadBootstrap]
  have ownership (h : U32) (raw : env.Decl) (r : Model.Row) (row : g.rows h = some raw)
      (denotes : DenotesRow out raw r) :
      ∃ (ord idx : U32), storage.packed.OwnerMap.owner out.views.owners h = .ok (some ord) ∧
        lookupModU32 out.views.modules idx = .ok (some ord) ∧ k.ownerOf r.name = some (UInt32.ofNat idx.val) :=
    ownerRead h raw r row denotes
  have allDecls : ∀ h d, g.rows h = some d → ∃ r ∈ all, r.name = h.val := by
    intro h d hd
    exact bootstrapAllRowsCover source across ((envRows.map h).trans (congrArg Result.ok hd))
  have displays := bootstrapDisplayReplay rep copies across grow names
  refine {
    rootEq := rootAt
    nativesByIdx := nativeIdx
    nativesByName := nativeByName
    artifactsMatch := ?_
    registryMatch := ?_
    ownersMatch := ?_
    viewMatch := ?_
    displayRouting := ⟨displays.1, ?_, ?_, displays.2⟩
    quotientDisplay := bootstrapQuotientDisplay rep copies across grow back allDecls
    effectiveForward := ?_
    effectiveBackward := ?_
    maskedExact := by rw [inactive.masked]; exact List.Forall₂.nil
    maskOwners := by intro v matchView; cases matchView
    fixedUnrelocated := rep.fixedUnrelocated
    writerDisplay := by intro v matchView; cases matchView
  }
  · intro idx
    change ∃ o, lookupArtifactMap out.views.artifacts idx = .ok o ∧
      (o.isSome ↔ (k.artifactOf (UInt32.ofNat idx.val)).isSome) ∧ _
    by_cases inSecs : idx ∈ secs.val.map Prod.fst
    · obtain ⟨hash, b, a, actual, occurrence, look, ⟨step⟩⟩ := replayed idx inSecs
      have artifacts := (noExtra idx).mp inSecs
      refine ⟨some actual, look, ⟨fun _ => artifacts, fun _ => rfl⟩, ?_⟩
      intro actual' art same modeled
      cases Option.some.inj same
      obtain ⟨o, oRead, _, oRep⟩ := rep.artifactsMatch idx
      have oEq := Result.ok_injective (oRead.symm.trans step.oldLookup)
      have old := oRep step.original art oEq modeled
      have written := hashes (idx, hash) occurrence step.original step.oldLookup
      refine bootstrapArtifactMatches step old written.1 written.2.symm grow names levels
        (levelBound _ step.newTbl.levelBound) ?_
      intro r inside h d hname hdisp
      have belongs : step.contents.2.2.2[r] ∈ all := (across _).mpr
        ⟨idx, inSecs, _, step.sourceRows, List.getElem_mem inside⟩
      exact copies.committed unique belongs hname.symm hdisp.symm
    · have h := (unused idx inSecs).trans (blank idx)
      refine ⟨none, h, ?_, by intro a d same; cases same⟩
      simp only [Option.isSome_none, Bool.false_eq_true, ← noExtra idx, inSecs]
  · obtain ⟨moduleCount, artifactCount, _⟩ := bootstrapWritableShape active
    have length : secs.len.val = k.artifacts.length := (Slice.len_val secs).trans countArtifacts
    refine ⟨registry.names.nameLen, registry.names.parentLen, registry.names.identityLen,
      ⟨secs.len, artifactCount, length⟩, ⟨secs.len, moduleCount, by simpa [Model.KM.loadBootstrap] using length⟩, ?_, ?_, ?_⟩
    · intro idx
      obtain ⟨o, got, iff⟩ := registry.closures.read idx
      have absentView : ¬ (∃ v, (k.loadBootstrap root).view = some v ∧ v.module = UInt32.ofNat idx.val) := by
        rintro ⟨v, eq, _⟩
        cases eq
      rw [or_iff_left absentView]
      change (∃ ord : U32, lookupModU32 out.views.modules idx = .ok (some ord) ∧ ord.val < out.views.closures.len.val) ↔
        (k.artifactOf (UInt32.ofNat idx.val)).isSome
      rw [← covered idx, ← iff, got]
      cases o with
      | none => simp
      | some o => exact ⟨fun _ => rfl, fun _ => ⟨o, rfl, registry.closures.ordinals.1 idx o got⟩⟩
    · intro idx₁ idx₂ ord₁ ord₂ left right
      constructor
      · constructor
        · rintro rfl
          exact registry.closures.ordinals.2 left right
        · rintro rfl
          exact Option.some.inj (Result.ok_injective (left.symm.trans right))
      · simpa only [Model.closureOfAt, Model.KM.loadBootstrap] using registry.closures.includes idx₁ idx₂ ord₁ ord₂ left right
    · intro idx ord art step model
      have cast : UScalar.cast .Usize ord = ⟨BitVec.ofNat System.Platform.numBits ord.val⟩ := by
        apply UScalar.eq_of_val_eq
        rw [u32_usize_cast_val w64]
        change ord.val = (BitVec.ofNat System.Platform.numBits ord.val).toNat
        rw [BitVec.toNat_ofNat, w64, Nat.mod_eq_of_lt]
        exact ord.hBounds.trans (by decide)
      simpa only [cast] using registry.names.find idx ord art step model
  · obtain ⟨_, _, unownedRead⟩ := bootstrapWritableShape active
    refine ⟨by simp [unownedRead, Model.KM.loadBootstrap, Model.NoUnowned] at noUnowned ⊢; exact noUnowned, ?_⟩
    intro h raw r row denotes
    obtain ⟨ord, idx, got, module, owner⟩ := ownership h raw r row denotes
    refine ⟨some ord, got, ?_, ?_⟩
    · change some ord = none ↔ k.ownerOf r.name = none
      simp [owner]
    · intro o eq
      cases Option.some.inj eq
      exact ⟨idx, module, owner⟩
  · refine ⟨by simp [inactive.current, Model.KM.loadBootstrap], fun _ => ⟨inactive.direct, inactive.blocks⟩,
      (by intro view shape; cases shape), ?_⟩
    intro h nm _ _
    simp [parse.views.ModuleViews.visible, inactive.current, Model.Visible, Model.KM.loadBootstrap]
  · intro disp actual lookup
    rw [inactive.localEmpty] at lookup
    cases Result.ok_injective lookup
  · intro c disp lookup
    rw [inactive.mintedEmpty] at lookup
    cases Result.ok_injective lookup
  · intro r hr
    rw [loadedRows] at hr
    obtain ⟨h, raw, row, den⟩ := rep.effectiveForward r hr
    exact ⟨h, raw, row, den.mono grow⟩
  · intro h raw row
    obtain ⟨r, hr, den⟩ := rep.effectiveBackward h raw row
    exact ⟨r, loadedRows.symm ▸ hr, den.mono grow⟩

private theorem loadedMapUndo {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {b : storage.Base (K × V)} {layout : storage.Lookup}
    {map : storage.Map K V} (call : storage.Map.from_lookup H E S b layout = .ok map) : map.undo = none := by
  unfold storage.Map.from_lookup at call
  simp only [lift, Std.bind_ok, alloc.sync.Arc.new] at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rfl

private theorem fromImageBootstrapSeed {img : flat.Image} {input : parse.Input} {threads : NonZeroUsize}
    (call : snapshot.thaw.from_image img threads = .ok (.Ok input)) :
    ∃ init, parse.Input.new threads = .ok init ∧ input.views = init.views ∧ input.root = false ∧
      FreshLoadedFields init input ∧ EnvJournaled input.env (List.nil : List env.Environment) ∧ input.env.written = none := by
  obtain ⟨init, terms, sc, levels, lm, names, keys, ev, packed, extra, args, masks,
    nats, strs, hints, freeNames, freeBounds, levelTable, displayTable, nameTable, decls,
    hi, ht, hp, he, ha, hw, hn, hs, hh, hl, hfn, hfb, hsc, hd, hk, hlevelTable,
    hdisplayTable, hnameTable, hlm, hdecls, hev, refresh⟩ := fromImageCalls call
  obtain ⟨_, _, mapEq, internEq, declEq, _, _, unwritten, _, _, _⟩ := loadedEnvReadFields hev
  obtain ⟨_, _, _, _, _, _, mapCall⟩ := hdisplayTable
  obtain ⟨_, _, _, _, _, _, internCall⟩ := hnameTable
  obtain ⟨_, _, _, _, _, _, declCall⟩ := hdecls
  obtain ⟨ctx, gen, rfl⟩ := Leap.Image.refresh_context_shape refresh
  have root : init.root = false := by
    have made := hi
    unfold parse.Input.new at made
    iterate 18 obtain ⟨_, _, made⟩ := bind_eq_ok made
    cases Result.ok_injective made
    rfl
  exact ⟨init, hi, rfl, root, rfl, EnvJournaled.nil
    (by rw [declEq]; exact loadedMapUndo (by simpa only [storage.Map.from_mapped_dense] using declCall))
    (by rw [mapEq]; exact loadedMapUndo (by simpa only [storage.Map.from_mapped_hash] using mapCall))
    (by rw [internEq]; exact loadedMapUndo (by simpa only [storage.Map.from_mapped_hash] using internCall)), unwritten⟩

private theorem bootstrapRootViews {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (views : RepViews s (k.loadBootstrap false) rows) :
    RepViews {s with root := true} (k.loadBootstrap true) rows := by
  have forward : ArenasExtend s {s with root := true} :=
    ⟨Layered.Check.TermsPrefix.refl _, Layered.Session.NamesPrefix.refl _, TermArenasExtend.refl _,
      ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have backward : ArenasExtend {s with root := true} s := forward
  refine { views with
    rootEq := rfl
    ownersMatch := ?_
    quotientDisplay := ?_
    effectiveForward := ?_
    effectiveBackward := ?_
    maskedExact := ?_ }
  · refine ⟨?_, fun h raw r row den => views.ownersMatch.2 h raw r row (den.mono backward)⟩
    simpa only [parse.views.Input.has_unowned_declarations, Model.NoUnowned, Model.KM.loadBootstrap] using views.ownersMatch.1
  · intro h raw r qk fam eqName row den kind nonType
    exact views.quotientDisplay h raw r qk fam eqName row (den.mono backward) kind nonType
  · intro r hr
    obtain ⟨h, d, row, den⟩ := views.effectiveForward r hr
    exact ⟨h, d, row, den.mono forward⟩
  · intro h raw row
    obtain ⟨r, hr, den⟩ := views.effectiveBackward h raw row
    exact ⟨r, hr, den.mono forward⟩
  · exact views.maskedExact.imp (fun _ _ h => ⟨h.1.mono forward, h.2⟩)

private theorem bootstrapRootPacked {s : parse.Input} {rows : U32 → Option env.Decl}
    (packed : RepPacked s rows) : RepPacked {s with root := true} rows := by
  refine { packed with
    bounded := { packed.bounded with }
    baseCoherence := ?_ }
  obtain ⟨img, keeps, agreement⟩ := packed.baseCoherence
  refine ⟨img, keeps, ?_⟩
  intro i hi
  obtain ⟨witness⟩ := agreement i hi
  exact ⟨{ witness with }⟩

/-- Bootstrap registry decoder (`parse.artifact.io.bootstrap.decode_bootstrap_registry`) paired
with `check_quotient_members` inside `load_bootstrap_mapped{,_root}`: takes separate writer
`(rawSecsW, rawTcW)` and loader `(rawSecsL, rawTcL)` arguments, quantifies over any `PtrEqReplies`
record `r` on `Layered.Check.encodeReply r`, proves that a successful load verifies the loader's
sections and toolchain against the encoded bootstrap registry, and restores
`RepM s' (k₀.loadBootstrap isRoot) g' 0`. -/
theorem load_bootstrap_mapped_sim (w64 : System.Platform.numBits = 64)
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    (hsizeUsize : _root_.core.mem.size_of Usize = Result.ok 8#usize)
    (hkey : SortUnstableByKeyLaw) (hsort : SortUnstableByLaw)
    {s₀ s' : parse.Input} {k₀ : Model.KM} {g₀ : RepGhost}
    {ctr₀ : Nat} {backing : Backing}
    {rawSecsW rawSecsL : Slice (U32 × Array Std.U8 32#usize)}
    {rawTcW rawTcL : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8}
    {r : Layered.Check.PtrEqReplies} {ioErr : core.io.error.Error} {buf : ByteBuf}
    {threads : NonZeroUsize} (isRoot : Bool)
    (hrep₀ : RepM s₀ k₀ g₀ ctr₀) (hinv₀ : Model.KM.Inv k₀) (hq₀ : k₀.Quiescent)
    (hregEnc : parse.artifact.io.bootstrap.encode_bootstrap_registry s₀ rawSecsW rawTcW = .ok (.Ok reg))
    (himgEnc : Layered.Check.encodeReply r (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      s₀ (alloc.vec.Vec.deref reg) snapshot.BOOTSTRAP_SOURCE ByteBuf.empty = .ok (.Ok buf))
    (hback : BackingBytes backing buf.bytes)
    (hload : (if isRoot then snapshot.load_bootstrap_mapped_root else snapshot.load_bootstrap_mapped)
      backing rawSecsL rawTcL threads = .ok (.Ok s')) :
    (rawSecsL.val.map fun p => (UInt32.ofNat p.1.val, digestOfArray p.2)) =
      (rawSecsW.val.map fun p => (UInt32.ofNat p.1.val, digestOfArray p.2)) ∧
    digestOfArray rawTcL = digestOfArray rawTcW ∧
    ∃ g', TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧
      RepM s' (k₀.loadBootstrap isRoot) g' 0 := by
  obtain ⟨plain, call, rootShape⟩ := mappedBootstrapRootCalls hload
  obtain ⟨img, input, imageCall, fromImage, registryCall, _⟩ := mappedBootstrapCalls call
  have encoded := snapshot_encode_sim w64 hkey hsort hrep₀ hinv₀ hq₀ hregEnc himgEnc backing img hback imageCall
  have loaded := fromImageRepOfRead w64 hsize hsizeUsize hrep₀ hq₀ encoded fromImage
  obtain ⟨init, made, inputViews, plainSeed, freshSeed, journal, written⟩ := fromImageBootstrapSeed fromImage
  have start := bootstrapSeedRegistry (k := k₀)
    (inputViews.symm ▸ bootstrapDefaultViews made)
  obtain ⟨sectionsEq, toolchainEq, core, mapping, range, count, replay,
    boot, rawOwners, bootRead, ownerSlice, ownerCast, ownerLength⟩ :=
    bootstrapReplayOfWriter w64 hkey hrep₀ hinv₀ hq₀ hregEnc encoded registryCall
  subst rawSecsL
  have source := repM_bootstrap_views hrep₀ hinv₀ hq₀ hregEnc
  obtain ⟨keyNodup, keyCount, allOwned, coverage⟩ := bootstrapSectionKeys hrep₀ hinv₀ hregEnc
  have registry := replay.views (fun idx art lookup => artifactOfLookup hrep₀.views lookup) hinv₀ start.registry
  have copyResult := replay.copies source (keys := List.nil) (rows := List.nil)
    (by simpa only [List.append_nil] using keyNodup) (by simp) start.copies (by simp) (by simp [BootstrapRowsAcross])
  obtain ⟨all, copies, unique, across⟩ := copyResult
  simp only [List.append_nil] at registry across
  have coverageAcross : BootstrapRowsAcross s₀ (rawSecsW.val.map Prod.fst) all := by
    intro row
    simpa only [List.mem_reverse] using across row
  obtain ⟨di, data, index, sectionRead, ownerTable⟩ := replay.ownerTable
  have readOwner := bootstrapFinalOwners w64 index sectionRead ownerTable bootRead ownerSlice ownerCast ownerLength
  have termKeep : plain.t = input.t := by
    have frame := congrArg parse.Input.t core.shape
    exact frame
  have envKeep : plain.env = input.env := by
    have frame := congrArg parse.Input.env core.shape
    exact frame
  have rootKeep : plain.root = input.root := by
    have frame := congrArg parse.Input.root core.shape
    exact frame
  have grow : ArenasExtend s₀ plain := by
    unfold ArenasExtend
    rw [termKeep, envKeep]
    exact loaded.extend
  have back : ArenasExtend plain s₀ := by
    unfold ArenasExtend
    rw [termKeep, envKeep]
    exact loaded.reverse
  have ownerReads := replay.ownerRead source hrep₀.views hrep₀.packed.envRows hinv₀ back readOwner
  obtain ⟨bytes, fmt, d, v, loadedImage, decoded, derived, tables, wireRows, sectionAgreement⟩ := encoded.certified
  have levelOne : 1 ≤ flat.LEVELS.val := by simp [flat.LEVELS]
  have levelMax : flat.LEVELS.val ≤ sectionCount := by simp [flat.LEVELS, sectionCount]
  have levelsFromFile (n : Usize) (read : flat.Image.records img flat.LEVELS = .ok n) :
      n.val = arenaLen s₀.t.u.levels := by
    rw [loadedSectionCount loadedImage levelOne levelMax read]
    simpa only [show flat.LEVELS.val = LEVELS from by simp [flat.LEVELS, LEVELS]] using sectionAgreement.countLevels
  obtain ⟨mapped, _, backingRead, verified, returned⟩ := loadedImage
  obtain ⟨newIndex, created, indexSpec⟩ := spec_eq_ok (denseIndex_spec mapped bytes backingRead verified returned)
  cases Result.ok_injective (created.symm.trans index)
  obtain ⟨_, indexWords, _, _⟩ := spec_eq_ok indexSpec
  have ⟨ownerOK, ownerUndo⟩ := loadedOwnerFromMapped indexWords ownerTable
  have namesEq : NamesCellsEq plain.env s₀.env := envKeep.symm ▸ loaded.names
  have termsEq : TermsCellsEq plain.t s₀.t := termKeep.symm ▸ loaded.terms
  have packed := core.packed loaded.packed ownerOK
  have namesLen : arenaLen plain.env.names = arenaLen s₀.env.names := by
    rw [← arenaVals_length packed.keys.keys.tables.1,
      ← arenaVals_length hrep₀.packed.keys.keys.tables.1, namesEq.1]
  have levelCells : arenaCell plain.t.u.levels = arenaCell s₀.t.u.levels := by
    funext j
    rw [arenaCell_eq_vals packed.terms.phys.levels.mem, arenaCell_eq_vals hrep₀.packed.terms.phys.levels.mem,
      termsEq.2.2.2]
  have levelLen : arenaLen plain.t.u.levels = arenaLen s₀.t.u.levels := by
    rw [← arenaVals_length packed.terms.phys.levels.mem,
      ← arenaVals_length hrep₀.packed.terms.phys.levels.mem, termsEq.2.2.2]
  have hashes (p : U32 × BootstrapDigest) (mem : p ∈ rawSecsW.val)
      (art : parse.artifact.Installed) (read : lookupArtifactMap s₀.views.artifacts p.1 = .ok (some art)) :
      art.hash = p.2 ∧ digestOfArray art.toolchain = digestOfArray rawTcL := by
    obtain ⟨a, aRead, aHash, aTC⟩ := bootstrapSectionArtifacts hregEnc p mem
    have eq := Option.some.inj (Result.ok_injective (aRead.symm.trans read))
    exact eq ▸ ⟨aHash, (congrArg digestOfArray aTC).trans toolchainEq.symm⟩
  have views := bootstrapRepViewsFromReplay w64 replay registry copies unique coverageAcross (replay.inactive start.inactive)
    hrep₀.views hinv₀ hq₀ source hrep₀.packed.envRows coverage hashes
    grow back (rootKeep.trans plainSeed) namesLen levelCells
    (fun n read => (levelsFromFile n read).trans levelLen.symm) start.blank keyCount allOwned ownerReads
  have fresh : FreshLoadedFields init plain := by
    unfold FreshLoadedFields at freshSeed ⊢
    conv_lhs => rw [core.shape, freshSeed]
    have countKeep : plain.count = input.count := by
      have frame := congrArg parse.Input.count core.shape
      exact frame
    rw [termKeep, envKeep, rootKeep, countKeep]
  obtain ⟨cached, fps⟩ := core.caches loaded.initialContext
  have undo : BootstrapViewUndoClear plain :=
    ⟨registry.modulesUndo, registry.namesUndo, replay.artifactReads.2.2 start.artifactUndo, copies.copiesUndo,
      copies.routesUndo, ownerUndo⟩
  have live : EnvOK plain.t plain.env synthetic.Context.LIVE g₀.rows := by
    rw [termKeep, envKeep]
    exact loaded.live
  have partialShape : PartialShape plain.env := envKeep.symm ▸ loaded.partialShape
  have journalPlain : EnvJournaled plain.env (List.nil : List env.Environment) := envKeep.symm ▸ journal
  have writtenPlain : plain.env.written = none := envKeep.symm ▸ written
  refine ⟨rfl, toolchainEq, ⟨g₀.rows, List.nil⟩, ?_, ?_, ?_⟩
  · rw [rootShape]; cases isRoot <;> exact termsEq
  · rw [rootShape]; cases isRoot <;> exact namesEq
  · rw [rootShape]
    cases isRoot
    · exact bootstrapRepAfterViews made fresh hq₀ packed live partialShape views cached (FingerprintsValidFor.empty fps) journalPlain undo writtenPlain
    · have freshRoot : FreshLoadedFields init { plain with root := true } := by
        exact congrArg (fun s : parse.Input => {s with root := true}) fresh
      have rootUndo : BootstrapViewUndoClear {plain with root := true} :=
        ⟨undo.modules, undo.ordinals, undo.artifacts, undo.copies, undo.copyOf, undo.owners⟩
      exact bootstrapRepAfterViews made freshRoot hq₀ (bootstrapRootPacked packed) live partialShape
        (bootstrapRootViews views) cached (FingerprintsValidFor.empty fps) journalPlain rootUndo writtenPlain

end

end Layered.Stateful
