import Layered.Check.ModuleImportBridge
import Layered.Check.ModuleDeclareFacts
import LeapRefinement.EndStatement.ModulePlans
import LeapRefinement.EndStatement.ModuleSources
import ModuleTheory.ReplayDelta

/-!
# End-to-end semantic import bridge: `ReceiverAt` + `ExternalBytesEq` + `module_arms` → `ReplayEq`

Packages the M4 import coverage bridge (`ideas/kernel-soundness/module-interface.md`,
"Evidence plans, external sources and replay" & "Source and overlap equations"):
1. `ReaderBinds.replayed_cells_eq_after` and `ReceiverLocalAt.block_row_cells`, proving that every
   replayed local block row carries `artifactCells l.after`.
2. `SectionSource`, `ExternalBytesEq` over `PrefixFamily` (`EndStatement/ModuleSources.lean`)
   and the wire-view projections (`ModuleWireView.lean`), plus `writer_eligible_records_eq` and
   `writer_eligible_externalBytesEq` linking `Eligible w a` (`EndStatement/ModulePlans.lean`)
   and `WriterAt` (`ModuleReturns.lean`).
3. `externalBytesEq_local_rowPlaced` and `externalBytesEq_block_itemPlaced`, deriving `RowPlaced`
   and `ItemPlaced` directly from `ExternalBytesEq` and `ReceiverAt` (via `ModuleWireView` and
   `ModuleImportBridge`).
4. `PlacedDelta`, `AboveSeedExtendsByPlacedDelta`, `SameSeed`, `Placed`, and `ReplayEq`,
   including exact `RecAllowed` preservation, `DefeqR`/`TypeEqR` transport for arbitrary
   `HeadRuleSet`s (`MapsToHeadRen`), and non-order-preserving `DeltaEntries` / `HeadRen`
   transport (`replay_delta_envMap_sound`).
5. `import_section_placed_of_externalBytesEq` and `import_section_replayEq`, deriving `Placed`,
   `PlacedDelta`, `AboveSeedExtendsByPlacedDelta`, and multi-node `ReplayEq` from `ReceiverAt`,
   `ExternalBytesEq` / eligible `WriterAt`, and `ModuleTheory.module_arms`.
-/

set_option autoImplicit false

open CategoryTheory Aeneas Aeneas.Std Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Leap.Refinement.Models Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Session Layered.Terms Layered.Check

namespace Layered.Check.ModuleCodec

/-! ### 1. Receiver cells agreement between `call.replayed` and `after` -/

/-- The two closing artifact checkpoints after an idle replay leave `t` and `env.name_keys`
unchanged, so `artifactCells call.replayed = artifactCells after`. -/
theorem ReaderBinds.replayed_cells_eq_after {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) :
    artifactCells call.replayed = artifactCells after := by
  obtain ⟨_, _, effective, opened, mask, active⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨declarations, trace, order, _, _⟩ := call.replayed_rows opened
  obtain ⟨_, inactive, jobs, pending, batch, _, _, _⟩ :=
    call.close_payload_rows arc mapErrOk opened mask active trace order
  obtain ⟨replayJobs, replayPending, replayBatch⟩ := call.replay_idle arc mapErrOk table unmasked
  obtain ⟨flushed1, hFlush1, hT1, hKeys1⟩ := artifact_commit_cells_eq arc call.closeModule
  have hIdle1 := flush_idle mapErr mapErrOk replayJobs replayPending replayBatch hFlush1
  let publishing := { call.closed with views := { call.closed.views with artifacts := call.publish.registry } }
  obtain ⟨flushed2, hFlush2, hT2, hKeys2⟩ := artifact_commit_cells_eq (before := publishing) arc call.publish.close
  have hIdle2 := flush_idle mapErr mapErrOk (inp := publishing) jobs pending batch hFlush2
  have hT : after.t = call.replayed.t := hT2.trans (hIdle2.1.trans (hT1.trans hIdle1.1))
  have hKeys : after.env.name_keys = call.replayed.env.name_keys :=
    hKeys2.trans ((congrArg env.Environment.name_keys hIdle2.2.1).trans
      (hKeys1.trans (congrArg env.Environment.name_keys hIdle1.2.1)))
  unfold artifactCells
  rw [hT, hKeys]

/-- Every replayed local row of a returning acquisition carries `rr.cells = artifactCells l.after`. -/
theorem ReceiverLocalAt.block_row_cells {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = [])
    {rr : ReplayRow Nat} (hIn : rr ∈ l.blocks.flatMap (·.rows)) :
    rr.cells = artifactCells l.after := by
  rw [l.localBlocks] at hIn
  exact (replayBlocks_row_cells _ _ _ _ _ _ rr hIn).trans
    (l.bind.replayed_cells_eq_after arc mapErr mapErrOk l.preRows unmasked)

/-! ### 2. Section sources, `ExternalBytesEq`, and eligible writers -/

/-- A logical section source (`ideas/kernel-soundness/module-interface.md`, "Source and overlap
equations"), packaging its completed world, cells, local/dependency domains, source placements,
row projections, block partition, qualified dependency identities, prefix family, axiom ledger,
and independently decoded wire records. -/
structure SectionSource where
  world : TWorld
  cells : Cells Nat
  localDomain : RowAddress → Prop
  depDomain : RowAddress → Prop
  sourcePlacement : RowAddress → Option Placement
  atRow : RowAddress → Option (PlacedRow Nat)
  localBlocks : List (List RowAddress)
  dependencies : List SectionId
  prefixes : PrefixFamily world localBlocks
  ledger : List ModuleAxiom
  formatFields : SectionRecords

/-- Role coordinate assigned to `addr` in `S.world` through `S.sourcePlacement`. -/
def SectionSource.role (S : SectionSource) (addr : RowAddress) :
    Option (RoleCoord (ζ := S.world.ζ)) :=
  (S.sourcePlacement addr).bind S.world.coord

/-- `WireSourceAt S recs srcN srcD srcL srcT`: the source `S` projects the decoded section
`recs` via `wireLevelView`, `wireNodeView`, and `wireRowView` on every self-slot level/term
record and every local address `addr` (indexed at `recs.payload[addr.index]?`). -/
def WireSourceAt (S : SectionSource) (recs : SectionRecords)
    (srcN srcD srcL srcT : WireRow → Nat) : Prop :=
  S.formatFields = recs ∧
  S.dependencies =
    recs.manifest.direct.map (fun d => ⟨d.1, recs.manifest.toolchain, d.2⟩) ++
    recs.manifest.sparse.map (fun d => ⟨d.1, recs.manifest.toolchain, d.2⟩) ∧
  S.localBlocks.length = recs.directory.length ∧
  (∀ addr, S.localDomain addr ↔ ∃ blk ∈ S.localBlocks, addr ∈ blk) ∧
  (∀ (w : WireRow) (lvRec : LevelRec),
    w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
    recs.levels[w.index.toNat]? = some lvRec →
    S.cells.level (srcL w) = some (wireLevelView srcN srcL lvRec)) ∧
  (∀ (w : WireRow) (tmRec : TermRec),
    w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
    recs.terms[w.index.toNat]? = some tmRec →
    S.cells.node (srcT w) = some (wireNodeView srcD srcL srcT tmRec)) ∧
  (∀ addr, S.localDomain addr →
    ∃ (rec : PayloadRec) (sr : PlacedRow Nat) (srcName : Nat),
      recs.payload[addr.index]? = some rec ∧
      S.atRow addr = some sr ∧
      S.sourcePlacement addr = some sr.occ ∧
      sr.cells = S.cells ∧
      sr.row = wireRowView srcName srcN srcD srcL srcT rec ∧
      sr.safeRecord = decide sr.row.Safe ∧
      (if sr.safeRecord then (S.role addr).isSome else S.role addr = none))

/-- `ExternalBytesEq a S` (`ideas/kernel-soundness/module-interface.md:610–616`): the bytes of
acquisition `a` independently decode to `recs` realizing `WireSourceAt S recs`. -/
def ExternalBytesEq {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (a : Acq p) (S : SectionSource) : Prop :=
  ∃ (recs : SectionRecords) (srcN srcD srcL srcT : WireRow → Nat),
    decodeSection a.bytes = some recs ∧ WireSourceAt S recs srcN srcD srcL srcT

/-- On a returning acquisition (`ReceiverAt I a`), `ExternalBytesEq a S` forces `S.formatFields`
to equal the receiver's independently decoded `SectionRecords`. -/
theorem ExternalBytesEq.records_eq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (recv : ReceiverAt I a) {S : SectionSource} (hExt : ExternalBytesEq a S) :
    S.formatFields = recv.localReturn.records := by
  obtain ⟨recs, _, _, _, _, hDec, hWire⟩ := hExt
  have hEq : recs = recv.localReturn.records :=
    Option.some.inj (hDec.symm.trans recv.localReturn.decoded)
  exact hWire.1.trans hEq

/-- An eligible earlier publication (`Eligible w a`) shares the exact decoded `SectionRecords`
with the returning acquisition `ReceiverAt I a`. -/
theorem writer_eligible_records_eq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {w : Product p} {a : Acq p}
    (hElig : Eligible w a) (writer : WriterAt I w) (recv : ReceiverAt I a) :
    writer.records = recv.localReturn.records := by
  have hBytes : w.value.bytes = a.value.bytes := hElig.2.1
  have hDec : decodeSection a.value.bytes = some writer.records := hBytes ▸ writer.decoded
  exact Option.some.inj (hDec.symm.trans recv.localReturn.decoded)

/-- Any `SectionSource` projecting an eligible writer `w`'s decoded section satisfies
`ExternalBytesEq a S` for acquisition `a` (`w.bytes = a.bytes`). -/
theorem writer_eligible_externalBytesEq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {w : Product p} {a : Acq p}
    (hElig : Eligible w a) (writer : WriterAt I w) {S : SectionSource}
    (hWriterSrc : ∃ srcN srcD srcL srcT, WireSourceAt S writer.records srcN srcD srcL srcT) :
    ExternalBytesEq a S := by
  obtain ⟨srcN, srcD, srcL, srcT, hWire⟩ := hWriterSrc
  exact ⟨writer.records, srcN, srcD, srcL, srcT, hElig.2.1 ▸ writer.decoded, hWire⟩

/-! ### 3. Deriving `RowPlaced` and `ItemPlaced` directly from `ExternalBytesEq` -/

/-- A relocation `ρ : Reloc` aligning a source's wire-table interpretations `(srcN, srcD, srcL, srcT)`
with the receiver's `resolveWire`, local declaration names, and imported dependency levels/terms. -/
structure SourceReloc {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (recv : ReceiverAt I a) (S : SectionSource)
    (srcN srcD srcL srcT : WireRow → Nat) where
  ρ : Reloc
  hName : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Names w =
    ρ.name (srcN w)
  hDecl : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Declarations w =
    ρ.decl (srcD w)
  hLevel : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Levels w =
    ρ.level (srcL w)
  hTerm : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Terms w =
    ρ.node (srcT w)
  hLocalName : ∀ addr sr, S.localDomain addr → S.atRow addr = some sr →
    ∀ native : env.Decl, recv.localReturn.declarations.flatten[addr.index]? = some native →
      native.name.val = ρ.decl sr.row.name
  hImpLevel : ∀ (w : WireRow) (k : U32),
    w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
    WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Levels w k →
    LevelsPlaced S.cells (artifactCells recv.localReturn.after) ρ (srcL w)
  hImpTerm : ∀ (w : WireRow) (k : U32),
    w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
    WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Terms w k →
    TreePlaced S.cells (artifactCells recv.localReturn.after) ρ (srcT w)

private theorem wireRowView_name (srcName : Nat) (srcN srcD srcL srcT : WireRow → Nat)
    (rec : PayloadRec) :
    (wireRowView srcName srcN srcD srcL srcT rec).name = srcName := rfl

/-- **Direct `RowPlaced` from `ExternalBytesEq` and `ReceiverAt`:**
for every local address `addr` (`S.localDomain addr`), every source row `S.atRow addr = some sr`,
and every receiver row `rr ∈ recv.localReturn.blocks.flatMap (·.rows)` placed at
`recv.placement.place addr = some rr.atReceiver`, `RowPlaced sr.cells rr.cells rel.ρ sr.row rr.installed`
is derived directly via `external_source_section_row_placed`. -/
theorem externalBytesEq_local_rowPlaced {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (recv : ReceiverAt I a) {S : SectionSource}
    {srcN srcD srcL srcT : WireRow → Nat}
    (hWire : WireSourceAt S recv.localReturn.records srcN srcD srcL srcT)
    (rel : SourceReloc recv S srcN srcD srcL srcT)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    (hLocalDom : ∀ addr, S.localDomain addr ↔
      (localDirectoryMember recv.localReturn.sectionId recv.localReturn.layout addr).isSome)
    {addr : RowAddress} (hLoc : S.localDomain addr)
    {sr : PlacedRow Nat} (hAtRow : S.atRow addr = some sr)
    {rr : ReplayRow Nat} (hIn : rr ∈ recv.localReturn.blocks.flatMap (·.rows))
    (hPlace : recv.placement.place addr = some rr.atReceiver) :
    RowPlaced sr.cells rr.cells rel.ρ sr.row rr.installed := by
  let l := recv.localReturn
  have hTypes : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty :=
    fun key row h => preInput.types key row ((env_get_rows l.preRows key row).mpr h)
  obtain ⟨_, _, _, _, hSrcLv, hSrcTm, hLocal⟩ := hWire
  obtain ⟨rec, sr', srcName, hRecAt, hAtRow', _, hCells', hRowView, _, _⟩ := hLocal addr hLoc
  have hSrEq : sr = sr' := Option.some.inj (hAtRow.symm.trans hAtRow')
  subst hSrEq
  obtain ⟨⟨ordinal, member⟩, hMem⟩ := Option.isSome_iff_exists.mp ((hLocalDom addr).mp hLoc)
  obtain ⟨row, hRowIn, _, _, _, _, _, _, hRowPlace, native, hNatAt, _, hRowInst⟩ :=
    recv.placement.onLocal addr ordinal member hMem
  have hRowEq : rr = row := by
    have hSameRec : rr.atReceiver = row.atReceiver :=
      Option.some.inj (hPlace.symm.trans hRowPlace)
    have hZipAligned : ∀ pair ∈ l.layout.zip l.declarations,
        pair.1.placed.length = pair.1.size.val ∧
        pair.1.placed.map (fun m => m.member.val) = List.range' 0 pair.1.size.val := by
      intro pair hPair
      have hBlkIn : pair.1 ∈ l.layout := (List.of_mem_zip hPair).1
      have hA := l.aligned pair.1 hBlkIn
      exact ⟨by
        have hLen := congrArg List.length hA.2.1
        simpa only [List.length_map, List.length_range'] using hLen, hA.2.1⟩
    rw [l.localBlocks] at hIn hRowIn
    exact replayBlocks_atReceiver_unique _ _ _ _ 0 _ rr row hZipAligned hIn hRowIn hSameRec
  subst hRowEq
  have hCellsEq : rr.cells = artifactCells l.after :=
    l.block_row_cells arc mapErr mapErrOk unmasked hRowIn
  have hNameAt : ∀ nat : env.Decl, l.declarations.flatten[addr.index]? = some nat →
      nat.name.val = rel.ρ.decl srcName := by
    intro nat hNat
    have hEq := rel.hLocalName addr sr hLoc hAtRow nat hNat
    rwa [hRowView, wireRowView_name] at hEq
  obtain ⟨native', hNatAt', _, hPlaced⟩ :=
    external_source_section_row_placed l arc mapErr mapErrOk preInput.ready unmasked
      preInput.universes hTypes hRecAt hRowView rel.hName rel.hDecl rel.hLevel rel.hTerm
      hNameAt (fun w lvRec hS hL => hCells'.symm ▸ hSrcLv w lvRec hS hL)
      (fun w tmRec hS hT => hCells'.symm ▸ hSrcTm w tmRec hS hT)
      (fun w k hNe hR => hCells'.symm ▸ rel.hImpLevel w k hNe hR)
      (fun w k hNe hR => hCells'.symm ▸ rel.hImpTerm w k hNe hR)
  have hSameNat : native = native' := Option.some.inj (hNatAt.symm.trans hNatAt')
  rw [hCellsEq, hRowInst, hSameNat]
  exact hPlaced

private theorem externalBytesEq_block_pair {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {O : Origins Nat} {φ : Placement → Placement}
    {S : SectionSource} {srcItem : ModuleItem Nat} {blk : ReplayBlock Nat}
    (recv : ReceiverAt I a)
    {srcN srcD srcL srcT : WireRow → Nat}
    (hWire : WireSourceAt S recv.localReturn.records srcN srcD srcL srcT)
    (rel : SourceReloc recv S srcN srcD srcL srcT)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    (hBlkIn : blk ∈ recv.localReturn.blocks)
    (hLocalDom : ∀ addr, S.localDomain addr ↔
      (localDirectoryMember recv.localReturn.sectionId recv.localReturn.layout addr).isSome)
    (hBlkPair : List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
      S.localDomain rr.address ∧
      S.atRow rr.address = some sr ∧
      recv.placement.place rr.address = some rr.atReceiver ∧
      rr.atReceiver = φ sr.occ ∧
      O.org rr.atReceiver = O.org sr.occ ∧
      (decodeName id rr.cells rr.key).isSome)
      (srcItem.rows id) blk.rows) :
    List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
      ∃ (idx : Nat) (rec : PayloadRec) (srcName : Nat),
        recv.localReturn.records.payload[idx]? = some rec ∧
        sr.row = wireRowView srcName srcN srcD srcL srcT rec ∧
        sr.safeRecord = decide sr.row.Safe ∧
        rr.atReceiver = φ sr.occ ∧
        O.org rr.atReceiver = O.org sr.occ ∧
        rr.cells = artifactCells recv.localReturn.after ∧
        (decodeName id rr.cells rr.key).isSome ∧
        (∀ native : env.Decl, recv.localReturn.declarations.flatten[idx]? = some native →
          rr.installed = artifactRow native ∧ native.name.val = rel.ρ.decl srcName) ∧
        (∀ (w : WireRow) (lvRec : LevelRec),
          w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
          recv.localReturn.records.levels[w.index.toNat]? = some lvRec →
          sr.cells.level (srcL w) = some (wireLevelView srcN srcL lvRec)) ∧
        (∀ (w : WireRow) (tmRec : TermRec),
          w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
          recv.localReturn.records.terms[w.index.toNat]? = some tmRec →
          sr.cells.node (srcT w) = some (wireNodeView srcD srcL srcT tmRec)) ∧
        (∀ (w : WireRow) (k : U32),
          w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
          WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Levels w k →
          LevelsPlaced sr.cells (artifactCells recv.localReturn.after) rel.ρ (srcL w)) ∧
        (∀ (w : WireRow) (k : U32),
          w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
          WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Terms w k →
          TreePlaced sr.cells (artifactCells recv.localReturn.after) rel.ρ (srcT w)))
      (srcItem.rows id) blk.rows := by
  let l := recv.localReturn
  obtain ⟨_, _, _, _, hSrcLv, hSrcTm, hLocal⟩ := hWire
  have hZipAligned : ∀ pair ∈ l.layout.zip l.declarations,
      pair.1.placed.length = pair.1.size.val ∧
      pair.1.placed.map (fun m => m.member.val) = List.range' 0 pair.1.size.val := by
    intro pair hPair
    have hInL : pair.1 ∈ l.layout := (List.of_mem_zip hPair).1
    have hA := l.aligned pair.1 hInL
    exact ⟨by
      have hLen := congrArg List.length hA.2.1
      simpa only [List.length_map, List.length_range'] using hLen, hA.2.1⟩
  refine (List.forall₂_iff_get.mpr ⟨hBlkPair.length_eq, fun i hi₁ hi₂ => ?_⟩)
  have hRel := (List.forall₂_iff_get.mp hBlkPair).2 i hi₁ hi₂
  simp only [List.get_eq_getElem] at hRel ⊢
  obtain ⟨hLoc, hAtRow, hPlace, hOcc, hOrg, hDec⟩ := hRel
  obtain ⟨rec, sr', srcName, hRecAt, hAtRow', _, hCells', hRowView, hSafe, _⟩ :=
    hLocal (blk.rows[i]'hi₂).address hLoc
  have hSrEq : (srcItem.rows id)[i]'hi₁ = sr' := Option.some.inj (hAtRow.symm.trans hAtRow')
  have hRrIn : blk.rows[i]'hi₂ ∈ l.blocks.flatMap (·.rows) :=
    List.mem_flatMap.mpr ⟨blk, hBlkIn, List.getElem_mem hi₂⟩
  have hCellsEq : (blk.rows[i]'hi₂).cells = artifactCells l.after :=
    l.block_row_cells arc mapErr mapErrOk unmasked hRrIn
  obtain ⟨⟨ordinal, member⟩, hMem⟩ := Option.isSome_iff_exists.mp ((hLocalDom (blk.rows[i]'hi₂).address).mp hLoc)
  obtain ⟨row, hRowIn, _, _, _, _, _, _, hRowPlace, native0, hNat0, _, hRowInst⟩ :=
    recv.placement.onLocal (blk.rows[i]'hi₂).address ordinal member hMem
  have hRrEq : blk.rows[i]'hi₂ = row := by
    have hSameRec : (blk.rows[i]'hi₂).atReceiver = row.atReceiver := Option.some.inj (hPlace.symm.trans hRowPlace)
    rw [l.localBlocks] at hRrIn hRowIn
    exact replayBlocks_atReceiver_unique _ _ _ _ 0 _ (blk.rows[i]'hi₂) row hZipAligned hRrIn hRowIn hSameRec
  refine ⟨(blk.rows[i]'hi₂).address.index, rec, srcName, hRecAt,
    by rw [hSrEq]; exact hRowView, by simpa only [hSrEq] using hSafe,
    hOcc, hOrg, hCellsEq, hDec, ?_, ?_, ?_, ?_, ?_⟩
  · intro native hNat
    have hSameNat : native = native0 := Option.some.inj (hNat.symm.trans hNat0)
    have hNameEq := rel.hLocalName (blk.rows[i]'hi₂).address ((srcItem.rows id)[i]'hi₁) hLoc hAtRow native hNat
    rw [hSrEq, hRowView, wireRowView_name] at hNameEq
    exact ⟨by rw [hRrEq, hSameNat]; exact hRowInst, hNameEq⟩
  · intro w lvRec hS hL
    rw [hSrEq, hCells']
    exact hSrcLv w lvRec hS hL
  · intro w tmRec hS hT
    rw [hSrEq, hCells']
    exact hSrcTm w tmRec hS hT
  · intro w k hNe hR
    rw [hSrEq, hCells']
    exact rel.hImpLevel w k hNe hR
  · intro w k hNe hR
    rw [hSrEq, hCells']
    exact rel.hImpTerm w k hNe hR

/-- **Direct `ItemPlaced` & `RowPlaced` on a block from `ExternalBytesEq` and `ReceiverAt`:**
given a block `blk` paired with source item `srcItem` whose rows are `S.atRow` at `blk`'s local
addresses, constructs `ItemPlaced O φ srcItem (.replay blk)` and per-row `RowPlaced` directly
from `ExternalBytesEq` via `external_source_block_itemPlaced`. -/
theorem externalBytesEq_block_itemPlaced {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {O : Origins Nat} {φ : Placement → Placement}
    {S : SectionSource} {srcItem : ModuleItem Nat} {blk : ReplayBlock Nat}
    (recv : ReceiverAt I a)
    {srcN srcD srcL srcT : WireRow → Nat}
    (hWire : WireSourceAt S recv.localReturn.records srcN srcD srcL srcT)
    (rel : SourceReloc recv S srcN srcD srcL srcT)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    (hBlkIn : blk ∈ recv.localReturn.blocks)
    (hInj : Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)})
    (hSrcNodup : ((srcItem.rows id).map (·.occ)).Nodup)
    (hLocalDom : ∀ addr, S.localDomain addr ↔
      (localDirectoryMember recv.localReturn.sectionId recv.localReturn.layout addr).isSome)
    (hBlkPair : List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
      S.localDomain rr.address ∧
      S.atRow rr.address = some sr ∧
      recv.placement.place rr.address = some rr.atReceiver ∧
      rr.atReceiver = φ sr.occ ∧
      O.org rr.atReceiver = O.org sr.occ ∧
      (decodeName id rr.cells rr.key).isSome)
      (srcItem.rows id) blk.rows) :
    ItemPlaced O φ srcItem (.replay blk) ∧
    (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
      rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells rel.ρ sr.row rr.row) := by
  let l := recv.localReturn
  have hTypes : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty :=
    fun key row h => preInput.types key row ((env_get_rows l.preRows key row).mpr h)
  exact external_source_block_itemPlaced l arc mapErr mapErrOk preInput.ready unmasked
    preInput.universes hTypes rel.hName rel.hDecl rel.hLevel rel.hTerm hInj hSrcNodup
    (externalBytesEq_block_pair recv hWire rel arc mapErr mapErrOk unmasked hBlkIn hLocalDom hBlkPair)

/-- **Direct `TransportReady` from `ExternalBytesEq` and `ReceiverAt`:**
discharges all three of `ItemPlaced`, `RowPlaced`, and `RefsPlacedAt` automatically from
`WireSourceAt`, `SourceReloc`, and `PhysicalSectionPlacement` via `transportReady_of_receiver`. -/
noncomputable def externalBytesEq_transportReady {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {C : CaptureData Nat} {O : Origins Nat}
    {D : TDiagramM} {t₀ : ModuleCut Nat} {blk : ReplayBlock Nat} (ht₀ : D.inDom t₀)
    {S : SectionSource} (recv : ReceiverAt I a)
    {srcN srcD srcL srcT : WireRow → Nat}
    (hWire : WireSourceAt S recv.localReturn.records srcN srcD srcL srcT)
    (rel : SourceReloc recv S srcN srcD srcL srcT)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    (names : RegistryNamesDecode recv.localReturn.before)
    (hBlkIn : blk ∈ recv.localReturn.blocks)
    (hLocalDom : ∀ addr, S.localDomain addr ↔
      (localDirectoryMember recv.localReturn.sectionId recv.localReturn.layout addr).isSome)
    (h₀ : D.inDom (O.home₀ (O.orgRec (.replay blk))))
    (h₁ : D.inDom (O.home₁ (O.orgRec (.replay blk))))
    (certified : ∀ b', O.homeItem (O.orgRec (.replay blk)) = .replay b' → C.qualifiedReplay b' = true)
    (φ : Placement → Placement)
    (m : WMor (D.world _ h₀) (D.world t₀ ht₀) φ)
    (embed : OriginEmbedding id O (O.home₁ (O.orgRec (.replay blk))) (t₀.push (.replay blk)) φ)
    (rowsS : CutRowsWF id C (O.home₁ (O.orgRec (.replay blk))))
    (rowsT : CutRowsWF id C (t₀.push (.replay blk)))
    (matchS : QuotCapturesMatch C ((O.home₁ (O.orgRec (.replay blk))).rows id))
    (quotUnique : QuotUniqueAt id C (t₀.push (.replay blk)))
    (matchT : QuotCapturesMatch C ((t₀.push (.replay blk)).rows id))
    (memberRow : ∀ q occ sites keep, RetainedAt (O.homeItem (O.orgRec (.replay blk))) q occ sites keep →
      ∀ sig k, q.submittedSafe = true → q.submitted = .quotient sig k →
      ∃ r₀ ∈ (O.homeItem (O.orgRec (.replay blk))).rows id,
        r₀.occ = occ 0 ∧ ∃ tag, r₀.row.kind = .quotient tag)
    (capPlaced : ∀ r₀ ∈ (O.homeItem (O.orgRec (.replay blk))).rows id, ∀ tag,
      r₀.row.kind = .quotient tag → CapturePlaced C φ r₀.occ (φ r₀.occ))
    (cellsS : ∀ r ∈ (O.homeItem (O.orgRec (.replay blk))).rows id, InstalledCellsAgree C r)
    (cellsT : ∀ r ∈ (t₀.push (.replay blk)).rows id, InstalledCellsAgree C r)
    (params : ∀ r ∈ (ModuleItem.replay blk).rows id, r.row.params.Nodup)
    (axiomSites : ∀ r₀ ∈ (O.homeItem (O.orgRec (.replay blk))).rows id, r₀.safeRecord = true →
      r₀.row.kind = .axiomRow → ∀ r ∈ (ModuleItem.replay blk).rows id, r.occ = φ r₀.occ →
      TreePlaced (C.capture r₀.occ (axiomSite (O.homeItem (O.orgRec (.replay blk))))).cells
        (C.capture r.occ (axiomSite (.replay blk))).cells rel.ρ r₀.row.ty ∧
      RefsPlacedAt φ rel.ρ
        (capAt id C (O.home₀ (O.orgRec (.replay blk))) r₀.occ (axiomSite (O.homeItem (O.orgRec (.replay blk)))))
        (capAt id C t₀ r.occ (axiomSite (.replay blk)))
        (TreeDeclOperand (C.capture r₀.occ (axiomSite (O.homeItem (O.orgRec (.replay blk))))).cells r₀.row.ty)
        (TreeSpelling (C.capture r₀.occ (axiomSite (O.homeItem (O.orgRec (.replay blk))))).cells r₀.row.ty))
    (reservedSites : ∀ (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
      (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))) (Wt₁ : TWorld)
      (extt : (D.world t₀ ht₀).E.as ⟶ Wt₁.E.as) (m₁ : WMor (D.world _ h₁) Wt₁ φ),
      BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds → ExtAt m exts addeds Wt₁ extt m₁ →
      ∀ o site, Demanded id C (t₀.push (.replay blk)) o site →
      (Demanded id C t₀ o site ∧ ∀ k ∈ Leap.ModuleTheory.reservedNames,
        (TWorld.chkAt Wt₁ (capAt id C (t₀.push (.replay blk)) o site)).support k =
        (TWorld.chkAt (D.world t₀ ht₀) (capAt id C t₀ o site)).support k) ∨
      (∃ o₀ site₀, Demanded id C (O.home₁ (O.orgRec (.replay blk))) o₀ site₀ ∧ ∀ k ∈ Leap.ModuleTheory.reservedNames,
        (TWorld.chkAt Wt₁ (capAt id C (t₀.push (.replay blk)) o site)).support k =
        ((TWorld.chkAt (D.world _ h₁) (capAt id C (O.home₁ (O.orgRec (.replay blk))) o₀ site₀)).support k).map φ) ∨
      Reserved Wt₁ (TWorld.chkAt Wt₁ (capAt id C (t₀.push (.replay blk)) o site)))
    (hInj : Set.InjOn φ {o | o ∈ ((O.homeItem (O.orgRec (.replay blk))).rows id).map (·.occ)})
    (hBlkPair : List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
      S.localDomain rr.address ∧
      S.atRow rr.address = some sr ∧
      recv.placement.place rr.address = some rr.atReceiver ∧
      rr.atReceiver = φ sr.occ ∧
      O.org rr.atReceiver = O.org sr.occ ∧
      (decodeName id rr.cells rr.key).isSome)
      ((O.homeItem (O.orgRec (.replay blk))).rows id) blk.rows)
    (hDeclPlaced : ∀ sr ∈ (O.homeItem (O.orgRec (.replay blk))).rows id,
      ∀ rr ∈ (ModuleItem.replay blk).rows id, rr.occ = φ sr.occ →
      ∀ site, RowReadSite.InRow sr.row site →
      ∀ (w : WireRow) (key : U32) (addr : RowAddress) (occ : Placement),
        WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Declarations w key →
        recv.placement.place addr = some occ →
        ∀ o, resolveAt (capAt id C (O.home₁ (O.orgRec (.replay blk))) sr.occ (.installed site)) (srcD w) = some o →
          resolveAt (capAt id C (t₀.push (.replay blk)) rr.occ (.installed (RowReadSite.reloc rel.ρ site))) key.val = some (φ o))
    (hSupport : ∀ sr ∈ (O.homeItem (O.orgRec (.replay blk))).rows id,
      ∀ rr ∈ (ModuleItem.replay blk).rows id, rr.occ = φ sr.occ →
      ∀ site, RowReadSite.InRow sr.row site →
      ∀ s o, (s ∈ natLitNames ∨ s ∈ strLitNames) →
        supportAt (capAt id C (O.home₁ (O.orgRec (.replay blk))) sr.occ (.installed site)) s = some o →
        supportAt (capAt id C (t₀.push (.replay blk)) rr.occ (.installed (RowReadSite.reloc rel.ρ site))) s = some (φ o))
    (hImpRefs : ∀ sr ∈ (O.homeItem (O.orgRec (.replay blk))).rows id,
      ∀ rr ∈ (ModuleItem.replay blk).rows id, rr.occ = φ sr.occ →
      ∀ site, RowReadSite.InRow sr.row site →
      ∀ (w : WireRow) (k : U32),
        w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
        WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Terms w k →
        RefsPlacedAt φ rel.ρ
          (capAt id C (O.home₁ (O.orgRec (.replay blk))) sr.occ (.installed site))
          (capAt id C (t₀.push (.replay blk)) rr.occ (.installed (RowReadSite.reloc rel.ρ site)))
          (TreeDeclOperand sr.cells (srcT w)) (TreeSpelling sr.cells (srcT w))) :
    TransportReady D C O t₀ (.replay blk) ht₀ :=
  transportReady_of_receiver ht₀ recv arc mapErr mapErrOk preInput unmasked names
    h₀ h₁ certified φ rel.ρ m embed rowsS rowsT matchS quotUnique matchT
    memberRow capPlaced cellsS cellsT params axiomSites reservedSites
    rel.hName rel.hDecl rel.hLevel rel.hTerm hInj
    (externalBytesEq_block_pair recv hWire rel arc mapErr mapErrOk unmasked hBlkIn hLocalDom hBlkPair)
    hDeclPlaced hSupport hImpRefs

/-! ### 4. Seed agreement and composed extensions across a placed chain -/

/-- Two theory worlds share the exact same private seed environment and seed arrow from `punitEnv`
(`ideas/kernel-soundness/module-interface.md:841`). -/
def SameSeed (V W : TWorld) : Prop :=
  W.ζseed = V.ζseed ∧ HEq W.seedEnv V.seedEnv ∧ HEq W.seedFromPUnit V.seedFromPUnit

theorem SameSeed.of_env {V W : TWorld} (hζ : W.ζseed = V.ζseed) (hE : HEq W.seedEnv V.seedEnv) :
    SameSeed V W := by
  refine ⟨hζ, hE, ?_⟩
  rcases V with ⟨ζs₁, _, E₁, _, s₁, _, _, _, _, _⟩
  rcases W with ⟨ζs₂, _, E₂, _, s₂, _, _, _, _, _⟩
  dsimp only at hζ hE ⊢
  subst hζ
  cases eq_of_heq hE
  exact heq_of_eq (envPrefix_eq s₂ s₁)

theorem SameSeed.refl (W : TWorld) : SameSeed W W := ⟨rfl, HEq.rfl, HEq.rfl⟩

theorem SameSeed.trans {U V W : TWorld} (h₁ : SameSeed U V) (h₂ : SameSeed V W) :
    SameSeed U W :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

/-- Compose a chain of single-step environment extensions `(W j.castSucc).E.as ⟶ (W j.succ).E.as`
into one environment-prefix morphism `(W 0).E.as ⟶ (W (Fin.last k)).E.as` (the identity for `k = 0`). -/
def composeWorldExt : ∀ {k : Nat} (W : Fin (k + 1) → TWorld)
    (_ : ∀ j : Fin k, (W j.castSucc).E.as ⟶ (W j.succ).E.as),
    (W 0).E.as ⟶ (W (Fin.last k)).E.as
  | 0, _, _ => Env.Prefix.refl
  | _ + 1, W, ext =>
    Env.Prefix.trans
      (composeWorldExt (fun j => W j.castSucc) (fun j => ext j.castSucc))
      (ext (Fin.last _))

private theorem world_eq_of_cut_eq (D : TDiagramM) {c₁ c₂ : ModuleCut Nat}
    (h : c₁ = c₂) (h₁ : D.inDom c₁) (h₂ : D.inDom c₂) :
    D.world c₁ h₁ = D.world c₂ h₂ := by
  subst h; rfl

private theorem eqRec_heq {α : Sort _} {P : α → Sort _} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private theorem envPrefix_sigs_trans {ζ₁ ζ₂ ζ₃ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
    (p : Env.Prefix E₁ E₂) (q : Env.Prefix E₂ E₃) :
    (Env.Prefix.trans p q).sigs = Sigs.Prefix.trans p.sigs q.sigs := by
  induction q with
  | refl => rfl
  | step q ih =>
    change Sigs.Prefix.step (Env.Prefix.trans p q).sigs = Sigs.Prefix.step (Sigs.Prefix.trans p.sigs q.sigs)
    rw [ih]

private theorem envPrefix_trans_heq {ζ₀ ζ₁ ζ₂ ζ₃ : Sigs}
    {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
    (hζ : ζ₁ = ζ₀) (hE : HEq E₁ E₀)
    (p : Env.Prefix E₀ E₂) (q : Env.Prefix E₁ E₂) (hpq : HEq p q)
    (r : Env.Prefix E₂ E₃) :
    HEq (Env.Prefix.trans p r) (Env.Prefix.trans q r) := by
  subst hζ
  cases eq_of_heq hE
  cases eq_of_heq hpq
  exact HEq.rfl

private theorem imported_append_eq (t : ModuleCut Nat) (xs ys : List (ReplayBlock Nat)) :
    t.imported (xs ++ ys) = (t.imported xs).imported ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons b bs ih => exact ih (t.push (.replay b))

private theorem isPrefix_trans_eq {a b c : ModuleCut Nat} (h1 : a.IsPrefix b) (h2 : b.IsPrefix c) :
    a.IsPrefix c := by
  induction h2 with
  | refl => exact h1
  | push x _ ih => exact .push x ih

private theorem imported_isPrefix_eq (t : ModuleCut Nat) (bs : List (ReplayBlock Nat)) :
    t.IsPrefix (t.imported bs) := by
  induction bs generalizing t with
  | nil => exact .refl t
  | cons b bs ih => exact isPrefix_trans_eq (.push (.replay b) (.refl t)) (ih (t.push (.replay b)))

private theorem roleCoord_map_trans_eq {ζ₁ ζ₂ ζ₃ : Sigs} (p : ζ₁ ⟶ ζ₂) (q : ζ₂ ⟶ ζ₃)
    (rc : RoleCoord (ζ := ζ₁)) :
    (rc.map p).map q = rc.map (Sigs.Prefix.trans p q) := by
  cases rc <;> simp [RoleCoord.map, head_map_trans]

/-- Composing a chain of `BindingsExtendT` steps preserves the private seed, equates the composed
above-seed arrow to `(W (Fin.last k)).aboveSeed`, and transports every coordinate of `W 0` along
the composed signature prefix. -/
theorem composeWorldExt_props {k : Nat} (W : Fin (k + 1) → TWorld)
    (ext : ∀ j : Fin k, (W j.castSucc).E.as ⟶ (W j.succ).E.as)
    (steps : ∀ j : Fin k, ∃ added, BindingsExtendT (W j.castSucc) (W j.succ) (ext j) added) :
    SameSeed (W 0) (W (Fin.last k)) ∧
    HEq (Env.Prefix.trans (W 0).aboveSeed (composeWorldExt W ext)) (W (Fin.last k)).aboveSeed ∧
    (∀ o rc₀, (W 0).coord o = some rc₀ →
      (W (Fin.last k)).coord o = some (rc₀.map (composeWorldExt W ext).sigs)) := by
  induction k with
  | zero =>
    refine ⟨SameSeed.refl _, ?_, ?_⟩
    · have hId : Env.Prefix.trans (W 0).aboveSeed Env.Prefix.refl = (W 0).aboveSeed :=
        envPrefix_eq _ _
      exact heq_of_eq hId
    · intro o rc₀ h
      change (W 0).coord o = some (rc₀.map Sigs.Prefix.refl)
      simpa only [roleCoord_map_refl] using h
  | succ n ih =>
    let W' : Fin (n + 1) → TWorld := fun j => W j.castSucc
    let ext' : ∀ j : Fin n, (W' j.castSucc).E.as ⟶ (W' j.succ).E.as := fun j => ext j.castSucc
    obtain ⟨hSeed₁, hAbove₁, hCoord₁⟩ := ih W' ext' (fun j => steps j.castSucc)
    obtain ⟨_, hLast⟩ := steps (Fin.last n)
    have hSeed₂ : SameSeed (W (Fin.last n).castSucc) (W (Fin.last (n + 1))) :=
      SameSeed.of_env hLast.1 hLast.2.1
    refine ⟨hSeed₁.trans hSeed₂, ?_, ?_⟩
    · have hStepAbove :
          HEq (Env.Prefix.trans (W (Fin.last n).castSucc).aboveSeed (ext (Fin.last n)))
              (W (Fin.last (n + 1))).aboveSeed := hLast.2.2.1
      have hAssoc :
          Env.Prefix.trans (W 0).aboveSeed
            (Env.Prefix.trans (composeWorldExt W' ext') (ext (Fin.last n))) =
          Env.Prefix.trans (Env.Prefix.trans (W 0).aboveSeed (composeWorldExt W' ext'))
            (ext (Fin.last n)) :=
        envPrefix_eq _ _
      have hMid := envPrefix_trans_heq hSeed₁.1 hSeed₁.2.1
        (Env.Prefix.trans (W 0).aboveSeed (composeWorldExt W' ext'))
        (W (Fin.last n).castSucc).aboveSeed hAbove₁ (ext (Fin.last n))
      exact (heq_of_eq hAssoc).trans (hMid.trans hStepAbove)
    · intro o rc₀ h0
      have hMid := hCoord₁ o rc₀ h0
      have hEnd := hLast.2.2.2.1 o _ hMid
      have hEq := (roleCoord_map_trans_eq (composeWorldExt W' ext').sigs (ext (Fin.last n)).sigs rc₀).trans
        (congrArg (fun s => RoleCoord.map s rc₀) (envPrefix_sigs_trans (composeWorldExt W' ext') (ext (Fin.last n))).symm)
      exact hEnd.trans (congrArg some hEq)

/-- Transport an environment prefix across world equalities `V₀ = V` and `W₀ = W`. -/
def transportWorldExt {V₀ W₀ V W : TWorld} (hV : V₀ = V) (hW : W₀ = W)
    (ext : V₀.E.as ⟶ W₀.E.as) : V.E.as ⟶ W.E.as :=
  hV ▸ hW ▸ ext

/-! ### 5. `PlacedDelta`, `AboveSeedExtendsByPlacedDelta`, `Placed`, and `ReplayEq` -/

/-- `PlacedDelta` (`ideas/kernel-soundness/module-interface.md:671–694`): connects a section source
`S` and returning acquisition `recv` from receiver pre-world `V` to post-world `W`, carrying:
- prefix worlds `recvWorld : Fin (k + 1) → TWorld` with `recvWorld 0 = V` and `recvWorld last = W`,
- prefix morphisms `mor j : WMor (S.prefixes.atPrefix j) (recvWorld j) place` and `finalMor`,
- per-block receiver extensions and `ExtAt` squares (with `StepSquare`),
- row placement (`RowPlaced`), exact role option agreement (`roles`),
- exact `RecAllowed` preservation at every prefix `j`,
- `DefeqR` and `TypeEqR` transport for arbitrary `HeadRuleSet`s (`MapsToHeadRen`), and
- predecessor and added safe axiom ledger preservation. -/
structure PlacedDelta {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (S : SectionSource) (recv : ReceiverAt I a) (V W : TWorld)
    (φ_addr : RowAddress → Option Placement) where
  shape : recv.localReturn.blocks.length = S.localBlocks.length
  recvWorld : Fin (S.localBlocks.length + 1) → TWorld
  first : recvWorld 0 = V
  last : recvWorld (Fin.last S.localBlocks.length) = W
  place : Placement → Placement
  placeAgrees : ∀ addr o_s o_r,
    S.sourcePlacement addr = some o_s → φ_addr addr = some o_r → place o_s = o_r
  mor : ∀ j, WMor (S.prefixes.atPrefix j) (recvWorld j) place
  finalMor : WMor S.world W place
  receiverExtensions : ∀ j : Fin S.localBlocks.length,
    (recvWorld j.castSucc).E.as ⟶ (recvWorld j.succ).E.as
  step : ∀ j : Fin S.localBlocks.length,
    ExtAt (mor j.castSucc) (S.prefixes.extension j) (S.prefixes.addedRoles j)
      (recvWorld j.succ) (receiverExtensions j) (mor j.succ)
  rows : ∀ addr o_r, φ_addr addr = some o_r →
    ∀ sr rr, S.atRow addr = some sr →
      rr ∈ recv.localReturn.blocks.flatMap (·.rows) → rr.atReceiver = o_r →
      ∃ ρ : Reloc, RowPlaced sr.cells rr.cells ρ sr.row rr.installed
  roles : ∀ addr o_r, φ_addr addr = some o_r →
    W.coord o_r = (S.role addr).map (roleCoordMapHead finalMor.ρ)
  recAllowed : ∀ j {ι : IndSig} (η : Head (S.prefixes.atPrefix j).ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ),
    ((recvWorld j).E.get ((mor j).ρ.apply η)).block.RecAllowed ls v ↔
      ((S.prefixes.atPrefix j).E.get η).block.RecAllowed ls v
  defeqR_transport : ∀ {K₁ : HeadRuleSet S.world.ζ} {K₂ : HeadRuleSet W.ζ},
    MapsToHeadRen K₁ finalMor.ρ K₂ →
    ∀ {ℓ n} {Γ : Metalean.Ctx S.world.ζ ℓ 0 n} {e₁ e₂ t : Expr S.world.ζ ℓ n},
      DefeqR S.world.E K₁ Γ e₁ e₂ t →
      DefeqR W.E K₂ (Γ.mapHead finalMor.ρ) (e₁.mapHead finalMor.ρ)
        (e₂.mapHead finalMor.ρ) (t.mapHead finalMor.ρ)
  typeEqR_transport : ∀ {K₁ : HeadRuleSet S.world.ζ} {K₂ : HeadRuleSet W.ζ},
    MapsToHeadRen K₁ finalMor.ρ K₂ →
    ∀ {ℓ n} {Γ : Metalean.Ctx S.world.ζ ℓ 0 n} {A B : Expr S.world.ζ ℓ n},
      TypeEqR S.world.E K₁ Γ A B →
      TypeEqR W.E K₂ (Γ.mapHead finalMor.ρ) (A.mapHead finalMor.ρ) (B.mapHead finalMor.ρ)
  ledgerPreserved : ∀ (ext : V.E.as ⟶ W.E.as) (nl : Nat)
    (η : Head V.ζ (.const .axiom nl)) (o : Placement),
    V.coord o = some (.const .axiom nl η) →
    W.coord o = some (.const .axiom nl (η.map ext.sigs))
  ledgerAdded : ∀ (addr : RowAddress) (o_r : Placement) (nl : Nat)
    (η : Head S.world.ζ (.const .axiom nl)),
    φ_addr addr = some o_r →
    S.role addr = some (.const .axiom nl η) →
    W.coord o_r = some (.const .axiom nl (finalMor.ρ.apply η))

/-- The composed receiver environment extension `V.E.as ⟶ W.E.as` of a `PlacedDelta`. -/
def PlacedDelta.composedExt {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {S : SectionSource} {recv : ReceiverAt I a} {V W : TWorld}
    {φ_addr : RowAddress → Option Placement}
    (d : PlacedDelta S recv V W φ_addr) : V.E.as ⟶ W.E.as :=
  transportWorldExt d.first d.last (composeWorldExt d.recvWorld d.receiverExtensions)

/-- `AboveSeedExtendsByPlacedDelta V W d` (`ideas/kernel-soundness/module-interface.md:640,651`):
`V` and `W` share the private seed and `W.aboveSeed` equals `V.aboveSeed` composed with
`d.composedExt` (which is the identity extension when the delta is empty). -/
def AboveSeedExtendsByPlacedDelta {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {S : SectionSource} {recv : ReceiverAt I a} {φ_addr : RowAddress → Option Placement}
    (V W : TWorld) (d : PlacedDelta S recv V W φ_addr) : Prop :=
  SameSeed V W ∧
  HEq (Env.Prefix.trans V.aboveSeed d.composedExt) W.aboveSeed ∧
  Env.Prefix.trans V.pre d.composedExt = W.pre

private theorem aboveSeed_of_world_eq {V₀ W₀ V W : TWorld}
    (hV : V₀ = V) (hW : W₀ = W) (ext : V₀.E.as ⟶ W₀.E.as)
    (hSeed : SameSeed V₀ W₀)
    (hAbove : HEq (Env.Prefix.trans V₀.aboveSeed ext) W₀.aboveSeed) :
    SameSeed V W ∧
    HEq (Env.Prefix.trans V.aboveSeed (transportWorldExt hV hW ext)) W.aboveSeed := by
  subst hV hW
  exact ⟨hSeed, hAbove⟩

/-- `StepSquare` (`ideas/kernel-soundness/module-interface.md:847–848`) at every block step `j` of
a `PlacedDelta`: mapping an old source head forward by `S.prefixes.extension j` and then across
`mor j.succ` agrees with mapping across `mor j.castSucc` and then forward by `receiverExtensions j`. -/
theorem PlacedDelta.stepSquare {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {S : SectionSource} {recv : ReceiverAt I a} {V W : TWorld}
    {φ_addr : RowAddress → Option Placement}
    (d : PlacedDelta S recv V W φ_addr) (j : Fin S.localBlocks.length)
    {sig : Sig} (η : Head (S.prefixes.atPrefix j.castSucc).ζ sig) :
    (d.mor j.succ).ρ.apply (η.map (S.prefixes.extension j).sigs) =
      ((d.mor j.castSucc).ρ.apply η).map (d.receiverExtensions j).sigs :=
  (d.step j).1 η

/-- Every `PlacedDelta` automatically satisfies `AboveSeedExtendsByPlacedDelta V W d`. -/
theorem PlacedDelta.aboveSeed_extends {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {S : SectionSource} {recv : ReceiverAt I a} {V W : TWorld}
    {φ_addr : RowAddress → Option Placement}
    (d : PlacedDelta S recv V W φ_addr) :
    AboveSeedExtendsByPlacedDelta V W d := by
  obtain ⟨hSeed, hAbove, _⟩ :=
    composeWorldExt_props d.recvWorld d.receiverExtensions (fun j => ⟨_, (d.step j).2.1⟩)
  obtain ⟨hS, hA⟩ := aboveSeed_of_world_eq d.first d.last
    (composeWorldExt d.recvWorld d.receiverExtensions) hSeed hAbove
  exact ⟨hS, hA, envPrefix_eq _ _⟩

/-- Arbitrary `DeltaEntries`, arbitrary (possibly non-order-preserving) `HeadRen`, and arbitrary
`HeadRuleSet` (`MapsToHeadRen`) transport over the receiver pre-world `V` of a `PlacedDelta`. -/
theorem PlacedDelta.transport_delta {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {S : SectionSource} {recv : ReceiverAt I a} {V W : TWorld}
    {φ_addr : RowAddress → Option Placement}
    (_d : PlacedDelta S recv V W φ_addr)
    (hVWF : EnvWF V.E)
    {ζ_dep ζ_src : Sigs} {E_dep : Env ζ_dep} {ρ : HeadRen ζ_dep V.ζ}
    (hMap : EnvMap E_dep V.E ρ) (hInj : ρ.Injective)
    (δ : DeltaEntries ζ_dep ζ_src) (hδ : DeltaWF E_dep δ) :
    let res := δ.transport ρ
    let δ' := res.2.1
    let ρ' := res.2.2
    let E_src := δ.apply E_dep
    let E_out := δ'.apply V.E
    DeltaWF V.E δ' ∧ EnvWF E_out ∧ EnvMap E_src E_out ρ' ∧ ρ'.Injective ∧
    (∀ {sig : Sig} (η : Head ζ_dep sig),
      ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv V.E).sigs) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {e₁ e₂ t : Expr ζ_src ℓ n},
        DefeqR E_src K₁ Γ e₁ e₂ t →
        DefeqR E_out K₂ (Γ.mapHead ρ') (e₁.mapHead ρ') (e₂.mapHead ρ') (t.mapHead ρ')) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {A B : Expr ζ_src ℓ n},
        TypeEqR E_src K₁ Γ A B →
        TypeEqR E_out K₂ (Γ.mapHead ρ') (A.mapHead ρ') (B.mapHead ρ')) ∧
    (∀ {ι : IndSig} (η : Head ζ_src (.inductive ι)) {ℓ : Nat}
      (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ),
      (E_out.get (ρ'.apply η)).block.RecAllowed ls v ↔
        (E_src.get η).block.RecAllowed ls v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := replay_delta_envMap_sound hVWF hMap δ hδ
  exact ⟨h1, h2, h3, h4 hInj, h5, h6, h7, h8⟩

/-- `Placed S recv V W` (`ideas/kernel-soundness/module-interface.md:634–640`):
the single injective placement map `recv.placement.place : RowAddress → Option Placement`
has domain `S.localDomain ∪ S.depDomain`, maps `S.localDomain` onto the newly installed
occurrences of `recv.localReturn.blocks`, maps `S.depDomain` to the installed dependency
registry occurrences, and admits a `PlacedDelta` satisfying `AboveSeedExtendsByPlacedDelta`. -/
structure Placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (S : SectionSource) (recv : ReceiverAt I a) (V W : TWorld) : Prop where
  domain : ∀ addr, (recv.placement.place addr).isSome ↔ S.localDomain addr ∨ S.depDomain addr
  injective : ∀ {x y o}, recv.placement.place x = some o → recv.placement.place y = some o → x = y
  installed : ∀ o,
    (∃ addr, S.localDomain addr ∧ recv.placement.place addr = some o) ↔
      ∃ row ∈ recv.localReturn.blocks.flatMap (·.rows), row.atReceiver = o
  dependencies : ∀ addr, S.depDomain addr →
    ∃ key o, DependencyDeclAt recv.localReturn.before recv.localReturn.bind.imports.direct.val addr key ∧
      recv.placement.place addr = some o ∧ recv.placement.byKey key = some o
  ordered : ∃ d : PlacedDelta S recv V W recv.placement.place, AboveSeedExtendsByPlacedDelta V W d

/-- A selected plan node for an acquisition `a`: either an eligible earlier writer publication
or an external root source satisfying `ExternalBytesEq a source`. -/
inductive SelectedNode {LaterOp : Type → Type} {p : EndPrefix LaterOp} (a : Acq p) where
  | external (source : SectionSource) (hExt : ExternalBytesEq a source)
  | writer (w : Product p) (hElig : Eligible w a) (source : SectionSource)
      (hExt : ExternalBytesEq a source)

def SelectedNode.source {LaterOp : Type → Type} {p : EndPrefix LaterOp} {a : Acq p} :
    SelectedNode a → SectionSource
  | .external s _ => s
  | .writer _ _ s _ => s

theorem SelectedNode.externalBytesEq {LaterOp : Type → Type} {p : EndPrefix LaterOp} {a : Acq p} :
    (n : SelectedNode a) → ExternalBytesEq a n.source
  | .external _ hExt => hExt
  | .writer _ _ _ hExt => hExt

def SelectedNode.matchesAcquisition {LaterOp : Type → Type} {p : EndPrefix LaterOp} {a : Acq p} :
    SelectedNode a → Prop
  | .external s _ => ExternalBytesEq a s
  | .writer w _ s _ => Eligible w a ∧ ExternalBytesEq a s

/-- `ReplayEq` (`ideas/kernel-soundness/module-interface.md:642–649`):
at least one selected plan node is present, `V` and `W` share the private seed, and EVERY
selected node `n ∈ nodes` matches acquisition `a` and satisfies `Placed n.source recv V W`. -/
def ReplayEq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (nodes : List (SelectedNode a)) (recv : ReceiverAt I a) (V W : TWorld) : Prop :=
  nodes ≠ [] ∧ SameSeed V W ∧
    ∀ n ∈ nodes, n.matchesAcquisition ∧ Placed n.source recv V W

/-! ### 6. Constructing `PlacedDelta` and `Placed` from `PlacedChain` + `ExternalBytesEq` -/

private theorem extAt_of_prefix_bindings {Ws₀ Ws₁ Ws₀' Ws₁' Wt₀ Wt₁ : TWorld}
    {φ : Placement → Placement}
    {m₀ : WMor Ws₀ Wt₀ φ} {m₁ : WMor Ws₁ Wt₁ φ}
    {m₀' : WMor Ws₀' Wt₀ φ} {m₁' : WMor Ws₁' Wt₁ φ}
    {es : Ws₀.E.as ⟶ Ws₁.E.as} {ads : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    {es' : Ws₀'.E.as ⟶ Ws₁'.E.as} {ads' : List (Placement × RoleCoord (ζ := Ws₁'.ζ))}
    {et : Wt₀.E.as ⟶ Wt₁.E.as}
    (hW₀ : Ws₀ = Ws₀') (hW₁ : Ws₁ = Ws₁')
    (hm₀ : HEq m₀ m₀') (hm₁ : HEq m₁ m₁')
    (hB : BindingsExtendT Ws₀ Ws₁ es ads)
    (hB' : BindingsExtendT Ws₀' Ws₁' es' ads')
    (hExt : ExtAt m₀' es' ads' Wt₁ et m₁') :
    ExtAt m₀ es ads Wt₁ et m₁ := by
  subst hW₀ hW₁
  cases eq_of_heq hm₀
  cases eq_of_heq hm₁
  have hSameExt : es' = es := envPrefix_eq es' es
  subst hSameExt
  exact extAt_congr (bindings_members hB' hB) hExt

/-- Package a `PlacedChain` produced by `import_section_placed_chain` together with a
`SectionSource` whose `PrefixFamily` has valid `BindingsExtendT` steps and whose decoded bytes
satisfy `ExternalBytesEq` into a complete `PlacedDelta` and `Placed` witness.
Notice:
- `PlacedDelta.step` is derived automatically via `envPrefix_eq`, `bindings_members`, and `extAt_congr`.
- `PlacedDelta.rows` is derived automatically from `ExternalBytesEq` via `externalBytesEq_local_rowPlaced`. -/
theorem placed_of_placedChain {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {S : SectionSource} (recv : ReceiverAt I a)
    {srcN srcD srcL srcT : WireRow → Nat}
    (hWire : WireSourceAt S recv.localReturn.records srcN srcD srcL srcT)
    (rel : SourceReloc recv S srcN srcD srcL srcT)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    {D' : TDiagramM} {t₀ : ModuleCut Nat}
    {src : Fin (recv.localReturn.blocks.length + 1) → ModuleCut Nat}
    {srcIn : ∀ j, D'.inDom (src j)}
    {tgtIn : ∀ j : Fin (recv.localReturn.blocks.length + 1),
      D'.inDom (t₀.imported (recv.localReturn.blocks.take j.val))}
    {φ : Placement → Placement}
    (mor : ∀ j, WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) φ)
    (hChain : PlacedChain D' recv.localReturn.blocks.length src
      (fun j => t₀.imported (recv.localReturn.blocks.take j.val)) srcIn tgtIn φ mor)
    (hShape : recv.localReturn.blocks.length = S.localBlocks.length)
    (hPrefixWorld : ∀ j : Fin (S.localBlocks.length + 1),
      S.prefixes.atPrefix j = D'.world _ (srcIn (j.cast (congrArg (· + 1) hShape.symm))))
    (hSrcSteps : ∀ j : Fin S.localBlocks.length,
      BindingsExtendT (S.prefixes.atPrefix j.castSucc) (S.prefixes.atPrefix j.succ)
        (S.prefixes.extension j) (S.prefixes.addedRoles j))
    (hPlaceAgrees : ∀ addr o_s o_r,
      S.sourcePlacement addr = some o_s → recv.placement.place addr = some o_r → φ o_s = o_r)
    (hLocalDom : ∀ addr, S.localDomain addr ↔
      (localDirectoryMember recv.localReturn.sectionId recv.localReturn.layout addr).isSome)
    (hDepDom : ∀ addr, S.depDomain addr ↔
      ∃ key, DependencyDeclAt recv.localReturn.before recv.localReturn.bind.imports.direct.val addr key)
    (hInstalled : ∀ row ∈ recv.localReturn.blocks.flatMap (·.rows),
      ∃ addr, S.localDomain addr ∧ recv.placement.place addr = some row.atReceiver)
    (hAbsent : ∀ addr o_r, recv.placement.place addr = some o_r → S.role addr = none →
      (D'.world _ (tgtIn (Fin.last _))).coord o_r = none) :
    Placed S recv (D'.world _ (tgtIn 0)) (D'.world _ (tgtIn (Fin.last _))) := by
  let l := recv.localReturn
  let k := l.blocks.length
  let V := D'.world _ (tgtIn 0)
  let W := D'.world _ (tgtIn (Fin.last k))
  let idxCast : Fin (S.localBlocks.length + 1) → Fin (k + 1) :=
    fun j => j.cast (congrArg (· + 1) hShape.symm)
  let stepCast : Fin S.localBlocks.length → Fin k :=
    fun j => j.cast hShape.symm
  let recvWorld : Fin (S.localBlocks.length + 1) → TWorld :=
    fun j => D'.world _ (tgtIn (idxCast j))
  have hFirst : recvWorld 0 = V := rfl
  have hLast : recvWorld (Fin.last S.localBlocks.length) = W := by
    apply world_eq_of_cut_eq
    have hVal : (idxCast (Fin.last S.localBlocks.length)).val = (Fin.last k).val := by
      simp only [idxCast, Fin.val_cast, Fin.val_last, k]
      exact hShape.symm
    rw [hVal]
  let morS : ∀ j : Fin (S.localBlocks.length + 1), WMor (S.prefixes.atPrefix j) (recvWorld j) φ :=
    fun j => (hPrefixWorld j).symm ▸ mor (idxCast j)
  let finalMor : WMor S.world W φ :=
    S.prefixes.last ▸ hLast ▸ morS (Fin.last S.localBlocks.length)
  let recvExtS : ∀ j : Fin S.localBlocks.length,
      (recvWorld j.castSucc).E.as ⟶ (recvWorld j.succ).E.as :=
    fun j => hChain.recvExt (stepCast j)
  have hStepS : ∀ j : Fin S.localBlocks.length,
      ExtAt (morS j.castSucc) (S.prefixes.extension j) (S.prefixes.addedRoles j)
        (recvWorld j.succ) (recvExtS j) (morS j.succ) := by
    intro j
    exact extAt_of_prefix_bindings
      (hPrefixWorld j.castSucc) (hPrefixWorld j.succ)
      (eqRec_heq (P := fun X => WMor X (recvWorld j.castSucc) φ) (hPrefixWorld j.castSucc).symm
        (mor (idxCast j.castSucc)))
      (eqRec_heq (P := fun X => WMor X (recvWorld j.succ) φ) (hPrefixWorld j.succ).symm
        (mor (idxCast j.succ)))
      (hSrcSteps j) (hChain.srcStep (stepCast j)) (hChain.step (stepCast j))
  have hRows : ∀ addr o_r, recv.placement.place addr = some o_r →
      ∀ sr rr, S.atRow addr = some sr →
        rr ∈ l.blocks.flatMap (·.rows) → rr.atReceiver = o_r →
        ∃ ρ : Reloc, RowPlaced sr.cells rr.cells ρ sr.row rr.installed := by
    intro addr o_r hPlace sr rr hAtRow hRrIn hRecEq
    obtain ⟨addr', hLoc', hPlace'⟩ := hInstalled rr hRrIn
    have hSameAddr : addr = addr' := recv.placement.injective hPlace (hRecEq ▸ hPlace')
    subst hSameAddr
    exact ⟨rel.ρ, externalBytesEq_local_rowPlaced recv hWire rel arc mapErr mapErrOk preInput
      unmasked hLocalDom hLoc' hAtRow hRrIn (hRecEq ▸ hPlace)⟩
  have hRoles : ∀ addr o_r, recv.placement.place addr = some o_r →
      W.coord o_r = (S.role addr).map (roleCoordMapHead finalMor.ρ) := by
    intro addr o_r hPlace
    cases hRole : S.role addr with
    | none =>
      exact hAbsent addr o_r hPlace hRole
    | some rc =>
      unfold SectionSource.role at hRole
      obtain ⟨o_s, hSrcP, hSrcC⟩ := Option.bind_eq_some_iff.mp hRole
      have hPhi : φ o_s = o_r := hPlaceAgrees addr o_s o_r hSrcP hPlace
      rw [← hPhi]
      exact finalMor.coord o_s rc hSrcC
  have hRecAllowed : ∀ j {ι : IndSig} (η : Head (S.prefixes.atPrefix j).ζ (.inductive ι)) {ℓ : Nat}
      (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ),
      ((recvWorld j).E.get ((morS j).ρ.apply η)).block.RecAllowed ls v ↔
        ((S.prefixes.atPrefix j).E.get η).block.RecAllowed ls v :=
    fun j {_} η {_} ls v => recAllowed_mor (morS j) η ls v
  have hLedgerPres : ∀ (ext : V.E.as ⟶ W.E.as) (nl : Nat)
      (η : Head V.ζ (.const .axiom nl)) (o : Placement),
      V.coord o = some (.const .axiom nl η) →
      W.coord o = some (.const .axiom nl (η.map ext.sigs)) := by
    intro ext nl η o hV
    obtain ⟨_, _, hCoord⟩ := composeWorldExt_props recvWorld recvExtS (fun j => ⟨_, (hStepS j).2.1⟩)
    have hV' : (recvWorld 0).coord o = some (.const .axiom nl η) := hV
    have hW' := hCoord o (.const .axiom nl η) hV'
    have hGen : ∀ {W' : TWorld} (hEq : recvWorld (Fin.last S.localBlocks.length) = W')
        (ext' : (recvWorld 0).E.as ⟶ W'.E.as),
        W'.coord o = some (.const .axiom nl (η.map ext'.sigs)) := by
      intro W' hEq ext'
      cases hEq
      have hSame : ext' = composeWorldExt recvWorld recvExtS := envPrefix_eq _ _
      rw [hSame]
      simpa only [RoleCoord.map] using hW'
    exact hGen hLast ext
  let delta : PlacedDelta S recv V W recv.placement.place :=
    { shape := hShape
      recvWorld := recvWorld
      first := hFirst
      last := hLast
      place := φ
      placeAgrees := hPlaceAgrees
      mor := morS
      finalMor := finalMor
      receiverExtensions := recvExtS
      step := hStepS
      rows := hRows
      roles := hRoles
      recAllowed := hRecAllowed
      defeqR_transport := fun {_ _} hK {_ _ _ _ _ _} hd => defeqR_mapHead finalMor.env hK hd
      typeEqR_transport := fun {_ _} hK {_ _ _ _ _} ht => typeEqR_mapHead finalMor.env hK ht
      ledgerPreserved := hLedgerPres
      ledgerAdded := fun addr o_r nl η hPlace hRole => by
        have hr := hRoles addr o_r hPlace
        rw [hRole] at hr
        exact hr }
  refine ⟨?_, recv.placement.injective, ?_, ?_, ⟨delta, delta.aboveSeed_extends⟩⟩
  · intro addr
    rw [recv.placement.domain addr, hLocalDom addr, hDepDom addr]
  · intro o
    constructor
    · rintro ⟨addr, hLoc, hPlace⟩
      obtain ⟨⟨ordinal, member⟩, hMem⟩ := Option.isSome_iff_exists.mp ((hLocalDom addr).mp hLoc)
      obtain ⟨row, hIn, _, _, _, _, _, _, hRowPlace, _⟩ :=
        recv.placement.onLocal addr ordinal member hMem
      exact ⟨row, hIn, Option.some.inj (hRowPlace.symm.trans hPlace)⟩
    · rintro ⟨row, hIn, rfl⟩
      exact hInstalled row hIn
  · intro addr hDep
    obtain ⟨key, hKey⟩ := (hDepDom addr).mp hDep
    obtain ⟨o, hP, hBy⟩ := recv.placement.onDependency addr key hKey
    exact ⟨key, o, hKey, hP, hBy⟩

/-! ### 7. End-to-end semantic import bridge: `ReceiverAt` + `ExternalBytesEq` + `module_arms` → `Placed` & `ReplayEq` -/

/-- Alignment of a source section `S` (satisfying `ExternalBytesEq a S`) with a source chain
`src : Fin (k + 1) → ModuleCut Nat` in `D₀` and the returning acquisition `recv : ReceiverAt I a`.
Notice that neither `RowPlaced` (`PlacedDelta.rows`) nor `ExtAt` (`hPrefixStep`) is assumed:
both are derived from `ExternalBytesEq a S` and `hSrcSteps`. -/
structure SourceChainAlignment {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (recv : ReceiverAt I a) (S : SectionSource)
    (O : Origins Nat) (D₀ : TDiagramM) (t₀ : ModuleCut Nat) where
  src : Fin (recv.localReturn.blocks.length + 1) → ModuleCut Nat
  srcItem : Fin recv.localReturn.blocks.length → ModuleItem Nat
  srcIn₀ : ∀ j, D₀.inDom (src j)
  srcPush : ∀ j : Fin recv.localReturn.blocks.length, src j.succ = (src j.castSucc).push (srcItem j)
  eSrc : Nat
  hSrcRoot : (src (Fin.last recv.localReturn.blocks.length)).root = .fresh eSrc
  hSameRec : ∀ j : Fin recv.localReturn.blocks.length,
    O.orgRec (.replay (recv.localReturn.blocks[j])) = O.orgRec (srcItem j)
  φ : Placement → Placement
  hEmbed : ∀ j : Fin (recv.localReturn.blocks.length + 1),
    OriginEmbedding id O (src j) (t₀.imported (recv.localReturn.blocks.take j.val)) φ
  hShape : recv.localReturn.blocks.length = S.localBlocks.length
  hPrefixWorld : ∀ j : Fin (S.localBlocks.length + 1),
    S.prefixes.atPrefix j = D₀.world _ (srcIn₀ (j.cast (congrArg (· + 1) hShape.symm)))
  hSrcSteps : ∀ j : Fin S.localBlocks.length,
    BindingsExtendT (S.prefixes.atPrefix j.castSucc) (S.prefixes.atPrefix j.succ)
      (S.prefixes.extension j) (S.prefixes.addedRoles j)
  hPlaceAgrees : ∀ addr o_s o_r,
    S.sourcePlacement addr = some o_s → recv.placement.place addr = some o_r → φ o_s = o_r
  hLocalDom : ∀ addr, S.localDomain addr ↔
    (localDirectoryMember recv.localReturn.sectionId recv.localReturn.layout addr).isSome
  hDepDom : ∀ addr, S.depDomain addr ↔
    ∃ key, DependencyDeclAt recv.localReturn.before recv.localReturn.bind.imports.direct.val addr key
  hInstalled : ∀ row ∈ recv.localReturn.blocks.flatMap (·.rows),
    ∃ addr, S.localDomain addr ∧ recv.placement.place addr = some row.atReceiver
  hSafeMatches : ∀ addr o_r, recv.placement.place addr = some o_r → S.role addr = none →
    o_r ∉ (t₀.imported recv.localReturn.blocks).safeOccs id

/-- **End-to-End Semantic Import Bridge (`ReceiverAt` + `ExternalBytesEq` + `module_arms` → `Placed`):**
consumes `hExt : ExternalBytesEq a S` and a relocation `rel` for its wire tables, derives
`ItemPlaced`, `RowPlaced`, `PlacedDelta.rows`, and `PlacedDelta.step` directly from `hExt` and
`hSrcSteps`, steps `ModuleTheory.module_arms` across all blocks of `recv.localReturn.blocks`, and
produces a monotone diagram extension `D₀.Le D'` with `Inv`, `CutOKM`, and `Placed S recv V W`
(carrying `PlacedDelta`, `AboveSeedExtendsByPlacedDelta`, `RecAllowed`, and arbitrary `HeadRuleSet`
`DefeqR`/`TypeEqR` transport). -/
theorem import_section_placed_of_externalBytesEq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (recv : ReceiverAt I a)
    {S : SectionSource} (hExt : ExternalBytesEq a S)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    {D₀ : TDiagramM} {t₀ : ModuleCut Nat} (ht₀ : D₀.inDom t₀)
    (inv₀ : Inv fullInd C O Base D₀)
    (hMono : ∀ D, D₀.Le D → BaseMono Base D)
    {eTgt : Nat} (hTgtRoot : t₀.root = .fresh eTgt)
    (hSameOrigin : ∀ (x : ModuleItem Nat) κ,
      ∀ r ∈ x.rows id, ∀ r' ∈ (O.homeItem κ).rows id, O.org r.occ = O.org r'.occ → O.orgRec x = κ)
    (align : SourceChainAlignment recv S O D₀ t₀)
    (hReloc : ∀ srcN srcD srcL srcT,
      WireSourceAt S recv.localReturn.records srcN srcD srcL srcT →
      Nonempty (SourceReloc recv S srcN srcD srcL srcT))
    (hBlockStep : ∀ (D : TDiagramM) (pre : List (ReplayBlock Nat)) (blk : ReplayBlock Nat)
      (suf : List (ReplayBlock Nat)),
      recv.localReturn.blocks = pre ++ blk :: suf →
      D₀.Le D →
      (ht : D.inDom (t₀.imported pre)) →
      Inv fullInd C O Base D →
      ∃ φ : Placement → Placement,
        let srcItem := O.homeItem (O.orgRec (.replay blk))
        ¬ D.inDom ((t₀.imported pre).push (.replay blk)) ∧
        C.qualifiedReplay blk = false ∧
        OrgInj id O ((t₀.imported pre).push (.replay blk)) ∧
        Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)} ∧
        ((srcItem.rows id).map (·.occ)).Nodup ∧
        List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
          S.localDomain rr.address ∧
          S.atRow rr.address = some sr ∧
          recv.placement.place rr.address = some rr.atReceiver ∧
          rr.atReceiver = φ sr.occ ∧
          O.org rr.atReceiver = O.org sr.occ ∧
          (decodeName id rr.cells rr.key).isSome)
          (srcItem.rows id) blk.rows ∧
        (∀ ρ : Reloc,
          ItemPlaced O φ srcItem (.replay blk) →
          (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
            rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells ρ sr.row rr.row) →
          Nonempty (TransportReady D C O (t₀.imported pre) (.replay blk) ht))) :
    ∃ (D' : TDiagramM) (hLe : D₀.Le D')
      (hd' : D'.inDom (t₀.imported recv.localReturn.blocks)),
      Inv fullInd C O Base D' ∧
      CutOKM fullInd C O Base D' (t₀.imported recv.localReturn.blocks) hd' ∧
      Placed S recv (D'.world t₀ (hLe.inDom ht₀)) (D'.world _ hd') := by
  obtain ⟨recs, srcN, srcD, srcL, srcT, hDec, hWire⟩ := hExt
  have hRecsEq : recs = recv.localReturn.records :=
    Option.some.inj (hDec.symm.trans recv.localReturn.decoded)
  subst hRecsEq
  obtain ⟨rel⟩ := hReloc srcN srcD srcL srcT hWire
  obtain ⟨D', hLe, hd', inv'⟩ :=
    import_blocks_inv recv.localReturn.blocks ht₀ inv₀ hMono fun D pre blk suf hSplit hLe ht hInv => by
      obtain ⟨φ, hFresh, hInput, hOrgInj, hInj, hNodup, hPair, hToReady⟩ :=
        hBlockStep D pre blk suf hSplit hLe ht hInv
      have hBlkIn : blk ∈ recv.localReturn.blocks := by
        rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨hItem, hRowPlaced⟩ :=
        externalBytesEq_block_itemPlaced recv hWire rel arc mapErr mapErrOk preInput unmasked
          hBlkIn hInj hNodup align.hLocalDom hPair
      exact ⟨hFresh, hInput, hOrgInj, hToReady rel.ρ hItem hRowPlaced⟩
  let l := recv.localReturn
  let k := l.blocks.length
  let tgt : Fin (k + 1) → ModuleCut Nat := fun j => t₀.imported (l.blocks.take j.val)
  have srcIn : ∀ j, D'.inDom (align.src j) := fun j => hLe.inDom (align.srcIn₀ j)
  have tgtIn : ∀ j : Fin (k + 1), D'.inDom (tgt j) := by
    intro j
    have hSplit : l.blocks = l.blocks.take j.val ++ l.blocks.drop j.val :=
      (List.take_append_drop j.val l.blocks).symm
    have hPre : (tgt j).IsPrefix (t₀.imported l.blocks) := by
      dsimp only [tgt]
      conv_rhs => rw [hSplit, imported_append_eq]
      exact imported_isPrefix_eq _ _
    exact hPre.inDom hd'
  have hc : Coherent D' O := inv'.coherent (fun _ x _ κ _ r hr r' hr' h => hSameOrigin x κ r hr r' hr' h)
  have hSrcRootJ : ∀ j : Fin (k + 1), (align.src j).root = .fresh align.eSrc := by
    intro j
    suffices ∀ (m : Nat) (j : Fin (k + 1)), j.val + m = k →
        (align.src j).root = (align.src (Fin.last k)).root from
      (this (k - j.val) j (by omega)).trans align.hSrcRoot
    intro m
    induction m with
    | zero =>
      intro j hm
      obtain rfl : j = Fin.last k := Fin.ext (by simpa using hm)
      rfl
    | succ m ih =>
      intro j hm
      obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
      have hStep : (align.src j'.succ).root = (align.src j'.castSucc).root := by
        rw [align.srcPush j']; rfl
      exact hStep.symm.trans (ih j'.succ (by simp at hm ⊢; omega))
  have hTgtRootJ : ∀ j : Fin (k + 1), (tgt j).root = .fresh eTgt := by
    intro j
    dsimp only [tgt]
    suffices ∀ (u : ModuleCut Nat) (rs : List (ReplayBlock Nat)), (u.imported rs).root = u.root from
      (this t₀ (l.blocks.take j.val)).trans hTgtRoot
    intro u rs
    induction rs generalizing u with
    | nil => rfl
    | cons r rs ih => exact (ih (u.push (.replay r))).trans rfl
  have hMorEx : ∀ j : Fin (k + 1), Nonempty (WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) align.φ) :=
    fun j => coherence hc inv'.fresh (align.src j) (srcIn j) (hSrcRootJ j)
      (tgt j) (tgtIn j) (hTgtRootJ j) align.φ (align.hEmbed j)
  let mor : ∀ j, WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) align.φ :=
    fun j => Classical.choice (hMorEx j)
  have tgtPush : ∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (.replay (l.blocks[j])) := by
    intro j
    dsimp only [tgt]
    have hTake : l.blocks.take (j.val + 1) = l.blocks.take j.val ++ [l.blocks[j.val]'j.isLt] :=
      List.take_succ_eq_append_getElem j.isLt
    rw [show j.succ.val = j.val + 1 from rfl, hTake, imported_append_eq]
    rfl
  obtain ⟨hChain⟩ := placedChain hc mor align.srcItem (fun j => .replay (l.blocks[j]))
    align.srcPush tgtPush align.hSameRec align.hEmbed
  have hWorldKeep : ∀ j : Fin (S.localBlocks.length + 1),
      S.prefixes.atPrefix j =
        D'.world _ (srcIn (j.cast (congrArg (· + 1) align.hShape.symm))) :=
    fun j => (align.hPrefixWorld j).trans (hLe.world _ _).symm
  have hTgtLastEq : tgt (Fin.last k) = t₀.imported l.blocks := by
    simp [tgt, k, Fin.last]
  have hAbsent : ∀ addr o_r, recv.placement.place addr = some o_r → S.role addr = none →
      (D'.world _ (tgtIn (Fin.last k))).coord o_r = none := by
    intro addr o_r hPlace hRole
    have hNotSafe := align.hSafeMatches addr o_r hPlace hRole
    cases hC : (D'.world _ (tgtIn (Fin.last k))).coord o_r with
    | none => rfl
    | some rc =>
      exfalso
      have hCat := (inv'.ok _ (tgtIn (Fin.last k))).1.2.2.1
      have hIn := (hCat.dom o_r).mp ⟨rc, hC⟩
      rw [hTgtLastEq] at hIn
      exact hNotSafe hIn
  have hPlacedRaw :=
    placed_of_placedChain recv hWire rel arc mapErr mapErrOk preInput unmasked mor hChain
      align.hShape hWorldKeep align.hSrcSteps align.hPlaceAgrees align.hLocalDom align.hDepDom
      align.hInstalled hAbsent
  have hVEq : D'.world _ (tgtIn 0) = D'.world t₀ (hLe.inDom ht₀) :=
    world_eq_of_cut_eq D' (by simp [tgt, ModuleCut.imported]) _ _
  have hWEq : D'.world _ (tgtIn (Fin.last k)) = D'.world _ hd' :=
    world_eq_of_cut_eq D' hTgtLastEq _ _
  rw [hVEq, hWEq] at hPlacedRaw
  exact ⟨D', hLe, hd', inv', (inv'.ok _ hd').1, hPlacedRaw⟩

/-- **Multi-Node `ReplayEq` Theorem (`ReceiverAt` + `ExternalBytesEq` / eligible `WriterAt` + `module_arms`):**
given any nonempty list of selected plan nodes `nodes : List (SelectedNode a)` (mixing external
leaves and eligible earlier writers) aligned with `D₀`, stepping `ModuleTheory.module_arms` ONCE
produces a single monotone diagram extension `D₀.Le D'` realizing `t₀.imported recv.localReturn.blocks`
such that `ReplayEq nodes recv (D'.world t₀ _) (D'.world _ hd')` holds across ALL selected nodes. -/
theorem import_section_replayEq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (recv : ReceiverAt I a)
    (nodes : List (SelectedNode a)) (hNonempty : nodes ≠ [])
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    {D₀ : TDiagramM} {t₀ : ModuleCut Nat} (ht₀ : D₀.inDom t₀)
    (inv₀ : Inv fullInd C O Base D₀)
    (hMono : ∀ D, D₀.Le D → BaseMono Base D)
    {eTgt : Nat} (hTgtRoot : t₀.root = .fresh eTgt)
    (hSameOrigin : ∀ (x : ModuleItem Nat) κ,
      ∀ r ∈ x.rows id, ∀ r' ∈ (O.homeItem κ).rows id, O.org r.occ = O.org r'.occ → O.orgRec x = κ)
    (aligns : ∀ n ∈ nodes, SourceChainAlignment recv n.source O D₀ t₀)
    (hRelocs : ∀ n ∈ nodes, ∀ srcN srcD srcL srcT,
      WireSourceAt n.source recv.localReturn.records srcN srcD srcL srcT →
      Nonempty (SourceReloc recv n.source srcN srcD srcL srcT))
    (hBlockStep : ∀ (D : TDiagramM) (pre : List (ReplayBlock Nat)) (blk : ReplayBlock Nat)
      (suf : List (ReplayBlock Nat)),
      recv.localReturn.blocks = pre ++ blk :: suf →
      D₀.Le D →
      (ht : D.inDom (t₀.imported pre)) →
      Inv fullInd C O Base D →
      ∃ n ∈ nodes, ∃ φ : Placement → Placement,
        let srcItem := O.homeItem (O.orgRec (.replay blk))
        ¬ D.inDom ((t₀.imported pre).push (.replay blk)) ∧
        C.qualifiedReplay blk = false ∧
        OrgInj id O ((t₀.imported pre).push (.replay blk)) ∧
        Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)} ∧
        ((srcItem.rows id).map (·.occ)).Nodup ∧
        List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
          n.source.localDomain rr.address ∧
          n.source.atRow rr.address = some sr ∧
          recv.placement.place rr.address = some rr.atReceiver ∧
          rr.atReceiver = φ sr.occ ∧
          O.org rr.atReceiver = O.org sr.occ ∧
          (decodeName id rr.cells rr.key).isSome)
          (srcItem.rows id) blk.rows ∧
        (∀ ρ : Reloc,
          ItemPlaced O φ srcItem (.replay blk) →
          (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
            rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells ρ sr.row rr.row) →
          Nonempty (TransportReady D C O (t₀.imported pre) (.replay blk) ht))) :
    ∃ (D' : TDiagramM) (hLe : D₀.Le D')
      (hd' : D'.inDom (t₀.imported recv.localReturn.blocks)),
      Inv fullInd C O Base D' ∧
      CutOKM fullInd C O Base D' (t₀.imported recv.localReturn.blocks) hd' ∧
      ReplayEq nodes recv (D'.world t₀ (hLe.inDom ht₀)) (D'.world _ hd') := by
  let l := recv.localReturn
  let k := l.blocks.length
  let tgt : Fin (k + 1) → ModuleCut Nat := fun j => t₀.imported (l.blocks.take j.val)
  obtain ⟨D', hLe, hd', inv'⟩ :=
    import_blocks_inv l.blocks ht₀ inv₀ hMono fun D pre blk suf hSplit hLe ht hInv => by
      obtain ⟨n, hn, φ, hFresh, hInput, hOrgInj, hInj, hNodup, hPair, hToReady⟩ :=
        hBlockStep D pre blk suf hSplit hLe ht hInv
      obtain ⟨recs, srcN, srcD, srcL, srcT, hDec, hWire⟩ := n.externalBytesEq
      have hRecsEq : recs = l.records := Option.some.inj (hDec.symm.trans l.decoded)
      subst hRecsEq
      obtain ⟨rel⟩ := hRelocs n hn srcN srcD srcL srcT hWire
      have hBlkIn : blk ∈ l.blocks := by
        rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨hItem, hRowPlaced⟩ :=
        externalBytesEq_block_itemPlaced recv hWire rel arc mapErr mapErrOk preInput unmasked
          hBlkIn hInj hNodup (aligns n hn).hLocalDom hPair
      exact ⟨hFresh, hInput, hOrgInj, hToReady rel.ρ hItem hRowPlaced⟩
  have tgtIn : ∀ j : Fin (k + 1), D'.inDom (tgt j) := by
    intro j
    have hSplit : l.blocks = l.blocks.take j.val ++ l.blocks.drop j.val :=
      (List.take_append_drop j.val l.blocks).symm
    have hPre : (tgt j).IsPrefix (t₀.imported l.blocks) := by
      dsimp only [tgt]
      conv_rhs => rw [hSplit, imported_append_eq]
      exact imported_isPrefix_eq _ _
    exact hPre.inDom hd'
  have hc : Coherent D' O := inv'.coherent (fun _ x _ κ _ r hr r' hr' h => hSameOrigin x κ r hr r' hr' h)
  have hTgtLastEq : tgt (Fin.last k) = t₀.imported l.blocks := by
    simp [tgt, k, Fin.last]
  have hTgtRootChain : ∀ j : Fin (k + 1), (tgt j).root = .fresh eTgt := by
    intro j
    dsimp only [tgt]
    suffices ∀ (u : ModuleCut Nat) (rs : List (ReplayBlock Nat)), (u.imported rs).root = u.root from
      (this t₀ (l.blocks.take j.val)).trans hTgtRoot
    intro u rs
    induction rs generalizing u with
    | nil => rfl
    | cons r rs ih => exact (ih (u.push (.replay r))).trans rfl
  have hNodePlaced : ∀ n (hn : n ∈ nodes),
      n.matchesAcquisition ∧
      Placed n.source recv (D'.world t₀ (hLe.inDom ht₀)) (D'.world _ hd') := by
    intro n hn
    have hMatch : n.matchesAcquisition := by
      cases n with
      | external s hExt => exact hExt
      | writer w hElig s hExt => exact ⟨hElig, hExt⟩
    obtain ⟨recs, srcN, srcD, srcL, srcT, hDec, hWire⟩ := n.externalBytesEq
    have hRecsEq : recs = l.records := Option.some.inj (hDec.symm.trans l.decoded)
    subst hRecsEq
    obtain ⟨rel⟩ := hRelocs n hn srcN srcD srcL srcT hWire
    let al := aligns n hn
    have srcIn : ∀ j, D'.inDom (al.src j) := fun j => hLe.inDom (al.srcIn₀ j)
    have hSrcRootJ : ∀ j : Fin (k + 1), (al.src j).root = .fresh al.eSrc := by
      intro j
      suffices ∀ (m : Nat) (j : Fin (k + 1)), j.val + m = k →
          (al.src j).root = (al.src (Fin.last k)).root from
        (this (k - j.val) j (by omega)).trans al.hSrcRoot
      intro m
      induction m with
      | zero =>
        intro j hm
        obtain rfl : j = Fin.last k := Fin.ext (by simpa using hm)
        rfl
      | succ m ih =>
        intro j hm
        obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
        have hStep : (al.src j'.succ).root = (al.src j'.castSucc).root := by
          rw [al.srcPush j']; rfl
        exact hStep.symm.trans (ih j'.succ (by simp at hm ⊢; omega))
    have hMorEx : ∀ j : Fin (k + 1), Nonempty (WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) al.φ) :=
      fun j => coherence hc inv'.fresh (al.src j) (srcIn j) (hSrcRootJ j)
        (tgt j) (tgtIn j) (hTgtRootChain j) al.φ (al.hEmbed j)
    let mor : ∀ j, WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) al.φ :=
      fun j => Classical.choice (hMorEx j)
    have tgtPush : ∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (.replay (l.blocks[j])) := by
      intro j
      dsimp only [tgt]
      have hTake : l.blocks.take (j.val + 1) = l.blocks.take j.val ++ [l.blocks[j.val]'j.isLt] :=
        List.take_succ_eq_append_getElem j.isLt
      rw [show j.succ.val = j.val + 1 from rfl, hTake, imported_append_eq]
      rfl
    obtain ⟨hChain⟩ := placedChain hc mor al.srcItem (fun j => .replay (l.blocks[j]))
      al.srcPush tgtPush al.hSameRec al.hEmbed
    have hWorldKeep : ∀ j : Fin (n.source.localBlocks.length + 1),
        n.source.prefixes.atPrefix j =
          D'.world _ (srcIn (j.cast (congrArg (· + 1) al.hShape.symm))) :=
      fun j => (al.hPrefixWorld j).trans (hLe.world _ _).symm
    have hAbsent : ∀ addr o_r, recv.placement.place addr = some o_r → n.source.role addr = none →
        (D'.world _ (tgtIn (Fin.last k))).coord o_r = none := by
      intro addr o_r hPlace hRole
      have hNotSafe := al.hSafeMatches addr o_r hPlace hRole
      cases hC : (D'.world _ (tgtIn (Fin.last k))).coord o_r with
      | none => rfl
      | some rc =>
        exfalso
        have hCat := (inv'.ok _ (tgtIn (Fin.last k))).1.2.2.1
        have hIn := (hCat.dom o_r).mp ⟨rc, hC⟩
        rw [hTgtLastEq] at hIn
        exact hNotSafe hIn
    have hPlacedRaw :=
      placed_of_placedChain recv hWire rel arc mapErr mapErrOk preInput unmasked mor hChain
        al.hShape hWorldKeep al.hSrcSteps al.hPlaceAgrees al.hLocalDom al.hDepDom
        al.hInstalled hAbsent
    have hVEq : D'.world _ (tgtIn 0) = D'.world t₀ (hLe.inDom ht₀) :=
      world_eq_of_cut_eq D' (by simp [tgt, ModuleCut.imported]) _ _
    have hWEq : D'.world _ (tgtIn (Fin.last k)) = D'.world _ hd' :=
      world_eq_of_cut_eq D' hTgtLastEq _ _
    rw [hVEq, hWEq] at hPlacedRaw
    exact ⟨hMatch, hPlacedRaw⟩
  have hSameSeed : SameSeed (D'.world t₀ (hLe.inDom ht₀)) (D'.world _ hd') := by
    cases nodes with
    | nil => exact (hNonempty rfl).elim
    | cons n0 _ =>
      obtain ⟨_, hP0⟩ := hNodePlaced n0 (List.mem_cons_self ..)
      obtain ⟨d0, hAbove0⟩ := hP0.ordered
      exact hAbove0.1
  exact ⟨D', hLe, hd', inv', (inv'.ok _ hd').1, ⟨hNonempty, hSameSeed, hNodePlaced⟩⟩

end Layered.Check.ModuleCodec
