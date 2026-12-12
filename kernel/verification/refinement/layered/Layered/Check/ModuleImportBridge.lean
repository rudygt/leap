import Layered.Check.ModuleWireView
import Layered.Check.ModulePrefix
import ModuleTheory.ModuleTheorem
import ModuleTheory.Chain

/-! # Semantic import bridge from `ReceiverAt` and wire views to `ModuleTheory.module_arms` -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Leap.Refinement.Models Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Session Layered.Terms

namespace Layered.Check.ModuleCodec

/-! ### Declaration wire operands of decoded terms and payloads -/

def termRecDeclRefs : TermRec → List WireRow
  | .const c _ => [c]
  | .proj n _ _ => [n]
  | _ => []

def payloadRecKindDeclRefs (rec : PayloadRec) : List WireRow :=
  match rec.kind with
  | .inductive _ _ ctors _ _ _ _ _ _ => ctors
  | .ctor owner _ _ => [owner]
  | .recursor _ _ _ _ _ owner rules => owner :: rules.map RuleRec.ctor
  | _ => []

theorem wireNodeView_declarations (rD rL rT : WireRow → Nat) (rec : TermRec) :
    NodeView.declarations (wireNodeView rD rL rT rec) = (termRecDeclRefs rec).map rD := by
  cases rec <;> rfl

theorem wireRowView_kindDecls (declName : Nat) (rN rD rL rT : WireRow → Nat) (rec : PayloadRec) :
    RowView.kindDecls (wireRowView declName rN rD rL rT rec) =
      (payloadRecKindDeclRefs rec).map rD := by
  cases hk : rec.kind <;>
    simp [RowView.kindDecls, payloadRecKindDeclRefs, wireRowView, wireKindView, wireRuleView,
      hk, List.map_map, Function.comp_def]

theorem termNodeAt_declRefs_resolve {atRows fullRows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : TermRec} {node : expr_ast.Node}
    (hExtD : RowsTableExtends atRows fullRows .Declarations)
    (hRec : TermNodeAt atRows imports rec node) :
    ∀ w ∈ termRecDeclRefs rec, ∃ k, WireRefResolves fullRows imports .Declarations w k := by
  intro w hw
  cases rec <;> cases node <;> try exact hRec.elim
  all_goals try exact False.elim (List.not_mem_nil hw)
  · simp only [termRecDeclRefs, List.mem_singleton] at hw
    obtain ⟨⟨ref, rfl, hDecl⟩, _⟩ := hRec
    exact hw ▸ ⟨_, ref, rfl, resolve_of_table_extends hExtD hDecl⟩
  · simp only [termRecDeclRefs, List.mem_singleton] at hw
    obtain ⟨⟨ref, rfl, hDecl⟩, _⟩ := hRec
    exact hw ▸ ⟨_, ref, rfl, resolve_of_table_extends hExtD hDecl⟩

theorem payloadFieldsRead_kindDeclRefs_resolve {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : PayloadRec} {row : env.Decl}
    (h : PayloadFieldsRead rows imports rec row) :
    ∀ w ∈ payloadRecKindDeclRefs rec, ∃ k, WireRefResolves rows imports .Declarations w k := by
  obtain ⟨_, _, _, _, hKind, _⟩ := h
  intro w hw
  simp only [payloadRecKindDeclRefs] at hw
  cases hwk : rec.kind <;> rw [hwk] at hKind hw <;> cases hk : row.kind <;> rw [hk] at hKind <;>
    try exact hKind.elim
  all_goals try exact False.elim (List.not_mem_nil hw)
  · obtain ⟨_, _, _, _, _, hCtors, _, _, _⟩ := hKind
    obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hw
    have hi' : i < _ := hCtors.length_eq ▸ hi
    have hRel := (List.forall₂_iff_get.mp hCtors).2 i hi hi'
    simp only [List.get_eq_getElem, hAt] at hRel
    exact ⟨_, hRel⟩
  · simp only [List.mem_singleton] at hw
    exact hw ▸ ⟨_, hKind.1⟩
  · obtain ⟨_, _, _, _, _, hOwner, hRules⟩ := hKind
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hMem
    · exact ⟨_, hOwner⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hMem
      obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hr
      have hi' : i < _ := hRules.length_eq ▸ hi
      have hRel := (List.forall₂_iff_get.mp hRules).2 i hi hi'
      simp only [List.get_eq_getElem, hAt] at hRel
      exact ⟨_, hRel.1⟩

/-- Every declaration operand in a decoded term record of a returning import resolves in
`call.rows` and `call.replay.imported.deref`. -/
theorem ReaderBinds.term_declRefs_resolve {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {records : SectionRecords}
    (decoded : decodeSection (bytes.val.map (fun b => UInt8.ofNat b.val)) = some records)
    {i : Nat} {rec : TermRec} (hRec : records.terms[i]? = some rec) :
    ∀ w ∈ termRecDeclRefs rec,
      ∃ k, WireRefResolves call.rows call.replay.imported.deref .Declarations w k := by
  obtain ⟨_, _, _, _, atRows, fields, _, _, _, hFrame, _, _, hNodeAt, _⟩ :=
    call.term_at decoded hRec
  obtain ⟨_, _, _, _, _, termTrace⟩ := read_terms_decoded call.replay.readTerms
  have hDeclsEq : atRows.declarations = call.rows.declarations := by
    rw [hFrame, termTrace.decl_frame.2]
  have hExtD : RowsTableExtends atRows call.rows .Declarations := by
    intro j k hj
    simpa only [rowsTableVec, hDeclsEq] using hj
  exact termNodeAt_declRefs_resolve hExtD hNodeAt

/-- Every declaration wire reference resolving in a returning import maps through
`PhysicalSectionPlacement` to a unique `RowAddress` and receiver `Placement`. -/
theorem wire_decl_operand_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {l : ReceiverLocalAt I a epoch} (placed : PhysicalSectionPlacement l)
    (names : RegistryNamesDecode l.before) {w : WireRow} {key : U32}
    (hRes : WireRefResolves l.bind.rows l.bind.replay.imported.deref .Declarations w key) :
    resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = key.val ∧
    ∃ (address : RowAddress) (occ : Placement),
      placed.place address = some occ ∧ address.index = w.index.toNat ∧
      ((w.slot.toNat = parse.artifact.wire.SELF_SLOT.val ∧
          ∃ ordinal member, localDirectoryMember l.sectionId l.layout address = some (ordinal, member) ∧
            member.key = key) ∨
       (w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val ∧
          ∃ dep, SparseOperandAt l.before l.bind.imports.direct.val l.bind.payload l.bind.replay.refsTail
            (toRustRow w) dep ∧
            DependencyDeclAt l.before l.bind.imports.direct.val address key ∧
            placed.byKey key = some occ)) := by
  have hVal := resolveWire_eq hRes
  obtain ⟨ref, rfl, hRead⟩ := hRes
  obtain ⟨addr, occ, hPlace, hIdx, hCase⟩ := placed.declaration_operand_placed names hRead
  refine ⟨hVal, addr, occ, hPlace, ?_, ?_⟩
  · simpa [wireRow] using hIdx
  · rcases hCase with ⟨hSelf, ord, mem, hLoc, hKey⟩ | ⟨hNe, dep, hSp, hDep, hBy⟩
    · refine .inl ⟨?_, ord, mem, hLoc, hKey⟩
      simpa [wireRow] using congrArg UScalar.val hSelf
    · refine .inr ⟨?_, dep, ?_, hDep, hBy⟩
      · intro hEq
        apply hNe
        apply UScalar.eq_of_val_eq
        simpa [wireRow] using hEq
      · simpa only [toRustRow_wireRow] using hSp

/-! ### `RefsPlacedAt` across decoded term trees and declaration rows -/

private theorem below_tree_decl_operand_child {a : Cells Nat} {root c n : Nat} {cell : NodeView Nat}
    (hCell : a.node root = some cell) (hc : c ∈ NodeView.children cell)
    (hOp : TreeDeclOperand a c n) : TreeDeclOperand a root n := by
  obtain ⟨i, cell', hBelow, hAt, hMem⟩ := hOp
  refine ⟨i, cell', ?_, hAt, hMem⟩
  clear hAt hMem
  induction hBelow with
  | root => exact Below.child Below.root hCell hc
  | child _ hP hM ih => exact Below.child ih hP hM

private theorem below_tree_spelling_child {a : Cells Nat} {root c : Nat} {s : Lean.Name}
    {cell : NodeView Nat} (hCell : a.node root = some cell) (hc : c ∈ NodeView.children cell)
    (hSp : TreeSpelling a c s) : TreeSpelling a root s := by
  obtain ⟨i, cell', hBelow, hAt, hMem⟩ := hSp
  refine ⟨i, cell', ?_, hAt, hMem⟩
  clear hAt hMem
  induction hBelow with
  | root => exact Below.child Below.root hCell hc
  | child _ hP hM ih => exact Below.child ih hP hM

/-- Automatic `RefsPlacedAt` on every decoded term tree of a returning import: declaration
operands follow `PhysicalSectionPlacement` via `wire_decl_operand_placed` and fixed literal
spellings follow literal support placement. -/
theorem external_source_tree_refs_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {srcCells : Cells Nat} {φ : Placement → Placement} {ρ : Reloc}
    {srcCap tgtCap : Capture Nat}
    (l : ReceiverLocalAt I a epoch) (placed : PhysicalSectionPlacement l)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady l.before) (unmasked : l.before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK l.before)
    (types : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty)
    (names : RegistryNamesDecode l.before)
    {srcD srcL srcT : WireRow → Nat}
    (hDecl : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w))
    (hSrcTerm : ∀ (w : WireRow) (rec : TermRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
      l.records.terms[w.index.toNat]? = some rec →
      srcCells.node (srcT w) = some (wireNodeView srcD srcL srcT rec))
    (hDeclPlaced : ∀ (w : WireRow) (key : U32) (addr : RowAddress) (occ : Placement),
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Declarations w key →
      placed.place addr = some occ →
      ∀ o, resolveAt srcCap (srcD w) = some o → resolveAt tgtCap key.val = some (φ o))
    (hSupport : ∀ s o, (s ∈ natLitNames ∨ s ∈ strLitNames) →
      supportAt srcCap s = some o → supportAt tgtCap s = some (φ o))
    (hImpRefs : ∀ (w : WireRow) (k : U32),
      w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k →
      RefsPlacedAt φ ρ srcCap tgtCap (TreeDeclOperand srcCells (srcT w)) (TreeSpelling srcCells (srcT w)))
    {w : WireRow} {k : U32}
    (hRes : WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k) :
    RefsPlacedAt φ ρ srcCap tgtCap (TreeDeclOperand srcCells (srcT w)) (TreeSpelling srcCells (srcT w)) := by
  have hDec' : decodeSection ((abiBytes a.value.bytes l.fits).val.map fun b => UInt8.ofNat b.val) =
      some l.records := by
    simpa only [abiBytes_roundtrip] using l.decoded
  obtain ⟨_, hTmLen, _, hAfterTerms⟩ :=
    l.bind.after_cells_eq_wireViews arc mapErr mapErrOk ready unmasked registry l.preRows types hDec'
  let Q : Nat → Prop := fun u =>
    (∃ (w' : WireRow) (rec : TermRec),
      w'.slot.toNat = parse.artifact.wire.SELF_SLOT.val ∧
      l.records.terms[w'.index.toNat]? = some rec ∧
      u = srcT w') ∨
    RefsPlacedAt φ ρ srcCap tgtCap (TreeDeclOperand srcCells u) (TreeSpelling srcCells u)
  have hOfRes : ∀ w' k', WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w' k' →
      Q (srcT w') := by
    intro w' k' hw'
    by_cases hSelf : w'.slot.toNat = parse.artifact.wire.SELF_SLOT.val
    · obtain ⟨ref, rfl, hRefRes⟩ := hw'
      rcases resolve_fields hRefRes with ⟨_, localRows, hTab, hAt⟩ | ⟨hNe, _⟩
      · cases Result.ok_injective hTab
        have hLt : (wireRow ref).index.toNat < l.records.terms.length := by
          have hLt' : ref.index.val < l.bind.rows.terms.val.length := by
            simpa only [alloc.vec.Vec.deref, Slice.from_val] using (List.getElem?_eq_some_iff.mp hAt).1
          simpa [wireRow, hTmLen] using hLt'
        exact .inl ⟨wireRow ref, l.records.terms[(wireRow ref).index.toNat]'hLt, hSelf,
          List.getElem?_eq_getElem hLt, rfl⟩
      · exfalso
        apply hNe
        apply UScalar.eq_of_val_eq
        simpa [wireRow] using hSelf
    · exact .inr (hImpRefs w' k' hSelf hw')
  have hQClosed : ∀ i cell, Q i → srcCells.node i = some cell → ∀ c ∈ NodeView.children cell, Q c := by
    intro i cell hQi hCell c hc
    rcases hQi with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hRefs
    · have hEq : cell = wireNodeView srcD srcL srcT rec :=
        Option.some.inj (hCell.symm.trans (hSrcTerm w' rec hSelf hRecAt))
      rw [hEq, wireNodeView_children] at hc
      obtain ⟨wChild, hMem, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, _, _, hChildRes, _⟩ := hAfterTerms w'.index.toNat rec hRecAt
      obtain ⟨kChild, hkChild⟩ := hChildRes wChild hMem
      exact hOfRes wChild kChild hkChild
    · refine .inr ⟨?_, ?_⟩
      · intro n o hOp hAt
        exact hRefs.resolve (below_tree_decl_operand_child hCell hc hOp) hAt
      · intro s o hSp hAt
        exact hRefs.support (below_tree_spelling_child hCell hc hSp) hAt
  have hBelowQ : ∀ {i}, Below srcCells.node NodeView.children (srcT w) i → Q i := by
    intro i hBelow
    induction hBelow with
    | root => exact hOfRes w k hRes
    | child _ hP hM ih => exact hQClosed _ _ ih hP _ hM
  refine ⟨?_, ?_⟩
  · intro n o ⟨i, cell, hBelow, hCell, hMem⟩ hAt
    rcases hBelowQ hBelow with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hRefs
    · have hEq : cell = wireNodeView srcD srcL srcT rec :=
        Option.some.inj (hCell.symm.trans (hSrcTerm w' rec hSelf hRecAt))
      rw [hEq, wireNodeView_declarations] at hMem
      obtain ⟨wDecl, hDeclMem, rfl⟩ := List.mem_map.mp hMem
      obtain ⟨key, hKeyRes⟩ := l.bind.term_declRefs_resolve hDec' hRecAt wDecl hDeclMem
      obtain ⟨hKeyVal, addr, occ, hPlace, _⟩ := wire_decl_operand_placed placed names hKeyRes
      rw [← hDecl wDecl, hKeyVal]
      exact hDeclPlaced wDecl key addr occ hKeyRes hPlace o hAt
    · exact hRefs.resolve ⟨i, cell, Below.root, hCell, hMem⟩ hAt
  · intro s o ⟨i, cell, hBelow, hCell, hMem⟩ hAt
    rcases hBelowQ hBelow with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hRefs
    · have hEq : cell = wireNodeView srcD srcL srcT rec :=
        Option.some.inj (hCell.symm.trans (hSrcTerm w' rec hSelf hRecAt))
      rw [hEq] at hMem
      cases rec <;> simp [wireNodeView, NodeView.spellings] at hMem
      · exact hSupport s o (.inl hMem) hAt
      · exact hSupport s o (.inr hMem) hAt
    · exact hRefs.support ⟨i, cell, Below.root, hCell, hMem⟩ hAt

/-- Automatic `RefsPlacedAt` on every installed declaration row of a returning import,
covering both term-tree operands (`TreeDeclOperand`), kind-level declaration operands
(`RowView.kindDecls`), and literal spellings (`RowSpelling`). -/
theorem external_source_row_refs_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {srcRow : PlacedRow Nat} {φ : Placement → Placement} {ρ : Reloc}
    {srcCap tgtCap : Capture Nat}
    (l : ReceiverLocalAt I a epoch) (placed : PhysicalSectionPlacement l)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady l.before) (unmasked : l.before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK l.before)
    (types : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty)
    (names : RegistryNamesDecode l.before)
    {i : Nat} {rec : PayloadRec} (hRec : l.records.payload[i]? = some rec)
    {srcName : Nat} {srcN srcD srcL srcT : WireRow → Nat}
    (hSrcRow : srcRow.row = wireRowView srcName srcN srcD srcL srcT rec)
    (hDecl : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w))
    (hSrcTerm : ∀ (w : WireRow) (tmRec : TermRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
      l.records.terms[w.index.toNat]? = some tmRec →
      srcRow.cells.node (srcT w) = some (wireNodeView srcD srcL srcT tmRec))
    (hDeclPlaced : ∀ (w : WireRow) (key : U32) (addr : RowAddress) (occ : Placement),
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Declarations w key →
      placed.place addr = some occ →
      ∀ o, resolveAt srcCap (srcD w) = some o → resolveAt tgtCap key.val = some (φ o))
    (hSupport : ∀ s o, (s ∈ natLitNames ∨ s ∈ strLitNames) →
      supportAt srcCap s = some o → supportAt tgtCap s = some (φ o))
    (hImpRefs : ∀ (w : WireRow) (k : U32),
      w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k →
      RefsPlacedAt φ ρ srcCap tgtCap
        (TreeDeclOperand srcRow.cells (srcT w)) (TreeSpelling srcRow.cells (srcT w))) :
    RefsPlacedAt φ ρ srcCap tgtCap (RowOperand srcRow) (RowSpelling srcRow) := by
  obtain ⟨native, _, hFields, _⟩ := l.payload_at hRec
  obtain ⟨hTermRefs, _⟩ := payloadFieldsRead_refs_resolve hFields
  have hKindDeclRefs := payloadFieldsRead_kindDeclRefs_resolve hFields
  refine ⟨?_, ?_⟩
  · intro n o hOp hAt
    rcases hOp with ⟨root, hRoot, hTreeOp⟩ | hKindDecl
    · rw [hSrcRow, wireRowView_termRoots] at hRoot
      obtain ⟨w, hMem, rfl⟩ := List.mem_map.mp hRoot
      obtain ⟨k, hk⟩ := hTermRefs w hMem
      exact (external_source_tree_refs_placed l placed arc mapErr mapErrOk ready unmasked registry
        types names hDecl hSrcTerm hDeclPlaced hSupport hImpRefs hk).resolve hTreeOp hAt
    · rw [hSrcRow, wireRowView_kindDecls] at hKindDecl
      obtain ⟨wDecl, hDeclMem, rfl⟩ := List.mem_map.mp hKindDecl
      obtain ⟨key, hKeyRes⟩ := hKindDeclRefs wDecl hDeclMem
      obtain ⟨hKeyVal, addr, occ, hPlace, _⟩ := wire_decl_operand_placed placed names hKeyRes
      rw [← hDecl wDecl, hKeyVal]
      exact hDeclPlaced wDecl key addr occ hKeyRes hPlace o hAt
  · intro s o ⟨root, hRoot, hTreeSp⟩ hAt
    rw [hSrcRow, wireRowView_termRoots] at hRoot
    obtain ⟨w, hMem, rfl⟩ := List.mem_map.mp hRoot
    obtain ⟨k, hk⟩ := hTermRefs w hMem
    exact (external_source_tree_refs_placed l placed arc mapErr mapErrOk ready unmasked registry
      types names hDecl hSrcTerm hDeclPlaced hSupport hImpRefs hk).support hTreeSp hAt

/-! ### Lifting section wire views to `ItemPlaced` on arbitrary source items -/

/-- Pairing a source `ModuleItem` with a receiver `ReplayBlock` whose rows are installed from
`l.records.payload` via `external_source_section_row_placed` constructs `ItemPlaced O φ srcItem (.replay blk)`
directly from the wire views. -/
theorem external_source_block_itemPlaced {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {O : Origins Nat} {φ : Placement → Placement} {ρ : Reloc}
    {srcItem : ModuleItem Nat} {blk : ReplayBlock Nat}
    (l : ReceiverLocalAt I a epoch)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady l.before) (unmasked : l.before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK l.before)
    (types : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty)
    {srcN srcD srcL srcT : WireRow → Nat}
    (hName : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Names w = ρ.name (srcN w))
    (hDecl : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w))
    (hLevel : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Levels w = ρ.level (srcL w))
    (hTerm : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Terms w = ρ.node (srcT w))
    (hInj : Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)})
    (hSrcNodup : ((srcItem.rows id).map (·.occ)).Nodup)
    (hPair : List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
      ∃ (idx : Nat) (rec : PayloadRec) (srcName : Nat),
        l.records.payload[idx]? = some rec ∧
        sr.row = wireRowView srcName srcN srcD srcL srcT rec ∧
        sr.safeRecord = decide sr.row.Safe ∧
        rr.atReceiver = φ sr.occ ∧
        O.org rr.atReceiver = O.org sr.occ ∧
        rr.cells = artifactCells l.after ∧
        (decodeName id rr.cells rr.key).isSome ∧
        (∀ native : env.Decl, l.declarations.flatten[idx]? = some native →
          rr.installed = artifactRow native ∧ native.name.val = ρ.decl srcName) ∧
        (∀ (w : WireRow) (lvRec : LevelRec),
          w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
          l.records.levels[w.index.toNat]? = some lvRec →
          sr.cells.level (srcL w) = some (wireLevelView srcN srcL lvRec)) ∧
        (∀ (w : WireRow) (tmRec : TermRec),
          w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
          l.records.terms[w.index.toNat]? = some tmRec →
          sr.cells.node (srcT w) = some (wireNodeView srcD srcL srcT tmRec)) ∧
        (∀ (w : WireRow) (k : U32),
          w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
          WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k →
          LevelsPlaced sr.cells (artifactCells l.after) ρ (srcL w)) ∧
        (∀ (w : WireRow) (k : U32),
          w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
          WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k →
          TreePlaced sr.cells (artifactCells l.after) ρ (srcT w)))
      (srcItem.rows id) blk.rows) :
    ItemPlaced O φ srcItem (.replay blk) ∧
    (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
      rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells ρ sr.row rr.row) := by
  have hRowAt : ∀ {i : Nat} (hi₁ : i < (srcItem.rows id).length) (hi₂ : i < blk.rows.length),
      let sr := (srcItem.rows id)[i]'hi₁
      let rr := blk.rows[i]'hi₂
      ∃ (nm : Lean.Name),
        decodeName id rr.cells rr.key = some nm ∧
        rr.atReceiver = φ sr.occ ∧
        O.org rr.atReceiver = O.org sr.occ ∧
        decide rr.installed.Safe = sr.safeRecord ∧
        RowPlaced sr.cells rr.cells ρ sr.row rr.installed := by
    intro i hi₁ hi₂ sr rr
    have hRel := (List.forall₂_iff_get.mp hPair).2 i hi₁ hi₂
    simp only [List.get_eq_getElem] at hRel
    obtain ⟨idx, rec, srcName, hRec, hSrcRow, hSafe, hOcc, hOrg, hCells, hDecSome, hNat,
      hSrcLv, hSrcTm, hImpLv, hImpTm⟩ := hRel
    obtain ⟨native, hDeclAt, _, hPlaced⟩ :=
      external_source_section_row_placed l arc mapErr mapErrOk ready unmasked registry types
        hRec hSrcRow hName hDecl hLevel hTerm (fun n hn => (hNat n hn).2)
        hSrcLv hSrcTm hImpLv hImpTm
    obtain ⟨nm, hDec⟩ := Option.isSome_iff_exists.mp hDecSome
    have hInst := (hNat native hDeclAt).1
    rw [← hCells, ← hInst] at hPlaced
    exact ⟨nm, hDec, hOcc, hOrg, (rowPlaced_safe_eq hPlaced).trans hSafe.symm, hPlaced⟩
  have hItem : ItemPlaced O φ srcItem (.replay blk) := by
    refine ⟨hInj, ?_, ?_⟩
    · intro sr hsr
      obtain ⟨i, hi₁, hEq₁⟩ := List.mem_iff_getElem.mp hsr
      have hi₂ : i < blk.rows.length := hPair.length_eq ▸ hi₁
      obtain ⟨nm, hDec, hOcc, hOrg, hSafe, hPlaced⟩ := hRowAt hi₁ hi₂
      simp only [hEq₁] at hOcc hOrg hSafe hPlaced
      let rr := blk.rows[i]'hi₂
      refine ⟨⟨nm, rr.atReceiver, rr.installed, rr.cells, decide rr.installed.Safe⟩, ?_,
        hOcc, hOrg, hSafe, ρ, hPlaced⟩
      simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed]
      exact ⟨rr, List.getElem_mem hi₂, by rw [hDec]; rfl⟩
    · intro r' hr'
      simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed] at hr'
      obtain ⟨rr, hrr, hMap⟩ := hr'
      obtain ⟨nm, hDec, rfl⟩ := Option.map_eq_some_iff.mp hMap
      obtain ⟨i, hi₂, hEq₂⟩ := List.mem_iff_getElem.mp hrr
      have hi₁ : i < (srcItem.rows id).length := hPair.length_eq.symm ▸ hi₂
      obtain ⟨_, _, hOcc, _, hSafe, _⟩ := hRowAt hi₁ hi₂
      simp only [hEq₂] at hOcc hSafe
      exact ⟨(srcItem.rows id)[i]'hi₁, List.getElem_mem hi₁, hOcc, hSafe⟩
  refine ⟨hItem, ?_⟩
  intro sr hsr r' hr' hOccEq
  simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed] at hr'
  obtain ⟨rr, hrr, hMap⟩ := hr'
  obtain ⟨nm, hDec, rfl⟩ := Option.map_eq_some_iff.mp hMap
  obtain ⟨j, hj₂, hEq₂⟩ := List.mem_iff_getElem.mp hrr
  have hj₁ : j < (srcItem.rows id).length := hPair.length_eq.symm ▸ hj₂
  obtain ⟨_, _, hOccJ, _, _, hPlacedJ⟩ := hRowAt hj₁ hj₂
  simp only [hEq₂] at hOccJ hPlacedJ
  have hSameOcc : ((srcItem.rows id)[j]'hj₁).occ = sr.occ :=
    hInj (List.mem_map_of_mem (List.getElem_mem hj₁)) (List.mem_map_of_mem hsr)
      (hOccJ.symm.trans hOccEq)
  obtain ⟨k, hk₁, hEqK⟩ := List.mem_iff_getElem.mp hsr
  have hMapEq : ((srcItem.rows id).map (·.occ))[j]'(by simpa using hj₁) =
      ((srcItem.rows id).map (·.occ))[k]'(by simpa using hk₁) := by
    simp only [List.getElem_map, hEqK, hSameOcc]
  have hjk : j = k := (List.Nodup.getElem_inj_iff hSrcNodup).mp hMapEq
  subst hjk
  rw [← hEqK]
  exact hPlacedJ

/-! ### Composing `ModuleTheory.module_arms` across all blocks of an import (`ModuleCut.imported`) -/

/-- Inductively step `Inv fullInd C O Base` across a sequence of imported `ReplayBlock`s
using the third arm of `ModuleTheory.module_arms` (`replay_block`), producing a monotone
diagram extension `D₀.Le D'` containing `t₀.imported blocks`. -/
theorem import_blocks_inv {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (blocks : List (ReplayBlock Nat))
    {D₀ : TDiagramM} {t₀ : ModuleCut Nat} (ht₀ : D₀.inDom t₀)
    (inv₀ : Inv fullInd C O Base D₀)
    (hMono : ∀ D, D₀.Le D → BaseMono Base D)
    (hBlocks : ∀ (D : TDiagramM) (pre : List (ReplayBlock Nat)) (blk : ReplayBlock Nat)
      (suf : List (ReplayBlock Nat)),
      blocks = pre ++ blk :: suf →
      D₀.Le D →
      (ht : D.inDom (t₀.imported pre)) →
      Inv fullInd C O Base D →
      ¬ D.inDom ((t₀.imported pre).push (.replay blk)) ∧
      C.qualifiedReplay blk = false ∧
      OrgInj id O ((t₀.imported pre).push (.replay blk)) ∧
      Nonempty (TransportReady D C O (t₀.imported pre) (.replay blk) ht)) :
    ∃ D' : TDiagramM, D₀.Le D' ∧ D'.inDom (t₀.imported blocks) ∧ Inv fullInd C O Base D' := by
  induction blocks generalizing D₀ t₀ with
  | nil =>
    exact ⟨D₀, TDiagramM.Le.refl D₀, ht₀, inv₀⟩
  | cons blk rest ih =>
    obtain ⟨hFresh, hInput, hOrgInj, ⟨hReady⟩⟩ :=
      hBlocks D₀ List.nil blk rest rfl (TDiagramM.Le.refl D₀) ht₀ inv₀
    obtain ⟨W₁, hInv₁⟩ :=
      (module_arms fullInd C O Base).2.2.1 D₀ t₀ blk ht₀ inv₀ (hMono D₀ (TDiagramM.Le.refl D₀))
        hFresh hInput hOrgInj hReady
    let D₁ := D₀.extend (t₀.push (.replay blk)) W₁ (TDiagramM.closes_push ht₀)
    have hLe₀₁ : D₀.Le D₁ := D₀.extend_le _ _ _
    have ht₁ : D₁.inDom (t₀.push (.replay blk)) := TDiagramM.extend_self _ _ _ _
    obtain ⟨D', hLe₁, hDom', hInv'⟩ := ih ht₁ hInv₁
      (fun D hLe => hMono D (hLe₀₁.trans hLe))
      (fun D pre b' suf hEq hLe ht hInv =>
        hBlocks D (blk :: pre) b' suf (by simpa only [List.cons_append] using congrArg (blk :: ·) hEq)
          (hLe₀₁.trans hLe) ht hInv)
    exact ⟨D', hLe₀₁.trans hLe₁, hDom', hInv'⟩

/-- End-to-end semantic import bridge for a returning acquisition (`ReceiverAt I a`):
given a reachable pre-state (`ModuleInputAt`), a source section matching `l.records` through
`wireLevelView`/`wireNodeView`/`wireRowView`, and per-block diagram readiness (with `ItemPlaced`,
`RowPlaced`, and `RefsPlacedAt` discharged from `ReceiverAt` and `ModuleWireView`), stepping
`ModuleTheory.module_arms` across all `l.blocks` produces a monotone diagram extension `D₀.Le D'`
realizing `t₀.imported l.blocks` with `Inv fullInd C O Base D'`. -/
theorem import_section_replay_bridge {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (recv : ReceiverAt I a)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    {D₀ : TDiagramM} {t₀ : ModuleCut Nat} (ht₀ : D₀.inDom t₀)
    (inv₀ : Inv fullInd C O Base D₀)
    (hMono : ∀ D, D₀.Le D → BaseMono Base D)
    (hBlockStep : ∀ (D : TDiagramM) (pre : List (ReplayBlock Nat)) (blk : ReplayBlock Nat)
      (suf : List (ReplayBlock Nat)),
      recv.localReturn.blocks = pre ++ blk :: suf →
      D₀.Le D →
      (ht : D.inDom (t₀.imported pre)) →
      Inv fullInd C O Base D →
      ∃ (φ : Placement → Placement) (ρ : Reloc) (srcN srcD srcL srcT : WireRow → Nat),
        let l := recv.localReturn
        let srcItem := O.homeItem (O.orgRec (.replay blk))
        ¬ D.inDom ((t₀.imported pre).push (.replay blk)) ∧
        C.qualifiedReplay blk = false ∧
        OrgInj id O ((t₀.imported pre).push (.replay blk)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Names w = ρ.name (srcN w)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Levels w = ρ.level (srcL w)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Terms w = ρ.node (srcT w)) ∧
        Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)} ∧
        ((srcItem.rows id).map (·.occ)).Nodup ∧
        List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
          ∃ (idx : Nat) (rec : PayloadRec) (srcName : Nat),
            l.records.payload[idx]? = some rec ∧
            sr.row = wireRowView srcName srcN srcD srcL srcT rec ∧
            sr.safeRecord = decide sr.row.Safe ∧
            rr.atReceiver = φ sr.occ ∧
            O.org rr.atReceiver = O.org sr.occ ∧
            rr.cells = artifactCells l.after ∧
            (decodeName id rr.cells rr.key).isSome ∧
            (∀ native : env.Decl, l.declarations.flatten[idx]? = some native →
              rr.installed = artifactRow native ∧ native.name.val = ρ.decl srcName) ∧
            (∀ (w : WireRow) (lvRec : LevelRec),
              w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
              l.records.levels[w.index.toNat]? = some lvRec →
              sr.cells.level (srcL w) = some (wireLevelView srcN srcL lvRec)) ∧
            (∀ (w : WireRow) (tmRec : TermRec),
              w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
              l.records.terms[w.index.toNat]? = some tmRec →
              sr.cells.node (srcT w) = some (wireNodeView srcD srcL srcT tmRec)) ∧
            (∀ (w : WireRow) (k : U32),
              w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
              WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k →
              LevelsPlaced sr.cells (artifactCells l.after) ρ (srcL w)) ∧
            (∀ (w : WireRow) (k : U32),
              w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
              WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k →
              TreePlaced sr.cells (artifactCells l.after) ρ (srcT w)))
          (srcItem.rows id) blk.rows ∧
        (ItemPlaced O φ srcItem (.replay blk) →
          (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
            rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells ρ sr.row rr.row) →
          Nonempty (TransportReady D C O (t₀.imported pre) (.replay blk) ht))) :
    ∃ D' : TDiagramM, D₀.Le D' ∧ D'.inDom (t₀.imported recv.localReturn.blocks) ∧
      Inv fullInd C O Base D' := by
  let l := recv.localReturn
  have hTypes : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty :=
    fun key row h => preInput.types key row ((env_get_rows l.preRows key row).mpr h)
  apply import_blocks_inv l.blocks ht₀ inv₀ hMono
  intro D pre blk suf hSplit hLe ht hInv
  obtain ⟨φ, ρ, srcN, srcD, srcL, srcT, hFresh, hInput, hOrgInj, hN, hD, hL, hT,
    hInj, hNodup, hPair, hToReady⟩ := hBlockStep D pre blk suf hSplit hLe ht hInv
  obtain ⟨hItem, hRowPlaced⟩ := external_source_block_itemPlaced l arc mapErr mapErrOk
    preInput.ready unmasked preInput.universes hTypes hN hD hL hT hInj hNodup hPair
  exact ⟨hFresh, hInput, hOrgInj, hToReady hItem hRowPlaced⟩

/-- Construct `TransportReady D C O t₀ (.replay blk) ht₀` directly from `ReceiverAt`,
discharging `place : ItemPlaced`, `rel : RowPlaced`, and `refs : RefsPlacedAt` automatically
from the decoded section wire views (`ModuleWireView`) and `PhysicalSectionPlacement`. -/
noncomputable def transportReady_of_receiver {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {C : CaptureData Nat} {O : Origins Nat}
    {D : TDiagramM} {t₀ : ModuleCut Nat} {blk : ReplayBlock Nat} (ht₀ : D.inDom t₀)
    (recv : ReceiverAt I a)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    (names : RegistryNamesDecode recv.localReturn.before)
    (h₀ : D.inDom (O.home₀ (O.orgRec (.replay blk))))
    (h₁ : D.inDom (O.home₁ (O.orgRec (.replay blk))))
    (certified : ∀ b', O.homeItem (O.orgRec (.replay blk)) = .replay b' → C.qualifiedReplay b' = true)
    (φ : Placement → Placement) (ρ : Reloc)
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
        (C.capture r.occ (axiomSite (.replay blk))).cells ρ r₀.row.ty ∧
      RefsPlacedAt φ ρ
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
    {srcN srcD srcL srcT : WireRow → Nat}
    (hName : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Names w = ρ.name (srcN w))
    (hDecl : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w))
    (hLevel : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Levels w = ρ.level (srcL w))
    (hTerm : ∀ w, resolveWire recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Terms w = ρ.node (srcT w))
    (hInj : Set.InjOn φ {o | o ∈ ((O.homeItem (O.orgRec (.replay blk))).rows id).map (·.occ)})
    (hPair : List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
      ∃ (idx : Nat) (rec : PayloadRec) (srcName : Nat),
        recv.localReturn.records.payload[idx]? = some rec ∧
        sr.row = wireRowView srcName srcN srcD srcL srcT rec ∧
        sr.safeRecord = decide sr.row.Safe ∧
        rr.atReceiver = φ sr.occ ∧
        O.org rr.atReceiver = O.org sr.occ ∧
        rr.cells = artifactCells recv.localReturn.after ∧
        (decodeName id rr.cells rr.key).isSome ∧
        (∀ native : env.Decl, recv.localReturn.declarations.flatten[idx]? = some native →
          rr.installed = artifactRow native ∧ native.name.val = ρ.decl srcName) ∧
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
          LevelsPlaced sr.cells (artifactCells recv.localReturn.after) ρ (srcL w)) ∧
        (∀ (w : WireRow) (k : U32),
          w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
          WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Terms w k →
          TreePlaced sr.cells (artifactCells recv.localReturn.after) ρ (srcT w)))
      ((O.homeItem (O.orgRec (.replay blk))).rows id) blk.rows)
    (hDeclPlaced : ∀ sr ∈ (O.homeItem (O.orgRec (.replay blk))).rows id,
      ∀ rr ∈ (ModuleItem.replay blk).rows id, rr.occ = φ sr.occ →
      ∀ site, RowReadSite.InRow sr.row site →
      ∀ (w : WireRow) (key : U32) (addr : RowAddress) (occ : Placement),
        WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Declarations w key →
        recv.placement.place addr = some occ →
        ∀ o, resolveAt (capAt id C (O.home₁ (O.orgRec (.replay blk))) sr.occ (.installed site)) (srcD w) = some o →
          resolveAt (capAt id C (t₀.push (.replay blk)) rr.occ (.installed (RowReadSite.reloc ρ site))) key.val = some (φ o))
    (hSupport : ∀ sr ∈ (O.homeItem (O.orgRec (.replay blk))).rows id,
      ∀ rr ∈ (ModuleItem.replay blk).rows id, rr.occ = φ sr.occ →
      ∀ site, RowReadSite.InRow sr.row site →
      ∀ s o, (s ∈ natLitNames ∨ s ∈ strLitNames) →
        supportAt (capAt id C (O.home₁ (O.orgRec (.replay blk))) sr.occ (.installed site)) s = some o →
        supportAt (capAt id C (t₀.push (.replay blk)) rr.occ (.installed (RowReadSite.reloc ρ site))) s = some (φ o))
    (hImpRefs : ∀ sr ∈ (O.homeItem (O.orgRec (.replay blk))).rows id,
      ∀ rr ∈ (ModuleItem.replay blk).rows id, rr.occ = φ sr.occ →
      ∀ site, RowReadSite.InRow sr.row site →
      ∀ (w : WireRow) (k : U32),
        w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
        WireRefResolves recv.localReturn.bind.rows recv.localReturn.bind.replay.imported.deref .Terms w k →
        RefsPlacedAt φ ρ
          (capAt id C (O.home₁ (O.orgRec (.replay blk))) sr.occ (.installed site))
          (capAt id C (t₀.push (.replay blk)) rr.occ (.installed (RowReadSite.reloc ρ site)))
          (TreeDeclOperand sr.cells (srcT w)) (TreeSpelling sr.cells (srcT w))) :
    TransportReady D C O t₀ (.replay blk) ht₀ := by
  let l := recv.localReturn
  have hTypes : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty :=
    fun key row h => preInput.types key row ((env_get_rows l.preRows key row).mpr h)
  have hSrcNodup : (((O.homeItem (O.orgRec (.replay blk))).rows id).map (·.occ)).Nodup := by
    have hCutNodup := rowsS.1
    simp only [Origins.home₁, ModuleCut.rows, List.map_append] at hCutNodup
    exact (List.nodup_append.mp hCutNodup).2.1
  obtain ⟨hItem, hRowPlaced⟩ := external_source_block_itemPlaced l arc mapErr mapErrOk
    preInput.ready unmasked preInput.universes hTypes hName hDecl hLevel hTerm hInj hSrcNodup hPair
  refine ⟨h₀, h₁, certified, φ, m, embed, hItem, rowsS, rowsT, matchS, quotUnique, matchT,
    memberRow, capPlaced, cellsS, cellsT, params, fun _ => ρ, hRowPlaced, ?_, axiomSites, reservedSites⟩
  intro sr hsr rr hrr hOcc site hSite
  obtain ⟨k, hk₁, hEqK⟩ := List.mem_iff_getElem.mp hsr
  have hk₂ : k < blk.rows.length := hPair.length_eq ▸ hk₁
  have hRel := (List.forall₂_iff_get.mp hPair).2 k hk₁ hk₂
  simp only [List.get_eq_getElem, hEqK] at hRel
  obtain ⟨idx, rec, srcName, hRec, hSrcRow, _, _, _, _, _, _, _, hSrcTm, _, _⟩ := hRel
  exact external_source_row_refs_placed l recv.placement arc mapErr mapErrOk preInput.ready
    unmasked preInput.universes hTypes names hRec hSrcRow hDecl hSrcTm
    (hDeclPlaced sr hsr rr hrr hOcc site hSite)
    (hSupport sr hsr rr hrr hOcc site hSite)
    (hImpRefs sr hsr rr hrr hOcc site hSite)

/-! ### Unconditional A2 manifest-dependency agreement on reachable inputs (`ModuleInputAt`) -/

/-- On any reachable input (`ModuleInputAt l.before a.event.val`), every sparse manifest
dependency of a returning import satisfies `InstalledSectionIdAt` unconditionally (without
an external `hNameAt` premise), discharging amendment A2 ("manifest dependencies at return")
together with `WriterAt.manifest_dependencies_at_return`. -/
theorem ReceiverLocalAt.manifest_dependencies_of_input {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = [])
    (own : RegistryOwnership l.before) :
    l.records.manifest.toolchain = a.value.arg.toolchain ∧
    List.Forall₂ InstalledSectionIdAt l.bind.imports.modules.val
      (l.records.manifest.direct.map fun d => ⟨d.1, l.records.manifest.toolchain, d.2⟩) ∧
    ∃ refs : List SparseRef,
      List.Forall₂ (fun dep sid =>
        SparseRefAt l.bind.opened l.module.index l.module.toolchain dep ∧
        InstalledSectionIdAt dep.2.2 sid)
        refs (l.records.manifest.sparse.map fun d => ⟨d.1, l.records.manifest.toolchain, d.2⟩) := by
  obtain ⟨hTool, hDirect, _⟩ := l.manifest_dependencies_at_return
  obtain ⟨hRegEq, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hIdxEq, _⟩, _⟩ :=
    l.bind.opened_rows_registry arc mapErrOk l.preRows unmasked
  refine ⟨hTool, hDirect, l.sparse_installed_section_ids ?_⟩
  intro i entry spelling hReg hIdx
  have hRegBefore : moduleMapGet l.before.views.artifacts i = Result.ok (some entry) :=
    (hRegEq i).symm.trans hReg
  have hIdxBefore : parse.views.Input.native_module_index l.before spelling = Result.ok (some i) := by
    unfold parse.views.Input.native_module_index at hIdx ⊢
    simpa only [hIdxEq] using hIdx
  exact own.entry_name_of_index hRegBefore hIdxBefore

/-! ### Placed chain (`PlacedChain` / `PlacedDelta` core) for a returning import (`ReceiverAt`) -/

private theorem imported_append (t : ModuleCut Nat) (xs ys : List (ReplayBlock Nat)) :
    t.imported (xs ++ ys) = (t.imported xs).imported ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons b bs ih => exact ih (t.push (.replay b))

private theorem isPrefix_trans {a b c : ModuleCut Nat} (h1 : a.IsPrefix b) (h2 : b.IsPrefix c) :
    a.IsPrefix c := by
  induction h2 with
  | refl => exact h1
  | push x _ ih => exact .push x ih

private theorem imported_isPrefix (t : ModuleCut Nat) (bs : List (ReplayBlock Nat)) :
    t.IsPrefix (t.imported bs) := by
  induction bs generalizing t with
  | nil => exact .refl t
  | cons b bs ih =>
    exact isPrefix_trans (.push (.replay b) (.refl t)) (ih (t.push (.replay b)))

private theorem imported_take_succ (t : ModuleCut Nat) (bs : List (ReplayBlock Nat))
    {j : Nat} (hj : j < bs.length) :
    t.imported (bs.take (j + 1)) = (t.imported (bs.take j)).push (.replay (bs[j])) := by
  rw [List.take_succ_eq_append_getElem hj, imported_append]
  rfl

private theorem imported_root (t : ModuleCut Nat) (bs : List (ReplayBlock Nat)) :
    (t.imported bs).root = t.root := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => exact (ih (t.push (.replay b))).trans rfl

private theorem chain_root_eq {k : Nat} {src : Fin (k + 1) → ModuleCut Nat}
    {srcItem : Fin k → ModuleItem Nat}
    (srcPush : ∀ j : Fin k, src j.succ = (src j.castSucc).push (srcItem j))
    (j : Fin (k + 1)) : (src j).root = (src (Fin.last k)).root := by
  suffices ∀ (n : Nat) (j : Fin (k + 1)), j.val + n = k → (src j).root = (src (Fin.last k)).root from
    this (k - j.val) j (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = Fin.last k := Fin.ext (by simpa using hj)
    rfl
  | succ n ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    have hStep : (src j'.succ).root = (src j'.castSucc).root := by
      rw [srcPush j']; rfl
    exact hStep.symm.trans (ih j'.succ (by simp at hj ⊢; omega))

/-- End-to-end `PlacedChain` (`PlacedDelta` core) bridge for a returning acquisition (`ReceiverAt I a`):
given a source block chain `src : Fin (k + 1) → ModuleCut Nat` in `D₀` (originating at a fresh cut)
whose blocks correspond to `recv.localReturn.blocks` under one placement map `φ`, stepping
`ModuleTheory.module_arms` across all `recv.localReturn.blocks` yields a monotone diagram extension
`D₀.Le D'` realizing `t₀.imported recv.localReturn.blocks` with `Inv fullInd C O Base D'`, `CutOKM`
(`RealizesM`, `EnvWF`, `CatOKM`, `LedgerM`), world morphisms `mor j` at every prefix, a complete
`PlacedChain D' k src tgt _ _ φ mor` (with `ExtAt`, `StepSquare`, and `routes` commutativity),
and exact `RecAllowed` preservation at every prefix `j`. -/
theorem import_section_placed_chain {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (recv : ReceiverAt I a)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    {D₀ : TDiagramM} {t₀ : ModuleCut Nat} (ht₀ : D₀.inDom t₀)
    (inv₀ : Inv fullInd C O Base D₀)
    (hMono : ∀ D, D₀.Le D → BaseMono Base D)
    (hBlockStep : ∀ (D : TDiagramM) (pre : List (ReplayBlock Nat)) (blk : ReplayBlock Nat)
      (suf : List (ReplayBlock Nat)),
      recv.localReturn.blocks = pre ++ blk :: suf →
      D₀.Le D →
      (ht : D.inDom (t₀.imported pre)) →
      Inv fullInd C O Base D →
      ∃ (φ : Placement → Placement) (ρ : Reloc) (srcN srcD srcL srcT : WireRow → Nat),
        let l := recv.localReturn
        let srcItem := O.homeItem (O.orgRec (.replay blk))
        ¬ D.inDom ((t₀.imported pre).push (.replay blk)) ∧
        C.qualifiedReplay blk = false ∧
        OrgInj id O ((t₀.imported pre).push (.replay blk)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Names w = ρ.name (srcN w)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Levels w = ρ.level (srcL w)) ∧
        (∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Terms w = ρ.node (srcT w)) ∧
        Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)} ∧
        ((srcItem.rows id).map (·.occ)).Nodup ∧
        List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
          ∃ (idx : Nat) (rec : PayloadRec) (srcName : Nat),
            l.records.payload[idx]? = some rec ∧
            sr.row = wireRowView srcName srcN srcD srcL srcT rec ∧
            sr.safeRecord = decide sr.row.Safe ∧
            rr.atReceiver = φ sr.occ ∧
            O.org rr.atReceiver = O.org sr.occ ∧
            rr.cells = artifactCells l.after ∧
            (decodeName id rr.cells rr.key).isSome ∧
            (∀ native : env.Decl, l.declarations.flatten[idx]? = some native →
              rr.installed = artifactRow native ∧ native.name.val = ρ.decl srcName) ∧
            (∀ (w : WireRow) (lvRec : LevelRec),
              w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
              l.records.levels[w.index.toNat]? = some lvRec →
              sr.cells.level (srcL w) = some (wireLevelView srcN srcL lvRec)) ∧
            (∀ (w : WireRow) (tmRec : TermRec),
              w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
              l.records.terms[w.index.toNat]? = some tmRec →
              sr.cells.node (srcT w) = some (wireNodeView srcD srcL srcT tmRec)) ∧
            (∀ (w : WireRow) (k : U32),
              w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
              WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k →
              LevelsPlaced sr.cells (artifactCells l.after) ρ (srcL w)) ∧
            (∀ (w : WireRow) (k : U32),
              w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
              WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k →
              TreePlaced sr.cells (artifactCells l.after) ρ (srcT w)))
          (srcItem.rows id) blk.rows ∧
        (ItemPlaced O φ srcItem (.replay blk) →
          (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
            rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells ρ sr.row rr.row) →
          Nonempty (TransportReady D C O (t₀.imported pre) (.replay blk) ht)))
    {src : Fin (recv.localReturn.blocks.length + 1) → ModuleCut Nat}
    {srcItem : Fin recv.localReturn.blocks.length → ModuleItem Nat}
    (srcIn₀ : ∀ j, D₀.inDom (src j))
    (srcPush : ∀ j : Fin recv.localReturn.blocks.length, src j.succ = (src j.castSucc).push (srcItem j))
    {eSrc eTgt : Nat}
    (hSrcRoot : (src (Fin.last recv.localReturn.blocks.length)).root = .fresh eSrc)
    (hTgtRoot : t₀.root = .fresh eTgt)
    (hSameOrigin : ∀ (x : ModuleItem Nat) κ,
      ∀ r ∈ x.rows id, ∀ r' ∈ (O.homeItem κ).rows id, O.org r.occ = O.org r'.occ → O.orgRec x = κ)
    (hSameRec : ∀ j : Fin recv.localReturn.blocks.length,
      O.orgRec (.replay (recv.localReturn.blocks[j])) = O.orgRec (srcItem j))
    {φ : Placement → Placement}
    (hEmbed : ∀ j : Fin (recv.localReturn.blocks.length + 1),
      OriginEmbedding id O (src j) (t₀.imported (recv.localReturn.blocks.take j.val)) φ) :
    let l := recv.localReturn
    let k := l.blocks.length
    let tgt : Fin (k + 1) → ModuleCut Nat := fun j => t₀.imported (l.blocks.take j.val)
    ∃ (D' : TDiagramM) (_ : D₀.Le D') (hd' : D'.inDom (t₀.imported l.blocks))
      (srcIn : ∀ j, D'.inDom (src j)) (tgtIn : ∀ j, D'.inDom (tgt j)),
      Inv fullInd C O Base D' ∧
      CutOKM fullInd C O Base D' (t₀.imported l.blocks) hd' ∧
      ∃ (mor : ∀ j, WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) φ),
        Nonempty (PlacedChain D' k src tgt srcIn tgtIn φ mor) ∧
        (∀ j {ι : Metalean.IndSig} (η : Metalean.Head (D'.world _ (srcIn j)).ζ (.inductive ι)) {ℓ : Nat}
            (ls : Fin ι.nlevels → Metalean.Level ℓ) (v : Metalean.Level ℓ),
          ((D'.world _ (tgtIn j)).E.get ((mor j).ρ.apply η)).block.RecAllowed ls v ↔
            ((D'.world _ (srcIn j)).E.get η).block.RecAllowed ls v) := by
  intro l k tgt
  obtain ⟨D', hLe, hd', inv'⟩ :=
    import_section_replay_bridge recv arc mapErr mapErrOk preInput unmasked ht₀ inv₀ hMono hBlockStep
  have srcIn : ∀ j, D'.inDom (src j) := fun j => hLe.inDom (srcIn₀ j)
  have tgtIn : ∀ j : Fin (k + 1), D'.inDom (tgt j) := by
    intro j
    have hSplit : l.blocks = l.blocks.take j.val ++ l.blocks.drop j.val := (List.take_append_drop j.val l.blocks).symm
    have hPre : (tgt j).IsPrefix (t₀.imported l.blocks) := by
      dsimp only [tgt]
      conv_rhs => rw [hSplit, imported_append]
      exact imported_isPrefix _ _
    exact hPre.inDom hd'
  have hc : Coherent D' O := inv'.coherent (fun _ x _ κ _ r hr r' hr' h => hSameOrigin x κ r hr r' hr' h)
  have hMorEx : ∀ j : Fin (k + 1), Nonempty (WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) φ) := by
    intro j
    exact coherence hc inv'.fresh (src j) (srcIn j) ((chain_root_eq srcPush j).trans hSrcRoot)
      (tgt j) (tgtIn j) ((imported_root t₀ (l.blocks.take j.val)).trans hTgtRoot) φ (hEmbed j)
  let mor : ∀ j, WMor (D'.world _ (srcIn j)) (D'.world _ (tgtIn j)) φ := fun j => Classical.choice (hMorEx j)
  have tgtPush : ∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (.replay (l.blocks[j])) := by
    intro j
    exact imported_take_succ t₀ l.blocks j.isLt
  have hChain : Nonempty (PlacedChain D' k src tgt srcIn tgtIn φ mor) :=
    placedChain hc mor srcItem (fun j => .replay (l.blocks[j])) srcPush tgtPush hSameRec hEmbed
  exact ⟨D', hLe, hd', srcIn, tgtIn, inv', (inv'.ok _ hd').1, mor, hChain,
    fun j {_} η {_} ls v => recAllowed_mor (mor j) η ls v⟩

end Layered.Check.ModuleCodec
