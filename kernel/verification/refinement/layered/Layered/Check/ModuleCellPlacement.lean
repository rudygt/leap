import Layered.Check.ModulePayloadPlacement
import Layered.Check.ModulePayloadStore
import ModuleTheory.ItemPlacement

/-! # Cell-tree placement (`LevelsPlaced`, `TreePlaced`, `RowPlaced`) across section artifacts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Session Layered.Terms

namespace Layered.Check.ModuleCodec

/-! ### Generic closure lemmas for `LevelsPlaced` and `TreePlaced` -/

/-- Any level predicate closed under `LevelView.children` whose cells are relocated
gives `LevelsPlaced` from every member root. -/
theorem levelsPlaced_of_closed {a b : Cells Nat} {ρ : Reloc} {P : Nat → Prop}
    (hClosed : ∀ v lv, P v → a.level v = some lv → ∀ c ∈ LevelView.children lv, P c)
    (hStep : ∀ v lv, P v → a.level v = some lv →
      b.level (ρ.level v) = some (LevelView.reloc ρ lv))
    {root : Nat} (hRoot : P root) :
    LevelsPlaced a b ρ root := by
  intro v lv hBelow hCell
  have hPv : P v := by
    clear hCell
    induction hBelow with
    | root => exact hRoot
    | child _ hParent hMem ih => exact hClosed _ _ ih hParent _ hMem
  exact hStep v lv hPv hCell

/-- Any node predicate closed under `NodeView.children` and feeding a closed level
predicate through `NodeView.levels` gives `TreePlaced` from every member root. -/
theorem treePlaced_of_closed {a b : Cells Nat} {ρ : Reloc} {Q P : Nat → Prop}
    (hNodeClosed : ∀ i cell, Q i → a.node i = some cell → ∀ c ∈ NodeView.children cell, Q c)
    (hNodeLevels : ∀ i cell, Q i → a.node i = some cell → ∀ u ∈ NodeView.levels cell, P u)
    (hLevelClosed : ∀ v lv, P v → a.level v = some lv → ∀ c ∈ LevelView.children lv, P c)
    (hNodeStep : ∀ i cell, Q i → a.node i = some cell →
      b.node (ρ.node i) = some (NodeView.reloc ρ cell))
    (hLevelStep : ∀ v lv, P v → a.level v = some lv →
      b.level (ρ.level v) = some (LevelView.reloc ρ lv))
    {root : Nat} (hRoot : Q root) :
    TreePlaced a b ρ root where
  node {i cell} hBelow hCell := by
    have hQi : Q i := by
      clear hCell
      induction hBelow with
      | root => exact hRoot
      | child _ hParent hMem ih => exact hNodeClosed _ _ ih hParent _ hMem
    exact hNodeStep i cell hQi hCell
  level {i cell u v lv} hBelow hCell hLev hLvBelow hLvCell := by
    have hQi : Q i := by
      clear hCell hLev hLvBelow hLvCell
      induction hBelow with
      | root => exact hRoot
      | child _ hParent hMem ih => exact hNodeClosed _ _ ih hParent _ hMem
    exact levelsPlaced_of_closed hLevelClosed hLevelStep (hNodeLevels i cell hQi hCell u hLev)
      v lv hLvBelow hLvCell

/-! ### Physical arena cell projections -/

theorem levelIndex_levelV (u : level_ast.Univ) : levelIndex (levelV u) = levelView u := by
  cases u <;> rfl

theorem nodeSame_physicalNodeV {a b : expr_ast.Node} (hs : NodeSame a b) :
    physicalNodeV a = physicalNodeV b := by
  cases a <;> cases b <;> simp only [NodeSame] at hs
  all_goals simp only [physicalNodeV, nodeV]
  · rw [hs]
  · rw [hs]
  · rw [hs]
  · rw [hs.1, hs.2]
  · rw [hs.1, hs.2]
  · rw [hs.1, hs.2]
  · rw [hs.1, hs.2]
  · rw [hs.1, hs.2.1, hs.2.2]
  · rw [hs.1, hs.2.1, hs.2.2]
  · exact congrArg NodeView.natLit hs
  · rw [hs]

/-- Artifact term construction preserves `StorageWF`, grows `nodes`, and places a node
with the exact same `physicalNodeV` at the returned handle. -/
theorem construct_artifact_cell {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (hwf : StorageWF s)
    (call : scope_backend.Storage.construct_artifact s node poly = Result.ok (some key, s')) :
    StorageWF s' ∧ ArenaExtends s.nodes s'.nodes ∧
      ∃ stored, arenaCell s'.nodes key.val = some stored ∧ physicalNodeV stored = physicalNodeV node := by
  obtain ⟨wf', grows, ⟨stored, hCell, hSame⟩, _, _⟩ := storage_node_spec hwf call
  exact ⟨wf', grows, stored, hCell, nodeSame_physicalNodeV hSame⟩

theorem TermRowsRead.nodes_extends {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals)
    (hwf : StorageWF input.t.scope) :
    ArenaExtends input.t.scope.nodes out.t.scope.nodes := by
  induction trace with
  | nil => exact .refl _
  | cons _ _ _ intern _ _ _ ih =>
    obtain ⟨nextWf, grows, _⟩ := construct_artifact_cell hwf intern
    exact grows.trans (ih nextWf)

/-- Reading a term row from a `TermRowsRead` trace exposes its exact `physicalNodeV` cell
in the final output store of the term-table pass. -/
theorem TermRowsRead.cell_at {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals)
    (hwf : StorageWF input.t.scope)
    {i : Nat} {record : TermRec} {key : U32} (selected : records[i]? = some (record, key)) :
    ∃ (atRows : parse.artifact.arena.Rows) (fields : expr_ast.Node),
      atRows = { rows with terms := atRows.terms } ∧
      atRows.terms.val = rows.terms.val ++ (records.take i).map Prod.snd ∧
      TermNodeAt atRows imports record fields ∧
      (artifactCells out).node key.val = some (physicalNodeV fields) := by
  induction trace generalizing i with
  | nil => simp at selected
  | @cons input reader rows needs literals literals' after need poly node rec
      scope k termRows nextNeeds rest out endReader outRows outNeeds outLiterals
      _ operands _ intern assign _ restRead ih =>
    obtain ⟨wf', _, stored, hStored, hSame⟩ := construct_artifact_cell hwf intern
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
      have restGrows : ArenaExtends scope.nodes out.t.scope.nodes :=
        restRead.nodes_extends wf'
      refine ⟨rows, node, rfl, by simp, operands, ?_⟩
      simp only [artifactCells, restGrows _ _ hStored, Option.map_some, hSame]
    | succ i =>
      obtain ⟨atRows, fields, frame, termsAt, nodeAt, cellAt⟩ :=
        ih wf' (by simpa using selected)
      refine ⟨atRows, fields, by rw [frame], ?_, nodeAt, cellAt⟩
      simpa only [Leap.Refinement.Models.vec_push_val assign, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using termsAt

/-- Comparing two receivers' `LevelRecordAt` on the same `LevelRec` relocates `levelView`
and agrees on the parameter flag. -/
theorem level_record_placed {ρ : Reloc}
    {rows₁ rows₂ : parse.artifact.arena.Rows}
    {imports₁ imports₂ : Slice parse.artifact.InstalledRows}
    (hNames : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Names wire k₁ →
      WireRefResolves rows₂ imports₂ .Names wire k₂ →
      k₂.val = ρ.name k₁.val)
    (hLevels : ∀ l r u v a b, wireRow l = wireRow r →
      LevelRowAt rows₁ imports₁ l u a → LevelRowAt rows₂ imports₂ r v b →
      v.val = ρ.level u.val ∧ a = b)
    {record : LevelRec} {u₁ u₂ : Universe} {b₁ b₂ : Bool}
    (h₁ : LevelRecordAt rows₁ imports₁ b₁ record u₁)
    (h₂ : LevelRecordAt rows₂ imports₂ b₂ record u₂) :
    levelView u₂ = LevelView.reloc ρ (levelView u₁) ∧ b₁ = b₂ := by
  cases record <;> cases u₁ <;> try exact h₁.elim
  all_goals cases u₂ <;> try exact h₂.elim
  case zero.Zero.Zero => exact ⟨rfl, h₁.trans h₂.symm⟩
  case param.Param.Param =>
    obtain ⟨rfl, r₁, hr₁, res₁⟩ := h₁
    obtain ⟨rfl, r₂, hr₂, res₂⟩ := h₂
    exact ⟨congrArg LevelView.param (hNames _ _ _ ⟨r₁, hr₁.symm, res₁⟩ ⟨r₂, hr₂.symm, res₂⟩), rfl⟩
  case succ.Succ.Succ =>
    obtain ⟨r₁, hr₁, res₁⟩ := h₁
    obtain ⟨r₂, hr₂, res₂⟩ := h₂
    obtain ⟨hLv, hB⟩ := hLevels _ _ _ _ _ _ (hr₁.trans hr₂.symm) res₁ res₂
    exact ⟨congrArg LevelView.succ hLv, hB⟩
  case max.Max.Max | imax.IMax.IMax =>
    obtain ⟨l₁, r₁, fl₁, fr₁, hl₁, hr₁, rfl, resL₁, resR₁⟩ := h₁
    obtain ⟨l₂, r₂, fl₂, fr₂, hl₂, hr₂, rfl, resL₂, resR₂⟩ := h₂
    obtain ⟨hL, hFL⟩ := hLevels _ _ _ _ _ _ (hl₁.trans hl₂.symm) resL₁ resL₂
    obtain ⟨hR, hFR⟩ := hLevels _ _ _ _ _ _ (hr₁.trans hr₂.symm) resR₁ resR₂
    simp only [levelView, LevelView.reloc, hL, hR, hFL, hFR, and_self]

/-- Lifting `ArenaExtends` to `artifactCells`: any level or node cell present before an
arena extension persists with the same view afterwards. -/
theorem artifactCells_level_mono {a b : parse.Input} (hGrow : ArenaExtends a.t.u.levels b.t.u.levels)
    {i : Nat} {lv : LevelView Nat} (h : (artifactCells a).level i = some lv) :
    (artifactCells b).level i = some lv := by
  simp only [artifactCells] at h ⊢
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hGrow i u hu, Option.map_some]

theorem artifactCells_node_mono {a b : parse.Input}
    (hGrow : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    {i : Nat} {cell : NodeView Nat} (h : (artifactCells a).node i = some cell) :
    (artifactCells b).node i = some cell := by
  simp only [artifactCells] at h ⊢
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hGrow i n hn, Option.map_some]

/-! ### Section-wide `RowPlaced` between writer and receiver -/

/-- When a writer (`WriterAt`) and a receiver (`ReceiverLocalAt`) operate on equal section
bytes (`w.records = l.records`), and every section-level operand and cell is relocated by `ρ`,
every declaration index `i` in `w.records.payload` gives full `RowPlaced` between the
writer's closed row and the receiver's installed row. -/
theorem writer_receiver_row_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {prod : Product p} {a : Acq p}
    {epoch : Nat} {ρ : Reloc}
    (w : WriterAt I prod) (l : ReceiverLocalAt I a epoch)
    (hBytes : prod.value.bytes = a.value.bytes)
    (hName : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.name src = Result.ok (.Ok wRef, e') →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Names (wireRow wRef) tgt →
      tgt.val = ρ.name src.val)
    (hDecl : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.declaration src = Result.ok (.Ok wRef, e') →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Declarations (wireRow wRef) tgt →
      tgt.val = ρ.decl src.val)
    (hLevel : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.level src = Result.ok (.Ok wRef, e') →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels (wireRow wRef) tgt →
      tgt.val = ρ.level src.val)
    (hTerm : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.term src = Result.ok (.Ok wRef, e') →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms (wireRow wRef) tgt →
      tgt.val = ρ.node src.val)
    (hLocalDecl : ∀ (i : Nat) (srcKey tgtKey : U32),
      w.bind.rows.declarations.val[i]? = some srcKey →
      l.bind.rows.declarations.val[i]? = some tgtKey →
      tgtKey.val = ρ.decl srcKey.val)
    (hSrcKeyed : ∀ k d, env.Environment.get w.bind.closed.env k = Result.ok (.Ok d) → d.name = k)
    {Q P : Nat → Prop}
    (hNodeClosed : ∀ i cell, Q i → (artifactCells w.bind.closed).node i = some cell →
      ∀ c ∈ NodeView.children cell, Q c)
    (hNodeLevels : ∀ i cell, Q i → (artifactCells w.bind.closed).node i = some cell →
      ∀ u ∈ NodeView.levels cell, P u)
    (hLevelClosed : ∀ v lv, P v → (artifactCells w.bind.closed).level v = some lv →
      ∀ c ∈ LevelView.children lv, P c)
    (hNodeStep : ∀ i cell, Q i → (artifactCells w.bind.closed).node i = some cell →
      (artifactCells l.after).node (ρ.node i) = some (NodeView.reloc ρ cell))
    (hLevelStep : ∀ v lv, P v → (artifactCells w.bind.closed).level v = some lv →
      (artifactCells l.after).level (ρ.level v) = some (LevelView.reloc ρ lv))
    {i : Nat} {record : PayloadRec} (hRec : w.records.payload[i]? = some record)
    (hRoots : ∀ srcKey srcRow,
      w.bind.rows.declarations.val[i]? = some srcKey →
      env.Environment.get w.bind.closed.env srcKey = Result.ok (.Ok srcRow) →
      (∀ root ∈ RowView.termRoots (artifactRow srcRow), Q root) ∧
      (∀ root ∈ RowView.levelRoots (artifactRow srcRow), P root)) :
    ∃ (srcKey : U32) (srcRow tgtRow : env.Decl),
      w.bind.rows.declarations.val[i]? = some srcKey ∧
      env.Environment.get w.bind.closed.env srcKey = Result.ok (.Ok srcRow) ∧
      l.declarations.flatten[i]? = some tgtRow ∧
      lookupDeclInMap l.after.env.decls tgtRow.name = Result.ok (some tgtRow) ∧
      RowPlaced (artifactCells w.bind.closed) (artifactCells l.after) ρ
        (artifactRow srcRow) (artifactRow tgtRow) := by
  have hRecordsEq : w.records = l.records :=
    Option.some.inj ((hBytes ▸ w.decoded).symm.trans l.decoded)
  have hPayLen := w.payload.length_eq
  obtain ⟨hLt, hRecAt⟩ := List.getElem?_eq_some_iff.mp hRec
  have hKeyLt : i < w.bind.rows.declarations.val.length := hPayLen.symm ▸ hLt
  let srcKey := w.bind.rows.declarations.val[i]'hKeyLt
  have hSrcKey : w.bind.rows.declarations.val[i]? = some srcKey := List.getElem?_eq_getElem hKeyLt
  have hSrcPay : PayloadSourceAt w.bind.closed srcKey record := by
    have hAt := (List.forall₂_iff_get.mp w.payload).2 i hKeyLt hLt
    simpa only [List.get_eq_getElem, hRecAt, srcKey] using hAt
  obtain ⟨srcRow, encoder, _, _, _, _, hSrcGet, _, hFieldsW, _, _⟩ := hSrcPay
  obtain ⟨tgtRow, hTgtDecl, hFieldsR, hTgtLookup⟩ := l.payload_at (hRecordsEq ▸ hRec)
  have hTgtKey : l.bind.rows.declarations.val[i]? = some tgtRow.name := by
    rw [← l.declarationKeys, List.getElem?_map, hTgtDecl]
    rfl
  have hSrcName : srcRow.name = srcKey := hSrcKeyed srcKey srcRow hSrcGet
  obtain ⟨hTermRoots, hLevelRoots⟩ := hRoots srcKey srcRow hSrcKey hSrcGet
  refine ⟨srcKey, srcRow, tgtRow, hSrcKey, hSrcGet, hTgtDecl, hTgtLookup, ?_⟩
  exact written_payload_row_placed hName hDecl hLevel hTerm
    (hSrcName ▸ hLocalDecl i srcKey tgtRow.name hSrcKey hTgtKey) hFieldsW hFieldsR
    (fun root hr => treePlaced_of_closed hNodeClosed hNodeLevels hLevelClosed hNodeStep hLevelStep
      (hTermRoots root hr))
    (fun root hr => levelsPlaced_of_closed hLevelClosed hLevelStep (hLevelRoots root hr))

/-- When two receivers (`ReceiverLocalAt`) import equal section bytes (`l₁.records = l₂.records`),
and every section-level operand and cell is relocated by `ρ`, every declaration index `i` in
`l₁.records.payload` gives full `RowPlaced` between their installed rows. -/
theorem receiver_receiver_row_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a₁ a₂ : Acq p}
    {e₁ e₂ : Nat} {ρ : Reloc}
    (l₁ : ReceiverLocalAt I a₁ e₁) (l₂ : ReceiverLocalAt I a₂ e₂)
    (hBytes : a₁.value.bytes = a₂.value.bytes)
    (hName : ∀ wire k₁ k₂,
      WireRefResolves l₁.bind.rows l₁.bind.replay.imported.deref .Names wire k₁ →
      WireRefResolves l₂.bind.rows l₂.bind.replay.imported.deref .Names wire k₂ →
      k₂.val = ρ.name k₁.val)
    (hDecl : ∀ wire k₁ k₂,
      WireRefResolves l₁.bind.rows l₁.bind.replay.imported.deref .Declarations wire k₁ →
      WireRefResolves l₂.bind.rows l₂.bind.replay.imported.deref .Declarations wire k₂ →
      k₂.val = ρ.decl k₁.val)
    (hLevel : ∀ wire k₁ k₂,
      WireRefResolves l₁.bind.rows l₁.bind.replay.imported.deref .Levels wire k₁ →
      WireRefResolves l₂.bind.rows l₂.bind.replay.imported.deref .Levels wire k₂ →
      k₂.val = ρ.level k₁.val)
    (hTerm : ∀ wire k₁ k₂,
      WireRefResolves l₁.bind.rows l₁.bind.replay.imported.deref .Terms wire k₁ →
      WireRefResolves l₂.bind.rows l₂.bind.replay.imported.deref .Terms wire k₂ →
      k₂.val = ρ.node k₁.val)
    (hLocalDecl : ∀ (i : Nat) (k₁ k₂ : U32),
      l₁.bind.rows.declarations.val[i]? = some k₁ →
      l₂.bind.rows.declarations.val[i]? = some k₂ →
      k₂.val = ρ.decl k₁.val)
    {Q P : Nat → Prop}
    (hNodeClosed : ∀ i cell, Q i → (artifactCells l₁.after).node i = some cell →
      ∀ c ∈ NodeView.children cell, Q c)
    (hNodeLevels : ∀ i cell, Q i → (artifactCells l₁.after).node i = some cell →
      ∀ u ∈ NodeView.levels cell, P u)
    (hLevelClosed : ∀ v lv, P v → (artifactCells l₁.after).level v = some lv →
      ∀ c ∈ LevelView.children lv, P c)
    (hNodeStep : ∀ i cell, Q i → (artifactCells l₁.after).node i = some cell →
      (artifactCells l₂.after).node (ρ.node i) = some (NodeView.reloc ρ cell))
    (hLevelStep : ∀ v lv, P v → (artifactCells l₁.after).level v = some lv →
      (artifactCells l₂.after).level (ρ.level v) = some (LevelView.reloc ρ lv))
    {i : Nat} {record : PayloadRec} (hRec : l₁.records.payload[i]? = some record)
    (hRoots : ∀ row₁, l₁.declarations.flatten[i]? = some row₁ →
      (∀ root ∈ RowView.termRoots (artifactRow row₁), Q root) ∧
      (∀ root ∈ RowView.levelRoots (artifactRow row₁), P root)) :
    ∃ (row₁ row₂ : env.Decl),
      l₁.declarations.flatten[i]? = some row₁ ∧
      l₂.declarations.flatten[i]? = some row₂ ∧
      lookupDeclInMap l₁.after.env.decls row₁.name = Result.ok (some row₁) ∧
      lookupDeclInMap l₂.after.env.decls row₂.name = Result.ok (some row₂) ∧
      RowPlaced (artifactCells l₁.after) (artifactCells l₂.after) ρ
        (artifactRow row₁) (artifactRow row₂) := by
  have hRecordsEq : l₁.records = l₂.records :=
    Option.some.inj ((hBytes ▸ l₁.decoded).symm.trans l₂.decoded)
  obtain ⟨row₁, hDecl₁, hFields₁, hLookup₁⟩ := l₁.payload_at hRec
  obtain ⟨row₂, hDecl₂, hFields₂, hLookup₂⟩ := l₂.payload_at (hRecordsEq ▸ hRec)
  have hKey₁ : l₁.bind.rows.declarations.val[i]? = some row₁.name := by
    rw [← l₁.declarationKeys, List.getElem?_map, hDecl₁]
    rfl
  have hKey₂ : l₂.bind.rows.declarations.val[i]? = some row₂.name := by
    rw [← l₂.declarationKeys, List.getElem?_map, hDecl₂]
    rfl
  obtain ⟨hTermRoots, hLevelRoots⟩ := hRoots row₁ hDecl₁
  refine ⟨row₁, row₂, hDecl₁, hDecl₂, hLookup₁, hLookup₂, ?_⟩
  exact read_payload_row_placed hName hDecl hLevel hTerm
    (hLocalDecl i row₁.name row₂.name hKey₁ hKey₂) hFields₁ hFields₂
    (fun root hr => treePlaced_of_closed hNodeClosed hNodeLevels hLevelClosed hNodeStep hLevelStep
      (hTermRoots root hr))
    (fun root hr => levelsPlaced_of_closed hLevelClosed hLevelStep (hLevelRoots root hr))

/-! ### Lifting row placement to `ItemPlaced` on replayed blocks -/

/-- `RowPlaced` preserves the `Safe` predicate (hence `safeRecord`). -/
theorem rowPlaced_safe_eq {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (h : RowPlaced a b ρ s t) : decide t.Safe = decide s.Safe := by
  apply decide_eq_decide.mpr
  simp only [RowView.Safe, h.unsafeFlag, h.partialFlag]

/-- Pairing every `ReplayRow` of two `ReplayBlock`s with matching receiver placements,
origins, name decodability and `RowPlaced` constructs `ItemPlaced O φ (.replay blk₁) (.replay blk₂)`. -/
theorem replayBlock_itemPlaced {O : Origins Nat} {φ : Placement → Placement}
    {blk₁ blk₂ : ReplayBlock Nat}
    (hInj : Set.InjOn φ {o | o ∈ ((ModuleItem.replay blk₁).rows id).map (·.occ)})
    (hPair : List.Forall₂ (fun r₁ r₂ : ReplayRow Nat =>
      r₂.atReceiver = φ r₁.atReceiver ∧
      O.org r₂.atReceiver = O.org r₁.atReceiver ∧
      ((decodeName id r₁.cells r₁.key).isSome ↔ (decodeName id r₂.cells r₂.key).isSome) ∧
      ∃ ρ, RowPlaced r₁.cells r₂.cells ρ r₁.installed r₂.installed)
      blk₁.rows blk₂.rows) :
    ItemPlaced O φ (.replay blk₁) (.replay blk₂) := by
  refine ⟨hInj, ?_, ?_⟩
  · intro p hp
    simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed] at hp
    obtain ⟨r₁, hr₁, hMap₁⟩ := hp
    obtain ⟨nm₁, hDec₁, rfl⟩ := Option.map_eq_some_iff.mp hMap₁
    obtain ⟨i, hi₁, hEq₁⟩ := List.mem_iff_getElem.mp hr₁
    have hLen := hPair.length_eq
    have hi₂ : i < blk₂.rows.length := hLen ▸ hi₁
    let r₂ := blk₂.rows[i]'hi₂
    have hRel := (List.forall₂_iff_get.mp hPair).2 i hi₁ hi₂
    simp only [List.get_eq_getElem, hEq₁] at hRel
    obtain ⟨hOcc, hOrg, hDecIff, ρ, hRow⟩ := hRel
    have hSome₂ : (decodeName id r₂.cells r₂.key).isSome :=
      hDecIff.mp (by rw [hDec₁]; rfl)
    obtain ⟨nm₂, hDec₂⟩ := Option.isSome_iff_exists.mp hSome₂
    refine ⟨⟨nm₂, r₂.atReceiver, r₂.installed, r₂.cells, decide r₂.installed.Safe⟩, ?_,
      hOcc, hOrg, rowPlaced_safe_eq hRow, ρ, hRow⟩
    simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed]
    exact ⟨r₂, List.getElem_mem hi₂, by rw [hDec₂]; rfl⟩
  · intro p' hp'
    simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed] at hp'
    obtain ⟨r₂, hr₂, hMap₂⟩ := hp'
    obtain ⟨nm₂, hDec₂, rfl⟩ := Option.map_eq_some_iff.mp hMap₂
    obtain ⟨i, hi₂, hEq₂⟩ := List.mem_iff_getElem.mp hr₂
    have hLen := hPair.length_eq
    have hi₁ : i < blk₁.rows.length := hLen.symm ▸ hi₂
    let r₁ := blk₁.rows[i]'hi₁
    have hRel := (List.forall₂_iff_get.mp hPair).2 i hi₁ hi₂
    simp only [List.get_eq_getElem, hEq₂] at hRel
    obtain ⟨hOcc, _, hDecIff, _, hRow⟩ := hRel
    have hSome₁ : (decodeName id r₁.cells r₁.key).isSome :=
      hDecIff.mpr (by rw [hDec₂]; rfl)
    obtain ⟨nm₁, hDec₁⟩ := Option.isSome_iff_exists.mp hSome₁
    refine ⟨⟨nm₁, r₁.atReceiver, r₁.installed, r₁.cells, decide r₁.installed.Safe⟩, ?_,
      hOcc, rowPlaced_safe_eq hRow⟩
    simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed]
    exact ⟨r₁, List.getElem_mem hi₁, by rw [hDec₁]; rfl⟩

end Layered.Check.ModuleCodec
