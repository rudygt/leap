module

public import ModuleTheory.Coupling

/-!
# Virtual chains are well formed

Image theory B1c (`cutWF_virtual`). A virtual cut relocates a source presentation from the
private seed: its root is a fresh virtual identifier, a submitted or already placed record becomes
a placed submission at encoded cells and mapped placements, and a replay block keeps its shape.
The cells are encoded by one monotone map (`CellsLe a b → CellsLe (enc a) (enc b)`, supplied by the
refinement's consistent handle encoding); each relocated row's cells are the encoding of a source
row's cells of the corresponding item. The item correspondence supplies, at each item, the facts
of the item itself (row uniqueness at the new cut, lookup keys, row count, record shape, quotient
captures). From these and the source's well-formedness the virtual cut is well formed.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory

variable (C : CaptureData Nat) (enc : Cells Nat → Cells Nat)

/-- The facts of a relocated item `y` pushed on the virtual cut `v`, supplied by the item
correspondence: its rows keep the cut's placements and keys unique, its lookup keys, its quotient
captures, the safety of its quotient-kind rows, its rows' installed captures agreeing with their cells
on what the rows read, and
each of its rows stands at the placement of a row of the source item `x` with that row's encoded
cells, and each row of `x` has its row at its placement. -/
structure ItemRelocated (place : Placement → Placement) (x y : ModuleItem Nat) (v : ModuleCut Nat) : Prop where
  unique : CutRowsWF id C (v.push y)
  keys : ItemLookupKeys id C y
  quot : QuotCapturesMatch C (y.rows id)
  quotSafe : QuotRowsSafe (y.rows id)
  installedCells : ∀ r ∈ y.rows id, InstalledCellsAgree C r
  placed : ∀ r' ∈ y.rows id, ∃ r ∈ x.rows id, r'.occ = place r.occ ∧ r'.cells = enc r.cells
  forward : ∀ r ∈ x.rows id, ∃ r' ∈ y.rows id, r'.occ = place r.occ

/-- `σ` relocates to the virtual cut `v`, item by item. -/
inductive VirtualOf (place : Placement → Placement) : ModuleCut Nat → ModuleCut Nat → Prop
  | root (e vid : Nat) : VirtualOf place (.fresh e) (.fresh vid)
  | submitted {σ v : ModuleCut Nat} {q q' : RecordView Nat} :
      VirtualOf place σ v →
      q'.before = enc q.before → q'.after = enc q.after →
      (q'.placed id).length = q'.rows.length → ModuleRecordShape id q' →
      ItemRelocated C enc place (.submitted q)
        (.placedSubmitted q' fun i => place ⟨q.epoch, q.eventIdx, i⟩) v →
      VirtualOf place (σ.push (.submitted q))
        (v.push (.placedSubmitted q' fun i => place ⟨q.epoch, q.eventIdx, i⟩))
  | placed {σ v : ModuleCut Nat} {q q' : RecordView Nat} {old : Nat → Placement} :
      VirtualOf place σ v →
      q'.before = enc q.before → q'.after = enc q.after →
      (q'.placed id).length = q'.rows.length → ModuleRecordShape id q' →
      ItemRelocated C enc place (.placedSubmitted q old)
        (.placedSubmitted q' fun i => place (old i)) v →
      VirtualOf place (σ.push (.placedSubmitted q old))
        (v.push (.placedSubmitted q' fun i => place (old i)))
  | replay {σ v : ModuleCut Nat} {b b' : ReplayBlock Nat} :
      VirtualOf place σ v →
      ((ModuleItem.replay b').rows id).length = b'.rows.length →
      ItemRelocated C enc place (.replay b) (.replay b') v →
      VirtualOf place (σ.push (.replay b)) (v.push (.replay b'))

/-- Every row of a virtual cut stands at the placement of a row of its source, with its encoded
cells. -/
theorem VirtualOf.cells {place : Placement → Placement} {σ v : ModuleCut Nat}
    (hv : VirtualOf C enc place σ v) :
    ∀ r' ∈ v.rows id, ∃ r ∈ σ.rows id, r'.occ = place r.occ ∧ r'.cells = enc r.cells := by
  induction hv with
  | root => intro r' hr'; cases hr'
  | submitted _ _ _ _ _ hi ih | placed _ _ _ _ _ hi ih | replay _ _ hi ih =>
    intro r' hr'
    rcases List.mem_append.mp hr' with hold | hnew
    · obtain ⟨r, hr, hc⟩ := ih r' hold
      exact ⟨r, List.mem_append_left _ hr, hc⟩
    · obtain ⟨r, hr, hc⟩ := hi.placed r' hnew
      exact ⟨r, List.mem_append_right _ hr, hc⟩

/-- B1c: the relocation of a well-formed source presentation is well formed. -/
theorem cutWF_virtual (mono : ∀ a b, CellsLe a b → CellsLe (enc a) (enc b))
    {place : Placement → Placement} {σ v : ModuleCut Nat}
    (hv : VirtualOf C enc place σ v) (hσ : CutWF C σ) : CutWF C v := by
  induction hv with
  | root e vid => exact .fresh vid
  | @submitted σ v q q' _ hb ha hlen hshape hi ih =>
    cases hσ with
    | submitted hpred _ _ _ hcells hprior _ _ _ _ =>
      refine .placedSubmitted (ih hpred) hi.unique hi.keys hlen ?_ ?_ hshape hi.quot hi.quotSafe
        hi.installedCells
      · rw [hb, ha]; exact mono _ _ hcells
      · intro r' hr'
        obtain ⟨r, hr, -, hc⟩ := VirtualOf.cells C enc (by assumption) r' hr'
        rw [hc, hb]; exact mono _ _ (hprior r hr)
  | @placed σ v q q' old _ hb ha hlen hshape hi ih =>
    cases hσ with
    | placedSubmitted hpred _ _ _ hcells hprior _ _ _ _ =>
      refine .placedSubmitted (ih hpred) hi.unique hi.keys hlen ?_ ?_ hshape hi.quot hi.quotSafe
        hi.installedCells
      · rw [hb, ha]; exact mono _ _ hcells
      · intro r' hr'
        obtain ⟨r, hr, -, hc⟩ := VirtualOf.cells C enc (by assumption) r' hr'
        rw [hc, hb]; exact mono _ _ (hprior r hr)
  | replay _ hlen hi ih =>
    cases hσ with
    | replay hpred _ _ _ _ _ _ =>
      exact .replay (ih hpred) hi.unique hi.keys hlen hi.quot hi.quotSafe hi.installedCells

end Leap.ImageTheory
