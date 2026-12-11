module

public import ModuleTheory.Invariant
public import ModuleTheory.StepTransport

/-!
# The first row of a retained record

A safe record that declares one constant or quotient has a single row, and at a well-formed cut the
item that retains it has that row at the record's first occurrence: every row of a well-formed item
decodes, a submission's row sits at its own position, and a replayed block's at its receiver
placement.
-/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory

theorem filterMap_full {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.filterMap f).length = l.length → ∀ a ∈ l, ∃ b, f a = some b ∧ b ∈ l.filterMap f
  | [], _, _, ha => by cases ha
  | a :: t, hlen, c, hc => by
    rw [List.filterMap_cons] at hlen ⊢
    cases hfa : f a with
    | none =>
      rw [hfa] at hlen
      have := List.length_filterMap_le f t
      simp only [List.length_cons] at hlen
      omega
    | some b =>
      rw [hfa] at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases List.mem_cons.mp hc with rfl | ht
      · exact ⟨b, hfa, List.mem_cons_self ..⟩
      · obtain ⟨b', hb', hm⟩ := filterMap_full hlen c ht
        exact ⟨b', hb', List.mem_cons_of_mem _ hm⟩

/-- A well-formed cut's last item keeps the cut's placements and keys unique. -/
theorem CutWF.rowsWF {C : CaptureData Nat} {h : ModuleCut Nat} {x : ModuleItem Nat}
    (wf : CutWF C (h.push x)) : CutRowsWF id C (h.push x) := by
  cases wf <;> assumption

/-- A single-row record retained at a well-formed item: the item's row at the record's first
occurrence is that row. -/
theorem rowAtFirst {C : CaptureData Nat} {h : ModuleCut Nat} {x : ModuleItem Nat}
    (wf : CutWF C (h.push x)) {q : RecordView Nat} {occ : Nat → Placement} {sites : RecordSites}
    {keep : Bool} (ret : RetainedAt x q occ sites keep) {n : Nat} {r : RowView Nat}
    (hrows : q.rows = [(n, r)]) : ∃ r₀ ∈ x.rows id, r₀.occ = occ 0 ∧ r₀.row = r := by
  have submittedRow : ∀ {q : RecordView Nat}, q.rows = [(n, r)] → (q.placed id).length = q.rows.length →
      ∃ r₀ ∈ q.placed id, r₀.occ = ⟨q.epoch, q.eventIdx, 0⟩ ∧ r₀.row = r := by
    intro q hrows hlen
    unfold RecordView.placed at hlen ⊢
    have hmem : ((n, r), 0) ∈ q.rows.zipIdx := by rw [hrows]; simp [List.zipIdx]
    obtain ⟨b, hb, hbm⟩ := filterMap_full (by rw [List.length_zipIdx]; exact hlen) _ hmem
    obtain ⟨nm, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨_, hbm, rfl, rfl⟩
  cases x with
  | submitted q₀ =>
    obtain ⟨rfl, rfl, -, -⟩ := ret
    cases wf with
    | submitted _ _ _ hlen => exact submittedRow hrows hlen
  | placedSubmitted q₀ place =>
    obtain ⟨rfl, rfl, -, -⟩ := ret
    cases wf with
    | placedSubmitted _ _ _ hlen =>
      obtain ⟨r₀, hr₀, hocc, hrow⟩ := submittedRow hrows hlen
      exact ⟨_, List.mem_map_of_mem hr₀, by simp [hocc], hrow⟩
  | replay b =>
    obtain ⟨-, ⟨member, -, hmem, -, -⟩, -⟩ := ret
    obtain ⟨raw, hraw, hq0, hocc⟩ := hmem 0 (by rw [hrows]; simp)
    rw [hrows] at hq0
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hq0
    have hrawm : raw ∈ b.rows := List.mem_of_getElem? hraw
    cases wf with
    | replay _ _ _ hlenb =>
      obtain ⟨p, hp, hpm⟩ := filterMap_full hlenb raw hrawm
      obtain ⟨key, -, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨_, hpm, hocc.symm, hq0.2.symm⟩

/-- A safe record declaring one constant or quotient has a single row, by its shape. -/
theorem single_of_shape {q : RecordView Nat} (shape : ModuleRecordShape id q) (hs : q.submittedSafe = true)
    {sig : SignatureView Nat} (hsig : DeclView.sig? q.submitted = some sig) :
    ∃ n r, q.rows = [(n, r)] := by
  unfold ModuleRecordShape at shape
  unfold RecordShape at shape
  revert shape hsig
  rw [hs]
  cases q.submitted with
  | axiomRow _ u => cases u <;> intro shape _ <;> first | exact shape.elim | exact ⟨_, _, shape.choose_spec.1⟩
  | definition _ s => cases s <;> intro shape _ <;> first | exact shape.elim | exact ⟨_, _, shape.choose_spec.1⟩
  | theoremRow => intro shape _; exact ⟨_, _, shape.choose_spec.1⟩
  | opaqueRow _ _ u => cases u <;> intro shape _ <;> first | exact shape.elim | exact ⟨_, _, shape.choose_spec.1⟩
  | quotient => intro shape _; exact ⟨_, _, shape.choose_spec.1⟩
  | block => intro _ hsig; cases hsig
  | mutualDefs => intro _ hsig; cases hsig

/-- A safe record declaring one constant or quotient retained by a replay has a single row. -/
theorem single_of_retainedDecl {q : RecordView Nat} {keep : Bool} (hd : RetainedDecl q keep)
    (hs : q.submittedSafe = true) {sig : SignatureView Nat} (hsig : DeclView.sig? q.submitted = some sig) :
    ∃ n r, q.rows = [(n, r)] := by
  rcases hrows : q.rows with _ | ⟨⟨n, r⟩, _ | ⟨p, t⟩⟩
  · unfold RetainedDecl at hd
    revert hd hsig
    rw [hs, hrows]
    cases q.submitted with
    | definition _ s => cases s <;> intro hd _ <;> exact hd.elim
    | block => intro _ hsig; cases hsig
    | _ => intro hd _; exact hd.elim
  · exact ⟨n, r, rfl⟩
  · unfold RetainedDecl at hd
    revert hd hsig
    rw [hs, hrows]
    cases q.submitted with
    | definition _ s => cases s <;> intro hd _ <;> exact hd.elim
    | block => intro _ hsig; cases hsig
    | _ => intro hd _; exact hd.elim

/-- The row at the first occurrence of a safe single-declaration record retained at a well-formed
item. -/
theorem firstRow_of_wf {C : CaptureData Nat} {h : ModuleCut Nat} {x : ModuleItem Nat}
    (wf : CutWF C (h.push x)) {q : RecordView Nat} {occ : Nat → Placement} {sites : RecordSites}
    {keep : Bool} (ret : RetainedAt x q occ sites keep) (hs : q.submittedSafe = true)
    {sig : SignatureView Nat} (hsig : DeclView.sig? q.submitted = some sig) :
    ∃ r₀ ∈ x.rows id, r₀.occ = occ 0 := by
  have single : ∃ n r, q.rows = [(n, r)] := by
    cases x with
    | submitted q₀ =>
      obtain ⟨rfl, -⟩ := ret
      cases wf with
      | submitted _ _ _ _ _ _ shape => exact single_of_shape shape hs hsig
    | placedSubmitted q₀ place =>
      obtain ⟨rfl, -⟩ := ret
      cases wf with
      | placedSubmitted _ _ _ _ _ _ shape => exact single_of_shape shape hs hsig
    | replay b =>
      obtain ⟨-, -, -, -, -, hd⟩ := ret
      exact single_of_retainedDecl hd hs hsig
  obtain ⟨n, r, hrows⟩ := single
  obtain ⟨r₀, hr₀, hocc, -⟩ := rowAtFirst wf ret hrows
  exact ⟨r₀, hr₀, hocc⟩

/-- The member row of a safe quotient record retained at a well-formed item: the item's row at the
record's first occurrence, of quotient kind. -/
theorem memberRow_of_wf {C : CaptureData Nat} {h : ModuleCut Nat} {x : ModuleItem Nat}
    (wf : CutWF C (h.push x)) {q : RecordView Nat} {occ : Nat → Placement} {sites : RecordSites}
    {keep : Bool} (ret : RetainedAt x q occ sites keep) (hs : q.submittedSafe = true)
    {sig : SignatureView Nat} {k : Metalean.Export.QuotKind} (hq : q.submitted = .quotient sig k) :
    ∃ r₀ ∈ x.rows id, r₀.occ = occ 0 ∧ ∃ tag, r₀.row.kind = .quotient tag := by
  have kinded : ∃ n r, q.rows = [(n, r)] ∧ r.kind = .quotient (quotTag k) := by
    cases x with
    | submitted q₀ =>
      obtain ⟨rfl, -⟩ := ret
      cases wf with
      | submitted _ _ _ _ _ _ shape =>
        unfold ModuleRecordShape at shape
        rw [hs, hq] at shape
        obtain ⟨r, hrows, -, -, -, -, hkind, -⟩ := shape
        exact ⟨_, r, hrows, hkind⟩
    | placedSubmitted q₀ place =>
      obtain ⟨rfl, -⟩ := ret
      cases wf with
      | placedSubmitted _ _ _ _ _ _ shape =>
        unfold ModuleRecordShape at shape
        rw [hs, hq] at shape
        obtain ⟨r, hrows, -, -, -, -, hkind, -⟩ := shape
        exact ⟨_, r, hrows, hkind⟩
    | replay b =>
      obtain ⟨-, -, -, -, -, hd⟩ := ret
      obtain ⟨n, r, hrows⟩ := single_of_retainedDecl hd hs (sig := sig) (by rw [hq]; rfl)
      unfold RetainedDecl at hd
      rw [hs, hq, hrows] at hd
      exact ⟨n, r, hrows, hd.2⟩
  obtain ⟨n, r, hrows, hkind⟩ := kinded
  obtain ⟨r₀, hr₀, hocc, hrow⟩ := rowAtFirst wf ret hrows
  exact ⟨r₀, hr₀, hocc, _, by rw [hrow]; exact hkind⟩

end Leap.ModuleTheory
