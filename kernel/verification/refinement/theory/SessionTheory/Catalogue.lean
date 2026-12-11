module

public import SessionTheory.Extend

/-!
# The catalogue across a step

Facts about the rows of a well-formed cut `h.snoc q` and the coordinates of a world extension:
which rows are old, which placements are added, and how the computed tables of the two cuts
relate.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hf : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', hf.symm⟩ h.1
    · exact absurd ⟨a, ha', hf⟩ h.1
    · exact ih h.2 ha' hb'

section WF

variable {index} {h : Cut H} {q : RecordView H}

theorem CutWF.pred (hwf : CutWF index (h.snoc q)) : CutWF index h := by
  cases hwf; assumption

theorem CutWF.names (hwf : CutWF index (h.snoc q)) :
    (((h.snoc q).rows index).map (·.name)).Nodup := by
  cases hwf; assumption

theorem CutWF.occs (hwf : CutWF index (h.snoc q)) :
    (((h.snoc q).rows index).map (·.occ)).Nodup := by
  cases hwf; assumption

theorem CutWF.shape (hwf : CutWF index (h.snoc q)) : RecordShape index q := by
  cases hwf; assumption

theorem CutWF.cells (hwf : CutWF index (h.snoc q)) : CellsLe q.before q.after := by
  cases hwf; assumption

theorem CutWF.oldCells (hwf : CutWF index (h.snoc q)) :
    ∀ r ∈ h.rows index, CellsLe r.cells q.before := by
  cases hwf; assumption

theorem CutWF.length (hwf : CutWF index (h.snoc q)) : (q.placed index).length = q.rows.length := by
  cases hwf; assumption

end WF

theorem CellsLe.refl (c : Cells H) : CellsLe c c :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem rows_snoc (h : Cut H) (q : RecordView H) :
    (h.snoc q).rows index = h.rows index ++ q.placed index := rfl

theorem named_names (h : Cut H) :
    (h.named index).map (·.name) = (h.rows index).map (·.name) := by
  simp [Cut.named, Function.comp_def]

theorem mem_safeOccs {h : Cut H} {o : Placement} :
    o ∈ h.safeOccs index ↔ ∃ r ∈ h.rows index, r.safeRecord = true ∧ r.occ = o := by
  simp only [Cut.safeOccs, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hs⟩, ho⟩; exact ⟨r, hr, hs, ho⟩
  · rintro ⟨r, hr, hs, ho⟩; exact ⟨r, ⟨hr, hs⟩, ho⟩

/-- The catalogue lookup of a well-formed cut is the graph of its rows' names. -/
theorem atName_named {h : Cut H} (hnd : ((h.rows index).map (·.name)).Nodup)
    {n : Lean.Name} {o : Placement} :
    atName (h.named index) n = some o ↔ ∃ r ∈ h.rows index, r.name = n ∧ r.occ = o := by
  rw [atName_graph (by rwa [named_names])]
  simp only [Cut.named, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hn, ho⟩; exact ⟨r, hr, hn, ho⟩
  · rintro ⟨r, hr, hn, ho⟩; exact ⟨_, ⟨r, hr, rfl⟩, hn, ho⟩

theorem names_pred {h : Cut H} {q : RecordView H}
    (hnd : (((h.snoc q).rows index).map (·.name)).Nodup) :
    ((h.rows index).map (·.name)).Nodup := by
  rw [rows_snoc, List.map_append] at hnd
  exact hnd.of_append_left

/-- (i) of T10: a row of the next cut with a coordinate in `W₀` is a row of `h`. -/
theorem old_of_coord {W₀ : TWorld} {h : Cut H} {q : RecordView H} (hcat : CatOK index h W₀)
    (hwf : CutWF index (h.snoc q)) {r : PlacedRow H} (hr : r ∈ (h.snoc q).rows index)
    {rc : RoleCoord (ζ := W₀.ζ)} (hc : W₀.coord r.occ = some rc) : r ∈ h.rows index := by
  obtain ⟨r', hr', _, hocc⟩ := (mem_safeOccs index).mp ((hcat.dom r.occ).mp ⟨rc, hc⟩)
  have := nodup_map_inj hwf.occs (List.mem_append_left _ hr') hr hocc
  exact this ▸ hr'

/-- (ii) of T10: the placement of a row of `h` is not added by the step. -/
theorem not_added_of_old {W₁ : TWorld} {h : Cut H} {q : RecordView H}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (h0 : ∀ p ∈ added, ∃ r ∈ q.placed index, r.occ = p.1)
    (hwf : CutWF index (h.snoc q)) {r : PlacedRow H} (hr : r ∈ h.rows index) :
    ∀ p ∈ added, p.1 ≠ r.occ := by
  intro p hp he
  obtain ⟨r', hr', ho⟩ := h0 p hp
  have := nodup_map_inj hwf.occs (List.mem_append_right _ hr') (List.mem_append_left _ hr)
    (ho.trans he)
  subst this
  have hn := hwf.occs
  rw [rows_snoc, List.map_append] at hn
  exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem hr) (List.mem_map_of_mem hr')

/-- A coordinate of an old row in `W₁` is a mapped `W₀` coordinate. -/
theorem coord_old {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hB : BindingsExtendT W₀ W₁ ext added)
    (h0 : ∀ p ∈ added, ∃ r ∈ q.placed index, r.occ = p.1)
    (hwf : CutWF index (h.snoc q)) {r : PlacedRow H} (hr : r ∈ h.rows index)
    {rc₁ : RoleCoord (ζ := W₁.ζ)} (hc : W₁.coord r.occ = some rc₁) :
    ∃ rc₀, W₀.coord r.occ = some rc₀ ∧ rc₁ = rc₀.map ext.sigs := by
  rcases hB.2.2.2.2.1 r.occ rc₁ hc with h' | hadd
  · exact h'
  · exact absurd rfl (not_added_of_old index h0 hwf hr _ hadd)

/-- A spelling the new rows do not take is supported at the next cut only by an old row, whose
coordinate is a mapped old one. -/
theorem chk_support_step {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H}
    {ext : W₀.E.as ⟶ W₁.E.as} {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hB : BindingsExtendT W₀ W₁ ext added)
    (h0 : ∀ p ∈ added, ∃ r ∈ q.placed index, r.occ = p.1)
    (hwf : CutWF index (h.snoc q)) {sp : Lean.Name} (hname : ∀ r ∈ q.placed index, r.name ≠ sp)
    {c : Cells H} {occ : Placement} (hs : (W₁.chk index (h.snoc q) c).support sp = some occ) :
    (W₀.chk index h c).support sp = some occ ∧
      ∃ rc₀, W₀.coord occ = some rc₀ ∧ W₁.coord occ = some (rc₀.map ext.sigs) := by
  simp only [TWorld.chk, onCoordinates_eq_some, TWorld.pub, supportAt] at hs ⊢
  obtain ⟨hs, hc⟩ := hs
  split at hs
  · rename_i hsp
    obtain ⟨r, hr, hrn, hro⟩ := (atName_named index hwf.names).mp hs
    rcases List.mem_append.mp hr with hold | hnew
    · subst hro
      obtain ⟨rc₁, hrc₁⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨rc₀, h₀, rfl⟩ := coord_old index hB h0 hwf hold hrc₁
      have hat : atName (h.named index) sp = some r.occ :=
        (atName_named index (names_pred index hwf.names)).mpr ⟨r, hold, hrn, rfl⟩
      refine ⟨⟨?_, by rw [h₀]; rfl⟩, rc₀, h₀, hrc₁⟩
      rw [ite_eq_left hsp]
      exact hat
    · exact absurd hrn (hname r hnew)
  · cases hs

end Leap.SessionTheory
