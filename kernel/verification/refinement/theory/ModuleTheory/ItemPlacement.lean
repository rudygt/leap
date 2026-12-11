module

public import ModuleTheory.Catalogue
public import ModuleTheory.References

/-! # Placement of every retained row of a replay item -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Leap.EndStatement Leap.SessionTheory

/-- The placed item pairs every retained row with its origin and puts the
payload and safety flags at the corresponding receiver occurrence. -/
structure ItemPlaced (O : Origins Nat) (φ : Placement → Placement) (x y : ModuleItem Nat) : Prop where
  injective : Set.InjOn φ {o | o ∈ (x.rows id).map (·.occ)}
  forward : ∀ r ∈ x.rows id, ∃ r' ∈ y.rows id, r'.occ = φ r.occ ∧
    O.org r'.occ = O.org r.occ ∧ r'.safeRecord = r.safeRecord ∧
    ∃ ρ, RowPlaced r.cells r'.cells ρ r.row r'.row
  backward : ∀ r' ∈ y.rows id, ∃ r ∈ x.rows id, r'.occ = φ r.occ ∧ r'.safeRecord = r.safeRecord

/-- A quotient's prerequisite occurrences follow the selected source's placement. -/
def CapturePlaced (C : CaptureData Nat) (φ : Placement → Placement) (source target : Placement) : Prop :=
  C.quotient target = (C.quotient source).map φ

private theorem mem_safeOccs {h : ModuleCut Nat} {o : Placement} :
    o ∈ h.safeOccs id ↔ ∃ r ∈ h.rows id, r.safeRecord = true ∧ r.occ = o := by
  simp [ModuleCut.safeOccs, List.mem_map, List.mem_filter, and_assoc]

/-- The step binds exactly the safe occurrences in the new item. -/
theorem added_placements {C : CaptureData Nat} {h : ModuleCut Nat} {x : ModuleItem Nat}
    {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as} {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (rows : CutRowsWF id C (h.push x)) (before : CatOKM h W₀) (after : CatOKM (h.push x) W₁)
    (step : BindingsExtendT W₀ W₁ ext added) (o : Placement) :
    o ∈ added.map Prod.fst ↔ o ∈ ((x.rows id).filter (·.safeRecord)).map (·.occ) := by
  constructor
  · intro hAdded
    obtain ⟨⟨o', role⟩, addedHere, rfl⟩ := List.mem_map.mp hAdded
    obtain ⟨vacant, bound⟩ := (bindingsExtend_mem_iff step).mp addedHere
    obtain ⟨r, hr, safe, atRow⟩ := mem_safeOccs.mp ((after.dom o').mp ⟨role, bound⟩)
    rcases List.mem_append.mp hr with old | new
    · obtain ⟨rc, already⟩ := (before.dom o').mpr (mem_safeOccs.mpr ⟨r, old, safe, atRow⟩)
      rw [vacant] at already
      cases already
    · exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨new, safe⟩, atRow⟩
  · intro hNew
    obtain ⟨r, inNew, rfl⟩ := List.mem_map.mp hNew
    obtain ⟨hr, safe⟩ := List.mem_filter.mp inNew
    obtain ⟨rc, bound⟩ := (after.dom r.occ).mpr
      (mem_safeOccs.mpr ⟨r, List.mem_append_right _ hr, safe, rfl⟩)
    have vacant : W₀.coord r.occ = none := by
      cases hc : W₀.coord r.occ with
      | none => rfl
      | some rc =>
        obtain ⟨prior, hPrior, _, atPrior⟩ := mem_safeOccs.mp ((before.dom _).mp ⟨rc, hc⟩)
        have distinct := rows.1
        rw [ModuleCut.rows, List.map_append] at distinct
        have old : r.occ ∈ (h.rows id).map (·.occ) := List.mem_map.mpr ⟨prior, hPrior, atPrior⟩
        exact (List.disjoint_of_nodup_append distinct old (List.mem_map_of_mem hr)).elim
    exact List.mem_map_of_mem ((bindingsExtend_mem_iff step).mpr ⟨vacant, bound⟩)

/-- Placement gives the exact coordinate domain for the receiver extension. -/
theorem ItemPlaced.added_coverage {O : Origins Nat} {φ : Placement → Placement} {x y : ModuleItem Nat}
    (place : ItemPlaced O φ x y) (C : CaptureData Nat) {h : ModuleCut Nat}
    {Ws₀ Ws₁ : TWorld} {ext : Ws₀.E.as ⟶ Ws₁.E.as} {added : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (rows : CutRowsWF id C (h.push x)) (before : CatOKM h Ws₀) (after : CatOKM (h.push x) Ws₁)
    (step : BindingsExtendT Ws₀ Ws₁ ext added) (o : Placement) :
    (∃ p ∈ added, φ p.1 = o) ↔ o ∈ ((y.rows id).filter (·.safeRecord)).map (·.occ) := by
  have covers (p : Placement) := added_placements rows before after step p
  constructor
  · rintro ⟨p, inAdded, rfl⟩
    obtain ⟨r, hr, atSource⟩ := List.mem_map.mp ((covers p.1).mp (List.mem_map_of_mem inAdded))
    obtain ⟨hRow, safe⟩ := List.mem_filter.mp hr
    obtain ⟨r', hRow', atTarget, _, sameSafety, _⟩ := place.forward r hRow
    exact List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hRow', sameSafety.trans safe⟩,
      atTarget.trans (congrArg φ atSource)⟩
  · intro hNew
    obtain ⟨r', hr', atTarget⟩ := List.mem_map.mp hNew
    obtain ⟨hRow', safe⟩ := List.mem_filter.mp hr'
    obtain ⟨r, hRow, atSource, sameSafety⟩ := place.backward r' hRow'
    have hSafe := List.mem_filter.mpr ⟨hRow, sameSafety.symm.trans safe⟩
    obtain ⟨p, pAdded, hp⟩ := List.mem_map.mp ((covers r.occ).mpr (List.mem_map_of_mem hSafe))
    exact ⟨p, pAdded, (congrArg φ hp).trans (atSource.symm.trans atTarget)⟩

end Leap.ModuleTheory
