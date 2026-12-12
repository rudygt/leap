module

public import ImageTheory.Representative

/-!
# The reserved sites of a virtual push from its captures (B1)

`reservedBridge_of_captures` produces `ReservedBridge s` at a selection from the capture-level
reserved supports of the new cut (`ReservedCaptures`, one route per demanded site: inherited,
placed from a home demand, or directly reserved), the placed route carrying the reflection of
bound rows by the selection's morphism at its supported placements. A successor's new bindings are the placements of the home
item's new rows, which are rows of the new item; so the coordinate checks of the inherited and
placed routes agree at every successor.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Leap.EndStatement Metalean Metalean.Checker.Value Layered.Check

theorem onCoordinates_congr {α β : Type} {c₁ : Placement → Option α} {c₂ : Placement → Option β}
    {o : Option Placement} (h : ∀ p, o = some p → (c₁ p).isSome = (c₂ p).isSome) :
    onCoordinates c₁ o = onCoordinates c₂ o := by
  cases o with
  | none => rfl
  | some p => simp [onCoordinates, h p rfl]

theorem onCoordinates_map {α β : Type} {c₁ : Placement → Option α} {c₂ : Placement → Option β}
    {o : Option Placement} {φ : Placement → Placement}
    (h : ∀ p, o = some p → (c₁ (φ p)).isSome = (c₂ p).isSome) :
    onCoordinates c₁ (o.map φ) = (onCoordinates c₂ o).map φ := by
  cases o with
  | none => rfl
  | some p =>
    have := h p rfl
    simp only [onCoordinates, Option.map_some, Option.bind_some]
    split <;> split <;> simp_all

/-- The capture-level reserved supports of a virtual push at its selection: each site demanded at the
new cut takes one route. Inherited: demanded at the predecessor, with the same reserved supports,
misses included, at the two cuts, and a supported placement that is not a row of the predecessor is
not a row of the new item. Placed: a demanded site of the home whose reserved supports, misses
included, map to the new site's, each supported placement a row of the home's cut. Direct: reserved
at every successor of the step. -/
def ReservedCaptures {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {v₀ : ModuleCut Nat} {y : ModuleItem Nat} {ht₀ : D.inDom v₀}
    (s : VirtualSelection fullInd C O D v₀ y ht₀) : Prop :=
  ∀ o site, Demanded id C (v₀.push y) o site →
    (Demanded id C v₀ o site ∧ ∀ k ∈ ModuleTheory.reservedNames,
      supportAt (capAt id C (v₀.push y) o site) k = supportAt (capAt id C v₀ o site) k ∧
      ∀ p, supportAt (capAt id C v₀ o site) k = some p → p ∉ (v₀.rows id).map (·.occ) →
        p ∉ (y.rows id).map (·.occ)) ∨
    (∃ o₀ site₀, Demanded id C (O.home₁ (O.orgRec y)) o₀ site₀ ∧ ∀ k ∈ ModuleTheory.reservedNames,
      supportAt (capAt id C (v₀.push y) o site) k =
        (supportAt (capAt id C (O.home₁ (O.orgRec y)) o₀ site₀) k).map s.φ ∧
      ∀ p, supportAt (capAt id C (O.home₁ (O.orgRec y)) o₀ site₀) k = some p →
        p ∈ ((O.home₁ (O.orgRec y)).rows id).map (·.occ) ∧
        (p ∈ ((O.home₀ (O.orgRec y)).rows id).map (·.occ) →
          ((D.world v₀ ht₀).coord (s.φ p)).isSome → ((D.world _ s.h₀).coord p).isSome)) ∨
    (∀ (exts : (D.world _ s.h₀).E.as ⟶ (D.world _ s.h₁).E.as)
      (addeds : List (Placement × RoleCoord (ζ := (D.world _ s.h₁).ζ))) (Wt₁ : TWorld)
      (extt : (D.world v₀ ht₀).E.as ⟶ Wt₁.E.as) (m₁ : WMor (D.world _ s.h₁) Wt₁ s.φ),
      BindingsExtendT (D.world _ s.h₀) (D.world _ s.h₁) exts addeds → ExtAt s.m exts addeds Wt₁ extt m₁ →
      Reserved Wt₁ (TWorld.chkAt Wt₁ (capAt id C (v₀.push y) o site)))

/-- `ReservedBridge` from the capture-level reserved supports: the coordinate checks of the inherited
and placed routes hold at every successor, since a successor's new bindings are the placements of
the home item's new rows, which are rows of the new item. -/
theorem reservedBridge_of_captures {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {Base : BasePred} {D : TDiagramM} (inv : Inv fullInd C O Base D) {v₀ : ModuleCut Nat}
    {y : ModuleItem Nat} {ht₀ : D.inDom v₀} (s : VirtualSelection fullInd C O D v₀ y ht₀)
    (wfT : CutWF C (v₀.push y)) (caps : ReservedCaptures s) :
    ReservedBridge s := by
  intro exts addeds Wt₁ extt m₁ hb hext o site hd
  have catH₀ : CatOKM _ (D.world _ s.h₀) := (inv.«ok» _ s.h₀).1.2.2.1
  have catH₁ : CatOKM _ (D.world _ s.h₁) := (inv.«ok» _ s.h₁).1.2.2.1
  have catV : CatOKM v₀ (D.world v₀ ht₀) := (inv.«ok» v₀ ht₀).1.2.2.1
  have nd := wfT.rowsWF.1
  rw [ModuleCut.rows, List.map_append] at nd
  have disj := (List.nodup_append.mp nd).2.2
  have injφ := placement_injective s.embed (inv.orgInj _ s.h₁)
  -- a new binding of a successor is the placement of a new row of the home item
  have added : ∀ a rc, (a, rc) ∈ addeds → ∃ r ∈ (O.homeItem (O.orgRec y)).rows id, r.occ = a := by
    intro a rc ha
    obtain ⟨h₀none, h₁some⟩ := (bindingsExtend_mem_iff hb).mp ha
    have hs := (catH₁.dom a).mp ⟨rc, h₁some⟩
    simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter] at hs
    obtain ⟨r, ⟨hr, hsafe⟩, rfl⟩ := hs
    rcases List.mem_append.mp hr with old | new
    · exfalso
      obtain ⟨rc₀, h⟩ := (catH₀.dom r.occ).mpr (by
        simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter]; exact ⟨r, ⟨old, hsafe⟩, rfl⟩)
      rw [h₀none] at h; cases h
    · exact ⟨r, new, rfl⟩
  have bound : ∀ q, (Wt₁.coord q).isSome → ((D.world v₀ ht₀).coord q).isSome ∨
      ∃ r ∈ (O.homeItem (O.orgRec y)).rows id, q = s.φ r.occ ∧ ((D.world _ s.h₁).coord r.occ).isSome := by
    intro q hq
    obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hq
    rcases hext.2.1.2.2.2.2.1 q rc hrc with ⟨rc₀, h₀, -⟩ | hmem
    · exact .inl (by rw [h₀]; rfl)
    · obtain ⟨⟨a, rca⟩, ha, he⟩ := List.mem_map.mp hmem
      have h₁a := ((bindingsExtend_mem_iff hb).mp ha).2
      obtain ⟨r, hr, rfl⟩ := added a rca ha
      exact .inr ⟨r, hr, (congrArg Prod.fst he).symm, by rw [h₁a]; rfl⟩
  have itemRow : ∀ r ∈ (O.homeItem (O.orgRec y)).rows id, s.φ r.occ ∈ (y.rows id).map (·.occ) := by
    intro r hr
    obtain ⟨r', hr', hocc, -⟩ := s.reads.place.forward r hr
    exact List.mem_map.mpr ⟨r', hr', hocc⟩
  rcases caps o site hd with ⟨hd₀, sup⟩ | ⟨o₀, site₀, hd₀, sup⟩ | direct
  · refine .inl ⟨hd₀, fun k hk => ?_⟩
    obtain ⟨heq, notNew⟩ := sup k hk
    change onCoordinates Wt₁.coord _ = onCoordinates (D.world v₀ ht₀).coord _
    rw [heq]
    refine onCoordinates_congr fun p hp => ?_
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hq
      rcases bound p hq with old | ⟨r, hr, rfl, -⟩
      · exact old
      · exfalso
        by_cases hv : s.φ r.occ ∈ (v₀.rows id).map (·.occ)
        · exact disj _ hv _ (itemRow r hr) rfl
        · exact notNew _ hp hv (itemRow r hr)
    · intro hq
      obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hq
      rw [hext.2.1.2.2.2.1 p rc hrc]; rfl
  · refine .inr (.inl ⟨o₀, site₀, hd₀, fun k hk => ?_⟩)
    obtain ⟨heq, rowsOf⟩ := sup k hk
    change onCoordinates Wt₁.coord _ = (onCoordinates (D.world _ s.h₁).coord _).map s.φ
    rw [heq]
    refine onCoordinates_map fun p hp => ?_
    obtain ⟨hpRow, reflects⟩ := rowsOf p hp
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hq
      rcases bound _ hq with old | ⟨r, hr, he⟩
      · have hpRow' : p ∈ (((O.home₀ (O.orgRec y)).push (O.homeItem (O.orgRec y))).rows id).map (·.occ) :=
          hpRow
        rw [ModuleCut.rows, List.map_append] at hpRow'
        rcases List.mem_append.mp hpRow' with h0 | hi
        · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp (reflects h0 old)
          rw [hb.2.2.2.1 p rc hrc]; rfl
        · exfalso
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
          obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp old
          exact disj _ (catV.occ hrc) _ (itemRow r hr) rfl
      · have hrRow : r.occ ∈ ((O.home₁ (O.orgRec y)).rows id).map (·.occ) :=
          occ_push_right (List.mem_map_of_mem hr)
        have same : p = r.occ := injφ hpRow hrRow he.1
        rw [same]; exact he.2
    · intro hq
      obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hq
      rw [m₁.coord p rc hrc]; rfl
  · exact .inr (.inr (direct exts addeds Wt₁ extt m₁ hb hext))

/-- Rows of the diagram's cuts with one origin have one safety. -/
def SafeOrigin (D : TDiagramM) (O : Origins Nat) : Prop :=
  ∀ (h₁ h₂ : ModuleCut Nat), D.inDom h₁ → D.inDom h₂ → ∀ r₁ ∈ h₁.rows id, ∀ r₂ ∈ h₂.rows id,
    O.org r₁.occ = O.org r₂.occ → r₁.safeRecord = r₂.safeRecord

/-- A sufficient condition for the placed route's reflection: where rows with one origin have one
safety, a row of the home's predecessor whose placement is bound in the receiver's predecessor is
bound in the home's predecessor. -/
theorem reflects_of_safeOrigin {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {Base : BasePred} {D : TDiagramM} (inv : Inv fullInd C O Base D) (so : SafeOrigin D O)
    {v₀ : ModuleCut Nat} {y : ModuleItem Nat} {ht₀ : D.inDom v₀}
    (s : VirtualSelection fullInd C O D v₀ y ht₀) :
    ∀ p ∈ ((O.home₀ (O.orgRec y)).rows id).map (·.occ),
      ((D.world v₀ ht₀).coord (s.φ p)).isSome → ((D.world _ s.h₀).coord p).isSome := by
  intro p hp hbound
  have catH₀ : CatOKM _ (D.world _ s.h₀) := (inv.«ok» _ s.h₀).1.2.2.1
  have catV : CatOKM v₀ (D.world v₀ ht₀) := (inv.«ok» v₀ ht₀).1.2.2.1
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hbound
  have hs := (catV.dom _).mp ⟨rc, hrc⟩
  simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter] at hs
  obtain ⟨r', ⟨hr', hsafe'⟩, hocc'⟩ := hs
  obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hp
  have hin : rp.occ ∈ ((O.home₁ (O.orgRec y)).rows id).map (·.occ) :=
    occ_push_left (List.mem_map_of_mem hrp)
  have horg : O.org r'.occ = O.org rp.occ := by rw [hocc']; exact (s.embed rp.occ hin).2
  have hsafe : rp.safeRecord = true := by
    rw [← so _ _ ht₀ s.h₀ r' hr' rp hrp horg]; exact hsafe'
  obtain ⟨rc₀, h₀⟩ := (catH₀.dom rp.occ).mpr (by
    simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter]
    exact ⟨rp, ⟨hrp, hsafe⟩, rfl⟩)
  rw [h₀]; rfl

/-- The rows of a record of well-formed shape carry the record's safety as their own flags. -/
theorem shape_safe {q : RecordView Nat} (shape : ModuleRecordShape id q) :
    ∀ p ∈ q.rows, q.submittedSafe = decide p.2.Safe := by
  intro p hp
  unfold ModuleRecordShape RecordShape at shape
  cases hs : q.submittedSafe <;> cases hsub : q.submitted <;> simp only [hs, hsub] at shape
  all_goals (try split at shape) <;> first
    | contradiction
    | exact shape.elim
    | simp [shape p hp]
    | (obtain ⟨r, hrows, -, -, -, hsafe, -⟩ := shape
       rw [hrows] at hp
       simp only [List.mem_singleton] at hp
       subst hp
       simp [hsafe])

theorem mem_placed_row {q : RecordView Nat} {r : PlacedRow Nat} (hr : r ∈ q.placed id) :
    ∃ p ∈ q.rows, r.row = p.2 ∧ r.safeRecord = q.submittedSafe := by
  unfold RecordView.placed at hr
  obtain ⟨⟨⟨k, rv⟩, i⟩, hmem, hmap⟩ := List.mem_filterMap.mp hr
  obtain ⟨nm, -, rfl⟩ := Option.map_eq_some_iff.mp hmap
  exact ⟨(k, rv), List.fst_mem_of_mem_zipIdx hmem, rfl, rfl⟩

/-- Every row of an item pushed on a well-formed cut has the safety of its own flags: a submission's
by its record's shape, a replayed block's by construction. A file base is not covered: its rows'
safety is supplied with the decoded rows. -/
theorem _root_.Leap.ModuleTheory.CutWF.itemSafe {C : CaptureData Nat} {h : ModuleCut Nat}
    {x : ModuleItem Nat} (wf : CutWF C (h.push x)) :
    ∀ r ∈ x.rows id, r.safeRecord = decide r.row.Safe := by
  intro r hr
  cases wf with
  | submitted _ _ _ _ _ _ shape =>
    obtain ⟨p, hp, hrow, hsafe⟩ := mem_placed_row hr
    rw [hsafe, hrow]; exact shape_safe shape p hp
  | placedSubmitted _ _ _ _ _ _ shape =>
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p, hp, hrow, hsafe⟩ := mem_placed_row hr₀
    change r₀.safeRecord = decide r₀.row.Safe
    rw [hsafe, hrow]; exact shape_safe shape p hp
  | replay =>
    obtain ⟨raw, -, hraw⟩ := List.mem_filterMap.mp hr
    obtain ⟨key, -, rfl⟩ := Option.map_eq_some_iff.mp hraw
    rfl

end Leap.ImageTheory
