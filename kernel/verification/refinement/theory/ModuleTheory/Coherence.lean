module

public import ModuleTheory.Diagram
public import ModuleTheory.Glue
public import ModuleTheory.Seed

/-!
# Coherence (C1)

For cuts `u`, `t` of a diagram with every origin of `u` occurring in `t`, there is a world
morphism from `u`'s world into `t`'s over the origin embedding. The step case glues the morphism
from the predecessor with the morphism from the item's home into `t`; the latter comes from the
item of `t` that stands for the same origin, its own home step and the prefix morphism from that
item's cut to `t`. `coherence_step` is the step case for any source of the morphisms out of a
home; `coherence` is the induction for cuts that begin at a fresh input.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

/-- `t` extends `a` by pushed items. -/
inductive ModuleCut.IsPrefix : ModuleCut Nat → ModuleCut Nat → Prop
  | refl (a : ModuleCut Nat) : IsPrefix a a
  | push {a t : ModuleCut Nat} (x : ModuleItem Nat) : IsPrefix a t → IsPrefix a (t.push x)

/-- The initial cut below every pushed item. -/
def ModuleCut.root : ModuleCut Nat → ModuleCut Nat
  | .fresh e => .fresh e
  | .fileBase e a rs => .fileBase e a rs
  | .thawBase e t f i rs => .thawBase e t f i rs
  | .push h _ => h.root

theorem ModuleCut.IsPrefix.inDom {D : TDiagramM} {a t : ModuleCut Nat} (p : a.IsPrefix t)
    (ht : D.inDom t) : D.inDom a := by
  induction p with
  | refl => exact ht
  | push x _ ih => exact ih (D.closed ht)

theorem ModuleCut.IsPrefix.occs {a t : ModuleCut Nat} (p : a.IsPrefix t) {o : Placement}
    (ho : o ∈ (a.rows id).map (·.occ)) : o ∈ (t.rows id).map (·.occ) := by
  induction p with
  | refl => exact ho
  | push x _ ih =>
    rw [ModuleCut.rows, List.map_append]
    exact List.mem_append_left _ ih

/-- Every row of a cut that begins at a fresh input belongs to a pushed item. -/
theorem ModuleCut.mem_items {t : ModuleCut Nat} {e : Nat} (root : t.root = .fresh e)
    {o : Placement} (ho : o ∈ (t.rows id).map (·.occ)) :
    ∃ (a : ModuleCut Nat) (x : ModuleItem Nat), (a.push x).IsPrefix t ∧
      ∃ r ∈ x.rows id, r.occ = o := by
  induction t with
  | fresh => simp [ModuleCut.rows] at ho
  | fileBase => cases root
  | thawBase => cases root
  | push h x ih =>
    rw [ModuleCut.rows, List.map_append] at ho
    rcases List.mem_append.mp ho with old | new
    · obtain ⟨a, y, p, r⟩ := ih root old
      exact ⟨a, y, .push x p, r⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp new
      exact ⟨h, x, .refl _, r, hr, rfl⟩

theorem OriginEmbedding.mono {O : Origins Nat} {s s' t t' : ModuleCut Nat} {φ : Placement → Placement}
    (e : OriginEmbedding id O s t φ)
    (src : ∀ o ∈ (s'.rows id).map (·.occ), o ∈ (s.rows id).map (·.occ))
    (tgt : ∀ o ∈ (t.rows id).map (·.occ), o ∈ (t'.rows id).map (·.occ)) :
    OriginEmbedding id O s' t' φ := by
  intro o ho
  obtain ⟨hm, horg⟩ := e o (src o ho)
  exact ⟨tgt _ hm, horg⟩

theorem occ_push_left {h : ModuleCut Nat} {x : ModuleItem Nat} {o : Placement}
    (ho : o ∈ (h.rows id).map (·.occ)) : o ∈ ((h.push x).rows id).map (·.occ) := by
  rw [ModuleCut.rows, List.map_append]
  exact List.mem_append_left _ ho

theorem occ_push_right {h : ModuleCut Nat} {x : ModuleItem Nat} {o : Placement}
    (ho : o ∈ (x.rows id).map (·.occ)) : o ∈ ((h.push x).rows id).map (·.occ) := by
  rw [ModuleCut.rows, List.map_append]
  exact List.mem_append_right _ ho

/-- A bound placement is a row of the cut. -/
theorem CatOKM.occ {h : ModuleCut Nat} {W : TWorld} (cat : CatOKM h W) {o : Placement}
    {rc : RoleCoord (ζ := W.ζ)} (hc : W.coord o = some rc) : o ∈ (h.rows id).map (·.occ) := by
  have hs := (cat.dom o).mp ⟨rc, hc⟩
  simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter] at hs
  obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hs
  exact List.mem_map_of_mem hr

/-- What coherence reads of the diagram invariant, with the identification of origins: a row of an
item of the diagram that stands for a row of a home item belongs to an item of that origin. -/
structure Coherent (D : TDiagramM) (O : Origins Nat) : Prop where
  cat : ∀ h hh, CatOKM h (D.world h hh)
  orgInj : ∀ h, D.inDom h → OrgInj id O h
  former : ∀ h hh {ι} (_η : Head (D.world h hh).ζ (.inductive ι)), 0 < ι.nsorts
  reflect : ∀ h x (hh : D.inDom (h.push x))
    (ext : (D.world h (D.closed hh)).E.as ⟶ (D.world _ hh).E.as) {ι}
    (η : Head (D.world h (D.closed hh)).ζ (.inductive ι)) d₁,
    (D.world _ hh).indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, (D.world h (D.closed hh)).indDecor η = some d₀ ∧ d₁ = d₀.map ext
  home : ∀ u x hu, HomeAt D O u x hu
  sameOrigin : ∀ (a : ModuleCut Nat) (x : ModuleItem Nat), D.inDom (a.push x) → ∀ κ,
    D.inDom (O.home₁ κ) →
    ∀ r ∈ x.rows id, ∀ r' ∈ (O.homeItem κ).rows id, O.org r.occ = O.org r'.occ → O.orgRec x = κ

variable {D : TDiagramM} {O : Origins Nat}

/-- Prefix morphisms along the items of a cut. -/
theorem prefix_wmor (hc : Coherent D O) {a t : ModuleCut Nat} (p : a.IsPrefix t) (ht : D.inDom t) :
    Nonempty (WMor (D.world a (p.inDom ht)) (D.world t ht) id) := by
  induction p with
  | refl => exact ⟨WMor.id _⟩
  | push x p ih =>
    obtain ⟨m⟩ := ih (D.closed ht)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, step⟩ := hc.home _ x ht
    exact ⟨(WMor.ofPrefix step.2.1 step.2.2.2).comp m⟩

/-- A home whose item has a row standing for a row of a cut that begins at a fresh input maps into
that cut, over an origin embedding. -/
theorem home_reach (hc : Coherent D O) {t : ModuleCut Nat} (ht : D.inDom t) {e : Nat}
    (root : t.root = .fresh e) (κ : O.OrgRec) (h₁ : D.inDom (O.home₁ κ))
    {r : PlacedRow Nat} (hr : r ∈ (O.homeItem κ).rows id) {p : Placement}
    (hp : p ∈ (t.rows id).map (·.occ)) (horg : O.org p = O.org r.occ) :
    ∃ ψ, OriginEmbedding id O (O.home₁ κ) t ψ ∧ Nonempty (WMor (D.world _ h₁) (D.world t ht) ψ) := by
  obtain ⟨a, x, pre, r', hr', rfl⟩ := ModuleCut.mem_items root hp
  have hx := pre.inDom ht
  have hκ := hc.sameOrigin a x hx κ h₁ r' hr' r hr horg
  subst hκ
  obtain ⟨_, h₁', φt, _, _, _, oe, _, _, mt₁, _⟩ := hc.home a x hx
  obtain ⟨pfx⟩ := prefix_wmor hc pre ht
  exact ⟨φt, oe.mono (fun _ h => h) (fun _ h => pre.occs h), ⟨pfx.comp mt₁⟩⟩

/-- C1, the step case: from a morphism out of the predecessor and morphisms out of the item's home,
a morphism out of the pushed cut. -/
theorem coherence_step (hc : Coherent D O) {u₀ : ModuleCut Nat} {y : ModuleItem Nat}
    (hu : D.inDom (u₀.push y)) {t : ModuleCut Nat} (ht : D.inDom t) {φ : Placement → Placement}
    (oe : OriginEmbedding id O (u₀.push y) t φ)
    (n₀ : WMor (D.world u₀ (D.closed hu)) (D.world t ht) φ)
    (reach : ∀ (h₁ : D.inDom (O.home₁ (O.orgRec y))), ∀ r ∈ (O.homeItem (O.orgRec y)).rows id,
      ∀ p ∈ (t.rows id).map (·.occ), O.org p = O.org r.occ →
      ∃ ψ, OriginEmbedding id O (O.home₁ (O.orgRec y)) t ψ ∧
        Nonempty (WMor (D.world _ h₁) (D.world t ht) ψ)) :
    Nonempty (WMor (D.world _ hu) (D.world t ht) φ) := by
  obtain ⟨h₀, h₁, φu, mu, exts, addeds, oeU, home, extu, mu₁, step⟩ := hc.home u₀ y hu
  have hRoles := (hc.cat _ h₁).roles
  have hFormers : ∀ {ι} (η : Head (D.world _ h₁).ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
        (D.world _ h₁).pre.sigs).position → 0 < ι.nsorts :=
    fun η _ => hc.former _ h₁ η
  by_cases empty : addeds = []
  · exact ⟨WMor.extendOld step n₀ home empty hRoles hFormers⟩
  obtain ⟨⟨o, rc⟩, hmem⟩ := List.exists_mem_of_ne_nil addeds empty
  obtain ⟨vacant, bound⟩ := (bindingsExtend_mem_iff home).mp hmem
  /- The new binding sits at a row of the home item. -/
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ (O.homeItem (O.orgRec y)).rows id, r.occ = o := by
    have hs := ((hc.cat _ h₁).dom o).mp ⟨rc, bound⟩
    simp only [Origins.home₁, ModuleCut.safeOccs_push, List.mem_append] at hs
    rcases hs with old | new
    · obtain ⟨rc₀, h₀c⟩ := ((hc.cat _ h₀).dom o).mpr old
      rw [vacant] at h₀c
      cases h₀c
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp new
      exact ⟨r, (List.mem_filter.mp hr).1, rfl⟩
  have homeOcc : ∀ o ∈ (((O.home₁ (O.orgRec y))).rows id).map (·.occ),
      φ (φu o) ∈ (t.rows id).map (·.occ) ∧ O.org (φ (φu o)) = O.org o := by
    intro o ho
    obtain ⟨hu', horg⟩ := oeU o ho
    obtain ⟨ht', horg'⟩ := oe (φu o) hu'
    exact ⟨ht', horg'.trans horg⟩
  have hrOcc : r.occ ∈ ((O.home₁ (O.orgRec y)).rows id).map (·.occ) :=
    occ_push_right (List.mem_map_of_mem hr)
  obtain ⟨ψ, oeψ, ⟨n₁⟩⟩ :=
    reach h₁ r hr _ (homeOcc _ hrOcc).1 (homeOcc _ hrOcc).2
  have onHome : ∀ o ∈ ((O.home₁ (O.orgRec y)).rows id).map (·.occ), φ (φu o) = ψ o := by
    intro o ho
    obtain ⟨hφ, eφ⟩ := homeOcc o ho
    obtain ⟨hψ, eψ⟩ := oeψ o ho
    exact hc.orgInj t ht hφ hψ (eφ.trans eψ.symm)
  have reflectH : ∀ {ι} (η : Head (D.world _ h₀).ζ (.inductive ι)) d₁,
      (D.world _ h₁).indDecor (η.map exts.sigs) = some d₁ →
        ∃ d₀, (D.world _ h₀).indDecor η = some d₀ ∧ d₁ = d₀.map exts :=
    fun η d₁ h => hc.reflect (O.home₀ (O.orgRec y)) (O.homeItem (O.orgRec y)) h₁ exts η d₁ h
  have square : (n₀.comp mu).ρ = (n₁.comp (WMor.ofPrefix home reflectH)).ρ := by
    apply wmor_unique_on _ _ _ (hc.cat _ h₀).roles (fun η _ => hc.former _ h₀ η)
    intro o rc ho
    exact onHome o (occ_push_left ((hc.cat _ h₀).occ ho))
  have agree : ∀ p ∈ addeds, φ (φu p.1) = ψ p.1 := by
    intro p hp
    exact onHome p.1 ((hc.cat _ h₁).occ ((bindingsExtend_mem_iff home).mp hp).2)
  have injφ : ∀ a b rca rcb, (D.world _ hu).coord a = some rca →
      (D.world _ hu).coord b = some rcb → φ a = φ b → a = b := by
    intro a b rca rcb ha hb hab
    have ha' := (hc.cat _ hu).occ ha
    have hb' := (hc.cat _ hu).occ hb
    apply hc.orgInj _ hu ha' hb'
    rw [← (oe a ha').2, ← (oe b hb').2, hab]
  exact ⟨WMor.glue step n₀ n₁ home hRoles hFormers (hc.cat _ (D.closed hu)).roles
    (fun η _ => hc.former _ (D.closed hu) η) (fun η => congrArg (fun r => r.apply η) square)
    agree injφ⟩

/-- C1: between cuts that begin at fresh inputs, a morphism over every origin embedding. -/
theorem coherence (hc : Coherent D O) (fresh : ∀ e hh, D.world (.fresh e) hh = freshT) :
    ∀ (u : ModuleCut Nat) (hu : D.inDom u) {e : Nat}, u.root = .fresh e →
    ∀ (t : ModuleCut Nat) (ht : D.inDom t) {e' : Nat}, t.root = .fresh e' →
    ∀ φ, OriginEmbedding id O u t φ → Nonempty (WMor (D.world u hu) (D.world t ht) φ) := by
  intro u
  induction u with
  | fresh e =>
    intro hu _ _ t ht _ _ φ _
    rw [fresh e hu]
    exact ⟨WMor.fromFresh (hc.cat t ht) φ⟩
  | fileBase => intro _ _ root; cases root
  | thawBase => intro _ _ root; cases root
  | push u₀ y ih =>
    intro hu e root t ht e' troot φ oe
    obtain ⟨n₀⟩ := ih (D.closed hu) root t ht troot φ (oe.mono (fun _ h => occ_push_left h) (fun _ h => h))
    exact coherence_step hc hu ht oe n₀ fun h₁ r hr p hp horg =>
      home_reach hc ht troot _ h₁ hr hp horg

end Leap.ModuleTheory
