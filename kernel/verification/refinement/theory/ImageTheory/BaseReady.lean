module

public import ModuleTheory.ModuleTheorem

/-!
# The invariant at an initial base (B5)

`BaseReady` is what the image theory proves of a file or thaw base added to the diagram: its base
case of `RealizesM`, the well-formed environment, catalogue, ledger and coupling, quotient
uniqueness, origin injectivity and the sort count of every inductive head. `inv_extend_base`
extends the invariant by such a base; the module theorem then applies above it unchanged.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value

/-- A file or thaw base. -/
def IsBase : ModuleCut Nat → Prop
  | .fileBase .. => True
  | .thawBase .. => True
  | _ => False

/-- A base has no predecessor, so every diagram closes it. -/
theorem closes_base (D : TDiagramM) {h : ModuleCut Nat} (hb : IsBase h) : D.Closes h := by
  intro p x eq
  subst eq
  exact hb.elim

/-- The invariant's clauses at a base cut of a diagram. -/
structure BaseReady (C : CaptureData Nat) (O : Origins Nat) (Base : BasePred) (D : TDiagramM)
    (h : ModuleCut Nat) (hh : D.inDom h) : Prop where
  base : Base D h hh
  wf : EnvWF (D.world h hh).E
  cat : CatOKM h (D.world h hh)
  ledger : LedgerM C D h hh
  sem : CutSemM id C h (D.world h hh)
  quotUnique : QuotUniqueAt id C h
  orgInj : OrgInj id O h
  former : ∀ {ι} (_η : Head (D.world h hh).ζ (.inductive ι)), 0 < ι.nsorts

theorem realizesM_base {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} {h : ModuleCut Nat} (hb : IsBase h) (hh : D.inDom h) (base : Base D h hh) :
    RealizesM fullInd C O Base D h hh := by
  cases h with
  | fileBase => exact base
  | thawBase => exact base
  | fresh => exact hb.elim
  | push => exact hb.elim

/-- B5: a base that is ready in the extended diagram extends the invariant. -/
theorem inv_extend_base {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} (inv : Inv fullInd C O Base D) (baseMono : BaseMono Base D)
    {h : ModuleCut Nat} (hb : IsBase h) (fresh : ¬ D.inDom h) {W : TWorld}
    (ready : BaseReady C O Base (D.extend h W (closes_base D hb)) h (.inr rfl)) :
    Inv fullInd C O Base (D.extend h W (closes_base D hb)) := by
  let D' := D.extend h W (closes_base D hb)
  have hle : D.Le D' := D.extend_le _ _ _
  have newW : ∀ hh : D'.inDom h, D'.world h hh = W := extend_world_new fresh
  have notPush : ∀ {p : ModuleCut Nat} {x : ModuleItem Nat}, p.push x ≠ h := fun e => by
    rw [← e] at hb; exact hb.elim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h' hh
    by_cases hd : D.inDom h'
    · obtain ⟨⟨r, wf, cat, ledger⟩, sem⟩ := inv.«ok» h' hd
      have hw := extend_world_old hd hh
      refine ⟨⟨RealizesM.mono hle (baseMono D' hle) h' hd hh r, ?_, ?_, LedgerM.mono hle hd hh ledger⟩, ?_⟩
      · rw [hw]; exact wf
      · rw [hw]; exact cat
      · rw [hw]; exact sem
    · have ht : h' = h := hh.resolve_left hd
      subst ht
      exact ⟨⟨realizesM_base hb hh ready.base, ready.wf, ready.cat, ready.ledger⟩, ready.sem⟩
  · intro h' hh
    by_cases hd : D.inDom h'
    · exact inv.orgInj h' hd
    · rw [hh.resolve_left hd]; exact ready.orgInj
  · intro h' hh ι η
    by_cases hd : D.inDom h'
    · revert η
      rw [extend_world_old hd hh]
      exact inv.former h' hd
    · have ht : h' = h := hh.resolve_left hd
      subst ht
      exact ready.former η
  · intro p x hh ext ι η d₁ hd₁
    have hd : D.inDom (p.push x) := hh.resolve_right notPush
    revert ext η d₁
    rw [extend_world_old hd hh, extend_world_old (D.closed hd) (D'.closed hh)]
    intro ext η d₁ hd₁
    exact inv.reflect p x hd ext η d₁ hd₁
  · intro u x hu
    exact HomeAt.mono hle (inv.home u x (hu.resolve_right notPush))

end Leap.ImageTheory
