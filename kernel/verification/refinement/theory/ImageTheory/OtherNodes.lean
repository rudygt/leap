module

public import ImageTheory.Coherence

/-!
# Other selected sources of a file base (B2)

Every head of a catalogued receiver other than the private seed's is bound at a placement, so a
world morphism whose placement reaches every bound placement of the receiver from a bound placement
of the source is onto the receiver's heads (`onto_heads`).
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Leap.EndStatement Metalean Metalean.Checker.Value Layered.Check

/-- B2, onto heads: a world morphism whose placement reaches every bound placement of a catalogued
receiver from a bound placement of the source is onto the receiver's heads, given that every
inductive head of the receiver has a sort. -/
theorem onto_heads {Ws W : TWorld} {φ : Placement → Placement} (m : WMor Ws W φ) {h : ModuleCut Nat}
    (cat : CatOKM h W) (former : ∀ {ι} (_η : Head W.ζ (.inductive ι)), 0 < ι.nsorts)
    (reach : ∀ o rc, W.coord o = some rc → ∃ p rc₀, Ws.coord p = some rc₀ ∧ φ p = o) :
    ∀ sig (η : Head W.ζ sig), ∃ ηs : Head Ws.ζ sig, m.ρ.apply ηs = η := by
  have pre : ∀ o rc, W.coord o = some rc →
      ∃ rc₀ : RoleCoord (ζ := Ws.ζ), rc = roleCoordMapHead m.ρ rc₀ := by
    intro o rc hc
    obtain ⟨p, rc₀, hp, rfl⟩ := reach o rc hc
    exact ⟨rc₀, Option.some.inj ((m.coord p rc₀ hp).symm.trans hc).symm⟩
  intro sig η
  have roles := cat.roles sig η
  cases sig with
  | const kind nl =>
    obtain ⟨o, ho⟩ := roles
    obtain ⟨rc₀, e⟩ := pre o _ ho
    cases rc₀ <;> simp only [roleCoordMapHead, reduceCtorEq] at e
    obtain ⟨rfl, rfl, he⟩ := RoleCoord.const.inj e
    exact ⟨_, (eq_of_heq he).symm⟩
  | quot =>
    obtain ⟨o, ho⟩ := roles
    obtain ⟨rc₀, e⟩ := pre o _ ho
    cases rc₀ <;> simp only [roleCoordMapHead, reduceCtorEq] at e
    exact ⟨_, (RoleCoord.quotTy.inj e).symm⟩
  | «inductive» ι =>
    simp only [RolesBound] at roles
    split at roles
    · rename_i hpos
      obtain ⟨hsig, heta⟩ := headPositionInj hpos
      cases Sig.inductive.inj hsig
      exact ⟨_, m.seed.trans (eq_of_heq heta).symm⟩
    · obtain ⟨o, ho⟩ := roles.2.1 ⟨0, former η⟩
      obtain ⟨rc₀, e⟩ := pre o _ ho
      cases rc₀ <;> simp only [roleCoordMapHead, reduceCtorEq] at e
      obtain ⟨rfl, he, -⟩ := RoleCoord.ind.inj e
      exact ⟨_, (eq_of_heq he).symm⟩

end Leap.ImageTheory
