module

public import SessionTheory.Inductive.SlotsIn
public import SessionTheory.Inductive.SlotsSound

@[expose] public section

/-!
# Roles Occurring in a Derivation Are Permitted

Every node at the new head in the terms of a judgment derived at a rule set `K` has a role that `K`
permits (`Permitted`): its formation rule was used to type it, or it was carried over from a premise.
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
  {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}

/-- Both sides and the type of a judgment derived at `K` have permitted roles only. -/
theorem slotsIn_permitted {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t) :
    e₁.SlotsIn (Permitted K I) ∧ e₂.SlotsIn (Permitted K I) ∧ t.SlotsIn (Permitted K I) := by
  induction h with
  | var _ ih => exact ⟨trivial, trivial, ih.1⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, ih.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, ih₁.2.2⟩
  | sortDF => exact ⟨trivial, trivial, trivial⟩
  | constDF _ _ ih => exact ⟨trivial, trivial, ih.1⟩
  | @indDF _ _ _ η _ _ _ _ _ _ _ _ hK ihps ihis =>
    cases η with
    | here => exact ⟨⟨hK, fun p => (ihps p).1, fun i => (ihis i).1⟩, ⟨hK, fun p => (ihps p).2.1, fun i => (ihis i).2.1⟩, trivial⟩
    | there _ => exact ⟨⟨fun p => (ihps p).1, fun i => (ihis i).1⟩, ⟨fun p => (ihps p).2.1, fun i => (ihis i).2.1⟩, trivial⟩
  | @ctorDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihf ihr _ _ iht =>
    cases η with
    | here =>
      exact ⟨⟨hK, fun p => (ihps p).1, fun f => (ihf f).1, fun f => (ihr f).1⟩,
        ⟨hK, fun p => (ihps p).2.1, fun f => (ihf f).2.1, fun f => (ihr f).2.1⟩, iht.1⟩
    | there _ =>
      exact ⟨⟨fun p => (ihps p).1, fun f => (ihf f).1, fun f => (ihr f).1⟩,
        ⟨fun p => (ihps p).2.1, fun f => (ihf f).2.1, fun f => (ihr f).2.1⟩, iht.1⟩
  | @recrDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ hal _ _ _ _ _ _ hK ihps ihms ihmins ihis ihmaj ihres =>
    cases η with
    | here =>
      have hal' : I.RecAllowed _ _ := (Inductive.recAllowed_map I (.step .refl) _ _).1 hal
      exact ⟨⟨⟨hK, hal'⟩, fun p => (ihps p).1, fun t => (ihms t).1, fun t c => (ihmins t c).1, fun i => (ihis i).1,
          ihmaj.1⟩,
        ⟨⟨hK, hal'⟩, fun p => (ihps p).2.1, fun t => (ihms t).2.1, fun t c => (ihmins t c).2.1,
          fun i => (ihis i).2.1, ihmaj.2.1⟩, ihres.1⟩
    | there _ =>
      exact ⟨⟨fun p => (ihps p).1, fun t => (ihms t).1, fun t c => (ihmins t c).1, fun i => (ihis i).1, ihmaj.1⟩,
        ⟨fun p => (ihps p).2.1, fun t => (ihms t).2.1, fun t c => (ihmins t c).2.1, fun i => (ihis i).2.1,
          ihmaj.2.1⟩, ihres.1⟩
  | appDF _ _ _ _ _ _ _ ihf iha ihr => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2.1, iha.2.1⟩, ihr.1⟩
  | lamDF _ _ _ _ _ iht iht' _ ihe _ => exact ⟨⟨iht.1, ihe.1⟩, ⟨iht.2.1, ihe.2.1⟩, ⟨iht.1, iht'.1⟩⟩
  | forallEDF _ _ _ iht ih₁ _ => exact ⟨⟨iht.1, ih₁.1⟩, ⟨iht.2.1, ih₁.2.1⟩, trivial⟩
  | defeqDF _ _ iht ihe => exact ⟨ihe.1, ihe.2.1, iht.2.1⟩
  | beta _ _ _ _ _ _ iht _ ihe' ihe _ iheinst => exact ⟨⟨⟨iht.1, ihe'.1⟩, ihe.1⟩, iheinst.1, iheinst.2.2⟩
  | zeta _ _ _ _ iht ihv _ ihb => exact ⟨⟨iht.1, ihv.1, ihb.1.of_subst⟩, ihb.1, ihb.2.2⟩
  | eta _ _ _ _ _ iht _ _ _ ihe => exact ⟨⟨iht.1, ihe.1.wk, trivial⟩, ihe.1, ihe.2.2⟩
  | etaStruct _ _ _ _ _ _ ihmaj ihre => exact ⟨ihre.1, ihmaj.1, ihmaj.2.2⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.1, ih₁.2.2⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihra => exact ⟨ihl.1, ihra.1, ihl.2.2⟩
  | auxIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihra => exact ⟨ihl.1, ihra.1, ihl.2.2⟩
  | quotDF _ _ _ ihα ihr => exact ⟨⟨ihα.1, ihr.1⟩, ⟨ihα.2.1, ihr.2.1⟩, trivial⟩
  | quotMkDF _ _ _ _ ihα ihr iha => exact ⟨⟨ihα.1, ihr.1, iha.1⟩, ⟨ihα.2.1, ihr.2.1, iha.2.1⟩, ⟨ihα.1, ihr.1⟩⟩
  | quotLiftDF _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨⟨ihα.1, ihr.1, ihβ.1, ihf.1, ihh.1, iha.1⟩, ⟨ihα.2.1, ihr.2.1, ihβ.2.1, ihf.2.1, ihh.2.1, iha.2.1⟩, ihβ.1⟩
  | quotIndDF _ _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres =>
    exact ⟨⟨ihα.1, ihr.1, ihβ.1, ihf.1, iha.1⟩, ⟨ihα.2.1, ihr.2.1, ihβ.2.1, ihf.2.1, iha.2.1⟩, ihres.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihrhs => exact ⟨ihl.1, ihrhs.1, ihl.2.2⟩
  | delta _ _ _ _ ihv => exact ⟨trivial, ihv.1, ihv.2.2⟩

/-- Every entry of a context well formed at `K` has permitted roles only. -/
theorem ctx_slotsIn_permitted {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) : Γ.SlotsIn (Permitted K I) := by
  induction Γ with
  | nil => simp [Ctx.SlotsIn]
  | snoc Γ t ih =>
    obtain ⟨_, ht⟩ := h.last
    exact ⟨ih h.init, (slotsIn_permitted ht).1⟩

end Leap.SessionTheory
