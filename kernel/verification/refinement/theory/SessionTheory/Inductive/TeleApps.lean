module

public import Metalean

@[expose] public section

/-!
# Applying a Term of a Relative Π Type

A term typed in a context `Ω` at a Π over a telescope `T` relative to `Ω`, weakened into any extension
`Ω ++ X`, applied to two families of arguments that are pairwise convertible at the successive entries of
`T`, gives convertible applications at the instantiated body.
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- The substitution fixing the first `N` variables and sending the next `p` ones to `xs`. -/
def extSubst {N n p : Nat} (xs : Fin p → Expr ζ ℓ (N + n)) : Subst ζ ℓ (N + p) (N + n) :=
  fun v => if h : v.val < N then .var ⟨v.val, by omega⟩ else xs ⟨v.val - N, by omega⟩

/-- The weakening of the first `N` variables past `n` more. -/
def wkSubst (N n : Nat) : Subst ζ ℓ N (N + n) := fun v => .var ⟨v.val, by omega⟩

theorem liftN_comp_append {N n p : Nat} (xs : Fin p → Expr ζ ℓ (N + n)) :
    ((wkSubst N n).liftN p).comp (Fin.append Subst.id xs) = extSubst xs := by
  funext v
  rw [Subst.comp, Subst.liftN_eq_append]
  refine Fin.addCases (fun w => ?_) (fun i => ?_) v
  · rw [Fin.append_left]
    simp [wkSubst, extSubst, Expr.var_wkN]
    exact Fin.append_left (u := Subst.id) (v := xs) (⟨w.val, by omega⟩ : Fin (N + n))
  · rw [Fin.append_right]
    simp [extSubst, Expr.boundVars]

theorem substWF_append_weaken {E : Env ζ} {N n : Nat} (Ω : Ctx ζ ℓ 0 N) (X : Ctx ζ ℓ N (N + n))
    (h : E[Ω ++ X] ⊢ ok) : E[Ω ++ X] ⊢ wkSubst N n ⊣ Ω := by
  intro v
  have hv := h.var ⟨v.val, by omega⟩
  rw [Ctx.get_eq_entry_rename (Ω ++ X) ⟨v.val, by omega⟩ v.val (by omega) rfl,
    Ctx.entry_append_left Ω X (Nat.zero_le _) v.isLt] at hv
  change E[Ω ++ X] ⊢ Expr.var ⟨v.val, _⟩ : _
  rw [Ctx.get_eq_entry_rename Ω v v.val v.isLt rfl, Expr.rename_subst, ← Expr.subst_vars] at *
  exact hv

theorem wkN_eq_subst_wkSubst {N n : Nat} (e : Expr ζ ℓ N) : e.wkN n = e.subst (wkSubst N n) := by
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars]
  rfl

theorem entry_substN_wk_append {N n k : Nat} (T : Ctx ζ ℓ N (N + k)) (q : Fin k)
    (xs : Fin k → Expr ζ ℓ (N + n)) (Ω : Ctx ζ ℓ 0 N) :
    ((Ctx.substN (wkSubst N n) k T).entry (p := N + n + q.val) (by omega) (by omega)).subst
        (Fin.append Subst.id fun previous : Fin q.val => xs (previous.castLE q.isLt.le)) =
      ((Ω ++ T).get (Fin.natAdd N q)).subst (extSubst xs) := by
  rw [Ctx.entry_substN (hb' := by omega) (hp' := by omega), Expr.subst_subst, liftN_comp_append,
    Ctx.get_eq_entry_rename _ _ (N + q.val) (by omega) rfl,
    Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega), Expr.rename_subst]
  congr 1

/-- A term of a Π type over a telescope relative to `Ω`, weakened into `Ω ++ X` and applied to two
argument families pairwise convertible at the telescope's successive entries, gives convertible
applications at the instantiated body. -/
theorem tele_apps_congr {E : Env ζ} {N n k : Nat} (Ω : Ctx ζ ℓ 0 N) (X : Ctx ζ ℓ N (N + n))
    (hΩX : E[Ω ++ X] ⊢ ok) {T : Ctx ζ ℓ N (N + k)} {R : Expr ζ ℓ (N + k)}
    (hT : E[Ω ++ T] ⊢ ok) (hR : E[Ω ++ T] ⊢ R typ) {f : Expr ζ ℓ N} (hf : E[Ω] ⊢ f : T.pi R)
    {xs₁ xs₂ : Fin k → Expr ζ ℓ (N + n)}
    (hxs : ∀ q : Fin k, E[Ω ++ X] ⊢ xs₁ q ≡ xs₂ q : ((Ω ++ T).get (Fin.natAdd N q)).subst (extSubst xs₁)) :
    E[Ω ++ X] ⊢ (f.wkN n).apps xs₁ ≡ (f.wkN n).apps xs₂ : R.subst (extSubst xs₁) := by
  have hW := substWF_append_weaken Ω X hΩX
  have hTW : TeleWF E (fun _ => True) Ω T := by simpa using (CtxWF.teleWF hT).of_append.2
  have hΔ := hTW.substitution hW
  have ⟨u, hRu⟩ := hR
  have hRW : E[(Ω ++ X) ++ Ctx.substN (wkSubst N n) k T] ⊢ R.subst ((wkSubst N n).liftN k) typ :=
    ⟨u, by simpa using Defeq.substitution (SubstWF.liftN hTW hW) hRu⟩
  have hf' : E[Ω ++ X] ⊢ f.wkN n : (Ctx.substN (wkSubst N n) k T).pi (R.subst ((wkSubst N n).liftN k)) := by
    have h := Defeq.wkN (Δ := X) hf
    rwa [wkN_eq_subst_wkSubst (T.pi R), Ctx.pi_subst] at h
  have h := Ctx.pi_applyFamily (xs₁ := xs₁) (xs₂ := xs₂) hΩX hΔ hRW
    (fun q => by rw [entry_substN_wk_append T q xs₁ Ω]; exact hxs q) hf'
  rwa [Expr.subst_subst, liftN_comp_append] at h

end Leap.SessionTheory
