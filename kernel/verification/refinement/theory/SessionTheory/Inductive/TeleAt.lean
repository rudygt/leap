module

public import Metalean

@[expose] public section

/-!
# Closed Telescope Terms Applied at a Rule Set

At a quotient-regular head-rule set: a term of a closed Π over a well-formed telescope, applied to two
argument families convertible at the telescope's successive entries, gives convertible applications
(`pi_apps_congrR`); and the closed λ over the telescope applied to typed arguments β-reduces to its body
substituted by them (`lam_apps_betaR`).
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {K : HeadRuleSet ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem subst_wk_comp_last {k : Nat} (xs : Subst ζ ℓ (k + 1) n) :
    (Subst.wk.comp xs).extend (xs (Fin.last k)) = xs := by
  funext v
  refine Fin.lastCases ?_ (fun w => ?_) v
  · simp [Subst.extend_last]
  · simp [Subst.extend_castSucc, Subst.comp, Subst.wk]

theorem subst_wk_comp_eq {k : Nat} (xs : Subst ζ ℓ (k + 1) n) :
    (Subst.wk.comp xs) = fun i => xs i.castSucc := by
  funext v
  simp [Subst.comp, Subst.wk]

theorem closed_subst_eq_wkClosed (e : Expr ζ ℓ 0) (σ : Subst ζ ℓ 0 n) : e.subst σ = e.wkClosed :=
  Expr.wkClosed_subst e σ

theorem SubstWFR.nil_left {σ : Subst ζ ℓ 0 n} : SubstWFR E K .nil Γ σ := nofun

/-- Application of convertible terms of a closed Π type to convertible argument families. -/
theorem pi_apps_congrR (hQ : K.QuotRegular) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k) {ret : Expr ζ ℓ k} {u : Level ℓ},
    E[Δ] ⊢[K] ok → E[Δ] ⊢[K] ret : .sort u →
    ∀ {f₁ f₂ : Expr ζ ℓ n}, E[Γ] ⊢[K] f₁ ≡ f₂ : (Δ.pi ret).wkClosed →
    ∀ {xs₁ xs₂ : Subst ζ ℓ k n}, SubstEqR E K Δ Γ xs₁ xs₂ →
    E[Γ] ⊢[K] f₁.apps xs₁ ≡ f₂.apps xs₂ : ret.subst xs₁
  | _, .nil, ret, u, _, _, f₁, f₂, hf, xs₁, xs₂, _ => by
    simp only [Expr.apps_zero, closed_subst_eq_wkClosed]
    exact hf
  | _, .snoc Δ₀ t, ret, u, hΔ, hret, f₁, f₂, hf, xs₁, xs₂, hxs => by
    have ⟨v, ht⟩ := hΔ.last
    have hret' : E[Δ₀] ⊢[K] .forallE t ret : .sort (.imax v u) := .forallEDF ht hret hret
    have ih := pi_apps_congrR hQ Δ₀ hΔ.init hret' hf hxs.wk_comp
    have hσ₀ := (hxs.wk_comp).left
    have htσ : E[Γ] ⊢[K] t.subst (Subst.wk.comp xs₁) : .sort v := by
      simpa using DefeqR.substitution hσ₀ ht
    have hretσ : E[Γ.snoc (t.subst (Subst.wk.comp xs₁))] ⊢[K] ret.subst (Subst.wk.comp xs₁).lift : .sort u := by
      simpa using DefeqR.substitution (SubstWFR.lift ⟨v, ht⟩ hσ₀) hret
    have hlast : E[Γ] ⊢[K] xs₁ (Fin.last _) ≡ xs₂ (Fin.last _) : t.subst (Subst.wk.comp xs₁) := by
      have h := hxs (Fin.last _)
      rwa [Ctx.get_last, Expr.wk_subst] at h
    have hinst := DefeqR.inst_congr hretσ.left hlast hQ
    have happ := DefeqR.appDF htσ hretσ ih hlast hinst
    rw [Expr.inst_subst_lift, subst_wk_comp_last, subst_wk_comp_eq, subst_wk_comp_eq] at happ
    rw [Expr.apps_last, Expr.apps_last]
    exact happ

/-- The closed λ over a telescope applied to arguments typed at its entries β-reduces to its body. -/
theorem lam_apps_betaR (hQ : K.QuotRegular) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k) {body ret : Expr ζ ℓ k} {u : Level ℓ},
    E[Δ] ⊢[K] ok → E[Δ] ⊢[K] ret : .sort u → E[Δ] ⊢[K] body : ret →
    ∀ {xs : Subst ζ ℓ k n}, SubstWFR E K Δ Γ xs →
    E[Γ] ⊢[K] (Δ.lam body).wkClosed.apps xs ≡ body.subst xs : ret.subst xs
  | _, .nil, body, ret, u, _, _, hbody, xs, hxs => by
    simp only [Expr.apps_zero]
    have h := DefeqR.substitution hxs hbody
    rw [closed_subst_eq_wkClosed] at h ⊢
    exact h
  | _, .snoc Δ₀ t, body, ret, u, hΔ, hret, hbody, xs, hxs => by
    have ⟨v, ht⟩ := hΔ.last
    have hret' : E[Δ₀] ⊢[K] .forallE t ret : .sort (.imax v u) := .forallEDF ht hret hret
    have hbody' : E[Δ₀] ⊢[K] .lam t body : .forallE t ret := .lamDF ht hret hret hbody hbody
    have hσ₀ : SubstWFR E K Δ₀ Γ (Subst.wk.comp xs) := SubstEqR.wk_comp hxs
    have ih := lam_apps_betaR hQ Δ₀ hΔ.init hret' hbody' hσ₀
    have htσ : E[Γ] ⊢[K] t.subst (Subst.wk.comp xs) : .sort v := by
      simpa using DefeqR.substitution hσ₀ ht
    have hlift := SubstWFR.lift ⟨v, ht⟩ hσ₀
    have hretσ : E[Γ.snoc (t.subst (Subst.wk.comp xs))] ⊢[K] ret.subst (Subst.wk.comp xs).lift : .sort u := by
      simpa using DefeqR.substitution hlift hret
    have hbodyσ : E[Γ.snoc (t.subst (Subst.wk.comp xs))] ⊢[K] body.subst (Subst.wk.comp xs).lift :
        ret.subst (Subst.wk.comp xs).lift := DefeqR.substitution hlift hbody
    have hx : E[Γ] ⊢[K] xs (Fin.last _) : t.subst (Subst.wk.comp xs) := by
      have h := hxs (Fin.last _)
      rwa [Ctx.get_last, Expr.wk_subst] at h
    have hretx : E[Γ] ⊢[K] (ret.subst (Subst.wk.comp xs).lift).inst (xs (Fin.last _)) : .sort u := by
      rw [Expr.inst_subst_lift, subst_wk_comp_last]
      simpa using DefeqR.substitution hxs hret
    have hbodyx : E[Γ] ⊢[K] (body.subst (Subst.wk.comp xs).lift).inst (xs (Fin.last _)) :
        (ret.subst (Subst.wk.comp xs).lift).inst (xs (Fin.last _)) := by
      rw [Expr.inst_subst_lift, Expr.inst_subst_lift, subst_wk_comp_last]
      exact DefeqR.substitution hxs hbody
    have happ := DefeqR.appDF htσ hretσ ih hx (DefeqR.inst_congr hretσ hx hQ)
    have hbeta := DefeqR.beta htσ hretσ hbodyσ hx hretx hbodyx
    have h := happ.trans hbeta
    rw [Expr.inst_subst_lift, Expr.inst_subst_lift, subst_wk_comp_last, subst_wk_comp_eq] at h
    rw [Expr.apps_last]
    exact h

/-- The closed λ over a well-formed telescope is typed at the closed Π, in any context. -/
theorem lam_typedR :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k) {body ret : Expr ζ ℓ k} {u : Level ℓ},
    E[Δ] ⊢[K] ok → E[Δ] ⊢[K] ret : .sort u → E[Δ] ⊢[K] body : ret →
    E[Γ] ⊢[K] (Δ.lam body).wkClosed : (Δ.pi ret).wkClosed
  | _, .nil, body, ret, u, _, _, hbody => by
    have h := DefeqR.substitution (SubstWFR.nil_left (Γ := Γ) (σ := fun v => v.elim0)) hbody
    rwa [closed_subst_eq_wkClosed, closed_subst_eq_wkClosed] at h
  | _, .snoc Δ₀ t, body, ret, u, hΔ, hret, hbody => by
    have ⟨v, ht⟩ := hΔ.last
    exact lam_typedR Δ₀ hΔ.init (.forallEDF ht hret hret) (.lamDF ht hret hret hbody hbody)

end Leap.SessionTheory
