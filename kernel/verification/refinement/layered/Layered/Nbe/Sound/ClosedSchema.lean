import Metalean.Checker.Acceleration.Rule
import Metalean.Checker.Value.PartialHead

/-! A checked equation between telescope abstractions gives a rule and its closed substitution instances. -/

set_option autoImplicit false

open Metalean Metalean.Checker.Acceleration

namespace Layered.Nbe.Sound

private theorem pi_wkClosed_apps_aux {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (Δ : Metalean.Ctx ζ ℓ 0 (0 + k)) (ret : Expr ζ ℓ (0 + k))
    {f₁ f₂ : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) ⊣ Δ) :
    E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hsub : (fun v : Var 0 => xs ⟨v.val, by omega⟩) = Fin.elim0 := funext fun v => v.elim0
    rw [hsub, Expr.subst_closed]
    simpa [Ctx.pi, Tele.foldr, Expr.apps] using hf
  | snoc m Δ₀ t ih =>
    rw [Expr.apps_last, Expr.apps_last]
    have ⟨hΔ₀, ⟨u, ht⟩⟩ : E[Δ₀] ⊢ ok ∧ E[Δ₀] ⊢ t typ := by
      cases hTele with | snoc h1 h2 => exact ⟨h1, h2⟩
    have ⟨v, hret⟩ := hRet
    have hPiRet : E[Δ₀] ⊢ .forallE t ret typ := ⟨_, .forallEDF ht hret hret⟩
    have hxs0 : E[Γ] ⊢ (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) ⊣ Δ₀ := by
      intro w
      have hw := hxs w.castSucc
      have hget : Ctx.get w.castSucc (Δ₀.snoc t) = (Ctx.get w Δ₀).wk := by
        simp [Ctx.get]; omega
      rw [hget, Expr.wk_subst] at hw
      exact hw
    have hfn := ih (Expr.forallE t ret) (fun p : Fin m => xs p.castSucc) hΔ₀ hPiRet hf hxs0
    simp only [Expr.subst] at hfn
    have hlast : E[Γ] ⊢ xs (Fin.last m) :
        t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) := by
      have hw := hxs (Fin.last (0 + m))
      rw [Ctx.get_last, Expr.wk_subst] at hw
      dsimp only at hw
      have h1 : xs ⟨(Fin.last (0 + m)).val, by omega⟩ = xs (Fin.last m) :=
        congrArg xs (Fin.ext (by simp))
      rw [h1] at hw
      exact hw
    have ht_sub : E[Γ] ⊢ t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) : .sort u :=
      ht.substitution hxs0
    have hret_sub : E[Γ.snoc (t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))] ⊢
        ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc)) : .sort v :=
      hret.substitution (hxs0.lift ⟨u, ht⟩)
    have happ := Defeq.appDF ht_sub hret_sub hfn hlast (hret_sub.inst_congr hlast)
    have hinst : (ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))).inst
        (xs (Fin.last m)) = ret.subst (fun v : Var (0 + m + 1) => xs ⟨v.val, by omega⟩) := by
      rw [Expr.inst_subst_lift]
      congr 1; funext w
      cases w using Fin.lastCases with
      | last => simp only [Subst.extend_last]; congr 1; apply Fin.ext; simp
      | cast w => simp only [Subst.extend_castSucc]; congr 1
    rwa [hinst] at happ

theorem pi_wkClosed_apps_congr {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (Δ : Metalean.Ctx ζ ℓ 0 k) (ret : Expr ζ ℓ k)
    {f₁ f₂ : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ xs ⊣ Δ) :
    E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst xs := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + k) (Δ : Metalean.Ctx ζ ℓ 0 m) (ret : Expr ζ ℓ m),
      E[Δ] ⊢ ok → E[Δ] ⊢ ret typ → E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed →
      E[Γ] ⊢ (fun v : Var m => xs ⟨v.val, by omega⟩) ⊣ Δ →
      E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst (fun v : Var m => xs ⟨v.val, by omega⟩) := by
    rintro _ rfl Δ ret hT hR hf' hxs'
    exact pi_wkClosed_apps_aux Δ ret xs hT hR hf' hxs'
  exact hgen k (Nat.zero_add k).symm Δ ret hTele hRet hf hxs

structure ClosedCheck {ζ : Sigs} (E : Env ζ) {k : Nat} (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop where
  type : ∃ u, E[.nil] ⊢ Γ₀.pi T : .sort u
  conv : E[.nil] ⊢ Γ₀.lam lhs ≡ Γ₀.lam rhs : Γ₀.pi T

def Inst {ζ : Sigs} (E : Env ζ) {k : Nat} (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop :=
  ∀ σ₁ σ₂ : Subst ζ 0 k 0, E[.nil] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀ → E[.nil] ⊢ lhs.subst σ₁ ≡ rhs.subst σ₂ : T.subst σ₁

theorem rule_of_closed {ζ : Sigs} {E : Env ζ} {k : Nat} {Γ₀ : Ctx ζ 0 0 k} {T lhs rhs : Expr ζ 0 k}
    (hE : EnvWF E) (checked : ClosedCheck E Γ₀ T lhs rhs) : Rule E Γ₀ lhs rhs T := by
  obtain ⟨_, typed⟩ := checked.type
  have ⟨ctx, ty⟩ := Ctx.pi_isType_inv (Γ := .nil) Γ₀ .nil typed
  rw [Tele.nil_append] at ctx ty
  have applied := pi_wkClosed_apps_congr Γ₀ T Subst.id ctx ty checked.conv.wkClosed (SubstWF.id ctx)
  have left := Metalean.Checker.Value.Ctx.lam_wkClosed_apps_beta Γ₀ lhs Subst.id hE ctx applied.left
  have right := Metalean.Checker.Value.Ctx.lam_wkClosed_apps_beta Γ₀ rhs Subst.id hE ctx applied.right
  exact ⟨ctx, by simpa only [Expr.subst_id] using (left.symm.trans applied).trans right⟩

theorem inst_of_closed {ζ : Sigs} {E : Env ζ} {k : Nat} {Γ₀ : Ctx ζ 0 0 k} {T lhs rhs : Expr ζ 0 k}
    (hE : EnvWF E) (checked : ClosedCheck E Γ₀ T lhs rhs) : Inst E Γ₀ T lhs rhs :=
  fun _ _ hσ => (rule_of_closed hE checked).inst hσ

end Layered.Nbe.Sound
