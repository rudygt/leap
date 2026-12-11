module

public import SessionTheory.QuotSig
public import Metalean.Metatheory.SubjectReduction
public import Metalean.Metatheory.Injectivity
public import Metalean.Metatheory.Conversion
public import Metalean.Checker.Value.SubstCongr

/-! # Definitional coherence for readings over module captures -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value
open Leap.EndStatement (LocalTele)
open Leap.SessionTheory

private def SubstEquiv {ζ : Sigs} (E : Env ζ) {ℓ k n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (σ₁ σ₂ : Subst ζ ℓ k n) : Prop :=
  ∀ v : Var k, σ₁ v = σ₂ v ∨ ∃ T : Expr ζ ℓ n, E[Γ] ⊢ σ₁ v ≡ σ₂ v : T

private theorem ctxEquiv_refl {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : CtxEquiv E Γ Γ := by
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hty⟩ := ht
    exact .snoc ih (.ofDefEq hty)

private theorem typeEq_map_ctx {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n}
    (h12 : ∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t)
    {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (h12 d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem typeEq_wk_snoc {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc D] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (by simpa [Expr.wk, Expr.wkFrom, Expr.rename] using d.wk D)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem ctxEquiv_get_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using typeEq_wk_snoc _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using typeEq_wk_snoc _ (ih w)

private theorem ctxEquiv_transport_all {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) :
    (∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t) ∧
    (∀ {e₁ e₂ t}, E[Γ₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁] ⊢ e₁ ≡ e₂ : t) ∧
    (E[Γ₁] ⊢ ok → E[Γ₂] ⊢ ok) ∧
    (E[Γ₂] ⊢ ok → E[Γ₁] ⊢ ok) := by
  induction h with
  | nil => exact ⟨id, id, id, id⟩
  | @snoc n Γ₁ Γ₂ t₁ t₂ hprev ht ih =>
    obtain ⟨h12, h21, hwf12, hwf21⟩ := ih
    have ht_in_2 : E[Γ₂] ⊢ t₁ ≡ t₂ typ := typeEq_map_ctx h12 ht
    have hwf_snoc12 : E[Γ₁.snoc t₁] ⊢ ok → E[Γ₂.snoc t₂] ⊢ ok := by
      intro hok; cases hok with | snoc hok1 _ => exact .snoc (hwf12 hok1) ht_in_2.right
    have hwf_snoc21 : E[Γ₂.snoc t₂] ⊢ ok → E[Γ₁.snoc t₁] ⊢ ok := by
      intro hok; cases hok with | snoc hok2 _ => exact .snoc (hwf21 hok2) ht.left
    have h12_snoc : ∀ {e₁ e₂ t}, E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₁.snoc t₂] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht hd
      have hsub : E[Γ₂.snoc t₂] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₁.snoc t₂ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₂⟩ := ht_in_2.right
          have htwk : E[Γ₂.snoc t₂] ⊢ t₂.wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using ht₂.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : t₂.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₂.snoc t₂) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : ((Γ₁.snoc t₂).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget2 : E[Γ₂] ⊢ Γ₁.get w ≡ Γ₂.get w typ := typeEq_map_ctx h12 (ctxEquiv_get_eq hprev w)
          have ⟨u, hw2⟩ := hget2.right
          have hw2wk : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using hw2.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var w.castSucc : (Γ₂.get w).wk := by
            simpa [Ctx.get, hne] using Defeq.var (Γ := Γ₂.snoc t₂) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw2wk)
          have hconv : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk ≡ (Γ₁.get w).wk typ := typeEq_wk_snoc t₂ hget2.symm
          change E[Γ₂.snoc t₂] ⊢ .var w.castSucc : ((Γ₁.snoc t₂).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    have h21_snoc : ∀ {e₁ e₂ t}, E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₂.snoc t₁] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht_in_2.symm hd
      have hsub : E[Γ₁.snoc t₁] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₂.snoc t₁ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₁⟩ := ht.left
          have htwk : E[Γ₁.snoc t₁] ⊢ t₁.wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using ht₁.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : t₁.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₁.snoc t₁) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : ((Γ₂.snoc t₁).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget : E[Γ₁] ⊢ Γ₁.get w ≡ Γ₂.get w typ := ctxEquiv_get_eq hprev w
          have ⟨u, hw1⟩ := hget.left
          have hw1wk : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using hw1.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var w.castSucc : (Γ₁.get w).wk := by
            simpa [Ctx.get, hne] using Defeq.var (Γ := Γ₁.snoc t₁) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw1wk)
          have hconv : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk ≡ (Γ₂.get w).wk typ := typeEq_wk_snoc t₁ hget
          change E[Γ₁.snoc t₁] ⊢ .var w.castSucc : ((Γ₂.snoc t₁).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    exact ⟨h12_snoc, h21_snoc, hwf_snoc12, hwf_snoc21⟩

private theorem ctxEquiv_toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    {e₁ e₂ t} (hd : E[Γ₁] ⊢ e₁ ≡ e₂ : t) : E[Γ₂] ⊢ e₁ ≡ e₂ : t :=
  (ctxEquiv_transport_all h).1 hd

private theorem ctxEquiv_toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    {e₁ e₂ t} (hd : E[Γ₂] ⊢ e₁ ≡ e₂ : t) : E[Γ₁] ⊢ e₁ ≡ e₂ : t :=
  (ctxEquiv_transport_all h).2.1 hd

private theorem ctxEquiv_wf_left {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    (hΓ₂ : E[Γ₂] ⊢ ok) : E[Γ₁] ⊢ ok :=
  (ctxEquiv_transport_all h).2.2.2 hΓ₂

private theorem substEquiv_symm {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) : SubstEquiv E Γ σ₂ σ₁ := fun v =>
  match h v with
  | .inl heq => .inl heq.symm
  | .inr ⟨T, hd⟩ => .inr ⟨T, hd.symm⟩

private theorem substEquiv_lift {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {D : Expr ζ ℓ n} {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) :
    SubstEquiv E (Γ.snoc D) σ₁.lift σ₂.lift := fun v => by
  cases v using Fin.lastCases with
  | last => exact .inl (by simp [Subst.lift])
  | cast w =>
    simp only [Subst.lift_castSucc]
    rcases h w with heq | ⟨T, hd⟩
    · exact .inl (congrArg Expr.wk heq)
    · exact .inr ⟨T.wk, Defeq.wk D hd⟩

private theorem subst_lift_inst {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1))
    (sub : Subst ζ ℓ k n) (a : Expr ζ ℓ n) :
    (e.subst sub.lift).inst a = e.subst (sub.extend a) := by
  change (e.subst sub.lift).subst (Subst.id.extend a) = _
  rw [Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift, Subst.extend]
  | cast w =>
    have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
    simp only [Subst.comp, Subst.lift, hw, ↓reduceDIte, Expr.wk, Expr.wkFrom_subst,
      Subst.extend_castSucc]
    have hsub : (fun x : Var n => (Subst.id.extend a) (Ren.wkFrom n x)) = Subst.id := by
      funext x
      have hx : Ren.wkFrom n x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n by omega]
      rw [hx, Subst.extend_castSucc]
    rw [hsub, Expr.subst_id]
    rfl

private theorem app_typed_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢ a₁ ≡ a₂ : D) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  have ⟨_, hπTy⟩ := hf.regular
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hπTy
  exact Defeq.appDF hD hB hf ha (hB.inst_congr ha)

private theorem canonicalProjTerm_typing_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive Metalean.Checker.Value.PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj T : Expr ζ ℓ n}
    (hE : EnvWF E)
    (ht : E[Γ] ⊢ Metalean.Checker.Value.canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj : T) :
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) ∧
    (E[Γ] ⊢ maj : .ind η s ls ps hi.elim) := by
  unfold Metalean.Checker.Value.canonicalProjTerm Metalean.Checker.Value.derivedProjTerm at ht
  obtain ⟨ps₁, _, _, is₁, maj₁, _, hps, _, _, _, hmaj, _, _⟩ := Defeq.recr_inv ht
  have hps_r : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p := by
    intro p
    have hpe := (hps p).right
    have hptEq := (hE.inductiveWF η).paramType_congr p hps
    exact hptEq.conv hpe
  have hindEq : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps hi.elim :
      .sort (E.get η).block.level{ls} :=
    Defeq.indDF hps (fun i => hi.elim i)
  have hmaj_r : E[Γ] ⊢ maj : .ind η s ls ps hi.elim := by
    have hsortEq : (E.get η).block.sortType η (.inl s) ls ps₁ is₁ = .ind η s ls ps₁ is₁ := rfl
    rw [hsortEq] at hmaj
    exact Defeq.defeqDF hindEq hmaj.right
  exact ⟨hps_r, hmaj_r⟩

/-- Helper: `SubstEquiv` extends across `let`-bindings `v₁ / v₂`. -/
private theorem substEquiv_extend {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {σ₁ σ₂ : Subst ζ ℓ k n} {v₁ v₂ T : Expr ζ ℓ n}
    (hσ : SubstEquiv E Γ σ₁ σ₂) (hv : E[Γ] ⊢ v₁ ≡ v₂ : T) :
    SubstEquiv E Γ (σ₁.extend v₁) (σ₂.extend v₂) := fun i => by
  cases i using Fin.lastCases with
  | last =>
    simp only [Subst.extend_last]
    exact .inr ⟨T, hv⟩
  | cast j =>
    simp only [Subst.extend_castSucc]
    exact hσ j

variable {H : Type} (index : H → Nat)

private theorem exprDenotes_unique_defeq_gen {L : LogicalWorld H} {k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalTele L.ζ L.ps.length k n}
    {sub₁ sub₂ : Subst L.ζ L.ps.length k n}
    {φ : H → Option (Var k)} {e : H} {e₁ e₂ : Expr L.ζ L.ps.length k}
    {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    (hctx₁ : CtxEquiv L.E Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquiv L.E Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquiv L.E Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquiv L.E Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquiv L.E Γ sub₁ sub₂)
    (h1 : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₁ φ e e₁)
    (h2 : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₂ φ e e₂)
    (hty : L.E[Γ] ⊢ e₁.subst sub₁ : T) :
    L.E[Γ] ⊢ e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  induction h1 with
  | bound hlt h =>
    cases h2 with
    | bound _ h' =>
      rw [h] at h'; cases h'
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · simp only [Expr.subst] at hty ⊢; rw [← heq]; exact hty
      · exact Defeq.retype L.hE hΓ hdv hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | free h hf =>
    cases h2 with
    | free h' hf' =>
      rw [h] at h'; cases h'; rw [hf] at hf'; cases hf'
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · simp only [Expr.subst] at hty ⊢; rw [← heq]; exact hty
      · exact Defeq.retype L.hE hΓ hdv hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | sort h hu =>
    cases h2 with
    | sort h' hu' =>
      rw [h] at h'; cases h'
      rw [univDenotes_det index hu hu'] at hty ⊢
      exact hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | const h hres hco hls hden =>
    cases h2 with
    | const h' hres' hco' hls' hden' =>
      rw [h] at h'; cases h'
      rw [hres] at hres'; cases hres'
      rw [hco] at hco'; cases hco'
      rw [univs_det index hls hls'] at hden
      rw [hden] at hden'; cases hden'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | natLit h h1 =>
    cases h2 with
    | natLit h' h1' =>
      rw [h] at h'; cases h'; rw [h1] at h1'; cases h1'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | strLit h h1 =>
    cases h2 with
    | strLit h' h1' =>
      rw [h] at h'; cases h'; rw [h1] at h1'; cases h1'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | app h _ _ ihf iha =>
    cases h2 with
    | app h' hf2 ha2 =>
      rw [h] at h'; cases h'
      obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      have hfEq := ihf hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hf2 hfTy
      have haEq := iha hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ha2 haTy
      exact Defeq.retype L.hE hΓ (app_typed_congr hfEq haEq) hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @lam _ _ Ξ₁' _ _ _ _ t₁ b₁ h _ _ iht ihb =>
    cases h2 with
    | @lam _ _ _ _ _ _ _ t₂ b₂ h' ht2 hb2 =>
      rw [h] at h'; cases h'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : L.E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ htSort
      have ht₂Let : L.E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ htEq.right
      have hΓ' : L.E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv L.E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv L.E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbTy
      have hlamEq : L.E[Γ] ⊢ (Expr.lam t₁ b₁).subst sub₁ ≡ (Expr.lam t₂ b₂).subst sub₂ :
          .forallE (t₁.subst sub₁) B₀ :=
        Defeq.lamDF htEq hBSort (Defeq.snocConv htEq hBSort) hbEq (Defeq.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @pi _ _ Ξ₁' _ _ _ _ t₁ b₁ h _ _ iht ihb =>
    cases h2 with
    | @pi _ _ _ _ _ _ _ t₂ b₂ h' ht2 hb2 =>
      rw [h] at h'; cases h'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : L.E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ htSort
      have ht₂Let : L.E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ htEq.right
      have hΓ' : L.E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv L.E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv L.E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbSort
      have hpiEq : L.E[Γ] ⊢ (Expr.forallE t₁ b₁).subst sub₁ ≡ (Expr.forallE t₂ b₂).subst sub₂ :
          .sort (uD.imax uB) :=
        Defeq.forallEDF htEq hbEq (Defeq.snocConv htEq hbEq)
      exact Defeq.retype L.hE hΓ hpiEq hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @letE _ _ Ξ₁' _ _ _ _ _ t₁ v₁ b₁ h _ _ _ iht ihv ihb =>
    cases h2 with
    | @letE _ _ _ _ _ _ _ _ t₂ v₂ b₂ h' ht2 hv2 hb2 =>
      rw [h] at h'; cases h'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := Defeq.letE_inv hty hΓ
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have hvEq := ihv hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hv2 hvTy
      have hv₁Let : L.E[Γ] ⊢ v₁.subst sub₁ ≡ v₁.subst Ξ₁'.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ hvTy
      have hv₂Let : L.E[Γ] ⊢ v₂.subst sub₂ ≡ v₂.subst Ξ₂.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ hvEq.right
      have hbSub₁ : L.E[Γ] ⊢ b₁.subst (sub₁.extend (v₁.subst sub₁)) : r := by
        simpa [subst_lift_inst] using hbInst
      have hbEq := ihb hΓ hctx₁ hctx₂
        (substEquiv_extend hsub₁ hv₁Let) (substEquiv_extend hsub₂ hv₂Let)
        (substEquiv_extend hsub₁₂ hvEq) hb2 hbSub₁
      have ⟨ur, hrSort⟩ := hbEq.regular
      have hz1 : L.E[Γ] ⊢ (Expr.letE t₁ v₁ b₁).subst sub₁ ≡ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) : r :=
        Defeq.zeta htSort hvTy hrSort hbInst
      have hbInst2 : L.E[Γ] ⊢ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq.right
      have hz2 : L.E[Γ] ⊢ (Expr.letE t₂ v₂ b₂).subst sub₂ ≡ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r :=
        Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hrSort hbInst2
      have hbInstEq : L.E[Γ] ⊢ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) ≡
          (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq
      exact hTEq.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @proj ι₁ η₁ _ _ _ _ _ _ _ _ s₁ occ₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ fieldIdx₁ d₁
      h hres₁ hco₁ hdec₁ hc₁ hlt₁ hfi₁ _ _ _ hgp₁ ihs =>
    cases h2 with
    | @proj ι₂ η₂ _ _ _ _ _ _ _ _ s₂ occ₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ d₂
        h' hres₂ hco₂ hdec₂ hc₂ hlt₂ hfi₂ hs₂Den hs₂Let _ hgp₂ =>
      rw [h] at h'; cases h'
      rw [hres₁] at hres₂; cases hres₂
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      have hcEq : c₂ = c₁ := hc₁ c₂
      subst hcEq
      have hfiEq : fieldIdx₁ = fieldIdx₂ := hfi₁.trans hfi₂.symm
      subst hfiEq
      have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂
      subst hhiEq
      rw [Metalean.Checker.Value.canonicalProjTerm_subst] at hty ⊢
      rw [Metalean.Checker.Value.canonicalProjTerm_subst]
      obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv L.hE hty
      have hsEq := ihs hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hs₂Den hs₁_sub
      -- Move `hs₂Let` from `Ξ₂.toCtx` to `Γ` and from `Ξ₂.letSubst` to `sub₂`
      have hs₂Let_Γ : L.E[Γ] ⊢ s₂.subst Ξ₂.letSubst :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim :=
        ctxEquiv_toRight hctx₂ hs₂Let
      have ⟨_, hind₂Sort⟩ := hs₂Let_Γ.regular
      obtain ⟨ps₂_0, _, hps₂_0, _, _⟩ := Defeq.ind_inv hind₂Sort
      have hps₂_let : ∀ p, L.E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst :
          (L.E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        ((L.hE.inductiveWF η₁).paramType_congr p hps₂_0).conv (hps₂_0 p).right
      have hps₂_eq : ∀ p, L.E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst ≡ (ps₂ p).subst sub₂ :
          (L.E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (substEquiv_symm hsub₂) (hps₂_let p)
      have hind₂Eq : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :
          .sort (L.E.get η₁).block.level{ls₂} :=
        Defeq.indDF hps₂_eq (fun i => hi₁.elim i)
      have hs₂_sub : L.E[Γ] ⊢ s₂.subst sub₂ :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :=
        Defeq.defeqDF hind₂Eq
          (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (substEquiv_symm hsub₂) hs₂Let_Γ).right
      -- Equate `ls₁ = ls₂` and `ps₁.subst sub₁ ≡ ps₂.subst sub₂` via `Defeq.ind_inj`
      have hindTEq : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim typ :=
        Defeq.uniqTy L.hE hΓ hsEq.right hs₂_sub
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
      have hindSort₁ : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim :
          .sort (L.E.get η₁).block.level{ls₁} :=
        Defeq.indDF hps₁_sub (fun i => hi₁.elim i)
      have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
      subst hlsEq
      have hvEq : v₁ = v₂ := (hfi₁ ▸ hgp₁.1).level_unique L.hE (hfi₂ ▸ hgp₂.1)
      subst hvEq
      have hpsCongr : ∀ p, L.E[Γ] ⊢ (ps₁ p).subst sub₁ ≡ (ps₂ p).subst sub₂ :
          (L.E.get η₁).block.paramType ls₁ (fun q => (ps₁ q).subst sub₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype L.hE hΓ hpEq (hps₁_sub p)
      have hcongr := (hfi₁ ▸ hgp₁.1).congr L.hE hpsCongr hsEq
      exact Defeq.retype L.hE hΓ hcongr hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

theorem reading_coherent {H : Type} (index : H → Nat) {L : LogicalWorld H} {k n : Nat}
    {Ξ : LocalTele L.ζ L.ps.length k n} {φ : H → Option (Var k)} {e : H}
    {t u : Expr L.ζ L.ps.length k} {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Ξ.toCtx] ⊢ ok)
    (ht : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e t)
    (hu : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e u)
    (hTy : L.E[Ξ.toCtx] ⊢ t.subst Ξ.letSubst : T) :
    L.E[Ξ.toCtx] ⊢ t.subst Ξ.letSubst ≡ u.subst Ξ.letSubst : T := by
  have ctx := ctxEquiv_refl hΓ
  exact exprDenotes_unique_defeq_gen index hΓ ctx ctx
    (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl) ht hu hTy

end Leap.ModuleTheory
