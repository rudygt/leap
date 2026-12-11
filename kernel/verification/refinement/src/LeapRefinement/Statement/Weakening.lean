module

public import LeapRefinement.Statement.ReadsFacts
public import LeapRefinement.Statement.AnswerHolds
public import Metalean.Metatheory.SubjectReduction
public import Metalean.Metatheory.Injectivity
public import Metalean.Metatheory.Conversion
public import Metalean.Checker.Value.SubstCongr

/-!
# Reading coherence and environment-extension weakening (M5 proof helpers)

Proves coherence for `Leap.Statement.Reads` (any two readings of the same `Term` in a well-formed
environment and well-formed context are definitionally equal), and uses it to transport
`TypedReads`, `Declared`, `BlockOK`, `KindOK`, `PeelTeleReads`, `LocalTeleWF`,
`ReturnedDomainsMatch`, `OrientedRuleRhs`, and `RowMatchesE` along `EnvExtends`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term Signature Decl IndDecl CtorDecl QuotKind Row)

/-! ### `LocalTele` context well-formedness and prefix-mapping equations -/

theorem localTeleMap_eq_layered {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) :
    localTeleMap pre Ξ = Layered.Check.localTeleMap pre Ξ := by
  induction Ξ with
  | nil => rfl
  | snocVar _ _ ih => simp [localTeleMap, Layered.Check.localTeleMap, ih]
  | snocLet _ _ _ ih => simp [localTeleMap, Layered.Check.localTeleMap, ih]

/-- `LocalTeleWF` implies Metalean context well-formedness for `Ξ.toCtx`.
Proof idea: induction on `h`, applying `CtxWF.snoc` in `snocVar`. -/
theorem LocalTeleWF.toCtxWF {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
    {Ξ : LocalTele ζ ℓ n m} (h : LocalTeleWF E Ξ) :
    E[Ξ.toCtx] ⊢ ok := by
  induction h with
  | nil => exact Tele.Forall.nil
  | snocVar _ hd ih => exact ih.snoc ⟨_, hd⟩
  | snocLet _ _ _ ih => exact ih

/-- `localTeleMap` commutes with `LocalTele.toCtx`.
Proof idea: induction on `Ξ`. -/
theorem localTeleMap_toCtx {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) :
    (localTeleMap pre Ξ).toCtx = Ξ.toCtx.map pre := by
  rw [localTeleMap_eq_layered]
  exact Layered.Check.localTeleMap_toCtx pre Ξ

/-- `localTeleMap` commutes pointwise with `LocalTele.letSubst`.
Proof idea: induction on `Ξ` and `Fin.lastCases` on `v`, using `Expr.map_wk` and `Expr.map_subst`. -/
theorem localTeleMap_letSubst {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) (v : Var n) :
    (localTeleMap pre Ξ).letSubst v = (Ξ.letSubst v).map pre := by
  rw [localTeleMap_eq_layered]
  exact congrFun (Layered.Check.localTeleMap_letSubst pre Ξ) v

/-- `Expr.subst` with a mapped `LocalTele` equals mapping after substitution.
Proof idea: rewrite via `Expr.map_subst` and `funext (localTeleMap_letSubst pre Ξ)`. -/
theorem expr_subst_localTeleMap {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) (e : Expr ζ₀ ℓ n) :
    (e.map pre).subst (localTeleMap pre Ξ).letSubst = (e.subst Ξ.letSubst).map pre := by
  rw [Expr.map_subst, show (localTeleMap pre Ξ).letSubst = fun v => (Ξ.letSubst v).map pre from
    funext (localTeleMap_letSubst pre Ξ)]
  rfl

/-! ### Context-equivalence and substitution-equivalence helpers for `Reads.coherent` -/

/-- Entrywise convertible contexts of the same length. -/
inductive CtxEquiv {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxEquiv E .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxEquiv E Γ₁ Γ₂ → (E[Γ₁] ⊢ t₁ ≡ t₂ typ) → CtxEquiv E (Γ₁.snoc t₁) (Γ₂.snoc t₂)

/-- Pointwise equality-or-definitional-equality between two substitutions in `Γ`. -/
def SubstEquiv {ζ : Sigs} (E : Env ζ) {ℓ k n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (σ₁ σ₂ : Subst ζ ℓ k n) : Prop :=
  ∀ v : Var k, σ₁ v = σ₂ v ∨ ∃ T : Expr ζ ℓ n, E[Γ] ⊢ σ₁ v ≡ σ₂ v : T

/-- Reflexivity of `CtxEquiv` on well-formed contexts.
Proof idea: induction on `hΓ`. -/
theorem ctxEquiv_refl {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : CtxEquiv E Γ Γ := by
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hty⟩ := ht
    exact .snoc ih (.ofDefEq hty)

/-- Transport of `TypeEq` across contexts whose `Defeq` judgments translate.
Proof idea: `Relation.TransGen.trans_induction_on`. -/
theorem typeEq_map_ctx {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h12 : ∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t)
    {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (h12 d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Weakening `TypeEq` across `Ctx.snoc`.
Proof idea: `Relation.TransGen.trans_induction_on` + `Defeq.wk`. -/
theorem typeEq_wk_snoc {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc D] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (by simpa [Expr.wk, Expr.wkFrom, Expr.rename] using d.wk D)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Pointwise type equivalence of `Ctx.get` across `CtxEquiv`.
Proof idea: induction on `h` with `Fin.lastCases` and `typeEq_wk_snoc`. -/
theorem ctxEquiv_get_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxEquiv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using typeEq_wk_snoc _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using typeEq_wk_snoc _ (ih w)

/-- Mutual transport of `Defeq` and `CtxWF` in both directions across `CtxEquiv`.
Proof idea: induction on `h`; in the `snoc` step, apply `Defeq.snocConv` and `typeEq_map_ctx`. -/
theorem ctxEquiv_transport_all {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxEquiv E Γ₁ Γ₂) :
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

/-- Symmetry of `SubstEquiv`.
Proof idea: pointwise `Or.imp Eq.symm (Exists.imp fun _ => Defeq.symm)`. -/
theorem substEquiv_symm {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) :
    SubstEquiv E Γ σ₂ σ₁ := by
  intro v
  rcases h v with heq | ⟨T, hd⟩
  · exact .inl heq.symm
  · exact .inr ⟨T, hd.symm⟩

/-- Lifting `SubstEquiv` across a binder `D`.
Proof idea: `Fin.lastCases`; `.last` is `rfl`, `.cast j` weakens `h j` via `Defeq.wk`. -/
theorem substEquiv_lift {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {D : Expr ζ ℓ n} {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) :
    SubstEquiv E (Γ.snoc D) σ₁.lift σ₂.lift := by
  intro v
  cases v using Fin.lastCases with
  | last => exact .inl (by simp [Subst.lift])
  | cast w =>
    simp only [Subst.lift_castSucc]
    rcases h w with heq | ⟨T, hd⟩
    · exact .inl (congrArg Expr.wk heq)
    · exact .inr ⟨T.wk, Defeq.wk D hd⟩

/-- Extending `SubstEquiv` across a `let`-binding `v₁ ≡ v₂ : T`.
Proof idea: `Fin.lastCases`; `.last` uses `hv`, `.cast j` uses `h j`. -/
theorem substEquiv_extend {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ k n} {v₁ v₂ T : Expr ζ ℓ n}
    (hσ : SubstEquiv E Γ σ₁ σ₂) (hv : E[Γ] ⊢ v₁ ≡ v₂ : T) :
    SubstEquiv E Γ (σ₁.extend v₁) (σ₂.extend v₂) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [Subst.extend_last]
    exact .inr ⟨T, hv⟩
  | cast j =>
    simp only [Subst.extend_castSucc]
    exact hσ j

/-- Composing a lifted substitution with `Expr.inst` equals `Subst.extend`.
Proof idea: `Expr.subst_comp` + `Fin.lastCases` on variables. -/
theorem subst_lift_inst {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1))
    (σ : Subst ζ ℓ k n) (v : Expr ζ ℓ n) :
    (e.subst σ.lift).inst v = e.subst (σ.extend v) := by
  change (e.subst σ.lift).subst (Subst.id.extend v) = _
  rw [Expr.subst_subst]
  congr 1
  funext w
  cases w using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift, Subst.extend]
  | cast w =>
    have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
    simp only [Subst.comp, Subst.lift, hw, ↓reduceDIte, Expr.wk, Expr.wkFrom_subst,
      Subst.extend_castSucc]
    have hsub : (fun x : Var n => (Subst.id.extend v) (Ren.wkFrom n x)) = Subst.id := by
      funext x
      have hx : Ren.wkFrom n x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n by omega]
      rw [hx, Subst.extend_castSucc]
    rw [hsub, Expr.subst_id]
    rfl

/-- Congruence of typed application.
Proof idea: `Defeq.forallE_inv hf.regular` + `Defeq.appDF` + `Defeq.inst_congr`. -/
theorem app_typed_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢ a₁ ≡ a₂ : D) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  have ⟨_, hπTy⟩ := hf.regular
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hπTy
  exact Defeq.appDF hD hB hf ha (hB.inst_congr ha)

/-- Typing inversion for `canonicalProjTerm`: extracts parameter typings and major-premise typing.
Proof idea: unfold `canonicalProjTerm`/`derivedProjTerm`, apply `Defeq.recr_inv`,
`(hE.inductiveWF η).paramType_congr`, and `Defeq.indDF`. -/
theorem canonicalProjTerm_typing_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj T : Expr ζ ℓ n}
    (hE : EnvWF E)
    (ht : E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj : T) :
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

/-- A `.param` level tree denotes the parameter at its position. -/
theorem ulevelDenotes_param_inv {ps : List Name} {n : Name} {u : Level ps.length}
    (h : ULevel.Denotes ps (.param n) u) : ∃ i : Fin ps.length, ps[i] = n ∧ u = .param i := by
  generalize hl : ULevel.param n = l at h
  cases h with
  | param i =>
    simp only [ULevel.param.injEq] at hl
    exact ⟨i, hl.symm, rfl⟩
  | _ => cases hl

/-- A level tree denotes at most one level over duplicate-free parameters. -/
theorem ulevelDenotes_det {ps : List Name} (hnd : ps.Nodup) {l : ULevel} {u₁ u₂ : Level ps.length}
    (h₁ : ULevel.Denotes ps l u₁) (h₂ : ULevel.Denotes ps l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero => cases h₂; rfl
  | succ _ ih => cases h₂ with | succ h => rw [ih h]
  | max _ _ iha ihb => cases h₂ with | max ha hb => rw [iha ha, ihb hb]
  | imax _ _ iha ihb => cases h₂ with | imax ha hb => rw [iha ha, ihb hb]
  | param i =>
    obtain ⟨j, hj, rfl⟩ := ulevelDenotes_param_inv h₂
    have : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hj)
    rw [this]

theorem ulevelDenotes_list_det {ps : List Name} (hnd : ps.Nodup) :
    ∀ {us : List ULevel} {ls₁ ls₂ : List (Level ps.length)},
      List.Forall₂ (ULevel.Denotes ps) us ls₁ → List.Forall₂ (ULevel.Denotes ps) us ls₂ → ls₁ = ls₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by
    rw [ulevelDenotes_det hnd h₁ h₂, ulevelDenotes_list_det hnd t₁ t₂]

/-- Generalized reading coherence for `Statement.Reads` across equivalent local telescopes and
equivalent substitutions (parallels `ModuleTheory.exprDenotes_unique_defeq_gen` directly on `Term`).
Proof idea: induction on `h1` generalizing `Γ, Ξ₂, sub₁, sub₂, e₂, T`; invert `h2`:
- `bound`: `SubstEquiv` + `Defeq.retype`.
- `sort`/`const`/`natLit`/`strLit`: `ULevel.Denotes.det` / `list_det` + determinism of `ρ.head`/`litN`/`litS`.
- `app`: `Defeq.app_inv` + `app_typed_congr` + `Defeq.retype`.
- `lam`/`pi`: `Defeq.lam_inv` / `forallE_inv`, `Defeq.subst_congr_or_eq`, `substEquiv_lift`, `Defeq.lamDF`/`forallEDF`.
- `letE`: `Defeq.letE_inv`, `subst_lift_inst`, `substEquiv_extend`, `Defeq.zeta`.
- `proj`: `canonicalProjTerm_typing_inv`, `Defeq.uniqTy` + `Defeq.ind_inj`, `TelescopeProjOK.level_unique`,
  and `TelescopeProjOK.congr`. -/
theorem Reads.coherent_gen {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name}
    (hE : EnvWF E) (hnd : ps.Nodup) {k n : Nat}
    {Γ : Ctx ζ ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalTele ζ ps.length k n}
    {sub₁ sub₂ : Subst ζ ps.length k n}
    {t : Term} {e₁ e₂ : Expr ζ ps.length k} {T : Expr ζ ps.length n}
    (hΓ : E[Γ] ⊢ ok)
    (hctx₁ : CtxEquiv E Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquiv E Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquiv E Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquiv E Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquiv E Γ sub₁ sub₂)
    (h1 : Reads E ρ ps Ξ₁ t e₁)
    (h2 : Reads E ρ ps Ξ₂ t e₂)
    (hty : E[Γ] ⊢ e₁.subst sub₁ : T) :
    E[Γ] ⊢ e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  induction h1 with
  | bound hlt =>
    cases h2 with
    | bound _ =>
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · simp only [Expr.subst] at hty ⊢; rw [← heq]; exact hty
      · exact Defeq.retype hE hΓ hdv hty
  | sort hu =>
    cases h2 with
    | sort hu' =>
      rw [ulevelDenotes_det hnd hu hu'] at hty ⊢
      exact hty
  | const hls hh =>
    cases h2 with
    | const hls' hh' =>
      rw [ulevelDenotes_list_det hnd hls hls'] at hh
      rw [hh] at hh'; cases hh'
      simpa [Expr.wkClosed_subst] using hty
  | natLit hh =>
    cases h2 with
    | natLit hh' =>
      rw [hh] at hh'; cases hh'
      simpa [Expr.wkClosed_subst] using hty
  | strLit hh =>
    cases h2 with
    | strLit hh' =>
      rw [hh] at hh'; cases hh'
      simpa [Expr.wkClosed_subst] using hty
  | app _ _ ihf iha =>
    cases h2 with
    | app hf2 ha2 =>
      obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      have hfEq := ihf hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hf2 hfTy
      have haEq := iha hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ha2 haTy
      exact Defeq.retype hE hΓ (app_typed_congr hfEq haEq) hty
  | @lam _ _ Ξ₁' _ _ t₁ b₁ _ _ iht ihb =>
    cases h2 with
    | @lam _ _ _ _ _ t₂ b₂ ht2 hb2 =>
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₁ htSort
      have ht₂Let : E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₂ htEq.right
      have hΓ' : E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq ((ctxEquiv_transport_all hctx₁).2.1 ht₁Let.symm))
      have hctx₂' : CtxEquiv E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq ((ctxEquiv_transport_all hctx₂).2.1 (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbTy
      have hlamEq : E[Γ] ⊢ (Expr.lam t₁ b₁).subst sub₁ ≡ (Expr.lam t₂ b₂).subst sub₂ :
          .forallE (t₁.subst sub₁) B₀ :=
        Defeq.lamDF htEq hBSort (Defeq.snocConv htEq hBSort) hbEq (Defeq.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
  | @pi _ _ Ξ₁' _ _ t₁ b₁ _ _ iht ihb =>
    cases h2 with
    | @pi _ _ _ _ _ t₂ b₂ ht2 hb2 =>
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₁ htSort
      have ht₂Let : E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₂ htEq.right
      have hΓ' : E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq ((ctxEquiv_transport_all hctx₁).2.1 ht₁Let.symm))
      have hctx₂' : CtxEquiv E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq ((ctxEquiv_transport_all hctx₂).2.1 (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbSort
      have hpiEq : E[Γ] ⊢ (Expr.forallE t₁ b₁).subst sub₁ ≡ (Expr.forallE t₂ b₂).subst sub₂ :
          .sort (uD.imax uB) :=
        Defeq.forallEDF htEq hbEq (Defeq.snocConv htEq hbEq)
      exact Defeq.retype hE hΓ hpiEq hty
  | @letE _ _ Ξ₁' _ _ _ t₁ v₁ b₁ _ _ _ iht ihv ihb =>
    cases h2 with
    | @letE _ _ _ _ _ _ t₂ v₂ b₂ ht2 hv2 hb2 =>
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := Defeq.letE_inv hty hΓ
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have hvEq := ihv hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hv2 hvTy
      have hv₁Let : E[Γ] ⊢ v₁.subst sub₁ ≡ v₁.subst Ξ₁'.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₁ hvTy
      have hv₂Let : E[Γ] ⊢ v₂.subst sub₂ ≡ v₂.subst Ξ₂.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₂ hvEq.right
      have hbSub₁ : E[Γ] ⊢ b₁.subst (sub₁.extend (v₁.subst sub₁)) : r := by
        simpa [subst_lift_inst] using hbInst
      have hbEq := ihb hΓ hctx₁ hctx₂
        (substEquiv_extend hsub₁ hv₁Let) (substEquiv_extend hsub₂ hv₂Let)
        (substEquiv_extend hsub₁₂ hvEq) hb2 hbSub₁
      have ⟨ur, hrSort⟩ := hbEq.regular
      have hz1 : E[Γ] ⊢ (Expr.letE t₁ v₁ b₁).subst sub₁ ≡ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) : r :=
        Defeq.zeta htSort hvTy hrSort hbInst
      have hbInst2 : E[Γ] ⊢ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq.right
      have hz2 : E[Γ] ⊢ (Expr.letE t₂ v₂ b₂).subst sub₂ ≡ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r :=
        Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hrSort hbInst2
      have hbInstEq : E[Γ] ⊢ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) ≡
          (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq
      exact hTEq.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
  | @proj _ _ ι₁ η₁ _ _ _ _ s₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ d₁ hlt₁ hco₁ hdec₁ hc₁ _ _ hgp₁ ihs =>
    cases h2 with
    | @proj _ _ ι₂ η₂ _ _ _ _ s₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ d₂ hlt₂ hco₂ hdec₂ hc₂ hs₂Den hs₂Let hgp₂ =>
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      have hcEq : c₂ = c₁ := hc₁ c₂
      subst hcEq
      have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂
      subst hhiEq
      rw [Metalean.Checker.Value.canonicalProjTerm_subst] at hty ⊢
      rw [Metalean.Checker.Value.canonicalProjTerm_subst]
      obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv hE hty
      have hsEq := ihs hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hs₂Den hs₁_sub
      have hs₂Let_Γ : E[Γ] ⊢ s₂.subst Ξ₂.letSubst :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim :=
        (ctxEquiv_transport_all hctx₂).1 hs₂Let
      have ⟨_, hind₂Sort⟩ := hs₂Let_Γ.regular
      obtain ⟨ps₂_0, _, hps₂_0, _, _⟩ := Defeq.ind_inv hind₂Sort
      have hps₂_let : ∀ p, E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst :
          (E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        ((hE.inductiveWF η₁).paramType_congr p hps₂_0).conv (hps₂_0 p).right
      have hps₂_eq : ∀ p, E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst ≡ (ps₂ p).subst sub₂ :
          (E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ (substEquiv_symm hsub₂) (hps₂_let p)
      have hind₂Eq : E[Γ] ⊢ .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :
          .sort (E.get η₁).block.level{ls₂} :=
        Defeq.indDF hps₂_eq (fun i => hi₁.elim i)
      have hs₂_sub : E[Γ] ⊢ s₂.subst sub₂ :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :=
        Defeq.defeqDF hind₂Eq
          (Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ (substEquiv_symm hsub₂) hs₂Let_Γ).right
      have hindTEq : E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim typ :=
        Defeq.uniqTy hE hΓ hsEq.right hs₂_sub
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq hE hΓ
      have hindSort₁ : E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim :
          .sort (E.get η₁).block.level{ls₁} :=
        Defeq.indDF hps₁_sub (fun i => hi₁.elim i)
      have hindDefEq' := Defeq.retype hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj hE hΓ hindDefEq'
      subst hlsEq
      have hvEq : v₁ = v₂ := hgp₁.1.level_unique hE hgp₂.1
      subst hvEq
      have hpsCongr : ∀ p, E[Γ] ⊢ (ps₁ p).subst sub₁ ≡ (ps₂ p).subst sub₂ :
          (E.get η₁).block.paramType ls₁ (fun q => (ps₁ q).subst sub₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype hE hΓ hpEq (hps₁_sub p)
      have hcongr := hgp₁.1.congr hE hpsCongr hsEq
      exact Defeq.retype hE hΓ hcongr hty

/-- Reading coherence for `Statement.Reads`: any two readings of `t` under the same well-formed
context are definitionally equal at any type of the first reading.
Proof idea: instantiate `Reads.coherent_gen` with `ctxEquiv_refl hΓ` and reflexivity of `SubstEquiv`. -/
theorem Reads.coherent {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name}
    (hE : EnvWF E) (hnd : ps.Nodup) {k n : Nat}
    {Ξ : LocalTele ζ ps.length k n} {t : Term}
    {e₁ e₂ : Expr ζ ps.length k} {T : Expr ζ ps.length n}
    (hΓ : E[Ξ.toCtx] ⊢ ok)
    (h1 : Reads E ρ ps Ξ t e₁) (h2 : Reads E ρ ps Ξ t e₂)
    (hty : E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) :
    E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T := by
  have ctx := ctxEquiv_refl hΓ
  exact Reads.coherent_gen hE hnd hΓ ctx ctx (fun _ => .inl rfl) (fun _ => .inl rfl)
    (fun _ => .inl rfl) h1 h2 hty

/-! ### Weakening of `TypedReads`, `Realizes` clauses, and `AnswerHolds` helpers -/

/-- Weakening of `TypedReads` along an `Env.Prefix` extending `ρ₀` to `ρ₁`, given well-formedness
of the target environment and mapped context.
Proof idea:
1. `Reads.map hext hnd h.1`.
2. `HasType.map ext h.2.1`, rewritten with `localTeleMap_toCtx` and `expr_subst_localTeleMap`.
3. Coherence in `E₁` directly via `Reads.coherent hwf hnd hΓ`. -/
theorem TypedReads.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    {ext : Env.Prefix E₀ E₁} (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ : LocalTele ζ₀ ps.length n m}
    (hΓ : E₁[(localTeleMap ext.sigs Ξ).toCtx] ⊢ ok)
    {t : Term} {r : Expr ζ₀ ps.length n} {T : Expr ζ₀ ps.length m}
    (h : TypedReads E₀ ρ₀ ps Ξ t r T) :
    TypedReads E₁ ρ₁ ps (localTeleMap ext.sigs Ξ) t (r.map ext.sigs) (T.map ext.sigs) := by
  obtain ⟨hr, ht, -⟩ := h
  have hr' := Reads.map hext hnd hr
  have ht' : E₁[(localTeleMap ext.sigs Ξ).toCtx] ⊢
      (r.map ext.sigs).subst (localTeleMap ext.sigs Ξ).letSubst : T.map ext.sigs := by
    rw [localTeleMap_toCtx, expr_subst_localTeleMap]
    exact Defeq.map ext ht
  exact ⟨hr', ht', fun r' h2 => Reads.coherent hwf hnd hΓ hr' h2 ht'⟩

/-- Specialization of `TypedReads.map` at the empty telescope `.nil` (context WF is `.nil`).
Proof idea: `TypedReads.map hext hwf hnd .nil h`. -/
theorem TypedReads.map_nil {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    {ext : Env.Prefix E₀ E₁} (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup)
    {t : Term} {r T : Expr ζ₀ ps.length 0}
    (h : TypedReads E₀ ρ₀ ps .nil t r T) :
    TypedReads E₁ ρ₁ ps .nil t (r.map ext.sigs) (T.map ext.sigs) := by
  exact TypedReads.map hext hwf hnd (Ξ := .nil) Tele.Forall.nil h

theorem roles_head_eq_toModel {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat}
    (n : Name) (us : List (Level ℓ)) :
    ρ.head n us = ρ.toModel.head n us := by
  have hden : ∀ rc, ρ.denote rc us = ρ.toModel.denote rc us := fun rc => by cases rc <;> rfl
  simp only [Roles.head, Model.Roles.head, Option.bind_eq_bind]
  change (ρ.coord n >>= fun rc => ρ.denote rc us) =
    (ρ.coord n >>= fun rc => ρ.toModel.denote rc us)
  cases ρ.coord n <;> simp [hden]

theorem EnvExtends.toModel {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) :
    ∃ ext : Env.Prefix E₀ E₁, Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext := by
  obtain ⟨ext, hs, hc, hd⟩ := hext
  exact ⟨ext, ⟨hs, hc, hd⟩⟩

/-- `Declared` is preserved under `EnvExtends` into a well-formed target environment.
Proof idea: transport `TypedReads` via `TypedReads.map_nil`, `ρ.head` via `Model.Roles.head_map`
and `roles_head_eq_model`, and typing/conversion judgments via `HasType.map` / `Defeq.map`. -/
theorem Declared.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) (hwf : EnvWF E₁)
    {s : Signature} {val : Option (Term × Bool)} {isThm : Bool}
    (h : Declared E₀ ρ₀ s val isThm) :
    Declared E₁ ρ₁ s val isThm := by
  obtain ⟨ext, hext'⟩ := hext.toModel
  obtain ⟨hnd, A, hh, u, hty, hthm, hhead, htyp, hval⟩ := h
  refine ⟨hnd, A.map ext.sigs, hh.map ext.sigs, u, ?_, hthm, ?_, ?_, ?_⟩
  · convert TypedReads.map_nil hext' hwf hnd hty using 1
    simp [Expr.map]
  · rw [roles_head_eq_toModel] at hhead ⊢
    exact Model.Roles.head_map hext' hhead
  · simpa using Defeq.map ext htyp
  · intro v unf hv
    obtain ⟨w, hw, hdq⟩ := hval v unf hv
    exact ⟨w.map ext.sigs, TypedReads.map_nil hext' hwf hnd hw,
      fun hu => by simpa using Defeq.map ext (hdq hu)⟩

/-- `BlockOK` is preserved under `EnvExtends`.
Proof idea: map `η` along `ext.sigs`, transport `indDecor` and every `ρ₀.coord` equation via
`hext`. -/
theorem BlockOK.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) {np : Nat} {types : List IndDecl}
    (h : BlockOK E₀ ρ₀ np types) :
    BlockOK E₁ ρ₁ np types := by
  obtain ⟨ext, -, hcoord, hdec⟩ := hext
  obtain ⟨ι, η, hs, hnp, ⟨d, hd⟩, htypes, hnested⟩ := h
  refine ⟨ι, η.map ext.sigs, hs, hnp, ⟨d.map ext, hdec η d hd⟩, fun i => ?_,
    fun t₀ ht₀ a => hcoord _ _ (hnested t₀ ht₀ a)⟩
  obtain ⟨h1, h2, h3, hc, hctors⟩ := htypes i
  exact ⟨hcoord _ _ h1, h2, hcoord _ _ h3, hc, fun j => ⟨hcoord _ _ (hctors j).1, (hctors j).2⟩⟩

/-- `KindOK` is preserved under `EnvExtends`.
Proof idea: cases on `d`; map each `Head` along `ext.sigs`, using `BlockOK.map` on `.inductive`. -/
theorem KindOK.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) {d : Decl} (h : KindOK E₀ ρ₀ d) :
    KindOK E₁ ρ₁ d := by
  obtain ⟨ext, hs, hcoord, hdec⟩ := hext
  cases d with
  | «axiom» s u => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | definition s v hs' sf => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | «theorem» s v => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | «opaque» s v u => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | quotient s k =>
    obtain ⟨η, hη⟩ := h
    refine ⟨η.map ext.sigs, ?_⟩
    have := hcoord _ _ hη
    cases k <;> exact this
  | «inductive» np types => exact BlockOK.map ⟨ext, hs, hcoord, hdec⟩ h
  | mutualDefs defs sf => trivial

/-- The seed environment `punitEnv` with empty role map realizes the empty declaration list `[]`.
Proof idea: witness `ρ := ⟨Env.Prefix.refl, fun _ => none, fun _ => none, ..., ...⟩`; all
universal clauses over `[]` are vacuous, `count : 1 = 1 + 0`, and `axioms` is vacuous because
`punitSigs` has no `.const .axiom` head. -/
theorem realizes_seed :
    ∃ ρ : Roles punitEnv, Realizes punitEnv ρ ([] : List Decl) := by
  let ρ₀ : Roles punitEnv := {
    seed := Env.Prefix.refl
    coord := fun _ => none
    indDecor := fun _ => none
    coordInj := fun _ _ _ h => by cases h
    seedPriv := fun _ _ h => by cases h }
  refine ⟨ρ₀, ?_⟩
  exact {
    declared := fun _ h => by cases h
    kinds := fun _ h => by cases h
    count := rfl
    position := fun _ h => by cases h
    named := fun _ _ h => by cases h
    axioms := fun η => by cases η with | there η => cases η
    outside := fun _ h => by cases h }

/-- Proof idea: induction on `h`, using `Reads.map`. -/
theorem PeelTeleReads.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {bs : List (Term ⊕ (Term × Term))} {Ξ : LocalTele ζ₀ ps.length n m}
    (h : PeelTeleReads E₀ ρ₀ ps bs Ξ) :
    PeelTeleReads E₁ ρ₁ ps bs (localTeleMap ext.sigs Ξ) := by
  induction h with
  | nil => exact .nil
  | snocVar _ hd ih => exact .snocVar ih (Reads.map hext hnd hd)
  | snocLet _ hty hv ih => exact .snocLet ih (Reads.map hext hnd hty) (Reads.map hext hnd hv)

/-- Proof idea: induction on `h`, using `HasType.map`, `localTeleMap_toCtx`, and
`expr_subst_localTeleMap`. -/
theorem LocalTeleWF.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : Env.Prefix E₀ E₁)
    {ℓ n m : Nat} {Ξ : LocalTele ζ₀ ℓ n m} (h : LocalTeleWF E₀ Ξ) :
    LocalTeleWF E₁ (localTeleMap ext.sigs Ξ) := by
  induction h with
  | nil => exact .nil
  | @snocVar n m Ξ d u _ hd ih =>
    refine .snocVar (u := u) ih ?_
    rw [localTeleMap_toCtx, expr_subst_localTeleMap]
    simpa using Defeq.map ext hd
  | @snocLet n m Ξ ty v u _ hty hv ih =>
    refine .snocLet (u := u) ih ?_ ?_
    · rw [localTeleMap_toCtx, expr_subst_localTeleMap]
      simpa using Defeq.map ext hty
    · rw [localTeleMap_toCtx, expr_subst_localTeleMap, expr_subst_localTeleMap]
      exact Defeq.map ext hv

/-- Weakening of `ReturnedDomainsMatch` along an environment prefix into a well-formed target
environment, given well-formedness of `Ξ` (providing `CtxWF` at every prefix telescope for
`TypedReads.map`).
Proof idea: induction on `h`, inverting `hΞ` at each step, using `LocalTeleWF.map`,
`LocalTeleWF.toCtxWF`, `TypedReads.map`, and `Defeq.map`. -/
theorem ReturnedDomainsMatch.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ : LocalTele ζ₀ ps.length n m} (hΞ : LocalTeleWF E₀ Ξ) {doms : List Term}
    (h : ReturnedDomainsMatch E₀ ρ₀ ps Ξ doms) :
    ReturnedDomainsMatch E₁ ρ₁ ps (localTeleMap ext.sigs Ξ) doms := by
  induction h with
  | nil => exact .nil
  | @snocVar n m Ξ d doms dom D u _ htr hdq ih =>
    cases hΞ with
    | snocVar hΞ' _ =>
      have hΓ := LocalTeleWF.toCtxWF (LocalTeleWF.map ext hΞ')
      refine .snocVar (u := u) (D := D.map ext.sigs) (ih hΞ') ?_ ?_
      · convert TypedReads.map hext hwf hnd hΓ htr using 1
        simp [Expr.map]
      · rw [localTeleMap_toCtx, expr_subst_localTeleMap, expr_subst_localTeleMap]
        simpa using Defeq.map ext hdq
  | @snocLet n m Ξ ty v doms dom D u _ htr hdq ih =>
    cases hΞ with
    | snocLet hΞ' _ _ =>
      have hΓ := LocalTeleWF.toCtxWF (LocalTeleWF.map ext hΞ')
      refine .snocLet (u := u) (D := D.map ext.sigs) (ih hΞ') ?_ ?_
      · convert TypedReads.map hext hwf hnd hΓ htr using 1
        simp [Expr.map]
      · rw [localTeleMap_toCtx, expr_subst_localTeleMap, expr_subst_localTeleMap]
        simpa using Defeq.map ext hdq

/-- Proof idea: transport `ρ₀.coord recName` along `hext.coord_mono`; `publicIhCoreIdx` and
`ctorPerm` are preserved by `IndBlockDecor.map`. -/
theorem OrientedRuleRhs.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {decor : IndBlockDecor E₀ η}
    {psRec : List Name} {idx : ι.SortIdx} {c : Fin (ι.allNctors idx)} {rhs : Term}
    (h : OrientedRuleRhs ρ₀ η decor psRec idx c rhs) :
    OrientedRuleRhs ρ₁ (η.map ext.sigs) (decor.map ext) psRec idx c rhs := by
  simp only [OrientedRuleRhs, Model.OrientedRuleRhs] at h ⊢
  obtain ⟨outerDoms, body, hpeel, hrest⟩ := h
  refine ⟨outerDoms, body, hpeel, ?_⟩
  generalize Model.Term.appSpine body = p at hrest ⊢
  obtain ⟨hd, args⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := hrest
  refine ⟨h1, h2, h3, fun q => ?_⟩
  obtain ⟨ihNode, ihDoms, ihBody, recName, ha, hp, hc, hrest⟩ := h4 q
  exact ⟨ihNode, ihDoms, ihBody, recName, ha, hp, hext.coord_mono _ _ hc, hrest⟩

/-- Weakening of `RowMatchesE` along an environment prefix into a well-formed target environment.
Proof idea: case split on `row.kind`, applying `TypedReads.map_nil`, `HasType.map`, `Defeq.map`,
`OrientedRuleRhs.map`, and `recrHeadSpecWithPerm_map` / `publicRuleRedexPiType_map_env` /
`publicRuleSaturatedRedex_map_env`. -/
theorem RowMatchesE.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {row : Row} {rc : RoleCoord (ζ := ζ₀)}
    (h : RowMatchesE E₀ ρ₀ row rc) :
    RowMatchesE E₁ ρ₁ row (rc.map ext.sigs) := by
  obtain ⟨hu, hp, hnd, A, hh, u, hty, hhead, htyp, hkind⟩ := h
  refine ⟨hu, hp, hnd, A.map ext.sigs, hh.map ext.sigs, u, ?_, ?_, ?_, ?_⟩
  · convert TypedReads.map_nil hext hwf hnd hty using 1
    simp [Expr.map]
  · rw [roles_head_eq_toModel] at hhead ⊢
    exact Model.Roles.head_map hext hhead
  · simpa using Defeq.map ext htyp
  · revert hkind
    generalize row.kind = k
    intro hkind
    cases k with
    | «axiom» => obtain ⟨η, rfl⟩ := hkind; exact ⟨η.map _, rfl⟩
    | definition val hints =>
      obtain ⟨η, v, rfl, hv, hdq⟩ := hkind
      exact ⟨η.map _, v.map ext.sigs, rfl, TypedReads.map_nil hext hwf hnd hv,
        by simpa using Defeq.map ext hdq⟩
    | «opaque» => obtain ⟨η, rfl⟩ := hkind; exact ⟨η.map _, rfl⟩
    | former np ni ctors rec refl nst all res idx =>
      obtain ⟨ι, η, s, rfl, h1, h2, h3, h4, hc, hctors, ha, hall⟩ := hkind
      exact ⟨ι, η.map _, s, rfl, h1, h2, h3, h4, hc, fun c => hext.coord_mono _ _ (hctors c), ha,
        fun s' => hext.coord_mono _ _ (hall s')⟩
    | ctor ind np nf =>
      obtain ⟨ι, η, s, c, rfl, hind, h1, h2, h3⟩ := hkind
      exact ⟨ι, η.map _, s, c, rfl, hext.coord_mono _ _ hind, h1, h2, h3⟩
    | recursor np ni nMot nMin rules kf ind =>
      obtain ⟨ι, η, idx, decor, hps, rfl, hdec, h1, h2, h3, h4, hA, hr, hrules⟩ := hkind
      have hblk : (E₁.get (η.map ext.sigs)).block = (E₀.get η).block.map ext.sigs := by
        rw [Env.get_map ext]; cases E₀.get η; rfl
      refine ⟨ι, η.map ext.sigs, idx, decor.map ext, hps, rfl, hext.indDecor_mono η decor hdec,
        h1, h2, h3, h4, ?_, hr, fun c => ?_⟩
      · have hA' := Defeq.map ext hA
        rw [← Layered.Check.recrHeadSpecWithPerm_map ext, HeadSpec.type_map]
        exact hA'
      · obtain ⟨hnf, hctor, hor, rhsExpr, hrhs, hred⟩ := hrules c
        refine ⟨hnf, ?_, OrientedRuleRhs.map hext hor, rhsExpr.map ext.sigs, ?_, ?_⟩
        · cases idx with
          | inl s => exact hext.coord_mono _ _ hctor
          | inr a =>
            have hco' := hext.coord_mono _ _ hctor
            have key : ∀ B₁ : Inductive ζ₁ ι, (E₀.get η).block.map ext.sigs = B₁ →
                ρ₁.coord rules[c].ctor = some (.ctor (B₁.auxSorts a).head (B₁.auxSorts a).sort
                  (((Fin.cast hr c).cast rfl).cast (B₁.auxSorts a).nctors_eq.symm)) := by
              rintro B₁ rfl
              exact hco'
            exact key _ hblk.symm
        · have h := TypedReads.map_nil hext hwf hnd hrhs
          rw [Layered.Check.publicRuleRedexPiType_map_env ext] at h
          exact h
        · have hb' := Defeq.map ext hred
          rw [Layered.Check.publicRuleRedexCtx_map_env ext, Layered.Check.publicRuleRedexRet_map_env ext,
            Layered.Check.publicRuleSaturatedRedex_map_env ext, Expr.map_apps, Expr.map_wkClosed] at hb'
          exact hb'
    | quotient qk fam eqName =>
      obtain ⟨η, rfl⟩ := hkind
      exact ⟨η.map ext.sigs, by cases qk <;> rfl⟩

end Leap.Statement
