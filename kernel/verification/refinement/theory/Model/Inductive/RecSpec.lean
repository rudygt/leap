module

public import Model.Inductive.PrimaryExchange
public import SessionTheory.Inductive.TeleAt

/-!
# Public recursor head well-formedness, iota soundness, and auxiliary former equivalence

For any well-formed inductive block `η` (with arbitrary `ι.nnested`) whose constructors all satisfy
`RowFieldExchange E η d t c`:
- `publicCaseTele_wf`, `publicCaseType_isType`, `publicMinor_adapt_typed` (unified for primary and
  auxiliary constructors),
- `publicRecrTele_wf`, `recrHeadSpecWithPerm_wf`, `recrHeadSpecWithPerm_term_hasType`,
  `recrHeadSpecWithPerm_type_isType`,
- `publicRuleRedexCtx_wf`, `publicRuleSaturatedRedex_typed`,
- `publicRule_iota_sound_primary`, `publicRule_iota_sound_aux`, and `publicRule_beta_iota`
  (reducing `publicRuleSaturatedRedex` directly to `(minorVar.apps pubFieldVars).apps coreIhs`),
- `extAuxTerm_apps_defeq_indHead` (for `blockOf`, converting `extAuxTerm` applied to parameters
  to the container's `indHeadSpec` applied to `auxParams`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory
open Leap.EndStatement (IndBlockDecor publicCaseTele publicCaseType publicPrimaryCaseBinders
  publicAuxCaseBinders publicRecrTele recrHeadSpecWithPerm allIhType publicIhCoreIdx publicIhOrder
  publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex)
open Leap.SessionTheory (RowFieldExchange posFields CtxEquiv)

/-! ### 1. General telescope application and substitution helpers -/

section Helpers

variable {ζ : Sigs} {ℓ : Nat}

private theorem ctx_instL_castEnd {ℓ' a b₁ b₂ : Nat} (h : b₁ = b₂) (Δ : Ctx ζ ℓ a b₁)
    (ls : Param ℓ → Level ℓ') : (Δ.castEnd h){ls} = (Δ{ls}).castEnd h := by
  subst h; rfl

private theorem ctx_pi_append {a b c : Nat} (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (ret : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).pi ret = Δ₁.pi (Δ₂.pi ret) := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂' A ih => exact ih (.forallE A ret)

private theorem tele_append_castEnd {a b c₁ c₂ : Nat} (h : c₁ = c₂)
    (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c₁) :
    Δ₁ ++ Δ₂.castEnd h = (Δ₁ ++ Δ₂).castEnd h := by
  subst h; rfl

private theorem ctxWF_prefix_of_append {E : Env ζ} {a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} (h : E[Γ ++ Δ] ⊢ ok) : E[Γ] ⊢ ok := by
  induction Δ with
  | nil => exact h
  | snoc Δ' A ih =>
    cases h with
    | snoc h' _ => exact ih h'

private theorem teleWF_of_ctxWF_append {E : Env ζ} {a k : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + k)} (h : E[Γ ++ Δ] ⊢ ok) :
    TeleWF E (fun _ => True) Γ Δ := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc m Δ' A ih =>
    cases h with
    | snoc h' hA =>
      obtain ⟨u, hA⟩ := hA
      exact .snoc (ih h') ⟨u, trivial, hA⟩

private theorem ctx_lam_append {a b c : Nat} (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (body : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).lam body = Δ₁.lam (Δ₂.lam body) := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂' A ih => exact ih (.lam A body)

private theorem ctx_lam_subst {a b k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (body : Expr ζ ℓ (a + k))
    (σ : Subst ζ ℓ a b) :
    (Δ.lam body).subst σ = (Ctx.substN σ k Δ).lam (body.subst (σ.liftN k)) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    simp [Ctx.lam, Tele.foldr, Expr.subst, Ctx.substN, Subst.liftN, ih (.lam A body)]

private theorem ctx_lam_subst₂ {a b k₁ k₂ : Nat} (Δ : Ctx ζ ℓ a (a + k₁ + k₂))
    (body : Expr ζ ℓ (a + k₁ + k₂)) (σ : Subst ζ ℓ a b) :
    (Δ.lam body).subst σ = (Ctx.substN₂ σ k₁ k₂ Δ).lam (body.subst ((σ.liftN k₁).liftN k₂)) := by
  rcases hsp : Tele.split (Nat.le_add_right a k₁) k₂ Δ with ⟨Δ₁, Δ₂⟩
  have hEq : Δ₁ ++ Δ₂ = Δ := by rw [← Tele.append_split (Nat.le_add_right a k₁) Δ, hsp]; rfl
  rw [← hEq, ctx_lam_append, ctx_lam_subst, ctx_lam_subst, Ctx.substN₂_append, ctx_lam_append]

private theorem ctx_lam_subst₃ {a b k₁ k₂ k₃ : Nat} (Δ : Ctx ζ ℓ a (a + k₁ + k₂ + k₃))
    (body : Expr ζ ℓ (a + k₁ + k₂ + k₃)) (σ : Subst ζ ℓ a b) :
    (Δ.lam body).subst σ = (Ctx.substN₃ σ k₁ k₂ k₃ Δ).lam (body.subst (((σ.liftN k₁).liftN k₂).liftN k₃)) := by
  rcases hsp : Tele.split ((Nat.le_add_right a k₁).trans (Nat.le_add_right _ k₂)) k₃ Δ with ⟨Δ₁₂, Δ₃⟩
  have hEq : Δ₁₂ ++ Δ₃ = Δ := by
    rw [← Tele.append_split ((Nat.le_add_right a k₁).trans (Nat.le_add_right _ k₂)) Δ, hsp]; rfl
  rw [← hEq, ctx_lam_append, ctx_lam_subst₂, ctx_lam_subst, Ctx.substN₃_append, ctx_lam_append]

private theorem substWF_liftN_append {E : Env ζ} {a b k : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ] ⊢ σ ⊣ Γ₀) (hwf : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok) :
    E[Γ ++ Ctx.substN σ k Δ] ⊢ σ.liftN k ⊣ (Γ₀ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc m' Δ' A ih =>
    cases hwf with
    | snoc hwf' hA =>
      have hprev := ih hwf'
      intro v; cases v using Fin.lastCases with
      | last =>
        change E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift (Fin.last (a + m')) :
          (((Γ₀ ++ Δ').snoc A).get (Fin.last (a + m'))).subst (σ.liftN m').lift
        rw [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
        have hwfNext : E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢ ok := hwf'.snoc hA
        have hv := hwfNext.var (Fin.last (b + m'))
        simpa [Ctx.get_last, Ctx.substN, Tele.append_snoc] using hv
      | cast w =>
        change E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift w.castSucc :
          (((Γ₀ ++ Δ').snoc A).get w.castSucc).subst (σ.liftN m').lift
        rw [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
        exact (hprev w).wk _

/-- Open-context iterated application of a term of type `Δ.pi ret` to a tuple `xs : Fin k → Expr`. -/
theorem pi_apps_typed_open {E : Env ζ} {n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {Δ : Ctx ζ ℓ n (n + k)} {ret : Expr ζ ℓ (n + k)} {f : Expr ζ ℓ n}
    {xs : Fin k → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hf : E[Γ] ⊢ f : Δ.pi ret)
    (hxs : ∀ j : Fin k, E[Γ] ⊢ xs j :
      (Ctx.entry Δ (p := n + j.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)).subst
        (Fin.append Subst.id fun prev : Fin j.val => xs (prev.castLE j.isLt.le))) :
    E[Γ] ⊢ f.apps xs : ret.subst (Fin.append Subst.id xs) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hsub : (Fin.append (Subst.id (ζ := ζ) (ℓ := ℓ) (n := n)) xs) = Subst.id := by
      funext v; cases v using Fin.addCases with
      | left w => simp [Subst.id]
      | right z => exact Fin.elim0 z
    simpa [Ctx.pi, Tele.foldr, Expr.apps_zero, hsub, Expr.subst_id] using hf
  | snoc m Δ₀ A ih =>
    have hxs' : ∀ j : Fin m, E[Γ] ⊢ xs j.castSucc :
        (Ctx.entry Δ₀ (p := n + j.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin j.val => xs (prev.castLE j.isLt.le).castSucc) := by
      intro j
      have hj := hxs j.castSucc
      have hent : Ctx.entry (Δ₀.snoc A) (p := n + j.val) (Nat.le_add_right _ _) (by have := j.isLt; omega) =
          Ctx.entry Δ₀ (p := n + j.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _) := by
        simp [Ctx.entry, show j.val ≠ m by have := j.isLt; omega]
      rw [hent] at hj
      exact hj
    have hfn := ih (ret := .forallE A ret) (xs := fun j : Fin m => xs j.castSucc) hf hxs'
    have hlast := hxs (Fin.last m)
    have hentLast : Ctx.entry (Δ₀.snoc A) (p := n + m) (Nat.le_add_right _ _) (by omega) = A := by
      simp [Ctx.entry]
    rw [hentLast] at hlast
    have hlast' : E[Γ] ⊢ xs (Fin.last m) : A.subst (Fin.append Subst.id fun j : Fin m => xs j.castSucc) := by
      convert hlast using 2
      · rfl
      · congr 1
    have hfnTy : E[Γ] ⊢ f.apps (fun j : Fin m => xs j.castSucc) :
        .forallE (A.subst (Fin.append Subst.id fun j : Fin m => xs j.castSucc))
          (ret.subst (Subst.lift (Fin.append Subst.id fun j : Fin m => xs j.castSucc))) := hfn
    obtain ⟨_, hretSort⟩ := hfnTy.regular
    obtain ⟨⟨_, hAty⟩, ⟨_, hRetTy⟩⟩ := Defeq.forallE_inv hretSort
    have hinst : E[Γ] ⊢ (ret.subst (Subst.lift (Fin.append Subst.id fun j : Fin m => xs j.castSucc))).inst (xs (Fin.last m)) :
        .sort _ := hRetTy.substitution fun v => by
      cases v using Fin.lastCases with
      | last => simpa [Subst.extend_last, Ctx.get_last, Expr.wk_subst_extend, Expr.subst_id] using hlast'
      | cast w =>
        rw [Subst.extend_castSucc, Ctx.get_castSucc, Expr.wk_subst_extend, Expr.subst_id]
        exact hΓ.var w
    have happ := Defeq.appDF hAty hRetTy hfnTy hlast' hinst
    rw [Expr.apps_last]
    have hsubEq : (ret.subst (Subst.lift (Fin.append Subst.id fun j : Fin m => xs j.castSucc))).inst (xs (Fin.last m)) =
        ret.subst (Fin.append Subst.id xs) := by
      rw [Expr.inst_subst_lift]
      congr 1; funext v
      cases v using Fin.lastCases with
      | last =>
        rw [Subst.extend_last]
        have hfl : (Fin.last (n + m) : Fin (n + (m + 1))) = Fin.natAdd n (Fin.last m) := Fin.ext (by simp)
        rw [hfl, Fin.append_right]
      | cast w =>
        rw [Subst.extend_castSucc]
        cases w using Fin.addCases with
        | left p =>
          have h1 : (Fin.castAdd m p).castSucc = Fin.castAdd (m + 1) p := Fin.ext rfl
          rw [h1, Fin.append_left, Fin.append_left]
        | right j =>
          have h1 : (Fin.natAdd n j).castSucc = Fin.natAdd n j.castSucc := Fin.ext (by simp)
          rw [h1, Fin.append_right, Fin.append_right]
    rwa [hsubEq] at happ

/-- Lift `SubstWFR` across `Ctx.substN` on both sides with a common base substitution `σ`. -/
private theorem substWF_base_liftN {E : Env ζ} {a b k : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b}
    {Δ₁ Δ₂ : Ctx ζ ℓ a (a + k)} {τ : Subst ζ ℓ (a + k) (a + k)}
    {σ : Subst ζ ℓ a b}
    (hτ : E[Γ₀ ++ Δ₂] ⊢ τ ⊣ (Γ₀ ++ Δ₁))
    (hτBase : ∀ v : Var (a + k), v.val < a → τ v = .var v)
    (hσ : E[Γ] ⊢ σ ⊣ Γ₀)
    (hΔ₂wf : E[Γ ++ Ctx.substN σ k Δ₂] ⊢ ok) :
    E[Γ ++ Ctx.substN σ k Δ₂] ⊢
      (fun v : Var (b + k) =>
        if hv : v.val < b then .var ⟨v.val, by omega⟩
        else (τ ⟨a + (v.val - b), by have := v.isLt; omega⟩).subst (σ.liftN k)) ⊣
      (Γ ++ Ctx.substN σ k Δ₁) := by
  let τ' : Subst ζ ℓ (b + k) (b + k) := fun v =>
    if hv : v.val < b then .var ⟨v.val, by omega⟩
    else (τ ⟨a + (v.val - b), by have := v.isLt; omega⟩).subst (σ.liftN k)
  have hσLift : E[Γ ++ Ctx.substN σ k Δ₂] ⊢ σ.liftN k ⊣ (Γ₀ ++ Δ₂) :=
    substWF_liftN_append hσ hΔ₂wf
  intro v
  by_cases hv : v.val < b
  · simp only [hv, ↓reduceDIte]
    have hvar := hΔ₂wf.var ⟨v.val, by omega⟩
    have hget1 : (Γ ++ Ctx.substN σ k Δ₂).get ⟨v.val, by omega⟩ =
        (Γ.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right b k)) := by
      rw [Ctx.get_eq_entry_rename _ ⟨v.val, by omega⟩ v.val (by omega) rfl,
        Ctx.entry_append_left _ _ (Nat.zero_le _) hv,
        Ctx.get_eq_entry_rename _ ⟨v.val, hv⟩ v.val hv rfl, Expr.rename_rename]
      congr 1
    have hget2 : (Γ ++ Ctx.substN σ k Δ₁).get v =
        (Γ.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right b k)) := by
      rw [Ctx.get_eq_entry_rename _ v v.val (by omega) rfl,
        Ctx.entry_append_left _ _ (Nat.zero_le _) hv,
        Ctx.get_eq_entry_rename _ ⟨v.val, hv⟩ v.val hv rfl, Expr.rename_rename]
      congr 1
    rw [hget1] at hvar
    rw [hget2, Expr.rename_subst]
    have hpre : Subst.precomp τ' (Fin.castLE (Nat.le_add_right b k)) =
        fun u => Expr.var (Fin.castLE (Nat.le_add_right b k) u) := by
      funext u; simp only [Subst.precomp, τ', Fin.val_castLE, u.isLt, ↓reduceDIte]; rfl
    rw [hpre, Expr.subst_vars]
    exact hvar
  · simp only [hv, ↓reduceDIte]
    have hidx : v.val - b < k := by have := v.isLt; omega
    have hv' := (hτ ⟨a + (v.val - b), by omega⟩).substitution hσLift
    have hget1 : (Γ₀ ++ Δ₁).get ⟨a + (v.val - b), by omega⟩ =
        (Ctx.entry Δ₁ (p := a + (v.val - b)) (Nat.le_add_right _ _) (by omega)).rename
          (Fin.castLE (Nat.add_le_add_left hidx.le a)) := by
      rw [Ctx.get_eq_entry_rename _ _ (a + (v.val - b)) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega)]
    have hget2 : (Γ ++ Ctx.substN σ k Δ₁).get v =
        ((Ctx.entry Δ₁ (p := a + (v.val - b)) (Nat.le_add_right _ _) (by omega)).subst
          (σ.liftN (v.val - b))).rename (Fin.castLE (Nat.add_le_add_left hidx.le b)) := by
      rw [Ctx.get_eq_entry_rename _ v (b + (v.val - b)) (by omega) (by omega),
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega),
        Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := by omega)]
    rw [hget1, Expr.rename_subst, Expr.subst_subst] at hv'
    rw [hget2, Expr.rename_subst, Expr.subst_subst]
    convert hv' using 2
    funext w
    by_cases hw : w.val < a
    · simp only [Subst.comp, Subst.precomp]
      have hw1 : w = Fin.castAdd (v.val - b) ⟨w.val, hw⟩ := Fin.ext rfl
      rw [hw1, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst]
      have hτw : τ (Fin.castLE (Nat.add_le_add_left hidx.le a) (Fin.castAdd (v.val - b) ⟨w.val, hw⟩)) =
          .var (Fin.castLE (Nat.add_le_add_left hidx.le a) (Fin.castAdd (v.val - b) ⟨w.val, hw⟩)) :=
        hτBase _ (by simpa using hw)
      rw [hτw, Expr.subst]
      have hw2 : Fin.castLE (Nat.add_le_add_left hidx.le a) (Fin.castAdd (v.val - b) ⟨w.val, hw⟩) =
          Fin.castAdd k ⟨w.val, hw⟩ := Fin.ext rfl
      rw [hw2, Subst.liftN_castAdd, Expr.wkN_eq_rename, ← Expr.subst_vars]
      congr 1; funext u
      simp only [Subst.precomp, Ren.wkN, Fin.val_castAdd, Fin.val_castLE, u.isLt, ↓reduceDIte]; rfl
    · have hwa : w.val - a < v.val - b := by have := w.isLt; omega
      have hwEq : w = Fin.natAdd a ⟨w.val - a, hwa⟩ := Fin.ext (by simp; omega)
      simp only [Subst.comp, Subst.precomp]
      rw [hwEq, Subst.liftN_var, Expr.subst]
      have hnotlt : ¬ (b + (w.val - a) < b) := by omega
      simp only [Subst.precomp, Fin.val_castLE, Fin.val_natAdd, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left]
      rfl

/-- Lift `CtxWF` across `Ctx.substN` with a typed base substitution `σ`. -/
private theorem ctxWF_substN {E : Env ζ} {a b k : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hΓ : E[Γ] ⊢ ok) (hσ : E[Γ] ⊢ σ ⊣ Γ₀) (hΔ : E[Γ₀ ++ Δ] ⊢ ok) :
    E[Γ ++ Ctx.substN σ k Δ] ⊢ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact hΓ
  | snoc m Δ' A ih =>
    cases hΔ with
    | snoc hΔ' hA =>
      have hprev := ih hΔ'
      have hσLift : E[Γ ++ Ctx.substN σ m Δ'] ⊢ σ.liftN m ⊣ (Γ₀ ++ Δ') :=
        substWF_liftN_append hσ hprev
      obtain ⟨uA, hA⟩ := hA
      exact hprev.snoc ⟨uA, hA.substitution hσLift⟩

/-- `SubstWF` for parameters `ps : Fin ι.nparams → Expr ζ ℓ n` into `(E.get η).block.params{ls}`. -/
theorem params_substWF {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ q, E[Γ] ⊢ ps q : (E.get η).block.paramType ls ps q) :
    E[Γ] ⊢ ps ⊣ (E.get η).block.params{ls} := by
  intro q
  have h := hps q
  have hget : ((E.get η).block.params{ls}).get q =
      ((Ctx.entry (E.get η).block.params (p := q.val) (Nat.zero_le _) q.isLt){ls}).rename
        (Fin.castLE q.isLt.le) := by
    rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Ctx.entry_instL]
  rw [hget, Expr.rename_subst]
  unfold Inductive.paramType at h
  convert h using 2
  funext u; simp [Subst.precomp]

/-- The public-to-positional field permutation substitution at depth `n` (matches `publicCaseTele`'s
`fieldPermSubst`). -/
def fieldPermSubst {n nf nr : Nat} (p : Perm (nf + nr)) : Subst ζ ℓ (n + nf + nr) (n + (nf + nr)) :=
  fun v =>
    if hlt : v.val < n then .var ⟨v.val, by omega⟩
    else
      let pos : Fin (nf + nr) := ⟨v.val - n, by omega⟩
      .var ⟨n + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩

/-- The positional-to-public field permutation substitution at depth `n`. -/
def fieldToPubSubst {n nf nr : Nat} (p : Perm (nf + nr)) : Subst ζ ℓ (n + (nf + nr)) (n + nf + nr) :=
  fun v =>
    if hlt : v.val < n then .var ⟨v.val, by omega⟩
    else
      let pub : Fin (nf + nr) := ⟨v.val - n, by omega⟩
      .var ⟨n + (p.toMeta pub).val, by have := (p.toMeta pub).isLt; omega⟩

theorem posFields_instL_substN {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {n : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    Ctx.substN ps (ι.allCtorArity s c) ((posFields E η s c){ls}) =
      (E.allFieldTele η ls ps s c).castEnd (Nat.add_assoc n (ι.allCtorNfields s c) (ι.allCtorNrecFields s c)) := by
  unfold posFields
  have h1 : (E.allFieldTele η Level.param .var s c){ls} = E.allFieldTele η ls .var s c := by
    rw [Env.allFieldTele_instL]; rfl
  change Ctx.substN ps (ι.allCtorNfields s c + ι.allCtorNrecFields s c)
      (((E.allFieldTele η Level.param .var s c).castEnd (Nat.add_assoc _ _ _)){ls}) = _
  rw [ctx_instL_castEnd, h1]
  have hgo : ∀ {a b nf nr : Nat} (σ : Subst ζ ℓ a b) (Δ : Ctx ζ ℓ a (a + nf + nr)),
      Ctx.substN σ (nf + nr) (Δ.castEnd (Nat.add_assoc a nf nr)) =
      (Ctx.substN₂ σ nf nr Δ).castEnd (Nat.add_assoc b nf nr) := by
    intro a b nf nr σ Δ
    have hcastSnoc : ∀ {c m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ c m₁) (B : Expr ζ ℓ m₁),
        (Θ.castEnd hm).snoc (B.rename (Fin.cast hm)) = (Θ.snoc B).castEnd (congrArg (· + 1) hm) := by
      intro _ _ _ hm _ _; subst hm
      rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
    have hgo' : ∀ (r : Nat) (Δ : Ctx ζ ℓ a (a + nf + r)),
        Ctx.substN σ (nf + r) (Δ.castEnd (Nat.add_assoc a nf r)) =
        (Ctx.substN₂ σ nf r Δ).castEnd (Nat.add_assoc b nf r) := by
      intro r; induction r with
      | zero =>
        intro Δ; rfl
      | succ r ihr =>
        intro Δ
        cases Δ with
        | snoc Δ' A =>
          rw [← hcastSnoc (Nat.add_assoc a nf r) Δ' A]
          change (Ctx.substN σ (nf + r) (Δ'.castEnd (Nat.add_assoc a nf r))).snoc
            ((A.rename (Fin.cast (Nat.add_assoc a nf r))).subst (σ.liftN (nf + r))) =
            ((Ctx.substN₂ σ nf r Δ').snoc (A.subst ((σ.liftN nf).liftN r))).castEnd (Nat.add_assoc b nf (r + 1))
          rw [ihr Δ', ← hcastSnoc (Nat.add_assoc b nf r)]
          congr 1
          rw [Expr.rename_subst, Expr.subst_rename]
          congr 1; funext v
          simp only [Subst.precomp, Subst.rename]
          by_cases hv : v.val < a
          · have h1 : (Fin.cast (Nat.add_assoc a nf r) v).val < a := by simpa using hv
            have hv1 : Fin.cast (Nat.add_assoc a nf r) v = Fin.castAdd (nf + r) ⟨v.val, hv⟩ := Fin.ext rfl
            have hv2 : v = Fin.castAdd r (Fin.castAdd nf ⟨v.val, hv⟩) := Fin.ext rfl
            rw [hv1, Subst.liftN_castAdd]
            conv_rhs => rw [hv2, Subst.liftN_castAdd, Subst.liftN_castAdd]
            rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename]
            congr 1
          · by_cases hv2 : v.val < a + nf
            · have hvA : Fin.cast (Nat.add_assoc a nf r) v = Fin.natAdd a ⟨v.val - a, by have := v.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              have hvB : v = Fin.castAdd r (Fin.natAdd a ⟨v.val - a, by omega⟩) := Fin.ext (by simp; omega)
              rw [hvA, Subst.liftN_var]
              conv_rhs => rw [hvB, Subst.liftN_castAdd, Subst.liftN_var]
              rw [Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename]
              apply congrArg Expr.var; ext; simp [Ren.comp, Ren.wkN]
            · have hvA : Fin.cast (Nat.add_assoc a nf r) v = Fin.natAdd a ⟨v.val - a, by have := v.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              have hvB : v = Fin.natAdd (a + nf) ⟨v.val - (a + nf), by have := v.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hvA, Subst.liftN_var]
              conv_rhs => rw [hvB, Subst.liftN_var]
              rw [Expr.rename]
              apply congrArg Expr.var; ext; simp; omega
    exact hgo' nr Δ
  rw [hgo ps (E.allFieldTele η ls .var s c), Env.allFieldTele_subst]
  rfl

/-- Instantiate `RowFieldExchange` at arbitrary levels `ls` and typed parameters `ps` in any well-formed
context `Γ`, yielding `pubFields_wf`, `fieldPermSubst_wf`, and `fieldToPubSubst_wf` uniformly for
both primary and auxiliary constructors. -/
theorem rowFieldExchange_subst {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {d : IndBlockDecor E η}
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hrfe : RowFieldExchange E η d s c)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ q, E[Γ] ⊢ ps q : (E.get η).block.paramType ls ps q) :
    let arity := ι.allCtorArity s c
    let pubFields : Ctx ζ ℓ n (n + arity) := Ctx.substN ps arity ((d.srcFields s c){ls})
    let posTele : Ctx ζ ℓ n (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) :=
      E.allFieldTele η ls ps s c
    (E[Γ ++ pubFields] ⊢ ok) ∧
    (E[Γ ++ pubFields] ⊢ fieldPermSubst (n := n) (d.ctorPerm s c) ⊣ (Γ ++ posTele)) ∧
    (E[Γ ++ posTele] ⊢ fieldToPubSubst (n := n) (d.ctorPerm s c) ⊣ (Γ ++ pubFields)) := by
  intro arity pubFields posTele
  obtain ⟨hPubWF, hPosWF, hToPub, hToPos, _, _, _⟩ := hrfe
  have hσ : E[Γ] ⊢ ps ⊣ (E.get η).block.params{ls} := params_substWF hps
  have hPubInst : E[(E.get η).block.params{ls} ++ (d.srcFields s c){ls}] ⊢ ok := by
    simpa [Ctx.instL_append] using hPubWF.instLevel ls
  have hPosInst : E[(E.get η).block.params{ls} ++ (posFields E η s c){ls}] ⊢ ok := by
    simpa [Ctx.instL_append] using hPosWF.instLevel ls
  have hΓPub : E[Γ ++ pubFields] ⊢ ok := ctxWF_substN hΓ hσ hPubInst
  have hΓPosCast : E[Γ ++ Ctx.substN ps arity ((posFields E η s c){ls})] ⊢ ok :=
    ctxWF_substN hΓ hσ hPosInst
  have hcastPos : Ctx.substN ps arity ((posFields E η s c){ls}) =
      posTele.castEnd (Nat.add_assoc n (ι.allCtorNfields s c) (ι.allCtorNrecFields s c)) :=
    posFields_instL_substN ls ps s c
  have hToPubInst : E[(E.get η).block.params{ls} ++ (d.srcFields s c){ls}] ⊢
      (fun v : Var (ι.nparams + arity) =>
        if h : v.val < ι.nparams then .var v
        else .var ⟨ι.nparams + ((d.ctorPerm s c).toLean ⟨v.val - ι.nparams, by omega⟩).val,
          by have := ((d.ctorPerm s c).toLean ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩) ⊣
      ((E.get η).block.params{ls} ++ (posFields E η s c){ls}) := by
    intro v
    have h := (hToPub v).instLevel ls
    rw [Ctx.instL_append, Expr.instL_subst, Ctx.get_instL, Ctx.instL_append] at h
    convert h using 1
    · by_cases hv : v.val < ι.nparams <;> simp [hv]
    · by_cases hv : v.val < ι.nparams <;> simp [hv]
    · congr 1; funext w; by_cases hw : w.val < ι.nparams <;> simp [hw]
  have hToPosInst : E[(E.get η).block.params{ls} ++ (posFields E η s c){ls}] ⊢
      (fun v : Var (ι.nparams + arity) =>
        if h : v.val < ι.nparams then .var v
        else .var ⟨ι.nparams + ((d.ctorPerm s c).toMeta ⟨v.val - ι.nparams, by omega⟩).val,
          by have := ((d.ctorPerm s c).toMeta ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩) ⊣
      ((E.get η).block.params{ls} ++ (d.srcFields s c){ls}) := by
    intro v
    have h := (hToPos v).instLevel ls
    rw [Ctx.instL_append, Expr.instL_subst, Ctx.get_instL, Ctx.instL_append] at h
    convert h using 1
    · by_cases hv : v.val < ι.nparams <;> simp [hv]
    · by_cases hv : v.val < ι.nparams <;> simp [hv]
    · congr 1; funext w; by_cases hw : w.val < ι.nparams <;> simp [hw]
  have hSub1 := substWF_base_liftN hToPubInst (fun v hv => by simp [hv]) hσ hΓPub
  have hSub2 := substWF_base_liftN hToPosInst (fun v hv => by simp [hv]) hσ hΓPosCast
  have hcastSub : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Γ₁ : Ctx ζ ℓ 0 m₁) (Γ₂ : Ctx ζ ℓ 0 (n + arity))
      (τ : Subst ζ ℓ m₂ (n + arity)),
      (E[Γ₂] ⊢ (fun v : Var m₂ => τ v) ⊣ Γ₁.castEnd hm) →
      E[Γ₂] ⊢ (fun v : Var m₁ => τ (v.cast hm)) ⊣ Γ₁ := by
    intro _ _ hm _ _ _ h; subst hm; exact h
  have hcastSubDom : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Γ₁ : Ctx ζ ℓ 0 m₁) (Γ₂ : Ctx ζ ℓ 0 (n + arity))
      (τ : Subst ζ ℓ (n + arity) m₂),
      (E[Γ₁.castEnd hm] ⊢ τ ⊣ Γ₂) →
      E[Γ₁] ⊢ (fun v => (τ v).rename (Fin.cast hm.symm)) ⊣ Γ₂ := by
    intro m₁ _ hm _ _ _ h; subst hm
    rw [show Fin.cast (rfl : m₁ = m₁) = Ren.id from rfl]
    simpa [Expr.rename_id] using h
  refine ⟨hΓPub, ?_, ?_⟩
  · have hSub1' := hSub1
    rw [hcastPos, tele_append_castEnd] at hSub1'
    have h1 := hcastSub (Nat.add_assoc n (ι.allCtorNfields s c) (ι.allCtorNrecFields s c))
      (Γ ++ posTele) (Γ ++ pubFields) _ hSub1'
    convert h1 using 1
    funext v; dsimp only [fieldPermSubst]
    by_cases hv : v.val < n
    · simp only [hv, Fin.val_cast, ↓reduceDIte]
    · simp only [hv, Fin.val_cast, ↓reduceDIte, show ¬ (ι.nparams + (v.val - n) < ι.nparams) by omega,
        Nat.add_sub_cancel_left]
      have hidx : (⟨ι.nparams + ((d.ctorPerm s c).toLean ⟨v.val - n, by have := v.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩).val,
          by have := ((d.ctorPerm s c).toLean ⟨v.val - n, by have := v.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩).isLt; omega⟩ : Var (ι.nparams + arity)) =
          Fin.natAdd ι.nparams ((d.ctorPerm s c).toLean ⟨v.val - n, by have := v.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩) := Fin.ext rfl
      rw [hidx, Expr.subst, Subst.liftN_var]; rfl
  · have hSub2' := hSub2
    rw [hcastPos, tele_append_castEnd] at hSub2'
    have h2 := hcastSubDom (Nat.add_assoc n (ι.allCtorNfields s c) (ι.allCtorNrecFields s c))
      (Γ ++ posTele) (Γ ++ pubFields) _ hSub2'
    convert h2 using 1
    funext v; dsimp only [fieldToPubSubst]
    by_cases hv : v.val < n
    · simp only [hv, ↓reduceDIte, Expr.rename]; rfl
    · simp only [hv, ↓reduceDIte, show ¬ (ι.nparams + (v.val - n) < ι.nparams) by omega,
        Nat.add_sub_cancel_left]
      have hidx : (⟨ι.nparams + ((d.ctorPerm s c).toMeta ⟨v.val - n, by have := v.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩).val,
          by have := ((d.ctorPerm s c).toMeta ⟨v.val - n, by have := v.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩).isLt; omega⟩ : Var (ι.nparams + arity)) =
          Fin.natAdd ι.nparams ((d.ctorPerm s c).toMeta ⟨v.val - n, by have := v.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩) := Fin.ext rfl
      rw [hidx, Expr.subst, Subst.liftN_var, Expr.rename]; rfl

end Helpers

/-! ### 2. Unified `publicCaseTele`, `publicCaseType`, and `publicMinor_adapt_typed` -/

section PublicRecursor

variable {ζ : Sigs} {ℓ : Nat}

/-- Substitution lemma for `allIhType` along an arbitrary base substitution `σ`. -/
private theorem allIhType_subst_gen {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {m n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ m) (ms : ι.SortIdx → Expr ζ ℓ m)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c))
    (σ : Subst ζ ℓ m n) :
    (allIhType E η ls ps ms s c f).subst ((σ.liftN (ι.allCtorNfields s c)).liftN (ι.allCtorNrecFields s c)) =
      allIhType E η ls (fun i => (ps i).subst σ) (fun t => (ms t).subst σ) s c f := by
  cases s with
  | inl s₀ => exact ((E.get η).block.ctors s₀ c).ihType_subst (η := η) (ls := ls) (ps := ps) (ms := ms) f σ
  | inr a => exact (((E.get η).block.auxSorts a).ctors c).ihType_subst (η := η) (ls := ls) (ps := ps) (ms := ms) f σ

/-- Unified public minor telescope well-formedness for both primary and auxiliary constructors. -/
theorem publicCaseTele_wf {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    (hB : InductiveWF E η) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hrfe : RowFieldExchange E η d s c)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ q, E[Γ] ⊢ ps q : (E.get η).block.paramType ls ps q)
    (hms : ∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps l t) :
    TeleWF E (fun _ => True) Γ (publicCaseTele E η ls ps ms d s c) := by
  have ⟨hΓPub, hToPos, _⟩ := rowFieldExchange_subst s c hrfe hΓ hps
  have hPubTele : TeleWF E (fun _ => True) Γ (Ctx.substN ps (ι.allCtorArity s c) ((d.srcFields s c){ls})) :=
    teleWF_of_ctxWF_append hΓPub
  have hIhPub : TeleWF E (fun _ => True)
      (Γ ++ Ctx.substN ps (ι.allCtorArity s c) ((d.srcFields s c){ls}))
      (Ctx.ofTypes fun k : Fin (ι.allCtorNIhs s c) =>
        (allIhType E η ls ps ms s c (publicIhCoreIdx d s c k)).subst (fieldPermSubst (n := n) (d.ctorPerm s c))) := by
    apply TeleWF.ofTypes
    intro k
    have hcoreTy : ∃ u, E[Γ ++ E.allFieldTele η ls ps s c] ⊢
        allIhType E η ls ps ms s c (publicIhCoreIdx d s c k) : .sort u := by
      cases s with
      | inl s₀ => exact hB.primaryIhType_congr s₀ c (publicIhCoreIdx d (.inl s₀) c k) hΓ hps hms
      | inr a => exact hB.auxIhType_congr a c (publicIhCoreIdx d (.inr a) c k) hΓ hps hms
    obtain ⟨u, hcoreTy⟩ := hcoreTy
    exact ⟨u, trivial, hcoreTy.substitution hToPos⟩
  exact hPubTele.append hIhPub

/-- Unified `publicCaseType` sort typing for both primary and auxiliary constructors. -/
theorem publicCaseType_isType {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    (hB : InductiveWF E η) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hrfe : RowFieldExchange E η d s c)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ q, E[Γ] ⊢ ps q : (E.get η).block.paramType ls ps q)
    (hms : ∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps l t) :
    ∃ v, E[Γ] ⊢ publicCaseType E η ls ps ms d s c : .sort v := by
  have hTele := publicCaseTele_wf hB d s c hrfe hΓ hps hms
  have hΓPubTele := hTele.appendCtxWF hΓ
  have ⟨hΓPub, hToPos, _⟩ := rowFieldExchange_subst s c hrfe hΓ hps
  let arity := ι.allCtorArity s c
  let nIhs := ι.allCtorNIhs s c
  let p := d.ctorPerm s c
  have hToPosWk : E[Γ ++ publicCaseTele E η ls ps ms d s c] ⊢
      (fun v : Var (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) =>
        (fieldPermSubst (n := n) p v).wkN nIhs) ⊣
      (Γ ++ E.allFieldTele η ls ps s c) := by
    intro v
    have h1 := (hToPos v).wkN (Δ := Ctx.ofTypes fun k : Fin nIhs =>
      (allIhType E η ls ps ms s c (publicIhCoreIdx d s c k)).subst (fieldPermSubst (n := n) p))
    rw [Tele.append_assoc] at h1
    have hwkSub : ((Ctx.get v (Γ ++ E.allFieldTele η ls ps s c)).subst (fieldPermSubst (n := n) p)).wkN nIhs =
        (Ctx.get v (Γ ++ E.allFieldTele η ls ps s c)).subst (fun v => (fieldPermSubst (n := n) p v).wkN nIhs) := by
      rw [Expr.wkN_eq_rename, Expr.subst_rename]
      congr 1; funext w; exact (Expr.wkN_eq_rename ..).symm
    rw [hwkSub] at h1
    exact h1
  have hwkSub : ∀ (e : Expr ζ ℓ n),
      ((e.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c)).subst
        (fun v : Var (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) =>
          (fieldPermSubst (n := n) p v).wkN nIhs) =
      (e.wkN arity).wkN nIhs := by
    intro e
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename,
      Expr.rename_rename, Expr.rename_rename, Expr.rename_subst, ← Expr.subst_vars]
    congr 1; funext u
    simp only [Subst.precomp, Ren.comp, Ren.wkN, fieldPermSubst, Fin.val_castAdd, u.isLt, ↓reduceDIte,
      Expr.wkN_eq_rename, Expr.rename]
    rfl
  have hΓf := (hB.allFieldTele s c hΓ hps).appendCtxWF hΓ
  cases s with
  | inl s₀ =>
    have hpsF := fun q => InductiveWF.primaryFieldParams s₀ c q hps
    have hmsF := InductiveWF.primaryFieldMotive s₀ c (.inl s₀) hms
    have hfds := fun f => hB.primaryFieldOrdinary s₀ c f hps
    have hrfds := fun r => hB.primaryFieldRecursive s₀ c r hΓ hps
    have his := fun i => hB.targetIndex_congr s₀ c i hpsF hfds
    have htarget := Defeq.indDF hpsF his
    have hord := fun f => hB.ordinaryFieldExpr_congr s₀ c f hpsF (fun g _ => hfds g)
    have hrec := fun r => (hB.recursiveFieldExpr_congr s₀ c r hpsF hfds).choose_spec
    have hmaj := Defeq.ctorDF hpsF hfds hrfds hord hrec htarget
    have hCoreRet := hB.motiveResult_congr (.inl s₀) hΓf hpsF hmsF his hmaj
    have hPubRet := hCoreRet.substitution hToPosWk
    have hpsEq : (fun q => ((ι.ctors s₀ c).fieldParams ps q).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs)) =
        fun q => ((ps q).wkN arity).wkN nIhs := funext fun q => hwkSub (ps q)
    have hfdsEq : ∀ f : Fin (ι.ctors s₀ c).nfields,
        ((ι.ctors s₀ c).fieldOrdinary (ζ₁ := ζ) (ℓ := ℓ) f).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs) =
        Expr.var (ζ := ζ) (ℓ := ℓ) (n := n + arity + nIhs)
          ⟨n + (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).val,
          by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).isLt; omega⟩ := by
      intro f
      simp only [CtorSig.fieldOrdinary, Expr.wkN_eq_rename, Expr.rename, Expr.subst,
        fieldPermSubst, Ren.wkN, Fin.val_castAdd, Fin.val_natAdd, show ¬ (n + f.val < n) by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left]
      rfl
    have hrfdsEq : ∀ r : Fin (ι.ctors s₀ c).nrecFields,
        ((ι.ctors s₀ c).fieldRecursive (ζ₁ := ζ) (ℓ := ℓ) r).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs) =
        Expr.var (ζ := ζ) (ℓ := ℓ) (n := n + arity + nIhs)
          ⟨n + (p.toLean ⟨ι.allCtorNfields (.inl s₀) c + r.val, by have := r.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).val,
          by have := (p.toLean ⟨ι.allCtorNfields (.inl s₀) c + r.val, by have := r.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).isLt; omega⟩ := by
      intro r
      simp only [CtorSig.fieldRecursive, Expr.subst, fieldPermSubst, Fin.val_natAdd,
        show ¬ (n + (ι.ctors s₀ c).nfields + r.val < n) by omega, ↓reduceDIte, Expr.wkN_eq_rename, Expr.rename]
      apply congrArg Expr.var; ext; simp [Ren.wkN]; congr 2; ext; dsimp [IndSig.allCtorNfields]; omega
    dsimp only [publicCaseType]
    refine Ctx.pi_isType (l := l) hΓPubTele ?_
    rw [Inductive.motiveResult_subst] at hPubRet
    dsimp only [Inductive.motiveResult, Expr.subst, Expr.subst_apps] at hPubRet
    rw [hwkSub (ms (.inl s₀))] at hPubRet
    have htiEq : ∀ i, ((((E.get η).block.ctors s₀ c).targetIndex ls (fun q => (ps q).wkN (ι.ctors s₀ c).nfields)
            (Expr.boundVars n (ι.ctors s₀ c).nfields 0) i).wkN (ι.ctors s₀ c).nrecFields).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs) =
        ((E.get η).block.ctors s₀ c).targetIndex ls (fun q => ((ps q).wkN arity).wkN nIhs)
          (fun f => Expr.var ⟨n + (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).val,
            by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).isLt; omega⟩) i := by
      intro i
      rw [Expr.wkN_eq_subst, Ctor.targetIndex_subst, Ctor.targetIndex_subst]
      have h1 : (fun q => (((ps q).wkN (ι.ctors s₀ c).nfields).subst (fun v => Expr.var (Ren.wkN (ι.ctors s₀ c).nrecFields v))).subst
            (fun v => (fieldPermSubst (n := n) p v).wkN nIhs)) = fun q => ((ps q).wkN arity).wkN nIhs := by
        funext q; rw [← Expr.wkN_eq_subst]; exact congrFun hpsEq q
      have h2 : (fun (f : Fin (ι.ctors s₀ c).nfields) => ((Expr.boundVars (ζ := ζ) (ℓ := ℓ) n (ι.ctors s₀ c).nfields 0 f).subst
            (fun v => Expr.var (Ren.wkN (ι.ctors s₀ c).nrecFields v))).subst
            (fun v => (fieldPermSubst (n := n) p v).wkN nIhs)) =
          fun f => Expr.var ⟨n + (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).val,
            by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).isLt; dsimp [arity, IndSig.allCtorArity] at this ⊢; omega⟩ := by
        funext f; rw [← Expr.wkN_eq_subst]
        have hbv : Expr.boundVars (ζ := ζ) (ℓ := ℓ) n (ι.ctors s₀ c).nfields 0 f = Expr.var (Fin.natAdd n f) := by
          simp [Expr.boundVars]
        rw [hbv]; exact hfdsEq f
      rw [h1]; congr 1
    simpa [Env.allTargetIndex, htiEq, hpsEq, hfdsEq, hrfdsEq] using hPubRet
  | inr a =>
    have hpsF := fun q => InductiveWF.auxFieldParams a c q hps
    have hmsF := InductiveWF.auxFieldMotive a c (.inr a) hms
    have hfds := fun f => hB.auxFieldOrdinary a c f hps
    have hrfds := fun r => hB.auxFieldRecursive a c r hΓ hps
    have hBa := hB.auxInductiveWF a
    have hauxPs := fun q => hB.auxParams_typed a q hpsF
    have his : ∀ i, E[Γ ++ E.allFieldTele η ls ps (.inr a) c] ⊢
        E.allTargetIndex η ls ((ι.auxCtors a c).fieldParams ps) (.inr a) c (ι.auxCtors a c).fieldOrdinary i :
        E.allIndexType η ls (.inr a) ((ι.auxCtors a c).fieldParams ps)
          (E.allTargetIndex η ls ((ι.auxCtors a c).fieldParams ps) (.inr a) c (ι.auxCtors a c).fieldOrdinary) i := by
      intro i
      have hi := hBa.targetIndex_congr ((E.get η).block.auxSorts a).sort
        (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)
        (i.cast ((E.get η).block.auxSorts a).nindices_eq.symm) hauxPs
        (fun f => hfds (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))
      simpa [Env.allTargetIndex, Env.allIndexType] using hi
    have hauxIs := fun (i : Fin (((E.get η).block.auxSorts a).containerSig.nindices ((E.get η).block.auxSorts a).sort)) => by
      have h := his (i.cast ((E.get η).block.auxSorts a).nindices_eq)
      simpa [Env.allTargetIndex, Env.allIndexType] using h
    have htarget := Defeq.indDF hauxPs hauxIs
    have hord := fun f => hBa.ordinaryFieldExpr_congr ((E.get η).block.auxSorts a).sort
      (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) f hauxPs
      (fun g _ => hfds (g.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))
    have hrec := fun r => (hBa.recursiveFieldExpr_congr ((E.get η).block.auxSorts a).sort
      (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) r hauxPs
      (fun f => hfds (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))).choose_spec
    have hmaj := Defeq.ctorDF hauxPs
      (fun f => hfds (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))
      (fun r => hrfds (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2))
      hord hrec htarget
    have hCoreRet := hB.motiveResult_congr (.inr a) hΓf hpsF hmsF his hmaj
    have hPubRet := hCoreRet.substitution hToPosWk
    have hpsEq : (fun q => ((ι.auxCtors a c).fieldParams ps q).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs)) =
        fun q => ((ps q).wkN arity).wkN nIhs := funext fun q => hwkSub (ps q)
    have hfdsEq : ∀ f : Fin (ι.auxCtors a c).ctorNfields,
        ((ι.auxCtors a c).fieldOrdinary (ζ₁ := ζ) (ℓ := ℓ) f).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs) =
        Expr.var (ζ := ζ) (ℓ := ℓ) (n := n + arity + nIhs)
          ⟨n + (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).val,
          by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).isLt; omega⟩ := by
      intro f
      simp only [AuxCtorSig.fieldOrdinary, Expr.wkN_eq_rename, Expr.rename, Expr.subst,
        fieldPermSubst, Ren.wkN, Fin.val_castAdd, Fin.val_natAdd, show ¬ (n + f.val < n) by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left]
      rfl
    have hrfdsEq : ∀ r : Fin (ι.auxCtors a c).ctorNrecFields,
        ((ι.auxCtors a c).fieldRecursive (ζ₁ := ζ) (ℓ := ℓ) r).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs) =
        Expr.var (ζ := ζ) (ℓ := ℓ) (n := n + arity + nIhs)
          ⟨n + (p.toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have := r.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).val,
          by have := (p.toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have := r.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).isLt; omega⟩ := by
      intro r
      simp only [AuxCtorSig.fieldRecursive, Expr.subst, fieldPermSubst, Fin.val_natAdd,
        show ¬ (n + (ι.auxCtors a c).ctorNfields + r.val < n) by omega, ↓reduceDIte, Expr.wkN_eq_rename, Expr.rename]
      apply congrArg Expr.var; ext; simp [Ren.wkN]; congr 2; ext; dsimp [IndSig.allCtorNfields]; omega
    dsimp only [publicCaseType]
    refine Ctx.pi_isType (l := l) hΓPubTele ?_
    rw [Inductive.motiveResult_subst] at hPubRet
    dsimp only [Inductive.motiveResult, Expr.subst, Expr.subst_apps] at hPubRet
    rw [hwkSub (ms (.inr a))] at hPubRet
    have htiEq : ∀ i, (E.allTargetIndex η ls ((ι.auxCtors a c).fieldParams ps) (.inr a) c (ι.auxCtors a c).fieldOrdinary i).subst
          (fun v => (fieldPermSubst (n := n) p v).wkN nIhs) =
        E.allTargetIndex η ls (fun q => ((ps q).wkN arity).wkN nIhs) (.inr a) c
          (fun f => Expr.var ⟨n + (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).val,
            by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).isLt; omega⟩) i := by
      intro i; rw [Env.allTargetIndex_subst, hpsEq]; congr 1; funext f; exact hfdsEq f
    simpa [htiEq, Inductive.auxParams_subst, hpsEq, hfdsEq, hrfdsEq] using hPubRet

private theorem publicCaseType_subst_gen {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {m n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ m) (ms : ι.SortIdx → Expr ζ ℓ m)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) (σ : Subst ζ ℓ m n) :
    (publicCaseType E η ls ps ms d t c).subst σ =
      publicCaseType E η ls (fun q => (ps q).subst σ) (fun s => (ms s).subst σ) d t c := by
  unfold publicCaseType publicCaseTele
  rw [ctx_pi_append, Ctx.pi_subst, Ctx.pi_subst, ctx_pi_append]
  have hcomp : Ctx.substN σ (ι.allCtorArity t c) (Ctx.substN ps (ι.allCtorArity t c) ((d.srcFields t c){ls})) =
      Ctx.substN (fun q => (ps q).subst σ) (ι.allCtorArity t c) ((d.srcFields t c){ls}) := by
    let _ := Subst.category ζ ℓ
    exact ((Ctx.substFunctor (ι.allCtorArity t c)).map_comp_apply (X := ι.nparams) ps σ ((d.srcFields t c){ls})).symm
  rw [hcomp]
  congr 1; congr 1
  · have hwkLift : ∀ (e : Expr ζ ℓ m),
        ((e.wkN (ι.allCtorArity t c)).wkN (ι.allCtorNIhs t c)).subst
          ((σ.liftN (ι.allCtorArity t c)).liftN (ι.allCtorNIhs t c)) =
        (((e.subst σ).wkN (ι.allCtorArity t c)).wkN (ι.allCtorNIhs t c)) := by
      intro e
      rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename,
        Expr.rename_rename, Expr.rename_rename, Expr.rename_subst, Expr.subst_rename]
      congr 1; funext u
      simp only [Subst.precomp, Subst.rename, Ren.comp, Ren.wkN]
      rw [Subst.liftN_castAdd, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
      rfl
    have hvarLift : ∀ (j : Fin (ι.allCtorArity t c)),
        ((σ.liftN (ι.allCtorArity t c)).liftN (ι.allCtorNIhs t c)) ⟨m + j.val, by have := j.isLt; omega⟩ =
        .var ⟨n + j.val, by have := j.isLt; omega⟩ := by
      intro j
      have hv1 : (⟨m + j.val, by have := j.isLt; omega⟩ : Var (m + ι.allCtorArity t c + ι.allCtorNIhs t c)) =
          Fin.castAdd (ι.allCtorNIhs t c) (Fin.natAdd m j) := Fin.ext rfl
      rw [hv1, Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename, Expr.rename]
      rfl
    cases t with
    | inl s₀ =>
      simp only [Expr.subst, Expr.subst_apps, Env.allTargetIndex_subst, hwkLift, hvarLift]
    | inr a =>
      simp only [Expr.subst, Expr.subst_apps, Env.allTargetIndex_subst, Inductive.auxParams_subst, hwkLift, hvarLift]
  · rw [Ctx.ofTypes_substN]; congr 1; funext k
    rw [Expr.subst_subst]
    have hcomm : Subst.comp (fieldPermSubst (n := m) (d.ctorPerm t c)) (σ.liftN (ι.allCtorArity t c)) =
        Subst.comp ((σ.liftN (ι.allCtorNfields t c)).liftN (ι.allCtorNrecFields t c))
          (fieldPermSubst (n := n) (d.ctorPerm t c)) := by
      funext v; simp only [Subst.comp, fieldPermSubst]
      by_cases hv : v.val < m
      · have hv1 : v = Fin.castAdd (ι.allCtorNrecFields t c) (Fin.castAdd (ι.allCtorNfields t c) ⟨v.val, hv⟩) := Fin.ext rfl
        have hv2 : (⟨v.val, by omega⟩ : Var (m + ι.allCtorArity t c)) = Fin.castAdd (ι.allCtorArity t c) ⟨v.val, hv⟩ := Fin.ext rfl
        simp only [hv, ↓reduceDIte]
        rw [hv2, Expr.subst, Subst.liftN_castAdd]
        conv_rhs => rw [hv1, Subst.liftN_castAdd, Subst.liftN_castAdd]
        rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_subst,
          ← Expr.subst_vars]
        congr 1; funext u
        simp only [Subst.precomp, Ren.comp, Ren.wkN, Fin.val_castAdd, fieldPermSubst, u.isLt, ↓reduceDIte]
        rfl
      · simp only [hv, ↓reduceDIte]
        have hv2 : (⟨m + ((d.ctorPerm t c).toLean ⟨v.val - m, by have := v.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩).val,
            by have := ((d.ctorPerm t c).toLean ⟨v.val - m, by have := v.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩).isLt; omega⟩ : Var (m + ι.allCtorArity t c)) =
            Fin.natAdd m ((d.ctorPerm t c).toLean ⟨v.val - m, by have := v.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩) := Fin.ext rfl
        rw [hv2, Expr.subst, Subst.liftN_var]
        by_cases hf : v.val < m + ι.allCtorNfields t c
        · have hv1 : v = Fin.castAdd (ι.allCtorNrecFields t c) (Fin.natAdd m ⟨v.val - m, by omega⟩) := Fin.ext (by simp; omega)
          conv_rhs => rw [hv1, Subst.liftN_castAdd, Subst.liftN_var]
          rw [Expr.wkN_eq_rename, Expr.rename, Expr.subst]
          simp only [fieldPermSubst, Ren.wkN, Fin.val_castAdd, Fin.val_natAdd,
            show ¬ (n + (v.val - m) < n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          rfl
        · have hv1 : v = Fin.natAdd (m + ι.allCtorNfields t c) ⟨v.val - (m + ι.allCtorNfields t c), by omega⟩ :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hv1, Subst.liftN_var]
          rw [Expr.subst]
          simp only [fieldPermSubst, Fin.val_natAdd,
            show ¬ (n + ι.allCtorNfields t c + (v.val - (m + ι.allCtorNfields t c)) < n) by omega, ↓reduceDIte]
          have hsub : n + ι.allCtorNfields t c + (v.val - (m + ι.allCtorNfields t c)) - n = v.val - m := by omega
          simp only [hsub]; rfl
    change Expr.subst (Subst.comp (fieldPermSubst (n := m) (d.ctorPerm t c)) (σ.liftN (ι.allCtorArity t c))) _ = _
    rw [hcomm, ← Expr.subst_subst, allIhType_subst_gen]; rfl

/-- Unified minor-adapter typing for both primary and auxiliary constructors. -/
theorem publicMinor_adapt_typed {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    (hB : InductiveWF E η) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hrfe : RowFieldExchange E η d s c)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ q, E[Γ] ⊢ ps q : (E.get η).block.paramType ls ps q)
    (hms : ∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps l t)
    {minor : Expr ζ ℓ n}
    (hm : E[Γ] ⊢ minor : publicCaseType E η ls ps ms d s c) :
    let arity := ι.allCtorArity s c
    let nIhs := ι.allCtorNIhs s c
    let p := d.ctorPerm s c
    let caseTele := E.allCaseTele η ls ps ms s c
    let minorWk : Expr ζ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) :=
      ((minor.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c)).wkN nIhs
    let pubFieldArgs : Fin arity → Expr ζ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) :=
      fun j =>
        let pos := p.toMeta j
        .var ⟨n + pos.val, by have := pos.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩
    let pubIhArgs : Fin nIhs → Expr ζ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) :=
      fun k =>
        let coreIdx := publicIhCoreIdx d s c k
        .var ⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + coreIdx.val, by have := coreIdx.isLt; omega⟩
    E[Γ] ⊢ caseTele.lam ((minorWk.apps pubFieldArgs).apps pubIhArgs) : E.allCaseFnType η ls ps ms s c := by
  intro arity nIhs p caseTele minorWk pubFieldArgs pubIhArgs
  have hCaseTele := hB.allCaseTele s c hΓ hps hms
  have hΓCase := hCaseTele.appendCtxWF hΓ
  have ⟨_, _, hToPub⟩ := rowFieldExchange_subst s c hrfe hΓ hps
  let caseWk : Subst ζ ℓ n (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) :=
    fun v => .var ⟨v.val, by omega⟩
  have hwkEq : ∀ (e : Expr ζ ℓ n),
      ((e.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c)).wkN nIhs = e.subst caseWk := by
    intro e
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename,
      ← Expr.subst_vars]; rfl
  have hmw : E[Γ ++ caseTele] ⊢ minorWk :
      publicCaseType E η ls (fun q => (ps q).subst caseWk) (fun t => (ms t).subst caseWk) d s c := by
    have hcaseWk : E[Γ ++ caseTele] ⊢ caseWk ⊣ Γ := by
      intro v
      have hv := hΓCase.var ⟨v.val, by omega⟩
      have hget : (Γ ++ caseTele).get ⟨v.val, by omega⟩ = (Γ.get v).subst caseWk := by
        conv_lhs => rw [Ctx.get_eq_entry_rename (Γ := Γ ++ caseTele) (v := ⟨v.val, by omega⟩) (p := v.val) (hp := by omega) rfl,
          Ctx.entry_append_left _ _ (Nat.zero_le _) v.isLt]
        rw [Ctx.get_eq_entry_rename _ v v.val v.isLt rfl, Expr.rename_subst, ← Expr.subst_vars]
        congr 1
      rwa [hget] at hv
    have h1 := hm.substitution hcaseWk
    rw [← hwkEq, publicCaseType_subst_gen] at h1
    exact h1
  unfold publicCaseType publicCaseTele at hmw
  rw [ctx_pi_append] at hmw
  -- Step 1: apply `minorWk` to `pubFieldArgs`
  have hxs1 : ∀ j : Fin arity, E[Γ ++ caseTele] ⊢ pubFieldArgs j :
      (Ctx.entry (Ctx.substN (fun q => (ps q).subst caseWk) arity ((d.srcFields s c){ls}))
        (p := n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + j.val)
        (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)).subst
        (Fin.append Subst.id fun prev : Fin j.val => pubFieldArgs (prev.castLE j.isLt.le)) := by
    intro j
    have hv0 := (hToPub (Fin.natAdd n j)).wkN (Δ := E.allIhTele η ls ps ms s c)
    rw [Tele.append_assoc] at hv0
    have hvarEq : (fieldToPubSubst (n := n) p (Fin.natAdd n j)).wkN nIhs = pubFieldArgs j := by
      simp only [fieldToPubSubst, Fin.val_natAdd, show ¬ (n + j.val < n) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Expr.wkN_eq_rename, Expr.rename, pubFieldArgs]; rfl
    rw [hvarEq] at hv0
    have htyEq : (((Γ ++ Ctx.substN ps arity ((d.srcFields s c){ls})).get (Fin.natAdd n j)).subst
        (fieldToPubSubst (n := n) p)).wkN nIhs =
        (Ctx.entry (Ctx.substN (fun q => (ps q).subst caseWk) arity ((d.srcFields s c){ls}))
          (p := n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + j.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin j.val => pubFieldArgs (prev.castLE j.isLt.le)) := by
      rw [Ctx.get_eq_entry_rename _ (Fin.natAdd n j) (n + j.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega),
        Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := by omega),
        Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := by omega),
        Expr.rename_subst, Expr.subst_subst, Expr.wkN_eq_rename, Expr.subst_rename, Expr.subst_subst]
      congr 1; funext w
      by_cases hw : w.val < ι.nparams
      · have hw1 : w = Fin.castAdd j.val ⟨w.val, hw⟩ := Fin.ext rfl
        dsimp only [Subst.rename, Subst.comp]
        rw [hw1, Subst.liftN_castAdd, Subst.liftN_castAdd,
          Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_subst, Expr.rename_subst, Expr.subst_rename]
        have h1 : Subst.rename (Ren.wkN nIhs) (Subst.precomp (Subst.precomp (fieldToPubSubst (n := n) p) (Fin.castLE (Nat.add_le_add_left j.isLt.le n))) (Ren.wkN j.val)) = caseWk := by
          funext u; simp only [Subst.rename, Subst.precomp, Ren.wkN, Fin.val_castAdd, Fin.val_castLE,
            fieldToPubSubst, u.isLt, ↓reduceDIte, Expr.rename, caseWk]; rfl
        have h2 : Subst.precomp (Fin.append Subst.id fun prev : Fin j.val => pubFieldArgs (prev.castLE j.isLt.le)) (Ren.wkN j.val) = Subst.id := by
          funext u; simp only [Subst.precomp, Ren.wkN, Fin.append_left, Subst.id]
        rw [h1, h2, Expr.subst_id]
      · have hwf : w.val - ι.nparams < j.val := by have := w.isLt; omega
        have hw1 : w = Fin.natAdd ι.nparams ⟨w.val - ι.nparams, hwf⟩ := Fin.ext (by simp; omega)
        dsimp only [Subst.rename, Subst.comp]
        rw [hw1, Subst.liftN_var, Subst.liftN_var, Expr.subst, Expr.subst]
        simp only [Subst.precomp, Fin.val_castLE, Fin.val_natAdd, fieldToPubSubst,
          show ¬ (n + (w.val - ι.nparams) < n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
          Expr.rename, Fin.append_right, pubFieldArgs]
        rfl
    rwa [htyEq] at hv0
  have hstep1 := pi_apps_typed_open hΓCase hmw hxs1
  rw [Ctx.pi_subst, Ctx.ofTypes_substN] at hstep1
  -- Step 2: apply to `pubIhArgs`
  have hihTypeEq : ∀ k : Fin nIhs,
      ((allIhType E η ls (fun q => (ps q).subst caseWk) (fun t => (ms t).subst caseWk) s c (publicIhCoreIdx d s c k)).subst
          (fieldPermSubst (n := n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) p)).subst
        (Fin.append Subst.id pubFieldArgs) =
      (Γ ++ caseTele).get ⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + (publicIhCoreIdx d s c k).val,
        by have := (publicIhCoreIdx d s c k).isLt; omega⟩ := by
    intro k
    have hget : (Γ ++ caseTele).get ⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + (publicIhCoreIdx d s c k).val,
          by have := (publicIhCoreIdx d s c k).isLt; omega⟩ =
        (allIhType E η ls ps ms s c (publicIhCoreIdx d s c k)).wkN nIhs := by
      dsimp only [caseTele, Env.allCaseTele]
      rw [← Tele.append_assoc]
      have hidx : (⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + (publicIhCoreIdx d s c k).val,
            by have := (publicIhCoreIdx d s c k).isLt; omega⟩ :
            Var (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs)) =
          Fin.natAdd (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) (publicIhCoreIdx d s c k) := Fin.ext rfl
      rw [hidx]
      cases s with
      | inl s₀ => exact Ctx.get_append_ofTypes _ _ _
      | inr a => exact Ctx.get_append_ofTypes _ _ _
    rw [hget, ← allIhType_subst_gen, Expr.subst_subst, Expr.subst_subst, Expr.wkN_eq_subst]
    congr 1; funext v
    simp only [Subst.comp]
    by_cases hv : v.val < n
    · have hv1 : v = Fin.castAdd (ι.allCtorNrecFields s c) (Fin.castAdd (ι.allCtorNfields s c) ⟨v.val, hv⟩) := Fin.ext rfl
      rw [hv1, Subst.liftN_castAdd, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename,
        Expr.rename_rename, Expr.rename_subst]
      simp only [caseWk, Subst.comp, Subst.precomp, Ren.comp, Ren.wkN, Fin.val_castAdd, Expr.subst,
        fieldPermSubst, show v.val < n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs by omega,
        ↓reduceDIte]
      have hfa : (⟨v.val, by omega⟩ : Var (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + arity)) =
          Fin.castAdd arity ⟨v.val, by omega⟩ := Fin.ext rfl
      rw [hfa, Fin.append_left]; rfl
    · by_cases hf : v.val < n + ι.allCtorNfields s c
      · have hv1 : v = Fin.castAdd (ι.allCtorNrecFields s c) (Fin.natAdd n ⟨v.val - n, by omega⟩) := Fin.ext (by simp; omega)
        rw [hv1, Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename, Expr.rename, Expr.subst]
        simp only [Subst.comp, Ren.wkN, Fin.val_castAdd, Fin.val_natAdd, fieldPermSubst,
          show ¬ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + (v.val - n) < n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left]
        have hfa : (⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + (p.toLean ⟨v.val - n, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
            by have := (p.toLean ⟨v.val - n, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩ :
            Var (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + arity)) =
            Fin.natAdd (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs)
              (p.toLean ⟨v.val - n, by dsimp [arity, IndSig.allCtorArity]; omega⟩) := Fin.ext rfl
        rw [Expr.subst, hfa, Fin.append_right]
        dsimp only [pubFieldArgs]
        apply congrArg Expr.var; ext; simp only [p.right_inv, Fin.val_castAdd, Fin.val_natAdd]
      · have hv1 : v = Fin.natAdd (n + ι.allCtorNfields s c) ⟨v.val - (n + ι.allCtorNfields s c), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hv1, Subst.liftN_var, Expr.subst]
        have hnotlt : ¬ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + ι.allCtorNfields s c +
            (v.val - (n + ι.allCtorNfields s c)) < n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) := by omega
        simp only [Subst.comp, fieldPermSubst, Fin.val_natAdd, hnotlt, ↓reduceDIte]
        have hsub : n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + ι.allCtorNfields s c +
            (v.val - (n + ι.allCtorNfields s c)) - (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) =
            v.val - n := by omega
        have hfa : (⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs +
              (p.toLean ⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + ι.allCtorNfields s c +
                (v.val - (n + ι.allCtorNfields s c)) - (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs),
                by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
            by have := (p.toLean ⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + ι.allCtorNfields s c +
                (v.val - (n + ι.allCtorNfields s c)) - (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs),
                by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩ :
            Var (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs + arity)) =
            Fin.natAdd (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs)
              (p.toLean ⟨v.val - n, by dsimp [arity, IndSig.allCtorArity]; omega⟩) := by
          ext; simp [hsub]
        rw [Expr.subst, hfa, Fin.append_right]
        dsimp only [pubFieldArgs]
        apply congrArg Expr.var; ext; simp only [p.right_inv, Ren.wkN, Fin.val_castAdd, Fin.val_natAdd]; omega
  have hihFunEq : (fun i : Fin nIhs =>
        ((allIhType E η ls (fun q => (ps q).subst caseWk) (fun t => (ms t).subst caseWk) s c (publicIhCoreIdx d s c i)).subst
            (fieldPermSubst (n := n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) p)).subst
          (Fin.append Subst.id pubFieldArgs)) =
      (fun k : Fin nIhs => (Γ ++ caseTele).get
          ⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + (publicIhCoreIdx d s c k).val,
            by have := (publicIhCoreIdx d s c k).isLt; omega⟩) :=
    funext hihTypeEq
  have hstep1' := hstep1
  change E[Γ ++ caseTele] ⊢ minorWk.apps pubFieldArgs :
      (Ctx.ofTypes (fun i : Fin nIhs =>
        ((allIhType E η ls (fun q => (ps q).subst caseWk) (fun t => (ms t).subst caseWk) s c (publicIhCoreIdx d s c i)).subst
            (fieldPermSubst (n := n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs) p)).subst
          (Fin.append Subst.id pubFieldArgs))).pi _ at hstep1'
  rw [hihFunEq] at hstep1'
  have hys : ∀ k : Fin nIhs, E[Γ ++ caseTele] ⊢ pubIhArgs k :
      (Ctx.entry (Ctx.ofTypes fun k : Fin nIhs => (Γ ++ caseTele).get
          ⟨n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + (publicIhCoreIdx d s c k).val,
            by have := (publicIhCoreIdx d s c k).isLt; omega⟩)
        (Nat.le_add_right _ _) (Nat.add_lt_add_left k.isLt _)).subst
        (Fin.append Subst.id fun prev : Fin k.val => pubIhArgs (prev.castLE k.isLt.le)) := by
    intro k
    rw [Ctx.entry_ofTypes, Expr.wkN_subst_append, Expr.subst_id]
    exact hΓCase.var _
  have hstep2 := pi_apps_typed_open hΓCase hstep1' hys
  let m₀ := n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + nIhs
  have hcompAll : ∀ (e : Expr ζ ℓ n),
      ((((e.subst caseWk).wkN arity).wkN nIhs).subst
        (Subst.liftN (Fin.append Subst.id pubFieldArgs) nIhs)).subst (Fin.append Subst.id pubIhArgs) =
      ((e.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c)).wkN nIhs := by
    intro e
    rw [hwkEq e, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.subst_rename,
      Expr.subst_subst, Expr.subst_subst]
    congr 1; funext u
    simp only [Subst.comp, Subst.rename, Ren.comp, Ren.wkN, caseWk, Expr.rename, Expr.subst]
    rw [Subst.liftN_castAdd, Fin.append_left, Expr.wkN_eq_rename, Subst.id, Expr.rename, Expr.subst, Ren.wkN, Fin.append_left]
  have hvarPos : ∀ (pos : Fin arity),
      (Subst.liftN (Fin.append Subst.id pubFieldArgs) nIhs
          ⟨m₀ + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩).subst
        (Fin.append Subst.id pubIhArgs) =
      .var ⟨n + pos.val, by have := pos.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩ := by
    intro pos
    have hv1 : (⟨m₀ + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩ : Var (m₀ + arity + nIhs)) =
        Fin.castAdd nIhs (Fin.natAdd m₀ (p.toLean pos)) := Fin.ext rfl
    rw [hv1, Subst.liftN_castAdd, Fin.append_right, Expr.wkN_eq_rename, Expr.rename_subst]
    dsimp only [pubFieldArgs]
    rw [Expr.subst]
    simp only [Subst.precomp, Ren.wkN, Fin.append_left, Subst.id]
    apply congrArg Expr.var; ext; simp [p.right_inv]
  have hretMatch : E[Γ ++ caseTele] ⊢ (minorWk.apps pubFieldArgs).apps pubIhArgs : E.allCaseType η ls ps ms s c := by
    cases s with
    | inl s₀ =>
      simp only [Expr.subst, Expr.subst_apps, Env.allTargetIndex_subst] at hstep2
      have hwk' : ∀ e : Expr ζ ℓ n,
          ((e.wkN (ι.ctors s₀ c).nfields).wkN (ι.ctors s₀ c).nrecFields).wkN (ι.ctors s₀ c).nrecFields =
            e.subst caseWk := hwkEq
      have hordEq : ∀ f : Fin (ι.ctors s₀ c).nfields,
            (Subst.liftN (Fin.append Subst.id pubFieldArgs) (ι.allCtorNIhs (.inl s₀) c)
              ⟨n + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c + ι.allCtorNIhs (.inl s₀) c +
                ((d.ctorPerm (.inl s₀) c).toLean ⟨f.val, by have := f.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).val,
               by have := ((d.ctorPerm (.inl s₀) c).toLean ⟨f.val, by have := f.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).isLt; omega⟩).subst
              (Fin.append Subst.id pubIhArgs) = (ι.ctors s₀ c).caseOrdinary f := fun f => by
        rw [hvarPos ⟨f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩]
        simp only [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.wkN_eq_rename, Expr.rename, Ren.wkN]
        apply congrArg Expr.var; ext; simp
      have hrecEq : ∀ r : Fin (ι.ctors s₀ c).nrecFields,
            (Subst.liftN (Fin.append Subst.id pubFieldArgs) (ι.allCtorNIhs (.inl s₀) c)
              ⟨n + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c + ι.allCtorNIhs (.inl s₀) c +
                ((d.ctorPerm (.inl s₀) c).toLean ⟨ι.allCtorNfields (.inl s₀) c + r.val, by have := r.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).val,
               by have := ((d.ctorPerm (.inl s₀) c).toLean ⟨ι.allCtorNfields (.inl s₀) c + r.val, by have := r.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).isLt; omega⟩).subst
              (Fin.append Subst.id pubIhArgs) = (ι.ctors s₀ c).caseRecursive r := fun r => by
        rw [hvarPos ⟨(ι.ctors s₀ c).nfields + r.val, by have := r.isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩]
        simp only [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.wkN_eq_rename, Expr.rename, Ren.wkN]
        apply congrArg Expr.var; ext; simp; omega
      have hcpEq : (ι.ctors s₀ c).caseParams ps = fun p => (ps p).subst caseWk :=
        funext fun p => hwk' (ps p)
      simpa [caseTele, Env.allCaseTele, Env.allFieldTele, Env.allIhTele, Inductive.caseTele, Env.allCaseType_inl,
        Inductive.caseType, Inductive.motiveResult, Env.allTargetIndex,
        hcpEq, hwk', hordEq, hrecEq] using hstep2
    | inr a =>
      simp only [Expr.subst, Expr.subst_apps, Env.allTargetIndex_subst, Inductive.auxParams_subst] at hstep2
      have hwk' : ∀ e : Expr ζ ℓ n,
          ((e.wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields).wkN (ι.auxCtors a c).nIhs =
            e.subst caseWk := hwkEq
      have hcpEq : (ι.auxCtors a c).caseParams ps = fun p => (ps p).subst caseWk :=
        funext fun p => hwk' (ps p)
      have hordEq : ∀ f : Fin (((E.get η).block.auxSorts a).containerSig.ctors ((E.get η).block.auxSorts a).sort (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).nfields,
            (Subst.liftN (Fin.append Subst.id pubFieldArgs) (ι.allCtorNIhs (.inr a) c)
              ⟨n + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c + ι.allCtorNIhs (.inr a) c +
                ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by have := (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1).isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).val,
               by have := ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by have := (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1).isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩).isLt; omega⟩).subst
              (Fin.append Subst.id pubIhArgs) = (ι.auxCtors a c).caseOrdinary (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1) := fun f => by
        rw [hvarPos ⟨f.val, by have := (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1).isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields] at this ⊢; omega⟩]
        simp only [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary, Expr.wkN_eq_rename, Expr.rename, Ren.wkN]
        apply congrArg Expr.var; ext; simp
      have hrecEq : ∀ r : Fin (((E.get η).block.auxSorts a).containerSig.ctors ((E.get η).block.auxSorts a).sort (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).nrecFields,
            (Subst.liftN (Fin.append Subst.id pubFieldArgs) (ι.allCtorNIhs (.inr a) c)
              ⟨n + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c + ι.allCtorNIhs (.inr a) c +
                ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have := (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2).isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).val,
               by have := ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have := (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2).isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩).isLt; omega⟩).subst
              (Fin.append Subst.id pubIhArgs) = (ι.auxCtors a c).caseRecursive (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2) := fun r => by
        rw [hvarPos ⟨(ι.auxCtors a c).ctorNfields + r.val, by have := (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2).isLt; dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩]
        simp only [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive, Expr.wkN_eq_rename, Expr.rename, Ren.wkN]
        apply congrArg Expr.var; ext; simp; omega
      simpa [Env.allCaseType, Inductive.motiveResult, Inductive.auxCtorTerm, Env.allTargetIndex,
        hcpEq, hwk', hordEq, hrecEq] using hstep2
  exact Ctx.lam_congr hΓCase hretMatch

private theorem get_cases_irrel {a b c e : Nat} (Q : Ctx ζ ℓ 0 a) (PC PC' : Ctx ζ ℓ a b)
    (AC AC' : Ctx ζ ℓ b c) (IT : Ctx ζ ℓ c e) (m : Expr ζ ℓ e)
    (v : Var (e + 1)) (hv : v.val < a ∨ c ≤ v.val) :
    ((Q ++ PC ++ AC ++ IT).snoc m).get v = ((Q ++ PC' ++ AC' ++ IT).snoc m).get v := by
  have hab : a ≤ b := Tele.le PC
  have hbc : b ≤ c := Tele.le AC
  have hce : c ≤ e := Tele.le IT
  by_cases hl : v.val = e
  · have hv' : v = Fin.last e := Fin.ext hl
    rw [hv', Ctx.get_last, Ctx.get_last]
  · rw [Ctx.get_eq_entry_rename _ v v.val v.isLt rfl, Ctx.get_eq_entry_rename _ v v.val v.isLt rfl]
    have hlt : v.val < e := by have := v.isLt; omega
    rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt, Ctx.entry_snoc_of_lt _ _ _ _ hlt]
    rcases hv with hv | hv
    · rw [Ctx.entry_append_left _ IT _ (by omega) (by omega), Ctx.entry_append_left _ AC _ (by omega) (by omega),
        Ctx.entry_append_left _ PC _ (by omega) (by omega), Ctx.entry_append_left _ IT _ (by omega) (by omega),
        Ctx.entry_append_left _ AC' _ (by omega) (by omega), Ctx.entry_append_left _ PC' _ (by omega) (by omega)]
    · rw [Ctx.entry_append_right _ IT _ hv hlt, Ctx.entry_append_right _ IT _ hv hlt]

/-- **Public recursor telescope well-formedness (primary AND auxiliary, arbitrary `ι.nnested`).** -/
theorem publicRecrTele_wf {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hB : InductiveWF E η) (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η)
    (hrfe : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), RowFieldExchange E η d t c) :
    TeleWF E (fun _ => True) .nil (publicRecrTele E η s ls l d) := by
  have hpsTele : TeleWF E (fun _ => True) .nil (E.get η).block.params{ls} := by
    simpa using hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓparams : E[(E.get η).block.params{ls}] ⊢ ok := by
    simpa using hpsTele.appendCtxWF .nil
  have hparamVars (q : Fin ι.nparams) :
      E[(E.get η).block.params{ls}] ⊢ Expr.var q : (E.get η).block.paramType ls Expr.var q := by
    simpa using hΓparams.var q
  have hms₁ : TeleWF E (fun _ => True) (E.get η).block.params{ls} (E.primaryMotiveBinders η ls l) := by
    apply TeleWF.ofTypes; intro s₀
    have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inl s₀) hΓparams hparamVars).appendCtxWF hΓparams)
      (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓms₁ := hms₁.appendCtxWF hΓparams
  have hparamMs₁ (q : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l] ⊢
        Expr.var (q.castAdd ι.nsorts) :
        (E.get η).block.paramType ls (fun q => Expr.var (q.castAdd ι.nsorts)) q := by
    simpa using (hparamVars q).wkN (Δ := E.primaryMotiveBinders η ls l)
  have hms₂ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l)
      (E.auxMotiveBinders η ls l) := by
    apply TeleWF.ofTypes; intro a
    have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inr a) hΓms₁ hparamMs₁).appendCtxWF hΓms₁)
      (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓmotives := hms₂.appendCtxWF hΓms₁
  have hparamMotives (q : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢
        Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested) :
        (E.get η).block.paramType ls (fun q => Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested)) q := by
    simpa using (hparamMs₁ q).wkN (Δ := E.auxMotiveBinders η ls l)
  have hmotiveVars (t : ι.SortIdx) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢
        (match t with
          | .inl s₀ => Expr.var ((s₀.natAdd ι.nparams).castAdd ι.nnested)
          | .inr a => Expr.var (a.natAdd (ι.nparams + ι.nsorts))) :
        E.allMotiveType η ls (fun q => Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested)) l t := by
    cases t with
    | inl s₀ =>
      have hv := (hΓms₁.var (Fin.natAdd ι.nparams s₀)).wkN (Δ := E.auxMotiveBinders η ls l)
      simpa [Env.primaryMotiveBinders] using hv
    | inr a =>
      have hv := hΓmotives.var (Fin.natAdd (ι.nparams + ι.nsorts) a)
      simpa [Env.auxMotiveBinders] using hv
  have hmins₁ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l)
      (publicPrimaryCaseBinders E η ls d) := by
    apply TeleWF.ofTypes; intro tag
    obtain ⟨⟨s₀, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.nctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    have ⟨v, ht⟩ := publicCaseType_isType hB d (.inl s₀) c (hrfe (.inl s₀) c) hΓmotives hparamMotives hmotiveVars
    rw [Fin.decodeSigma_encodeSigma]
    exact ⟨v, trivial, ht⟩
  have hΓcases₁ := hmins₁.appendCtxWF hΓmotives
  have hparamCases₁ (q : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d] ⊢
        Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)) :
        (E.get η).block.paramType ls
          (fun q => Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) q := by
    simpa using (hparamMotives q).wkN (Δ := publicPrimaryCaseBinders E η ls d)
  have hmotiveCases₁ (t : ι.SortIdx) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d] ⊢
        (match t with
          | .inl s₀ => Expr.var (((s₀.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
          | .inr a => Expr.var ((a.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors))) :
        E.allMotiveType η ls
          (fun q => Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) l t := by
    have h := (hmotiveVars t).wkN (Δ := publicPrimaryCaseBinders E η ls d)
    cases t <;> simpa using h
  have hmins₂ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d)
      (publicAuxCaseBinders E η ls d) := by
    apply TeleWF.ofTypes; intro tag
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.auxNctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    have ⟨v, ht⟩ := publicCaseType_isType hB d (.inr a) c (hrfe (.inr a) c) hΓcases₁ hparamCases₁ hmotiveCases₁
    rw [Fin.decodeSigma_encodeSigma]
    exact ⟨v, trivial, ht⟩
  have hΓcases := hmins₂.appendCtxWF hΓcases₁
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  have hparamCases (q : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d] ⊢
        ps q : (E.get η).block.paramType ls ps q := by
    simpa [ps, Fin.castAdd, Fin.castLE] using (hparamCases₁ q).wkN (Δ := publicAuxCaseBinders E η ls d)
  have his := hB.allIndexTele s hparamCases
  have hΓindices := his.appendCtxWF hΓcases
  have hparamIndices (q : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d ++
          E.allIndexTele η ls s ps] ⊢ (ps q).wkN (ι.allNindices s) :
        (E.get η).block.paramType ls (fun q => (ps q).wkN (ι.allNindices s)) q := by
    simpa using (hparamCases q).wkN
  have hindexVars (i : Fin (ι.allNindices s)) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d ++
          E.allIndexTele η ls s ps] ⊢ Expr.var ⟨ι.casesEnd + i.val, by omega⟩ :
        E.allIndexType η ls s (fun q => (ps q).wkN (ι.allNindices s))
          (fun i => Expr.var ⟨ι.casesEnd + i.val, by omega⟩) i := by
    have hv := hΓindices.var (Fin.natAdd ι.casesEnd i)
    rw [Env.allIndexTele_get] at hv
    simpa [Fin.natAdd] using hv
  have hmaj := hB.sortType_congr s hparamIndices hindexVars
  have h1 := hpsTele.append (by simpa using hms₁)
  have h2 := h1.append (by simpa using hms₂)
  have h3 := h2.append (by simpa using hmins₁)
  have h4 := h3.append (by simpa using hmins₂)
  have h5 := h4.append (by simpa using his)
  exact .snoc h5 ⟨E.viewLevel η ls s, trivial, by simpa [ps] using hmaj⟩

/-- Lookup of a case binder (primary OR auxiliary) inside `publicRecrTele`. -/
theorem publicRecrTele_get_case {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRecrTele E η s ls l d).get (IndSig.RecrBinder.case (s := s) t c).resolve =
      publicCaseType E η ls
        (fun q => .var (IndSig.RecrBinder.param (s := s) q).resolve)
        (fun t' => .var (IndSig.RecrBinder.motive (s := s) t').resolve) d t c := by
  let v := (IndSig.RecrBinder.case (s := s) t c).resolve
  have hvLt : v.val < ι.casesEnd := by
    cases t with
    | inl s₀ =>
      have := (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt
      simp only [v, IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
    | inr a =>
      have := (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt
      simp only [v, IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
  rw [Ctx.get_eq_entry_rename _ v v.val v.isLt rfl]
  unfold publicRecrTele
  rw [Ctx.entry_snoc_of_lt _ _ _ _ (by have := v.isLt; dsimp [IndSig.recrEnd] at *; omega),
    Ctx.entry_append_left _ _ (Nat.zero_le _) hvLt]
  cases t with
  | inl s₀ =>
    have htag := (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt
    have hvLt1 : v.val < ι.motivesEnd + Fin.sum ι.nctors := by
      simp only [v, IndSig.RecrBinder.resolve, IndSig.motivesEnd, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
    have hvGe1 : ι.motivesEnd ≤ v.val := by
      simp only [v, IndSig.RecrBinder.resolve, IndSig.motivesEnd, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
    rw [Ctx.entry_append_left _ _ (Nat.zero_le _) hvLt1,
      Ctx.entry_append_right _ _ (Nat.zero_le _) hvGe1 hvLt1]
    unfold publicPrimaryCaseBinders
    have htagEq : v.val - ι.motivesEnd = (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val := by
      simp only [v, IndSig.RecrBinder.resolve, IndSig.motivesEnd, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
    have hvEq : ι.motivesEnd + (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val = v.val := by omega
    have h1 := Ctx.entry_ofTypes
      (fun tag : Fin (Fin.sum ι.nctors) =>
        let ⟨s₁, c₁⟩ := Fin.decodeSigma ι.nctors tag
        publicCaseType E η ls
          (fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested))
          (fun | .inl t => .var ((t.natAdd ι.nparams).castAdd ι.nnested)
               | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts)))
          d (.inl s₁) c₁)
      (Fin.encodeSigma ι.nctors ⟨s₀, c⟩)
    rw [Fin.decodeSigma_encodeSigma] at h1
    have hcast : ∀ {p₁ p₂ : Nat} (hp : p₁ = p₂) (h1 : ι.motivesEnd ≤ p₁) (h2 : p₁ < ι.motivesEnd + Fin.sum ι.nctors),
        Ctx.entry (publicPrimaryCaseBinders E η ls d) (p := p₂) (hp ▸ h1) (hp ▸ h2) =
        (Ctx.entry (publicPrimaryCaseBinders E η ls d) (p := p₁) h1 h2).rename (Fin.cast hp) := by
      intro _ _ hp _ _; subst hp; rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]
    have hent := (hcast hvEq (Nat.le_add_right _ _) (Nat.add_lt_add_left htag _)).trans
      (congrArg (Expr.rename (Fin.cast hvEq)) h1)
    dsimp only [publicPrimaryCaseBinders] at hent
    rw [hent, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename, ← Expr.subst_vars, publicCaseType_subst_gen]
    congr 1
    funext t'; cases t' <;> (apply congrArg Expr.var; ext; simp [Ren.comp, Ren.wkN, IndSig.RecrBinder.resolve])
  | inr a =>
    have htag := (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt
    have hvGe1 : ι.motivesEnd + Fin.sum ι.nctors ≤ v.val := by
      simp only [v, IndSig.RecrBinder.resolve, IndSig.motivesEnd, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
    rw [Ctx.entry_append_right _ _ (Nat.zero_le _) hvGe1 hvLt]
    unfold publicAuxCaseBinders
    have htagEq : v.val - (ι.motivesEnd + Fin.sum ι.nctors) = (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val := by
      simp only [v, IndSig.RecrBinder.resolve, IndSig.motivesEnd, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
    have hvEq : ι.motivesEnd + Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val = v.val := by omega
    have h1 := Ctx.entry_ofTypes
      (fun tag : Fin (Fin.sum ι.auxNctors) =>
        let ⟨a₁, c₁⟩ := Fin.decodeSigma ι.auxNctors tag
        publicCaseType E η ls
          (fun p => .var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)))
          (fun | .inl t => .var (((t.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
               | .inr b => .var ((b.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors)))
          d (.inr a₁) c₁)
      (Fin.encodeSigma ι.auxNctors ⟨a, c⟩)
    rw [Fin.decodeSigma_encodeSigma] at h1
    have hcast : ∀ {p₁ p₂ : Nat} (hp : p₁ = p₂) (h1 : ι.motivesEnd + Fin.sum ι.nctors ≤ p₁) (h2 : p₁ < ι.casesEnd),
        Ctx.entry (publicAuxCaseBinders E η ls d) (p := p₂) (hp ▸ h1) (hp ▸ h2) =
        (Ctx.entry (publicAuxCaseBinders E η ls d) (p := p₁) h1 h2).rename (Fin.cast hp) := by
      intro _ _ hp _ _; subst hp; rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]
    have hent := (hcast hvEq (Nat.le_add_right _ _) (by dsimp [IndSig.casesEnd]; omega)).trans
      (congrArg (Expr.rename (Fin.cast hvEq)) h1)
    dsimp only [publicAuxCaseBinders] at hent
    rw [hent, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename, ← Expr.subst_vars, publicCaseType_subst_gen]
    congr 1
    funext t'; cases t' <;> (apply congrArg Expr.var; ext; simp [Ren.comp, Ren.wkN, IndSig.RecrBinder.resolve])

/-- **Public recursor head well-formedness (primary AND auxiliary, arbitrary `ι.nnested`).** -/
theorem recrHeadSpecWithPerm_wf {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (hE : EnvWF E) (hallow : (E.get η).block.RecAllowed ls l)
    (hrfe : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), RowFieldExchange E η d t c) :
    let H := recrHeadSpecWithPerm E η s ls l d
    (E[H.tele] ⊢ ok) ∧ (E[H.tele] ⊢ H.body : H.ret) := by
  intro H
  have hB := hE.inductiveWF η
  have hTele : E[publicRecrTele E η s ls l d] ⊢ ok := by
    simpa using (publicRecrTele_wf hB s ls l d hrfe).appendCtxWF .nil
  refine ⟨hTele, ?_⟩
  obtain ⟨-, hBody⟩ := recrHeadSpec_wf (s := s) (ls := ls) (l := l) hE hallow
  let psV : Fin ι.nparams → Expr ζ ℓ (ι.recrEnd s) := fun q => .var (IndSig.RecrBinder.param (s := s) q).resolve
  let msV : ι.SortIdx → Expr ζ ℓ (ι.recrEnd s) := fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve
  let isV : Fin (ι.allNindices s) → Expr ζ ℓ (ι.recrEnd s) := fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve
  let majV : Expr ζ ℓ (ι.recrEnd s) := .var (IndSig.RecrBinder.major (s := s)).resolve
  let adapt (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ (ι.recrEnd s) :=
    let base := ι.recrEnd s
    let arity := ι.allCtorArity t c
    let nIhs := ι.allCtorNIhs t c
    let caseTele := E.allCaseTele η ls psV msV t c
    let minorVar : Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      .var ⟨(IndSig.RecrBinder.case (s := s) t c).resolve.val, by
        have h := (IndSig.RecrBinder.case (s := s) t c).resolve.isLt; omega⟩
    let p := d.ctorPerm t c
    let pubFieldArgs : Fin arity → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun j =>
        let pos := p.toMeta j
        .var ⟨base + pos.val, by have := pos.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩
    let pubIhArgs : Fin nIhs → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun k =>
        let coreIdx := publicIhCoreIdx d t c k
        .var ⟨base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + coreIdx.val,
          by have := coreIdx.isLt; omega⟩
    caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)
  have hshared : ∀ b : IndSig.RecrBinder ι s, (∀ t c, b ≠ .case t c) →
      E[publicRecrTele E η s ls l d] ⊢ .var b.resolve : E.recrBinderType η ls l psV msV isV b := by
    intro b hb
    have hv := hTele.var b.resolve
    have hirr : Ctx.get b.resolve (publicRecrTele E η s ls l d) = Ctx.get b.resolve (E.allRecrTele η s ls l) := by
      dsimp only [publicRecrTele, Env.allRecrTele]
      apply get_cases_irrel
      cases b with
      | param q => left; simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]; omega
      | motive t =>
        left
        cases t with
        | inl t => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]; omega
        | inr a => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
      | case t c => exact absurd rfl (hb t c)
      | index i => right; simp [IndSig.RecrBinder.resolve]
      | major => right; simp [IndSig.RecrBinder.resolve]
    have hcan := E.allRecrTele_get_subst η ls l psV msV (fun t c => .var (IndSig.RecrBinder.case (s := s) t c).resolve)
      isV majV b
    rw [Inductive.recrSubst_vars, Expr.subst_id] at hcan
    rwa [hirr, hcan] at hv
  have hpsT : ∀ q, E[publicRecrTele E η s ls l d] ⊢ psV q : (E.get η).block.paramType ls psV q :=
    fun q => hshared (.param q) (fun _ _ h => by cases h)
  have hmsT : ∀ t, E[publicRecrTele E η s ls l d] ⊢ msV t : E.allMotiveType η ls psV l t :=
    fun t => hshared (.motive t) (fun _ _ h => by cases h)
  have hcase : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      E[publicRecrTele E η s ls l d] ⊢ adapt t c : E.allCaseFnType η ls psV msV t c := by
    intro t c
    have hm : E[publicRecrTele E η s ls l d] ⊢ .var (IndSig.RecrBinder.case (s := s) t c).resolve :
        publicCaseType E η ls psV msV d t c := by
      have hv := hTele.var (IndSig.RecrBinder.case (s := s) t c).resolve
      rwa [publicRecrTele_get_case s ls l d t c] at hv
    have had := publicMinor_adapt_typed hB d t c (hrfe t c) hTele hpsT hmsT hm
    have hwk : (((Expr.var (ζ := ζ) (ℓ := ℓ) (IndSig.RecrBinder.case (s := s) t c).resolve).wkN (ι.allCtorNfields t c)).wkN (ι.allCtorNrecFields t c)).wkN (ι.allCtorNIhs t c) =
        Expr.var ⟨(IndSig.RecrBinder.case (s := s) t c).resolve.val, by have := (IndSig.RecrBinder.case (s := s) t c).resolve.isLt; omega⟩ := by
      simp only [Expr.wkN_eq_rename, Expr.rename, Ren.wkN]; rfl
    dsimp only at had
    rw [hwk] at had
    exact had
  have hσ : E[publicRecrTele E η s ls l d] ⊢ Inductive.recrSubst psV msV adapt isV majV ⊣
      E.allRecrTele η s ls l := by
    intro v
    obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
    rw [E.allRecrTele_get_subst η ls l psV msV adapt isV majV b]
    cases b with
    | param q => rw [Inductive.recrSubst_param]; exact hshared (.param q) (fun _ _ h => by cases h)
    | motive t => rw [Inductive.recrSubst_motive]; exact hshared (.motive t) (fun _ _ h => by cases h)
    | case t c => rw [Inductive.recrSubst_case]; exact hcase t c
    | index i => rw [Inductive.recrSubst_index]; exact hshared (.index i) (fun _ _ h => by cases h)
    | major => rw [Inductive.recrSubst_major]; exact hshared .major (fun _ _ h => by cases h)
  have hsub := hBody.substitution hσ
  change E[publicRecrTele E η s ls l d] ⊢ Expr.recr η s ls l psV msV adapt isV majV : ι.recrBody s
  have hp := fun i => Inductive.recrSubst_param psV msV adapt isV majV i
  have hi := fun i => Inductive.recrSubst_index psV msV adapt isV majV i
  have hj := Inductive.recrSubst_major psV msV adapt isV majV
  have hm := fun t => Inductive.recrSubst_motive psV msV adapt isV majV t
  convert hsub using 1
  · simp only [recrHeadSpec, Expr.subst, hp, hi, hj, hm, Inductive.recrSubst_case]
  · simp only [recrHeadSpec, Expr.subst, hp, hi, hj, hm, Inductive.recrSubst_case]
  · simp only [recrHeadSpec, IndSig.recrBody, Inductive.motiveResult_subst, Expr.subst, hi, hj, hm]
    rfl

theorem recrHeadSpecWithPerm_term_hasType {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (hE : EnvWF E) (hallow : (E.get η).block.RecAllowed ls l)
    (hrfe : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), RowFieldExchange E η d t c) :
    let H := recrHeadSpecWithPerm E η s ls l d
    E[.nil] ⊢ H.term : H.type := by
  have ⟨hTele, hBody⟩ := recrHeadSpecWithPerm_wf s ls l d hE hallow hrfe
  have h := (recrHeadSpecWithPerm E η s ls l d).term_hasType hTele hBody (Γ := .nil)
  have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun x => Fin.elim0 x
  simpa [Expr.wkClosed_eq_rename, hid, Expr.rename_id] using h

theorem recrHeadSpecWithPerm_type_isType {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (hE : EnvWF E) (hallow : (E.get η).block.RecAllowed ls l)
    (hrfe : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), RowFieldExchange E η d t c) :
    ∃ v, E[.nil] ⊢ (recrHeadSpecWithPerm E η s ls l d).type : .sort v := by
  have ⟨hTele, hBody⟩ := recrHeadSpecWithPerm_wf s ls l d hE hallow hrfe
  obtain ⟨u, hret⟩ := hBody.regular
  exact Ctx.pi_isType (Γ := .nil) (by simpa using hTele) (by simpa using hret)

/-! ### 3. Public-order rule redex typing and iota + adapter β-reduction -/

/-- Well-formedness of `publicRuleRedexCtx` and typing of all its variable families. -/
theorem publicRuleRedexCtx_wf {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t))
    (hE : EnvWF E)
    (hrfe : ∀ (t' : ι.SortIdx) (c' : Fin (ι.allNctors t')), RowFieldExchange E η d t' c') :
    E[publicRuleRedexCtx E η ls l d t c] ⊢ ok := by
  have hB := hE.inductiveWF η
  have hTele := publicRecrTele_wf hB t ls l d hrfe
  have hΓRec := hTele.appendCtxWF .nil
  -- Prefix up to `ι.casesEnd`:
  let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
    (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
      publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
  have hΓPref : E[prefixCtx] ⊢ ok := by
    have h1 : E[prefixCtx ++ E.allIndexTele η ls t
        (fun q => .var (q.castLE (m := ι.casesEnd) (by unfold IndSig.casesEnd IndSig.motivesEnd; omega)))] ⊢ ok := by
      cases hΓRec with
      | snoc h _ =>
        change E[(Tele.nil : Ctx ζ ℓ 0 0) ++ (prefixCtx ++ E.allIndexTele η ls t
          (fun q => .var (q.castLE (m := ι.casesEnd) (by unfold IndSig.casesEnd IndSig.motivesEnd; omega))))] ⊢ ok at h
        rw [Tele.nil_append] at h
        exact h
    exact ctxWF_prefix_of_append h1
  have hpsPref : ∀ q : Fin ι.nparams, E[prefixCtx] ⊢
      (.var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)) : Expr ζ ℓ ι.casesEnd) :
      (E.get η).block.paramType ls (fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))) q := by
    intro q
    have hv := hΓPref.var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    have hget : prefixCtx.get (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)) =
        (E.get η).block.paramType ls (fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))) q := by
      unfold Inductive.paramType
      rw [Ctx.get_eq_entry_rename _ _ q.val (by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) (by simp)]
      dsimp only [prefixCtx]
      have hq1 : q.val < ι.nparams := q.isLt
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) (by dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) hq1,
        Ctx.entry_instL, ← Expr.subst_vars]
      congr 1
    rwa [hget] at hv
  exact (rowFieldExchange_subst t c (hrfe t c) hΓPref hpsPref).1

/-- Core iota IH term for primary or auxiliary constructor `(t, c)` at index `f`. -/
def allCoreIotaIH {E : Env ζ} {ι : IndSig} (η : Head ζ (.inductive ι))
    {n : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (mins : (t' : ι.SortIdx) → Fin (ι.allNctors t') → Expr ζ ℓ n)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t))
    (fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ n)
    (f : Fin (ι.allCtorNIhs t c)) : Expr ζ ℓ n :=
  match t, c, fds, recFds, f with
  | .inl s, c, fds, recFds, f => ((E.get η).block.ctors s c).iotaIH η ls l ps ms mins fds recFds f
  | .inr a, c, fds, recFds, f => (((E.get η).block.auxSorts a).ctors c).iotaIH η ls l ps ms mins fds recFds f

/-- **Saturated redex typing + iota + adapter β-reduction (`publicRule_beta_iota`):**
In `publicRuleRedexCtx E η ls l d t c`, `publicRuleSaturatedRedex E η ls l d t c` has type
`publicRuleRedexRet E η ls d t c` and is definitionally equal to `(minorVar.apps pubFieldVars).apps coreIhs`
(with `coreIhs` ordered by `publicIhCoreIdx d t c`). Works for both primary and auxiliary constructors. -/
theorem publicRule_beta_iota {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t))
    (hE : EnvWF E) (hallow : (E.get η).block.RecAllowed ls l)
    (hrfe : ∀ (t' : ι.SortIdx) (c' : Fin (ι.allNctors t')), RowFieldExchange E η d t' c') :
    let Γ := publicRuleRedexCtx E η ls l d t c
    let arity := ι.allCtorArity t c
    let nIhs := ι.allCtorNIhs t c
    let p := d.ctorPerm t c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let ms' : ι.SortIdx → Expr ζ ℓ (ι.casesEnd + arity) := fun
      | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let is := fun i => E.allTargetIndex η ls ps' t c fds i
    let ctorApp : Expr ζ ℓ (ι.casesEnd + arity) :=
      match t, c, fds, recFds with
      | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
      | .inr a, c, fds, recFds =>
        let B := (E.get η).block; let aux := B.auxSorts a; let h := aux.ctorArity_eq c
        .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
          (B.auxLevels a ls) (B.auxParams η a ls ps')
          (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
    let prefixVars : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity) := fun v => .var ⟨v.val, by omega⟩
    let args : Fin (ι.recrEnd t) → Expr ζ ℓ (ι.casesEnd + arity) := Fin.snoc (Fin.append prefixVars is) ctorApp
    let adaptMins : (t' : ι.SortIdx) → Fin (ι.allNctors t') → Expr ζ ℓ (ι.casesEnd + arity) := fun t' c₁ =>
      let nIhs₁ := ι.allCtorNIhs t' c₁
      let caseTele := E.allCaseTele η ls
        (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
        (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve) t' c₁
      let minorVar₁ : Expr ζ ℓ (ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
        .var ⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val,
          by have h := (IndSig.RecrBinder.case (s := t) t' c₁).resolve.isLt; omega⟩
      let pubFieldArgs₁ : Fin (ι.allCtorArity t' c₁) → Expr ζ ℓ (ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
        fun j => .var ⟨ι.recrEnd t + ((d.ctorPerm t' c₁).toMeta j).val,
          by have := ((d.ctorPerm t' c₁).toMeta j).isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
      let pubIhArgs₁ : Fin nIhs₁ → Expr ζ ℓ (ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
        fun k => .var ⟨ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k).val,
          by have := (publicIhCoreIdx d t' c₁ k).isLt; omega⟩
      (caseTele.lam ((minorVar₁.apps pubFieldArgs₁).apps pubIhArgs₁)).subst args
    let minorVar : Expr ζ ℓ (ι.casesEnd + arity) :=
      .var ⟨(IndSig.RecrBinder.case (s := t) t c).resolve.val, by
        cases t with
        | inl s₀ => have := (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
        | inr a => have := (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let pubFieldVars : Fin arity → Expr ζ ℓ (ι.casesEnd + arity) := fun j => .var ⟨ι.casesEnd + j.val, by omega⟩
    let coreIhs : Fin nIhs → Expr ζ ℓ (ι.casesEnd + arity) := fun k =>
      allCoreIotaIH (E := E) η ls l ps' ms' adaptMins t c fds recFds (publicIhCoreIdx d t c k)
    (E[Γ] ⊢ publicRuleSaturatedRedex E η ls l d t c : publicRuleRedexRet E η ls d t c) ∧
    (E[Γ] ⊢ publicRuleSaturatedRedex E η ls l d t c ≡
      (minorVar.apps pubFieldVars).apps coreIhs : publicRuleRedexRet E η ls d t c) := by
  intro Γ arity nIhs p ps' ms' fds recFds is ctorApp prefixVars args adaptMins minorVar pubFieldVars coreIhs
  have hB := hE.inductiveWF η
  have hΓ : E[Γ] ⊢ ok := publicRuleRedexCtx_wf ls l d t c hE hrfe
  -- Build prefix context and `fieldPermSubst` into `prefixCtx ++ allFieldTele`:
  let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
    (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
      publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
  have hΓPref : E[prefixCtx] ⊢ ok := ctxWF_prefix_of_append hΓ
  let psPref : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  have hpsPref : ∀ q, E[prefixCtx] ⊢ psPref q : (E.get η).block.paramType ls psPref q := by
    intro q
    have hv := hΓPref.var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    have hget : prefixCtx.get (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)) =
        (E.get η).block.paramType ls psPref q := by
      unfold Inductive.paramType
      rw [Ctx.get_eq_entry_rename _ _ q.val (by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) (by simp)]
      dsimp only [prefixCtx]
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Ctx.entry_instL, ← Expr.subst_vars]
      congr 1
    rwa [hget] at hv
  have ⟨_, hToPos, _⟩ := rowFieldExchange_subst t c (hrfe t c) hΓPref hpsPref
  -- Build `SubstWF` for `args` into `publicRecrTele E η t ls l d`:
  let H := recrHeadSpecWithPerm E η t ls l d
  have ⟨hHtele, hHbody⟩ := recrHeadSpecWithPerm_wf t ls l d hE hallow hrfe
  have hArgParam : ∀ q : Fin ι.nparams, args (IndSig.RecrBinder.param (s := t) q).resolve = ps' q := by
    intro q
    have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
    have h1 : (IndSig.RecrBinder.param (s := t) q).resolve =
        Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨q.val, hlt⟩) := by ext; simp [IndSig.RecrBinder.resolve]
    rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
  have hArgMotive : ∀ t' : ι.SortIdx, args (IndSig.RecrBinder.motive (s := t) t').resolve = ms' t' := by
    intro t'; cases t' with
    | inl s₀ =>
      have hlt : ι.nparams + s₀.val < ι.casesEnd := by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h1 : (IndSig.RecrBinder.motive (s := t) (.inl s₀)).resolve =
          Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨ι.nparams + s₀.val, hlt⟩) := by ext; simp [IndSig.RecrBinder.resolve]
      rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
    | inr a =>
      have hlt : ι.nparams + ι.nsorts + a.val < ι.casesEnd := by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h1 : (IndSig.RecrBinder.motive (s := t) (.inr a)).resolve =
          Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨ι.nparams + ι.nsorts + a.val, hlt⟩) := by ext; simp [IndSig.RecrBinder.resolve]
      rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
  have hArgIndex : ∀ i : Fin (ι.allNindices t), args (IndSig.RecrBinder.index (s := t) i).resolve = is i := by
    intro i
    have h1 : (IndSig.RecrBinder.index (s := t) i).resolve = Fin.castSucc (Fin.natAdd ι.casesEnd i) := by
      ext; simp [IndSig.RecrBinder.resolve]
    rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_right]
  have hArgMajor : args (IndSig.RecrBinder.major (s := t)).resolve = ctorApp := by
    have h1 : (IndSig.RecrBinder.major (s := t)).resolve = Fin.last (ι.casesEnd + ι.allNindices t) := by
      ext; simp [IndSig.RecrBinder.resolve]
    rw [h1]; dsimp only [args]; rw [Fin.snoc_last]
  have hPrefSub : E[Γ] ⊢ prefixVars ⊣ prefixCtx := by
    intro v
    have hv := hΓ.var ⟨v.val, by omega⟩
    have hget : Γ.get ⟨v.val, by omega⟩ = (prefixCtx.get v).subst prefixVars := by
      dsimp only [Γ, publicRuleRedexCtx]
      conv_lhs => rw [Ctx.get_eq_entry_rename _ _ v.val (by omega) (by simp),
        Ctx.entry_append_left _ _ (Nat.zero_le _) v.isLt]
      rw [Ctx.get_eq_entry_rename _ v v.val v.isLt rfl,
        Expr.rename_subst, ← Expr.subst_vars]
      congr 1
    rwa [hget] at hv
  -- Typing of `ps'`, `ms'`, `fds`, `recFds`, `is`, `ctorApp`, and `args ⊣ H.tele`:
  have hps' : ∀ q, E[Γ] ⊢ ps' q : (E.get η).block.paramType ls ps' q := fun q => by
    have h := (hpsPref q).substitution hPrefSub
    simpa [Inductive.paramType_subst, psPref, prefixVars, ps'] using h
  have hms' : ∀ t', E[Γ] ⊢ ms' t' : E.allMotiveType η ls ps' l t' := by
    intro t'
    have hgetH : H.tele.get (IndSig.RecrBinder.motive (s := t) t').resolve =
        E.allMotiveType η ls (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve) l t' := by
      have hirr : H.tele.get (IndSig.RecrBinder.motive (s := t) t').resolve =
          (E.allRecrTele η t ls l).get (IndSig.RecrBinder.motive (s := t) t').resolve := by
        dsimp only [H, recrHeadSpecWithPerm, publicRecrTele, Env.allRecrTele]
        apply get_cases_irrel; left
        cases t' with
        | inl s₀ => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]; omega
        | inr a => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
      rw [hirr]
      have hcan := E.allRecrTele_get_subst η ls l (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
        (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve)
        (fun t'' c₁ => .var (IndSig.RecrBinder.case (s := t) t'' c₁).resolve)
        (fun i => .var (IndSig.RecrBinder.index (s := t) i).resolve)
        (.var (IndSig.RecrBinder.major (s := t)).resolve) (.motive t')
      rw [Inductive.recrSubst_vars, Expr.subst_id] at hcan
      exact hcan
    have hmLt : (IndSig.RecrBinder.motive (s := t) t').resolve.val < ι.casesEnd := by
      cases t' with
      | inl s₀ => have := s₀.isLt; simp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
      | inr a => have := a.isLt; simp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
    have hv := hΓ.var ⟨(IndSig.RecrBinder.motive (s := t) t').resolve.val, by omega⟩
    have hgetEq : Γ.get ⟨(IndSig.RecrBinder.motive (s := t) t').resolve.val, by omega⟩ =
        (H.tele.get (IndSig.RecrBinder.motive (s := t) t').resolve).subst args := by
      dsimp only [Γ, publicRuleRedexCtx, H, recrHeadSpecWithPerm, publicRecrTele]
      conv_lhs => rw [Ctx.get_eq_entry_rename _ _ (IndSig.RecrBinder.motive (s := t) t').resolve.val (by omega) (by simp),
        Ctx.entry_append_left _ _ (Nat.zero_le _) hmLt]
      rw [Ctx.get_eq_entry_rename _ (IndSig.RecrBinder.motive (s := t) t').resolve _ (by have := (IndSig.RecrBinder.motive (s := t) t').resolve.isLt; omega) rfl,
        Ctx.entry_snoc_of_lt _ _ _ _ (by omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) hmLt, Expr.rename_subst, ← Expr.subst_vars]
      congr 1; funext u
      simp only [Subst.precomp, args]
      have huLt : u.val < ι.casesEnd := by have h1 := u.isLt; exact Nat.lt_trans h1 hmLt
      have hrec : ι.recrEnd t = ι.casesEnd + ι.allNindices t + 1 := rfl
      have h1 : (Fin.castLE (by omega) u : Var (ι.recrEnd t)) =
          Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨u.val, huLt⟩) := Fin.ext rfl
      rw [h1, Fin.snoc_castSucc, Fin.append_left]; rfl
    rw [hgetEq, hgetH, Env.allMotiveType_subst] at hv
    have hpEq : (fun q => (Expr.var (IndSig.RecrBinder.param (s := t) q).resolve).subst args) = ps' :=
      funext fun q => hArgParam q
    rw [hpEq] at hv
    cases t' <;> exact hv
  have hArgsSub : E[Γ] ⊢ args ⊣ H.tele := by
    have hprefix : ∀ v : Var (ι.recrEnd t), v.val < ι.casesEnd →
        E[Γ] ⊢ args v : (H.tele.get v).subst args := by
      intro v hv
      have h1 : v = Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨v.val, hv⟩) := Fin.ext rfl
      rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
      have hvar := hΓ.var ⟨v.val, by omega⟩
      have hget : Γ.get ⟨v.val, by omega⟩ = (H.tele.get (Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨v.val, hv⟩))).subst args := by
        dsimp only [Γ, publicRuleRedexCtx, H, recrHeadSpecWithPerm, publicRecrTele]
        conv_lhs => rw [Ctx.get_eq_entry_rename _ _ v.val (by omega) (by simp),
          Ctx.entry_append_left _ _ (Nat.zero_le _) hv]
        rw [Ctx.get_eq_entry_rename _ (Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨v.val, hv⟩)) v.val (by omega) (by simp),
          Ctx.entry_snoc_of_lt _ _ _ _ (by omega),
          Ctx.entry_append_left _ _ (Nat.zero_le _) hv, Expr.rename_subst, ← Expr.subst_vars]
        congr 1; funext u
        have huLt : u.val < ι.casesEnd := by have := u.isLt; omega
        have hrec : ι.recrEnd t = ι.casesEnd + ι.allNindices t + 1 := rfl
        have hu1 : (Fin.castLE (by omega) u : Var (ι.recrEnd t)) =
            Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨u.val, huLt⟩) := Fin.ext rfl
        simp only [Subst.precomp, args]
        rw [hu1, Fin.snoc_castSucc, Fin.append_left]; rfl
      rwa [hget] at hvar
    -- Typing of `is` and `ctorApp` by substituting from `prefixCtx ++ allFieldTele` via `hToPos`:
    have hpsToPos : (fun q => ((psPref q).wkN (ι.allCtorNfields t c) |>.wkN (ι.allCtorNrecFields t c)).subst
          (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm t c))) = ps' := by
      funext q
      rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_subst]
      simp [psPref, Subst.precomp, Ren.comp, Ren.wkN, fieldPermSubst, ps',
        show q.val < ι.casesEnd by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega]
    have hfieldOrd : ∀ f : Fin (ι.allCtorNfields t c),
        ((Expr.var (Fin.natAdd ι.casesEnd f)).wkN (ι.allCtorNrecFields t c)).subst
          (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm t c)) = fds f := by
      intro f
      simp only [Expr.wkN_eq_rename, Expr.rename, Expr.subst, fieldPermSubst, fds, p, Ren.wkN,
        Fin.val_castAdd, Fin.val_natAdd, show ¬ (ι.casesEnd + f.val < ι.casesEnd) by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left]
    have hfieldRec : ∀ r : Fin (ι.allCtorNrecFields t c),
        (Expr.var (Fin.natAdd (ι.casesEnd + ι.allCtorNfields t c) r)).subst
          (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm t c)) = recFds r := by
      intro r
      have hsub : ι.casesEnd + ι.allCtorNfields t c + r.val - ι.casesEnd = ι.allCtorNfields t c + r.val := by omega
      simp only [Expr.subst, fieldPermSubst, recFds, p, Fin.val_natAdd,
        show ¬ (ι.casesEnd + ι.allCtorNfields t c + r.val < ι.casesEnd) by omega, ↓reduceDIte, hsub]
    have hisTyped : ∀ i : Fin (ι.allNindices t),
        E[Γ] ⊢ is i : E.allIndexType η ls t ps' is i := by
      intro i
      cases t with
      | inl s₀ =>
        have h := (hB.targetIndex_congr s₀ c i (fun q => InductiveWF.primaryFieldParams s₀ c q hpsPref)
          (fun f => hB.primaryFieldOrdinary s₀ c f hpsPref)).substitution hToPos
        have hps'Eq : (fun q => ((ι.ctors s₀ c).fieldParams psPref q).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = ps' := hpsToPos
        have hfd'Eq : (fun f => ((ι.ctors s₀ c).fieldOrdinary f).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = fds := funext hfieldOrd
        have htiWk : ∀ j, ((((E.get η).block.ctors s₀ c).targetIndex ls (fun q => (psPref q).wkN (ι.ctors s₀ c).nfields)
              (Expr.boundVars ι.casesEnd (ι.ctors s₀ c).nfields 0) j).wkN (ι.ctors s₀ c).nrecFields).subst
              (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c)) = is j := fun j => by
          rw [Expr.wkN_eq_subst, Ctor.targetIndex_subst, Ctor.targetIndex_subst]
          have h1 : (fun q => (((psPref q).wkN (ι.ctors s₀ c).nfields).subst (fun v => Expr.var (Ren.wkN (ι.ctors s₀ c).nrecFields v))).subst
                (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = ps' := by
            funext q; rw [← Expr.wkN_eq_subst]; exact congrFun hps'Eq q
          have h2 : (fun (f : Fin (ι.ctors s₀ c).nfields) => ((Expr.boundVars ι.casesEnd (ι.ctors s₀ c).nfields 0 f).subst (fun v => Expr.var (Ren.wkN (ι.ctors s₀ c).nrecFields v))).subst
                (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = fds := by
            funext f; rw [← Expr.wkN_eq_subst]
            have hbv : Expr.boundVars (ζ := ζ) (ℓ := ℓ) ι.casesEnd (ι.ctors s₀ c).nfields 0 f = Expr.var (Fin.natAdd ι.casesEnd f) := by
              simp [Expr.boundVars]
            rw [hbv]; exact hfieldOrd f
          change ((E.get η).block.ctors s₀ c).targetIndex ls _ _ j = ((E.get η).block.ctors s₀ c).targetIndex ls ps' fds j
          rw [h1]; congr 1
        rw [Inductive.indexType_subst] at h
        change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls})] ⊢ _ : _
        simpa [htiWk, hps'Eq, is, Env.allIndexType, Env.allTargetIndex] using h
      | inr a =>
        have hBa := hB.auxInductiveWF a
        have hpsF := fun q => InductiveWF.auxFieldParams a c q hpsPref
        have hfdsF := fun f => hB.auxFieldOrdinary a c f hpsPref
        have hi := (hBa.targetIndex_congr ((E.get η).block.auxSorts a).sort
          (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)
          (i.cast ((E.get η).block.auxSorts a).nindices_eq.symm)
          (fun q => hB.auxParams_typed a q hpsF)
          (fun f => hfdsF (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))).substitution hToPos
        have hps'Eq : (fun q => ((ι.auxCtors a c).fieldParams psPref q).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c))) = ps' := hpsToPos
        have hfd'Eq : (fun f : Fin (((E.get η).block.auxSorts a).containerSig.ctors ((E.get η).block.auxSorts a).sort (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).nfields =>
            ((ι.auxCtors a c).fieldOrdinary (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1)).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c))) =
            fun f => fds (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1) :=
          funext fun f => hfieldOrd (f.cast _)
        rw [Ctor.targetIndex_subst, Inductive.indexType_subst] at hi
        change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inr a) c) ((d.srcFields (.inr a) c){ls})] ⊢ _ : _
        simpa [Inductive.auxParams_subst, Ctor.targetIndex_subst, hps'Eq, hfd'Eq, is, Env.allIndexType, Env.allTargetIndex] using hi
    have hctorTyped : E[Γ] ⊢ ctorApp : (E.get η).block.sortType η t ls ps' is := by
      cases t with
      | inl s₀ =>
        have hpsF := fun q => InductiveWF.primaryFieldParams s₀ c q hpsPref
        have hfdsF := fun f => hB.primaryFieldOrdinary s₀ c f hpsPref
        have hrfdsF := fun r => hB.primaryFieldRecursive s₀ c r hΓPref hpsPref
        have hisF := fun i => hB.targetIndex_congr s₀ c i hpsF hfdsF
        have hmaj := (Defeq.ctorDF hpsF hfdsF hrfdsF
          (fun f => hB.ordinaryFieldExpr_congr s₀ c f hpsF (fun g _ => hfdsF g))
          (fun r => (hB.recursiveFieldExpr_congr s₀ c r hpsF hfdsF).choose_spec)
          (Defeq.indDF hpsF hisF)).substitution hToPos
        have hps'Eq : (fun q => ((ι.ctors s₀ c).fieldParams psPref q).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = ps' := hpsToPos
        have hfd'Eq : (fun f => ((ι.ctors s₀ c).fieldOrdinary f).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = fds := funext hfieldOrd
        have hrfd'Eq : (fun r => ((ι.ctors s₀ c).fieldRecursive r).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = recFds := funext hfieldRec
        have htiWk : ∀ j, ((((E.get η).block.ctors s₀ c).targetIndex ls (fun q => (psPref q).wkN (ι.ctors s₀ c).nfields)
              (Expr.boundVars ι.casesEnd (ι.ctors s₀ c).nfields 0) j).wkN (ι.ctors s₀ c).nrecFields).subst
              (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c)) = is j := fun j => by
          rw [Expr.wkN_eq_subst, Ctor.targetIndex_subst, Ctor.targetIndex_subst]
          have h1 : (fun q => (((psPref q).wkN (ι.ctors s₀ c).nfields).subst (fun v => Expr.var (Ren.wkN (ι.ctors s₀ c).nrecFields v))).subst
                (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = ps' := by
            funext q; rw [← Expr.wkN_eq_subst]; exact congrFun hps'Eq q
          have h2 : (fun (f : Fin (ι.ctors s₀ c).nfields) => ((Expr.boundVars ι.casesEnd (ι.ctors s₀ c).nfields 0 f).subst (fun v => Expr.var (Ren.wkN (ι.ctors s₀ c).nrecFields v))).subst
                (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = fds := by
            funext f; rw [← Expr.wkN_eq_subst]
            have hbv : Expr.boundVars (ζ := ζ) (ℓ := ℓ) ι.casesEnd (ι.ctors s₀ c).nfields 0 f = Expr.var (Fin.natAdd ι.casesEnd f) := by
              simp [Expr.boundVars]
            rw [hbv]; exact hfieldOrd f
          change ((E.get η).block.ctors s₀ c).targetIndex ls _ _ j = ((E.get η).block.ctors s₀ c).targetIndex ls ps' fds j
          rw [h1]; congr 1
        change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls})] ⊢ _ : _
        simpa [Inductive.sortType, Expr.subst, hps'Eq, hfd'Eq, hrfd'Eq, htiWk, ctorApp] using hmaj
      | inr a =>
        have hBa := hB.auxInductiveWF a
        have hpsF := fun q => InductiveWF.auxFieldParams a c q hpsPref
        have hfdsF := fun f => hB.auxFieldOrdinary a c f hpsPref
        have hrfdsF := fun r => hB.auxFieldRecursive a c r hΓPref hpsPref
        have hauxPs := fun q => hB.auxParams_typed a q hpsF
        have hauxIs := fun i => hBa.targetIndex_congr ((E.get η).block.auxSorts a).sort
          (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) i hauxPs
          (fun f => hfdsF (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))
        have hmaj := (Defeq.ctorDF hauxPs
          (fun f => hfdsF (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))
          (fun r => hrfdsF (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2))
          (fun f => hBa.ordinaryFieldExpr_congr ((E.get η).block.auxSorts a).sort
            (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) f hauxPs
            (fun g _ => hfdsF (g.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1)))
          (fun r => (hBa.recursiveFieldExpr_congr ((E.get η).block.auxSorts a).sort
            (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) r hauxPs
            (fun f => hfdsF (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1))).choose_spec)
          (Defeq.indDF hauxPs hauxIs)).substitution hToPos
        have hps'Eq : (fun q => ((ι.auxCtors a c).fieldParams psPref q).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c))) = ps' := hpsToPos
        have hfd'Eq : (fun f : Fin (((E.get η).block.auxSorts a).containerSig.ctors ((E.get η).block.auxSorts a).sort (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).nfields =>
            ((ι.auxCtors a c).fieldOrdinary (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1)).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c))) =
            fun f => fds (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1) :=
          funext fun f => hfieldOrd (f.cast _)
        have hrfd'Eq : (fun r : Fin (((E.get η).block.auxSorts a).containerSig.ctors ((E.get η).block.auxSorts a).sort (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).nrecFields =>
            ((ι.auxCtors a c).fieldRecursive (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2)).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c))) =
            fun r => recFds (r.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2) :=
          funext fun r => hfieldRec (r.cast _)
        change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inr a) c) ((d.srcFields (.inr a) c){ls})] ⊢ _ : _
        simpa [Inductive.sortType, Expr.subst, Inductive.auxParams_subst, Env.allTargetIndex,
          Ctor.targetIndex_subst, hps'Eq, hfd'Eq, hrfd'Eq, ctorApp, is] using hmaj
    intro v
    by_cases hv : v.val < ι.casesEnd
    · exact hprefix v hv
    · obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
      have hirr : H.tele.get b.resolve = (E.allRecrTele η t ls l).get b.resolve := by
        dsimp only [H, recrHeadSpecWithPerm, publicRecrTele, Env.allRecrTele]
        apply get_cases_irrel; right; omega
      have hcan := E.allRecrTele_get_subst η ls l
        (fun q => args (IndSig.RecrBinder.param (s := t) q).resolve)
        (fun t' => args (IndSig.RecrBinder.motive (s := t) t').resolve)
        (fun t' c₁ => args (IndSig.RecrBinder.case (s := t) t' c₁).resolve)
        (fun i => args (IndSig.RecrBinder.index (s := t) i).resolve)
        (args (IndSig.RecrBinder.major (s := t)).resolve) b
      have hsubEq : Inductive.recrSubst
          (fun q => args (IndSig.RecrBinder.param (s := t) q).resolve)
          (fun t' => args (IndSig.RecrBinder.motive (s := t) t').resolve)
          (fun t' c₁ => args (IndSig.RecrBinder.case (s := t) t' c₁).resolve)
          (fun i => args (IndSig.RecrBinder.index (s := t) i).resolve)
          (args (IndSig.RecrBinder.major (s := t)).resolve) = args := by
        funext w; obtain ⟨b', rfl⟩ := IndSig.RecrBinder.resolve_surjective w
        cases b' with
        | param q => exact Inductive.recrSubst_param ..
        | motive t' => exact Inductive.recrSubst_motive ..
        | case t' c₁ => exact Inductive.recrSubst_case ..
        | index i => exact Inductive.recrSubst_index ..
        | major => exact Inductive.recrSubst_major ..
      dsimp only [H, recrHeadSpecWithPerm] at hirr ⊢
      have htyEq : ((publicRecrTele E η t ls l d).get b.resolve).subst args =
          E.recrBinderType η ls l ps' ms' is b := by
        rw [hirr, ← hsubEq, hcan]
        simp only [hArgParam, hArgMotive, hArgIndex]
      rw [htyEq]
      cases b with
      | index i => rw [hArgIndex]; exact hisTyped i
      | major => rw [hArgMajor]; exact hctorTyped
      | param q => exact absurd (by have := q.isLt; simp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega) hv
      | motive t' =>
        cases t' with
        | inl s₀ => exact absurd (by have := s₀.isLt; simp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega) hv
        | inr a => exact absurd (by have := a.isLt; simp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega) hv
      | case t' c₁ =>
        cases t' with
        | inl s₀ => exact absurd (by have := (Fin.encodeSigma ι.nctors ⟨s₀, c₁⟩).isLt; simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]; omega) hv
        | inr a => exact absurd (by have := (Fin.encodeSigma ι.auxNctors ⟨a, c₁⟩).isLt; simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]; omega) hv
  -- Typing and saturation of `publicRuleSaturatedRedex`:
  have hAppsEq : publicRuleSaturatedRedex E η ls l d t c = H.term.wkClosed.apps args := by
    rw [Expr.apps_last]
    have h1 : (fun i : Fin (ι.casesEnd + ι.allNindices t) => args i.castSucc) = Fin.append prefixVars is := by
      funext i; exact Fin.snoc_castSucc ..
    rw [h1, show args (Fin.last _) = ctorApp from Fin.snoc_last .., Expr.apps_append]
    unfold publicRuleSaturatedRedex
    cases t <;> rfl
  have hRetEq : H.ret.subst args = publicRuleRedexRet E η ls d t c := by
    dsimp only [H, recrHeadSpecWithPerm, IndSig.recrBody, publicRuleRedexRet]
    rw [Inductive.motiveResult_subst]
    simp only [Expr.subst, hArgMotive, hArgIndex, hArgMajor]
    cases t <;> rfl
  have hHtermTy : E[Γ] ⊢ H.term.wkClosed : H.type.wkClosed := H.term_hasType hHtele hHbody
  have hRedexTy : E[Γ] ⊢ publicRuleSaturatedRedex E η ls l d t c : publicRuleRedexRet E η ls d t c := by
    rw [hAppsEq, ← hRetEq]
    obtain ⟨_, hHret⟩ := hHbody.regular
    exact Leap.SessionTheory.pi_apps_congrR (K := .all) (fun _ _ => trivial)
      H.tele hHtele hHret hHtermTy hArgsSub
  refine ⟨hRedexTy, ?_⟩
  have hBeta : E[Γ] ⊢ publicRuleSaturatedRedex E η ls l d t c ≡ H.body.subst args :
      publicRuleRedexRet E η ls d t c := by
    rw [hAppsEq, ← hRetEq]
    exact H.term_saturate_defeq hE hΓ (hRetEq ▸ hAppsEq ▸ hRedexTy)
  -- `adaptMins` typing in `Γ`:
  have hmins : ∀ t' c₁, E[Γ] ⊢ adaptMins t' c₁ : E.allCaseFnType η ls ps' ms' t' c₁ := by
    intro t' c₁
    have hcaseH : E[H.tele] ⊢
        (E.allCaseTele η ls (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
          (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve) t' c₁).lam
          (((Expr.var ⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val, by have := (IndSig.RecrBinder.case (s := t) t' c₁).resolve.isLt; omega⟩).apps
            (fun j : Fin (ι.allCtorArity t' c₁) => Expr.var ⟨ι.recrEnd t + ((d.ctorPerm t' c₁).toMeta j).val, by have := ((d.ctorPerm t' c₁).toMeta j).isLt; dsimp [IndSig.allCtorArity] at *; omega⟩)).apps
            (fun k : Fin (ι.allCtorNIhs t' c₁) => Expr.var ⟨ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k).val, by have := (publicIhCoreIdx d t' c₁ k).isLt; omega⟩)) :
        E.allCaseFnType η ls (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
          (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve) t' c₁ := by
      have hmH : E[H.tele] ⊢ .var (IndSig.RecrBinder.case (s := t) t' c₁).resolve :
          publicCaseType E η ls (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
            (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve) d t' c₁ := by
        have hv := hHtele.var (IndSig.RecrBinder.case (s := t) t' c₁).resolve
        dsimp only [H, recrHeadSpecWithPerm] at hv ⊢
        rwa [publicRecrTele_get_case t ls l d t' c₁] at hv
      have hpsH : ∀ q, E[H.tele] ⊢ .var (IndSig.RecrBinder.param (s := t) q).resolve :
          (E.get η).block.paramType ls (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve) q := by
        intro q; have hv := hHtele.var (IndSig.RecrBinder.param (s := t) q).resolve
        have hirr : H.tele.get (IndSig.RecrBinder.param (s := t) q).resolve =
            (E.allRecrTele η t ls l).get (IndSig.RecrBinder.param (s := t) q).resolve := by
          dsimp only [H, recrHeadSpecWithPerm, publicRecrTele, Env.allRecrTele]
          apply get_cases_irrel; left; simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]; omega
        have hcan := E.allRecrTele_get_subst η ls l (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
          (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve)
          (fun t'' c₂ => .var (IndSig.RecrBinder.case (s := t) t'' c₂).resolve)
          (fun i => .var (IndSig.RecrBinder.index (s := t) i).resolve)
          (.var (IndSig.RecrBinder.major (s := t)).resolve) (.param q)
        rw [Inductive.recrSubst_vars, Expr.subst_id] at hcan; rwa [hirr, hcan] at hv
      have hmsH : ∀ t'', E[H.tele] ⊢ .var (IndSig.RecrBinder.motive (s := t) t'').resolve :
          E.allMotiveType η ls (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve) l t'' := by
        intro t''; have hv := hHtele.var (IndSig.RecrBinder.motive (s := t) t'').resolve
        have hirr : H.tele.get (IndSig.RecrBinder.motive (s := t) t'').resolve =
            (E.allRecrTele η t ls l).get (IndSig.RecrBinder.motive (s := t) t'').resolve := by
          dsimp only [H, recrHeadSpecWithPerm, publicRecrTele, Env.allRecrTele]
          apply get_cases_irrel; left
          cases t'' with
          | inl s₀ => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]; omega
          | inr a => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
        have hcan := E.allRecrTele_get_subst η ls l (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
          (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve)
          (fun t'' c₂ => .var (IndSig.RecrBinder.case (s := t) t'' c₂).resolve)
          (fun i => .var (IndSig.RecrBinder.index (s := t) i).resolve)
          (.var (IndSig.RecrBinder.major (s := t)).resolve) (.motive t'')
        rw [Inductive.recrSubst_vars, Expr.subst_id] at hcan; rwa [hirr, hcan] at hv
      have hcaseH0 := publicMinor_adapt_typed hB d t' c₁ (hrfe t' c₁) hHtele hpsH hmsH hmH
      have hwk : (((Expr.var (ζ := ζ) (ℓ := ℓ) (IndSig.RecrBinder.case (s := t) t' c₁).resolve).wkN (ι.allCtorNfields t' c₁)).wkN (ι.allCtorNrecFields t' c₁)).wkN (ι.allCtorNIhs t' c₁) =
          Expr.var ⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val, by have := (IndSig.RecrBinder.case (s := t) t' c₁).resolve.isLt; omega⟩ := by
        simp only [Expr.wkN_eq_rename, Expr.rename, Ren.wkN]; rfl
      dsimp only [H, recrHeadSpecWithPerm] at hcaseH0 ⊢
      rw [hwk] at hcaseH0
      exact hcaseH0
    have hsub := hcaseH.substitution hArgsSub
    have hfnEq : (E.allCaseFnType η ls (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
          (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve) t' c₁).subst args =
        E.allCaseFnType η ls ps' ms' t' c₁ := by
      rw [Env.allCaseFnType_subst]
      simp only [Expr.subst, hArgParam, hArgMotive]
    exact hfnEq ▸ hsub
  -- Apply `Defeq.iota` (primary) or `Defeq.auxIota` (auxiliary):
  have hpsToPos : (fun q => ((psPref q).wkN (ι.allCtorNfields t c) |>.wkN (ι.allCtorNrecFields t c)).subst
        (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm t c))) = ps' := by
    funext q
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_subst]
    simp [psPref, Subst.precomp, Ren.comp, Ren.wkN, fieldPermSubst, ps',
      show q.val < ι.casesEnd by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega]
  have hfieldOrd : ∀ f : Fin (ι.allCtorNfields t c),
      ((Expr.var (Fin.natAdd ι.casesEnd f)).wkN (ι.allCtorNrecFields t c)).subst
        (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm t c)) = fds f := by
    intro f
    simp only [Expr.wkN_eq_rename, Expr.rename, Expr.subst, fieldPermSubst, fds, p, Ren.wkN,
      Fin.val_castAdd, Fin.val_natAdd, show ¬ (ι.casesEnd + f.val < ι.casesEnd) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
  have hfieldRec : ∀ r : Fin (ι.allCtorNrecFields t c),
      (Expr.var (Fin.natAdd (ι.casesEnd + ι.allCtorNfields t c) r)).subst
        (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm t c)) = recFds r := by
    intro r
    have hsub : ι.casesEnd + ι.allCtorNfields t c + r.val - ι.casesEnd = ι.allCtorNfields t c + r.val := by omega
    simp only [Expr.subst, fieldPermSubst, recFds, p, Fin.val_natAdd,
      show ¬ (ι.casesEnd + ι.allCtorNfields t c + r.val < ι.casesEnd) by omega, ↓reduceDIte, hsub]
  -- β-reduce `adaptMins t c` applied to `fds`, `recFds`, and the core iota IHs:
  have hAdaptBeta : ∀ (rhsIota : Expr ζ ℓ (ι.casesEnd + arity))
      (coreRaw : Fin nIhs → Expr ζ ℓ (ι.casesEnd + arity)),
      rhsIota = ((adaptMins t c).apps fds |>.apps recFds |>.apps coreRaw) →
      (∀ k, coreRaw (publicIhCoreIdx d t c k) = coreIhs k) →
      (E[Γ] ⊢ rhsIota : publicRuleRedexRet E η ls d t c) →
      E[Γ] ⊢ rhsIota ≡ (minorVar.apps pubFieldVars).apps coreIhs : publicRuleRedexRet E η ls d t c := by
    intro rhsIota coreRaw hrhs hcore hty
    rw [hrhs] at hty ⊢
    dsimp only [adaptMins] at hty ⊢
    rw [ctx_lam_subst₃, Env.allCaseTele_subst] at hty ⊢
    have hcastLam : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ (ι.casesEnd + arity) m₁) (B : Expr ζ ℓ m₁),
        Ctx.lam (B.rename (Fin.cast hm)) (Θ.castEnd hm) = Ctx.lam B Θ := by
      intro _ _ hm _ _; subst hm; rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
    have hmCase : ι.casesEnd + arity + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs =
        (ι.casesEnd + arity) + (ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) := by omega
    have hAppMerge : ∀ (body : Expr ζ ℓ (ι.casesEnd + arity + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs)),
        ((((E.allCaseTele η ls (fun q => (Expr.var (IndSig.RecrBinder.param (s := t) q).resolve).subst args)
          (fun t' => (Expr.var (IndSig.RecrBinder.motive (s := t) t').resolve).subst args) t c).lam body).apps fds).apps recFds).apps coreRaw =
        (Ctx.lam (body.rename (Fin.cast hmCase))
          ((E.allCaseTele η ls (fun q => (Expr.var (IndSig.RecrBinder.param (s := t) q).resolve).subst args)
            (fun t' => (Expr.var (IndSig.RecrBinder.motive (s := t) t').resolve).subst args) t c).castEnd hmCase)).apps
          (Fin.append (Fin.append fds recFds) coreRaw) := fun body => by
      rw [hcastLam hmCase, Expr.apps_append, Expr.apps_append]
    have hBetaAd := Ctx.lam_apps_beta hE hΓ (hAppMerge _ ▸ hty)
    rw [← hAppMerge, Expr.rename_subst] at hBetaAd
    refine hBetaAd.trans ?_
    have hPreCast : Subst.precomp (Fin.append Subst.id (Fin.append (Fin.append fds recFds) coreRaw)) (Fin.cast hmCase) =
        fun v : Var (ι.casesEnd + arity + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) =>
          Fin.append Subst.id (Fin.append (Fin.append fds recFds) coreRaw) (v.cast hmCase) := rfl
    -- Compute the substitution result syntactically!
    have hEval : (((((Expr.var ⟨(IndSig.RecrBinder.case (s := t) t c).resolve.val,
          by have := (IndSig.RecrBinder.case (s := t) t c).resolve.isLt; omega⟩ :
          Expr ζ ℓ (ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs)).apps
          (fun j : Fin arity => .var ⟨ι.recrEnd t + (p.toMeta j).val, by have := (p.toMeta j).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩)).apps
          (fun k : Fin nIhs => .var ⟨ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c + (publicIhCoreIdx d t c k).val, by have := (publicIhCoreIdx d t c k).isLt; omega⟩)).subst
          (((Subst.liftN args (ι.allCtorNfields t c)).liftN (ι.allCtorNrecFields t c)).liftN nIhs)).subst
          (Subst.precomp (Fin.append Subst.id (Fin.append (Fin.append fds recFds) coreRaw)) (Fin.cast hmCase))) =
        (minorVar.apps pubFieldVars).apps coreIhs := by
      rw [Expr.subst_apps, Expr.subst_apps, Expr.subst_apps, Expr.subst_apps]
      congr 1
      · congr 1
        · -- minorVar
          have hv1 : (⟨(IndSig.RecrBinder.case (s := t) t c).resolve.val,
              by have := (IndSig.RecrBinder.case (s := t) t c).resolve.isLt; omega⟩ :
              Var (ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs)) =
              Fin.castAdd nIhs (Fin.castAdd (ι.allCtorNrecFields t c) (Fin.castAdd (ι.allCtorNfields t c)
                (IndSig.RecrBinder.case (s := t) t c).resolve)) := Fin.ext rfl
          rw [hv1, Expr.subst, Subst.liftN_castAdd, Subst.liftN_castAdd, Subst.liftN_castAdd,
            Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename,
            Expr.rename_subst]
          have hlt : (IndSig.RecrBinder.case (s := t) t c).resolve.val < ι.casesEnd := by
            cases t with
            | inl s₀ => have := (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
            | inr a => have := (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
          have hargC : args (IndSig.RecrBinder.case (s := t) t c).resolve = minorVar := by
            have h1 : (IndSig.RecrBinder.case (s := t) t c).resolve =
                Fin.castSucc (Fin.castAdd (ι.allNindices t) ⟨(IndSig.RecrBinder.case (s := t) t c).resolve.val, hlt⟩) := Fin.ext rfl
            rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
          rw [hargC]
          simp only [minorVar, Expr.subst, Subst.precomp, Ren.comp, Ren.wkN]
          have hc : (Fin.cast hmCase (Fin.castAdd nIhs (Fin.castAdd (ι.allCtorNrecFields t c) (Fin.castAdd (ι.allCtorNfields t c)
              ⟨(IndSig.RecrBinder.case (s := t) t c).resolve.val, by omega⟩)))) =
              Fin.castAdd (ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs)
                ⟨(IndSig.RecrBinder.case (s := t) t c).resolve.val, by omega⟩ := Fin.ext rfl
          rw [hc, Fin.append_left]; rfl
        · -- pubFieldVars
          funext j
          by_cases hpos : (p.toMeta j).val < ι.allCtorNfields t c
          · have hv1 : (⟨ι.recrEnd t + (p.toMeta j).val, by have := (p.toMeta j).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩ :
                Var (ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs)) =
                Fin.castAdd nIhs (Fin.castAdd (ι.allCtorNrecFields t c) (Fin.natAdd (ι.recrEnd t) ⟨(p.toMeta j).val, hpos⟩)) := Fin.ext rfl
            rw [hv1, Expr.subst, Subst.liftN_castAdd, Subst.liftN_castAdd, Subst.liftN_var,
              Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename, Expr.subst]
            simp only [Subst.precomp]
            have hna : Fin.cast hmCase (Ren.comp (Ren.wkN nIhs) (Ren.wkN (ι.allCtorNrecFields t c))
                (Fin.natAdd (ι.casesEnd + arity) ⟨(p.toMeta j).val, hpos⟩)) =
                Fin.natAdd (ι.casesEnd + arity) (Fin.castAdd nIhs (Fin.castAdd (ι.allCtorNrecFields t c) ⟨(p.toMeta j).val, hpos⟩)) := by
              ext; simp [Ren.comp, Ren.wkN]
            rw [hna, Fin.append_right, Fin.append_left, Fin.append_left]
            dsimp only [fds, pubFieldVars]
            apply congrArg Expr.var; ext
            have heq : (⟨(p.toMeta j).val, by dsimp [arity, IndSig.allCtorArity]; omega⟩ : Fin arity) = p.toMeta j := Fin.ext rfl
            simp only [heq, p.left_inv]
          · have hv1 : (⟨ι.recrEnd t + (p.toMeta j).val, by have := (p.toMeta j).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩ :
                Var (ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs)) =
                Fin.castAdd nIhs (Fin.natAdd (ι.recrEnd t + ι.allCtorNfields t c)
                  ⟨(p.toMeta j).val - ι.allCtorNfields t c, by have := (p.toMeta j).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩) := by
              ext; simp; omega
            rw [hv1, Expr.subst, Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename, Expr.rename, Expr.subst]
            simp only [Subst.precomp]
            have hna : Fin.cast hmCase (Ren.wkN nIhs (Fin.natAdd (ι.casesEnd + arity + ι.allCtorNfields t c)
                ⟨(p.toMeta j).val - ι.allCtorNfields t c, by have := (p.toMeta j).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩)) =
                Fin.natAdd (ι.casesEnd + arity) (Fin.castAdd nIhs (Fin.natAdd (ι.allCtorNfields t c)
                  ⟨(p.toMeta j).val - ι.allCtorNfields t c, by have := (p.toMeta j).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩)) := by
              ext; simp [Ren.wkN]; omega
            rw [hna, Fin.append_right, Fin.append_left, Fin.append_right]
            dsimp only [recFds, pubFieldVars]
            apply congrArg Expr.var; ext
            have heq : (⟨ι.allCtorNfields t c + ((p.toMeta j).val - ι.allCtorNfields t c), by have := (p.toMeta j).isLt; dsimp [arity, IndSig.allCtorArity] at this ⊢; omega⟩ : Fin arity) =
                p.toMeta j := by ext; simp; omega
            simp only [heq, p.left_inv]
      · -- coreIhs
        funext k
        have hv1 : (⟨ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c + (publicIhCoreIdx d t c k).val,
            by have := (publicIhCoreIdx d t c k).isLt; omega⟩ :
            Var (ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs)) =
            Fin.natAdd (ι.recrEnd t + ι.allCtorNfields t c + ι.allCtorNrecFields t c) (publicIhCoreIdx d t c k) := Fin.ext rfl
        rw [hv1, Expr.subst, Subst.liftN_var, Expr.subst]
        simp only [Subst.precomp]
        have hna : Fin.cast hmCase (Fin.natAdd (ι.casesEnd + arity + ι.allCtorNfields t c + ι.allCtorNrecFields t c) (publicIhCoreIdx d t c k)) =
            Fin.natAdd (ι.casesEnd + arity) (Fin.natAdd (ι.allCtorNfields t c + ι.allCtorNrecFields t c) (publicIhCoreIdx d t c k)) := by
          ext; simp; omega
        rw [hna, Fin.append_right, Fin.append_right]
        exact hcore k
    rw [hEval] at hBetaAd ⊢
    exact hBetaAd.right
  cases t with
  | inl s₀ =>
    have hps'Eq : (fun q => ((ι.ctors s₀ c).fieldParams psPref q).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c))) = ps' := hpsToPos
    have hfd'Eq : ∀ f, ((ι.ctors s₀ c).fieldOrdinary (ζ₁ := ζ) (ℓ := ℓ) f).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c)) = fds f := hfieldOrd
    have hrfd'Eq : ∀ r, ((ι.ctors s₀ c).fieldRecursive (ζ₁ := ζ) (ℓ := ℓ) r).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inl s₀) c)) = recFds r := hfieldRec
    have hfds : ∀ f, E[Γ] ⊢ fds f :
        (((E.get η).block.ctors s₀ c).ordinary f).type{ls}.subst
          (Fin.append ps' fun prev : Fin f.val => fds (prev.castLE f.isLt.le)) := fun f => by
      have h := (hB.primaryFieldOrdinary s₀ c f hpsPref).substitution hToPos
      change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls})] ⊢ _ : _
      simpa [Expr.subst_subst, Subst.append_comp, hps'Eq, hfd'Eq] using h
    have hrecFds : ∀ r, E[Γ] ⊢ recFds r :
        (((E.get η).block.ctors s₀ c).recursive r).instantiatedType (E.get η).block η ls ps' (Fin.append ps' fds) := fun r => by
      have h := (hB.primaryFieldRecursive s₀ c r hΓPref hpsPref).substitution hToPos
      change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls})] ⊢ _ : _
      simpa [RecField.instantiatedType_subst, Subst.append_comp, hps'Eq, hfd'Eq, hrfd'Eq] using h
    have hσOrd : E[Γ] ⊢ Fin.append ps' fds ⊣
        ((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls} := by
      have hpsOrd := params_substWF hps'
      intro v; cases v using Fin.addCases with
      | left q =>
        rw [Fin.append_left]
        have hget : (((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls}).get (Fin.castAdd _ q) =
            (((E.get η).block.params{ls}).get q).rename (Fin.castLE (Nat.le_add_right _ _)) := by
          rw [Ctx.instL_append]
          conv_lhs => rw [Ctx.get_eq_entry_rename (Γ := _) (v := Fin.castAdd _ q) (p := q.val) (hp := by omega) rfl,
            Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt]
          rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Expr.rename_rename]; congr 1
        rw [hget, Expr.rename_subst]
        have hpre : Subst.precomp (Fin.append ps' fds) (Fin.castLE (Nat.le_add_right _ _)) = ps' := by
          funext u; exact Fin.append_left ps' fds u
        rw [hpre]; exact hpsOrd q
      | right f =>
        rw [Fin.append_right]
        have hget : (((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls}).get (Fin.natAdd ι.nparams f) =
            ((((E.get η).block.ctors s₀ c).ordinary f).type{ls}).rename (Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)) := by
          rw [Ctx.instL_append]
          conv_lhs => rw [Ctx.get_eq_entry_rename (Γ := _) (v := Fin.natAdd ι.nparams f) (p := ι.nparams + f.val) (hp := by omega) rfl,
            Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega)]
          rw [← Ctx.entry_instL]
          change ((((E.get η).block.ctors s₀ c).ordinaryTeleAux (ι.ctors s₀ c).nfields (Nat.le_refl _)).entry
            (Nat.le_add_right _ _) (by omega)){ls}.rename _ = _
          rw [Ctor.ordinaryTeleAux_entry]; rfl
        rw [hget, Expr.rename_subst]
        have hpre : Subst.precomp (Fin.append ps' fds) (Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)) =
            Fin.append ps' (fun prev : Fin f.val => fds (prev.castLE f.isLt.le)) := by
          funext u; cases u using Fin.addCases with
          | left q => simp [Subst.precomp, Fin.append_left]
          | right prev => simp [Subst.precomp, Fin.append_right]
        rw [hpre]; exact hfds f
    have hres : E[Γ] ⊢ (E.get η).block.iotaType η ls ps' ms' s₀ c fds recFds : .sort l := by
      have hisF := fun i => hB.targetIndex_congr s₀ c i hps' hfds
      have hmaj := Defeq.ctorDF hps' hfds hrecFds
        (fun f => hB.ordinaryFieldExpr_congr s₀ c f hps' (fun g _ => hfds g))
        (fun r => (hB.recursiveFieldExpr_congr s₀ c r hps' hfds).choose_spec)
        (Defeq.indDF hps' hisF)
      exact hB.motiveResult_congr (.inl s₀) hΓ hps' (hms' (.inl s₀)) hisF hmaj
    have hBodyEq : H.body.subst args = (E.get η).block.iotaLhs η ls l ps' ms' adaptMins s₀ c fds recFds := by
      dsimp only [H, recrHeadSpecWithPerm, Inductive.iotaLhs]
      simp only [Expr.subst, hArgParam, hArgMotive, hArgIndex, hArgMajor]; rfl
    have hIota := Defeq.iota hallow hps' hms' hmins hfds hrecFds hres
      (hB.iotaLhs_hasType s₀ c hallow hΓ hps' hms' hmins hfds hrecFds hσOrd hres)
      (hB.iotaRhs_hasType s₀ c hallow hΓ hps' hms' hmins hfds hrecFds)
    rw [hBodyEq] at hBeta
    have hStep1 : E[Γ] ⊢ publicRuleSaturatedRedex E η ls l d (.inl s₀) c ≡
        (E.get η).block.iotaRhs η ls l ps' ms' adaptMins s₀ c fds recFds :
        publicRuleRedexRet E η ls d (.inl s₀) c := hBeta.trans hIota
    exact hStep1.trans (hAdaptBeta _ ((E.get η).block.iotaIHs η ls l ps' ms' adaptMins s₀ c fds recFds) rfl
      (fun _ => rfl) hStep1.right)
  | inr a =>
    have hps'Eq : (fun q => ((ι.auxCtors a c).fieldParams psPref q).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c))) = ps' := hpsToPos
    have hfd'Eq : ∀ f, ((ι.auxCtors a c).fieldOrdinary (ζ₁ := ζ) (ℓ := ℓ) f).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c)) = fds f := hfieldOrd
    have hrfd'Eq : ∀ r, ((ι.auxCtors a c).fieldRecursive (ζ₁ := ζ) (ℓ := ℓ) r).subst (fieldPermSubst (n := ι.casesEnd) (d.ctorPerm (.inr a) c)) = recFds r := hfieldRec
    have hfds : ∀ f : Fin (ι.auxCtors a c).ctorNfields, E[Γ] ⊢ fds f :
        let B := (E.get η).block; let aux := B.auxSorts a; let I_a := (E.get aux.head).block
        let c' := c.cast aux.nctors_eq.symm
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{B.auxLevels a ls}.subst
          (Fin.append (B.auxParams η a ls ps') fun prev : Fin f.val => fds (prev.castLE f.isLt.le)) := fun f => by
      have h := (hB.auxFieldOrdinary a c f hpsPref).substitution hToPos
      change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inr a) c) ((d.srcFields (.inr a) c){ls})] ⊢ _ : _
      simpa [Expr.subst_subst, Subst.append_comp, Inductive.auxParams_subst, hps'Eq, hfd'Eq] using h
    have hrecFds : ∀ r : Fin (ι.auxCtors a c).ctorNrecFields, E[Γ] ⊢ recFds r :
        let B := (E.get η).block; let aux := B.auxSorts a; let I_a := (E.get aux.head).block
        let c' := c.cast aux.nctors_eq.symm
        ((I_a.ctors aux.sort c').recursive (r.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (B.auxLevels a ls) (B.auxParams η a ls ps')
          (Fin.append (B.auxParams η a ls ps') fun g => fds (g.cast (aux.ctorArity_eq c).1)) := fun r => by
      have h := (hB.auxFieldRecursive a c r hΓPref hpsPref).substitution hToPos
      change E[prefixCtx ++ Ctx.substN psPref (ι.allCtorArity (.inr a) c) ((d.srcFields (.inr a) c){ls})] ⊢ _ : _
      simpa [RecField.instantiatedType_subst, Subst.append_comp, Inductive.auxParams_subst, hps'Eq, hfd'Eq, hrfd'Eq] using h
    have hBodyEq : H.body.subst args = E.auxIotaLhs η ls l ps' ms' adaptMins a c fds recFds := by
      dsimp only [H, recrHeadSpecWithPerm, Env.auxIotaLhs]
      simp only [Expr.subst, hArgParam, hArgMotive, hArgIndex, hArgMajor]; rfl
    have hIota := Defeq.auxIota hallow hps' hms' hmins hfds hrecFds
      (hB.auxIotaType_isType a c hΓ hps' (hms' (.inr a)) hfds hrecFds)
      (hB.auxIotaLhs_hasType a c hallow hΓ hps' hms' hmins hfds hrecFds)
      (hB.auxIotaRhs_hasType a c hallow hΓ hps' hms' hmins hfds hrecFds)
    rw [hBodyEq] at hBeta
    have hStep1 : E[Γ] ⊢ publicRuleSaturatedRedex E η ls l d (.inr a) c ≡
        (E.get η).block.auxIotaRhs η ls l ps' ms' adaptMins a c fds recFds :
        publicRuleRedexRet E η ls d (.inr a) c := hBeta.trans hIota
    exact hStep1.trans (hAdaptBeta _ ((E.get η).block.auxIotaIHs η ls l ps' ms' adaptMins a c fds recFds) rfl
      (fun _ => rfl) hStep1.right)

end PublicRecursor

/-! ### 4. Auxiliary former head equivalence (`extAuxTerm_apps_defeq_indHead`) -/

section AuxHeadEquiv

/-- Two lambdas with `CtxEquiv` binder telescopes and identical body are definitionally equal at the
first Π-type. -/
private theorem ctx_lam_congr_ctxEquiv' {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} (Δ₁ Δ₂ : Ctx ζ ℓ n (n + k)) (body ret : Expr ζ ℓ (n + k)) {uRet : Level ℓ},
      CtxEquiv E (Γ ++ Δ₁) (Γ ++ Δ₂) →
      (E[Γ ++ Δ₁] ⊢ ok) →
      (E[Γ ++ Δ₂] ⊢ ok) →
      (E[Γ ++ Δ₁] ⊢ ret : .sort uRet) →
      (E[Γ ++ Δ₁] ⊢ body : ret) →
      E[Γ] ⊢ Δ₁.lam body ≡ Δ₂.lam body : Δ₁.pi ret := by
  intro k Δ₁
  have hteleLe : ∀ {α : Nat → Type _} {a b : Nat}, Tele α a b → a ≤ b := by
    intro α a b t; induction t with
    | nil => exact Nat.le_refl _
    | snoc _ _ ih => exact Nat.le_succ_of_le ih
  induction Δ₁ using Tele.addInduction with
  | nil =>
    intro Δ₂ body ret _ _ _ _ _ hbody
    cases Δ₂ with
    | nil => exact hbody
    | snoc Δ₂' _ => exact absurd (hteleLe Δ₂') (Nat.not_le_of_gt (Nat.lt_succ_self _))
  | snoc m Δ₁' A₁ ih =>
    intro Δ₂ body ret uRet hEq hwf₁ hwf₂ hret hbody
    cases Δ₂ with
    | snoc Δ₂' A₂ =>
      cases hEq with
      | snoc hEq' hA =>
        cases hwf₁ with
        | snoc hwf₁' hA₁ =>
          cases hwf₂ with
          | snoc hwf₂' hA₂ =>
            obtain ⟨uA₁, hA₁⟩ := hA₁
            obtain ⟨uA₂, hA₂⟩ := hA₂
            have hAeq : E[Γ ++ Δ₁'] ⊢ A₁ ≡ A₂ : .sort uA₁ := by
              have hgo : ∀ {X Y : Expr ζ ℓ _}, (E[Γ ++ Δ₁'] ⊢ X ≡ Y typ) →
                  (E[Γ ++ Δ₁'] ⊢ X : .sort uA₁) → E[Γ ++ Δ₁'] ⊢ X ≡ Y : .sort uA₁ := by
                intro X Y h; induction h with
                | single h =>
                  intro hX
                  obtain ⟨v, hXY⟩ := h
                  have hsort := Defeq.uniqTy hE hwf₁' hX hXY.left
                  exact hsort.symm.conv hXY
                | tail _ h ih2 =>
                  intro hX
                  have h1 := ih2 hX
                  obtain ⟨v, hYZ⟩ := h
                  have hsort := Defeq.uniqTy hE hwf₁' h1.right hYZ.left
                  exact h1.trans (hsort.symm.conv hYZ)
              exact hgo hA hA₁
            have hlam₁ : E[Γ ++ Δ₁'] ⊢ .lam A₁ body ≡ .lam A₂ body : .forallE A₁ ret := by
              have hret_A2 : E[(Γ ++ Δ₁').snoc A₂] ⊢ ret : .sort uRet :=
                ctxEquiv_toRight (.snoc (ctxEquiv_refl hwf₁') hA) hret
              have hbody_A2 : E[(Γ ++ Δ₁').snoc A₂] ⊢ body : ret :=
                ctxEquiv_toRight (.snoc (ctxEquiv_refl hwf₁') hA) hbody
              exact .lamDF hAeq hret hret_A2 hbody hbody_A2
            have hpiSort : E[Γ ++ Δ₁'] ⊢ .forallE A₁ ret : .sort (.imax uA₁ uRet) :=
              .forallEDF hA₁ hret hret
            have hstep2 := ih Δ₂' (.lam A₂ body) (.forallE A₁ ret)
              hEq' hwf₁' hwf₂' hpiSort hlam₁.right
            have hlamDiff : E[Γ] ⊢ Ctx.lam (.lam A₁ body) Δ₁' ≡ Ctx.lam (.lam A₂ body) Δ₁' : Ctx.pi (.forallE A₁ ret) Δ₁' := by
              have hgoL : ∀ {r : Nat} (Θ : Ctx ζ ℓ n (n + r)) {e₁ e₂ T : Expr ζ ℓ (n + r)},
                  (E[Γ ++ Θ] ⊢ ok) → (E[Γ ++ Θ] ⊢ e₁ ≡ e₂ : T) →
                  E[Γ] ⊢ Θ.lam e₁ ≡ Θ.lam e₂ : Θ.pi T := by
                intro r Θ; induction Θ using Tele.addInduction with
                | nil => intro _ _ _ _ h; exact h
                | snoc r' Θ' B ihr =>
                  intro e₁ e₂ T hwf he
                  cases hwf with
                  | snoc hwf' hB =>
                    obtain ⟨uB, hB⟩ := hB
                    obtain ⟨_, hT⟩ := he.regular
                    exact ihr hwf' (.lamDF hB hT hT he he)
              exact hgoL Δ₁' hwf₁' hlam₁
            exact hlamDiff.trans hstep2

/-- In `E₁ = P.E.snoc (.inductive (blockOf P b syn bev))`, applying `extAuxTerm a ls` to typed
parameters `ps` is definitionally equal to applying the container's `indHeadSpec` to `auxParams a`
substituted by `ps`. -/
theorem extAuxTerm_apps_defeq_indHead (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) {ℓ n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0 n}
    (ls : Fin syn.universes.length → Level ℓ)
    (ps : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ n)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hps : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ps ⊣
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{ls}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let e := bev.entry a
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    E₁[Γ] ⊢ (extAuxTerm P b syn bev a ls).wkClosed.apps ps ≡
      (indHeadSpec E₁ (.there e.η) e.sort (fun k => (e.us k){ls})).term.wkClosed.apps
        (fun q => ((auxParams P b syn bev a q){ls}).subst ps) :
      (Ctx.substN ps (bev.fe.nidx (Fin.natAdd b.types.length a))
        (((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls})).pi (.sort bev.fe.level{ls}) := by
  intro I E₁ e stepSig
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hBa := hE₁.inductiveWF (.there e.η)
  have hParamsEq : (E₁.get .here).block.params = bev.fe.params.map stepSig := rfl
  have hpsTyped : ∀ q : Fin (blockSig P b syn bev).nparams,
      E₁[Γ] ⊢ ps q : (E₁.get .here).block.paramType ls ps q := by
    intro q
    have hv := hps q
    have hget : ((E₁.get .here).block.params{ls}).get q =
        ((Ctx.entry (E₁.get .here).block.params (p := q.val) (Nat.zero_le _) q.isLt){ls}).rename
          (Fin.castLE q.isLt.le) := by
      rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Ctx.entry_instL]
    rw [hget, Expr.rename_subst] at hv
    unfold Inductive.paramType
    convert hv using 2; funext u; simp [Subst.precomp]
  have hAuxPs : ∀ q : Fin e.J.nparams,
      E₁[Γ] ⊢ ((auxParams P b syn bev a q){ls}).subst ps :
        (E₁.get (.there e.η)).block.paramType (fun k => (e.us k){ls})
          (fun q => ((auxParams P b syn bev a q){ls}).subst ps) q := by
    intro q
    have h := hB.auxParams_typed a q hpsTyped
    have hauxEq : (E₁.get .here).block.auxParams .here a ls ps =
        fun q' => ((auxParams P b syn bev a q'){ls}).subst ps :=
      funext fun q' => Layered.Check.auxParams_here_var P.E I a ls ps q'
    have hauxLvl : (E₁.get .here).block.auxLevels a ls = fun k => (e.us k){ls} := rfl
    rwa [hauxEq, hauxLvl] at h
  have hAuxPsSub : E₁[Γ] ⊢ (fun q => ((auxParams P b syn bev a q){ls}).subst ps) ⊣
      (E₁.get (.there e.η)).block.params{fun k => (e.us k){ls}} :=
    params_substWF hAuxPs
  -- Step 1: Partial β-reduction of LHS `(extAuxTerm a ls).wkClosed.apps ps`
  have hΔ₁ : TeleWF E₁ (fun _ => True) .nil ((bev.fe.params.map stepSig){ls}) := by
    simpa [hParamsEq] using hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΔ₂ : TeleWF E₁ (fun _ => True) ((bev.fe.params.map stepSig){ls})
      (((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}) := by
    have h1 := (bev.fe.indices_wf (Fin.natAdd b.types.length a)).map (Env.Prefix.step (entry := .inductive I) .refl)
    exact h1.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓL : E₁[(bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}] ⊢ ok :=
    hΔ₂.appendCtxWF (by simpa using hΔ₁.appendCtxWF .nil)
  let pVars : Fin (blockSig P b syn bev).nparams → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)) :=
    fun p => .var ⟨p.val, by have hp : p.val < bev.fe.np := p.isLt; omega⟩
  have hLbody : E₁[(bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}] ⊢
      .ind (.there e.η) e.sort (fun k => (e.us k){ls})
        (fun q => ((auxParams P b syn bev a q){ls}).subst pVars)
        (fun i => .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩) :
      .sort bev.fe.level{ls} := by
    have hpsL : ∀ q : Fin (blockSig P b syn bev).nparams, E₁[(bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}] ⊢
        pVars q : (E₁.get .here).block.paramType ls pVars q := fun q => by
      have hq : q.val < bev.fe.np := q.isLt
      have hv := hΓL.var ⟨q.val, by omega⟩
      have hget : (((bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}).get ⟨q.val, by omega⟩) =
          (E₁.get .here).block.paramType ls pVars q := by
        unfold Inductive.paramType
        conv_lhs => rw [Ctx.get_eq_entry_rename _ _ q.val (by omega) (by simp),
          Ctx.entry_append_left _ _ (Nat.zero_le _) hq]
        rw [← Ctx.entry_instL, ← Expr.subst_vars]; rfl
      rwa [hget] at hv
    have hauxPsL : ∀ q : Fin e.J.nparams,
        E₁[(bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}] ⊢
          ((auxParams P b syn bev a q){ls}).subst pVars :
          (E₁.get (.there e.η)).block.paramType (fun k => (e.us k){ls})
            (fun q => ((auxParams P b syn bev a q){ls}).subst pVars) q := fun q => by
      have h := hB.auxParams_typed a q hpsL
      have hauxEq : (E₁.get .here).block.auxParams .here a ls pVars =
          fun q' => ((auxParams P b syn bev a q'){ls}).subst pVars :=
        funext fun q' => Layered.Check.auxParams_here_var P.E I a ls pVars q'
      have hauxLvl : (E₁.get .here).block.auxLevels a ls = fun k => (e.us k){ls} := rfl
      rwa [hauxEq, hauxLvl] at h
    have hisL : ∀ i : Fin (e.J.nindices e.sort),
        E₁[(bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}] ⊢
          .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩ :
          (E₁.get (.there e.η)).block.indexType (fun k => (e.us k){ls}) e.sort
            (fun q => ((auxParams P b syn bev a q){ls}).subst pVars)
            (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i := fun i => by
      have hv := hΓL.var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩
      have hteq := ((auxIdxEq_noRec P b syn bev hlay a i).mono (K₂ := .all) (fun _ _ _ => trivial)).instLevel ls
      rw [Ctx.get_instL, Ctx.map_append, Ctx.instL_append] at hteq
      have hidxInst : (((E₁.get (I.auxSorts a).head.there).block.indexType (I.auxSorts a).levels (I.auxSorts a).sort
            (fun q => ((I.auxSorts a).params q).subst (fun p : Fin (blockSig P b syn bev).nparams => Expr.var (n := (blockSig P b syn bev).nparams + bev.fe.nidx (Fin.natAdd b.types.length a)) ⟨p.val, by omega⟩))
            (fun j => .var ⟨(blockSig P b syn bev).nparams + (j.cast (I.auxSorts a).nindices_eq).val, by have := (j.cast (I.auxSorts a).nindices_eq).isLt; dsimp [blockSig] at this ⊢; omega⟩) i){ls}) =
          (E₁.get (.there e.η)).block.indexType (fun k => (e.us k){ls}) e.sort
            (fun q => ((auxParams P b syn bev a q){ls}).subst pVars)
            (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i := by
        dsimp only [I, blockOf]
        rw [Inductive.indexType_instL]
        simp only [pVars, Expr.instL_subst, InstLevel.inst_tuple]; rfl
      have hconv := hteq.conv hv
      exact hidxInst ▸ hconv
    have hind := Defeq.indDF hauxPsL hisL
    have hlvl : (E₁.get (.there e.η)).block.level{fun k => (e.us k){ls}} = bev.fe.level{ls} := by
      have hblk : (E₁.get (.there e.η)).block.level = (P.E.get e.η).block.level := by
        change ((P.E.get e.η).map (.step .refl)).block.level = (P.E.get e.η).block.level
        rw [Entry.block_map]; rfl
      rw [hblk, ← Level.inst_inst, e.level_eq]
    rwa [hlvl] at hind
  have hBetaL := ctx_lam_wkClosed_apps_beta_partial
    ((bev.fe.params.map stepSig){ls}) (((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls})
    _ (.sort bev.fe.level{ls}) ps hΔ₁ hΔ₂ (.sortDF) hLbody hps
  have hLlamEq : ((((bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}).lam
        (.ind (.there e.η) e.sort (fun k => (e.us k){ls})
          (fun q => ((auxParams P b syn bev a q){ls}).subst pVars)
          (fun i => .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩))).wkClosed.apps ps) =
      (extAuxTerm P b syn bev a ls).wkClosed.apps ps := by
    unfold extAuxTerm
    rw [Ctx.instL_append, Ctx.map_append, Ctx.map_instL, Ctx.map_instL]
  rw [hLlamEq] at hBetaL
  -- Step 2: Partial β-reduction of RHS `(indHeadSpec E₁ (.there e.η) ...).term.wkClosed.apps (auxParams{ls}[ps])`
  let ls_c : Fin e.J.nlevels → Level ℓ := fun k => (e.us k){ls}
  let ps_c : Fin e.J.nparams → Expr _ ℓ n := fun q => ((auxParams P b syn bev a q){ls}).subst ps
  have hΔ₁R : TeleWF E₁ (fun _ => True) .nil ((E₁.get (.there e.η)).block.params{ls_c}) := by
    simpa using hBa.params.instLevel (Q := fun _ => True) ls_c fun _ => trivial
  have hΔ₂R : TeleWF E₁ (fun _ => True) ((E₁.get (.there e.η)).block.params{ls_c})
      (((E₁.get (.there e.η)).block.indices e.sort){ls_c}) := by
    simpa using (hBa.indices e.sort).instLevel (Q := fun _ => True) ls_c fun _ => trivial
  have hΓR : E₁[(E₁.get (.there e.η)).block.params{ls_c} ++ ((E₁.get (.there e.η)).block.indices e.sort){ls_c}] ⊢ ok :=
    hΔ₂R.appendCtxWF (by simpa using hΔ₁R.appendCtxWF .nil)
  have hRbody : E₁[(E₁.get (.there e.η)).block.params{ls_c} ++ ((E₁.get (.there e.η)).block.indices e.sort){ls_c}] ⊢
      .ind (.there e.η) e.sort ls_c (fun q => .var ⟨q.val, by omega⟩)
        (fun i => .var ⟨e.J.nparams + i.val, by omega⟩) : .sort bev.fe.level{ls} := by
    have h1 := (indHeadSpec_wf (η := .there e.η) (s := e.sort) (ls := ls_c) hE₁).2
    have hlvl : (E₁.get (.there e.η)).block.level{ls_c} = bev.fe.level{ls} := by
      have hblk : (E₁.get (.there e.η)).block.level = (P.E.get e.η).block.level := by
        change ((P.E.get e.η).map (.step .refl)).block.level = (P.E.get e.η).block.level
        rw [Entry.block_map]; rfl
      rw [hblk, ← Level.inst_inst, e.level_eq]
    simpa [indHeadSpec, Inductive.argTele, Ctx.instL_append, hlvl] using h1
  have hBetaR := ctx_lam_wkClosed_apps_beta_partial
    ((E₁.get (.there e.η)).block.params{ls_c}) (((E₁.get (.there e.η)).block.indices e.sort){ls_c})
    _ (.sort bev.fe.level{ls}) ps_c hΔ₁R hΔ₂R (.sortDF) hRbody hAuxPsSub
  -- Step 3: Compare the two resulting lambdas via `ctx_lam_congr_ctxEquiv`!
  let ΔL := Ctx.substN ps (bev.fe.nidx (Fin.natAdd b.types.length a))
    (((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls})
  let ΔR_raw := Ctx.substN ps_c (e.J.nindices e.sort) (((E₁.get (.there e.η)).block.indices e.sort){ls_c})
  let ΔR : Ctx _ ℓ n (n + bev.fe.nidx (Fin.natAdd b.types.length a)) := ΔR_raw.castEnd (by rw [e.nidx_eq])
  have hCtxEqBase : CtxEquiv E₁
      (bev.fe.params.map stepSig ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig)
      (bev.fe.params.map stepSig ++
        ((((E₁.get (.there e.η)).block.indices e.sort){e.us}).substN (auxParams P b syn bev a) (e.J.nindices e.sort)
          |>.castEnd (by rw [e.nidx_eq]))) := by
    have h0 := primMap_ctxEquiv P b syn bev (auxIdxEq_pub_ctxEquiv P b syn bev hlay a)
    have hNoRecToAll : ∀ {m : Nat} {G₁ G₂ : Ctx _ syn.universes.length 0 m},
        Layered.Check.CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
      intro m G₁ G₂ h; induction h with
      | nil => exact .nil
      | snoc _ hA ih => exact .snoc ih (hA.mono (K₂ := .all) (fun _ _ _ => trivial))
    have h1 := hNoRecToAll h0
    have hL1 : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++
        (bev.fe.indices (Fin.natAdd b.types.length a)).map (Leap.SessionTheory.famAxPrefix P.ζ syn.universes.length b.types.length)) =
        bev.fe.params.map stepSig ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig := by
      rw [primMapCtx, axMapCtx_append]; congr 1
      · exact axMapCtx_of_prefix _ _ _
      · exact axMapCtx_of_prefix _ _ _
    have hR1 : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++
        (((((P.E.get e.η).block.indices e.sort).map (Leap.SessionTheory.famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).substN e.d (e.J.nindices e.sort)
          |>.castEnd (by rw [e.nidx_eq]))) =
        bev.fe.params.map stepSig ++
          ((((E₁.get (.there e.η)).block.indices e.sort){e.us}).substN (auxParams P b syn bev a) (e.J.nindices e.sort)
            |>.castEnd (by rw [e.nidx_eq])) := by
      have hcastAx : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx _ syn.universes.length bev.fe.np m₁),
          axMapCtx stepSig (primTerm P b syn bev) (Θ.castEnd hm) =
            (axMapCtx stepSig (primTerm P b syn bev) Θ).castEnd hm := by
        intro _ _ hm _; subst hm; rfl
      have hAxSubstN : ∀ {a₁ b₁ k : Nat} (σ : Subst _ syn.universes.length a₁ b₁)
          (Θ : Ctx _ syn.universes.length a₁ (a₁ + k)),
          axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN σ k Θ) =
            Ctx.substN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) k
              (axMapCtx stepSig (primTerm P b syn bev) Θ) := by
        intro a₁ b₁ k σ Θ
        induction Θ using Tele.addInduction with
        | nil => rfl
        | snoc m Θ' A ih =>
          change (axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN σ m Θ')).snoc
              (axMap stepSig (primTerm P b syn bev) (A.subst (σ.liftN m))) =
            (Ctx.substN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) m
              (axMapCtx stepSig (primTerm P b syn bev) Θ')).snoc
              ((axMap stepSig (primTerm P b syn bev) A).subst
                (Subst.liftN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) m))
          rw [ih, ← axMap_subst]
          congr 1; congr 1; funext v
          cases v using Fin.addCases with
          | left u => rw [Subst.liftN_castAdd, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename, axMap_rename]
          | right j => rw [Subst.liftN_var, Subst.liftN_var]; rfl
      rw [primMapCtx, axMapCtx_append]; congr 1
      · exact axMapCtx_of_prefix _ _ _
      · rw [hcastAx]; congr 1
        rw [hAxSubstN]; congr 1
        rw [← Ctx.map_instL, axMapCtx_of_prefix, Ctx.map_instL]
        congr 1; change _ = ((P.E.get e.η).map stepSig).block.indices e.sort; rw [Entry.block_map]; rfl
    rwa [hL1, hR1] at h1
  have hCtxEqΓ : CtxEquiv E₁ (Γ ++ ΔL) (Γ ++ ΔR) := by
    -- Instantiate `hCtxEqBase` at `ls` and substitute `ps`:
    have hInst : ∀ {m : Nat} {G₁ G₂ : Ctx _ syn.universes.length 0 m},
        CtxEquiv E₁ G₁ G₂ → CtxEquiv E₁ G₁{ls} G₂{ls} := by
      intro m G₁ G₂ h; induction h with
      | nil => exact .nil
      | @snoc _ Γ₁ _ t₁ t₂ _ hA ih =>
        have hAi : E₁[Γ₁{ls}] ⊢ t₁{ls} ≡ t₂{ls} typ := by
          induction hA with
          | single h => obtain ⟨u, hd⟩ := h; exact .single ⟨u{ls}, hd.instLevel ls⟩
          | tail _ h ih2 => obtain ⟨u, hd⟩ := h; exact .tail ih2 ⟨u{ls}, hd.instLevel ls⟩
        exact .snoc ih hAi
    have h1 := hInst hCtxEqBase
    rw [Ctx.instL_append, Ctx.instL_append] at h1
    have hteleLe : ∀ {α : Nat → Type _} {a b : Nat}, Tele α a b → a ≤ b := by
      intro α a b t; induction t with
      | nil => exact Nat.le_refl _
      | snoc _ _ ih => exact Nat.le_succ_of_le ih
    have hSubEq : ∀ {m₀ k : Nat} (Δ₀ : Ctx _ ℓ 0 m₀) (σ : Subst _ ℓ m₀ n)
        (_hσ : E₁[Γ] ⊢ σ ⊣ Δ₀) (T₁ T₂ : Ctx _ ℓ m₀ (m₀ + k)),
        CtxEquiv E₁ (Δ₀ ++ T₁) (Δ₀ ++ T₂) →
        (E₁[Γ ++ Ctx.substN σ k T₁] ⊢ ok) →
        CtxEquiv E₁ (Γ ++ Ctx.substN σ k T₁) (Γ ++ Ctx.substN σ k T₂) := by
      intro m₀ k Δ₀ σ hσ T₁
      induction T₁ using Tele.addInduction with
      | nil =>
        intro T₂ _ _
        cases T₂ with
        | nil => exact ctxEquiv_refl hΓ
        | snoc T₂' _ => exact absurd (hteleLe T₂') (Nat.not_le_of_gt (Nat.lt_succ_self _))
      | snoc m T₁' A₁ ih =>
        intro T₂ hEq hwf
        cases T₂ with
        | snoc T₂' A₂ =>
          cases hEq with | snoc hEq' hA =>
          cases hwf with | snoc hwf' _ =>
          have hprev := ih T₂' hEq' hwf'
          have hσLift : E₁[Γ ++ Ctx.substN σ m T₁'] ⊢ σ.liftN m ⊣ (Δ₀ ++ T₁') :=
            substWF_liftN_append hσ hwf'
          have hAs : E₁[Γ ++ Ctx.substN σ m T₁'] ⊢ A₁.subst (σ.liftN m) ≡ A₂.subst (σ.liftN m) typ := by
            induction hA with
            | single h => obtain ⟨u, hd⟩ := h; exact .single ⟨u, hd.substitution hσLift⟩
            | tail _ h ih2 => obtain ⟨u, hd⟩ := h; exact .tail ih2 ⟨u, hd.substitution hσLift⟩
          exact .snoc hprev hAs
    have hΔLwf : E₁[Γ ++ ΔL] ⊢ ok := ctxWF_substN hΓ hps hΓL
    have hres := hSubEq ((bev.fe.params.map stepSig){ls}) ps hps _ _ h1 hΔLwf
    have hLiftNInstL : ∀ {ζ : Sigs} {a b : Nat} (σ : Subst ζ syn.universes.length a b) (m : Nat) (v : Var (a + m)),
        (Subst.liftN σ m v){ls} = Subst.liftN (fun u => (σ u){ls}) m v := by
      intro ζ a b σ m
      induction m with
      | zero => intro v; rfl
      | succ m ih =>
        intro v; cases v using Fin.lastCases with
        | last => simp [Subst.liftN, Subst.lift_last]
        | cast v =>
          simp only [Subst.liftN, Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.instL_rename, ih]
    have hSubstNInstL : ∀ {ζ : Sigs} {a b k : Nat} (σ : Subst ζ syn.universes.length a b)
        (Θ : Ctx ζ syn.universes.length a (a + k)),
        (Ctx.substN σ k Θ){ls} = Ctx.substN (fun v => (σ v){ls}) k Θ{ls} := by
      intro ζ a b k σ Θ
      induction Θ using Tele.addInduction with
      | nil => rfl
      | snoc m Θ' A ih =>
        change (Ctx.substN σ m Θ'){ls}.snoc ((A.subst (σ.liftN m)){ls}) =
          (Ctx.substN (fun v => (σ v){ls}) m Θ'{ls}).snoc (A{ls}.subst (Subst.liftN (fun v => (σ v){ls}) m))
        rw [ih, Expr.instL_subst]
        congr 1; congr 1; funext v; exact hLiftNInstL σ m v
    have hSubstNComp : ∀ {ζ : Sigs} {a b c k : Nat} (σ₁ : Subst ζ ℓ a b) (σ₂ : Subst ζ ℓ b c)
        (Θ : Ctx ζ ℓ a (a + k)),
        Ctx.substN σ₂ k (Ctx.substN σ₁ k Θ) = Ctx.substN (Subst.comp σ₁ σ₂) k Θ := by
      intro ζ a b c k σ₁ σ₂ Θ
      induction Θ using Tele.addInduction with
      | nil => rfl
      | snoc m Θ' A ih =>
        change (Ctx.substN σ₂ m (Ctx.substN σ₁ m Θ')).snoc
            ((A.subst (σ₁.liftN m)).subst (σ₂.liftN m)) =
          (Ctx.substN (Subst.comp σ₁ σ₂) m Θ').snoc (A.subst ((Subst.comp σ₁ σ₂).liftN m))
        rw [ih]
        exact congrArg (Tele.snoc _) (by rw [Expr.subst_subst, Subst.liftN_comp])
    have hR2 : Ctx.substN ps (bev.fe.nidx (Fin.natAdd b.types.length a))
        (((((E₁.get (.there e.η)).block.indices e.sort){e.us}).substN (auxParams P b syn bev a) (e.J.nindices e.sort)
          |>.castEnd (by rw [e.nidx_eq])){ls}) = ΔR := by
      dsimp only [ΔR, ΔR_raw]
      rw [ctx_instL_castEnd, Ctx.substN_castEnd]
      · congr 1
        rw [hSubstNInstL, hSubstNComp]
        simp only [Ctx.instL_instL, ls_c, ps_c]
        rfl
      · exact congrArg (n + ·) e.nidx_eq
    rwa [hR2] at hres
  have hΔLwf : E₁[Γ ++ ΔL] ⊢ ok := ctxWF_substN hΓ hps hΓL
  have hΔRwf : E₁[Γ ++ ΔR] ⊢ ok := ctxEquiv_wf_right hCtxEqΓ hΔLwf
  have hpsLiftL : E₁[Γ ++ ΔL] ⊢ Subst.liftN ps (bev.fe.nidx (Fin.natAdd b.types.length a)) ⊣
      ((bev.fe.params.map stepSig){ls} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){ls}) :=
    substWF_liftN_append hps hΔLwf
  have hLbodySubst := hLbody.substitution hpsLiftL
  have hLamEq := ctx_lam_congr_ctxEquiv' hE₁ ΔL ΔR _ (.sort bev.fe.level{ls}) hCtxEqΓ hΔLwf hΔRwf .sortDF hLbodySubst
  let ζ₁ := P.ζ.snoc (.inductive (blockSig P b syn bev))
  have hRlamMatch : ΔR.lam ((Expr.ind (.there e.η) e.sort ls_c
        (fun q => ((auxParams P b syn bev a q){ls}).subst pVars)
        (fun i => .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩)).subst
      (Subst.liftN ps (bev.fe.nidx (Fin.natAdd b.types.length a)))) =
      ΔR_raw.lam ((Expr.ind (.there e.η) e.sort ls_c
        (fun q => .var ⟨q.val, by have := q.isLt; omega⟩) (fun i => .var ⟨e.J.nparams + i.val, by have := i.isLt; omega⟩)).subst
      (Subst.liftN ps_c (e.J.nindices e.sort))) := by
    have hcastLam : ∀ {ζ : Sigs} {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ n m₁) (B : Expr ζ ℓ m₁),
        Ctx.lam (B.rename (Fin.cast hm)) (Θ.castEnd hm) = Ctx.lam B Θ := by
      intro _ _ _ hm _ _; subst hm
      rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
    have hliftCast : ∀ {ζ : Sigs} {a b : Nat} (σ : Subst ζ ℓ a b) (k : Nat) (v : Fin a),
        σ.liftN k (v.castAdd k) = (σ v).rename (Fin.castAdd k) := by
      intro ζ a b σ k
      induction k with
      | zero => intro v; change σ v = (σ v).rename Ren.id; exact (Expr.rename_id _).symm
      | succ k ih =>
        intro v
        change (σ.liftN k).lift (v.castAdd k).castSucc = _
        rw [Subst.lift_castSucc, ih v]
        simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext w; ext; simp [Ren.comp, Ren.wkFrom, show w.val < b + k by omega]
    have hliftNat : ∀ {ζ : Sigs} {a b : Nat} (σ : Subst ζ ℓ a b) (k : Nat) (j : Fin k),
        σ.liftN k (Fin.natAdd a j) = .var (Fin.natAdd b j) := by
      intro ζ a b σ k
      induction k with
      | zero => intro j; exact Fin.elim0 j
      | succ k ih =>
        intro j; cases j using Fin.lastCases with
        | last =>
          have h1 : Fin.natAdd a (Fin.last k) = Fin.last (a + k) := Fin.ext (by simp)
          have h2 : Fin.natAdd b (Fin.last k) = Fin.last (b + k) := Fin.ext (by simp)
          change (σ.liftN k).lift (Fin.natAdd a (Fin.last k)) = _
          rw [h1, h2, Subst.lift_last]
        | cast j =>
          have h1 : Fin.natAdd a j.castSucc = (Fin.natAdd a j).castSucc := Fin.ext (by simp)
          change (σ.liftN k).lift (Fin.natAdd a j.castSucc) = _
          rw [h1, Subst.lift_castSucc, ih j]
          simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd b j).isLt, ↓reduceDIte]
          exact congrArg Expr.var (Fin.ext (by simp))
    rw [← hcastLam (congrArg (n + ·) e.nidx_eq) ΔR_raw]
    congr 1
    simp only [Expr.subst, Expr.rename]
    congr 1
    · funext q
      rw [Expr.subst_subst]
      have hv1 : (⟨q.val, by have := q.isLt; omega⟩ : Var (e.J.nparams + e.J.nindices e.sort)) = Fin.castAdd (e.J.nindices e.sort) q := Fin.ext rfl
      rw [hv1, hliftCast, Expr.rename_rename]
      dsimp only [ps_c]
      rw [Expr.subst_rename]
      congr 1; funext u
      simp only [pVars, Subst.comp, Subst.rename]
      have hu1 : (⟨u.val, by have := u.isLt; omega⟩ : Var (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a))) =
          Fin.castAdd (bev.fe.nidx (Fin.natAdd b.types.length a)) u := Fin.ext rfl
      rw [hu1]; simp only [Expr.subst]; rw [hliftCast]
      congr 1
    · funext i
      have hv1 : (⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩ :
          Var (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a))) =
          Fin.natAdd bev.fe.np (i.cast e.nidx_eq) := Fin.ext rfl
      have hv2 : (⟨e.J.nparams + i.val, by have := i.isLt; omega⟩ : Var (e.J.nparams + e.J.nindices e.sort)) =
          Fin.natAdd e.J.nparams i := Fin.ext rfl
      rw [hv1, hv2, hliftNat, hliftNat, Expr.rename]
      rfl
  rw [hRlamMatch] at hLamEq
  have hPiEq : E₁[Γ] ⊢ ΔR_raw.pi (.sort bev.fe.level{ls}) ≡ ΔL.pi (.sort bev.fe.level{ls}) typ := by
    have hcastPi : ∀ {ζ : Sigs} {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ n m₁) (B : Expr ζ ℓ m₁),
        Ctx.pi (B.rename (Fin.cast hm)) (Θ.castEnd hm) = Ctx.pi B Θ := by
      intro _ _ _ hm _ _; subst hm
      rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
    have h1 : ΔR.pi (.sort bev.fe.level{ls}) = ΔR_raw.pi (.sort bev.fe.level{ls}) := by
      simpa [Expr.rename] using hcastPi (congrArg (n + ·) e.nidx_eq) ΔR_raw (.sort bev.fe.level{ls})
    rw [← h1]
    have hteleLe : ∀ {α : Nat → Type _} {a b : Nat}, Tele α a b → a ≤ b := by
      intro α a b t; induction t with
      | nil => exact Nat.le_refl _
      | snoc _ _ ih => exact Nat.le_succ_of_le ih
    -- `CtxEquiv` implies `ΔR.pi S ≡ ΔL.pi S`
    have hgoPi : ∀ {k : Nat} (T₁ T₂ : Ctx ζ₁ ℓ n (n + k)) (B : Expr ζ₁ ℓ (n + k)) {uB : Level ℓ},
        CtxEquiv E₁ (Γ ++ T₁) (Γ ++ T₂) → (E₁[Γ ++ T₁] ⊢ ok) → (E₁[Γ ++ T₁] ⊢ B : .sort uB) →
        E₁[Γ] ⊢ T₁.pi B ≡ T₂.pi B typ := by
      intro k T₁; induction T₁ using Tele.addInduction with
      | nil =>
        intro T₂ B uB _ _ hB
        cases T₂ with
        | nil => exact .single ⟨uB, hB⟩
        | snoc T₂' _ => exact absurd (hteleLe T₂') (Nat.not_le_of_gt (Nat.lt_succ_self _))
      | snoc m T₁' A₁ ih =>
        intro T₂ B uB hEq hwf hB
        cases T₂ with | snoc T₂' A₂ =>
        cases hEq with | snoc hEq' hA =>
        cases hwf with | snoc hwf' hA₁ =>
        obtain ⟨uA₁, hA₁⟩ := hA₁
        have hAeq : E₁[Γ ++ T₁'] ⊢ A₁ ≡ A₂ : .sort uA₁ := by
          have hgo : ∀ {X Y : Expr ζ₁ ℓ _}, (E₁[Γ ++ T₁'] ⊢ X ≡ Y typ) →
              (E₁[Γ ++ T₁'] ⊢ X : .sort uA₁) → E₁[Γ ++ T₁'] ⊢ X ≡ Y : .sort uA₁ := by
            intro X Y h; induction h with
            | single h =>
              intro hX; obtain ⟨v, hXY⟩ := h
              exact (Defeq.uniqTy hE₁ hwf' hX hXY.left).symm.conv hXY
            | tail _ h ih2 =>
              intro hX; have h1 := ih2 hX; obtain ⟨v, hYZ⟩ := h
              exact h1.trans ((Defeq.uniqTy hE₁ hwf' h1.right hYZ.left).symm.conv hYZ)
          exact hgo hA hA₁
        have hB2 : E₁[(Γ ++ T₁').snoc A₂] ⊢ B : .sort uB :=
          ctxEquiv_toRight (.snoc (ctxEquiv_refl hwf') hA) hB
        have hstep1 : E₁[Γ ++ T₁'] ⊢ .forallE A₁ B ≡ .forallE A₂ B : .sort (.imax uA₁ uB) :=
          .forallEDF hAeq hB hB2
        have h1 := ih T₂' (.forallE A₂ B) hEq' hwf' hstep1.right
        have h2 : E₁[Γ] ⊢ Ctx.pi (.forallE A₁ B) T₁' ≡ Ctx.pi (.forallE A₂ B) T₁' typ := by
          have hgoL : ∀ {r : Nat} (Θ : Ctx ζ₁ ℓ n (n + r)) {X Y : Expr ζ₁ ℓ (n + r)} {u : Level ℓ},
              (E₁[Γ ++ Θ] ⊢ ok) → (E₁[Γ ++ Θ] ⊢ X ≡ Y : .sort u) → E₁[Γ] ⊢ Ctx.pi X Θ ≡ Ctx.pi Y Θ typ := by
            intro r Θ; induction Θ using Tele.addInduction with
            | nil => intro X Y u _ h; exact .single ⟨u, h⟩
            | snoc r' Θ' C ihr =>
              intro X Y u hwf hXY
              cases hwf with | snoc hwf' hC =>
              obtain ⟨uC, hC⟩ := hC
              exact ihr hwf' (.forallEDF hC hXY hXY)
          exact hgoL T₁' hwf' hstep1
        exact Relation.TransGen.trans h2 h1
    exact hgoPi ΔR ΔL (.sort bev.fe.level{ls}) (ctxEquiv_symm hCtxEqΓ) hΔRwf .sortDF
  have hBetaR_retyped : E₁[Γ] ⊢
      (indHeadSpec E₁ (.there e.η) e.sort ls_c).term.wkClosed.apps ps_c ≡
      ΔR_raw.lam ((Expr.ind (.there e.η) e.sort ls_c
        (fun q => .var ⟨q.val, by have := q.isLt; omega⟩) (fun i => .var ⟨e.J.nparams + i.val, by have := i.isLt; omega⟩)).subst
      (Subst.liftN ps_c (e.J.nindices e.sort))) : ΔL.pi (.sort bev.fe.level{ls}) := by
    have hR1 : ((((E₁.get (.there e.η)).block.params{ls_c} ++ ((E₁.get (.there e.η)).block.indices e.sort){ls_c}).lam
        (.ind (.there e.η) e.sort ls_c (fun q => .var ⟨q.val, by omega⟩) (fun i => .var ⟨e.J.nparams + i.val, by omega⟩))).wkClosed.apps ps_c) =
        (indHeadSpec E₁ (.there e.η) e.sort ls_c).term.wkClosed.apps ps_c := by
      simp [indHeadSpec, HeadSpec.term, Inductive.argTele, Ctx.instL_append]
    rw [hR1] at hBetaR
    exact hPiEq.conv hBetaR
  exact hBetaL.trans (hLamEq.trans hBetaR_retyped.symm)

end AuxHeadEquiv

end Model
