import Layered.Nbe.Sound.MetaleanHelpers
import LeapRefinement.Terms.Arena
import LeapRefinement.Terms.Subst

/-!
# Weakening and Renaming `ExprDenotes` Contexts

`exprDenotes_rename_ctx` transports an `ExprDenotes` + `ExprProjTeleOK` reading with no loose bound
variables along a renaming of its local telescope that commutes with the let substitutions.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
open Leap.Refinement.Terms
open Layered.Nbe

namespace Layered.Check

theorem exprProjTeleOK_proj_inv {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n : Nat}
    {e owner idx s : U32} {s' : Expr ζ ℓ n}
    {occ : Occurrence} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps_raw : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields}
    {dec : IndBlockDecor E η}
    (hc : nodes e.val = some (.Proj owner idx s))
    (hres : B.resolve owner = some occ) (hco : B.coord occ = some (.ind η sSort))
    (hdec : B.indDecor η = some dec)
    (hpt : ExprProjTeleOK E B nodes e
      (Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
        sSort c hi ls v ps_raw fieldIdx s')) :
    ExprProjTeleOK E B nodes s s' ∧
    PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx.val := by
  generalize hX : Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
    sSort c hi ls v ps_raw fieldIdx s' = X at hpt
  cases hpt with
  | proj hcp hres2 hco2 hdec2 huniq2 _ _ hps hptok =>
    rw [hc] at hcp; cases hcp
    rw [hres] at hres2; cases hres2
    rw [hco] at hco2; cases hco2
    rw [hdec] at hdec2; cases hdec2
    have hcEq := huniq2 c; subst hcEq
    have hhiEq := Subsingleton.elim ‹IsEmpty (Fin (ι.nindices sSort))› hi; subst hhiEq
    unfold Metalean.Checker.Value.canonicalProjTerm Metalean.Checker.Value.derivedProjTerm at hX
    injection hX with _ _ _ _ hls _ _ _ _ _ hsEq
    subst hls; subst hsEq
    exact ⟨hps, hptok⟩
  | _ => rw [hc] at *; simp_all


/-- Every denoted raw term has `maxBound` bounded by the telescope width `n`. -/
theorem exprDenotes_maxBound_le {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnodup Ξ φ e e') :
    ∀ {r : RawTerm}, RawTermDenotes nodes e r → r.maxBound ≤ n := by
  induction hd with
  | bound hlt hc =>
    intro r hr; cases hr with
    | bound hc' => rw [hc] at hc'; cases hc'; simpa [RawTerm.maxBound] using hlt
    | _ => simp_all
  | free hc _ =>
    intro r hr; cases hr with
    | free hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | sort hc _ =>
    intro r hr; cases hr with
    | sort hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | const hc _ _ _ _ =>
    intro r hr; cases hr with
    | const hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | natLit hc _ =>
    intro r hr; cases hr with
    | natLit hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | strLit hc _ =>
    intro r hr; cases hr with
    | strLit hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | app hc _ _ ihf iha =>
    intro r hr; cases hr with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨ihf hrf, iha hra⟩
    | _ => simp_all
  | lam hc _ _ iht ihb =>
    intro r hr; cases hr with
    | lam hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨iht hrt, Nat.sub_le_of_le_add (ihb hrb)⟩
    | _ => simp_all
  | pi hc _ _ iht ihb =>
    intro r hr; cases hr with
    | pi hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨iht hrt, Nat.sub_le_of_le_add (ihb hrb)⟩
    | _ => simp_all
  | letE hc _ _ _ iht ihv ihb =>
    intro r hr; cases hr with
    | letE hc' hrt hrv hrb =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨iht hrt, ihv hrv, Nat.sub_le_of_le_add (ihb hrb)⟩
    | _ => simp_all
  | proj hc _ _ _ _ _ _ _ _ _ _ ihs =>
    intro r hr; cases hr with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      simpa [RawTerm.maxBound] using ihs hrs
    | _ => simp_all


/-- General one-step or multi-step weakening of `ExprDenotes` + `ExprProjTeleOK` for terms with
no loose bound variables (`r.maxBound = 0`), transported along any `SubstWF` witnessing `letSubst`
commutation with `Ren.wkN` / `wk`. -/
theorem exprDenotes_rename_ctx {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} :
    ∀ {n₁ m₁ : Nat} {Ξ₁ : LocalTele ζ ps.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
      {e : U32} {e' : Expr ζ ps.length n₁},
      ExprDenotes E .all B nodes levels ps hnodup Ξ₁ φ₁ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ {n₂ m₂ : Nat} (Ξ₂ : LocalTele ζ ps.length n₂ m₂) (φ₂ : U32 → Option (Var n₂))
        (ρ : Ren n₁ n₂) (σ_ctx : Subst ζ ps.length m₁ m₂) (d : Nat) (r : RawTerm),
        RawTermDenotes nodes e r →
        r.maxBound ≤ d →
        ∀ (hd₁ : d ≤ n₁) (hd₂ : d ≤ n₂),
        (∀ i (hi : i < d), ρ ⟨n₁ - 1 - i, by omega⟩ = ⟨n₂ - 1 - i, by omega⟩) →
        (∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v)) →
        (∀ v : Var n₁, (Expr.var (ρ v)).subst Ξ₂.letSubst = (Ξ₁.letSubst v).subst σ_ctx) →
        (E[Ξ₂.toCtx] ⊢ σ_ctx ⊣ Ξ₁.toCtx) →
        (E[Ξ₁.toCtx] ⊢ ok) →
        (∃ T, E[Ξ₁.toCtx] ⊢ e'.subst Ξ₁.letSubst : T) →
        ExprDenotes E .all B nodes levels ps hnodup Ξ₂ φ₂ e (e'.rename ρ) ∧
        ExprProjTeleOK E B nodes e (e'.rename ρ) := by
  intro n₁ m₁ Ξ₁ φ₁ e e' hden
  induction hden with
  | @bound n₁ m₁ Ξ₁ φ₁ e idx hlt hc =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ d r hr hmb hd₁ hd₂ hρb _ _ _ _ _
    cases hr with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound] at hmb
      have hidxD : idx.val < d := by omega
      simp only [Expr.rename, hρb idx.val hidxD]
      exact ⟨.bound (by omega) hc, .bound hc⟩
    | _ => simp_all
  | @free n₁ m₁ Ξ₁ φ₁ e fv v hc hfv =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ hφ _ _ _ _
    exact ⟨.free hc (hφ fv v hfv), .free hc⟩
  | @sort n₁ m₁ Ξ₁ φ₁ e l u hc hu =>
    intro _ n₂ m₂ Ξ₂ φ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨.sort hc hu, .sort hc⟩
  | @const n₁ m₁ Ξ₁ φ₁ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.const hc hres hco hls hdt, .const hc⟩
  | @natLit n₁ m₁ Ξ₁ φ₁ e k t hc hlit =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.natLit hc hlit, .natLit hc⟩
  | @strLit n₁ m₁ Ξ₁ φ₁ e s t hc hlit =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.strLit hc hlit, .strLit hc⟩
  | @app n₁ m₁ Ξ₁ φ₁ e f a f' a' hc _ _ ihf iha =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨T, hTy⟩
    cases hr with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hpf hpa =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [Expr.subst] at hTy
        obtain ⟨D, B₀, hfTy, haTy, _⟩ := Defeq.app_inv hTy
        obtain ⟨df, pf⟩ := ihf hpf Ξ₂ φ₂ ρ σ_ctx d _ hrf hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hfTy⟩
        obtain ⟨da, pa⟩ := iha hpa Ξ₂ φ₂ ρ σ_ctx d _ hra hmb.2 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, haTy⟩
        exact ⟨.app hc df da, .app hc pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n₁ m₁ Ξ₁ φ₁ e t b t' b' hc _ _ iht ihb =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨T, hTy⟩
    cases hr with
    | lam hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [Expr.subst] at hTy
        obtain ⟨B₀, hbTy, hPiEq⟩ := Defeq.lam_inv hTy hok₁
        obtain ⟨uPi, hPiSort⟩ := hPiEq.right
        obtain ⟨⟨uT, hTSort⟩, _⟩ := Defeq.forallE_inv hPiSort
        have hokSnoc : E[(Ξ₁.snocVar t').toCtx] ⊢ ok := hok₁.snoc ⟨uT, hTSort⟩
        obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ ρ σ_ctx d _ hrt hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTSort⟩
        have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
            (x.rename ρ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
          rw [Expr.rename_subst, Expr.subst_subst]
          exact congrArg (fun s => x.subst s) (funext fun v => by simpa [Subst.precomp, Subst.comp] using hComm v)
        have hσLift : E[(Ξ₂.snocVar (t'.rename ρ)).toCtx] ⊢ σ_ctx.lift ⊣ (Ξ₁.snocVar t').toCtx := by
          simp only [LocalTele.toCtx, hCommExpr t']
          exact SubstWF.lift ⟨uT, hTSort⟩ hσWF
        have hCommLift : ∀ v : Var (n₁ + 1),
            (Expr.var (ρ.lift v)).subst (Ξ₂.snocVar (t'.rename ρ)).letSubst =
            ((Ξ₁.snocVar t').letSubst v).subst σ_ctx.lift := fun v => by
          cases v using Fin.lastCases with
          | last => simp [Ren.lift, LocalTele.letSubst, Subst.lift]
          | cast j =>
            rw [Ren.lift_castSucc]
            simp only [LocalTele.letSubst, Expr.subst, Subst.lift_castSucc, Expr.wk_subst_lift]
            exact congrArg Expr.wk (hComm j)
        have hρb' : ∀ i (hi : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
          intro i hi
          cases i with
          | zero => simp [Ren.lift, Fin.last]
          | succ j =>
            have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, Ren.lift_castSucc, hρb j (by omega)]
            exact Fin.ext (by dsimp; omega)
        have hφ' : ∀ fv v, liftFree φ₁ fv = some v → liftFree φ₂ fv = some (ρ.lift v) := by
          intro fv v hv
          simp only [liftFree, Option.map_eq_some_iff] at hv ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hv
          exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
        obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocVar (t'.rename ρ)) (liftFree φ₂) ρ.lift σ_ctx.lift
          (d + 1) _ hrb (by omega) (by omega) (by omega) hρb' hφ' hCommLift hσLift hokSnoc ⟨B₀, hbTy⟩
        exact ⟨.lam hc dt db, .lam hc pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n₁ m₁ Ξ₁ φ₁ e t b t' b' hc _ _ iht ihb =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨T, hTy⟩
    cases hr with
    | pi hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [Expr.subst] at hTy
        obtain ⟨⟨uT, hTSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hTy
        have hokSnoc : E[(Ξ₁.snocVar t').toCtx] ⊢ ok := hok₁.snoc ⟨uT, hTSort⟩
        obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ ρ σ_ctx d _ hrt hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTSort⟩
        have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
            (x.rename ρ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
          rw [Expr.rename_subst, Expr.subst_subst]
          exact congrArg (fun s => x.subst s) (funext fun v => by simpa [Subst.precomp, Subst.comp] using hComm v)
        have hσLift : E[(Ξ₂.snocVar (t'.rename ρ)).toCtx] ⊢ σ_ctx.lift ⊣ (Ξ₁.snocVar t').toCtx := by
          simp only [LocalTele.toCtx, hCommExpr t']
          exact SubstWF.lift ⟨uT, hTSort⟩ hσWF
        have hCommLift : ∀ v : Var (n₁ + 1),
            (Expr.var (ρ.lift v)).subst (Ξ₂.snocVar (t'.rename ρ)).letSubst =
            ((Ξ₁.snocVar t').letSubst v).subst σ_ctx.lift := fun v => by
          cases v using Fin.lastCases with
          | last => simp [Ren.lift, LocalTele.letSubst, Subst.lift]
          | cast j =>
            rw [Ren.lift_castSucc]
            simp only [LocalTele.letSubst, Expr.subst, Subst.lift_castSucc, Expr.wk_subst_lift]
            exact congrArg Expr.wk (hComm j)
        have hρb' : ∀ i (hi : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
          intro i hi
          cases i with
          | zero => simp [Ren.lift, Fin.last]
          | succ j =>
            have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, Ren.lift_castSucc, hρb j (by omega)]
            exact Fin.ext (by dsimp; omega)
        have hφ' : ∀ fv v, liftFree φ₁ fv = some v → liftFree φ₂ fv = some (ρ.lift v) := by
          intro fv v hv
          simp only [liftFree, Option.map_eq_some_iff] at hv ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hv
          exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
        obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocVar (t'.rename ρ)) (liftFree φ₂) ρ.lift σ_ctx.lift
          (d + 1) _ hrb (by omega) (by omega) (by omega) hρb' hφ' hCommLift hσLift hokSnoc ⟨_, hBSort⟩
        exact ⟨.pi hc dt db, .pi hc pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n₁ m₁ Ξ₁ φ₁ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨T, hTy⟩
    cases hr with
    | letE hc' hrt hrv hrb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hpt' hpv hpb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [Expr.subst] at hTy
        obtain ⟨r0, ⟨uT, hTSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hTy hok₁
        obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ ρ σ_ctx d _ hrt hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTSort⟩
        obtain ⟨dv, pv⟩ := ihv hpv Ξ₂ φ₂ ρ σ_ctx d _ hrv hmb.2.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hvTy⟩
        have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
            (x.rename ρ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
          rw [Expr.rename_subst, Expr.subst_subst]
          exact congrArg (fun s => x.subst s) (funext fun u0 => by simpa [Subst.precomp, Subst.comp] using hComm u0)
        have hCommLet : ∀ x : Var (n₁ + 1),
            (Expr.var (ρ.lift x)).subst (Ξ₂.snocLet (t'.rename ρ) (v'.rename ρ)).letSubst =
            ((Ξ₁.snocLet t' v').letSubst x).subst σ_ctx := fun x => by
          cases x using Fin.lastCases with
          | last =>
            simp only [Ren.lift_last, LocalTele.letSubst, Expr.subst, Subst.extend_last]
            exact hCommExpr v'
          | cast j =>
            simp only [Ren.lift_castSucc, LocalTele.letSubst, Expr.subst, Subst.extend_castSucc]
            exact hComm j
        have hρb' : ∀ i (hi : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
          intro i hi
          cases i with
          | zero => simp [Ren.lift, Fin.last]
          | succ j =>
            have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, Ren.lift_castSucc, hρb j (by omega)]
            exact Fin.ext (by dsimp; omega)
        have hφ' : ∀ fv u0, liftFree φ₁ fv = some u0 → liftFree φ₂ fv = some (ρ.lift u0) := by
          intro fv u0 hu0
          simp only [liftFree, Option.map_eq_some_iff] at hu0 ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hu0
          exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
        have hSubLetEq : (b'.subst Ξ₁.letSubst.lift).inst (v'.subst Ξ₁.letSubst) =
            b'.subst (Ξ₁.snocLet t' v').letSubst := by
          rw [Expr.inst, Expr.subst_subst]
          refine congrArg (fun s => b'.subst s) (funext fun x => ?_)
          cases x using Fin.lastCases with
          | last => simp [Subst.comp, Subst.lift, LocalTele.letSubst, Subst.extend_last]
          | cast j =>
            simp [Subst.comp, Subst.lift_castSucc, LocalTele.letSubst, Subst.extend_castSucc,
              Expr.wk, Expr.wkFrom_subst, Expr.subst_id]
        have hbLetTy : E[(Ξ₁.snocLet t' v').toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r0 := by
          rw [← hSubLetEq]; exact hbInst
        obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocLet (t'.rename ρ) (v'.rename ρ)) (liftFree φ₂) ρ.lift σ_ctx
          (d + 1) _ hrb (by omega) (by omega) (by omega) hρb' hφ' hCommLet hσWF hok₁ ⟨r0, hbLetTy⟩
        exact ⟨.letE hc dt dv db, .letE hc pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @proj ι η n₁ m₁ Ξ₁ φ₁ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, _⟩
    cases hr with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hps, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.maxBound] at hmb
      obtain ⟨ds, ps'⟩ := ihs hps Ξ₂ φ₂ ρ σ_ctx d _ hrs hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hsty⟩
      have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
          (x.rename ρ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
        rw [Expr.rename_subst, Expr.subst_subst]
        exact congrArg (fun s => x.subst s) (funext fun u0 => by simpa [Subst.precomp, Subst.comp] using hComm u0)
      have hsty2 : E[Ξ₂.toCtx] ⊢ (s'.rename ρ).subst Ξ₂.letSubst :
          .ind η sSort ls (fun p => ((ps_raw p).rename ρ).subst Ξ₂.letSubst) hi.elim := by
        rw [hCommExpr s']
        have hsub := hsty.substitution hσWF
        simp only [Expr.subst] at hsub
        convert hsub using 2
        funext p; exact hCommExpr (ps_raw p)
      have hRenEqSub : ∀ (x : Expr ζ ps.length n₁), x.rename ρ = x.subst (fun u => .var (ρ u)) := fun x => by
        have h1 : x.rename ρ = (x.rename ρ).subst Subst.id := (Expr.subst_id _).symm
        rw [h1, Expr.rename_subst]; rfl
      have hRenProj : (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s').rename ρ =
          canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v (fun p => (ps_raw p).rename ρ)
            fieldIdx (s'.rename ρ) := by
        rw [hRenEqSub, Metalean.Checker.Value.canonicalProjTerm_subst, ← hRenEqSub s']
        congr 1; funext p; exact (hRenEqSub (ps_raw p)).symm
      rw [hRenProj]
      exact ⟨.proj hc hres hco hdec huniq hlt hfi ds hsty2 hok hgp,
        .proj hc hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

end Layered.Check
