module

public import LeapRefinement.Statement.Reads

/-!
# Facts about `Roles`, `Reads` and `EnvExtends`

The bridges between the statement-level `Roles`/`Reads`/`TypedReads` and `Model.Roles`/`Model.Reads`/
`Model.TypedReads`, their exact equivalences, and `EnvExtends` reflexivity, transitivity and weakening of `Reads`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term)

/-- Convert `Model.Roles` into statement-level `Leap.Statement.Roles`. -/
def Roles.ofModel {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Model.Roles E pre) : Roles E where
  seed := pre
  coord := ρ.coord
  indDecor := ρ.indDecor
  coordInj := ρ.coordInj
  seedPriv := ρ.seedPriv

/-- Convert statement-level `Leap.Statement.Roles` back into `Model.Roles`. -/
def Roles.toModel {ζ : Sigs} {E : Env ζ} (ρ : Roles E) : Model.Roles E ρ.seed where
  coord := ρ.coord
  indDecor := ρ.indDecor
  coordInj := ρ.coordInj
  seedPriv := ρ.seedPriv

/-- Proof idea: witness `Env.Prefix.refl`. -/
private theorem env_prefix_trans_sigs {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (p : Env.Prefix E₀ E₁) (q : Env.Prefix E₁ E₂) :
    (Env.Prefix.trans p q).sigs = Sigs.Prefix.trans p.sigs q.sigs := by
  induction q with
  | refl => rfl
  | step _ ih => exact congrArg Sigs.Prefix.step (ih p)

private theorem roleCoord_map_refl {ζ : Sigs} (rc : RoleCoord (ζ := ζ)) :
    rc.map Sigs.Prefix.refl = rc := by
  cases rc <;> rfl

private theorem expr_map_refl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.map Sigs.Prefix.refl = e := by
  induction e with
  | var _ | sort _ => rfl
  | const _ _ => rfl
  | app _ _ ihf iha => simp [Expr.map, ihf, iha]
  | lam _ _ ihd ihb => simp [Expr.map, ihd, ihb]
  | forallE _ _ ihd ihb => simp [Expr.map, ihd, ihb]
  | letE _ _ _ iht ihv ihb => simp [Expr.map, iht, ihv, ihb]
  | ind _ _ _ _ _ ihp ihi =>
    simp only [Expr.map]; congr 1 <;> (funext _; simp [*])
  | ctor _ _ _ _ _ _ ihp ihf =>
    simp only [Expr.map]; congr 1 <;> (funext _; simp [*])
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmn ihi ihmaj =>
    simp only [Expr.map, Head.map, ihp, ihm, ihmn, ihi, ihmaj]; rfl
  | quot _ _ _ _ ihA ihR => simp [Expr.map, Head.map, ihA, ihR]
  | quotMk _ _ _ _ _ ihA ihR iha => simp [Expr.map, Head.map, ihA, ihR, iha]
  | quotLift _ _ _ _ _ _ _ _ _ ihA ihR ihB ihf ihh ihq =>
    simp [Expr.map, Head.map, ihA, ihR, ihB, ihf, ihh, ihq]
  | quotInd _ _ _ _ _ _ _ ihA ihR ihB ihh ihq =>
    simp [Expr.map, Head.map, ihA, ihR, ihB, ihh, ihq]

private theorem ctx_map_refl {ζ : Sigs} {ℓ n k : Nat} (Γ : Ctx ζ ℓ n k) :
    Γ.map Sigs.Prefix.refl = Γ := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => change Ctx.snoc (Ctx.map Sigs.Prefix.refl _) (Expr.map Sigs.Prefix.refl _) = _; rw [ih, expr_map_refl]

private theorem indBlockDecor_map_refl {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (d : IndBlockDecor E η) :
    d.map Env.Prefix.refl = d := by
  cases d with
  | mk ctorPerm srcFields onlyProp =>
    simp only [IndBlockDecor.map]
    congr 1
    funext s c
    exact ctx_map_refl _

private theorem sigs_prefix_trans_assoc {ζ₀ ζ₁ ζ₂ ζ₃ : Sigs}
    (p : ζ₀ ⟶ ζ₁) (q : ζ₁ ⟶ ζ₂) (r : ζ₂ ⟶ ζ₃) :
    Sigs.Prefix.trans (Sigs.Prefix.trans p q) r = Sigs.Prefix.trans p (Sigs.Prefix.trans q r) := by
  induction r with
  | refl => rfl
  | step r ih => exact congrArg Sigs.Prefix.step ih

private theorem head_map_trans {ζ₀ ζ₁ ζ₂ : Sigs} {s : Sig} (p : ζ₀ ⟶ ζ₁) (q : ζ₁ ⟶ ζ₂)
    (η : Head ζ₀ s) : (η.map p).map q = η.map (Sigs.Prefix.trans p q) := by
  induction q with
  | refl => rfl
  | step q ih => exact congrArg Head.there ih

private theorem expr_map_trans {ζ₀ ζ₁ ζ₂ : Sigs} (p : ζ₀ ⟶ ζ₁) (q : ζ₁ ⟶ ζ₂)
    {ℓ n : Nat} (e : Expr ζ₀ ℓ n) :
    (e.map p).map q = e.map (Sigs.Prefix.trans p q) := by
  induction e with
  | var _ | sort _ => rfl
  | const _ _ => simp [Expr.map, head_map_trans]
  | app _ _ ihf iha => simp [Expr.map, ihf, iha]
  | lam _ _ ihd ihb => simp [Expr.map, ihd, ihb]
  | forallE _ _ ihd ihb => simp [Expr.map, ihd, ihb]
  | letE _ _ _ iht ihv ihb => simp [Expr.map, iht, ihv, ihb]
  | ind _ _ _ _ _ ihp ihi =>
    simp only [Expr.map, head_map_trans]; congr 1 <;> (funext _; simp [*])
  | ctor _ _ _ _ _ _ ihp ihf =>
    simp only [Expr.map, head_map_trans]; congr 1 <;> (funext _; simp [*])
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmn ihi ihmaj =>
    simp only [Expr.map, head_map_trans, ihp, ihm, ihmn, ihi, ihmaj]
  | quot _ _ _ _ ihA ihR => simp [Expr.map, head_map_trans, ihA, ihR]
  | quotMk _ _ _ _ _ ihA ihR iha => simp [Expr.map, head_map_trans, ihA, ihR, iha]
  | quotLift _ _ _ _ _ _ _ _ _ ihA ihR ihB ihf ihh ihq =>
    simp [Expr.map, head_map_trans, ihA, ihR, ihB, ihf, ihh, ihq]
  | quotInd _ _ _ _ _ _ _ ihA ihR ihB ihh ihq =>
    simp [Expr.map, head_map_trans, ihA, ihR, ihB, ihh, ihq]

private theorem ctx_map_trans {ζ₀ ζ₁ ζ₂ : Sigs} (p : ζ₀ ⟶ ζ₁) (q : ζ₁ ⟶ ζ₂)
    {ℓ n k : Nat} (Γ : Ctx ζ₀ ℓ n k) :
    (Γ.map p).map q = Γ.map (Sigs.Prefix.trans p q) := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => simp [Ctx.map, ih, expr_map_trans]

private theorem roleCoord_map_trans {ζ₀ ζ₁ ζ₂ : Sigs} (p : ζ₀ ⟶ ζ₁) (q : ζ₁ ⟶ ζ₂)
    (rc : RoleCoord (ζ := ζ₀)) :
    (rc.map p).map q = rc.map (Sigs.Prefix.trans p q) := by
  cases rc <;> simp [RoleCoord.map, head_map_trans]

private theorem indBlockDecor_map_trans {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (p : Env.Prefix E₀ E₁) (q : Env.Prefix E₁ E₂) {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} (d : IndBlockDecor E₀ η) :
    (d.map p).map q =
      ((head_map_trans p.sigs q.sigs η).trans (congrArg (Head.map · η) (env_prefix_trans_sigs p q).symm)).symm ▸
        d.map (Env.Prefix.trans p q) := by
  have hhead : (η.map p.sigs).map q.sigs = η.map (Env.Prefix.trans p q).sigs :=
    (head_map_trans p.sigs q.sigs η).trans (congrArg (Head.map · η) (env_prefix_trans_sigs p q).symm)
  have hcast : ∀ {η₁ η₂ : Head ζ₂ (.inductive ι)} (heq : η₁ = η₂)
      (a : IndBlockDecor E₂ η₁) (b : IndBlockDecor E₂ η₂),
      a.ctorPerm = b.ctorPerm → a.srcFields = b.srcFields → a.onlyProp = b.onlyProp →
      a = heq.symm ▸ b := by
    intro η₁ η₂ heq a b h1 h2 h3
    subst heq
    cases a; cases b; simp_all
  apply hcast hhead
  · rfl
  · funext s c; simp [IndBlockDecor.map, env_prefix_trans_sigs, ctx_map_trans]
  · rfl

theorem EnvExtends.refl {ζ : Sigs} (E : Env ζ) (ρ : Roles E) : EnvExtends E ρ E ρ := by
  refine ⟨Env.Prefix.refl, rfl, ?_, ?_⟩
  · intro n rc₀ h; change ρ.coord n = some (rc₀.map Sigs.Prefix.refl); rw [roleCoord_map_refl]; exact h
  · intro ι η d h; rw [indBlockDecor_map_refl]; exact h

theorem EnvExtends.trans {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀}
    {E₁ : Env ζ₁} {ρ₁ : Roles E₁} {E₂ : Env ζ₂} {ρ₂ : Roles E₂}
    (h₀₁ : EnvExtends E₀ ρ₀ E₁ ρ₁) (h₁₂ : EnvExtends E₁ ρ₁ E₂ ρ₂) :
    EnvExtends E₀ ρ₀ E₂ ρ₂ := by
  obtain ⟨ext₀₁, hs₀₁, hc₀₁, hd₀₁⟩ := h₀₁
  obtain ⟨ext₁₂, hs₁₂, hc₁₂, hd₁₂⟩ := h₁₂
  refine ⟨Env.Prefix.trans ext₀₁ ext₁₂, ?_, ?_, ?_⟩
  · rw [hs₁₂, hs₀₁, env_prefix_trans_sigs]
    exact sigs_prefix_trans_assoc _ _ _
  · intro n rc₀ h
    have h1 := hc₁₂ n (rc₀.map ext₀₁.sigs) (hc₀₁ n rc₀ h)
    rw [roleCoord_map_trans, ← env_prefix_trans_sigs] at h1
    exact h1
  · intro ι η d h
    have h1 := hd₁₂ (η.map ext₀₁.sigs) (d.map ext₀₁) (hd₀₁ η d h)
    rw [indBlockDecor_map_trans ext₀₁ ext₁₂ d] at h1
    have hhead : (η.map ext₀₁.sigs).map ext₁₂.sigs = η.map (Env.Prefix.trans ext₀₁ ext₁₂).sigs :=
      (head_map_trans ext₀₁.sigs ext₁₂.sigs η).trans
        (congrArg (Head.map · η) (env_prefix_trans_sigs ext₀₁ ext₁₂).symm)
    have : ∀ {η₁ η₂ : Head ζ₂ (.inductive ι)} (heq : η₁ = η₂) (b : IndBlockDecor E₂ η₂),
        ρ₂.indDecor η₁ = some (heq.symm ▸ b) → ρ₂.indDecor η₂ = some b := by
      intro _ _ heq _ hx; subst heq; exact hx
    exact this hhead _ h1

theorem EnvExtends.ofModel {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : Env.Prefix punitEnv E₀} {pre₁ : Env.Prefix punitEnv E₁}
    {ρ₀ : Model.Roles E₀ pre₀} {ρ₁ : Model.Roles E₁ pre₁} {ext : Env.Prefix E₀ E₁}
    (h : Model.Roles.Extends ρ₀ ρ₁ ext) :
    EnvExtends E₀ (Roles.ofModel ρ₀) E₁ (Roles.ofModel ρ₁) :=
  ⟨ext, h.pre_sigs, h.coord_mono, fun η d hd => h.indDecor_mono η d hd⟩

theorem ulevelDenotes_iff_model {ps : List Name} {l : ULevel}
    {u : Level ps.length} :
    ULevel.Denotes ps l u ↔ Model.ULevel.Denotes ps l u := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
    | max _ _ iha ihb => exact .max iha ihb
    | imax _ _ iha ihb => exact .imax iha ihb
    | param i => exact .param i
  · intro h
    induction h with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
    | max _ _ iha ihb => exact .max iha ihb
    | imax _ _ iha ihb => exact .imax iha ihb
    | param i => exact .param i

private theorem roles_denote_eq_model {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat}
    (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    ρ.denote rc us = ρ.toModel.denote rc us := by
  cases rc <;> rfl

private theorem roles_head_eq_model {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat}
    (n : Name) (us : List (Level ℓ)) :
    ρ.head n us = ρ.toModel.head n us := by
  simp only [Roles.head, Model.Roles.head, Option.bind_eq_bind]
  change (ρ.coord n >>= fun rc => ρ.denote rc us) =
    (ρ.coord n >>= fun rc => ρ.toModel.denote rc us)
  cases ρ.coord n <;> simp [roles_denote_eq_model]

private theorem roles_litN_eq_model {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat} (k : Nat) :
    ρ.litN (ℓ := ℓ) k = ρ.toModel.litN (ℓ := ℓ) k := by
  induction k with
  | zero => exact roles_head_eq_model ρ `Nat.zero List.nil
  | succ k ih =>
    simp only [Roles.litN, Model.Roles.litN, roles_head_eq_model, ih]

private theorem roles_litL_eq_model {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat} (cs : List Char) :
    ρ.litL (ℓ := ℓ) cs = ρ.toModel.litL (ℓ := ℓ) cs := by
  induction cs with
  | nil => simp only [Roles.litL, Model.Roles.litL, roles_head_eq_model]
  | cons c cs ih =>
    simp only [Roles.litL, Model.Roles.litL, roles_head_eq_model, roles_litN_eq_model, ih]

private theorem roles_litS_eq_model {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat} (s : String) :
    ρ.litS (ℓ := ℓ) s = ρ.toModel.litS (ℓ := ℓ) s := by
  simp only [Roles.litS, Model.Roles.litS, roles_head_eq_model, roles_litL_eq_model]

theorem reads_iff_model {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name} (hnd : ps.Nodup)
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {t : Term} {e : Expr ζ ps.length n} :
    Reads E ρ ps Ξ t e ↔ Model.Reads E .all ρ.toModel ps hnd Ξ (fun _ => none) t e := by
  constructor
  · intro h
    induction h with
    | bound hlt => exact .bound hlt
    | sort hu => exact .sort (ulevelDenotes_iff_model.mp hu)
    | const hls hhd =>
      exact .const (hls.imp fun _ _ hu => ulevelDenotes_iff_model.mp hu)
        (roles_head_eq_model ρ _ _ ▸ hhd)
    | app _ _ ihf iha => exact .app ihf iha
    | lam _ _ ihd ihb => exact .lam ihd ihb
    | pi _ _ ihd ihb => exact .pi ihd ihb
    | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
    | natLit hlit => exact .natLit (roles_litN_eq_model ρ _ ▸ hlit)
    | strLit hlit => exact .strLit (roles_litS_eq_model ρ _ ▸ hlit)
    | proj hlt hco hdec huniq _ hsty hgp ihs =>
      exact .proj hco hdec huniq hlt rfl ihs hsty (fun _ => trivial) hgp
  · intro h
    generalize hφ : (fun _ : Nat => (none : Option (Var n))) = φ at h
    induction h with
    | bound hlt => exact .bound hlt
    | free hfv => rw [← hφ] at hfv; cases hfv
    | sort hu => exact .sort (ulevelDenotes_iff_model.mpr hu)
    | const hls hhd =>
      exact .const (hls.imp fun _ _ hu => ulevelDenotes_iff_model.mpr hu)
        ((roles_head_eq_model ρ _ _).symm ▸ hhd)
    | app _ _ ihf iha => exact .app (ihf hφ) (iha hφ)
    | lam _ _ ihd ihb =>
      refine .lam (ihd hφ) (ihb ?_)
      funext k; simp [Model.liftFree, ← hφ]
    | pi _ _ ihd ihb =>
      refine .pi (ihd hφ) (ihb ?_)
      funext k; simp [Model.liftFree, ← hφ]
    | letE _ _ _ iht ihv ihb =>
      refine .letE (iht hφ) (ihv hφ) (ihb ?_)
      funext k; simp [Model.liftFree, ← hφ]
    | natLit hlit => exact .natLit ((roles_litN_eq_model ρ _).symm ▸ hlit)
    | strLit hlit => exact .strLit ((roles_litS_eq_model ρ _).symm ▸ hlit)
    | proj hco hdec huniq hlt hfi _ hsty _ hgp ihs =>
      subst hfi
      exact .proj hlt hco hdec huniq (ihs hφ) hsty hgp

theorem typedReads_iff_model {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name} (hnd : ps.Nodup)
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {t : Term} {r : Expr ζ ps.length n}
    {T : Expr ζ ps.length m} :
    TypedReads E ρ ps Ξ t r T ↔
      Model.TypedReads E .all ρ.toModel ps hnd Ξ (fun _ => none) t r T := by
  simp only [TypedReads, Model.TypedReads, reads_iff_model hnd]

/-- Map a `LocalTele` along a signature prefix. -/
def localTeleMap {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ : Nat} :
    {n m : Nat} → LocalTele ζ₀ ℓ n m → LocalTele ζ₁ ℓ n m
  | _, _, .nil => .nil
  | _, _, .snocVar Ξ d => (localTeleMap pre Ξ).snocVar (d.map pre)
  | _, _, .snocLet Ξ ty v => (localTeleMap pre Ξ).snocLet (ty.map pre) (v.map pre)

private theorem localTeleMap_eq_layered {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) :
    localTeleMap pre Ξ = Layered.Check.localTeleMap pre Ξ := by
  induction Ξ with
  | nil => rfl
  | snocVar _ _ ih => simp [localTeleMap, Layered.Check.localTeleMap, ih]
  | snocLet _ _ _ ih => simp [localTeleMap, Layered.Check.localTeleMap, ih]

theorem Reads.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    {ext : Env.Prefix E₀ E₁} (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    {ps : List Name} (hnd : ps.Nodup) {n m : Nat} {Ξ : LocalTele ζ₀ ps.length n m}
    {t : Term} {e : Expr ζ₀ ps.length n}
    (h : Reads E₀ ρ₀ ps Ξ t e) :
    Reads E₁ ρ₁ ps (localTeleMap ext.sigs Ξ) t (e.map ext.sigs) := by
  have hm := Model.Reads.map hext ((reads_iff_model hnd).mp h)
  rw [← localTeleMap_eq_layered] at hm
  exact (reads_iff_model hnd).mpr hm

end Leap.Statement
