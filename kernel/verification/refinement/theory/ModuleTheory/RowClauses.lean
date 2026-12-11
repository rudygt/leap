module

public import ModuleTheory.HeadTransport
public import SessionTheory.Rows

/-!
# The former, constructor and recursor row clauses along a head renaming

A constructor row's written telescope and a recursor rule's redex move along an environment map
`EnvMap E₁ E₂ r` with the decoration renamed by `indBlockDecorMapHead`, over the same cells: every
context, substitution and judgment in them is renamed head by head.
-/

@[expose] public section

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

namespace Leap.ModuleTheory

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {r : HeadRen ζ₁ ζ₂}

theorem params_mapHead (hE : EnvMap E₁ E₂ r) {ι : IndSig} (η : Head ζ₁ (.inductive ι)) :
    (E₂.get (r.apply η)).block.params = (E₁.get η).block.params.mapHead r := by
  rw [hE.get_block η]; rfl

theorem posFields_mapHead (hE : EnvMap E₁ E₂ r) {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (c : Fin (ι.allNctors s)) :
    posFields E₂ (r.apply η) s c = (posFields E₁ η s c).mapHead r := by
  simp only [posFields, Ctx.mapHead, Tele.map_castEnd]
  congr 1
  rw [← Ctx.mapHead, env_allFieldTele_mapHead hE]
  rfl

@[simp] theorem decor_mapHead_srcFields {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (indBlockDecorMapHead (E₂ := E₂) r d).srcFields s c = (d.srcFields s c).mapHead r := rfl

@[simp] theorem decor_mapHead_ctorPerm {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η) :
    (indBlockDecorMapHead (E₂ := E₂) r d).ctorPerm = d.ctorPerm := rfl


theorem ctxEquiv_mapHead (hE : EnvMap E₁ E₂ r) {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ₁ ℓ 0 n} (h : CtxEquiv E₁ Γ₁ Γ₂) :
    CtxEquiv E₂ (Γ₁.mapHead r) (Γ₂.mapHead r) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (typeEq_mapHead hE ht)

theorem ctx_split_mapHead {ℓ a b : Nat} (hab : a ≤ b) (k : Nat) :
    ∀ (Δ : Ctx ζ₁ ℓ a (b + k)),
      Tele.split hab k (Δ.mapHead r) = (Ctx.mapHead r (Tele.split hab k Δ).1, Ctx.mapHead r (Tele.split hab k Δ).2) := by
  induction k with
  | zero => intro Δ; rfl
  | succ k ih =>
    intro Δ
    cases Δ with
    | nil => omega
    | snoc Δ t =>
      change Tele.split hab (k + 1) ((Ctx.mapHead r Δ).snoc (t.mapHead r)) = _
      simp only [Tele.split]
      rw [ih Δ]
      rfl

theorem ren_toSubst_mapHead {ℓ m n : Nat} (ρ : Ren m n) (e : Expr ζ₁ ℓ m) :
    (e.subst (Ren.toSubst ρ)).mapHead r = (e.mapHead r).subst (Ren.toSubst ρ) := by
  rw [Expr.mapHead_subst]; rfl

section Ctor

variable {H : Type} (index : H → Nat)

/-- The support conversion moves along a head renaming over the same cells. -/
theorem supportConv_mapHead (hE : EnvMap E₁ E₂ r) {nodes : Nat → Option (NodeView H)} {t : H}
    {nl np k : Nat} {PW posCtx : Ctx ζ₁ nl 0 (np + k)} {p : Perm k} {nf : Nat} {g : Fin k}
    (h : SupportConv index E₁ nodes t PW posCtx p nf g) :
    SupportConv index E₂ nodes t (PW.mapHead r) (posCtx.mapHead r) p nf g := by
  obtain ⟨m, ΓS, incl, A, τ, hpar, hmono, hS, hent, hA, hτp, hτm, hconv⟩ := h
  refine ⟨m, ΓS.mapHead r, incl, A.mapHead r, fun v => (τ v).mapHead r, hpar, hmono, hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [ctx_get_mapHead, ← ren_toSubst_mapHead, hent v]
    have hc : (PW.mapHead r).castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega) =
        Ctx.mapHead r (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega)) := by
      simp only [Ctx.mapHead, Tele.map_castEnd]
    rw [hc, ctx_split_mapHead, ctx_get_mapHead]
  · rw [← ren_toSubst_mapHead, hA, ctx_entry_mapHead]
  · intro v hv
    simp [hτp v hv, Expr.mapHead]
  · intro q' hq' hqf hmen
    rw [ctx_entry_mapHead, expr_mentions_mapHead] at hmen
    obtain ⟨hlt, hsup, huse, v, hv, hτ⟩ := hτm q' hq' hqf hmen
    exact ⟨hlt, hsup, huse, v, hv, by simp [hτ, Expr.mapHead]⟩
  · have := typeEq_mapHead hE hconv
    simpa [ctx_entry_mapHead, Expr.mapHead_subst] using this

/-- The written constructor telescope moves along a head renaming over the same cells. -/
theorem writtenCtorTele_mapHead (hE : EnvMap E₁ E₂ r) {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}
    {B₁ : BindingTable H E₁ pre₁} {B₂ : BindingTable H E₂ pre₂} {nodes : Nat → Option (NodeView H)}
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {dec : IndBlockDecor E₁ η} {t : H} {ty : Expr ζ₁ ι.nlevels 0}
    (h : WrittenCtorTele index E₁ η B₁ nodes t sSort c hi dec ty) :
    WrittenCtorTele index E₂ (r.apply η) B₂ nodes t sSort c hi (indBlockDecorMapHead r dec) (ty.mapHead r) := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩ := h
  have hP := params_mapHead hE η
  have hF := posFields_mapHead hE η (.inl sSort) c
  refine ⟨Pw.mapHead r, w.mapHead r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hty, ctx_pi_mapHead, Ctx.mapHead_append]; rfl
  · rw [hP]; exact ctxEquiv_mapHead hE hPw
  · rw [hP, decor_mapHead_srcFields, ← Ctx.mapHead_append]; exact ctxWF_mapHead hE hok₁
  · rw [decor_mapHead_srcFields, ← Ctx.mapHead_append]; exact ctxWF_mapHead hE hok₂
  · have := typeEq_mapHead hE hw
    rw [decor_mapHead_srcFields, ← Ctx.mapHead_append]
    simp only [Expr.mapHead] at this
    convert this using 3
  · refine ⟨hd.mapHead r, ?_, ?_⟩
    · simp only [Leap.SessionTheory.denoteCoord, Option.map_eq_some_iff] at hhd ⊢
      obtain ⟨ls, hls, rfl⟩ := hhd
      refine ⟨ls, hls, ?_⟩
      symm
      apply headSpec_term_mapHead r _ _ rfl
      · simp only [indHeadSpec, Ctx.mapHead_instL, Inductive.argTele, Ctx.mapHead_append,
          hE.get_block η, inductiveMapHead, Tele.castEnd]
      · simp [indHeadSpec]; rfl
    · rw [hwhd, expr_apps_mapHead, expr_wkClosed_mapHead]; rfl
  · intro f hf
    exact (huses f hf).trans srcFieldMentioned_mapHead.symm
  · intro g
    have := supportConv_mapHead index hE (hsupp g)
    rw [Ctx.mapHead_append, Ctx.mapHead_append, ← hP, ← hF] at this
    exact this


end Ctor

/-- The written constructor telescope does not depend on the binding table: it reads the former's head
term, whose denotation is the same through every table. -/
theorem writtenCtorTele_table {H : Type} {index : H → Nat} {ζ : Sigs} {E : Env ζ} {pre₁ pre₂ : punitEnv.as ⟶ E.as}
    {B₁ : BindingTable H E pre₁} (B₂ : BindingTable H E pre₂) {nodes : Nat → Option (NodeView H)}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {dec : IndBlockDecor E η} {t : H} {ty : Expr ζ ι.nlevels 0}
    (h : WrittenCtorTele index E η B₁ nodes t sSort c hi dec ty) :
    WrittenCtorTele index E η B₂ nodes t sSort c hi dec ty := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩ := h
  exact ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩


section Rules

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}

theorem perm_teleMatch_mapHead (r : HeadRen ζ₁ ζ₂) {ℓ a k : Nat}
    {p : Perm k} {Δ₁ Δ₂ : Ctx ζ₁ ℓ a (a + k)}
    (hm : p.TeleMatch Δ₁ Δ₂) : p.TeleMatch (Δ₁.mapHead r) (Δ₂.mapHead r) := by
  intro j
  have hj := hm j
  rw [ctx_entry_mapHead, ctx_entry_mapHead, ← Expr.mapHead_rename, ← Expr.mapHead_rename,
    ← Expr.mapHead_rename, hj]

theorem publicRuleRedexCtx_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleRedexCtx E₁ η ls l d t c).mapHead r =
      publicRuleRedexCtx E₂ (r.apply η) ls l (indBlockDecorMapHead r d) t c := by
  unfold publicRuleRedexCtx
  simp only [Ctx.mapHead_append, Ctx.mapHead_instL, hE.get_block η, inductiveMapHead,
    primaryMotiveBinders_mapHead hE, auxMotiveBinders_mapHead hE,
    publicPrimaryCaseBinders_mapHead hE, publicAuxCaseBinders_mapHead hE,
    Ctx.mapHead_substN, indBlockDecorMapHead]
  rfl

theorem recrHeadSpecWithPerm_term_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) :
    (recrHeadSpecWithPerm E₁ η s ls l d).term.mapHead r =
      (recrHeadSpecWithPerm E₂ (r.apply η) s ls l (indBlockDecorMapHead r d)).term := by
  apply headSpec_term_mapHead r _ _ rfl
  · simpa [recrHeadSpecWithPerm, Tele.castEnd] using publicRecrTele_mapHead hE η s ls l d
  · simp only [recrHeadSpecWithPerm, Expr.mapHead]
    congr 1
    funext t c
    simp only [ctx_lam_mapHead, env_allCaseTele_mapHead hE, expr_apps_mapHead, Expr.mapHead]
    rfl

private theorem auxCtorApp_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E₁ η) (a : Fin ι.nnested) (c : Fin (ι.allNctors (.inr a))) :
    let arity := ι.allCtorArity (.inr a) c
    let p := d.ctorPerm (.inr a) c
    let ps' : Fin ι.nparams → Expr ζ₁ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ₁ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ₁ ℓ (ι.casesEnd + arity) := fun rf =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let ps₂' : Fin ι.nparams → Expr ζ₂ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds₂ : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ₂ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds₂ : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ₂ ℓ (ι.casesEnd + arity) := fun rf =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let I₁ := (E₁.get η).block
    let aux₁ := I₁.auxSorts a
    let h₁ := aux₁.ctorArity_eq c
    let I₂ := (E₂.get (r.apply η)).block
    let aux₂ := I₂.auxSorts a
    let h₂ := aux₂.ctorArity_eq c
    (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
      (I₁.auxLevels a ls) (I₁.auxParams η a ls ps')
      (fun f => fds (f.cast h₁.1)) (fun rf => recFds (rf.cast h₁.2))).mapHead r =
    Expr.ctor aux₂.head aux₂.sort (c.cast aux₂.nctors_eq.symm)
      (I₂.auxLevels a ls) (I₂.auxParams (r.apply η) a ls ps₂')
      (fun f => fds₂ (f.cast h₂.1)) (fun rf => recFds₂ (rf.cast h₂.2)) := by
  intro arity p ps' fds recFds ps₂' fds₂ recFds₂ I₁ aux₁ h₁ I₂ aux₂ h₂
  have hAux : ∀ (B₂ : Inductive ζ₂ ι), B₂ = inductiveMapHead r I₁ →
      (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
        (I₁.auxLevels a ls) (I₁.auxParams η a ls ps')
        (fun f => fds (f.cast h₁.1)) (fun rf => recFds (rf.cast h₁.2))).mapHead r =
      Expr.ctor (B₂.auxSorts a).head (B₂.auxSorts a).sort (c.cast (B₂.auxSorts a).nctors_eq.symm)
        (B₂.auxLevels a ls) (B₂.auxParams (r.apply η) a ls ps₂')
        (fun f => fds₂ (f.cast ((B₂.auxSorts a).ctorArity_eq c).1))
        (fun rf => recFds₂ (rf.cast ((B₂.auxSorts a).ctorArity_eq c).2)) := by
    intro B₂ hB₂; subst hB₂
    simp only [Expr.mapHead, inductiveMapHead, auxSortMapHead]
    congr 1
    funext q
    exact inductive_auxParams_mapHead I₁ r η a ls ps' q
  exact hAux I₂ (hE.get_block η)

theorem publicRuleRedexRet_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleRedexRet E₁ η ls d t c).mapHead r =
      publicRuleRedexRet E₂ (r.apply η) ls (indBlockDecorMapHead r d) t c := by
  unfold publicRuleRedexRet
  cases t with
  | inl s₀ =>
    simp only [Expr.mapHead, expr_apps_mapHead, env_allTargetIndex_mapHead hE]; rfl
  | inr a =>
    simp only [Expr.mapHead, expr_apps_mapHead, env_allTargetIndex_mapHead hE]
    congr 1
    exact auxCtorApp_mapHead hE η ls d a c

theorem publicRuleRedexPiType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleRedexPiType E₁ η ls l d t c).mapHead r =
      publicRuleRedexPiType E₂ (r.apply η) ls l (indBlockDecorMapHead r d) t c := by
  unfold publicRuleRedexPiType
  rw [ctx_pi_mapHead, publicRuleRedexCtx_mapHead hE, publicRuleRedexRet_mapHead hE]

theorem publicRuleSaturatedRedex_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleSaturatedRedex E₁ η ls l d t c).mapHead r =
      publicRuleSaturatedRedex E₂ (r.apply η) ls l (indBlockDecorMapHead r d) t c := by
  unfold publicRuleSaturatedRedex
  cases t with
  | inl s₀ =>
    simp only [Expr.mapHead, expr_apps_mapHead, expr_wkClosed_mapHead,
      env_allTargetIndex_mapHead hE, recrHeadSpecWithPerm_term_mapHead hE]
    rfl
  | inr a =>
    simp only [Expr.mapHead, expr_apps_mapHead, expr_wkClosed_mapHead,
      env_allTargetIndex_mapHead hE, recrHeadSpecWithPerm_term_mapHead hE]
    congr 1
    exact auxCtorApp_mapHead hE η ls d a c

end Rules

end Leap.ModuleTheory
