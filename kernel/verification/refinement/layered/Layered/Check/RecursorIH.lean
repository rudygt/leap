import Layered.Check.RecursorMinor
import Layered.Check.ShapePerm

/-!
# A Recursor's Induction Hypotheses

The positivity check records each recursive field's shape: a Π over the constructor's earlier locals and the field's
own argument locals, ending in the application of a block family. A minor premise reopens the shape at its own
parameter and field locals, opens fresh argument locals, and binds the induction hypothesis over them: the motive at
the family's indices applied to the field at the arguments. When the shape's closed reading is convertible to the Π of
the constructor's parameters and earlier fields over the field's telescope and family, the arguments read as that
telescope and the family as that family, for any length of the telescope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree arenaCell UnivDenotes denoteCoord
    listToFinFun)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- **A reopened shape in its own frame.** A shape's body past the reopening locals `oqs`, whose reading over a frame
`Pq` is convertible to `Xq.pi Fq`, walked over its argument locals `args`, reads over `Pq`: the arguments bind as a
telescope convertible over it to `Xq` and the family as a type convertible to `Fq`. -/
theorem shape_reopen_read {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {oqs args : List (U32 × RawTerm)} {a : Nat}
    {Pq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length)}
    {Xq : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
      (0 + ((oqs.map (·.1)).reverse).length + a)}
    {Fq : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + a)}
    {rbM rbF : RawTerm} (hmbM : rbM.maxBound ≤ oqs.length)
    {c' : U32} {T : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)}
    (hc' : RawTermDenotes L.nodes c' rbM)
    (hcD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Pq) (fun _ => none) c' T)
    (hcP : ExprProjTeleOK L.E L.B L.nodes c' T) (hPok : L.E[Pq] ⊢ ok) (hTEq : L.E[Pq] ⊢ T ≡ Xq.pi Fq typ)
    (hfp : FieldPeel gs rbM oqs args rbF)
    (ha : args.length = a) (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ args, ∃ h, RawTermDenotes L.nodes h q.2) :
    ∃ (ΔA : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
        (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (tF : Expr L.ζ L.ps.length (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((oqs.map (·.1)).reverse) (varTele Pq) args (((oqs ++ args).map (·.1)).reverse) ΔA (varTele (Pq ++ ΔA)) ∧
      L.E[Pq ++ ΔA] ⊢ ok ∧ CtxEquiv L.E (Pq ++ ΔA) (Pq ++ teleRecast rfl hA Xq) ∧
      L.E[Pq ++ ΔA] ⊢ tF ≡ exprRecast rfl hA Fq typ ∧ (∀ q ∈ args, q.2.maxBound = 0) ∧
      ∃ cEnd, RawTermDenotes L.nodes cEnd rbF ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Pq ++ ΔA)) (fun _ => none) cEnd tF ∧
        ExprProjTeleOK L.E L.B L.nodes cEnd tF := by
  obtain ⟨clos', ΔA, tF, hclos', hbind, hokA, hpiA, hmbq, cEnd, hcR, hcD', hcP'⟩ :=
    fieldPeel_read (k := 0) (φ₀ := fun _ => none) hG hfp ((oqs.map (·.1)).reverse) Pq c' T rfl hpw
      (fun _ _ => rfl) hloc hPok hTEq.left hc' hmbM (by rw [liftFreeN_none']; exact hcD) hcP
  subst hclos'
  have hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length := by
    simp [ha]; omega
  -- the opened telescope against the field's telescope
  have hpi2 : L.E[.nil] ⊢ (Pq ++ ΔA).pi tF ≡ (Pq ++ teleRecast rfl hA Xq).pi (exprRecast rfl hA Fq) typ := by
    refine hpiA.trans ?_
    rw [ctx_pi_append', pi_teleRecast]
    exact ctxEquiv_pi_typeEq L.hE hPok (CtxEquiv.refl hPok) hTEq
  obtain ⟨hctx, htF⟩ := ctx_pi_inj L.hE hokA hpi2
  refine ⟨ΔA, tF, hA, hbind, hokA, hctx, htF, hmbq, cEnd, hcR, ?_, hcP'⟩
  rw [liftFreeN_none'] at hcD'; exact hcD'

#print axioms shape_reopen_read

/-- Stacked locals over `S` read as locals stacked over a base that stacks `S`. -/
theorem extendFreeStack_unstack_cast {k : Nat} (φ₀ : U32 → Option (Var k)) (S clos : List U32)
    (h : k + (clos ++ S).length = k + S.length + clos.length) :
    (fun fv => (extendFreeStack φ₀ (clos ++ S) fv).map (Fin.cast h)) = extendFreeStack (extendFreeStack φ₀ S) clos := by
  funext fv
  rw [← extendFreeStack_append_cast φ₀ S clos h.symm fv, Option.map_map]
  cases extendFreeStack (extendFreeStack φ₀ S) clos fv <;> rfl

/-- **Unstacking a binder list.** A binder list read with the locals `clos ++ S` stacked reads with only `clos`
stacked over a base map that stacks `S`: the inverse of `BindRawDenotes.rebase`. -/
theorem BindRawDenotes.unstack {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} (S : List U32) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' C' : List U32)
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + (clos ++ S).length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (k + (clos ++ S).length) (k + C'.length)) {m' : Nat}
      (Ξ' : LocalTele L.ζ L.ps.length (k + C'.length) m')
      (h₁ : k + (clos ++ S).length = k + S.length + clos.length)
      (h₂ : k + C'.length = k + S.length + clos'.length),
      C' = clos' ++ S →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ (clos ++ S) (varTele Γ) qs C' Δ Ξ' →
      (∀ q ∈ qs, q.1 ∉ S) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (k + S.length + clos.length) (k + S.length + clos'.length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack φ₀ S) clos
          (varTele (ctxRecast rfl h₁ Γ)) qs clos' Δ' (varTele (ctxRecast rfl h₂ (Γ ++ Δ))) ∧
        ctxRecast rfl h₂ (Γ ++ Δ) = ctxRecast rfl h₁ Γ ++ Δ'
  | [], clos, clos', C', Γ, Δ, _, Ξ', h₁, h₂, hC, h, _ => by
    cases h
    obtain rfl := List.append_cancel_right hC
    exact ⟨.nil, .nil, rfl⟩
  | (xi, rT) :: rest, clos, clos', C', Γ, Δ, _, Ξ', h₁, h₂, hC, h, hqS => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hxS : xi ∉ S := hqS _ List.mem_cons_self
    have hxc : xi ∉ clos := fun hm => hxiNot (List.mem_append_left _ hm)
    have hφx : extendFreeStack φ₀ S xi = none := by
      rw [extendFreeStack_not_mem φ₀ S xi hxS, hxiFresh]; rfl
    have hA := exprDenotes_recast h₁ hTyD
    rw [extendFreeStack_unstack_cast φ₀ S clos h₁] at hA
    have h₁' : k + ((xi :: clos) ++ S).length = k + S.length + (xi :: clos).length := by
      simp; omega
    obtain ⟨Δ'r, hbR, heqR⟩ := BindRawDenotes.unstack S rest (xi :: clos) clos' C' (Γ.snoc A) Δ_rest Ξ' h₁' h₂ hC
      hRest (fun q hq => hqS q (List.mem_cons_of_mem _ hq))
    have hsn : ctxRecast rfl h₁' (Γ.snoc A) = (ctxRecast rfl h₁ Γ).snoc (exprRecast rfl h₁ A) :=
      ctxRecast_append_snoc h₁ h₁' Γ A
    have hassoc : Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = (Γ.snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨Tele.append (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r, ?_, ?_⟩
    · rw [hassoc]
      have hb : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack φ₀ S) (xi :: clos)
          (varTele (ctxRecast rfl h₁' (Γ.snoc A))) rest clos' Δ'r
          (varTele (ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest))) := hbR
      rw [hsn] at hb
      exact .cons hφx hxc hTyR hA (exprProjTeleOK_recast h₁ hTyP) hb
    · rw [hassoc]
      have he : ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest) = Tele.append (ctxRecast rfl h₁' (Γ.snoc A)) Δ'r := heqR
      rw [he, hsn]
      exact Tele.append_assoc (ctxRecast rfl h₁ Γ) (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r

#print axioms BindRawDenotes.unstack

/-- **Renaming a reading's base.** A reading over `Γ₁ ++ Δ` of a term without loose bound variables reads over
`Γ₂` extended by `Δ` substituted along a typed renaming `ρ` of the base, as its renaming, under any free map that
sends the locals the reading maps to their renamed variables. -/
theorem exprDenotes_rename_base {L : LogicalWorld} {n₁ n₂ k : Nat} {Γ₁ : Metalean.Ctx L.ζ L.ps.length 0 n₁}
    {Γ₂ : Metalean.Ctx L.ζ L.ps.length 0 n₂} (ρ : Ren n₁ n₂)
    (hρ : L.E[Γ₂] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) ⊣ Γ₁)
    {Δ : Metalean.Ctx L.ζ L.ps.length n₁ (n₁ + k)}
    (hΔ : TeleWF L.E (fun _ => True) Γ₁ Δ) (hΓΔ : L.E[Γ₁ ++ Δ] ⊢ ok)
    {φ : U32 → Option (Var (n₁ + k))} {e : U32} {t : Expr L.ζ L.ps.length (n₁ + k)} {r : RawTerm}
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ₁ ++ Δ)) φ e t)
    (hp : ExprProjTeleOK L.E L.B L.nodes e t) (hr : RawTermDenotes L.nodes e r) (hmb : r.maxBound = 0)
    (hty : ∃ T, L.E[Γ₁ ++ Δ] ⊢ t : T) {φ₂ : U32 → Option (Var (n₂ + k))}
    (hφ : ∀ fv v, φ fv = some v → φ₂ fv = some (ρ.liftN k v)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
      (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) k Δ)) φ₂ e (t.rename (ρ.liftN k)) ∧
    ExprProjTeleOK L.E L.B L.nodes e (t.rename (ρ.liftN k)) := by
  have hσ : L.E[Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) k Δ] ⊢
      (Subst.liftN (fun v => Expr.var (ρ v)) k) ⊣ Γ₁ ++ Δ := SubstWF.liftN hΔ hρ
  refine exprDenotes_rename_ctx hd hp _ _ (ρ.liftN k) (Subst.liftN (fun v => Expr.var (ρ v)) k) 0 r hr (by omega)
    (Nat.zero_le _) (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)) hφ (fun v => ?_) ?_ ?_ ?_
  · rw [varTele_letSubst, varTele_letSubst, Expr.subst_id, Subst.liftN_vars]
    rfl
  · rw [varTele_toCtx, varTele_toCtx]; exact hσ
  · rw [varTele_toCtx]; exact hΓΔ
  · rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hty

#print axioms exprDenotes_rename_base

theorem ren_liftN_val {a n : Nat} (ρ : Ren a n) :
    ∀ (k : Nat) (v : Fin (a + k)),
      (ρ.liftN k v).val = if h : v.val < a then (ρ ⟨v.val, h⟩).val else n + (v.val - a)
  | 0, v => by simp [Ren.liftN]
  | k + 1, v => by
    cases v using Fin.lastCases with
    | last => simp [Ren.liftN, Ren.lift_last]
    | cast v =>
      rw [Ren.liftN, Ren.lift_castSucc, Fin.val_castSucc, ren_liftN_val ρ k v]
      simp

/-- **Renaming a binder list's base.** A binder list read over `Γ₁` extended by `Δpre`, its stacked locals
`clos` read through `φ₁`, reads over `Γ₂` extended by `Δpre` substituted along a typed renaming `ρ`, under any base
map `φ₂` sending `φ₁`'s locals to their renamed variables. -/
theorem bindRaw_rename_base {L : LogicalWorld} {n₁ n₂ : Nat} {Γ₁ : Metalean.Ctx L.ζ L.ps.length 0 n₁}
    {Γ₂ : Metalean.Ctx L.ζ L.ps.length 0 n₂} (ρ : Ren n₁ n₂)
    (hρ : L.E[Γ₂] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) ⊣ Γ₁)
    {φ₁ : U32 → Option (Var n₁)} {φ₂ : U32 → Option (Var n₂)}
    (hφ : ∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v)) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' : List U32) (Δpre : Metalean.Ctx L.ζ L.ps.length n₁ (n₁ + clos.length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (n₁ + clos.length) (n₁ + clos'.length)) {m' : Nat}
      (Ξ' : LocalTele L.ζ L.ps.length (n₁ + clos'.length) m'),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₁ clos (varTele (Γ₁ ++ Δpre)) qs clos' Δ Ξ' →
      L.E[(Γ₁ ++ Δpre) ++ Δ] ⊢ ok → clos.Nodup →
      (∀ q ∈ qs, q.2.maxBound = 0) → (∀ q ∈ qs, φ₂ q.1 = none) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (n₂ + clos.length) (n₂ + clos'.length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₂ clos
          (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) clos.length Δpre)) qs clos' Δ'
          (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) clos'.length (Δpre ++ Δ)))
  | [], clos, clos', Δpre, Δ, _, Ξ', h, _, _, _, _ => by
    cases h
    exact ⟨.nil, .nil⟩
  | (xi, rT) :: rest, clos, clos', Δpre, Δ, _, Ξ', h, hok, hnd, hmb, hfr => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hassoc : (Γ₁ ++ Δpre) ++ ((Tele.nil.snoc A) ++ Δ_rest) = ((Γ₁ ++ Δpre).snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    rw [hassoc] at hok
    have hokA := ctxWF_append_left hok
    have hokP : L.E[Γ₁ ++ Δpre] ⊢ ok := ctxWF_append_left (Δ := Tele.nil.snoc A) hokA
    obtain ⟨u, hAu⟩ : ∃ u, L.E[Γ₁ ++ Δpre] ⊢ A : .sort u := by cases hokA with | snoc _ hA => exact hA
    have hφ' : ∀ fv v, extendFreeStack φ₁ clos fv = some v →
        extendFreeStack φ₂ clos fv = some (ρ.liftN clos.length v) := by
      intro fv v hv
      by_cases hm : fv ∈ clos
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        rw [extendFreeStack_getElem φ₁ clos hnd j hj] at hv
        cases hv
        rw [extendFreeStack_getElem φ₂ clos hnd j hj]
        congr 1
        apply Fin.ext
        rw [ren_liftN_val]
        simp only
        split
        · omega
        · omega
      · rw [extendFreeStack_not_mem φ₁ clos fv hm] at hv
        rw [extendFreeStack_not_mem φ₂ clos fv hm]
        cases hP : φ₁ fv with
        | none => rw [hP] at hv; cases hv
        | some w =>
          rw [hP] at hv
          cases hv
          rw [hφ fv w hP]
          simp only [Option.map_some, Option.some.injEq]
          apply Fin.ext
          rw [ren_liftN_val]
          simp [w.isLt]
    obtain ⟨hA', hpA'⟩ := exprDenotes_rename_base (Δ := Δpre) ρ hρ (teleWF_of_ok hokP) hokP hTyD hTyP hTyR
      (hmb _ List.mem_cons_self) ⟨_, hAu⟩ hφ'
    have hσeq : A.subst (Subst.liftN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) clos.length) =
        A.rename (ρ.liftN clos.length) := by
      rw [Subst.liftN_vars, Expr.subst_vars]
    obtain ⟨Δ'r, hbindR⟩ := bindRaw_rename_base ρ hρ hφ rest (xi :: clos) clos' (Δpre.snoc A) Δ_rest Ξ' hRest hok
      (List.nodup_cons.mpr ⟨hxiNot, hnd⟩) (fun q hq => hmb q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfr q (List.mem_cons_of_mem _ hq))
    have hΞ : Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) (xi :: clos).length (Δpre.snoc A) =
        (Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) clos.length Δpre).snoc
          (A.rename (ρ.liftN clos.length)) := by
      rw [← hσeq]; rfl
    rw [hΞ] at hbindR
    have hΔeq : Δpre ++ ((Tele.nil.snoc A) ++ Δ_rest) = Δpre.snoc A ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨(Tele.nil.snoc (A.rename (ρ.liftN clos.length))) ++ Δ'r, ?_⟩
    rw [hΔeq]
    exact .cons (hfr _ List.mem_cons_self) hxiNot hTyR hA' hpA' hbindR

#print axioms bindRaw_rename_base

/-- **A typed family application.** The head of a family applied to a list of its parameters and indices,
when typed, is convertible at its type to the family at those arguments. -/
theorem indHead_foldl_defeq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    (args : List (Expr ζ ℓ n)) (hlen : args.length = ι.nparams + ι.nindices s) {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ args.foldl .app (indHeadSpec E η s ls).term.wkClosed : T) :
    E[Γ] ⊢ args.foldl .app (indHeadSpec E η s ls).term.wkClosed ≡
      .ind η s ls (fun p => args[p.val]'(by omega)) (fun i => args[ι.nparams + i.val]'(by omega)) : T := by
  have happ : args.foldl .app (indHeadSpec E η s ls).term.wkClosed =
      (indHeadSpec E η s ls).term.wkClosed.apps (fun i : Fin (ι.nparams + ι.nindices s) => args[i.val]'(by omega)) :=
    applyArgs_eq_apps _ args hlen
  rw [happ] at h ⊢
  have hsat := HeadSpec.term_saturate_defeq (indHeadSpec E η s ls) hE hΓ h
  have hbody : (indHeadSpec E η s ls).body.subst
      (fun i : Fin (ι.nparams + ι.nindices s) => args[i.val]'(by omega)) =
      .ind η s ls (fun p => args[p.val]'(by omega)) (fun i => args[ι.nparams + i.val]'(by omega)) := by
    simp [indHeadSpec, Expr.subst]
  exact hbody ▸ hsat

#print axioms indHead_foldl_defeq

/-- **A family application's indices.** A reading of a family constant applied to arguments, convertible to the
family `t` at indices `idx'`, reads its arguments past the parameters as terms convertible to `idx'`. -/
theorem family_spine_indices {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    (hΓ : L.E[Γ] ⊢ ok) {φ : U32 → Option (Var n)} {e : U32} {r : RawTerm} {tF : Expr L.ζ L.ps.length n}
    (hr : RawTermDenotes L.nodes e r)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ e tF)
    (hp : ExprProjTeleOK L.E L.B L.nodes e tF)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {t : Fin ι.nsorts} {ls : Fin ι.nlevels → Level L.ps.length}
    {ps' : Fin ι.nparams → Expr L.ζ L.ps.length n} {idx' : Fin (ι.nindices t) → Expr L.ζ L.ps.length n}
    (hT : L.E[Γ] ⊢ tF ≡ .ind η t ls ps' idx' typ)
    {nI : U32} {us : List U32} (hhead : (RawTerm.spine r).1 = .const nI us)
    (hlen : (RawTerm.spine r).2.length = ι.nparams + ι.nindices t)
    {occ : Occurrence} (hres : L.B.resolve nI = some occ) (hco : L.B.coord occ = some (.ind η t)) :
    ∃ (argHs : List U32) (args' : List (Expr L.ζ L.ps.length n)) (hargs : args'.length = ι.nparams + ι.nindices t),
      List.Forall₂ (RawTermDenotes L.nodes) argHs (RawTerm.spine r).2 ∧
      List.Forall₂ (ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ) argHs args' ∧
      List.Forall₂ (ExprProjTeleOK L.E L.B L.nodes) argHs args' ∧
      ∀ i : Fin (ι.nindices t), ∃ T, L.E[Γ] ⊢ args'[ι.nparams + i.val]'(by omega) ≡ idx' i : T := by
  obtain ⟨eH, h', argHs, args', heq, hrH, hdH, -, hfr, hfd, hfp⟩ := exprDenotes_spine_decomp r hr hd hp
  rw [hhead] at hrH
  cases hrH with
  | const hc =>
  have hinv : ∃ (lsL : List (Level L.ps.length)) (t₀ : Expr L.ζ L.ps.length 0),
      denoteCoord L.E L.B (.ind η t) lsL = some t₀ ∧ h' = t₀.wkClosed := by
    cases hdH with
    | const hc' hres' hco' _ hdt =>
      rw [hc] at hc'; cases hc'
      rw [hres] at hres'; cases hres'
      rw [hco] at hco'; cases hco'
      exact ⟨_, _, hdt, rfl⟩
    | _ => simp_all
  obtain ⟨lsL, t₀, hden, rfl⟩ := hinv
  simp only [denoteCoord, Option.map_eq_some_iff] at hden
  obtain ⟨lsF, -, rfl⟩ := hden
  have hargsLen : args'.length = ι.nparams + ι.nindices t := by
    rw [← hfd.length_eq, hfr.length_eq, hlen]
  obtain ⟨l, hl⟩ := hT.left
  rw [heq] at hl
  have hsat := indHead_foldl_defeq L.hE hΓ args' hargsLen hl
  have hind : L.E[Γ] ⊢ .ind η t lsF (fun p => args'[p.val]'(by omega)) (fun i => args'[ι.nparams + i.val]'(by omega))
      ≡ .ind η t ls ps' idx' typ :=
    (TypeEq.ofDefEq hsat.symm).trans (heq ▸ hT)
  obtain ⟨-, hidx⟩ := typeEq_ind_inj L.hE hΓ hind
  exact ⟨argHs, args', hargsLen, hfr, hfd, hfp, hidx⟩

#print axioms family_spine_indices

/-- **A reopened shape over its reopening locals.** `shape_reopen_read` with the reopening locals read through the base
map rather than stacked: the arguments bind over the frame as a telescope convertible over it to `Xq`. -/
theorem shape_reopen_read_base {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {oqs args : List (U32 × RawTerm)}
    {Pq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length)}
    {Xq : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
      (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length)}
    {Fq : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length)}
    {rbM rbF : RawTerm} (hmbM : rbM.maxBound ≤ oqs.length)
    {c' : U32} {T : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)}
    (hc' : RawTermDenotes L.nodes c' rbM)
    (hcD0 : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Pq) (fun _ => none) c' T)
    (hcP0 : ExprProjTeleOK L.E L.B L.nodes c' T) (hPok : L.E[Pq] ⊢ ok) (hTEq : L.E[Pq] ⊢ T ≡ Xq.pi Fq typ)
    (hfp : FieldPeel gs rbM oqs args rbF)
    (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ args, ∃ h, RawTermDenotes L.nodes h q.2) :
    ∃ (ΔA : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
        (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length))
      (tF : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length)),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (extendFreeStack (k := 0) (fun _ => none) ((oqs.map (·.1)).reverse)) List.nil (varTele Pq) args
        ((args.map (·.1)).reverse) ΔA (varTele (Pq ++ ΔA)) ∧
      L.E[Pq ++ ΔA] ⊢ ok ∧ CtxEquiv L.E (Pq ++ ΔA) (Pq ++ Xq) ∧
      L.E[Pq ++ ΔA] ⊢ tF ≡ Fq typ ∧ (∀ q ∈ args, q.2.maxBound = 0) ∧
      ∃ cEnd, RawTermDenotes L.nodes cEnd rbF ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Pq ++ ΔA)) (fun _ => none) cEnd tF ∧
        ExprProjTeleOK L.E L.B L.nodes cEnd tF := by
  obtain ⟨ΔA, tF, hA, hbind, hokA, hctx, htF, hmbq, cEnd, hcR, hcD, hcP⟩ :=
    shape_reopen_read hG hmbM hc' hcD0 hcP0 hPok hTEq hfp (by simp) hpw hloc
  have hC : ((oqs ++ args).map (·.1)).reverse = (args.map (·.1)).reverse ++ (oqs.map (·.1)).reverse := by simp
  have h₁ : 0 + ((List.nil : List U32) ++ (oqs.map (·.1)).reverse).length =
      0 + ((oqs.map (·.1)).reverse).length + (List.nil : List U32).length :=
    rfl
  have h₂ : 0 + (((oqs ++ args).map (·.1)).reverse).length =
      0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length := by simp; omega
  obtain ⟨ΔA', hbind', heq⟩ := BindRawDenotes.unstack (L := L) (k := 0) (φ₀ := fun _ => none) ((oqs.map (·.1)).reverse)
    args List.nil ((args.map (fun q : U32 × RawTerm => q.1)).reverse)
    (((oqs ++ args).map (fun q : U32 × RawTerm => q.1)).reverse) Pq ΔA (varTele (Pq ++ ΔA)) h₁ h₂ hC
    hbind (fun q hq hm => by
      obtain ⟨p, hp, hpq⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      have := (List.pairwise_append.mp hpw).2.2 p hp q hq
      rw [hpq] at this; exact Nat.lt_irrefl _ this)
  have hΔq : ctxRecast rfl h₁ Pq = Pq := rfl
  rw [hΔq] at hbind' heq
  rw [heq] at hbind'
  have hokA' : L.E[Pq ++ ΔA'] ⊢ ok := by rw [← heq]; exact ctxWF_recast h₂ hokA
  have hctx' := ctxEquiv_recast h₂ hctx
  rw [heq, ctxRecast_append (rfl : 0 + ((oqs.map (·.1)).reverse).length = _) h₂, teleRecast_trans] at hctx'
  have hcD' := exprDenotes_recast h₂ hcD
  rw [heq] at hcD'
  have htF' := typeEq_recast h₂ htF
  rw [heq, exprRecast_trans] at htF'
  refine ⟨ΔA', exprRecast rfl h₂ tF, hbind', hokA', hctx', htF', hmbq, cEnd, hcR, ?_,
    exprProjTeleOK_recast h₂ hcP⟩
  simpa using hcD'

#print axioms shape_reopen_read_base

/-- A binder list read over a variable frame ends at the frame extended by its telescope. -/
theorem BindRawDenotes.final_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    {m m' : Nat} {clos clos' : List U32} {Ξ : LocalTele ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)} {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : LocalTele ζ ps.length (k + clos'.length) m'}
    (h : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ') :
    ∀ (Γ : Metalean.Ctx ζ ps.length 0 (k + clos.length)), m = k + clos.length → HEq Ξ (varTele Γ) →
      HEq Ξ' (varTele (Γ ++ Δ)) := by
  induction h with
  | nil => intro Γ _ hΞ; exact hΞ
  | @cons m₀ _ _ Ξ _ _ _ A _ _ Δ_rest _ _ _ _ _ _ _ ih =>
    intro Γ hm hΞ
    subst hm
    have hΓ : Ξ = varTele Γ := eq_of_heq hΞ
    subst hΓ
    have h1 := ih (Γ.snoc A) (by simp only [List.length_cons]; omega) HEq.rfl
    have hassoc : Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = (Γ.snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    rw [hassoc]; exact h1

/-- Context extension cancels on the left. -/
theorem ctx_append_cancel_left {ζ : Sigs} {ℓ n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n) {m : Nat}
    (Δ₁ : Metalean.Ctx ζ ℓ n m) : ∀ {Δ₂ : Metalean.Ctx ζ ℓ n m}, Γ ++ Δ₁ = Γ ++ Δ₂ → Δ₁ = Δ₂ := by
  induction Δ₁ with
  | nil =>
    intro Δ₂ _
    cases Δ₂ with
    | nil => rfl
    | snoc Δ₂ _ => exact absurd (Tele.le Δ₂) (by omega)
  | snoc Δ₁ A ih =>
    intro Δ₂ h
    cases Δ₂ with
    | nil => exact absurd (Tele.le Δ₁) (by omega)
    | snoc Δ₂ B =>
      have h' : (Γ ++ Δ₁).snoc A = (Γ ++ Δ₂).snoc B := h
      injection h' with _ h1 h2
      rw [ih h1, h2]

/-- **A reopened shape's arguments in a minor premise's frame.** Arguments bound over a frame `Δq` (the reopening
locals read through the base map) as a telescope convertible over `Δq` to `Xq` bind over any frame `Γm` that `Δq`
renames into along a typed `ρ`, as a telescope convertible over `Γm` to `Xq` substituted along `ρ`. -/
theorem args_into_frame {L : LogicalWorld} {M K : Nat} {Δq : Metalean.Ctx L.ζ L.ps.length 0 M}
    {φq : U32 → Option (Var M)} {args : List (U32 × RawTerm)}
    {ΔA Xq : Metalean.Ctx L.ζ L.ps.length M (M + ((args.map (·.1)).reverse).length)}
    (hbind : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φq List.nil (varTele Δq) args
      ((args.map (·.1)).reverse) ΔA (varTele (Δq ++ ΔA)))
    (hokA : L.E[Δq ++ ΔA] ⊢ ok) (hctx : CtxEquiv L.E (Δq ++ ΔA) (Δq ++ Xq))
    (hmbq : ∀ q ∈ args, q.2.maxBound = 0)
    {Γm : Metalean.Ctx L.ζ L.ps.length 0 K} (hΓm : L.E[Γm] ⊢ ok) (ρ : Ren M K)
    (hρ : L.E[Γm] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length M K) ⊣ Δq)
    {φm : U32 → Option (Var K)} (hφ : ∀ fv v, φq fv = some v → φm fv = some (ρ v))
    (hfr : ∀ q ∈ args, φm q.1 = none) :
    BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φm List.nil (varTele Γm) args
      ((args.map (·.1)).reverse) (Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA)
      (varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA)) ∧
    L.E[Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA] ⊢ ok ∧
    CtxEquiv L.E (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA)
      (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length Xq) := by
  obtain ⟨Δ', hb⟩ := bindRaw_rename_base (Γ₁ := Δq) (Γ₂ := Γm) ρ hρ hφ args List.nil ((args.map (·.1)).reverse)
    .nil ΔA (varTele (Δq ++ ΔA)) hbind (by simpa using hokA) List.nodup_nil hmbq hfr
  rw [Tele.nil_append] at hb
  have hfin := eq_of_heq (BindRawDenotes.final_eq hb Γm rfl HEq.rfl)
  have hΔ' : Δ' = Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA := by
    have h2 := congrArg LocalTele.toCtx hfin
    rw [varTele_toCtx, varTele_toCtx] at h2
    exact ctx_append_cancel_left Γm _ h2.symm
  subst hΔ'
  exact ⟨hb, (TeleWF.substitution hρ (teleWF_of_ok hokA)).appendCtxWF hΓm, ctxEquiv_substN hρ hΓm hctx hokA⟩

#print axioms args_into_frame

/-- A local found by `freeMapOfList` is the list's local at the found position. -/
theorem freeMapOfList_spec {k : Nat} {qs : List (U32 × RawTerm)} (hlen : qs.length = k) {fv : U32} {v : Var k}
    (h : freeMapOfList qs hlen fv = some v) : (qs[v.val]'(by omega)).1 = fv := by
  unfold freeMapOfList at h
  split at h
  · rename_i j hj
    split at h
    · cases h
      obtain ⟨_, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      exact of_decide_eq_true hp
    · cases h
  · cases h

/-- Instantiating a term whose spine has a constant head leaves a spine with that head only if the term's own
spine has it. -/
theorem spine_const_of_substBlock (args : List RawTerm) (hargs : ∀ a ∈ args, ∃ fv, a = .free fv) (d : Nat)
    {n : U32} {us : List U32} :
    ∀ (r : RawTerm), (RawTerm.spine (r.substBlock args d)).1 = .const n us → (RawTerm.spine r).1 = .const n us
  | .app f a, h => by
    simp only [RawTerm.substBlock, RawTerm.spine] at h ⊢
    exact spine_const_of_substBlock args hargs d f h
  | .const _ _, h => by simpa [RawTerm.substBlock, RawTerm.spine] using h
  | .bound i, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [RawTerm.spine] at h
    · split at h
      · rename_i hi
        obtain ⟨fv, hfv⟩ := hargs _ (List.getElem_mem (by omega : args.length - 1 - (i - d) < args.length))
        rw [hfv] at h; simp [RawTerm.shift, RawTerm.spine] at h
      · simp [RawTerm.spine] at h
  | .free _, h | .sort _, h | .natLit _, h | .strLit _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h => by simp [RawTerm.substBlock, RawTerm.spine] at h


/-- **A family's indices in a minor premise's frame.** The index handles of a reopened shape's family, read in the
frame `Γm` extended by the renamed argument telescope, read as terms convertible to the field's indices renamed
along `ρ`. -/
theorem idx_into_frame {L : LogicalWorld} {M K : Nat} {Δq : Metalean.Ctx L.ζ L.ps.length 0 M}
    {oqs args : List (U32 × RawTerm)}
    {ΔA : Metalean.Ctx L.ζ L.ps.length M (M + ((args.map (·.1)).reverse).length)}
    (hokA : L.E[Δq ++ ΔA] ⊢ ok)
    (hlen : (oqs ++ args).length = M + ((args.map (·.1)).reverse).length) (hM : oqs.length = M)
    (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    {rbF : RawTerm} {cEnd : U32} {tF : Expr L.ζ L.ps.length (M + ((args.map (·.1)).reverse).length)}
    (hcR : RawTermDenotes L.nodes cEnd rbF)
    (hcD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Δq ++ ΔA)) (fun _ => none) cEnd tF)
    (hcP : ExprProjTeleOK L.E L.B L.nodes cEnd tF)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {t : Fin ι.nsorts} {ls : Fin ι.nlevels → Level L.ps.length}
    {ps' : Fin ι.nparams → Expr L.ζ L.ps.length (M + ((args.map (·.1)).reverse).length)}
    {idx' : Fin (ι.nindices t) → Expr L.ζ L.ps.length (M + ((args.map (·.1)).reverse).length)}
    (htF : L.E[Δq ++ ΔA] ⊢ tF ≡ .ind η t ls ps' idx' typ)
    {nI : U32} {us : List U32}
    (hhead : (RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).1 = .const nI us)
    (hslen : (RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).2.length =
      ι.nparams + ι.nindices t)
    {occ : Occurrence} (hres : L.B.resolve nI = some occ) (hco : L.B.coord occ = some (.ind η t))
    {idxHs : List U32}
    (hidxH : List.Forall₂ (RawTermDenotes L.nodes) idxHs
      ((RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).2.drop ι.nparams))
    {Γm : Metalean.Ctx L.ζ L.ps.length 0 K} (ρ : Ren M K)
    (hρ : L.E[Γm] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length M K) ⊣ Δq)
    {φm : U32 → Option (Var K)} (hφ : ∀ (j : Nat) (hj : j < oqs.length), φm (oqs[j]'hj).1 = some (ρ ⟨j, by omega⟩)) :
    ∃ idxR : List (Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length)),
      List.Forall₂ (ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA))
        (extendFreeStack φm ((args.map (·.1)).reverse))) idxHs idxR ∧
      List.Forall₂ (ExprProjTeleOK L.E L.B L.nodes) idxHs idxR ∧
      ∃ hR : idxR.length = ι.nindices t, ∀ i : Fin (ι.nindices t), ∃ T,
        L.E[Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA] ⊢
          idxR[i.val]'(by omega) ≡ (idx' i).rename (ρ.liftN ((args.map (·.1)).reverse).length) : T := by
  have hargsFree : ∀ x ∈ ((oqs ++ args).map fun q => RawTerm.free q.1), ∃ fv, x = .free fv := by
    intro x hx; obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩
  have hhead0 := spine_const_of_substBlock _ hargsFree 0 rbF hhead
  have hsp := spine_substBlock_const ((oqs ++ args).map fun q => RawTerm.free q.1) 0 rbF hhead0
  have hslen0 : (RawTerm.spine rbF).2.length = ι.nparams + ι.nindices t := by
    rw [hsp] at hslen; simpa using hslen
  obtain ⟨argHs, args', hargsLen, hfrB, hfdB, hfpB, hidxEq⟩ :=
    family_spine_indices hokA hcR hcD hcP htF hhead0 hslen0 hres hco
  -- the instantiated family has no loose bound variables
  have hmbF : (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0).maxBound = 0 := by
    have h1 := exprDenotes_maxBound_le hcD hcR
    have := rawTerm_substBlock_free_maxBound (fvs := (oqs ++ args).map (·.1)) (r := rbF)
      (by simp at hlen h1 ⊢; omega)
    simpa [List.map_map, Function.comp_def] using this
  have hmbArgs := (rawTerm_spine_maxBound _ hmbF).2
  rw [hsp] at hidxH hmbArgs
  have haR : ((args.map (·.1)).reverse).length = args.length := by simp
  have hlen' : oqs.length + args.length = M + args.length := by simp at hlen; omega
  -- the free map of the canonical frame against the minor premise's
  have hndA : ((args.map (·.1)).reverse).Nodup := by
    rw [List.nodup_reverse]
    exact List.pairwise_map.mpr ((List.pairwise_append.mp hpw).2.1.imp fun h he => by
      rw [he] at h; exact Nat.lt_irrefl _ h)
  have hφmap : ∀ fv v, freeMapOfList (oqs ++ args) hlen fv = some v →
      extendFreeStack φm ((args.map (·.1)).reverse) fv = some (ρ.liftN ((args.map (·.1)).reverse).length v) := by
    intro fv v hv
    have hspec := freeMapOfList_spec hlen hv
    by_cases hvo : v.val < oqs.length
    · rw [List.getElem_append_left hvo] at hspec
      subst hspec
      have hnot : (oqs[v.val]'hvo).1 ∉ (args.map (·.1)).reverse := by
        intro hm
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
        have := (List.pairwise_append.mp hpw).2.2 _ (List.getElem_mem hvo) q hq
        rw [hqe] at this; exact Nat.lt_irrefl _ this
      rw [extendFreeStack_not_mem φm _ _ hnot, hφ v.val hvo]
      simp only [Option.map_some, Option.some.injEq]
      apply Fin.ext
      rw [ren_liftN_val]
      simp [show v.val < M by omega]
    · have hi : v.val - oqs.length < args.length := by omega
      rw [List.getElem_append_right (by omega)] at hspec
      subst hspec
      have hidx : ((args.map (·.1)).reverse)[args.length - 1 - (v.val - oqs.length)]'(by omega) =
          (args[v.val - oqs.length]'hi).1 := by
        have hix : args.length - 1 - (args.length - 1 - (v.val - oqs.length)) = v.val - oqs.length := by omega
        simp [List.getElem_reverse, hix]
      rw [← hidx, extendFreeStack_getElem φm _ hndA _ (by omega)]
      congr 1
      apply Fin.ext
      rw [ren_liftN_val]
      simp only [List.length_reverse, List.length_map]
      split
      · omega
      · omega
  have hσ := SubstWF.liftN (teleWF_of_ok hokA) hρ
  have hlenH : idxHs.length = ι.nindices t := by
    rw [hidxH.length_eq]; simp [hslen0]
  have hone : ∀ i : Fin (ι.nindices t),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA))
        (extendFreeStack φm ((args.map (·.1)).reverse)) (idxHs[i.val]'(by omega))
        ((args'[ι.nparams + i.val]'(by omega)).rename (ρ.liftN ((args.map (·.1)).reverse).length)) ∧
      ExprProjTeleOK L.E L.B L.nodes (idxHs[i.val]'(by omega))
        ((args'[ι.nparams + i.val]'(by omega)).rename (ρ.liftN ((args.map (·.1)).reverse).length)) ∧
      ∃ T, L.E[Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA] ⊢
        (args'[ι.nparams + i.val]'(by omega)).rename (ρ.liftN ((args.map (·.1)).reverse).length) ≡
          (idx' i).rename (ρ.liftN ((args.map (·.1)).reverse).length) : T := by
    intro i
    have hAH : argHs.length = ι.nparams + ι.nindices t := by rw [hfrB.length_eq, hslen0]
    have hB := hfrB.get (i := ι.nparams + i.val) (by omega) (by omega)
    have hD := hfdB.get (i := ι.nparams + i.val) (by omega) (by omega)
    have hP := hfpB.get (i := ι.nparams + i.val) (by omega) (by omega)
    have hI := hidxH.get (i := i.val) (by omega) (by simp; omega)
    simp only [List.get_eq_getElem, List.getElem_drop, List.getElem_map] at hB hD hP hI
    have hsub := exprDenotes_substBlock_free (Γ := Δq ++ ΔA) hlen hpw hD hP hB hI
    obtain ⟨T, hT⟩ := hidxEq i
    have hren := exprDenotes_rename_base (Γ₁ := Δq) (Δ := ΔA) ρ hρ (teleWF_of_ok hokA) hokA hsub.1 hsub.2 hI
      (hmbArgs _ (List.mem_map_of_mem (List.getElem_mem _))) ⟨T, hT.left⟩ hφmap
    have hT' := hT.substitution hσ
    rw [Subst.liftN_vars, Expr.subst_vars, Expr.subst_vars] at hT'
    exact ⟨hren.1, hren.2, _, hT'⟩
  refine ⟨List.ofFn fun i : Fin (ι.nindices t) =>
      (args'[ι.nparams + i.val]'(by omega)).rename (ρ.liftN ((args.map (·.1)).reverse).length), ?_, ?_, by simp,
    fun i => ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [hlenH], fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact (hone ⟨j, by omega⟩).1
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [hlenH], fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact (hone ⟨j, by omega⟩).2.1
  · simp only [List.getElem_ofFn]
    exact (hone i).2.2

#print axioms idx_into_frame

theorem closeStack_free_not_mem {x : U32} : ∀ (cs : List U32) (d : Nat), x ∉ cs → closeStack (.free x) cs d = .free x
  | [], _, _ => rfl
  | y :: ys, d, h => by
    have hne : x ≠ y := fun he => h (he ▸ List.mem_cons_self)
    simp only [closeStack, RawTerm.close, hne, ↓reduceIte]
    exact closeStack_free_not_mem ys (d + 1) (fun hm => h (List.mem_cons_of_mem _ hm))

/-- Spine congruence: a typed application is convertible to the same head applied to arguments each convertible at
every type of the original argument. -/
theorem apps_congr_defeq' {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {f t : Expr ζ ℓ n} {as₁ as₂ : Fin m → Expr ζ ℓ n}
    (ha : ∀ (i : Fin m) {T}, E[Γ] ⊢ as₁ i : T → E[Γ] ⊢ as₁ i ≡ as₂ i : T)
    (ht : E[Γ] ⊢ f.apps as₁ : t) :
    E[Γ] ⊢ f.apps as₁ ≡ f.apps as₂ : t := by
  induction m generalizing t with
  | zero => exact ht
  | succ m ih =>
    rw [Expr.apps_last] at ht
    rw [Expr.apps_last, Expr.apps_last]
    have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
    have ⟨_, hπ⟩ := hft.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hf' := ih (fun i {_} h => ha i.castSucc h) hft
    have ha' := ha (Fin.last m) hat
    exact hres.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))

/-- Arguments convertible at some type are convertible at every type of the first. -/
theorem defeq_at_every_type {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {a b T₀ : Expr ζ ℓ n} (h : E[Γ] ⊢ a ≡ b : T₀) {T : Expr ζ ℓ n} (ha : E[Γ] ⊢ a : T) :
    E[Γ] ⊢ a ≡ b : T :=
  TypeEq.conv (Defeq.uniqTy hE hΓ h.left ha) h

theorem typeEq_wk_snoc' {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc D] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (by simpa [Expr.wk, Expr.wkFrom, Expr.rename] using d.wk D)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Entrywise convertible contexts have convertible variable types. -/
theorem ctxEquiv_get_typeEq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using typeEq_wk_snoc' _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using typeEq_wk_snoc' _ (ih w)

theorem typeEq_ctxEquiv_toRight' {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n}
    (h : CtxEquiv E Γ₁ Γ₂) {t₁ t₂ : Expr ζ ℓ n} (ht : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction ht using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (ctxEquiv_toRight h d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A substitution typed against a context is typed against any entrywise convertible one. -/
theorem substWF_of_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Δ P : Metalean.Ctx ζ ℓ 0 n}
    {Γ₂ : Metalean.Ctx ζ ℓ 0 m} (h : CtxEquiv E Δ P) {σ : Subst ζ ℓ n m} (hσ : E[Γ₂] ⊢ σ ⊣ P) :
    E[Γ₂] ⊢ σ ⊣ Δ := fun v => by
  have hg := typeEq_ctxEquiv_toRight' h (ctxEquiv_get_typeEq h v)
  have hs := TypeEq.substitution hσ hg
  exact hs.symm.conv (hσ v)

#print axioms substWF_of_ctxEquiv

theorem foldl_app_rename {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) :
    ∀ (args : List (Expr ζ ℓ m)) (h : Expr ζ ℓ m),
      (args.foldl .app h).rename ρ = (args.map (·.rename ρ)).foldl .app (h.rename ρ)
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_app_rename ρ rest (.app h a)]
    rfl

/-- `applyBound` as a left fold of the bound variables over the weakened head. -/
theorem applyBound_eq_foldl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    ∀ k : Nat, e.applyBound k =
      (List.ofFn fun i : Fin k => (Expr.var (Fin.natAdd n i) : Expr ζ ℓ (n + k))).foldl .app (e.wkN k)
  | 0 => rfl
  | k + 1 => by
    rw [Expr.applyBound, applyBound_eq_foldl e k, List.ofFn_succ_last, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 1
    · rw [Expr.wk, Expr.wkFrom, foldl_app_rename, List.map_ofFn]
      congr 1
      apply List.ofFn_inj.mpr
      funext i
      simp only [Function.comp_apply, Expr.rename]
      congr 1
      apply Fin.ext
      simp [Ren.wkFrom]


#print axioms applyBound_eq_foldl

/-- An induction hypothesis's return type over its field's arguments: the motive `vM` at the indices `idxs`, applied
to the field `vF` at the arguments. -/
def ihRet {ζ : Sigs} {ℓ K : Nat} (a : Nat) {ni : Nat} (vM vF : Var K) (idxs : Fin ni → Expr ζ ℓ (K + a)) :
    Expr ζ ℓ (K + a) :=
  .app (((Expr.var vM : Expr ζ ℓ K).wkN a).apps idxs) ((Expr.var vF : Expr ζ ℓ K).applyBound a)

/-- **An induction hypothesis's type in a minor premise's frame.** The induction hypothesis a minor premise binds
for a recursive field whose shape reads as `Π Pq, Π Xq, I_t ps idx'` reads, in any frame `Γm` that the shape's
reopening locals rename into along a typed `ρ`, as the Π over `Xq` renamed of the motive at `idx'` renamed applied to
the field at the arguments. -/
theorem ih_read_gen {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {oqs args : List (U32 × RawTerm)} {M a : Nat} (hMdef : 0 + ((oqs.map (·.1)).reverse).length = M)
    (hadef : ((args.map (·.1)).reverse).length = a)
    {Pq : Metalean.Ctx L.ζ L.ps.length 0 (M)}
    {Xq : Metalean.Ctx L.ζ L.ps.length (M)
      (M + a)}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {t : Fin ι.nsorts} {ls : Fin ι.nlevels → Level L.ps.length}
    {ps' : Fin ι.nparams → Expr L.ζ L.ps.length
      (M + a)}
    {idx' : Fin (ι.nindices t) → Expr L.ζ L.ps.length
      (M + a)}
    {rbM rbF : RawTerm} (hmbM : rbM.maxBound ≤ oqs.length)
    {c' : U32} {T : Expr L.ζ L.ps.length M}
    (hc' : RawTermDenotes L.nodes c' rbM)
    (hcD0 : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Pq) (fun _ => none) c' T)
    (hcP0 : ExprProjTeleOK L.E L.B L.nodes c' T) (hPok : L.E[Pq] ⊢ ok)
    (hTEq : L.E[Pq] ⊢ T ≡ Xq.pi (.ind η t ls ps' idx') typ)
    (hfp : FieldPeel gs rbM oqs args rbF)
    (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ args, ∃ h, RawTermDenotes L.nodes h q.2)
    {nI : U32} {us : List U32}
    (hhead : (RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).1 = .const nI us)
    (hslen : (RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).2.length =
      ι.nparams + ι.nindices t)
    {occ : Occurrence} (hres : L.B.resolve nI = some occ) (hco : L.B.coord occ = some (.ind η t))
    {idxHs : List U32}
    (hidxH : List.Forall₂ (RawTermDenotes L.nodes) idxHs
      ((RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).2.drop ι.nparams))
    {K : Nat} {Γm : Metalean.Ctx L.ζ L.ps.length 0 K} (hΓm : L.E[Γm] ⊢ ok)
    (ρ : Ren (M) K)
    (hρ : L.E[Γm] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length (M) K) ⊣ Pq)
    {φm : U32 → Option (Var K)} (hφ : ∀ (j : Nat) (hj : j < oqs.length), φm (oqs[j]'hj).1 = some (ρ ⟨j, by simp at hMdef; omega⟩))
    (hfrA : ∀ q ∈ args, φm q.1 = none)
    {mq fq : U32} {vM vF : Var K} (hM : φm mq = some vM) (hF : φm fq = some vF)
    (hmqA : mq ∉ args.map (·.1)) (hfqA : fq ∉ args.map (·.1))
    {hIH : U32}
    (hIHR : RawTermDenotes L.nodes hIH (bindRaw false args
      (.app (((RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).2.drop ι.nparams).foldl
          .app (.free mq))
        ((args.map fun q => RawTerm.free q.1).foldl .app (.free fq)))))
    (hpubTy : L.E[Γm ++ Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length (M) K)
        a Xq] ⊢
      ihRet a vM vF (fun i => (idx' i).rename (ρ.liftN a)) typ) :
    ∃ A : Expr L.ζ L.ps.length K,
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γm) φm hIH A ∧
      ExprProjTeleOK L.E L.B L.nodes hIH A ∧
      L.E[Γm] ⊢ A ≡ (Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length (M) K)
        a Xq).pi
        (ihRet a vM vF (fun i => (idx' i).rename (ρ.liftN a))) typ := by
  subst hMdef hadef
  obtain ⟨ΔA, tF, hbind, hokA, hctx, htF, hmbq, cEnd, hcR, hcD, hcP⟩ :=
    shape_reopen_read_base hG hmbM hc' hcD0 hcP0 hPok hTEq hfp hpw hloc
  have hndO : ((oqs.map (·.1)).reverse).Nodup := by
    rw [List.nodup_reverse]
    exact List.pairwise_map.mpr ((List.pairwise_append.mp hpw).1.imp fun h he => by
      rw [he] at h; exact Nat.lt_irrefl _ h)
  have hndA : ((args.map (·.1)).reverse).Nodup := by
    rw [List.nodup_reverse]
    exact List.pairwise_map.mpr ((List.pairwise_append.mp hpw).2.1.imp fun h he => by
      rw [he] at h; exact Nat.lt_irrefl _ h)
  have hφq : ∀ fv v, extendFreeStack (k := 0) (fun _ => none) ((oqs.map (·.1)).reverse) fv = some v →
      φm fv = some (ρ v) := by
    intro fv v hv
    by_cases hm : fv ∈ (oqs.map (·.1)).reverse
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      rw [extendFreeStack_getElem _ _ hndO i hi] at hv
      cases hv
      have hi' : i < oqs.length := by simpa using hi
      have hj : oqs.length - 1 - i < oqs.length := by omega
      have hget : ((oqs.map (·.1)).reverse)[i]'hi = (oqs[oqs.length - 1 - i]'hj).1 := by
        rw [List.getElem_reverse]; simp
      rw [hget, hφ _ hj]
      congr 1; apply Fin.ext; simp
    · rw [extendFreeStack_not_mem _ _ _ hm] at hv; cases hv
  obtain ⟨hbind₂, hok₂, hctx₂⟩ := args_into_frame hbind hokA hctx hmbq hΓm ρ hρ hφq hfrA
  obtain ⟨idxR, hidxD, hidxP, hR, hidxEq⟩ := idx_into_frame hokA (by simp) (by simp) hpw hcR hcD hcP htF hhead hslen
    hres hco hidxH ρ hρ hφ
  -- the body over the arguments
  have hfrS : ∀ x ∈ (args.map (·.1)).reverse, φm x = none := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact hfrA q hq
  have hmqS : mq ∉ (args.map (·.1)).reverse := fun h => hmqA (List.mem_reverse.mp h)
  have hfqS : fq ∉ (args.map (·.1)).reverse := fun h => hfqA (List.mem_reverse.mp h)
  have hlift : ∀ {fv : U32} {v : Var K}, φm fv = some v →
      liftFreeN ((args.map (·.1)).reverse).length φm fv = some (Fin.castAdd _ v) := by
    intro fv v hv
    rw [liftFreeN_apply, hv]; rfl
  have hIdxArgs : List.Forall₂ (fun r a' => ∀ u, RawTermDenotes L.nodes u r →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA))
        (liftFreeN ((args.map (·.1)).reverse).length φm) u a' ∧ ExprProjTeleOK L.E L.B L.nodes u a')
      (((RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).2.drop ι.nparams).map
        fun r => closeStack r ((args.map (·.1)).reverse) 0) idxR := by
    rw [List.forall₂_iff_get]
    have hs := hslen
    simp only [List.map_append] at hs
    refine ⟨by simp [hs, hR], fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    intro u hu
    have hjH : j < idxHs.length := by rw [hidxD.length_eq]; exact h2
    exact exprDenotes_closeStack hfrS hndA (hidxD.get (i := j) hjH h2) (hidxP.get (i := j) hjH h2)
      (by have := hidxH.get (i := j) hjH (by rw [← hidxH.length_eq]; exact hjH); simpa using this) hu
  have hVarArgs : List.Forall₂ (fun r a' => ∀ u, RawTermDenotes L.nodes u r →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA))
        (liftFreeN ((args.map (·.1)).reverse).length φm) u a' ∧ ExprProjTeleOK L.E L.B L.nodes u a')
      ((args.map fun q => RawTerm.free q.1).map fun r => closeStack r ((args.map (·.1)).reverse) 0)
      (List.ofFn fun i : Fin ((args.map (·.1)).reverse).length =>
        (Expr.var (Fin.natAdd K i) : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length))) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    intro u hu
    have hjA : j < args.length := by simpa using h1
    have hmem : (args[j]'hjA).1 ∈ (args.map (·.1)).reverse :=
      List.mem_reverse.mpr (List.mem_map_of_mem (List.getElem_mem hjA))
    have hlA : ((args.map (·.1)).reverse).length = args.length := by simp
    have hidx : ((args.map (·.1)).reverse)[args.length - 1 - j]'(by omega) = (args[j]'hjA).1 := by
      have hix : args.length - 1 - (args.length - 1 - j) = j := by omega
      simp [List.getElem_reverse, hix]
    have hv := extendFreeStack_getElem φm _ hndA (args.length - 1 - j) (by omega)
    rw [hidx] at hv
    have hu' : RawTermDenotes L.nodes u (closeStack (.free (args[j]'hjA).1) ((args.map (·.1)).reverse) 0) := by
      simpa using hu
    have h := exprDenotes_closeStack_free (E := L.E) (K := .all) (B := L.B) (levels := L.srcLevels) (ps := L.ps)
      (hnodup := L.hnodup)
      (Ξ := varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA))
      φm hndA hmem hv hu'
    have hval : (⟨K + ((args.map (·.1)).reverse).length - 1 - (args.length - 1 - j), by simp; omega⟩ :
        Var (K + ((args.map (·.1)).reverse).length)) = Fin.natAdd K ⟨j, by simpa using h1⟩ := by
      apply Fin.ext; simp; omega
    rw [hval] at h
    exact h
  have hbodyRead : ∀ {e_body : U32}, RawTermDenotes L.nodes e_body (closeStack
      (.app (((RawTerm.spine (rbF.substBlock ((oqs ++ args).map fun q => RawTerm.free q.1) 0)).2.drop
          ι.nparams).foldl .app (.free mq))
        ((args.map fun q => RawTerm.free q.1).foldl .app (.free fq))) ((args.map (·.1)).reverse) 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA))
        (liftFreeN ((args.map (·.1)).reverse).length φm) e_body
        (.app (idxR.foldl .app (.var (Fin.castAdd _ vM)))
          ((List.ofFn fun i : Fin ((args.map (·.1)).reverse).length =>
            (Expr.var (Fin.natAdd K i) : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length))).foldl .app
            (.var (Fin.castAdd _ vF)))) ∧
      ExprProjTeleOK L.E L.B L.nodes e_body
        (.app (idxR.foldl .app (.var (Fin.castAdd _ vM)))
          ((List.ofFn fun i : Fin ((args.map (·.1)).reverse).length =>
            (Expr.var (Fin.natAdd K i) : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length))).foldl .app
            (.var (Fin.castAdd _ vF)))) := by
    intro e_body he
    rw [closeStack_app, closeStack_foldl_app, closeStack_free_not_mem _ _ hmqS, closeStack_foldl_app,
      closeStack_free_not_mem _ _ hfqS] at he
    cases he with
    | app hc hf ha =>
      obtain ⟨hdf, hpf⟩ := exprDenotes_foldl_app_of_raw hIdxArgs (fun u hu => by
        cases hu with | free hcu => exact ⟨.free hcu (hlift hM), .free hcu⟩) hf
      obtain ⟨hda, hpa⟩ := exprDenotes_foldl_app_of_raw hVarArgs (fun u hu => by
        cases hu with | free hcu => exact ⟨.free hcu (hlift hF), .free hcu⟩) ha
      exact ⟨.app hc hdf hda, .app hc hpf hpa⟩
  have hread := exprDenotes_bindRaw_stack false hbind₂ (fun _ h => by cases h) List.nodup_nil
    hbodyRead (by simpa [closeStack] using hIHR)
  simp only [Bool.false_eq_true, ↓reduceIte] at hread
  refine ⟨_, hread.1, hread.2, relPi_congr L.hE _ _ hctx₂ hok₂ ?_⟩
  -- the body against the public one
  have hM' : (Expr.var vM : Expr L.ζ L.ps.length K).wkN ((args.map (·.1)).reverse).length =
      (Expr.var (Fin.castAdd _ vM) : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length)) := by
    rw [Expr.wkN_eq_rename]; rfl
  have hF' : (Expr.var vF : Expr L.ζ L.ps.length K).applyBound ((args.map (·.1)).reverse).length =
      (List.ofFn fun i : Fin ((args.map (·.1)).reverse).length =>
        (Expr.var (Fin.natAdd K i) : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length))).foldl .app
        (.var (Fin.castAdd _ vF)) := by
    rw [applyBound_eq_foldl, Expr.wkN_eq_rename]; rfl
  have happs : idxR.foldl .app (.var (Fin.castAdd ((args.map (·.1)).reverse).length vM)) =
      (Expr.var (Fin.castAdd ((args.map (·.1)).reverse).length vM) :
        Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length)).apps
        (fun i : Fin (ι.nindices t) => idxR[i.val]'(by omega)) :=
    applyArgs_eq_apps _ idxR hR
  obtain ⟨l, hl⟩ := hpubTy
  have hl' := ctxEquiv_toLeft hctx₂ hl
  unfold ihRet at hl' ⊢
  rw [hM', hF'] at hl' ⊢
  rw [happs]
  set H : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length) := .var (Fin.castAdd _ vM)
  set maj : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length) :=
    (List.ofFn fun i : Fin ((args.map (·.1)).reverse).length =>
      (Expr.var (Fin.natAdd K i) : Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length))).foldl .app
      (.var (Fin.castAdd _ vF))
  have hsnoc : ∀ (xs : Fin (ι.nindices t) → Expr L.ζ L.ps.length (K + ((args.map (·.1)).reverse).length)),
      Expr.app (H.apps xs) maj = H.apps (Fin.snoc xs maj) := by
    intro xs
    rw [Expr.apps_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsnoc] at hl' ⊢
  rw [hsnoc]
  have hcong := apps_congr_defeq' (f := H)
    (as₁ := Fin.snoc (fun i => (idx' i).rename (ρ.liftN ((args.map (·.1)).reverse).length)) maj)
    (as₂ := Fin.snoc (fun i : Fin (ι.nindices t) => idxR[i.val]'(by omega)) maj) (fun i {T} hT => by
      cases i using Fin.lastCases with
      | last => simpa using hT
      | cast i =>
        simp only [Fin.snoc_castSucc] at hT ⊢
        obtain ⟨T₀, h₀⟩ := hidxEq i
        exact defeq_at_every_type L.hE hok₂ h₀.symm hT) hl'
  exact TypeEq.ofDefEq hcong.symm

#print axioms ih_read_gen

end Layered.Check
