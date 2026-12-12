module

public import SessionTheory.Rows
public import Metalean.Checker.Value.CheckSound

/-!
# Inversions for readings and contexts

A reading that is a Π comes from a Π cell, with the binder's domain and body read from its two
children: every other reading ends in a variable, sort, application, binder of another kind, head
term or recursor. `CtxEquiv` is the entrywise conversion of Metalean's `CtxConv`, so it is
symmetric and transports conversions both ways.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

/-! ### Terms that are not Π -/

section NotPi

variable {ζ : Sigs} {ℓ : Nat}

theorem wk_eq_forallE {n : Nat} {e : Expr ζ ℓ n} {A : Expr ζ ℓ (n + 1)}
    {B : Expr ζ ℓ (n + 2)} (h : e.wk = .forallE A B) : ∃ A' B', e = .forallE A' B' := by
  cases e <;> simp [Expr.wk, Expr.wkFrom, Expr.rename] at h ⊢

theorem wkClosed_eq_forallE {e : Expr ζ ℓ 0} :
    ∀ {n : Nat} {A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)},
      e.wkClosed (n := n) = .forallE A B → ∃ A' B', e = .forallE A' B'
  | 0, _, _, h => ⟨_, _, h⟩
  | n + 1, A, B, h => by
    change (e.wkClosed (n := n)).wk = .forallE A B at h
    obtain ⟨A', B', h'⟩ := wk_eq_forallE h
    exact wkClosed_eq_forallE h'

theorem lam_eq_forallE {a b : Nat} (Δ : Ctx ζ ℓ a b) :
    ∀ (e : Expr ζ ℓ b) {A : Expr ζ ℓ a} {B : Expr ζ ℓ (a + 1)},
      Ctx.lam e Δ = .forallE A B → ∃ A' B', e = .forallE A' B' := by
  induction Δ with
  | nil => intro e A B h; exact ⟨A, B, h⟩
  | snoc Δ t ih =>
    intro e A B h
    obtain ⟨_, _, h'⟩ := ih (.lam t e) h
    cases h'

theorem term_eq_forallE (Hs : HeadSpec ζ ℓ) {A : Expr ζ ℓ 0} {B : Expr ζ ℓ 1}
    (h : Hs.term = .forallE A B) : ∃ A' B', Hs.body = .forallE A' B' :=
  lam_eq_forallE Hs.tele Hs.body h

theorem quotHeadSpec_term_ne_forallE {E : Env ζ} {η : Head ζ .quot} {kq : KQuotKind}
    {us : List (Level ℓ)} {Hs : HeadSpec ζ ℓ} (h : quotHeadSpec E η kq us = some Hs)
    {A : Expr ζ ℓ 0} {B : Expr ζ ℓ 1} : Hs.term ≠ .forallE A B := by
  intro ht
  obtain ⟨_, _, hb⟩ := term_eq_forallE Hs ht
  cases kq <;> rcases us with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp only [quotHeadSpec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases hb

/-- A head term is not a Π. -/
theorem denoteCoord_ne_forallE {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre}
    {rc : RoleCoord (ζ := ζ)} {us : List (Level ℓ)} {t : Expr ζ ℓ 0}
    (h : denoteCoord E B rc us = some t) {A : Expr ζ ℓ 0} {B' : Expr ζ ℓ 1} :
    t ≠ .forallE A B' := by
  rintro rfl
  cases rc with
  | const kind nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    cases h
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨ls, -, h⟩ := h
    obtain ⟨_, _, hb⟩ := term_eq_forallE _ h
    cases hb
  | ctor η s c =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, -, ls, -, h⟩ := h
    obtain ⟨_, _, hb⟩ := term_eq_forallE _ h
    cases hb
  | recr η s =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, -, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨ls, -, h⟩ := h
      obtain ⟨_, _, hb⟩ := term_eq_forallE _ h
      cases hb
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨ls, -, h⟩ := h
        obtain ⟨_, _, hb⟩ := term_eq_forallE _ h
        cases hb
      · cases h
  | quotTy η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨Hs, hH, h⟩ := h
    exact quotHeadSpec_term_ne_forallE hH h
  | quotMk η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨Hs, hH, h⟩ := h
    exact quotHeadSpec_term_ne_forallE hH h
  | quotLift η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨Hs, hH, h⟩ := h
    exact quotHeadSpec_term_ne_forallE hH h
  | quotInd η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨Hs, hH, h⟩ := h
    exact quotHeadSpec_term_ne_forallE hH h

theorem litN_ne_forallE {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre}
    {k : Nat} {t : Expr ζ ℓ 0} (h : litN E B k = some t) {A : Expr ζ ℓ 0} {B' : Expr ζ ℓ 1} :
    t ≠ .forallE A B' := by
  cases k with
  | zero =>
    simp only [litN, litC, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact denoteCoord_ne_forallE h
  | succ k =>
    simp only [litN, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    nofun

theorem litS_ne_forallE {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre}
    {s : String} {t : Expr ζ ℓ 0} (h : litS E B s = some t) {A : Expr ζ ℓ 0} {B' : Expr ζ ℓ 1} :
    t ≠ .forallE A B' := by
  simp only [litS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  nofun

end NotPi

/-- A reading that is a Π is read from a Π cell, its domain and body from the cell's children. -/
theorem reads_forallE_inv {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {nodes : Nat → Option (NodeView H)}
    {levels : Nat → Option (LevelView H)} {ps : List H} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele ζ ps.length n m} {φ : H → Option (Var n)} {e : H}
    {A : Expr ζ ps.length n} {Bd : Expr ζ ps.length (n + 1)}
    (h : ExprDenotes index E K B nodes levels ps hnd Ξ φ e (.forallE A Bd)) :
    ∃ t b, nodes (index e) = some (.pi t b) ∧
      ExprDenotes index E K B nodes levels ps hnd Ξ φ t A ∧
      ExprDenotes index E K B nodes levels ps hnd (Ξ.snocVar A) (liftFree φ) b Bd := by
  generalize hX : Expr.forallE A Bd = X at h
  cases h with
  | pi hc ht hb => cases hX; exact ⟨_, _, hc, ht, hb⟩
  | const _ _ _ _ hdt =>
    obtain ⟨_, _, h⟩ := wkClosed_eq_forallE hX.symm
    exact (denoteCoord_ne_forallE hdt h).elim
  | natLit _ hl =>
    obtain ⟨_, _, h⟩ := wkClosed_eq_forallE hX.symm
    exact (litN_ne_forallE hl h).elim
  | strLit _ hl =>
    obtain ⟨_, _, h⟩ := wkClosed_eq_forallE hX.symm
    exact (litS_ne_forallE hl h).elim
  | proj => simp [canonicalProjTerm, derivedProjTerm] at hX
  | _ => cases hX

/-! ### Context conversion -/

section CtxEquiv

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

theorem CtxEquiv.toConv {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) : CtxConv E Γ₁ Γ₂ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih ht

theorem CtxEquiv.toRight {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    {e₁ e₂ t : Expr ζ ℓ n} (hd : E[Γ₁] ⊢ e₁ ≡ e₂ : t) : E[Γ₂] ⊢ e₁ ≡ e₂ : t :=
  h.toConv.toRight hd

theorem CtxEquiv.toLeft {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    {e₁ e₂ t : Expr ζ ℓ n} (hd : E[Γ₂] ⊢ e₁ ≡ e₂ : t) : E[Γ₁] ⊢ e₁ ≡ e₂ : t :=
  h.toConv.toLeft hd

theorem CtxEquiv.typeEq_toRight {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    {t₁ t₂ : Expr ζ ℓ n} (ht : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction ht using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (h.toRight d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The converse direction of a context equivalence. -/
theorem CtxEquiv.symm {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) : CtxEquiv E Γ₂ Γ₁ := by
  induction h with
  | nil => exact .nil
  | snoc hprev ht ih => exact .snoc ih (hprev.typeEq_toRight ht).symm

end CtxEquiv

end Leap.SessionTheory
