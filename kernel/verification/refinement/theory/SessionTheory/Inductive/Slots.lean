module

public import Metalean

@[expose] public section

/-!
# Saturated New-Head Nodes as Variables of a Predecessor Context

At a stage rule set the new inductive head has formation rules only. A judgment of the extension
`E₀.snoc (.inductive I)` is read in the predecessor `E₀` by sending each saturated node at the new head
to a term of a slot context applied to the node's arguments, in the binder order of the head's
specification: a family node to its family slot applied to the parameters and indices, a constructor
node to its constructor slot applied to the parameters, ordinary fields and recursive fields, a
recursor node to its recursor slot applied to the recursor binders. Older heads are read as
themselves. The reading instantiates universe levels on the way, so that it commutes with level
instantiation.
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ₀ : Sigs} {ι : IndSig}

/-- The role of a saturated node at the new head, at its universe assignment. -/
inductive Slot (ι : IndSig) (ℓ : Nat) where
  | fam (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
  | ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
  | recr (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)

/-- Read an expression of the extension in the predecessor behind a slot context of length `N`,
instantiating its levels by `lv`: the slot term of a new-head node is applied to the node's arguments. -/
def slotInterp {ℓ' ℓ N : Nat} (lv : Param ℓ' → Level ℓ) (sl : Slot ι ℓ → Expr ζ₀ ℓ N) :
    {n : Nat} → Expr (ζ₀.snoc (.inductive ι)) ℓ' n → Expr ζ₀ ℓ (N + n)
  | _, .var v => .var (Fin.natAdd N v)
  | _, .sort u => .sort u{lv}
  | _, .const (.there η) us => .const η us{lv}
  | n, .ind .here s us ps is =>
      ((sl (.fam s us{lv})).wkN n).apps
        (Fin.append (fun p => slotInterp lv sl (ps p)) fun i => slotInterp lv sl (is i))
  | _, .ind (.there η) s us ps is =>
      .ind η s us{lv} (fun p => slotInterp lv sl (ps p)) fun i => slotInterp lv sl (is i)
  | n, .ctor .here s c us ps fds recFds =>
      ((sl (.ctor s c us{lv})).wkN n).apps
        (Fin.append (fun p => slotInterp lv sl (ps p))
          (Fin.append (fun f => slotInterp lv sl (fds f)) fun r => slotInterp lv sl (recFds r)))
  | _, .ctor (.there η) s c us ps fds recFds =>
      .ctor η s c us{lv} (fun p => slotInterp lv sl (ps p))
        (fun f => slotInterp lv sl (fds f)) fun r => slotInterp lv sl (recFds r)
  | n, .recr .here s us l ps ms mins is maj =>
      ((sl (.recr s us{lv} l{lv})).wkN n).apps
        (Inductive.recrSubst (fun p => slotInterp lv sl (ps p)) (fun t => slotInterp lv sl (ms t))
          (fun t c => slotInterp lv sl (mins t c)) (fun i => slotInterp lv sl (is i))
          (slotInterp lv sl maj))
  | _, .recr (.there η) s us l ps ms mins is maj =>
      .recr η s us{lv} l{lv} (fun p => slotInterp lv sl (ps p)) (fun t => slotInterp lv sl (ms t))
        (fun t c => slotInterp lv sl (mins t c)) (fun i => slotInterp lv sl (is i))
        (slotInterp lv sl maj)
  | _, .quot (.there η) l α r => .quot η l{lv} (slotInterp lv sl α) (slotInterp lv sl r)
  | _, .quotMk (.there η) l α r a =>
      .quotMk η l{lv} (slotInterp lv sl α) (slotInterp lv sl r) (slotInterp lv sl a)
  | _, .quotLift (.there η) l₁ l₂ α r β f h a =>
      .quotLift η l₁{lv} l₂{lv} (slotInterp lv sl α) (slotInterp lv sl r) (slotInterp lv sl β)
        (slotInterp lv sl f) (slotInterp lv sl h) (slotInterp lv sl a)
  | _, .quotInd (.there η) l α r β f a =>
      .quotInd η l{lv} (slotInterp lv sl α) (slotInterp lv sl r) (slotInterp lv sl β)
        (slotInterp lv sl f) (slotInterp lv sl a)
  | _, .app f a => .app (slotInterp lv sl f) (slotInterp lv sl a)
  | _, .lam t b => .lam (slotInterp lv sl t) (slotInterp lv sl b)
  | _, .forallE t b => .forallE (slotInterp lv sl t) (slotInterp lv sl b)
  | _, .letE t v b => .letE (slotInterp lv sl t) (slotInterp lv sl v) (slotInterp lv sl b)

section Commute

variable {ℓ' ℓ N : Nat} (lv : Param ℓ' → Level ℓ) (sl : Slot ι ℓ → Expr ζ₀ ℓ N)

/-- A renaming of the extension's variables, behind the slot context. -/
def slotRen (N : Nat) {m n : Nat} (ρ : Ren m n) : Ren (N + m) (N + n) := fun v =>
  if h : v.val < N then ⟨v.val, by omega⟩ else ⟨N + (ρ ⟨v.val - N, by omega⟩).val, by omega⟩

theorem slotRen_natAdd {m n : Nat} (ρ : Ren m n) (v : Var m) :
    slotRen N ρ (Fin.natAdd N v) = Fin.natAdd N (ρ v) := by
  apply Fin.ext
  simp [slotRen]

theorem slotRen_lift {m n : Nat} (ρ : Ren m n) : slotRen N ρ.lift = (slotRen N ρ).lift := by
  funext v
  apply Fin.ext
  simp only [slotRen, Ren.lift]
  by_cases h₁ : v.val < N
  · simp [h₁, show v.val < N + m by omega]
  · by_cases h₂ : v.val < N + m
    · simp [h₁, h₂, show v.val - N < m by omega]
    · simp [h₁, h₂, show ¬ v.val - N < m by omega]

theorem wkN_rename_slotRen (e : Expr ζ₀ ℓ N) {m n : Nat} (ρ : Ren m n) :
    (e.wkN m).rename (slotRen N ρ) = e.wkN n := by
  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
  congr 1
  funext v
  apply Fin.ext
  simp [slotRen, Ren.comp, Ren.wkN]

theorem rename_apps {m n k : Nat} (ρ : Ren m n) (f : Expr ζ₀ ℓ m) (args : Fin k → Expr ζ₀ ℓ m) :
    (f.apps args).rename ρ = (f.rename ρ).apps fun i => (args i).rename ρ := by
  rw [← Expr.subst_vars, Expr.subst_apps]
  simp only [Expr.subst_vars]

theorem slotInterp_rename {m n : Nat} (ρ : Ren m n) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' m) :
    slotInterp lv sl (e.rename ρ) = (slotInterp lv sl e).rename (slotRen N ρ) := by
  induction e generalizing n with
  | var v => simp [slotInterp, slotRen_natAdd]
  | sort u => simp [slotInterp]
  | const η us =>
    cases η with
    | there η => simp [slotInterp]
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [Expr.rename, slotInterp, rename_apps, wkN_rename_slotRen, ihps, ihis]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [slotInterp, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [Expr.rename, slotInterp, rename_apps, wkN_rename_slotRen, ihps, ihf, ihr]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j <;> simp
    | there η => simp [slotInterp, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [Expr.rename, slotInterp, rename_apps, wkN_rename_slotRen, ihps, ihms, ihmins, ihis, ihmaj]
      congr 1
      have h := Inductive.recrSubst_comp (ps₁ := fun p => slotInterp lv sl (ps p))
        (ms₁ := fun t => slotInterp lv sl (ms t)) (mins₁ := fun t c => slotInterp lv sl (mins t c))
        (is₁ := fun i => slotInterp lv sl (is i)) (maj₁ := slotInterp lv sl maj)
        (fun v => Expr.var (slotRen N ρ v))
      simp only [Expr.subst_vars] at h
      refine h.symm.trans ?_
      funext i
      simp [Subst.comp]
    | there η => simp [slotInterp, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr]
  | quotMk η l α r a ihα ihr iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [slotInterp, ihf, iha]
  | lam t b iht ihb => simp [slotInterp, iht, ihb, slotRen_lift]
  | forallE t b iht ihb => simp [slotInterp, iht, ihb, slotRen_lift]
  | letE t v b iht ihv ihb => simp [slotInterp, iht, ihv, ihb, slotRen_lift]

theorem slotRen_wkFrom {n : Nat} (cut : Nat) :
    slotRen N (Ren.wkFrom (n := n) cut) = Ren.wkFrom (N + cut) := by
  funext v
  apply Fin.ext
  simp only [slotRen, Ren.wkFrom]
  by_cases h₁ : v.val < N
  · simp [h₁, show v.val < N + cut by omega]
  · by_cases h₂ : v.val < N + cut
    · simp [h₁, h₂, show v.val - N < cut by omega]; omega
    · simp [h₁, h₂, show ¬ v.val - N < cut by omega]; omega

theorem slotInterp_wkFrom {n : Nat} (cut : Nat) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n) :
    slotInterp lv sl (e.wkFrom cut) = (slotInterp lv sl e).wkFrom (N + cut) := by
  rw [Expr.wkFrom, slotInterp_rename, slotRen_wkFrom]
  rfl

theorem slotInterp_wk {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n) :
    slotInterp lv sl e.wk = (slotInterp lv sl e).wk := by
  rw [Expr.wk, slotInterp_wkFrom]
  rfl

/-- A substitution of the extension's variables, read behind the slot context. -/
def slotSubst {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) : Subst ζ₀ ℓ (N + m) (N + n) :=
  fun v => if h : v.val < N then .var ⟨v.val, by omega⟩ else slotInterp lv sl (σ ⟨v.val - N, by omega⟩)

theorem slotSubst_natAdd {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) (v : Var m) :
    slotSubst lv sl σ (Fin.natAdd N v) = slotInterp lv sl (σ v) := by
  simp [slotSubst]

theorem slotSubst_lift {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) :
    slotSubst lv sl σ.lift = (slotSubst lv sl σ).lift := by
  funext v
  simp only [slotSubst, Subst.lift]
  by_cases h₁ : v.val < N
  · simp [h₁, show v.val < N + m by omega, Expr.wk, Expr.wkFrom, Ren.wkFrom, show v.val < N + n by omega]
  · by_cases h₂ : v.val < N + m
    · simp only [h₁, h₂, show v.val - N < m by omega, dite_true, dite_false, slotInterp_wk]
    · simp only [h₁, h₂, show ¬ v.val - N < m by omega, dite_false, slotInterp]
      congr 1

theorem wkN_subst_slotSubst (e : Expr ζ₀ ℓ N) {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) :
    (e.wkN m).subst (slotSubst lv sl σ) = e.wkN n := by
  rw [Expr.wkN_eq_rename, Expr.rename_subst, Expr.wkN_eq_rename, ← Expr.subst_vars]
  congr 1
  funext v
  simp [Subst.precomp, slotSubst, Ren.wkN]
  rfl

theorem slotInterp_subst {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n)
    (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' m) :
    slotInterp lv sl (e.subst σ) = (slotInterp lv sl e).subst (slotSubst lv sl σ) := by
  induction e generalizing n with
  | var v => simp [slotInterp, slotSubst_natAdd]
  | sort u => simp [slotInterp]
  | const η us =>
    cases η with
    | there η => simp [slotInterp]
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [Expr.subst, slotInterp, Expr.subst_apps, wkN_subst_slotSubst, ihps, ihis]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [slotInterp, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [Expr.subst, slotInterp, Expr.subst_apps, wkN_subst_slotSubst, ihps, ihf, ihr]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j <;> simp
    | there η => simp [slotInterp, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [Expr.subst, slotInterp, Expr.subst_apps, wkN_subst_slotSubst, ihps, ihms, ihmins, ihis,
        ihmaj]
      congr 1
      have h := Inductive.recrSubst_comp (ps₁ := fun p => slotInterp lv sl (ps p))
        (ms₁ := fun t => slotInterp lv sl (ms t)) (mins₁ := fun t c => slotInterp lv sl (mins t c))
        (is₁ := fun i => slotInterp lv sl (is i)) (maj₁ := slotInterp lv sl maj) (slotSubst lv sl σ)
      refine h.symm.trans ?_
      funext i
      simp [Subst.comp]
    | there η => simp [slotInterp, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr]
  | quotMk η l α r a ihα ihr iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [slotInterp, ihf, iha]
  | lam t b iht ihb => simp [slotInterp, iht, ihb, slotSubst_lift]
  | forallE t b iht ihb => simp [slotInterp, iht, ihb, slotSubst_lift]
  | letE t v b iht ihv ihb => simp [slotInterp, iht, ihv, ihb, slotSubst_lift]

@[simp] theorem fun_instL_instL {ℓ'' k : Nat} (lv' : Param ℓ'' → Level ℓ') (us : Fin k → Level ℓ'') :
    us{lv'}{lv} = us{fun p => (lv' p){lv}} :=
  funext fun i => Level.inst_inst lv' lv (us i)

theorem slotInterp_instL {ℓ'' : Nat} (lv' : Param ℓ'' → Level ℓ') {n : Nat}
    (e : Expr (ζ₀.snoc (.inductive ι)) ℓ'' n) :
    slotInterp lv sl (e{lv'}) = slotInterp (fun p => (lv' p){lv}) sl e := by
  induction e with
  | var v => rfl
  | sort u => simp [slotInterp]
  | const η us =>
    cases η with
    | there η => simp [slotInterp]
  | ind η s us ps is ihps ihis =>
    cases η with
    | here => simp [slotInterp, ihps, ihis]
    | there η => simp [slotInterp, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here => simp [slotInterp, ihps, ihf, ihr]
    | there η => simp [slotInterp, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here => simp [slotInterp, ihps, ihms, ihmins, ihis, ihmaj]
    | there η => simp [slotInterp, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr]
  | quotMk η l α r a ihα ihr iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    cases η with
    | there η => simp [slotInterp, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [slotInterp, ihf, iha]
  | lam t b iht ihb => simp [slotInterp, iht, ihb]
  | forallE t b iht ihb => simp [slotInterp, iht, ihb]
  | letE t v b iht ihv ihb => simp [slotInterp, iht, ihv, ihb]

theorem natAddRen_lift {n : Nat} :
    Ren.lift (fun v : Var n => Fin.natAdd N v) = fun v : Var (n + 1) => Fin.natAdd N v := by
  funext v
  apply Fin.ext
  simp only [Ren.lift]
  split <;> simp; omega

/-- An older expression is read as itself, behind the slot context, at the instantiated levels. -/
theorem slotInterp_map {n : Nat} (e : Expr ζ₀ ℓ' n) :
    slotInterp lv sl (e.map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))) =
      (e{lv}).rename (fun v => Fin.natAdd N v) := by
  induction e with
  | var v => rfl
  | sort u => simp [slotInterp]
  | const η us => simp [slotInterp, Head.map]
  | ind η s us ps is ihps ihis => simp [slotInterp, Head.map, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr => simp [slotInterp, Head.map, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    simp [slotInterp, Head.map, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr => simp [slotInterp, Head.map, ihα, ihr]
  | quotMk η l α r a ihα ihr iha => simp [slotInterp, Head.map, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    simp [slotInterp, Head.map, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha => simp [slotInterp, Head.map, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [slotInterp, ihf, iha]
  | lam t b iht ihb => simp [slotInterp, iht, ihb, natAddRen_lift]
  | forallE t b iht ihb => simp [slotInterp, iht, ihb, natAddRen_lift]
  | letE t v b iht ihv ihb => simp [slotInterp, iht, ihv, ihb, natAddRen_lift]

/-- A telescope of the extension, read behind the slot context. -/
def slotInterpCtx : {a b : Nat} → Ctx (ζ₀.snoc (.inductive ι)) ℓ' a b → Ctx ζ₀ ℓ (N + a) (N + b)
  | _, _, .nil => .nil
  | _, _, .snoc Γ t => .snoc (slotInterpCtx Γ) (slotInterp lv sl t)

theorem slotInterp_pi {a b : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ' a b)
    (B : Expr (ζ₀.snoc (.inductive ι)) ℓ' b) :
    slotInterp lv sl (Δ.pi B) = (slotInterpCtx lv sl Δ).pi (slotInterp lv sl B) := by
  induction Δ with
  | nil => simp [slotInterpCtx]
  | snoc Δ t ih => exact (ih _).trans rfl

theorem slotInterp_lam {a b : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ' a b)
    (B : Expr (ζ₀.snoc (.inductive ι)) ℓ' b) :
    slotInterp lv sl (Δ.lam B) = (slotInterpCtx lv sl Δ).lam (slotInterp lv sl B) := by
  induction Δ with
  | nil => simp [slotInterpCtx]
  | snoc Δ t ih => exact (ih _).trans rfl

theorem slotInterpCtx_get {M : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ' 0 M)
    (v : Var M) :
    (Ω ++ slotInterpCtx lv sl Γ).get (Fin.natAdd N v) = slotInterp lv sl (Γ.get v) := by
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ t ih =>
    rename_i m
    change Ctx.get (Fin.natAdd N v) ((Ω ++ slotInterpCtx lv sl Γ).snoc (slotInterp lv sl t)) = _
    simp only [Ctx.get]
    by_cases h : v.val = m
    · simp [h, slotInterp_wk]
    · simp only [Fin.val_natAdd, show ¬ N + v.val = N + m by omega, dite_false, h, slotInterp_wk]
      congr 1
      exact ih (v.castLT (by omega))

end Commute

end Leap.SessionTheory
