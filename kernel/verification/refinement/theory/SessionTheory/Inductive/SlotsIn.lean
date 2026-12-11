module

public import SessionTheory.Inductive.SlotTypes

@[expose] public section

/-!
# Slots Occurring in an Expression

`Expr.SlotsIn P e` says that the role of every node of `e` at the new head satisfies `P`. It is kept by
renaming, substitution by terms with the same property, and level instantiation (up to instantiating the
roles), and holds for every expression mapped from the predecessor. Every expression has a finite set of
occurring roles (`SlotsIn.finite`), and two slot assignments agreeing up to a renaming of the slot
context on the occurring roles read an expression alike (`slotInterp_agree_on`).
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ₀ : Sigs} {ι : IndSig}

/-- The role at universe instance `lv`. -/
def Slot.instL {ℓ' ℓ : Nat} (lv : Param ℓ' → Level ℓ) : Slot ι ℓ' → Slot ι ℓ
  | .fam s us => .fam s us{lv}
  | .ctor s c us => .ctor s c us{lv}
  | .recr s us l => .recr s us{lv} l{lv}

@[simp] theorem Slot.instL_param {ℓ : Nat} (x : Slot ι ℓ) : x.instL Level.param = x := by
  have hls : ∀ {k : Nat} (ls : Fin k → Level ℓ), ls{(Level.param : Param ℓ → Level ℓ)} = ls :=
    fun ls => funext fun i => Level.inst_id (ls i)
  cases x <;> simp [Slot.instL, hls]

/-- The rank of a role: families, then constructors, then recursors. -/
def Slot.rank {ℓ : Nat} : Slot ι ℓ → Nat
  | .fam .. => 0
  | .ctor .. => 1
  | .recr .. => 2

@[simp] theorem Slot.rank_instL {ℓ' ℓ : Nat} (lv : Param ℓ' → Level ℓ) (x : Slot ι ℓ') :
    (x.instL lv).rank = x.rank := by
  cases x <;> rfl

end Leap.SessionTheory

namespace Metalean

open Leap.SessionTheory

variable {ζ₀ : Sigs} {ι : IndSig}

/-- Every node of the expression at the new head has a role satisfying `P`. -/
def Expr.SlotsIn {ℓ : Nat} (P : Slot ι ℓ → Prop) : {n : Nat} → Expr (ζ₀.snoc (.inductive ι)) ℓ n → Prop
  | _, .var _ => True
  | _, .sort _ => True
  | _, .const _ _ => True
  | _, .ind .here s us ps is => P (.fam s us) ∧ (∀ i, SlotsIn P (ps i)) ∧ (∀ i, SlotsIn P (is i))
  | _, .ind (.there _) _ _ ps is => (∀ i, SlotsIn P (ps i)) ∧ (∀ i, SlotsIn P (is i))
  | _, .ctor .here s c us ps fds recFds =>
      P (.ctor s c us) ∧ (∀ i, SlotsIn P (ps i)) ∧ (∀ i, SlotsIn P (fds i)) ∧ (∀ i, SlotsIn P (recFds i))
  | _, .ctor (.there _) _ _ _ ps fds recFds =>
      (∀ i, SlotsIn P (ps i)) ∧ (∀ i, SlotsIn P (fds i)) ∧ (∀ i, SlotsIn P (recFds i))
  | _, .recr .here s us l ps ms mins is maj =>
      P (.recr s us l) ∧ (∀ i, SlotsIn P (ps i)) ∧ (∀ t, SlotsIn P (ms t)) ∧
        (∀ t c, SlotsIn P (mins t c)) ∧ (∀ i, SlotsIn P (is i)) ∧ SlotsIn P maj
  | _, .recr (.there _) _ _ _ ps ms mins is maj =>
      (∀ i, SlotsIn P (ps i)) ∧ (∀ t, SlotsIn P (ms t)) ∧
        (∀ t c, SlotsIn P (mins t c)) ∧ (∀ i, SlotsIn P (is i)) ∧ SlotsIn P maj
  | _, .quot _ _ α r => SlotsIn P α ∧ SlotsIn P r
  | _, .quotMk _ _ α r a => SlotsIn P α ∧ SlotsIn P r ∧ SlotsIn P a
  | _, .quotLift _ _ _ α r β f h a =>
      SlotsIn P α ∧ SlotsIn P r ∧ SlotsIn P β ∧ SlotsIn P f ∧ SlotsIn P h ∧ SlotsIn P a
  | _, .quotInd _ _ α r β f a =>
      SlotsIn P α ∧ SlotsIn P r ∧ SlotsIn P β ∧ SlotsIn P f ∧ SlotsIn P a
  | _, .app e₁ e₂ => SlotsIn P e₁ ∧ SlotsIn P e₂
  | _, .lam t b => SlotsIn P t ∧ SlotsIn P b
  | _, .forallE t b => SlotsIn P t ∧ SlotsIn P b
  | _, .letE t v b => SlotsIn P t ∧ SlotsIn P v ∧ SlotsIn P b

namespace Expr.SlotsIn

variable {ℓ : Nat} {P Q : Slot ι ℓ → Prop}

theorem mono (hPQ : ∀ x, P x → Q x) {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : e.SlotsIn P) : e.SlotsIn Q := by
  induction e with
  | var | sort | const => trivial
  | ind η _ _ _ _ ihps ihis =>
    cases η with
    | here => exact ⟨hPQ _ h.1, fun i => ihps i (h.2.1 i), fun i => ihis i (h.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i (h.1 i), fun i => ihis i (h.2 i)⟩
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact ⟨hPQ _ h.1, fun i => ihps i (h.2.1 i), fun i => ihf i (h.2.2.1 i), fun i => ihr i (h.2.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i (h.1 i), fun i => ihf i (h.2.1 i), fun i => ihr i (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      exact ⟨hPQ _ h.1, fun i => ihps i (h.2.1 i), fun t => ihms t (h.2.2.1 t),
        fun t c => ihmins t c (h.2.2.2.1 t c), fun i => ihis i (h.2.2.2.2.1 i), ihmaj h.2.2.2.2.2⟩
    | there _ =>
      exact ⟨fun i => ihps i (h.1 i), fun t => ihms t (h.2.1 t),
        fun t c => ihmins t c (h.2.2.1 t c), fun i => ihis i (h.2.2.2.1 i), ihmaj h.2.2.2.2⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα h.1, ihr h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα h.1, ihr h.2.1, iha h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩

theorem and {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (hP : e.SlotsIn P) (hQ : e.SlotsIn Q) :
    e.SlotsIn fun x => P x ∧ Q x := by
  induction e with
  | var | sort | const => trivial
  | ind η _ _ _ _ ihps ihis =>
    cases η with
    | here => exact ⟨⟨hP.1, hQ.1⟩, fun i => ihps i (hP.2.1 i) (hQ.2.1 i), fun i => ihis i (hP.2.2 i) (hQ.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i (hP.1 i) (hQ.1 i), fun i => ihis i (hP.2 i) (hQ.2 i)⟩
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here =>
      exact ⟨⟨hP.1, hQ.1⟩, fun i => ihps i (hP.2.1 i) (hQ.2.1 i), fun i => ihf i (hP.2.2.1 i) (hQ.2.2.1 i),
        fun i => ihr i (hP.2.2.2 i) (hQ.2.2.2 i)⟩
    | there _ =>
      exact ⟨fun i => ihps i (hP.1 i) (hQ.1 i), fun i => ihf i (hP.2.1 i) (hQ.2.1 i),
        fun i => ihr i (hP.2.2 i) (hQ.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      exact ⟨⟨hP.1, hQ.1⟩, fun i => ihps i (hP.2.1 i) (hQ.2.1 i), fun t => ihms t (hP.2.2.1 t) (hQ.2.2.1 t),
        fun t c => ihmins t c (hP.2.2.2.1 t c) (hQ.2.2.2.1 t c), fun i => ihis i (hP.2.2.2.2.1 i) (hQ.2.2.2.2.1 i),
        ihmaj hP.2.2.2.2.2 hQ.2.2.2.2.2⟩
    | there _ =>
      exact ⟨fun i => ihps i (hP.1 i) (hQ.1 i), fun t => ihms t (hP.2.1 t) (hQ.2.1 t),
        fun t c => ihmins t c (hP.2.2.1 t c) (hQ.2.2.1 t c), fun i => ihis i (hP.2.2.2.1 i) (hQ.2.2.2.1 i),
        ihmaj hP.2.2.2.2 hQ.2.2.2.2⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα hP.1 hQ.1, ihr hP.2 hQ.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα hP.1 hQ.1, ihr hP.2.1 hQ.2.1, iha hP.2.2 hQ.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα hP.1 hQ.1, ihr hP.2.1 hQ.2.1, ihβ hP.2.2.1 hQ.2.2.1, ihf hP.2.2.2.1 hQ.2.2.2.1,
      ihh hP.2.2.2.2.1 hQ.2.2.2.2.1, iha hP.2.2.2.2.2 hQ.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα hP.1 hQ.1, ihr hP.2.1 hQ.2.1, ihβ hP.2.2.1 hQ.2.2.1, ihf hP.2.2.2.1 hQ.2.2.2.1,
      iha hP.2.2.2.2 hQ.2.2.2.2⟩
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁ hP.1 hQ.1, ih₂ hP.2 hQ.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ hP.1 hQ.1, ih₂ hP.2.1 hQ.2.1, ih₃ hP.2.2 hQ.2.2⟩

theorem rename {m n : Nat} (ρ : Ren m n) {e : Expr (ζ₀.snoc (.inductive ι)) ℓ m} (h : e.SlotsIn P) :
    (e.rename ρ).SlotsIn P := by
  induction e generalizing n with
  | var | sort | const => trivial
  | ind η _ _ _ _ ihps ihis =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i ρ (h.2.1 i), fun i => ihis i ρ (h.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i ρ (h.1 i), fun i => ihis i ρ (h.2 i)⟩
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i ρ (h.2.1 i), fun i => ihf i ρ (h.2.2.1 i), fun i => ihr i ρ (h.2.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i ρ (h.1 i), fun i => ihf i ρ (h.2.1 i), fun i => ihr i ρ (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      exact ⟨h.1, fun i => ihps i ρ (h.2.1 i), fun t => ihms t ρ (h.2.2.1 t),
        fun t c => ihmins t c ρ (h.2.2.2.1 t c), fun i => ihis i ρ (h.2.2.2.2.1 i), ihmaj ρ h.2.2.2.2.2⟩
    | there _ =>
      exact ⟨fun i => ihps i ρ (h.1 i), fun t => ihms t ρ (h.2.1 t),
        fun t c => ihmins t c ρ (h.2.2.1 t c), fun i => ihis i ρ (h.2.2.2.1 i), ihmaj ρ h.2.2.2.2⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα ρ h.1, ihr ρ h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα ρ h.1, ihr ρ h.2.1, iha ρ h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα ρ h.1, ihr ρ h.2.1, ihβ ρ h.2.2.1, ihf ρ h.2.2.2.1, ihh ρ h.2.2.2.2.1, iha ρ h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα ρ h.1, ihr ρ h.2.1, ihβ ρ h.2.2.1, ihf ρ h.2.2.2.1, iha ρ h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ ρ h.1, ih₂ ρ h.2⟩
  | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁ ρ h.1, ih₂ ρ.lift h.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ ρ h.1, ih₂ ρ h.2.1, ih₃ ρ.lift h.2.2⟩

theorem wk {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : e.SlotsIn P) : e.wk.SlotsIn P :=
  h.rename _

theorem wkN {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : e.SlotsIn P) (k : Nat) :
    (e.wkN k).SlotsIn P := by
  rw [Expr.wkN_eq_rename]; exact h.rename _

theorem wkClosed {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ 0} (h : e.SlotsIn P) :
    (e.wkClosed (n := n)).SlotsIn P := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.wk

theorem subst {m n : Nat} {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n} (hσ : ∀ v, (σ v).SlotsIn P)
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ m} (h : e.SlotsIn P) : (e.subst σ).SlotsIn P := by
  induction e generalizing n with
  | var v => exact hσ v
  | sort | const => trivial
  | ind η _ _ _ _ ihps ihis =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i hσ (h.2.1 i), fun i => ihis i hσ (h.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i hσ (h.1 i), fun i => ihis i hσ (h.2 i)⟩
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i hσ (h.2.1 i), fun i => ihf i hσ (h.2.2.1 i), fun i => ihr i hσ (h.2.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i hσ (h.1 i), fun i => ihf i hσ (h.2.1 i), fun i => ihr i hσ (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      exact ⟨h.1, fun i => ihps i hσ (h.2.1 i), fun t => ihms t hσ (h.2.2.1 t),
        fun t c => ihmins t c hσ (h.2.2.2.1 t c), fun i => ihis i hσ (h.2.2.2.2.1 i), ihmaj hσ h.2.2.2.2.2⟩
    | there _ =>
      exact ⟨fun i => ihps i hσ (h.1 i), fun t => ihms t hσ (h.2.1 t),
        fun t c => ihmins t c hσ (h.2.2.1 t c), fun i => ihis i hσ (h.2.2.2.1 i), ihmaj hσ h.2.2.2.2⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα hσ h.1, ihr hσ h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα hσ h.1, ihr hσ h.2.1, iha hσ h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα hσ h.1, ihr hσ h.2.1, ihβ hσ h.2.2.1, ihf hσ h.2.2.2.1, ihh hσ h.2.2.2.2.1, iha hσ h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα hσ h.1, ihr hσ h.2.1, ihβ hσ h.2.2.1, ihf hσ h.2.2.2.1, iha hσ h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ hσ h.1, ih₂ hσ h.2⟩
  | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ =>
    refine ⟨ih₁ hσ h.1, ih₂ (fun v => ?_) h.2⟩
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift]; trivial
    · simp only [Subst.lift_castSucc]; exact (hσ w).rename _
  | letE _ _ _ ih₁ ih₂ ih₃ =>
    refine ⟨ih₁ hσ h.1, ih₂ hσ h.2.1, ih₃ (fun v => ?_) h.2.2⟩
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift]; trivial
    · simp only [Subst.lift_castSucc]; exact (hσ w).rename _

/-- The roles of an expression occur in every substitution instance of it. -/
theorem of_subst {m n : Nat} {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ m} (h : (e.subst σ).SlotsIn P) : e.SlotsIn P := by
  induction e generalizing n with
  | var | sort | const => trivial
  | ind η _ _ _ _ ihps ihis =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i (h.2.1 i), fun i => ihis i (h.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i (h.1 i), fun i => ihis i (h.2 i)⟩
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i (h.2.1 i), fun i => ihf i (h.2.2.1 i), fun i => ihr i (h.2.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i (h.1 i), fun i => ihf i (h.2.1 i), fun i => ihr i (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      exact ⟨h.1, fun i => ihps i (h.2.1 i), fun t => ihms t (h.2.2.1 t),
        fun t c => ihmins t c (h.2.2.2.1 t c), fun i => ihis i (h.2.2.2.2.1 i), ihmaj h.2.2.2.2.2⟩
    | there _ =>
      exact ⟨fun i => ihps i (h.1 i), fun t => ihms t (h.2.1 t),
        fun t c => ihmins t c (h.2.2.1 t c), fun i => ihis i (h.2.2.2.1 i), ihmaj h.2.2.2.2⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα h.1, ihr h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα h.1, ihr h.2.1, iha h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩

theorem inst {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)} {a : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (he : e.SlotsIn P) (ha : a.SlotsIn P) : (e.inst a).SlotsIn P := by
  refine he.subst fun v => ?_
  refine Fin.lastCases ?_ (fun w => ?_) v
  · simpa [Subst.extend_last] using ha
  · simp only [Subst.extend_castSucc, Subst.id]; trivial

theorem apps {n k : Nat} {f : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {xs : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hf : f.SlotsIn P) (hxs : ∀ i, (xs i).SlotsIn P) : (f.apps xs).SlotsIn P := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Expr.apps_last]
    exact ⟨ih (fun i => hxs i.castSucc), hxs _⟩

theorem instL {ℓ' : Nat} (lv : Param ℓ' → Level ℓ) {P : Slot ι ℓ → Prop} {n : Nat}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n} (h : e.SlotsIn fun x => P (x.instL lv)) : (e{lv}).SlotsIn P := by
  induction e with
  | var | sort | const => trivial
  | ind η _ _ _ _ ihps ihis =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i (h.2.1 i), fun i => ihis i (h.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i (h.1 i), fun i => ihis i (h.2 i)⟩
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact ⟨h.1, fun i => ihps i (h.2.1 i), fun i => ihf i (h.2.2.1 i), fun i => ihr i (h.2.2.2 i)⟩
    | there _ => exact ⟨fun i => ihps i (h.1 i), fun i => ihf i (h.2.1 i), fun i => ihr i (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      exact ⟨h.1, fun i => ihps i (h.2.1 i), fun t => ihms t (h.2.2.1 t),
        fun t c => ihmins t c (h.2.2.2.1 t c), fun i => ihis i (h.2.2.2.2.1 i), ihmaj h.2.2.2.2.2⟩
    | there _ =>
      exact ⟨fun i => ihps i (h.1 i), fun t => ihms t (h.2.1 t),
        fun t c => ihmins t c (h.2.2.1 t c), fun i => ihis i (h.2.2.2.1 i), ihmaj h.2.2.2.2⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα h.1, ihr h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα h.1, ihr h.2.1, iha h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩

/-- An expression mapped from the predecessor has no node at the new head. -/
theorem of_step {n : Nat} (e : Expr ζ₀ ℓ n) : (e.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).SlotsIn P := by
  induction e with
  | var | sort | const => trivial
  | ind _ _ _ _ _ ihps ihis => exact ⟨ihps, ihis⟩
  | ctor _ _ _ _ _ _ _ ihps ihf ihr => exact ⟨ihps, ihf, ihr⟩
  | recr _ _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj => exact ⟨ihps, ihms, ihmins, ihis, ihmaj⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα, ihr⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα, ihr, iha⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha => exact ⟨ihα, ihr, ihβ, ihf, ihh, iha⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha => exact ⟨ihα, ihr, ihβ, ihf, iha⟩
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁, ih₂, ih₃⟩

/-- The roles occurring in an expression lie in a finite set. -/
theorem finite {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : e.SlotsIn P) :
    ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, P x) ∧ e.SlotsIn (· ∈ S) := by
  classical
  have fam : ∀ {α : Type} [Fintype α] {m : Nat} {xs : α → Expr (ζ₀.snoc (.inductive ι)) ℓ m},
      (∀ i, ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, P x) ∧ (xs i).SlotsIn (· ∈ S)) →
      ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, P x) ∧ ∀ i, (xs i).SlotsIn (· ∈ S) := by
    intro α _ m xs hxs
    choose S hS hxS using hxs
    refine ⟨Finset.univ.biUnion S, fun x hx => ?_, fun i => (hxS i).mono fun x hx => ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx; exact hS i x hi
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have fam2 : ∀ {α : Type} [Fintype α] {β : α → Type} [∀ a, Fintype (β a)] {m : Nat}
      {xs : (a : α) → β a → Expr (ζ₀.snoc (.inductive ι)) ℓ m},
      (∀ a b, ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, P x) ∧ (xs a b).SlotsIn (· ∈ S)) →
      ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, P x) ∧ ∀ a b, (xs a b).SlotsIn (· ∈ S) := by
    intro α _ β _ m xs hxs
    have h' := fun a => fam (xs := xs a) (hxs a)
    choose S hS hxS using h'
    refine ⟨Finset.univ.biUnion S, fun x hx => ?_, fun a b => (hxS a b).mono fun x hx => ?_⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hx; exact hS a x ha
    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩
  have up : ∀ {m : Nat} {e' : Expr (ζ₀.snoc (.inductive ι)) ℓ m} {S S' : Finset (Slot ι ℓ)},
      e'.SlotsIn (· ∈ S) → S ⊆ S' → e'.SlotsIn (· ∈ S') := fun h hSS' => h.mono fun _ hx => hSS' hx
  have upF : ∀ {α : Type} {m : Nat} {xs : α → Expr (ζ₀.snoc (.inductive ι)) ℓ m} {S S' : Finset (Slot ι ℓ)},
      (∀ i, (xs i).SlotsIn (· ∈ S)) → S ⊆ S' → ∀ i, (xs i).SlotsIn (· ∈ S') :=
    fun h hSS' i => (h i).mono fun _ hx => hSS' hx
  have u : ∀ {S S' : Finset (Slot ι ℓ)}, (∀ x ∈ S, P x) → (∀ x ∈ S', P x) → ∀ x ∈ S ∪ S', P x := by
    intro S S' h h' x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact h x hx
    · exact h' x hx
  have l : ∀ {S S' : Finset (Slot ι ℓ)}, S ⊆ S ∪ S' := by intro S S'; exact Finset.subset_union_left
  have r : ∀ {S S' : Finset (Slot ι ℓ)}, S' ⊆ S ∪ S' := by intro S S'; exact Finset.subset_union_right
  have ins : ∀ {x : Slot ι ℓ} {S : Finset (Slot ι ℓ)}, P x → (∀ y ∈ S, P y) → ∀ y ∈ insert x S, P y := by
    intro x S hx hS y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hS y hy
  induction e with
  | var | sort | const => exact ⟨∅, by simp, trivial⟩
  | ind η _ _ _ _ ihps ihis =>
    cases η with
    | here =>
      obtain ⟨S₁, h₁, hps⟩ := fam fun i => ihps i (h.2.1 i)
      obtain ⟨S₂, h₂, his⟩ := fam fun i => ihis i (h.2.2 i)
      exact ⟨insert _ (S₁ ∪ S₂), ins h.1 (u h₁ h₂), Finset.mem_insert_self _ _,
        upF hps (l.trans (Finset.subset_insert _ _)), upF his (r.trans (Finset.subset_insert _ _))⟩
    | there _ =>
      obtain ⟨S₁, h₁, hps⟩ := fam fun i => ihps i (h.1 i)
      obtain ⟨S₂, h₂, his⟩ := fam fun i => ihis i (h.2 i)
      exact ⟨S₁ ∪ S₂, u h₁ h₂, upF hps l, upF his r⟩
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here =>
      obtain ⟨S₁, h₁, hps⟩ := fam fun i => ihps i (h.2.1 i)
      obtain ⟨S₂, h₂, hf⟩ := fam fun i => ihf i (h.2.2.1 i)
      obtain ⟨S₃, h₃, hr⟩ := fam fun i => ihr i (h.2.2.2 i)
      exact ⟨insert _ (S₁ ∪ S₂ ∪ S₃), ins h.1 (u (u h₁ h₂) h₃), Finset.mem_insert_self _ _,
        upF hps ((l.trans l).trans (Finset.subset_insert _ _)),
        upF hf ((r.trans l).trans (Finset.subset_insert _ _)), upF hr (r.trans (Finset.subset_insert _ _))⟩
    | there _ =>
      obtain ⟨S₁, h₁, hps⟩ := fam fun i => ihps i (h.1 i)
      obtain ⟨S₂, h₂, hf⟩ := fam fun i => ihf i (h.2.1 i)
      obtain ⟨S₃, h₃, hr⟩ := fam fun i => ihr i (h.2.2 i)
      exact ⟨S₁ ∪ S₂ ∪ S₃, u (u h₁ h₂) h₃, upF hps (l.trans l), upF hf (r.trans l), upF hr r⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      obtain ⟨S₁, h₁, hps⟩ := fam fun i => ihps i (h.2.1 i)
      obtain ⟨S₂, h₂, hms⟩ := fam fun t => ihms t (h.2.2.1 t)
      obtain ⟨S₃, h₃, hmins⟩ := fam2 fun t c => ihmins t c (h.2.2.2.1 t c)
      obtain ⟨S₄, h₄, his⟩ := fam fun i => ihis i (h.2.2.2.2.1 i)
      obtain ⟨S₅, h₅, hmaj⟩ := ihmaj h.2.2.2.2.2
      refine ⟨insert _ (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅), ins h.1 (u (u (u (u h₁ h₂) h₃) h₄) h₅),
        Finset.mem_insert_self _ _, upF hps (((((l).trans l).trans l).trans l).trans (Finset.subset_insert _ _)), upF hms (((((r).trans l).trans l).trans l).trans (Finset.subset_insert _ _)),
        fun t => upF (hmins t) ((((r).trans l).trans l).trans (Finset.subset_insert _ _)), upF his (((r).trans l).trans (Finset.subset_insert _ _)), up hmaj ((r).trans (Finset.subset_insert _ _))⟩
    | there _ =>
      obtain ⟨S₁, h₁, hps⟩ := fam fun i => ihps i (h.1 i)
      obtain ⟨S₂, h₂, hms⟩ := fam fun t => ihms t (h.2.1 t)
      obtain ⟨S₃, h₃, hmins⟩ := fam2 fun t c => ihmins t c (h.2.2.1 t c)
      obtain ⟨S₄, h₄, his⟩ := fam fun i => ihis i (h.2.2.2.1 i)
      obtain ⟨S₅, h₅, hmaj⟩ := ihmaj h.2.2.2.2
      exact ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, u (u (u (u h₁ h₂) h₃) h₄) h₅,
        upF hps ((((l).trans l).trans l).trans l), upF hms ((((r).trans l).trans l).trans l), fun t => upF (hmins t) (((r).trans l).trans l), upF his ((r).trans l), up hmaj (r)⟩
  | quot _ _ _ _ ihα ihr =>
    obtain ⟨S₁, h₁, hα⟩ := ihα h.1
    obtain ⟨S₂, h₂, hr⟩ := ihr h.2
    exact ⟨S₁ ∪ S₂, u h₁ h₂, up hα l, up hr r⟩
  | quotMk _ _ _ _ _ ihα ihr iha =>
    obtain ⟨S₁, h₁, hα⟩ := ihα h.1
    obtain ⟨S₂, h₂, hr⟩ := ihr h.2.1
    obtain ⟨S₃, h₃, ha⟩ := iha h.2.2
    exact ⟨S₁ ∪ S₂ ∪ S₃, u (u h₁ h₂) h₃, up hα (l.trans l), up hr (r.trans l), up ha r⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    obtain ⟨S₁, h₁, hα⟩ := ihα h.1
    obtain ⟨S₂, h₂, hr⟩ := ihr h.2.1
    obtain ⟨S₃, h₃, hβ⟩ := ihβ h.2.2.1
    obtain ⟨S₄, h₄, hf⟩ := ihf h.2.2.2.1
    obtain ⟨S₅, h₅, hh⟩ := ihh h.2.2.2.2.1
    obtain ⟨S₆, h₆, ha⟩ := iha h.2.2.2.2.2
    exact ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆, u (u (u (u (u h₁ h₂) h₃) h₄) h₅) h₆,
      up hα (((((l).trans l).trans l).trans l).trans l), up hr (((((r).trans l).trans l).trans l).trans l), up hβ ((((r).trans l).trans l).trans l), up hf (((r).trans l).trans l), up hh ((r).trans l), up ha (r)⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    obtain ⟨S₁, h₁, hα⟩ := ihα h.1
    obtain ⟨S₂, h₂, hr⟩ := ihr h.2.1
    obtain ⟨S₃, h₃, hβ⟩ := ihβ h.2.2.1
    obtain ⟨S₄, h₄, hf⟩ := ihf h.2.2.2.1
    obtain ⟨S₅, h₅, ha⟩ := iha h.2.2.2.2
    exact ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, u (u (u (u h₁ h₂) h₃) h₄) h₅,
      up hα ((((l).trans l).trans l).trans l), up hr ((((r).trans l).trans l).trans l), up hβ (((r).trans l).trans l), up hf ((r).trans l), up ha (r)⟩
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ =>
    obtain ⟨S₁, h₁, he₁⟩ := ih₁ h.1
    obtain ⟨S₂, h₂, he₂⟩ := ih₂ h.2
    exact ⟨S₁ ∪ S₂, u h₁ h₂, up he₁ l, up he₂ r⟩
  | letE _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨S₁, h₁, he₁⟩ := ih₁ h.1
    obtain ⟨S₂, h₂, he₂⟩ := ih₂ h.2.1
    obtain ⟨S₃, h₃, he₃⟩ := ih₃ h.2.2
    exact ⟨S₁ ∪ S₂ ∪ S₃, u (u h₁ h₂) h₃, up he₁ (l.trans l), up he₂ (r.trans l), up he₃ r⟩

end Expr.SlotsIn

/-- Every entry of the telescope has its new-head roles in `P`. -/
def Ctx.SlotsIn {ℓ : Nat} (P : Slot ι ℓ → Prop) : {a b : Nat} → Ctx (ζ₀.snoc (.inductive ι)) ℓ a b → Prop
  | _, _, .nil => True
  | _, _, .snoc Γ t => Ctx.SlotsIn P Γ ∧ t.SlotsIn P

theorem Expr.SlotsIn.pi {ℓ : Nat} {P : Slot ι ℓ → Prop} {a b : Nat} {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b}
    {B : Expr (ζ₀.snoc (.inductive ι)) ℓ b} (hΔ : Δ.SlotsIn P) (hB : B.SlotsIn P) : (Δ.pi B).SlotsIn P := by
  induction Δ with
  | nil => exact hB
  | snoc Δ t ih => exact ih hΔ.1 ⟨hΔ.2, hB⟩

theorem Ctx.SlotsIn.mono {ℓ : Nat} {P Q : Slot ι ℓ → Prop} (hPQ : ∀ x, P x → Q x) {a b : Nat}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b} (h : Δ.SlotsIn P) : Δ.SlotsIn Q := by
  induction Δ with
  | nil => simp [Ctx.SlotsIn]
  | snoc Δ t ih => exact ⟨ih h.1, h.2.mono hPQ⟩

section Agree

variable {ℓ' ℓ N₁ N₂ : Nat} (lv : Param ℓ' → Level ℓ)

/-- Two slot assignments agreeing, up to a renaming of the slot context, on the roles occurring in an
expression read it alike up to that renaming. -/
theorem slotInterp_agree_on (ρ : Ren N₁ N₂) (sl₁ : Slot ι ℓ → Expr ζ₀ ℓ N₁) (sl₂ : Slot ι ℓ → Expr ζ₀ ℓ N₂)
    {P : Slot ι ℓ' → Prop} (hsl : ∀ x, P x → sl₂ (x.instL lv) = (sl₁ (x.instL lv)).rename ρ) {n : Nat}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n} (h : e.SlotsIn P) :
    slotInterp lv sl₂ e = (slotInterp lv sl₁ e).rename (prefRen ρ n) := by
  induction e with
  | var v => simp [slotInterp, prefRen_natAdd]
  | sort u => simp [slotInterp]
  | const η us =>
    cases η with
    | there η => simp [slotInterp]
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      have hx : sl₂ (.fam s us{lv}) = (sl₁ (.fam s us{lv})).rename ρ := hsl _ h.1
      simp only [slotInterp, rename_apps, wkN_rename_prefRen, hx, ihps _ (h.2.1 _), ihis _ (h.2.2 _)]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [slotInterp, ihps _ (h.1 _), ihis _ (h.2 _)]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      have hx : sl₂ (.ctor s c us{lv}) = (sl₁ (.ctor s c us{lv})).rename ρ := hsl _ h.1
      simp only [slotInterp, rename_apps, wkN_rename_prefRen, hx, ihps _ (h.2.1 _), ihf _ (h.2.2.1 _),
        ihr _ (h.2.2.2 _)]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j <;> simp
    | there η => simp [slotInterp, ihps _ (h.1 _), ihf _ (h.2.1 _), ihr _ (h.2.2 _)]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      have hx : sl₂ (.recr s us{lv} l{lv}) = (sl₁ (.recr s us{lv} l{lv})).rename ρ := hsl _ h.1
      simp only [slotInterp, rename_apps, wkN_rename_prefRen, hx, ihps _ (h.2.1 _), ihms _ (h.2.2.1 _),
        ihmins _ _ (h.2.2.2.1 _ _), ihis _ (h.2.2.2.2.1 _), ihmaj h.2.2.2.2.2]
      congr 1
      have hc := Inductive.recrSubst_comp (ps₁ := fun p => slotInterp lv sl₁ (ps p))
        (ms₁ := fun t => slotInterp lv sl₁ (ms t)) (mins₁ := fun t c => slotInterp lv sl₁ (mins t c))
        (is₁ := fun i => slotInterp lv sl₁ (is i)) (maj₁ := slotInterp lv sl₁ maj)
        (fun v => Expr.var (prefRen ρ _ v))
      simp only [Expr.subst_vars] at hc
      refine hc.symm.trans ?_
      funext i
      simp [Subst.comp]
    | there η =>
      simp [slotInterp, ihps _ (h.1 _), ihms _ (h.2.1 _), ihmins _ _ (h.2.2.1 _ _), ihis _ (h.2.2.2.1 _),
        ihmaj h.2.2.2.2]
  | quot η l α r ihα ihr =>
    cases η with
    | there η => simp [slotInterp, ihα h.1, ihr h.2]
  | quotMk η l α r a ihα ihr iha =>
    cases η with
    | there η => simp [slotInterp, ihα h.1, ihr h.2.1, iha h.2.2]
  | quotLift η l₁ l₂ α r β f hh a ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η =>
      simp [slotInterp, ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    cases η with
    | there η => simp [slotInterp, ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2]
  | app f a ihf iha => simp [slotInterp, ihf h.1, iha h.2]
  | lam t b iht ihb => simp [slotInterp, iht h.1, ihb h.2, prefRen_lift]
  | forallE t b iht ihb => simp [slotInterp, iht h.1, ihb h.2, prefRen_lift]
  | letE t v b iht ihv ihb => simp [slotInterp, iht h.1, ihv h.2.1, ihb h.2.2, prefRen_lift]

end Agree

end Metalean
