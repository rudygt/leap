module

public import Metalean

@[expose] public section

/-!
# Family-Axiom Worlds

While an inductive block is checked, its formers are declared as opaque axioms of the block's
universe arity, with no constructors, recursors or reductions. `axEnv E₀ A` extends a predecessor
environment by `k` such axioms with the closed types `A j`, in order. Every head of the extension is
either a predecessor head mapped along the prefix or one of the `k` family axioms.
-/

namespace Leap.SessionTheory

open CategoryTheory Metalean

set_option autoImplicit false

/-- Signature extending `ζ₀` with `k` opaque axioms of universe arity `ℓ₀`. -/
def famAxSigs (ζ₀ : Sigs) (ℓ₀ : Nat) : Nat → Sigs
  | 0 => ζ₀
  | k + 1 => (famAxSigs ζ₀ ℓ₀ k).snoc (.const .axiom ℓ₀)

/-- Signature inclusion `ζ₀ ⟶ famAxSigs ζ₀ ℓ₀ k`. -/
def famAxPrefix (ζ₀ : Sigs) (ℓ₀ : Nat) : (k : Nat) → (ζ₀ ⟶ famAxSigs ζ₀ ℓ₀ k)
  | 0 => .refl
  | k + 1 => .step (famAxPrefix ζ₀ ℓ₀ k)

/-- The `j`-th family axiom head inside `famAxSigs ζ₀ ℓ₀ k`. -/
def famAxHeadOf (ζ₀ : Sigs) (ℓ₀ : Nat) : (k : Nat) → Fin k → Head (famAxSigs ζ₀ ℓ₀ k) (.const .axiom ℓ₀)
  | 0, j => j.elim0
  | k + 1, j =>
    if h : j.val = k then .here
    else .there (famAxHeadOf ζ₀ ℓ₀ k ⟨j.val, by omega⟩)

/-- A head of `famAxSigs ζ₀ ℓ₀ k` is a predecessor head or one of the `k` family axioms. -/
inductive FamAxHead (ζ₀ : Sigs) (ℓ₀ : Nat) :
    (k : Nat) → {sig : Sig} → Head (famAxSigs ζ₀ ℓ₀ k) sig → Type where
  | base {k : Nat} {sig : Sig} (η : Head ζ₀ sig) :
      FamAxHead ζ₀ ℓ₀ k (η.map (famAxPrefix ζ₀ ℓ₀ k))
  | fam {k : Nat} (s : Fin k) :
      FamAxHead ζ₀ ℓ₀ k (famAxHeadOf ζ₀ ℓ₀ k s)

/-- Classify any head in `famAxSigs ζ₀ ℓ₀ k`. -/
def classifyFamAxHead (ζ₀ : Sigs) (ℓ₀ : Nat) :
    (k : Nat) → {sig : Sig} → (η : Head (famAxSigs ζ₀ ℓ₀ k) sig) → FamAxHead ζ₀ ℓ₀ k η
  | 0, _, η => .base η
  | k + 1, _, η =>
    match η with
    | .here =>
      have h : famAxHeadOf ζ₀ ℓ₀ (k + 1) ⟨k, Nat.lt_succ_self k⟩ = .here := by
        simp only [famAxHeadOf, ↓reduceDIte]; rfl
      h ▸ .fam ⟨k, Nat.lt_succ_self k⟩
    | .there η' =>
      match classifyFamAxHead ζ₀ ℓ₀ k η' with
      | .base η₀ => .base η₀
      | .fam s =>
        have h : (famAxHeadOf ζ₀ ℓ₀ k s).there =
            famAxHeadOf ζ₀ ℓ₀ (k + 1) ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ := by
          have hne : s.val ≠ k := Nat.ne_of_lt s.isLt
          simp only [famAxHeadOf, hne, ↓reduceDIte]
        h ▸ .fam ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩

/-- Outside the axiom signature every head of `famAxSigs ζ₀ ℓ₀ k` is a mapped predecessor head. -/
def unstepFamAxHead {ζ₀ : Sigs} {ℓ₀ k : Nat} {sig : Sig}
    (hne : sig ≠ .const .axiom ℓ₀) (η : Head (famAxSigs ζ₀ ℓ₀ k) sig) :
    { η₀ : Head ζ₀ sig // η = η₀.map (famAxPrefix ζ₀ ℓ₀ k) } :=
  match classifyFamAxHead ζ₀ ℓ₀ k η with
  | .base η₀ => ⟨η₀, rfl⟩
  | .fam _ => (hne rfl).elim

variable {ζ₀ : Sigs} {ℓ₀ k : Nat}

/-- `E₀` extended by the first `i` of `k` axioms of universe arity `ℓ₀` with the closed types `A j`. -/
def axEnvAux (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) :
    (i : Nat) → i ≤ k → Env (famAxSigs ζ₀ ℓ₀ i)
  | 0, _ => E₀
  | i + 1, hi => (axEnvAux E₀ A i (Nat.le_of_succ_le hi)).snoc
      (.axiom ((A ⟨i, hi⟩).map (famAxPrefix ζ₀ ℓ₀ i)))

/-- `E₀` extended by all `k` family axioms. -/
abbrev axEnv (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) : Env (famAxSigs ζ₀ ℓ₀ k) :=
  axEnvAux E₀ A k (Nat.le_refl k)

/-- Environment prefix `E₀.as ⟶ (axEnvAux E₀ A i hi).as`. -/
def axEnvPrefix (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) :
    (i : Nat) → (hi : i ≤ k) → (E₀.as ⟶ (axEnvAux E₀ A i hi).as)
  | 0, _ => .refl
  | i + 1, hi => .step (axEnvPrefix E₀ A i (Nat.le_of_succ_le hi))

theorem axEnvPrefix_sigs (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) (i : Nat) (hi : i ≤ k) :
    (axEnvPrefix E₀ A i hi).sigs = famAxPrefix ζ₀ ℓ₀ i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Sigs.Prefix.step (ih (Nat.le_of_succ_le hi))

/-- Closed types of `E₀` give a well-formed family-axiom extension. -/
theorem axEnvAux_envWF {E₀ : Env ζ₀} {A : Fin k → Expr ζ₀ ℓ₀ 0} (hE₀ : EnvWF E₀)
    (hA : ∀ j, ∃ u, E₀[.nil] ⊢ A j : .sort u) :
    ∀ (i : Nat) (hi : i ≤ k), EnvWF (axEnvAux E₀ A i hi)
  | 0, _ => hE₀
  | i + 1, hi => by
    have hprev := axEnvAux_envWF hE₀ hA i (Nat.le_of_succ_le hi)
    obtain ⟨u, hty⟩ := hA ⟨i, hi⟩
    have hmap := Defeq.map (axEnvPrefix E₀ A i (Nat.le_of_succ_le hi)) hty
    rw [axEnvPrefix_sigs] at hmap
    exact .snoc hprev (.«axiom» ⟨u, by simpa using hmap⟩)

theorem axEnv_envWF {E₀ : Env ζ₀} {A : Fin k → Expr ζ₀ ℓ₀ 0} (hE₀ : EnvWF E₀)
    (hA : ∀ j, ∃ u, E₀[.nil] ⊢ A j : .sort u) : EnvWF (axEnv E₀ A) :=
  axEnvAux_envWF hE₀ hA k (Nat.le_refl k)

/-- A predecessor head of `axEnvAux` reads its mapped `E₀` entry. -/
theorem axEnvAux_get_base (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) (i : Nat) (hi : i ≤ k)
    {sig : Sig} (η₀ : Head ζ₀ sig) :
    (axEnvAux E₀ A i hi).get (η₀.map (famAxPrefix ζ₀ ℓ₀ i)) = (E₀.get η₀).map (famAxPrefix ζ₀ ℓ₀ i) := by
  have h := Env.get_map (axEnvPrefix E₀ A i hi) η₀
  rwa [axEnvPrefix_sigs] at h

/-- Family axiom `s` of `axEnvAux` has the mapped type `A s`. -/
theorem axEnvAux_get_fam (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) :
    ∀ (i : Nat) (hi : i ≤ k) (s : Fin i),
      ((axEnvAux E₀ A i hi).get (famAxHeadOf ζ₀ ℓ₀ i s)).constType =
        (A ⟨s.val, Nat.lt_of_lt_of_le s.isLt hi⟩).map (famAxPrefix ζ₀ ℓ₀ i)
  | 0, _, s => s.elim0
  | i + 1, hi, s => by
    by_cases heq : s.val = i
    · have hhead : famAxHeadOf ζ₀ ℓ₀ (i + 1) s = .here := by
        simp only [famAxHeadOf, heq, ↓reduceDIte]; rfl
      rw [hhead]
      have hseq : (⟨s.val, Nat.lt_of_lt_of_le s.isLt hi⟩ : Fin k) = ⟨i, hi⟩ := Fin.ext heq
      rw [hseq]
      change ((A ⟨i, hi⟩).map (famAxPrefix ζ₀ ℓ₀ i)).map (.step .refl) = _
      simp only [Expr.map_eq_mapHead, Expr.mapHead_comp]
      rw [← Sigs.Prefix.toHeadRen_comp]
      rfl
    · have hlt : s.val < i := by omega
      have hhead : famAxHeadOf ζ₀ ℓ₀ (i + 1) s = .there (famAxHeadOf ζ₀ ℓ₀ i ⟨s.val, hlt⟩) := by
        simp only [famAxHeadOf, heq, ↓reduceDIte]; rfl
      rw [hhead]
      change (((axEnvAux E₀ A i (Nat.le_of_succ_le hi)).get
        (famAxHeadOf ζ₀ ℓ₀ i ⟨s.val, hlt⟩)).map (.step .refl)).constType = _
      have hct : ∀ {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {e : Entry ζ₁ (.const .axiom ℓ₀)},
          (e.map pre).constType = e.constType.map pre := by
        intro _ _ _ e; cases e; rfl
      rw [hct, axEnvAux_get_fam E₀ A i (Nat.le_of_succ_le hi) ⟨s.val, hlt⟩]
      simp only [Expr.map_eq_mapHead, Expr.mapHead_comp]
      rw [← Sigs.Prefix.toHeadRen_comp]
      rfl

end Leap.SessionTheory
