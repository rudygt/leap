module

public import Metalean.Syntax.Env

/-!
# Uniqueness of signature prefixes

There is at most one prefix morphism between two signature lists, so any two seed-preserving
prefixes into a world's signatures agree.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean CategoryTheory

theorem sigsPrefix_length_le : ∀ {ζ₁ ζ₂ : Sigs}, Sigs.Prefix ζ₁ ζ₂ → ζ₁.length ≤ ζ₂.length
  | _, _, .refl => Nat.le_refl _
  | _, _, .step p => Nat.le_succ_of_le (sigsPrefix_length_le p)

theorem sigsPrefix_self_eq_refl {ζ : Sigs} (p : Sigs.Prefix ζ ζ) : p = .refl := by
  cases p with
  | refl => rfl
  | step p' =>
    have := sigsPrefix_length_le p'
    simp only [Sigs.length] at this
    omega

theorem sigsPrefix_eq {ζ₁ ζ₂ : Sigs} (p q : Sigs.Prefix ζ₁ ζ₂) : p = q := by
  induction q with
  | refl => exact sigsPrefix_self_eq_refl p
  | step q' ih =>
    cases p with
    | refl =>
      have := sigsPrefix_length_le q'
      simp only [Sigs.length] at this
      omega
    | step p' => rw [ih p']

instance (ζ₁ ζ₂ : Sigs) : Subsingleton (Sigs.Prefix ζ₁ ζ₂) := ⟨sigsPrefix_eq⟩

end Leap.SessionTheory
