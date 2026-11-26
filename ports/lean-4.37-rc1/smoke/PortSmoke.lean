import Lean

universe u

namespace LeapPortSmoke

theorem addition (n : Nat) : n + 0 = n := by simp

theorem concreteDecision : (37 : Nat) < 100 := by decide

-- Exercises quotient declarations rather than only first-order arithmetic.
def quotientIdentity {α : Sort u} (s : Setoid α) (x : Quotient s) : Quotient s :=
  Quotient.lift (fun a => Quotient.mk s a) (fun _ _ h => Quotient.sound h) x

theorem quotientIdentity_eq {α : Sort u} (s : Setoid α) (x : Quotient s) :
    quotientIdentity s x = x := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

end LeapPortSmoke
