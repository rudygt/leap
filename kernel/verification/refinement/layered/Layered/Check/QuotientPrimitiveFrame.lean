import Kernel.Funs
import Layered.Check.Unwind

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

private theorem result_of_branch {α : Type} {p : Prop} [Decidable p] {x y z : α}
    (h : (if p then x else y) = z) : x = z ∨ y = z := by
  split at h
  · exact .inl h
  · exact .inr h

set_option maxHeartbeats 1200000 in
-- The checker inlines three stages of prerequisite validation.
/-- On either primitive-check verdict, only the terms can change. -/
theorem quotient_primitive_frame {inp out : parse.Input} {d : env.Decl} {kind : Str}
    {quot mk : U32} {eq : Option U32} {result}
    (call : quotient.check_primitive inp d kind quot mk eq = Result.ok (result, out)) :
    out = { inp with t := out.t } := by
  unfold quotient.check_primitive at call
  obtain ⟨_, liftFlag, call⟩ := bind_eq_ok call
  simp only [liftFlag, bind_ok] at call
  obtain ⟨count, _, call⟩ := bind_eq_ok call
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).2
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨first, guardQ, call⟩ := bind_eq_ok call
    cases first with
    | inr p =>
      cases Result.ok_injective call
      unwind guardQ <;> cases Result.ok_injective guardQ <;> rfl
    | inl _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨second, guardMk, call⟩ := bind_eq_ok call
    cases second with
    | inr p =>
      cases Result.ok_injective call
      unwind guardMk <;> cases Result.ok_injective guardMk <;> rfl
    | inl _ =>
    obtain ⟨third, guardEq, call⟩ := bind_eq_ok call
    cases third with
    | inr p =>
      cases Result.ok_injective call
      unwind guardEq
      all_goals try (cases Result.ok_injective guardEq)
      all_goals try rfl
      rcases result_of_branch guardEq with guardEq | guardEq <;> unwind guardEq
      all_goals cases Result.ok_injective guardEq
      all_goals rfl
    | inl p =>
      obtain ⟨_, _⟩ := p
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective call)).2
      rfl

end Layered.Check
