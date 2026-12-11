import Kernel.Funs
import LeapRefinement.Fixpoint

/-! The engine calls and returned verifier of an accepted native arithmetic schema. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem holds_calls {v out : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out)) :
    ∃ built pi l r u e e1,
      native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = Result.ok (built, pi, l, r) ∧
      nbe.Engine.check_decl_type built.en pi = Result.ok (.Ok u, e) ∧
      nbe.Engine.check_decl_value e l pi = Result.ok (.Ok true, e1) ∧
      ((r = l ∧ out = {built with en := e1}) ∨
        (r ≠ l ∧ ∃ e2 a e3 b e4 e5,
          nbe.Engine.check_decl_value e1 r pi = Result.ok (.Ok true, e2) ∧
          nbe.Engine.eval_term e2 l = Result.ok (.Ok a, e3) ∧ nbe.Engine.eval_term e3 r = Result.ok (.Ok b, e4) ∧
          nbe.Engine.types_agree e4 a b = Result.ok (.Ok true, e5) ∧ out = {built with en := e5})) := by
  unfold native.Verifier.holds at call
  obtain ⟨⟨built, pi, l, r⟩, wrapped, call⟩ := bind_eq_ok call
  obtain ⟨⟨rty, e⟩, checkedType, call⟩ := bind_eq_ok call
  cases rty with
  | Err err => simp [core.result.Result.ok, bind_ok] at call
  | Ok u =>
  simp only [uncurry_apply_pair, core.result.Result.ok, bind_ok] at call
  obtain ⟨⟨rv, e1⟩, checkedLeft, call⟩ := bind_eq_ok call
  cases rv with
  | Err err => simp at call
  | Ok good =>
  cases good with
  | false => simp [native.yes, bind_ok] at call
  | true =>
  simp only [uncurry_apply_pair, native.yes, ↓reduceIte, bind_ok] at call
  refine ⟨built, pi, l, r, u, e, e1, wrapped, checkedType, checkedLeft, ?_⟩
  by_cases same : r = l
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at call
    exact .inl ⟨same, (Prod.mk.inj (Result.ok_injective call)).2.symm⟩
  · have ne : (r != l) = true := by simpa using same
    rw [ite_eq_left_of_eq_true _ _ (eq_true ne)] at call
    obtain ⟨⟨rv, e2⟩, checkedRight, call⟩ := bind_eq_ok call
    cases rv with
    | Err err => simp at call
    | Ok good =>
    cases good with
    | false => simp [bind_ok] at call
    | true =>
    simp only [uncurry_apply_pair, ↓reduceIte, bind_ok] at call
    obtain ⟨⟨ra, e3⟩, evalLeft, call⟩ := bind_eq_ok call
    cases ra with
    | Err err => simp at call
    | Ok a =>
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨rb, e4⟩, evalRight, call⟩ := bind_eq_ok call
    cases rb with
    | Err err => simp at call
    | Ok b =>
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨cmp, e5⟩, agree, call⟩ := bind_eq_ok call
    cases cmp with
    | Err err => simp at call
    | Ok yes =>
    cases yes with
    | false => simp [bind_ok] at call
    | true =>
    simp only [uncurry_apply_pair, ↓reduceIte, bind_ok] at call
    exact .inr ⟨same, e2, a, e3, b, e4, e5, checkedRight, evalLeft, evalRight, agree,
      (Prod.mk.inj (Result.ok_injective call)).2.symm⟩

end Layered.Check
