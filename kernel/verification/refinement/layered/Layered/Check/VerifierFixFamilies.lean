import Kernel.Funs
import LeapRefinement.Fixpoint

/-! The row operands, constructed functions and checks of the Euclidean and bitwise families. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_gcd_calls {v out : native.Verifier} {op : U32}
    {ev : env.Environment} {c : native.Closure} (call : native.Verifier.gcd v op ev c = ok (some (), out)) :
    ∃ l f x v1 unary modulo proof domain g body v2 v3,
      native.Verifier.fix_common v c = ok (some (l, f, x), v1) ∧
      native.Closure.get c (toStr "Nat.gcd._unary") = ok (some unary) ∧
      native.Closure.get c (toStr "Nat.mod") = ok (some modulo) ∧
      native.Closure.get c (toStr "Nat.gcd._unary._proof_1") = ok (some proof) ∧
      native.fix_functional v1.en.t ev unary false = ok (some (domain, g)) ∧
      native.Verifier.euclid_lam v1 {l, f, x, modulo, proof} = ok (body, v2) ∧
      native.Verifier.unfolds_to_fix v2 x f op g body = ok (some (), v3) ∧
      native.Verifier.euclid_schemas v3 {l, f, x, modulo, proof} = ok (some (), out) := by
  unfold native.Verifier.gcd at call
  obtain ⟨⟨heads, v1⟩, hheads, call⟩ := bind_eq_ok call
  rcases heads with _ | ⟨l, f, x⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hu, call⟩ := bind_eq_ok call
  rcases found with _ | unary
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hm, call⟩ := bind_eq_ok call
  rcases found with _ | modulo
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hp, call⟩ := bind_eq_ok call
  rcases found with _ | proof
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hg, call⟩ := bind_eq_ok call
  rcases found with _ | ⟨domain, g⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨body, v2⟩, hbody, call⟩ := bind_eq_ok call
  obtain ⟨⟨accept, v3⟩, hfix, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨l, f, x, v1, unary, modulo, proof, domain, g, body, v2, v3, hheads, hu, hm, hp, hg, hbody, hfix, call⟩

theorem verifier_bitwise_calls {v out : native.Verifier} {op : U32} {ev : env.Environment}
    {c : native.Closure} {values : Array Bool 4#usize}
    (call : native.Verifier.bitwise v op ev c values = ok (some (), out)) :
    ∃ l f x v1 bitwise unary modulo div add decide proof dom operand fn t boolFn g v2 body v3 v4 v5,
      native.Verifier.fix_common v c = ok (some (l, f, x), v1) ∧
      native.Closure.get c (toStr "Nat.bitwise") = ok (some bitwise) ∧
      native.Closure.get c (toStr "Nat.bitwise._unary") = ok (some unary) ∧
      native.Closure.get c (toStr "Nat.mod") = ok (some modulo) ∧
      native.Closure.get c (toStr "Nat.div") = ok (some div) ∧
      native.Closure.get c (toStr "Nat.add") = ok (some add) ∧
      native.Closure.get c (toStr "Decidable.decide") = ok (some decide) ∧
      native.Closure.get c (toStr "Nat.bitwise._unary._proof_1") = ok (some proof) ∧
      native.fix_functional v1.en.t ev unary true = ok (some (some dom, operand)) ∧
      term.Terms.node v1.en.t (.Lam dom operand) = ok (fn, t) ∧
      native.bitwise_function t ev op bitwise = ok (some boolFn) ∧
      native.Verifier.app {v1 with en := {v1.en with t}} fn
        (Array.to_slice (Array.make 1#usize [boolFn])) = ok (g, v2) ∧
      native.Verifier.bits_lam v2 {l, f, x, modulo, div, add, decide, proof} boolFn = ok (some body, v3) ∧
      native.Verifier.unfolds_to_fix v3 x f op g body = ok (some (), v4) ∧
      native.Verifier.bits_schemas v4 {l, f, x, modulo, div, add, decide, proof} = ok (some (), v5) ∧
      native.Verifier.bits_function_schemas v5 {l, f, x, modulo, div, add, decide, proof} boolFn values =
        ok (some (), out) := by
  unfold native.Verifier.bitwise at call
  obtain ⟨⟨heads, v1⟩, hheads, call⟩ := bind_eq_ok call
  rcases heads with _ | ⟨l, f, x⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hb, call⟩ := bind_eq_ok call
  rcases found with _ | bitwise
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hu, call⟩ := bind_eq_ok call
  rcases found with _ | unary
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hm, call⟩ := bind_eq_ok call
  rcases found with _ | modulo
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hd, call⟩ := bind_eq_ok call
  rcases found with _ | div
  · exact nomatch Result.ok_injective call
  obtain ⟨found, ha, call⟩ := bind_eq_ok call
  rcases found with _ | add
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hdec, call⟩ := bind_eq_ok call
  rcases found with _ | decide
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hp, call⟩ := bind_eq_ok call
  rcases found with _ | proof
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hoperand, call⟩ := bind_eq_ok call
  rcases found with _ | ⟨domain, operand⟩
  · exact nomatch Result.ok_injective call
  rcases domain with _ | dom
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨fn, t⟩, hnode, call⟩ := bind_eq_ok call
  obtain ⟨found, hbool, call⟩ := bind_eq_ok call
  rcases found with _ | boolFn
  · exact nomatch Result.ok_injective call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨g, v2⟩, hg, call⟩ := bind_eq_ok call
  obtain ⟨⟨found, v3⟩, hbody, call⟩ := bind_eq_ok call
  rcases found with _ | body
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accept, v4⟩, hfix, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accept, v5⟩, hschemas, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨l, f, x, v1, bitwise, unary, modulo, div, add, decide, proof, dom, operand, fn, t, boolFn, g, v2, body,
    v3, v4, v5, hheads, hb, hu, hm, hd, ha, hdec, hp, hoperand, hnode, hbool, hg, hbody, hfix, hschemas, call⟩

end Layered.Check
