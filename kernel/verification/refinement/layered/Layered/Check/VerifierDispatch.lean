import Layered.Check.VerifierHolds

/-! The operation selected by the native verifier, including helper lookups and Boolean tables. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_op_calls {v out : native.Verifier} {op : native.Op} {n : U32}
    {ev : env.Environment} {c : native.Closure}
    (call : native.Verifier.op v op n ev c = ok (some (), out)) :
    match op with
    | .Add => native.Verifier.add v n = ok (some (), out)
    | .Sub => native.Verifier.sub v n c = ok (some (), out)
    | .Mul => ∃ add, native.Closure.get c (toStr "Nat.add") = ok (some add) ∧
        native.Verifier.power v n add 0#u32 = ok (some (), out)
    | .Pow => ∃ mul, native.Closure.get c (toStr "Nat.mul") = ok (some mul) ∧
        native.Verifier.power v n mul 1#u32 = ok (some (), out)
    | .Div => ∃ go, native.Closure.get c (toStr "Nat.div.go") = ok (some go) ∧
        native.Verifier.fuel_recursion v c {go, entry := n, division := true} = ok (some (), out)
    | .Mod => native.Verifier.modulo v n c = ok (some (), out)
    | .Gcd => native.Verifier.gcd v n ev c = ok (some (), out)
    | .Beq => native.Verifier.beq v n = ok (some (), out)
    | .Ble => native.Verifier.ble v n = ok (some (), out)
    | .Land => native.Verifier.bitwise v n ev c (Array.make 4#usize [false, false, false, true]) = ok (some (), out)
    | .Lor => native.Verifier.bitwise v n ev c (Array.make 4#usize [false, true, true, true]) = ok (some (), out)
    | .Xor => native.Verifier.bitwise v n ev c (Array.make 4#usize [false, true, true, false]) = ok (some (), out)
    | .ShiftLeft => ∃ mul, native.Closure.get c (toStr "Nat.mul") = ok (some mul) ∧
        native.Verifier.shift_left v n mul = ok (some (), out)
    | .ShiftRight => ∃ div, native.Closure.get c (toStr "Nat.div") = ok (some div) ∧
        native.Verifier.shift_right v n div = ok (some (), out) := by
  cases op <;> simp only [native.Verifier.op, native.table, bind_ok] at call <;> try exact call
  all_goals
    obtain ⟨found, lookup, call⟩ := bind_eq_ok call
    cases found with
    | none => exact nomatch Result.ok_injective call
    | some d => exact ⟨d, lookup, call⟩

end Layered.Check
