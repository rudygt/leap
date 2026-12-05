import Kernel.Funs
import LeapRefinement.Fixpoint

/-! The predecessor and subtraction checks in a successful native subtraction verification. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_sub_calls {v out : native.Verifier} {sub : U32} {c : native.Closure}
    (call : native.Verifier.sub v sub c = ok (some (), out)) :
    ∃ pred nat v1 zero v2 p v3 pz v4 v5 py y v6 sy v7 psy v8 v9 px x v10 pxApp v11 v12 v13 pa a v14 pb b v15 sb
      v16 lhs v17 ab v18 rhs v19 v20,
      native.Closure.get c (toStr "Nat.pred") = ok (some pred) ∧
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.impl.zero v1 = ok (zero, v2) ∧
      native.Verifier.c v2 pred = ok (p, v3) ∧
      native.Verifier.app v3 p (Array.to_slice (Array.make 1#usize [zero])) = ok (pz, v4) ∧
      native.Verifier.holds v4 (Array.to_slice (Std.Array.empty (Std.U32 × Std.U32))) nat pz zero = ok (some (), v5) ∧
      native.Verifier.hole v5 = ok ((py, y), v6) ∧
      native.Verifier.impl.succ v6 y = ok (sy, v7) ∧
      native.Verifier.app v7 p (Array.to_slice (Array.make 1#usize [sy])) = ok (psy, v8) ∧
      native.Verifier.holds v8 (Array.to_slice (Array.make 1#usize [(py, nat)])) nat psy y = ok (some (), v9) ∧
      native.Verifier.hole v9 = ok ((px, x), v10) ∧
      native.Verifier.app v10 p (Array.to_slice (Array.make 1#usize [x])) = ok (pxApp, v11) ∧
      native.Verifier.holds v11 (Array.to_slice (Array.make 1#usize [(px, nat)])) nat pxApp pxApp = ok (some (), v12) ∧
      native.Verifier.base v12 sub none = ok (some (), v13) ∧
      native.Verifier.hole v13 = ok ((pa, a), v14) ∧
      native.Verifier.hole v14 = ok ((pb, b), v15) ∧
      native.Verifier.impl.succ v15 b = ok (sb, v16) ∧
      native.Verifier.app2 v16 sub a sb = ok (lhs, v17) ∧
      native.Verifier.app2 v17 sub a b = ok (ab, v18) ∧
      native.Verifier.app v18 p (Array.to_slice (Array.make 1#usize [ab])) = ok (rhs, v19) ∧
      native.Verifier.holds v19 (Array.to_slice (Array.make 2#usize [(pa, nat), (pb, nat)])) nat lhs rhs = ok (some (), v20) ∧
      native.Verifier.congruence v20 sub nat = ok (some (), out) := by
  unfold native.Verifier.sub at call
  obtain ⟨opt, hpred, call⟩ := bind_eq_ok call
  rcases opt with _ | pred
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨nat, v1⟩, hnat, call⟩ := bind_eq_ok call
  obtain ⟨⟨zero, v2⟩, hz, call⟩ := bind_eq_ok call
  obtain ⟨⟨p, v3⟩, hp, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨pz, v4⟩, hpz, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accept, v5⟩, hpredZero, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨py, y⟩, v6⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨sy, v7⟩, hsy, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨psy, v8⟩, hpsy, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accept, v9⟩, hpredSucc, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨px, x⟩, v10⟩, hx, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨pxApp, v11⟩, hpxApp, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accept, v12⟩, hpredTyped, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accept, v13⟩, hbase, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨pa, a⟩, v14⟩, ha, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨pb, b⟩, v15⟩, hb, call⟩ := bind_eq_ok call
  obtain ⟨⟨sb, v16⟩, hsb, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, v17⟩, hl, call⟩ := bind_eq_ok call
  obtain ⟨⟨ab, v18⟩, hab, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨rhs, v19⟩, hr, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accept, v20⟩, hstep, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨pred, nat, v1, zero, v2, p, v3, pz, v4, v5, py, y, v6, sy, v7, psy, v8, v9, px, x, v10, pxApp, v11, v12, v13,
    pa, a, v14, pb, b, v15, sb, v16, lhs, v17, ab, v18, rhs, v19, v20, hpred, hnat, hz, hp, hpz, hpredZero, hy, hsy,
    hpsy, hpredSucc, hx, hpxApp, (by simpa only [native.Verifier.typed] using hpredTyped), hbase, ha, hb, hsb, hl, hab, hr, hstep, call⟩

end Layered.Check
