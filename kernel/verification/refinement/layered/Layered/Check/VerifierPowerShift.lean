import Layered.Check.VerifierAdd

/-! The successful checks for multiplication, exponentiation and the two natural-number shifts. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_power_calls {v out : native.Verifier} {op step unit : U32}
    (call : native.Verifier.power v op step unit = ok (some (), out)) :
    ∃ nat v1 v2 px x v3 py y v4 sy v5 lhs v6 xy v7 rhs v8 v9 v10,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.base v1 op (some unit) = ok (some (), v2) ∧
      native.Verifier.hole v2 = ok ((px, x), v3) ∧
      native.Verifier.hole v3 = ok ((py, y), v4) ∧
      native.Verifier.impl.succ v4 y = ok (sy, v5) ∧
      native.Verifier.app2 v5 op x sy = ok (lhs, v6) ∧
      native.Verifier.app2 v6 op x y = ok (xy, v7) ∧
      native.Verifier.app2 v7 step xy x = ok (rhs, v8) ∧
      native.Verifier.holds v8 (Array.to_slice (Array.make 2#usize [(px, nat), (py, nat)])) nat lhs rhs = ok (some (), v9) ∧
      native.Verifier.congruence v9 op nat = ok (some (), v10) ∧
      native.Verifier.congruence v10 step nat = ok (some (), out) := by
  unfold native.Verifier.power at call
  obtain ⟨⟨nat, v1⟩, hn, call⟩ := bind_eq_ok call
  obtain ⟨⟨yes, v2⟩, hb, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨px, x⟩, v3⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨py, y⟩, v4⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨sy, v5⟩, hs, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, v6⟩, hl, call⟩ := bind_eq_ok call
  obtain ⟨⟨xy, v7⟩, hxy, call⟩ := bind_eq_ok call
  obtain ⟨⟨rhs, v8⟩, hr, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨yes, v9⟩, hh, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨yes, v10⟩, hc, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨nat, v1, v2, px, x, v3, py, y, v4, sy, v5, lhs, v6, xy, v7, rhs, v8, v9, v10, hn, hb, hx, hy, hs, hl,
    hxy, hr, hh, hc, call⟩

theorem verifier_shift_left_calls {v out : native.Verifier} {op mul : U32}
    (call : native.Verifier.shift_left v op mul = ok (some (), out)) :
    ∃ nat v1 v2 px x v3 py y v4 sy v5 lhs v6 two v7 double v8 rhs v9 v10,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.base v1 op none = ok (some (), v2) ∧
      native.Verifier.hole v2 = ok ((px, x), v3) ∧
      native.Verifier.hole v3 = ok ((py, y), v4) ∧
      native.Verifier.impl.succ v4 y = ok (sy, v5) ∧
      native.Verifier.app2 v5 op x sy = ok (lhs, v6) ∧
      native.Verifier.lit v6 2#u32 = ok (two, v7) ∧
      native.Verifier.app2 v7 mul two x = ok (double, v8) ∧
      native.Verifier.app2 v8 op double y = ok (rhs, v9) ∧
      native.Verifier.holds v9 (Array.to_slice (Array.make 2#usize [(px, nat), (py, nat)])) nat lhs rhs = ok (some (), v10) ∧
      native.Verifier.congruence v10 op nat = ok (some (), out) := by
  unfold native.Verifier.shift_left at call
  obtain ⟨⟨nat, v1⟩, hn, call⟩ := bind_eq_ok call
  obtain ⟨⟨yes, v2⟩, hb, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨px, x⟩, v3⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨py, y⟩, v4⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨sy, v5⟩, hs, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, v6⟩, hl, call⟩ := bind_eq_ok call
  obtain ⟨⟨two, v7⟩, ht, call⟩ := bind_eq_ok call
  obtain ⟨⟨double, v8⟩, hd, call⟩ := bind_eq_ok call
  obtain ⟨⟨rhs, v9⟩, hr, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨yes, v10⟩, hh, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨nat, v1, v2, px, x, v3, py, y, v4, sy, v5, lhs, v6, two, v7, double, v8, rhs, v9, v10, hn, hb, hx, hy,
    hs, hl, ht, hd, hr, hh, call⟩

theorem verifier_shift_right_calls {v out : native.Verifier} {op div : U32}
    (call : native.Verifier.shift_right v op div = ok (some (), out)) :
    ∃ nat v1 v2 px x v3 py y v4 sy v5 lhs v6 xy v7 two v8 rhs v9 v10 v11,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.base v1 op none = ok (some (), v2) ∧
      native.Verifier.hole v2 = ok ((px, x), v3) ∧
      native.Verifier.hole v3 = ok ((py, y), v4) ∧
      native.Verifier.impl.succ v4 y = ok (sy, v5) ∧
      native.Verifier.app2 v5 op x sy = ok (lhs, v6) ∧
      native.Verifier.app2 v6 op x y = ok (xy, v7) ∧
      native.Verifier.lit v7 2#u32 = ok (two, v8) ∧
      native.Verifier.app2 v8 div xy two = ok (rhs, v9) ∧
      native.Verifier.holds v9 (Array.to_slice (Array.make 2#usize [(px, nat), (py, nat)])) nat lhs rhs = ok (some (), v10) ∧
      native.Verifier.congruence v10 op nat = ok (some (), v11) ∧
      native.Verifier.congruence v11 div nat = ok (some (), out) := by
  unfold native.Verifier.shift_right at call
  obtain ⟨⟨nat, v1⟩, hn, call⟩ := bind_eq_ok call
  obtain ⟨⟨yes, v2⟩, hb, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨px, x⟩, v3⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨py, y⟩, v4⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨sy, v5⟩, hs, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, v6⟩, hl, call⟩ := bind_eq_ok call
  obtain ⟨⟨xy, v7⟩, hxy, call⟩ := bind_eq_ok call
  obtain ⟨⟨two, v8⟩, ht, call⟩ := bind_eq_ok call
  obtain ⟨⟨rhs, v9⟩, hr, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨yes, v10⟩, hh, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨yes, v11⟩, hc, call⟩ := bind_eq_ok call
  rcases yes with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨nat, v1, v2, px, x, v3, py, y, v4, sy, v5, lhs, v6, xy, v7, two, v8, rhs, v9, v10, v11, hn, hb, hx, hy,
    hs, hl, hxy, ht, hr, hh, hc, call⟩

end Layered.Check
