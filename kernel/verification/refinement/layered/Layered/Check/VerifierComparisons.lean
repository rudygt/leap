import Kernel.Funs
import LeapRefinement.Fixpoint

/-! Ordered successful checks for native equality and less-than-or-equal on naturals. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_succ_succ_calls {v out : native.Verifier} {op ty : U32}
    (call : native.Verifier.succ_succ v op ty = ok (some (), out)) :
    ∃ nat v1 px x v2 py y v3 sx v4 sy v5 lhs v6 rhs v7,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.hole v1 = ok ((px, x), v2) ∧
      native.Verifier.hole v2 = ok ((py, y), v3) ∧
      native.Verifier.impl.succ v3 x = ok (sx, v4) ∧
      native.Verifier.impl.succ v4 y = ok (sy, v5) ∧
      native.Verifier.app2 v5 op sx sy = ok (lhs, v6) ∧
      native.Verifier.app2 v6 op x y = ok (rhs, v7) ∧
      native.Verifier.holds v7 (Array.to_slice (Array.make 2#usize [(px, nat), (py, nat)])) ty lhs rhs = ok (some (), out) := by
  unfold native.Verifier.succ_succ at call
  obtain ⟨⟨nat, v1⟩, hnat, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px, x⟩, v2⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨py, y⟩, v3⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨sx, v4⟩, hsx, call⟩ := bind_eq_ok call
  obtain ⟨⟨sy, v5⟩, hsy, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, v6⟩, hl, call⟩ := bind_eq_ok call
  obtain ⟨⟨rhs, v7⟩, hr, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  exact ⟨nat, v1, px, x, v2, py, y, v3, sx, v4, sy, v5, lhs, v6, rhs, v7, hnat, hx, hy, hsx, hsy, hl, hr, call⟩

theorem verifier_beq_calls {v out : native.Verifier} {beq : U32}
    (call : native.Verifier.beq v beq = ok (some (), out)) :
    ∃ nat v1 bn b v2 yes v3 no v4 zero v5 zz v6 v7 py y v8 sy v9 zs v10 v11 px x v12 sx v13 sz v14 v15 v16,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.bool_type v1 = ok (some bn) ∧
      native.Verifier.c v1 bn = ok (b, v2) ∧
      native.Verifier.bool_lit v2 true = ok (some yes, v3) ∧
      native.Verifier.bool_lit v3 false = ok (some no, v4) ∧
      native.Verifier.impl.zero v4 = ok (zero, v5) ∧
      native.Verifier.app2 v5 beq zero zero = ok (zz, v6) ∧
      native.Verifier.holds v6 (Array.to_slice (Std.Array.empty (Std.U32 × Std.U32))) b zz yes = ok (some (), v7) ∧
      native.Verifier.hole v7 = ok ((py, y), v8) ∧
      native.Verifier.impl.succ v8 y = ok (sy, v9) ∧
      native.Verifier.app2 v9 beq zero sy = ok (zs, v10) ∧
      native.Verifier.holds v10 (Array.to_slice (Array.make 1#usize [(py, nat)])) b zs no = ok (some (), v11) ∧
      native.Verifier.hole v11 = ok ((px, x), v12) ∧
      native.Verifier.impl.succ v12 x = ok (sx, v13) ∧
      native.Verifier.app2 v13 beq sx zero = ok (sz, v14) ∧
      native.Verifier.holds v14 (Array.to_slice (Array.make 1#usize [(px, nat)])) b sz no = ok (some (), v15) ∧
      native.Verifier.succ_succ v15 beq b = ok (some (), v16) ∧
      native.Verifier.congruence v16 beq b = ok (some (), out) := by
  unfold native.Verifier.beq at call
  obtain ⟨⟨nat, v1⟩, hnat, call⟩ := bind_eq_ok call
  obtain ⟨opt, hbn, call⟩ := bind_eq_ok call
  rcases opt with _ | bn
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨b, v2⟩, hb, call⟩ := bind_eq_ok call
  obtain ⟨⟨opt, v3⟩, hyes, call⟩ := bind_eq_ok call
  rcases opt with _ | yes
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨opt, v4⟩, hno, call⟩ := bind_eq_ok call
  rcases opt with _ | no
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨zero, v5⟩, hz, call⟩ := bind_eq_ok call
  obtain ⟨⟨zz, v6⟩, hzz, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨accept, v7⟩, hzzCheck, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨py, y⟩, v8⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨sy, v9⟩, hsy, call⟩ := bind_eq_ok call
  obtain ⟨⟨zs, v10⟩, hzs, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accept, v11⟩, hzsCheck, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨px, x⟩, v12⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨sx, v13⟩, hsx, call⟩ := bind_eq_ok call
  obtain ⟨⟨sz, v14⟩, hsz, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accept, v15⟩, hszCheck, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accept, v16⟩, hss, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨nat, v1, bn, b, v2, yes, v3, no, v4, zero, v5, zz, v6, v7, py, y, v8, sy, v9, zs, v10, v11, px, x, v12, sx,
    v13, sz, v14, v15, v16, hnat, hbn, hb, hyes, hno, hz, hzz, hzzCheck, hy, hsy, hzs, hzsCheck, hx, hsx, hsz,
    hszCheck, hss, call⟩

theorem verifier_ble_calls {v out : native.Verifier} {ble : U32}
    (call : native.Verifier.ble v ble = ok (some (), out)) :
    ∃ nat v1 bn b v2 yes v3 no v4 zero v5 py y v6 zy v7 v8 px x v9 sx v10 sz v11 v12 v13,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.bool_type v1 = ok (some bn) ∧
      native.Verifier.c v1 bn = ok (b, v2) ∧
      native.Verifier.bool_lit v2 true = ok (some yes, v3) ∧
      native.Verifier.bool_lit v3 false = ok (some no, v4) ∧
      native.Verifier.impl.zero v4 = ok (zero, v5) ∧
      native.Verifier.hole v5 = ok ((py, y), v6) ∧
      native.Verifier.app2 v6 ble zero y = ok (zy, v7) ∧
      native.Verifier.holds v7 (Array.to_slice (Array.make 1#usize [(py, nat)])) b zy yes = ok (some (), v8) ∧
      native.Verifier.hole v8 = ok ((px, x), v9) ∧
      native.Verifier.impl.succ v9 x = ok (sx, v10) ∧
      native.Verifier.app2 v10 ble sx zero = ok (sz, v11) ∧
      native.Verifier.holds v11 (Array.to_slice (Array.make 1#usize [(px, nat)])) b sz no = ok (some (), v12) ∧
      native.Verifier.succ_succ v12 ble b = ok (some (), v13) ∧
      native.Verifier.congruence v13 ble b = ok (some (), out) := by
  unfold native.Verifier.ble at call
  obtain ⟨⟨nat, v1⟩, hnat, call⟩ := bind_eq_ok call
  obtain ⟨opt, hbn, call⟩ := bind_eq_ok call
  rcases opt with _ | bn
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨b, v2⟩, hb, call⟩ := bind_eq_ok call
  obtain ⟨⟨opt, v3⟩, hyes, call⟩ := bind_eq_ok call
  rcases opt with _ | yes
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨opt, v4⟩, hno, call⟩ := bind_eq_ok call
  rcases opt with _ | no
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨zero, v5⟩, hz, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨py, y⟩, v6⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨zy, v7⟩, hzy, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨accept, v8⟩, hzyCheck, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨px, x⟩, v9⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨sx, v10⟩, hsx, call⟩ := bind_eq_ok call
  obtain ⟨⟨sz, v11⟩, hsz, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accept, v12⟩, hszCheck, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accept, v13⟩, hss, call⟩ := bind_eq_ok call
  rcases accept with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨nat, v1, bn, b, v2, yes, v3, no, v4, zero, v5, py, y, v6, zy, v7, v8, px, x, v9, sx, v10, sz, v11, v12, v13,
    hnat, hbn, hb, hyes, hno, hz, hy, hzy, hzyCheck, hx, hsx, hsz, hszCheck, hss, call⟩

end Layered.Check
