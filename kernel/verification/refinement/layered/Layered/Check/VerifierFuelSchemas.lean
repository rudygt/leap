import Kernel.Funs
import LeapRefinement.Fixpoint

/-! The three fuel bounds and the decidability checks used in division and modulo. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_fuel_schemas_calls {v out : native.Verifier} {f : native.Fuel}
    (call : native.Verifier.fuel_schemas v f = ok (some (), out)) :
    ∃ nat v1 prop v2 px x v3 pfuel fuel v4 bound v5 v6 py y v7 selfProof v8 sy v9 selfBound v10 v11 pb b v12 phy
      hy v13 pk k v14 pa a v15 ph h v16 phle hle v17 one v18 positive v19 sk v20 indBound v21 leBA v22 fuelProof
      v23 diff v24 nextBound v25,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.prop v1 = ok (prop, v2) ∧
      native.Verifier.hole v2 = ok ((px, x), v3) ∧
      native.Verifier.hole v3 = ok ((pfuel, fuel), v4) ∧
      native.Verifier.lt v4 f x fuel = ok (bound, v5) ∧
      native.Verifier.holds v5 (Array.to_slice (Array.make 2#usize [(px, nat), (pfuel, nat)])) prop bound bound =
        ok (some (), v6) ∧
      native.Verifier.hole v6 = ok ((py, y), v7) ∧
      native.Verifier.lt_succ_self v7 f y = ok (selfProof, v8) ∧
      native.Verifier.impl.succ v8 y = ok (sy, v9) ∧
      native.Verifier.le v9 f sy sy = ok (selfBound, v10) ∧
      native.Verifier.holds v10 (Array.to_slice (Array.make 1#usize [(py, nat)])) selfBound selfProof selfProof =
        ok (some (), v11) ∧
      native.Verifier.hole v11 = ok ((pb, b), v12) ∧
      native.Verifier.hole v12 = ok ((phy, hy), v13) ∧
      native.Verifier.hole v13 = ok ((pk, k), v14) ∧
      native.Verifier.hole v14 = ok ((pa, a), v15) ∧
      native.Verifier.hole v15 = ok ((ph, h), v16) ∧
      native.Verifier.hole v16 = ok ((phle, hle), v17) ∧
      native.Verifier.lit v17 1#u32 = ok (one, v18) ∧
      native.Verifier.le v18 f one b = ok (positive, v19) ∧
      native.Verifier.impl.succ v19 k = ok (sk, v20) ∧
      native.Verifier.lt v20 f a sk = ok (indBound, v21) ∧
      native.Verifier.le v21 f b a = ok (leBA, v22) ∧
      native.Verifier.fuel_lemma v22 f (Array.make 6#usize [a, b, k, hy, hle, h]) = ok (fuelProof, v23) ∧
      native.Verifier.app2 v23 f.sub a b = ok (diff, v24) ∧
      native.Verifier.lt v24 f diff k = ok (nextBound, v25) ∧
      native.Verifier.holds v25 (Array.to_slice (Array.make 6#usize
        [(pb, nat), (phy, positive), (pk, nat), (pa, nat), (ph, indBound), (phle, leBA)]))
        nextBound fuelProof fuelProof = ok (some (), out) := by
  unfold native.Verifier.fuel_schemas at call
  obtain ⟨⟨nat, v1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨⟨prop, v2⟩, h2, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px, x⟩, v3⟩, h3, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨pfuel, fuel⟩, v4⟩, h4, call⟩ := bind_eq_ok call
  obtain ⟨⟨bound, v5⟩, h5, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨accepted, v6⟩, h6, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨py, y⟩, v7⟩, h7, call⟩ := bind_eq_ok call
  obtain ⟨⟨selfProof, v8⟩, h8, call⟩ := bind_eq_ok call
  obtain ⟨⟨sy, v9⟩, h9, call⟩ := bind_eq_ok call
  obtain ⟨⟨selfBound, v10⟩, h10, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accepted, v11⟩, h11, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨pb, b⟩, v12⟩, h12, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨phy, hy⟩, v13⟩, h13, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨pk, k⟩, v14⟩, h14, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨pa, a⟩, v15⟩, h15, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨ph, h⟩, v16⟩, h16, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨phle, hle⟩, v17⟩, h17, call⟩ := bind_eq_ok call
  obtain ⟨⟨one, v18⟩, h18, call⟩ := bind_eq_ok call
  obtain ⟨⟨positive, v19⟩, h19, call⟩ := bind_eq_ok call
  obtain ⟨⟨sk, v20⟩, h20, call⟩ := bind_eq_ok call
  obtain ⟨⟨indBound, v21⟩, h21, call⟩ := bind_eq_ok call
  obtain ⟨⟨leBA, v22⟩, h22, call⟩ := bind_eq_ok call
  obtain ⟨⟨fuelProof, v23⟩, h23, call⟩ := bind_eq_ok call
  obtain ⟨⟨diff, v24⟩, h24, call⟩ := bind_eq_ok call
  obtain ⟨⟨nextBound, v25⟩, h25, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  exact ⟨nat, v1, prop, v2, px, x, v3, pfuel, fuel, v4, bound, v5, v6, py, y, v7, selfProof, v8, sy, v9, selfBound,
    v10, v11, pb, b, v12, phy, hy, v13, pk, k, v14, pa, a, v15, ph, h, v16, phle, hle, v17, one, v18, positive, v19,
    sk, v20, indBound, v21, leBA, v22, fuelProof, v23, diff, v24, nextBound, v25, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, call⟩

theorem verifier_decides_calls {v out : native.Verifier} {l : native.Logic} {rel : native.Relation} {d op : U32}
    (call : native.Verifier.decides v l rel d op = ok (some (), out)) :
    ∃ nat v1 prop v2 py y v3 px x v4 p v5 v6 py1 y1 v7 px1 x1 v8 p1 v9 d1 v10 b1 v11 r1 v12 rhs v13 ty1 v14 v15
      py2 y2 v16 px2 x2 v17 p2 v18 d2 v19 b2 v20 r2 v21 ty2 v22,
      native.Verifier.impl.nat v = ok (nat, v1) ∧
      native.Verifier.prop v1 = ok (prop, v2) ∧
      native.Verifier.hole v2 = ok ((py, y), v3) ∧
      native.Verifier.hole v3 = ok ((px, x), v4) ∧
      native.Verifier.relation v4 rel y x = ok (p, v5) ∧
      native.Verifier.holds v5 (Array.to_slice (Array.make 2#usize [(py, nat), (px, nat)])) prop p p = ok (some (), v6) ∧
      native.Verifier.hole v6 = ok ((py1, y1), v7) ∧
      native.Verifier.hole v7 = ok ((px1, x1), v8) ∧
      native.Verifier.relation v8 rel y1 x1 = ok (p1, v9) ∧
      native.Verifier.app2 v9 d y1 x1 = ok (d1, v10) ∧
      native.Verifier.app2 v10 op y1 x1 = ok (b1, v11) ∧
      native.Verifier.reflects_decide v11 l p1 d1 = ok (r1, v12) ∧
      native.Verifier.intro v12 l p1 b1 r1 = ok (rhs, v13) ∧
      native.Verifier.decidable v13 l p1 = ok (ty1, v14) ∧
      native.Verifier.holds v14 (Array.to_slice (Array.make 2#usize [(py1, nat), (px1, nat)])) ty1 d1 rhs = ok (some (), v15)
        ∧
      native.Verifier.hole v15 = ok ((py2, y2), v16) ∧
      native.Verifier.hole v16 = ok ((px2, x2), v17) ∧
      native.Verifier.relation v17 rel y2 x2 = ok (p2, v18) ∧
      native.Verifier.app2 v18 d y2 x2 = ok (d2, v19) ∧
      native.Verifier.app2 v19 op y2 x2 = ok (b2, v20) ∧
      native.Verifier.reflects_decide v20 l p2 d2 = ok (r2, v21) ∧
      native.Verifier.reflects v21 l b2 p2 = ok (ty2, v22) ∧
      native.Verifier.holds v22 (Array.to_slice (Array.make 2#usize [(py2, nat), (px2, nat)])) ty2 r2 r2 = ok (some (), out)
        := by
  unfold native.Verifier.decides at call
  obtain ⟨⟨nat, v1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨⟨prop, v2⟩, h2, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨py, y⟩, v3⟩, h3, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px, x⟩, v4⟩, h4, call⟩ := bind_eq_ok call
  obtain ⟨⟨p, v5⟩, h5, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair, lift, bind_ok] at call
  obtain ⟨⟨accepted, v6⟩, h6, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨py1, y1⟩, v7⟩, h7, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px1, x1⟩, v8⟩, h8, call⟩ := bind_eq_ok call
  obtain ⟨⟨p1, v9⟩, h9, call⟩ := bind_eq_ok call
  obtain ⟨⟨d1, v10⟩, h10, call⟩ := bind_eq_ok call
  obtain ⟨⟨b1, v11⟩, h11, call⟩ := bind_eq_ok call
  obtain ⟨⟨r1, v12⟩, h12, call⟩ := bind_eq_ok call
  obtain ⟨⟨rhs, v13⟩, h13, call⟩ := bind_eq_ok call
  obtain ⟨⟨ty1, v14⟩, h14, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨accepted, v15⟩, h15, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨⟨py2, y2⟩, v16⟩, h16, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px2, x2⟩, v17⟩, h17, call⟩ := bind_eq_ok call
  obtain ⟨⟨p2, v18⟩, h18, call⟩ := bind_eq_ok call
  obtain ⟨⟨d2, v19⟩, h19, call⟩ := bind_eq_ok call
  obtain ⟨⟨b2, v20⟩, h20, call⟩ := bind_eq_ok call
  obtain ⟨⟨r2, v21⟩, h21, call⟩ := bind_eq_ok call
  obtain ⟨⟨ty2, v22⟩, h22, call⟩ := bind_eq_ok call
  simp only [uncurry_apply_pair] at call
  exact ⟨nat, v1, prop, v2, py, y, v3, px, x, v4, p, v5, v6, py1, y1, v7, px1, x1, v8, p1, v9, d1, v10, b1, v11, r1,
    v12, rhs, v13, ty1, v14, v15, py2, y2, v16, px2, x2, v17, p2, v18, d2, v19, b2, v20, r2, v21, ty2, v22, h1, h2,
    h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, call⟩

theorem verifier_decides_le_calls {v out : native.Verifier} {l : native.Logic} {f : native.Fuel}
    {c : native.Closure} (call : native.Verifier.decides_le v l f c = ok (some (), out)) :
    ∃ ble next, native.Closure.get c (toStr "Nat.ble") = ok (some ble) ∧
      native.Verifier.decides v l (.Le f) f.dec_le ble = ok (some (), next) ∧
      native.Verifier.dite_schemas next l = ok (some (), out) := by
  unfold native.Verifier.decides_le at call
  obtain ⟨found, lookup, call⟩ := bind_eq_ok call
  rcases found with _ | ble
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, next⟩, checked, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨ble, next, lookup, checked, call⟩

end Layered.Check
