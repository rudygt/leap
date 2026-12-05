import Layered.Check.VerifierHolds

/-! Schema calls made by the native addition verifier and its shared base and congruence checks. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_base_calls {v out : native.Verifier} {op : U32} {rhs : Option U32}
    (call : native.Verifier.base v op rhs = ok (some (), out)) :
    ∃ nat v1 px x v2 zero v3 lhs v4,
      native.Verifier.impl.nat v = ok (nat, v1) ∧ native.Verifier.hole v1 = ok ((px, x), v2) ∧
      native.Verifier.impl.zero v2 = ok (zero, v3) ∧ native.Verifier.app2 v3 op x zero = ok (lhs, v4) ∧
      match rhs with
      | none => native.Verifier.holds v4 (Array.to_slice (Array.make 1#usize [(px, nat)])) nat lhs x = ok (some (), out)
      | some k => ∃ r v5, native.Verifier.lit v4 k = ok (r, v5) ∧
          native.Verifier.holds v5 (Array.to_slice (Array.make 1#usize [(px, nat)])) nat lhs r = ok (some (), out) := by
  unfold native.Verifier.base at call
  obtain ⟨⟨nat, v1⟩, hn, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px, x⟩, v2⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨zero, v3⟩, hz, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, v4⟩, hl, call⟩ := bind_eq_ok call
  refine ⟨nat, v1, px, x, v2, zero, v3, lhs, v4, hn, hx, hz, hl, ?_⟩
  cases rhs with
  | none => simpa only [uncurry_apply_pair, lift, bind_ok] using call
  | some k =>
    obtain ⟨⟨r, v5⟩, hr, call⟩ := bind_eq_ok call
    exact ⟨r, v5, hr, by simpa only [uncurry_apply_pair, lift, bind_ok] using call⟩

theorem verifier_congruence_calls {v out : native.Verifier} {f ty : U32}
    (call : native.Verifier.congruence v f ty = ok (some (), out)) :
    ∃ nat v1 px x v2 py y v3 e built,
      native.Verifier.impl.nat v = ok (nat, v1) ∧ native.Verifier.hole v1 = ok ((px, x), v2) ∧
      native.Verifier.hole v2 = ok ((py, y), v3) ∧ native.Verifier.app2 v3 f x y = ok (e, built) ∧
      native.Verifier.holds built (Array.to_slice (Array.make 2#usize [(px, nat), (py, nat)])) ty e e = ok (some (), out) := by
  unfold native.Verifier.congruence at call
  obtain ⟨⟨nat, v1⟩, hn, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px, x⟩, v2⟩, hx, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨py, y⟩, v3⟩, hy, call⟩ := bind_eq_ok call
  obtain ⟨⟨e, built⟩, he, call⟩ := bind_eq_ok call
  exact ⟨nat, v1, px, x, v2, py, y, v3, e, built, hn, hx, hy, he, by simpa only [uncurry_apply_pair, lift, bind_ok, native.Verifier.typed] using call⟩

/-- Addition checks the zero equation, the successor equation, application of the operation,
and application of the successor, in that order. -/
theorem verifier_add_calls {v out : native.Verifier} {add : U32}
    (call : native.Verifier.add v add = ok (some (), out)) :
    ∃ nat v1 v2 px x v3 py y v4 sy v5 lhs v6 xy v7 rhs v8 v9 v10 p x1 v11 sx v12,
      native.Verifier.impl.nat v = ok (nat, v1) ∧ native.Verifier.base v1 add none = ok (some (), v2) ∧
      native.Verifier.hole v2 = ok ((px, x), v3) ∧ native.Verifier.hole v3 = ok ((py, y), v4) ∧
      native.Verifier.impl.succ v4 y = ok (sy, v5) ∧ native.Verifier.app2 v5 add x sy = ok (lhs, v6) ∧
      native.Verifier.app2 v6 add x y = ok (xy, v7) ∧ native.Verifier.impl.succ v7 xy = ok (rhs, v8) ∧
      native.Verifier.holds v8 (Array.to_slice (Array.make 2#usize [(px, nat), (py, nat)])) nat lhs rhs = ok (some (), v9) ∧
      native.Verifier.congruence v9 add nat = ok (some (), v10) ∧ native.Verifier.hole v10 = ok ((p, x1), v11) ∧
      native.Verifier.impl.succ v11 x1 = ok (sx, v12) ∧
      native.Verifier.holds v12 (Array.to_slice (Array.make 1#usize [(p, nat)])) nat sx sx = ok (some (), out) := by
  unfold native.Verifier.add at call
  obtain ⟨⟨nat, v1⟩, hn, call⟩ := bind_eq_ok call
  obtain ⟨⟨yes, v2⟩, hb, call⟩ := bind_eq_ok call
  cases yes with
  | none => exact nomatch Result.ok_injective call
  | some u =>
    cases u
    obtain ⟨⟨⟨px, x⟩, v3⟩, hx, call⟩ := bind_eq_ok call
    obtain ⟨⟨⟨py, y⟩, v4⟩, hy, call⟩ := bind_eq_ok call
    obtain ⟨⟨sy, v5⟩, hs, call⟩ := bind_eq_ok call
    obtain ⟨⟨lhs, v6⟩, hl, call⟩ := bind_eq_ok call
    obtain ⟨⟨xy, v7⟩, hxy, call⟩ := bind_eq_ok call
    obtain ⟨⟨rhs, v8⟩, hr, call⟩ := bind_eq_ok call
    simp only [lift, bind_ok] at call
    obtain ⟨⟨yes, v9⟩, hholds, call⟩ := bind_eq_ok call
    cases yes with
    | none => exact nomatch Result.ok_injective call
    | some u =>
      cases u
      obtain ⟨⟨yes, v10⟩, hc, call⟩ := bind_eq_ok call
      cases yes with
      | none => exact nomatch Result.ok_injective call
      | some u =>
        cases u
        obtain ⟨⟨⟨p, x1⟩, v11⟩, hh, call⟩ := bind_eq_ok call
        obtain ⟨⟨sx, v12⟩, hsucc, call⟩ := bind_eq_ok call
        exact ⟨nat, v1, v2, px, x, v3, py, y, v4, sy, v5, lhs, v6, xy, v7, rhs, v8, v9, v10,
          p, x1, v11, sx, v12, hn, hb, hx, hy, hs, hl, hxy, hr, hholds, hc, hh, hsucc, call⟩

end Layered.Check
