import Layered.Check.Iter
import LeapRefinement.Image.DirCounts

/-!
# The directory checks of the fresh branch's stream

The hints loop writes two words per hint entry to the hints section and, at its end, the hint
table (`hints_loop_count`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Image

namespace Layered.Check

variable {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W} {abs : W → FileSink}

theorem hints_loop_count (hs : SinkFollows wi si abs) (total : U32) (entries : alloc.vec.Vec (U32 × U64 × U32)) :
    ∀ (iter : core.slice.iter.Iter (U32 × U64 × U32)) (out : flat.writer.Writer W) (buf : alloc.vec.Vec U32)
      out' (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      snapshot.encode.write_hints_fresh_loop1 wi si iter out total entries buf = Result.ok (.Ok (), out') →
      ∃ done' cur' ws val, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ flat.HINTS.val - 1 → j ≠ flat.HINT_TABLE.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (flat.HINTS.val - 1)).length =
          (secView done cur (flat.HINTS.val - 1)).length + 4 * buf.val.length + 8 * (sliceRest iter).length ∧
        secView done' cur' (flat.HINT_TABLE.val - 1) =
          secView done cur (flat.HINT_TABLE.val - 1) ++ leBytes32 (ws ++ [val]) ∧
        ws.length = total.val ∧ val.val = entries.val.length := by
  partial_induct snapshot.encode.write_hints_fresh_loop1
  intro f ih iter out buf out' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnx
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho; simp at ho
    rw [hnil]
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    -- the flushed hints
    have h1 : (∃ out1 d1 c1, s1 = Sum.inl out1 ∧ WriterAt abs out1 d1 c1 ∧
        (∀ j, j ≠ flat.HINTS.val - 1 → secView d1 c1 j = secView done cur j) ∧
        (secView d1 c1 (flat.HINTS.val - 1)).length = (secView done cur (flat.HINTS.val - 1)).length + 4 * buf.val.length) ∨
        (∃ e rest, s1 = Sum.inr (.Err e, rest)) := by
      split at hs1
      · rename_i hemp
        cases Result.ok_injective hs1
        have : buf.val = [] := List.isEmpty_iff.mp hemp
        exact Or.inl ⟨out, done, cur, rfl, hx, fun _ _ => rfl, by simp [this]⟩
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          simp only at hs1
          cases u
          cases Result.ok_injective hs1
          obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
          refine Or.inl ⟨out1, d1, c1, rfl, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
          rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length]
          simp [alloc.vec.Vec.deref, Slice.from_val]
        | Err e =>
          simp only at hs1
          exact Or.inr ⟨_, _, (Result.ok_injective hs1).symm⟩
    rcases h1 with ⟨out1, d1, c1, rfl, hx1, ho1, hl1⟩ | ⟨e, rest, rfl⟩
    · simp only at h
      obtain ⟨⟨r, out2, c⟩, hst, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Ok val =>
        simp only at h
        obtain ⟨ei, cv⟩ := c
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨lv, hlv, h⟩ := bind_eq_ok h
          split at h
          · rename_i hlveq
            have hh := Result.ok_injective h
            simp only [Prod.mk.injEq] at hh
            obtain ⟨-, rfl⟩ := hh
            unfold snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3 at hst
            simp only at hst
            obtain ⟨⟨r', o', back'⟩, hl, hst⟩ := bind_eq_ok hst
            have hh2 := Result.ok_injective hst
            simp only [Prod.mk.injEq] at hh2
            obtain ⟨rfl, rfl, -⟩ := hh2
            obtain ⟨d2, c2, ws, hx2, ho2, hv2, hlw⟩ := hint_table_loop_count hs _ _ _ _ _ _ _ _ _ _ _ hx1 hl
            refine ⟨d2, c2, ws, val, hx2, fun j h1 h2 => by rw [ho2 j h2, ho1 j h1], ?_, ?_, ?_, ?_⟩
            · rw [ho2 _ (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hl1]; simp
            · rw [hv2, ho1 _ (by simp [sec_HINTS_val, sec_HINT_TABLE_val])]
              simp [alloc.vec.Vec.with_capacity]
            · rw [hlw]; simp
            · simp only [lift] at hlv
              cases Result.ok_injective hlv
              have := congrArg UScalar.val hlveq
              have hc : (UScalar.cast UScalarTy.Usize val).val = val.val := by
                rw [UScalar.cast_val_eq]
                apply Nat.mod_eq_of_lt
                have := val.hBounds
                have h32 : 2 ^ UScalarTy.U32.numBits ≤ 2 ^ UScalarTy.Usize.numBits :=
                  Nat.pow_le_pow_right (by decide) (by
                    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
                omega
              rw [hc] at this
              simpa [alloc.vec.Vec.len] using this
          · obtain ⟨_, -, h⟩ := bind_eq_ok h; exact absurd h (by simp)
        · obtain ⟨_, -, h⟩ := bind_eq_ok h; exact absurd h (by simp)
      | Err e =>
        simp only at h
        exact absurd (Result.ok_injective h) (by simp)
    · simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some t =>
    have hcons : sliceRest iter = t :: sliceRest iter1 := by
      rw [hrest]
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons y ys => rw [hr] at ho; simp at ho; subst ho; rfl
    obtain ⟨_, hash, id⟩ := t
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨buf1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨buf2, hb2, h⟩ := bind_eq_ok h
    have hl2 : buf2.val.length = buf.val.length + 2 := by
      rw [Leap.Refinement.Models.vec_push_val hb2, Leap.Refinement.Models.vec_push_val hb1]; simp
    rw [hcons, List.length_cons]
    split at h
    · obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Ok u =>
        simp only at h
        obtain ⟨buf3, hb3, h⟩ := bind_eq_ok h
        simp only [alloc.vec.Vec.clear] at hb3
        cases Result.ok_injective hb3
        cases u
        obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
        obtain ⟨d2, c2, ws, val, hx2, ho2, hn2, hv2, hlw, hval⟩ := ih _ _ _ _ _ _ hx1 h
        refine ⟨d2, c2, ws, val, hx2, fun j h1 h2 => by rw [ho2 j h1 h2, hv1 j, ite_eq_right h1], ?_, ?_, hlw, hval⟩
        · rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length]
          simp [alloc.vec.Vec.deref, Slice.from_val, hl2]
          omega
        · rw [hv2, hv1, ite_eq_right (by simp [sec_HINTS_val, sec_HINT_TABLE_val])]
      | Err e =>
        simp only at h
        exact absurd (Result.ok_injective h) (by simp)
    · obtain ⟨d2, c2, ws, val, hx2, ho2, hn2, hv2, hlw, hval⟩ := ih _ _ _ _ _ _ hx h
      refine ⟨d2, c2, ws, val, hx2, ho2, ?_, hv2, hlw, hval⟩
      rw [hn2, hl2]
      omega

/-- The fresh hint writer: eight bytes per hint entry to the hints section, and a hint table of one
offset per key and the final offset, which is the number of entries. -/
theorem hints_fresh_count (hs : SinkFollows wi si abs) {inp : parse.Input} {nc nn tk : U32}
    {out out' : flat.writer.Writer W} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_hints_fresh wi si out inp nc nn tk = Result.ok (.Ok (), out')) :
    ∃ done' cur' ws val, WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.HINTS.val - 1 → j ≠ flat.HINT_TABLE.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.HINTS.val - 1)).length = (secView done cur (flat.HINTS.val - 1)).length + 8 * val.val ∧
      secView done' cur' (flat.HINT_TABLE.val - 1) =
        secView done cur (flat.HINT_TABLE.val - 1) ++ leBytes32 (ws ++ [val]) ∧
      ws.length = tk.val := by
  unfold snapshot.encode.write_hints_fresh at h
  iterate 10 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s1, back⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s2, -, h⟩ := bind_eq_ok h
  obtain ⟨iter1, hit, h⟩ := bind_eq_ok h
  have hrest : sliceRest iter1 = (back s2).val := by
    simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter] at hit
    unfold core.slice.Slice.iter at hit
    cases Result.ok_injective hit
    simp [sliceRest]
    rfl
  obtain ⟨d1, c1, ws, val, hx1, ho1, hn1, hv1, hlw, hval⟩ := hints_loop_count hs _ _ _ _ _ _ _ _ hx h
  refine ⟨d1, c1, ws, val, hx1, ho1, ?_, hv1, hlw⟩
  rw [hn1, hrest, ← hval]
  simp [alloc.vec.Vec.with_capacity]

end Layered.Check
