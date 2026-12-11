import Layered.Check.Iter
import LeapRefinement.Image.DirCounts
import LeapRefinement.Image.FreshProof
import LeapRefinement.Terms.Arena

/-!
# The directory checks of the fresh branch's stream

`encode_dir_checks` proves `EncodeDirChecks`: the stream the fresh branch of `encode` writes passes
the loader's checks on its directory. The hints loop writes two words per hint entry to the hints
section and, at its end, the hint table (`hints_loop_count`); a table holds at most `u32::MAX`
hashes (`table_length_bound`). The stream's bytes determine its directory (`streamDir_of_stream`),
so every reading of the finished file as a header and twenty sections gives the directory of the
writer's own sections, whose counts come from the section counts of each writer.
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

/-- Every index a table enumerates becomes a one-based `u32` slot id: with entries left, the
enumerated count plus the remaining entries is at most `u32::MAX`. -/
theorem table_loop_bound (cap : Usize) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (slots v : alloc.vec.Vec U64),
      storage.table_loop0 it cap slots = Result.ok v → sliceRest it.iter ≠ [] →
      it.count.val + (sliceRest it.iter).length ≤ 2 ^ 32 - 1 := by
  partial_induct storage.table_loop0
  intro f ih it slots v h hne
  obtain ⟨⟨o, it1⟩, hnx, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnx
  obtain ⟨⟨o0, iter'⟩, hn0, hnx⟩ := bind_eq_ok hnx
  obtain ⟨ho, hrest⟩ := slice_next_rest hn0
  cases o0 with
  | none =>
    cases hr : sliceRest it.iter with
    | nil => exact absurd hr hne
    | cons _ _ => rw [hr] at ho; simp at ho
  | some a =>
    obtain ⟨c', hc', hnx⟩ := bind_eq_ok hnx
    cases Result.ok_injective hnx
    simp only at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = it.count.val := by
      unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at hr
      split at hr
      · next hle =>
        cases Result.ok_injective hr
        simp only [core.result.Result.expect] at hi1
        cases Result.ok_injective hi1
        rw [UScalar.cast_val_eq]
        simp only [UScalar.max, UScalarTy.numBits] at hle ⊢
        exact Nat.mod_eq_of_lt (by omega)
      · cases Result.ok_injective hr
        simp [core.result.Result.expect] at hi1
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨id, hid, h⟩ := bind_eq_ok h
    have hsp := U32.checked_add_bv_spec i1 1#u32
    simp only [lift] at ho1
    cases Result.ok_injective ho1
    cases hca : U32.checked_add i1 1#u32 with
    | none => rw [hca] at hid; simp [core.option.Option.expect, ofOption] at hid
    | some z =>
      rw [hca] at hsp
      obtain ⟨hle, -⟩ := hsp
      have hlt : it.count.val + 1 ≤ 2 ^ 32 - 1 := by
        rw [← hi1v]; scalar_tac
      have hcv : c'.val = it.count.val + 1 := by
        have := Usize.add_spec (x := it.count) (y := 1#usize) (by scalar_tac)
        rw [hc', WP.spec_ok] at this
        simpa using this
      cases hr2 : sliceRest it.iter with
      | nil => exact absurd hr2 hne
      | cons y ys =>
        have hrest' : sliceRest iter' = ys := by rw [hrest, hr2]; rfl
        simp only [List.length_cons]
        by_cases hys : ys = []
        · subst hys; simp; omega
        · iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨xx, bk⟩, -, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          have := ih _ _ _ h (by simp only; rw [hrest']; exact hys)
          simp only [hrest'] at this
          rw [hcv] at this
          omega

/-- A table holds at most `u32::MAX` hashes. -/
theorem table_length_bound {hashes : Slice U32} {v : alloc.vec.Vec U64} (h : storage.table hashes = Result.ok v) :
    hashes.val.length ≤ 2 ^ 32 - 1 := by
  cases hl : hashes.val with
  | nil => simp
  | cons x xs =>
    rw [← hl]
    unfold storage.table at h
    iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at hit
    cases Result.ok_injective hit
    simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] at hen
    cases Result.ok_injective hen
    have := table_loop_bound _ _ _ _ h (by simp [sliceRest, hl])
    simpa [sliceRest] using this

/-- The declaration count word of a finished stream's header, read back. -/
theorem stream_count_read (fp : U64) (source : U64 × U64) (count : U64) (secs : List (List U8))
    (hmax : (streamOf fp source count secs).length ≤ Usize.max) :
    leNat (bytesOfL (streamOf fp source count secs)) 64 8 = some count.val := by
  have e : streamOf fp source count secs =
      (flat.MAGIC.val ++ (core.num.U64.to_le_bytes flat.VERSION).val ++ flat.HASH.val) ++
        leBytes64 [fp, source.1, source.2, count, u64of 20, (secLens secs).foldl alignStep (u64of 728)] ++
        (leBytes64 (dirWords (secLens secs) 0 (u64of 728)) ++ writerBody secs List.nil) := by
    rw [streamOf_eq]; simp only [headerFront, List.append_assoc]
  have hA : (flat.MAGIC.val ++ (core.num.U64.to_le_bytes flat.VERSION).val ++ flat.HASH.val).length = 40 := by
    have h := headerFront_length fp source count (secLens secs)
    simp only [headerFront, List.length_append, leBytes64_length, List.length_cons, List.length_nil] at h
    simp only [List.length_append]
    omega
  rw [e] at hmax ⊢
  have := word_in _ _ _ 3 (by simp) hmax
  rw [hA] at this
  exact this

/-- The record count and the offset the header's directory gives section `i`, read back. -/
theorem stream_entry_reads (fp : U64) (source : U64 × U64) (count : U64) (secs : List (List U8))
    (h20 : secs.length = 20) (hmax : (streamOf fp source count secs).length ≤ Usize.max) (i : Nat) (hi : i < 20) :
    leNat (bytesOfL (streamOf fp source count secs)) (88 + 32 * i + 8 * 2) 8 =
        some ((secs.getD i List.nil).length / widths.getD i 0) ∧
      leNat (bytesOfL (streamOf fp source count secs)) (88 + 32 * i + 8 * 3) 8 = some (natOff secs i) := by
  have hlen := streamOf_length fp source count secs h20
  have hb : natOff secs 20 < 2 ^ 64 := by have := usize_max_lt; omega
  have hsi : i < secs.length := by omega
  obtain ⟨-, -, h3, h4⟩ := dirWords_get (secLens secs) 0 (u64of 728) i (by simp [secLens, h20]; omega)
  have w3 := entry_word fp source count secs h20 hmax i 2 hi (by decide) _ h3
  have w4 := entry_word fp source count secs h20 hmax i 3 hi (by decide) _ h4
  have hle := natOff_mono secs (show i + 1 ≤ 20 by omega)
  rw [natOff_succ secs i hsi] at hle
  have hsec : secs[i].length ≤ natOff secs 20 := by simp only [alignUp8, alignDown8] at hle; omega
  have hli : ((secLens secs)[i]!).val = secs[i].length := by
    simp only [secLens, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hsi,
      Option.map_some, Option.getD_some, u64of_val]
    exact Nat.mod_eq_of_lt (by omega)
  have v3 : (u64of ((secLens secs)[i]!.val / widths.getD (0 + i) 0)).val = secs[i].length / widths.getD i 0 := by
    rw [u64of_val, hli, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by have := Nat.div_le_self secs[i].length (widths.getD i 0); omega)
  rw [v3] at w3
  rw [offAt_val secs h20 hb i (by omega)] at w4
  have hg : secs.getD i List.nil = secs[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi, Option.getD_some]
  rw [hg]
  exact ⟨w3, w4⟩

/-- A finished stream's bytes determine its directory: two readings of the same bytes as a header
and twenty sections give the same counts and offsets. -/
theorem streamDir_of_stream {fp : U64} {source : U64 × U64} {c c' : U64} {secs secs' : List (List U8)}
    (h20 : secs.length = 20) (h20' : secs'.length = 20)
    (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    (he : streamOf fp source c' secs' = streamOf fp source c secs) :
    streamDir c'.val secs' = streamDir c.val secs := by
  have hmax' : (streamOf fp source c' secs').length ≤ Usize.max := by rw [he]; exact hmax
  have hc := stream_count_read fp source c' secs' hmax'
  rw [he, stream_count_read fp source c secs hmax] at hc
  have hcv : c'.val = c.val := (Option.some.inj hc).symm
  have hr : ∀ i, i < 20 → (secs'.getD i List.nil).length / widths.getD i 0 =
      (secs.getD i List.nil).length / widths.getD i 0 ∧ natOff secs' i = natOff secs i := by
    intro i hi
    obtain ⟨a1, a2⟩ := stream_entry_reads fp source c' secs' h20' hmax' i hi
    obtain ⟨b1, b2⟩ := stream_entry_reads fp source c secs h20 hmax i hi
    rw [he, b1] at a1
    rw [he, b2] at a2
    exact ⟨(Option.some.inj a1).symm, (Option.some.inj a2).symm⟩
  unfold streamDir
  rw [hcv]
  congr 1
  · exact List.map_congr_left (fun i hi => (hr i (List.mem_range.mp hi)).1)
  · exact List.map_congr_left (fun i hi => (hr i (List.mem_range.mp hi)).2)

/-- A checked sum of two `u32` values that `expect` unwraps. -/
theorem checked_add_expect {a b z : U32} {o : Option U32} {m : Str}
    (ho : lift (U32.checked_add a b) = Result.ok o) (he : core.option.Option.expect o m = Result.ok z) :
    z.val = a.val + b.val ∧ a.val + b.val ≤ 2 ^ 32 - 1 := by
  simp only [lift] at ho
  have ho' := Result.ok_injective ho
  unfold core.option.Option.expect at he
  have hsp := U32.checked_add_bv_spec a b
  rw [ho'] at hsp
  cases o with
  | none => simp [ofOption] at he
  | some x =>
    simp only [ofOption] at he
    cases Result.ok_injective he
    refine ⟨hsp.2.1, ?_⟩
    have := hsp.1
    scalar_tac

/-- The loader's count relations from the section counts the fresh branch writes. -/
theorem countsOK_of {c : Nat → Nat} (nP nE nA nW nNat nStr nFB tn decls nL : Nat)
    (h1 : c 1 = nP) (h2 : c 2 = nE) (hE : nE ≤ 2 ^ 32 - 1) (h3 : c 3 = nA) (hA : nA < 2 ^ 31)
    (h4 : c 4 = nW) (hW : nW < 2 ^ 31 - 1) (h5 : c 5 = nNat) (hNat : nNat ≤ 2 ^ 32 - 1) (h6 : c 6 = nStr)
    (hStr : nStr ≤ 2 ^ 32 - 1) (h19 : c 19 = nFB) (hFB : nFB ≤ nP) (h17 : c 17 = tn) (h8 : c 8 = tn)
    (h7 : c 7 = nL) (hL : 0 < nL) (hLb : nL ≤ 2 ^ 32 - 1) (hS : 0 < tn) (h9 : c 9 = decls) (hD : decls ≤ tn)
    (hk : nP + tn + 1 ≤ 2 ^ 32 - 1) :
    countsOK c (2 ^ 32 - 1) = true := by
  unfold countsOK
  simp only [EXTRA, LEVEL_ARGS, WIDE_MASKS, NATS, STRS, FREE_BOUNDS, PACKED_NODES, DECL_INDEX, NAMES, LEVELS,
    DECLS, h1, h2, h3, h4, h5, h6, h19, h17, h8, h7, h9, decide_eq_true_eq, true_and]
  omega

theorem encode_dir_checks : EncodeDirChecks := by
  intro W wi si abs input source w0 w fp hs hfp hok hbase h hbP hbE hbA hbW hbNat hbStr hbL hbS hL0 hS0 c secs
    h20' hbytes
  unfold snapshot.encode.encode at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok x0 =>
  have hx0 := writer_new hs hr0
  try simp only at h
  obtain ⟨bimg, hb, h⟩ := bind_eq_ok h
  rw [hbase] at hb
  cases Result.ok_injective hb
  try simp only at h
  obtain ⟨pool0, hp0, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, x1⟩, h1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok fv =>
  try simp only at h
  obtain ⟨fnames, fbounds⟩ := fv
  try simp only at h
  obtain ⟨⟨r2, x2⟩, h2, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u2 =>
  try simp only at h
  obtain ⟨⟨r3, x3⟩, h3, h⟩ := bind_eq_ok h
  cases r3 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u3 =>
  try simp only at h
  obtain ⟨⟨r4, x4⟩, h4, h⟩ := bind_eq_ok h
  cases r4 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u4 =>
  try simp only at h
  obtain ⟨⟨r5, x5, pool1⟩, h5, h⟩ := bind_eq_ok h
  cases r5 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u5 =>
  try simp only at h
  obtain ⟨⟨r6, x6, pool2⟩, h6, h⟩ := bind_eq_ok h
  cases r6 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u6 =>
  try simp only at h
  obtain ⟨⟨r7, x7⟩, h7, h⟩ := bind_eq_ok h
  cases r7 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok lh =>
  try simp only at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨tn, htn, h⟩ := bind_eq_ok h
  obtain ⟨⟨r8, x8, pool3⟩, h8, h⟩ := bind_eq_ok h
  cases r8 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok hashes =>
  try simp only at h
  obtain ⟨nh, dh⟩ := hashes
  try simp only at h
  obtain ⟨⟨r9, x9, pool4⟩, h9, h⟩ := bind_eq_ok h
  cases r9 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok idx =>
  try simp only at h
  simp only [Std.bind_ok] at h
  obtain ⟨⟨r10, x10⟩, h10, h⟩ := bind_eq_ok h
  cases r10 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u10 =>
  try simp only at h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases Result.ok_injective hs2
  try simp only at h
  obtain ⟨⟨r11, x11⟩, h11, h⟩ := bind_eq_ok h
  cases r11 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u11 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨ni, hni, h⟩ := bind_eq_ok h
  obtain ⟨ndc, hndc, h⟩ := bind_eq_ok h
  obtain ⟨nc, hnc, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  obtain ⟨tk, htk, h⟩ := bind_eq_ok h
  obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
  obtain ⟨⟨r12, x12⟩, h12, hs5⟩ := bind_eq_ok hs5
  cases r12 with
  | Err e =>
    try simp only at hs5
    cases Result.ok_injective hs5
    try simp only at h
    exact absurd (Result.ok_injective h) (by simp)
  | Ok u12 =>
  try simp only at hs5
  cases Result.ok_injective hs5
  try simp only at h
  obtain ⟨lt, hlt, h⟩ := bind_eq_ok h
  obtain ⟨⟨r13, x13⟩, h13, h⟩ := bind_eq_ok h
  cases r13 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u13 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nt, hnt, h⟩ := bind_eq_ok h
  obtain ⟨⟨r14, x14⟩, h14, h⟩ := bind_eq_ok h
  cases r14 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u14 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨dt, hdt, h⟩ := bind_eq_ok h
  obtain ⟨⟨r15, x15⟩, h15, h⟩ := bind_eq_ok h
  cases r15 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u15 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r16, x16⟩, h16, h⟩ := bind_eq_ok h
  cases r16 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u16 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r17, x17⟩, h17, h⟩ := bind_eq_ok h
  cases r17 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u17 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r18, x18⟩, h18, h⟩ := bind_eq_ok h
  cases r18 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u18 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r19, x19⟩, h19, h⟩ := bind_eq_ok h
  cases r19 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u19 =>
  try simp only at h
  have hfin := h

  clear h
  -- the arena lengths and the narrowed counts
  simp only [env.Environment.impl.names] at ha
  cases Result.ok_injective ha
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
  cases Result.ok_injective hs4
  have htnv := Leap.Refinement.Terms.arena_len_of_bounded hbS htn
  have hncv := narrow_val hnc
  have hndcv := narrow_val hndc
  obtain ⟨hi1v, hi1b⟩ := checked_add_expect ho hi1
  obtain ⟨htkv, htkb⟩ := checked_add_expect ho1 htk
  have h1v : (1#u32 : U32).val = 1 := rfl
  have hu32v : U32.max = 2 ^ 32 - 1 := by first | simp [U32.max, U32.numBits] | scalar_tac | decide
  have hu32 : U32.max ≤ Usize.max := by
    simp only [U32.max, Usize.max, U32.numBits, Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  -- the declaration visit
  obtain ⟨v, idx0, hv, hidx0, hloop⟩ := decls_fresh h9
  obtain ⟨hasc, -, -⟩ := sorted_sources_agrees input.env.decls v hok.flat hv
  have hkeys0 := decls_loop0_keys _ _ _ _ _ _ hloop
  simp only [hidx0, List.length_replicate] at hkeys0
  have htn32 : tn.val < 2 ^ 32 := by rw [← hncv]; exact nc.bv.isLt
  have hvlen := ascending_length_le _ tn.val hasc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hkeys0 e he)
  simp only [List.length_map] at hvlen
  -- the writer's views, section by section
  obtain ⟨st, nN, d1, c1, fa, fb, hst, hnN, hx1, ho1, hl1, hfa, hfb, hfaN, hfbN⟩ :=
    write_packed_nodes_fresh_count hs hx0 h1
  obtain ⟨nE, d2, c2, hnE, hx2, ho2, hl2⟩ := write_extra_fresh_count hs hx1 h2
  obtain ⟨nA, d3, c3, hnA, hx3, ho3, hl3⟩ := write_level_args_fresh_count hs hx2 h3
  obtain ⟨nW, d4, c4, hnW, hx4, ho4, hl4⟩ := write_wide_masks_fresh_count hs hx3 h4
  obtain ⟨nNat, d5, c5, hnNat, hx5, ho5, hl5⟩ := write_nats_fresh_count hs hx4 h5
  obtain ⟨nStr, d6, c6, hnStr, hx6, ho6, hl6⟩ := write_strs_fresh_count hs hx5 h6
  obtain ⟨nL, d7, c7, hnL, hx7, ho7, hl7, hv5l⟩ := write_levels_fresh_count hs hx6 h7
  obtain ⟨d8, c8, hx8, ho8, hl8, hnh, hdh⟩ := write_names_fresh_count hs hx7 h8
  have hwr := decls_loop0_writes hs _ _ _ _ _ _ hloop
  simp only at hwr
  obtain ⟨es, recs, hS, hF, -, hidxA, -, d9, c9, hx9, -, hv9⟩ :=
    hwr d8 c8 hx8 (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega)
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hx9 h10
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hx10 h11
  obtain ⟨d12, c12, ws, ve, hx12, ho12, hl12, he12, hws⟩ := hints_fresh_count hs hx11 h12
  obtain ⟨d13, c13, hx13, hv13⟩ := u64s_view hs hx12 h13
  obtain ⟨d14, c14, hx14, hv14⟩ := u64s_view hs hx13 h14
  obtain ⟨d15, c15, hx15, hv15⟩ := u64s_view hs hx14 h15
  obtain ⟨d16, c16, hx16, -, -, hv16⟩ := u32s_view hs hx15 h16
  obtain ⟨d17, c17, hx17, -, -, hv17⟩ := u32s_view hs hx16 h17
  obtain ⟨d18, c18, hx18, -, -, hv18⟩ := u32s_view hs hx17 h18
  obtain ⟨dF, cF, hxF, -, -, hvF⟩ := put_view hs hx18 h19
  simp only [sec_PACKED_NODES_val, sec_EXTRA_val, sec_LEVEL_ARGS_val, sec_WIDE_MASKS_val, sec_NATS_val,
    sec_STRS_val, sec_LEVELS_val, sec_NAMES_val, sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_HINTS_val,
    sec_HINT_TABLE_val, sec_LEVEL_TABLE_val, sec_NAME_TABLE_val, sec_DISPLAY_TABLE_val, sec_DECL_INDEX_val,
    sec_FREE_NAMES_val, sec_FREE_BOUNDS_val, sec_BOOTSTRAP_val,
    Nat.add_one_sub_one, secView_nil, List.length_nil, Nat.zero_add]
    at ho1 hl1 ho2 hl2 ho3 hl3 ho4 hl4 ho5 hl5 ho6 hl6 ho7 hl7 ho8 hl8 hv9 hv10 hv11 ho12 hl12 he12 hv13 hv14
      hv15 hv16 hv17 hv18 hvF
  -- the stream and its directory
  obtain ⟨hw, h20, -, hm⟩ := writer_finish_ok hs hxF hfp hfin
  have hb : (abs w).bytes = streamOf fp source (u64of input.count.val) (closedSecs dF cF) := by
    rw [hw]; rfl
  have hcv : (u64of input.count.val).val = input.count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le input.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [h])))
  have hmax : (streamOf fp source (u64of input.count.val) (closedSecs dF cF)).length ≤ Usize.max := by
    have hiu : Isize.max.toNat ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    rw [streamOf_length _ _ _ _ h20]; exact hm.trans hiu
  have hdir : streamDir c.val secs = streamDir input.count.val (closedSecs dF cF) := by
    rw [streamDir_of_stream h20 h20' hmax (hbytes.symm.trans hb), hcv]
  rw [hdir, hb]
  have hsec : ∀ j, j < 20 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  have hcnt : ∀ id, 1 ≤ id → id ≤ 20 → (streamDir input.count.val (closedSecs dF cF)).countOf id =
      (secView dF cF (id - 1)).length / widths.getD (id - 1) 0 := by
    intro id h1 h2
    rw [streamDir_count _ _ _ h1 h2, hsec _ (by omega)]
  -- the declaration index and records
  rw [show ((0#usize : Usize).val) = 0 from rfl] at hidxA
  have hidxlen : idx.val.length = tn.val := by
    have := congrArg List.length hidxA
    simp only [wordsN, List.length_map, idxAfter_length] at this
    rw [this, hidx0, List.length_replicate]
  have hrl := hF.length_eq
  have hesl : es.length = v.val.length := (List.forall₂_iff_get.mp hS).1
  have hl8r : ∀ r ∈ recs, r.length = 8 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ((List.forall₂_iff_get.mp hF).2 i hi (by omega)).1
  have hflen := flatten_length8 recs hl8r
  -- the arena lengths
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hst
  cases Result.ok_injective hst
  simp only [scope_backend.Storage.node_len, scope_backend.Storage.extra_len, scope_backend.Storage.level_args_len,
    scope_backend.Storage.wide_masks_len, scope_backend.Storage.nats_len, scope_backend.Storage.strs_len]
    at hnN hnE hnA hnW hnNat hnStr hni
  have hnNv := Leap.Refinement.Terms.arena_len_of_bounded hbP hnN
  have hnEv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnE
  have hnAv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnA
  have hnWv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnW
  have hnNatv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnNat
  have hnStrv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnStr
  have hnLv := Leap.Refinement.Terms.arena_len_of_bounded hbL hnL
  rw [hnN] at hni
  have eni := Result.ok_injective hni
  subst eni
  have hcapL := table_capacity hlt
  have hcapN := table_capacity hnt
  have hcapD := table_capacity hdt
  have hbndL := table_length_bound hlt
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hcapL hcapN hcapD hbndL
  -- the directory's counts
  have cP : (streamDir input.count.val (closedSecs dF cF)).countOf 1 = nN.val := by
    rw [hcnt 1 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, hl1, widths]
  have cE : (streamDir input.count.val (closedSecs dF cF)).countOf 2 = nE.val := by
    rw [hcnt 2 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, hl2, ho1, widths]
  have cA : (streamDir input.count.val (closedSecs dF cF)).countOf 3 = nA.val := by
    rw [hcnt 3 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, hl3, ho2, ho1, widths]
  have cW : (streamDir input.count.val (closedSecs dF cF)).countOf 4 = nW.val := by
    rw [hcnt 4 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, hl4, ho3, ho2, ho1, widths]
  have cNat : (streamDir input.count.val (closedSecs dF cF)).countOf 5 = nNat.val := by
    rw [hcnt 5 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, hl5, ho4, ho3, ho2, ho1, widths]
  have cStr : (streamDir input.count.val (closedSecs dF cF)).countOf 6 = nStr.val := by
    rw [hcnt 6 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, hl6, ho5, ho4, ho3, ho2, ho1, widths]
  have cL : (streamDir input.count.val (closedSecs dF cF)).countOf 7 = nL.val := by
    rw [hcnt 7 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, hl7, ho6, ho5, ho4, ho3, ho2, ho1, widths]
  have cS : (streamDir input.count.val (closedSecs dF cF)).countOf 8 = tn.val := by
    rw [hcnt 8 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, hl8, ho7, ho6, ho5, ho4, ho3, ho2, ho1, widths]
  have cD : (streamDir input.count.val (closedSecs dF cF)).countOf 9 = 4 * recs.flatten.length / 32 := by
    rw [hcnt 9 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, widths]
  have cH : (streamDir input.count.val (closedSecs dF cF)).countOf 12 = ve.val := by
    rw [hcnt 12 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, hl12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1, widths]
  have cHT : (streamDir input.count.val (closedSecs dF cF)).countOf 13 = ws.length + 1 := by
    rw [hcnt 13 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, he12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, widths]
  have cLT : (streamDir input.count.val (closedSecs dF cF)).countOf 14 = lt.val.length := by
    rw [hcnt 14 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes64_length, alloc.vec.Vec.deref, Slice.from_val, widths]
  have cNT : (streamDir input.count.val (closedSecs dF cF)).countOf 15 = nt.val.length := by
    rw [hcnt 15 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes64_length, alloc.vec.Vec.deref, Slice.from_val, widths]
  have cDT : (streamDir input.count.val (closedSecs dF cF)).countOf 16 = dt.val.length := by
    rw [hcnt 16 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes64_length, alloc.vec.Vec.deref, Slice.from_val, widths]
  have cDI : (streamDir input.count.val (closedSecs dF cF)).countOf 17 = tn.val := by
    rw [hcnt 17 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, alloc.vec.Vec.deref, Slice.from_val, widths, hidxlen]
  have cFB : (streamDir input.count.val (closedSecs dF cF)).countOf 19 = fb := by
    rw [hcnt 19 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, alloc.vec.Vec.deref, Slice.from_val, widths, hfb]
    omega
  -- the hint table's last word
  have hHT : (closedSecs dF cF).getD (13 - 1) List.nil = leBytes32 (ws ++ [ve]) := by
    rw [hsec 12 (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, he12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1]
  have hHTd : (leBytes32 (ws ++ [ve])).length % widths.getD (13 - 1) 0 = 0 := by
    simp [leBytes32_length, widths]
  have hu := u32At_sec h20 hmax (id := 13) (by decide) (by decide) hHT hHTd (j := ws.length) (by simp)
  rw [hcv] at hu
  have hhi := streamDir_hi input.count.val (closedSecs dF cF) 13 (by decide) (by decide) (by rw [hHT]; exact hHTd)
  have hlo := streamDir_lo input.count.val (closedSecs dF cF) 13 (by decide) (by decide)
  rw [hHT, leBytes32_length] at hhi
  simp only [List.length_append, List.length_singleton] at hhi
  unfold u32At wordAt at hu
  split at hu
  case isFalse => exact absurd hu (by simp)
  simp only [List.getElem_concat_length] at hu
  refine ⟨countsOK_of nN.val nE.val nA.val nW.val nNat.val nStr.val fb tn.val recs.length nL.val
    cP cE (by rw [hnEv]; omega) cA (by rw [hnAv]; exact hbA) cW (by rw [hnWv]; exact hbW)
    cNat (by rw [hnNatv]; omega) cStr (by rw [hnStrv]; omega)
    cFB hfbN cDI cS cL (by rw [hnLv]; exact hL0) (by rw [← hv5l]; exact hbndL)
    (by rw [htnv]; exact hS0) (by rw [cD, hflen]; omega) (by rw [hrl, hesl]; exact hvlen) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [HINT_TABLE, PACKED_NODES, NAMES, hintKeys, cHT, cP, cS]
    omega
  · have e : ((streamDir input.count.val (closedSecs dF cF)).rangeOf HINT_TABLE).2 - 4 =
        (streamDir input.count.val (closedSecs dF cF)).lo 13 + 4 * ws.length := by
      simp only [Directory.hi, Directory.lo] at hhi hlo
      simp only [HINT_TABLE, Directory.lo]
      rw [hhi, hlo]
      omega
    rw [e, show HINTS = 12 from rfl, cH]
    exact hu
  · rw [show LEVEL_TABLE = 14 from rfl, show LEVELS = 7 from rfl, cLT, cL, ← hv5l]; exact hcapL
  · rw [show NAME_TABLE = 15 from rfl, show NAMES = 8 from rfl, cNT, cS, ← hnh]; exact hcapN
  · rw [show DISPLAY_TABLE = 16 from rfl, show NAMES = 8 from rfl, cDT, cS, ← hdh]; exact hcapD

end Layered.Check
