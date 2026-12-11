module

public import Kernel
public import LeapRefinement.Image.Directory
public import LeapRefinement.Image.DirectoryLaid
public import LeapRefinement.Image.Records
public import LeapRefinement.Image.PageCache
public import LeapRefinement.Fixpoint
import all Aeneas.Std.Alloc.Vec.IntoIter

/-!
# The extracted loader agrees with the directory reading

`Kernel.flat.read_directory`, the envelope and directory checks of `flat.rs::Image::load` as
extracted, returns on every byte slice, and on a 64-bit target what it returns is what
`loadDirectory` gives on the same bytes (`read_directory_spec`): the same layout on acceptance, the
corresponding error on rejection. The directory loop is `loop_spec`, by induction on the sections
left; the checks after it are its base case.

`Image::load` (`load_spec`) and `Image::from_mapped` over a backing observed 8-byte aligned return the image of that directory: its
count and each section the backing's range (`from_mapped_spec`, `ImageOf`). The accessors of such an
image read the file as the reading does: a section's bytes are the file's range of it
(`section_bytes_spec`), its `u32` and `u64` words are `u32At` and `u64At` (`u32s_spec`, `u64s_spec`),
and its record count is the directory's (`records_spec`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- The bytes of a slice. -/
def bytesOf (all : Slice U8) : ByteArray := ⟨(all.val.map fun x => UInt8.ofNat x.val).toArray⟩

theorem bytesOf_size (all : Slice U8) : (bytesOf all).size = all.val.length := by
  simp [bytesOf, ByteArray.size]

theorem bytesOf_get (all : Slice U8) {i : Nat} (h : i < all.val.length) :
    ((bytesOf all).get! i).toNat = all.val[i].val := by
  have hi : i < all.val.length := h
  simp [bytesOf, ByteArray.get!, hi]

/-- The bytes of a slice's range, read through its byte view. -/
theorem bytesAt_bytesOf (all : Slice U8) (pos len : Nat) :
    bytesAt (bytesOf all) pos len =
      if pos + len ≤ all.val.length then
        some ((all.val.slice pos (pos + len)).map fun x => UInt8.ofNat x.val)
      else none := by
  unfold bytesAt
  rw [bytesOf_size]
  split
  · rename_i h
    congr 1
    apply List.ext_getElem
    · simp [List.slice]; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hi : pos + i < all.val.length := by simp at h1; omega
      rw [← UInt8.toNat_inj, bytesOf_get all hi]
      simp [List.slice]
  · rfl

/-- A little-endian word of a slice, read through its byte view. -/
theorem leNat_bytesOf (all : Slice U8) (pos : Nat) :
    leNat (bytesOf all) pos 8 =
      if h : pos + 8 ≤ all.val.length then
        some (all.val[pos].val + 256 * (all.val[pos + 1].val + 256 * (all.val[pos + 2].val +
          256 * (all.val[pos + 3].val + 256 * (all.val[pos + 4].val + 256 * (all.val[pos + 5].val +
          256 * (all.val[pos + 6].val + 256 * all.val[pos + 7].val)))))))
      else none := by
  unfold leNat
  rw [bytesOf_size]
  split
  · rename_i h
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
      List.foldr_nil]
    rw [bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega), bytesOf_get all (by omega)]
    simp only [Nat.add_zero, Nat.mul_zero]
  · rename_i h
    simp []

/-- `flat::take`: the `len` bytes at the cursor and the advanced cursor, or a short read. -/
theorem take_eq (all : Slice U8) (pos len : Usize) :
    ∃ r pos', Kernel.flat.take all pos len = ok (r, pos') ∧
      if pos.val + len.val ≤ all.val.length then
        ∃ s, r = .Ok s ∧ s.val = all.val.slice pos.val (pos.val + len.val) ∧
          pos'.val = pos.val + len.val
      else r = .Err .Eof := by
  have hadd := Usize.checked_add_bv_spec pos len
  have hlen := Slice.len_val all
  have hmax := Slice.length_ineq all
  unfold Kernel.flat.take
  split at hadd
  · rename_i z hz
    obtain ⟨-, hzv, -⟩ := hadd
    simp only [hz, lift, Std.bind_ok, core.option.Option.ok_or_some]
    by_cases hb : z > Slice.len all
    · have : ¬ pos.val + len.val ≤ all.val.length := by scalar_tac
      simp only [hb, ↓reduceIte, this]
      exact ⟨_, _, rfl, rfl⟩
    · have hle : pos.val + len.val ≤ all.val.length := by scalar_tac
      simp only [hb, ↓reduceIte, hle, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeUsizeSlice.index]
      have hc : pos ≤ z ∧ z ≤ all.val.length := by scalar_tac
      simp only [hc, and_self, ↓reduceIte, Std.bind_ok]
      exact ⟨_, _, rfl, _, rfl, by simp [hzv], hzv⟩
  · rename_i hz
    simp only [hz, lift, Std.bind_ok, core.option.Option.ok_or_none]
    have : ¬ pos.val + len.val ≤ all.val.length := by scalar_tac
    simp only [this, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩

/-- Or-ing a number in at a shift past an accumulator adds it at that weight. -/
theorem or_shl_add (acc a k : Nat) (h : acc < 2 ^ k) : acc ||| (a <<< k) = acc + a * 2 ^ k := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]; omega

/-- A byte widened to a word and shifted left by at most `w - 8` bits keeps its bits. -/
theorem shl_byte_val {ty : UScalarTy} (x : U8) (s : I32) (k : Nat)
    (hs : s.bv.toNat % ty.numBits = k) (hk : k + 8 ≤ ty.numBits) :
    (Std.UScalar.wrapping_shl_IScalar (UScalar.cast ty x) s).val = x.val <<< k := by
  have hx : x.val < 2 ^ 8 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have hc : (UScalar.cast ty x).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [UScalar.val, UScalar.wrapping_shl_IScalar_bv_eq, hs] at hc ⊢
  change ((UScalar.cast ty x).bv <<< k).toNat = _
  rw [BitVec.toNat_shiftLeft, hc]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  calc x.bv.toNat * 2 ^ k < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
    _ = 2 ^ (8 + k) := by rw [Nat.pow_add]
    _ ≤ 2 ^ ty.numBits := Nat.pow_le_pow_right (by decide) (by omega)

/-- The value `flat::word` assembles from eight bytes. -/
theorem le8_val (x0 x1 x2 x3 x4 x5 x6 x7 : U8) :
    ((((((((UScalar.cast .U64 x0 |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x1) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x2) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x3) 24#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x4) 32#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x5) 40#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x6) 48#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x7) 56#i32)).val =
    x0.val + 256 * (x1.val + 256 * (x2.val + 256 * (x3.val + 256 * (x4.val + 256 * (x5.val +
      256 * (x6.val + 256 * x7.val)))))) := by
  have b0 : x0.val < 2 ^ 8 := by have := x0.hBounds; simpa [UScalarTy.numBits] using this
  have b1 : x1.val < 2 ^ 8 := by have := x1.hBounds; simpa [UScalarTy.numBits] using this
  have b2 : x2.val < 2 ^ 8 := by have := x2.hBounds; simpa [UScalarTy.numBits] using this
  have b3 : x3.val < 2 ^ 8 := by have := x3.hBounds; simpa [UScalarTy.numBits] using this
  have b4 : x4.val < 2 ^ 8 := by have := x4.hBounds; simpa [UScalarTy.numBits] using this
  have b5 : x5.val < 2 ^ 8 := by have := x5.hBounds; simpa [UScalarTy.numBits] using this
  have b6 : x6.val < 2 ^ 8 := by have := x6.hBounds; simpa [UScalarTy.numBits] using this
  have b7 : x7.val < 2 ^ 8 := by have := x7.hBounds; simpa [UScalarTy.numBits] using this
  have c0 : (UScalar.cast .U64 x0).val = x0.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [UScalar.val_or, c0,
    shl_byte_val (ty := .U64) x1 8#i32 8 (by decide) (by decide), shl_byte_val (ty := .U64) x2 16#i32 16 (by decide) (by decide),
    shl_byte_val (ty := .U64) x3 24#i32 24 (by decide) (by decide), shl_byte_val (ty := .U64) x4 32#i32 32 (by decide) (by decide),
    shl_byte_val (ty := .U64) x5 40#i32 40 (by decide) (by decide), shl_byte_val (ty := .U64) x6 48#i32 48 (by decide) (by decide),
    shl_byte_val (ty := .U64) x7 56#i32 56 (by decide) (by decide)]
  simp (disch := omega) only [or_shl_add]
  omega

/-- The value the hint directory's last offset is assembled to from four bytes. -/
theorem le4_val (x0 x1 x2 x3 : U8) :
    (((UScalar.cast .U32 x0 |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 x1) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 x2) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 x3) 24#i32).val =
    x0.val + 256 * (x1.val + 256 * (x2.val + 256 * x3.val)) := by
  have b0 : x0.val < 2 ^ 8 := by have := x0.hBounds; simpa [UScalarTy.numBits] using this
  have b1 : x1.val < 2 ^ 8 := by have := x1.hBounds; simpa [UScalarTy.numBits] using this
  have b2 : x2.val < 2 ^ 8 := by have := x2.hBounds; simpa [UScalarTy.numBits] using this
  have b3 : x3.val < 2 ^ 8 := by have := x3.hBounds; simpa [UScalarTy.numBits] using this
  have c0 : (UScalar.cast .U32 x0).val = x0.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [UScalar.val_or, c0,
    shl_byte_val (ty := .U32) x1 8#i32 8 (by decide) (by decide), shl_byte_val (ty := .U32) x2 16#i32 16 (by decide) (by decide),
    shl_byte_val (ty := .U32) x3 24#i32 24 (by decide) (by decide)]
  simp (disch := omega) only [or_shl_add]
  omega

/-- A little-endian four-byte number of a slice, read through its byte view. -/
theorem leNat4_bytesOf (all : Slice U8) (pos : Nat) :
    leNat (bytesOf all) pos 4 =
      if h : pos + 4 ≤ all.val.length then
        some (all.val[pos].val + 256 * (all.val[pos + 1].val + 256 * (all.val[pos + 2].val +
          256 * all.val[pos + 3].val)))
      else none := by
  unfold leNat
  rw [bytesOf_size]
  split
  · rename_i h
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
      List.foldr_nil]
    rw [bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega)]
    simp only [Nat.add_zero, Nat.mul_zero]
  · rename_i h
    simp []

/-- `flat::word`: the little-endian word at the cursor and the advanced cursor, or a short read. -/
theorem word_eq (all : Slice U8) (pos : Usize) :
    ∃ r pos', Kernel.flat.word all pos = ok (r, pos') ∧
      match leNat (bytesOf all) pos.val 8 with
      | some w => ∃ v : U64, r = .Ok v ∧ v.val = w ∧ pos'.val = pos.val + 8
      | none => r = .Err .Eof := by
  obtain ⟨r, pos', ht, hr⟩ := take_eq all pos 8#usize
  unfold Kernel.flat.word
  rw [ht, leNat_bytesOf]
  have h8 : (8#usize : Usize).val = 8 := rfl
  rw [h8] at hr
  split at hr
  · rename_i hle
    obtain ⟨s, rfl, hs, hp⟩ := hr
    rw [dite_eq_left hle]
    have hlen : s.val.length = 8 := by rw [hs]; simp [List.slice]; omega
    have get : ∀ k (hk : k < 8), s.val[k]? = some (all.val[pos.val + k]'(by omega)) := by
      intro k hk
      rw [hs]
      simp [List.slice, List.getElem?_drop, hk]
    have g0 := get 0 (by omega); have g1 := get 1 (by omega); have g2 := get 2 (by omega)
    have g3 := get 3 (by omega); have g4 := get 4 (by omega); have g5 := get 5 (by omega)
    have g6 := get 6 (by omega); have g7 := get 7 (by omega)
    have u0 : (0#usize : Usize).val = 0 := rfl
    have u1 : (1#usize : Usize).val = 1 := rfl
    have u2 : (2#usize : Usize).val = 2 := rfl
    have u3 : (3#usize : Usize).val = 3 := rfl
    have u4 : (4#usize : Usize).val = 4 := rfl
    have u5 : (5#usize : Usize).val = 5 := rfl
    have u6 : (6#usize : Usize).val = 6 := rfl
    have u7 : (7#usize : Usize).val = 7 := rfl
    refine ⟨.Ok (((((((UScalar.cast .U64 (all.val[pos.val + 0]'(by omega)) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 1]'(by omega))) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 2]'(by omega))) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 3]'(by omega))) 24#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 4]'(by omega))) 32#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 5]'(by omega))) 40#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 6]'(by omega))) 48#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 7]'(by omega))) 56#i32), pos', ?_, _, rfl, ?_, hp⟩
    · simp [Slice.index_usize, Slice.getElem?_Usize_eq, u0, u1, u2, u3, u4, u5, u6, u7, g0, g1, g2, g3,
        g4, g5, g6, g7, lift]
    · rw [le8_val]
      simp only [Nat.add_zero]
  · rename_i hle
    rw [dite_eq_right hle]
    subst hr
    exact ⟨_, _, by simp only [Std.bind_ok]; rfl, rfl⟩

/-- `flat::word` as a step specification. -/
@[step] theorem word_spec (all : Slice U8) (pos : Usize) :
    Kernel.flat.word all pos ⦃ r pos' =>
      match leNat (bytesOf all) pos.val 8 with
      | some w => ∃ v : U64, r = .Ok v ∧ v.val = w ∧ pos'.val = pos.val + 8
      | none => r = .Err .Eof ⦄ := by
  obtain ⟨r, pos', h, hr⟩ := word_eq all pos
  rw [h]
  simp only [WP.spec_ok]
  exact hr

/-- `flat::take` as a step specification. -/
@[step] theorem take_spec (all : Slice U8) (pos len : Usize) :
    Kernel.flat.take all pos len ⦃ r pos' =>
      if pos.val + len.val ≤ all.val.length then
        ∃ s, r = .Ok s ∧ s.val = all.val.slice pos.val (pos.val + len.val) ∧
          pos'.val = pos.val + len.val
      else r = .Err .Eof ⦄ := by
  obtain ⟨r, pos', h, hr⟩ := take_eq all pos len
  rw [h]
  simp only [WP.spec_ok]
  exact hr

/-- Slice equality by a decidable element equality. -/
theorem sliceEq_eq {T : Type} [DecidableEq T] (cmp : core.cmp.PartialEq T T)
    (hp : ∀ x y, cmp.eq x y = ok (decide (x = y))) (a b : Slice T) :
    StdModel.sliceEq cmp a b = ok (decide (a.val = b.val)) := by
  unfold StdModel.sliceEq
  split
  · rename_i hlen
    suffices ∀ l1 l2 : List T, l1.length = l2.length →
        List.allM (fun (xy : T × T) => cmp.eq xy.1 xy.2) (l1.zip l2) = ok (decide (l1 = l2)) from
      this _ _ hlen
    intro l1
    induction l1 with
    | nil => intro l2 h; cases l2 <;> simp_all [List.allM_nil, pure]
    | cons x xs ih =>
      intro l2 h
      cases l2 with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zip_cons_cons, List.allM_cons, hp]
        by_cases hxy : x = y
        · simp only [hp] at ih
          simpa [hxy] using ih ys h
        · simp [hxy, pure]
  · rename_i hlen
    congr 1
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    intro e; exact hlen (by rw [e])

theorem partialEqU8_eq (x y : U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := rfl

/-- A slice's comparison with a byte array. -/
@[step] theorem ne_array_spec (val : Slice U8) {N : Usize} (a : Array U8 N) :
    core.cmp.impls.PartialEqShared.ne (Kernel.Slice.Insts.CoreCmpPartialEqArray N core.cmp.PartialEqU8)
      val a ⦃ b => b = decide (val.val ≠ a.val) ⦄ := by
  simp only [core.cmp.impls.PartialEqShared.ne,
    Slice.Insts.CoreCmpPartialEqArray.ne, Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
    sliceEq_eq _ partialEqU8_eq, Std.bind_ok, WP.spec_ok]
  simp

/-- The byte view of a list of bytes. -/
def u8s (l : List U8) : List UInt8 := l.map fun x => UInt8.ofNat x.val

theorem u8s_inj {l1 l2 : List U8} : u8s l1 = u8s l2 ↔ l1 = l2 := by
  constructor
  · intro h
    apply List.map_injective_iff.mpr _ h
    intro x y hxy
    have hx := x.hBounds; have hy := y.hBounds
    have : x.val = y.val := by
      have := congrArg UInt8.toNat hxy
      simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    exact UScalar.eq_of_val_eq this
  · rintro rfl; rfl

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem magic_eq : u8s Kernel.flat.MAGIC.val = magic := by
  unfold Kernel.flat.MAGIC; rfl

theorem hash_eq : u8s Kernel.flat.HASH.val = hashId := by
  unfold Kernel.flat.HASH; rfl

theorem bytesAt_ok (all : Slice U8) {pos len : Nat} (h : pos + len ≤ all.val.length) {s : Slice U8}
    (hs : s.val = all.val.slice pos (pos + len)) :
    bytesAt (bytesOf all) pos len = some (u8s s.val) := by
  rw [bytesAt_bytesOf, ite_eq_left h, hs]; rfl

theorem bne_val {ty : UScalarTy} (x y : UScalar ty) : (x != y) = true ↔ x.val ≠ y.val := by
  rw [bne_iff_ne, Ne, Ne, UScalar.eq_equiv]

theorem version_val : Kernel.flat.VERSION.val = version := by
  unfold Kernel.flat.VERSION; rfl

@[step] theorem try_from_usize_spec (x : U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      if x.val ≤ Usize.max then ∃ y : Usize, r = .Ok y ∧ y.val = x.val else r = .Err () ⦄ := by
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  have hm : UScalar.max .Usize = Usize.max := by simp [UScalar.max, Usize.max, Usize.numBits]
  split
  · rename_i h
    rw [hm] at h
    simp only [WP.spec_ok, h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    simp only [Usize.max, Usize.numBits] at h
    have e : 2 ^ UScalarTy.Usize.numBits = 2 ^ System.Platform.numBits := rfl
    have := Nat.one_le_two_pow (n := System.Platform.numBits)
    omega
  · rename_i h
    rw [hm] at h
    simp only [WP.spec_ok, h, ↓reduceIte]

theorem header_spec : Kernel.flat.HEADER ⦃ h => h.val = headerLen ⦄ := by
  unfold Kernel.flat.HEADER Kernel.flat.SECTIONS
  step*
  simp_all [headerLen, sectionCount]

/-! ### The agreement -/

/-- The format a load checks against: the build's ABI fingerprint, the expected source identity
and the target's pointer-sized bounds. -/
def formatOf (source : U64 × U64) (fp : U64) : ImageFormat :=
  ⟨fp.val, (source.1.val, source.2.val), Usize.max, Isize.max.toNat, false⟩

/-- The error branch of `loadDirectory` each rejection of `read_directory` is. -/
def rejectionError : Kernel.flat.Rejection → LoadError
  | .Eof => .eof
  | .Format => .format
  | .HashOrAbi => .hashAbi
  | .Identity => .identity
  | .DeclarationCount => .countRange
  | .Size => .sizeMismatch
  | .SectionSize => .overflow
  | .Directory => .directory
  | .SectionOffset => .overflow
  | .SectionBounds => .bounds
  | .SectionCount => .countRange
  | .Counts => .counts
  | .HintIndex => .hints
  | .TableCapacity => .capacity

/-- A layout is a directory's: its declaration count, and each section's byte range. -/
def LayoutOf (l : Kernel.flat.Layout) (d : Directory) : Prop :=
  l.count.val = d.count ∧ d.counts.length = sectionCount ∧ d.offsets.length = sectionCount ∧
    ∀ i < sectionCount, l.starts.val[i]!.val = d.offsets[i]! ∧
      l.ends.val[i]!.val = d.offsets[i]! + d.counts[i]! * widths[i]!

/-- What `read_directory` returns is what `loadDirectory` gives. -/
def Agrees : core.result.Result Kernel.flat.Layout Kernel.flat.Rejection →
    Except LoadError Directory → Prop
  | .Ok l, .ok d => LayoutOf l d
  | .Err e, .error e' => rejectionError e = e'
  | _, _ => False

/-- The checks `loadDirectory` makes after the directory. -/
def tailOf (b : ByteArray) (count : Nat) (counts offsets : List Nat) (last : Nat) :
    Except LoadError Directory := do
  let d : Directory := ⟨count, counts, offsets⟩
  if last ≠ b.size ∨ ¬ countsOK d.countOf (2 ^ 32 - 1) then .error .counts
  if d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 then .error .hints
  if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
  if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
      ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
      ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
  .ok d

/-! ### Section indices -/

theorem usize_size_ge : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

theorem sub1_mod (k S : Nat) (hk : 1 ≤ k) (hS : k < S) : (k + (S - 1)) % S = k - 1 := by
  have : k + (S - 1) = S + (k - 1) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem idx_PACKED_NODES : Kernel.flat.PACKED_NODES.wrapping_sub 1#usize = 0#usize := by
  unfold Kernel.flat.PACKED_NODES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (1#usize : Usize).val = 1 := by scalar_tac
  have hr : (0#usize : Usize).val = 0 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_EXTRA : Kernel.flat.EXTRA.wrapping_sub 1#usize = 1#usize := by
  unfold Kernel.flat.EXTRA
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (2#usize : Usize).val = 2 := by scalar_tac
  have hr : (1#usize : Usize).val = 1 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_LEVEL_ARGS : Kernel.flat.LEVEL_ARGS.wrapping_sub 1#usize = 2#usize := by
  unfold Kernel.flat.LEVEL_ARGS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (3#usize : Usize).val = 3 := by scalar_tac
  have hr : (2#usize : Usize).val = 2 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_WIDE_MASKS : Kernel.flat.WIDE_MASKS.wrapping_sub 1#usize = 3#usize := by
  unfold Kernel.flat.WIDE_MASKS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (4#usize : Usize).val = 4 := by scalar_tac
  have hr : (3#usize : Usize).val = 3 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_NATS : Kernel.flat.NATS.wrapping_sub 1#usize = 4#usize := by
  unfold Kernel.flat.NATS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (5#usize : Usize).val = 5 := by scalar_tac
  have hr : (4#usize : Usize).val = 4 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_STRS : Kernel.flat.STRS.wrapping_sub 1#usize = 5#usize := by
  unfold Kernel.flat.STRS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (6#usize : Usize).val = 6 := by scalar_tac
  have hr : (5#usize : Usize).val = 5 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_LEVELS : Kernel.flat.LEVELS.wrapping_sub 1#usize = 6#usize := by
  unfold Kernel.flat.LEVELS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (7#usize : Usize).val = 7 := by scalar_tac
  have hr : (6#usize : Usize).val = 6 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_NAMES : Kernel.flat.NAMES.wrapping_sub 1#usize = 7#usize := by
  unfold Kernel.flat.NAMES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (8#usize : Usize).val = 8 := by scalar_tac
  have hr : (7#usize : Usize).val = 7 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_DECLS : Kernel.flat.DECLS.wrapping_sub 1#usize = 8#usize := by
  unfold Kernel.flat.DECLS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (9#usize : Usize).val = 9 := by scalar_tac
  have hr : (8#usize : Usize).val = 8 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_WORDS : Kernel.flat.WORDS.wrapping_sub 1#usize = 9#usize := by
  unfold Kernel.flat.WORDS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (10#usize : Usize).val = 10 := by scalar_tac
  have hr : (9#usize : Usize).val = 9 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_BYTES : Kernel.flat.BYTES.wrapping_sub 1#usize = 10#usize := by
  unfold Kernel.flat.BYTES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (11#usize : Usize).val = 11 := by scalar_tac
  have hr : (10#usize : Usize).val = 10 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_HINTS : Kernel.flat.HINTS.wrapping_sub 1#usize = 11#usize := by
  unfold Kernel.flat.HINTS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (12#usize : Usize).val = 12 := by scalar_tac
  have hr : (11#usize : Usize).val = 11 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_HINT_TABLE : Kernel.flat.HINT_TABLE.wrapping_sub 1#usize = 12#usize := by
  unfold Kernel.flat.HINT_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (13#usize : Usize).val = 13 := by scalar_tac
  have hr : (12#usize : Usize).val = 12 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_LEVEL_TABLE : Kernel.flat.LEVEL_TABLE.wrapping_sub 1#usize = 13#usize := by
  unfold Kernel.flat.LEVEL_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (14#usize : Usize).val = 14 := by scalar_tac
  have hr : (13#usize : Usize).val = 13 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_NAME_TABLE : Kernel.flat.NAME_TABLE.wrapping_sub 1#usize = 14#usize := by
  unfold Kernel.flat.NAME_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (15#usize : Usize).val = 15 := by scalar_tac
  have hr : (14#usize : Usize).val = 14 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_DISPLAY_TABLE : Kernel.flat.DISPLAY_TABLE.wrapping_sub 1#usize = 15#usize := by
  unfold Kernel.flat.DISPLAY_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (16#usize : Usize).val = 16 := by scalar_tac
  have hr : (15#usize : Usize).val = 15 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_DECL_INDEX : Kernel.flat.DECL_INDEX.wrapping_sub 1#usize = 16#usize := by
  unfold Kernel.flat.DECL_INDEX
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (17#usize : Usize).val = 17 := by scalar_tac
  have hr : (16#usize : Usize).val = 16 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_FREE_NAMES : Kernel.flat.FREE_NAMES.wrapping_sub 1#usize = 17#usize := by
  unfold Kernel.flat.FREE_NAMES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (18#usize : Usize).val = 18 := by scalar_tac
  have hr : (17#usize : Usize).val = 17 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_FREE_BOUNDS : Kernel.flat.FREE_BOUNDS.wrapping_sub 1#usize = 18#usize := by
  unfold Kernel.flat.FREE_BOUNDS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (19#usize : Usize).val = 19 := by scalar_tac
  have hr : (18#usize : Usize).val = 18 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_BOOTSTRAP : Kernel.flat.BOOTSTRAP.wrapping_sub 1#usize = 19#usize := by
  unfold Kernel.flat.BOOTSTRAP
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (20#usize : Usize).val = 20 := by scalar_tac
  have hr : (19#usize : Usize).val = 19 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem arr_index {α : Type} [Inhabited α] (a : Array α 20#usize) (k : Usize) (h : k.val < 20) :
    a.index_usize k = ok a.val[k.val]! := by
  have hl : a.val.length = 20 := a.property
  simp only [Array.index_usize, Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by omega)]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k.val < a.val.length)]

theorem arr_0 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 0#usize = ok a.val[0]! := by
  have h : (0#usize : Usize).val = 0 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_1 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 1#usize = ok a.val[1]! := by
  have h : (1#usize : Usize).val = 1 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_2 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 2#usize = ok a.val[2]! := by
  have h : (2#usize : Usize).val = 2 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_3 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 3#usize = ok a.val[3]! := by
  have h : (3#usize : Usize).val = 3 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_4 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 4#usize = ok a.val[4]! := by
  have h : (4#usize : Usize).val = 4 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_5 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 5#usize = ok a.val[5]! := by
  have h : (5#usize : Usize).val = 5 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_6 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 6#usize = ok a.val[6]! := by
  have h : (6#usize : Usize).val = 6 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_7 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 7#usize = ok a.val[7]! := by
  have h : (7#usize : Usize).val = 7 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_8 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 8#usize = ok a.val[8]! := by
  have h : (8#usize : Usize).val = 8 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_9 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 9#usize = ok a.val[9]! := by
  have h : (9#usize : Usize).val = 9 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_10 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 10#usize = ok a.val[10]! := by
  have h : (10#usize : Usize).val = 10 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_11 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 11#usize = ok a.val[11]! := by
  have h : (11#usize : Usize).val = 11 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_12 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 12#usize = ok a.val[12]! := by
  have h : (12#usize : Usize).val = 12 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_13 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 13#usize = ok a.val[13]! := by
  have h : (13#usize : Usize).val = 13 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_14 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 14#usize = ok a.val[14]! := by
  have h : (14#usize : Usize).val = 14 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_15 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 15#usize = ok a.val[15]! := by
  have h : (15#usize : Usize).val = 15 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_16 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 16#usize = ok a.val[16]! := by
  have h : (16#usize : Usize).val = 16 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_17 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 17#usize = ok a.val[17]! := by
  have h : (17#usize : Usize).val = 17 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_18 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 18#usize = ok a.val[18]! := by
  have h : (18#usize : Usize).val = 18 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_19 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 19#usize = ok a.val[19]! := by
  have h : (19#usize : Usize).val = 19 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_update {α : Type} (a : Array α 20#usize) (k : Usize) (h : k.val < 20) (x : α) :
    a.update k x = ok (a.set k x) := by
  have hl : a.val.length = 20 := a.property
  simp only [Array.update, Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem set_getElem! {α : Type} [Inhabited α] (a : Array α 20#usize) (k : Usize) (x : α) (j : Nat)
    (hk : k.val < 20) : (a.set k x).val[j]! = if j = k.val then x else a.val[j]! := by
  have hl : a.val.length = 20 := a.property
  simp only [List.getElem!_eq_getElem?_getD]
  by_cases h : j = k.val
  · subst h; simp [hl, hk]
  · simp [h, Ne.symm h]

theorem append_get_lt {l : List Nat} {a j : Nat} (h : j < l.length) : (l ++ [a])[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem append_get_eq {l : List Nat} {a : Nat} : (l ++ [a])[l.length]! = a := by
  simp []

theorem shl_one_31_val : ((1#usize).wrapping_shl_IScalar 31#i32).val = 2 ^ 31 := by
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  change (1#usize : Usize).bv.toNat = 1 at h1
  have hs : (31#i32 : I32).bv.toNat % UScalarTy.Usize.numBits = 31 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  rw [UScalar.size_def] at this
  simp only [UScalar.val, UScalar.wrapping_shl_IScalar_bv_eq, hs]
  change ((1#usize : Usize).bv <<< 31).toNat = 2 ^ 31
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]

theorem shl_one_31_sub1_val :
    (Usize.wrapping_sub ((1#usize).wrapping_shl_IScalar 31#i32) 1#usize).val = 2 ^ 31 - 1 := by
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, shl_one_31_val, h1]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem u32max_val : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]

theorem u32max_usize_val : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
  have := usize_size_ge
  rw [UScalar.cast_val_eq]
  have : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  rw [this]
  rw [UScalar.size_def] at *
  exact Nat.mod_eq_of_lt (by omega)

theorem tailOf_counts {b : ByteArray} {count : Nat} {cs offs : List Nat} {last : Nat}
    (h : last ≠ b.size ∨ ¬ countsOK (Directory.countOf ⟨count, cs, offs⟩) (2 ^ 32 - 1) = true) :
    tailOf b count cs offs last = .error .counts := by
  unfold tailOf
  simp only
  rw [ite_eq_left h]
  rfl

/-- The checks after the counts, once they pass. -/
def hintsTail (b : ByteArray) (d : Directory) : Except LoadError Directory :=
  if d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 then .error .hints
  else if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
  else if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
      ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
      ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
  else .ok d

theorem tailOf_pass {b : ByteArray} {count : Nat} {cs offs : List Nat} {last : Nat}
    (h : ¬ (last ≠ b.size ∨ ¬ countsOK (Directory.countOf ⟨count, cs, offs⟩) (2 ^ 32 - 1) = true)) :
    tailOf b count cs offs last = hintsTail b ⟨count, cs, offs⟩ := by
  unfold tailOf hintsTail
  simp only
  rw [ite_eq_right h]
  split_ifs <;> rfl

theorem hintsTail_keys {b : ByteArray} {d : Directory}
    (h : d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1) :
    hintsTail b d = .error .hints := by
  unfold hintsTail; rw [ite_eq_left h]

theorem hintsTail_keys_pass {b : ByteArray} {d : Directory}
    (h : ¬ d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1) :
    hintsTail b d =
      if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
      else if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
          ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
          ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
      else .ok d := by
  unfold hintsTail; rw [ite_eq_right h]

set_option hygiene false in
/-- The hint key check, read as arithmetic on the counts, with the context's `hsz`, `h1` and `w64`. -/
macro "hint_arith" : tactic => `(tactic| (
  simp only [ne_eq, Directory.countOf, hintKeys, HINT_TABLE, PACKED_NODES, NAMES, List.getD_eq_getElem?_getD,
    Nat.reduceSub] at *
  simp only [bne_val, Usize.wrapping_add_val_eq, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq,
    UScalar.lt_equiv, UScalar.le_equiv, gt_iff_lt, ge_iff_le, u32max_val] at *
  simp only [hsz, h1, UScalarTy.numBits, w64] at *
  omega))

/-- The interpreter's count check, read as arithmetic on the counts. -/
macro "counts_arith" : tactic => `(tactic| (
  simp only [ne_eq, countsOK, Directory.countOf, decide_eq_true_eq, EXTRA, LEVEL_ARGS, WIDE_MASKS, NATS, STRS, FREE_BOUNDS,
    PACKED_NODES, DECL_INDEX, LEVELS, NAMES, DECLS, List.getD_eq_getElem?_getD, Nat.reduceSub, Nat.reducePow] at *
  simp only [bne_val, UScalar.lt_equiv, UScalar.le_equiv, UScalar.eq_equiv, gt_iff_lt, ge_iff_le,
    shl_one_31_val, shl_one_31_sub1_val, u32max_usize_val] at *
  omega))

theorem usize_size_64 (w64 : System.Platform.numBits = 64) : UScalar.size .Usize = 2 ^ 64 := by
  rw [UScalar.size_def]; simp [UScalarTy.numBits, w64]

/-- `hint_index::keys`: the node and name counts and one, without wrapping on a 64-bit target. -/
theorem keys_eq (w64 : System.Platform.numBits = 64) (a b : U32) :
    Kernel.hint_index.keys a b = ok (Usize.wrapping_add (Usize.wrapping_add (UScalar.cast .Usize a)
      (UScalar.cast .Usize b)) 1#usize) ∧
    (Usize.wrapping_add (Usize.wrapping_add (UScalar.cast .Usize a) (UScalar.cast .Usize b)) 1#usize).val =
      a.val + b.val + 1 := by
  refine ⟨by simp [Kernel.hint_index.keys, lift], ?_⟩
  have hs := usize_size_64 w64
  have ha := a.hBounds; have hb := b.hBounds
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  simp only [Usize.wrapping_add_val_eq, UScalar.cast_val_eq, h1, hs, ← UScalar.size_def]
  have : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
  simp only [UScalar.size_def, UScalarTy.numBits, w64] at *
  omega

theorem slice_getElem? {α : Type} (l : List α) (a b k : Nat) (hk : k < b - a) :
    (List.slice a b l)[k]? = l[a + k]? := by
  simp [List.slice, List.getElem?_drop, hk]

theorem widths_val (j : Nat) (hj : j < 20) : (Kernel.flat.WIDTHS.val[j]!).val = widths.getD j 0 := by
  unfold Kernel.flat.WIDTHS
  simp only [Array.make_val]
  revert j
  decide

theorem and_not7_bv (x : BitVec 64) : x &&& ~~~7#64 = (x >>> 3) <<< 3 := by
  ext i hi
  have h7 : (7#64)[i] = decide (i < 3) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    exact Nat.testBit_two_pow_sub_one 3 i
  simp only [BitVec.getElem_and, BitVec.getElem_not, h7, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  by_cases h : i < 3
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, Bool.and_true]
    congr 1
    omega

/-- `v & !7` rounds a word down to a multiple of eight. -/
theorem and_not7_val (x : U64) : (x &&& ~~~7#u64).val = alignDown8 x.val := by
  have h7 : (~~~7#u64 : U64).bv = ~~~7#64 := rfl
  simp only [UScalar.val, UScalar.bv_and, h7, alignDown8]
  rw [and_not7_bv, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem checkedU64_lt {x : Nat} (h : x < 2 ^ 64) : checkedU64 x = some x := by
  simp only [checkedU64]; rw [ite_eq_left h]

theorem checkedU64_ge {x : Nat} (h : ¬ x < 2 ^ 64) : checkedU64 x = none := by
  simp only [checkedU64]; rw [ite_eq_right h]

/-- What the directory loop returns, a rejection or the layout, is what the reading gives. -/
def SumAgrees : (core.result.Result Kernel.flat.Layout Kernel.flat.Rejection ⊕ Kernel.flat.Layout) →
    Except LoadError Directory → Prop
  | .inl r, e => Agrees r e
  | .inr l, e => Agrees (.Ok l) e

set_option maxHeartbeats 400000 in -- the base case unfolds the count checks of all twenty sections
/-- The directory loop from section `i` on, with sections below `i` read into the arrays. -/
theorem loop_spec (all : Slice U8) (f : ImageFormat) (hfu : f.usizeMax = Usize.max)
    (hfi : f.isizeMax = Isize.max.toNat) (w64 : System.Platform.numBits = 64)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8 : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64) :
    ∀ (n : Nat) (i pos : Usize) (endv : U64) (counts starts ends : Array Usize 20#usize)
      (cs offs : List Nat),
      i.val + n = sectionCount → cs.length = i.val → offs.length = i.val →
      (∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
        ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]! ∧
        offs[j]! + cs[j]! * widths[j]! ≤ (bytesOf all).size) →
      Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos magic' hash' length stamp count counts
        starts ends endv i h24 h8 ver secs end1 ⦃ s =>
        SumAgrees s (readEntries f (bytesOf all) n i.val endv.val pos.val >>= fun x =>
          tailOf (bytesOf all) count.val (cs ++ x.1) (offs ++ x.2.1) x.2.2) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i pos endv counts starts ends cs offs hn hcs hoffs hinv
    have hi : ¬ i < Kernel.flat.SECTIONS := by
      have : Kernel.flat.SECTIONS.val = sectionCount := by unfold Kernel.flat.SECTIONS; rfl
      scalar_tac
    unfold Kernel.flat.read_directory_loop0
    simp only [hi, ↓reduceIte, idx_PACKED_NODES, idx_EXTRA, idx_LEVEL_ARGS, idx_WIDE_MASKS, idx_NATS,
      idx_STRS, idx_LEVELS, idx_NAMES, idx_DECLS, idx_HINTS, idx_HINT_TABLE, idx_DECL_INDEX, idx_FREE_BOUNDS,
      lift, Std.bind_ok, arr_0, arr_1, arr_2, arr_3, arr_4, arr_5, arr_6, arr_7, arr_8, arr_11, arr_12, arr_16,
      arr_18]
    have hi20 : i.val = 20 := by simp only [sectionCount] at hn; omega
    have v : ∀ j < 20, (counts.val[j]!).val = cs[j]?.getD 0 := fun j hj => by
      rw [(hinv j (by omega)).1]; simp [List.getElem!_eq_getElem?_getD]
    have v0 := v 0 (by decide)
    have v1 := v 1 (by decide)
    have v2 := v 2 (by decide)
    have v3 := v 3 (by decide)
    have v4 := v 4 (by decide)
    have v5 := v 5 (by decide)
    have v6 := v 6 (by decide)
    have v7 := v 7 (by decide)
    have v8 := v 8 (by decide)
    have v9 := v 9 (by decide)
    have v10 := v 10 (by decide)
    have v11 := v 11 (by decide)
    have v12 := v 12 (by decide)
    have v13 := v 13 (by decide)
    have v14 := v 14 (by decide)
    have v15 := v 15 (by decide)
    have v16 := v 16 (by decide)
    have v17 := v 17 (by decide)
    have v18 := v 18 (by decide)
    have v19 := v 19 (by decide)
    simp only [readEntries, except_ok_bind, List.append_nil]
    by_cases c1 : (endv != file_len) = true
    · simp only [c1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c1, ↓reduceIte, Bool.false_eq_true]
    by_cases c2 : counts.val[1]! > UScalar.cast .Usize core.num.U32.MAX
    · simp only [c2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c2, ↓reduceIte]
    by_cases c3 : counts.val[2]! ≥ (1#usize).wrapping_shl_IScalar 31#i32
    · simp only [c3, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c3, ↓reduceIte]
    by_cases c4 : counts.val[3]! ≥ Usize.wrapping_sub ((1#usize).wrapping_shl_IScalar 31#i32) 1#usize
    · simp only [c4, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c4, ↓reduceIte]
    by_cases c5 : counts.val[4]! > UScalar.cast .Usize core.num.U32.MAX
    · simp only [c5, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c5, ↓reduceIte]
    by_cases c6 : counts.val[5]! > UScalar.cast .Usize core.num.U32.MAX
    · simp only [c6, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c6, ↓reduceIte]
    by_cases c7 : counts.val[18]! > counts.val[0]!
    · simp only [c7, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c7, ↓reduceIte]
    by_cases c8 : (counts.val[16]! != counts.val[7]!) = true
    · simp only [c8, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c8, ↓reduceIte, Bool.false_eq_true]
    by_cases c9 : counts.val[6]! = 0#usize
    · simp only [c9, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c9, ↓reduceIte]
    by_cases c10 : counts.val[7]! = 0#usize
    · simp only [c10, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c10, ↓reduceIte]
    by_cases c11 : counts.val[8]! > counts.val[7]!
    · simp only [c11, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c11, ↓reduceIte]
    by_cases c12 : counts.val[0]! ≥ UScalar.cast .Usize core.num.U32.MAX
    · simp only [c12, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c12, ↓reduceIte]
    by_cases c13 : counts.val[7]! > UScalar.cast .Usize core.num.U32.MAX
    · simp only [c13, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c13, ↓reduceIte]
    by_cases c14 : counts.val[6]! > UScalar.cast .Usize core.num.U32.MAX
    · simp only [c14, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [tailOf_counts]
      · rfl
      · have hz : (0#usize : Usize).val = 0 := by scalar_tac
        counts_arith
    simp only [c14, ↓reduceIte]
    have hz : (0#usize : Usize).val = 0 := by scalar_tac
    have hcok : ¬ (endv.val ≠ (bytesOf all).size ∨
        ¬ countsOK (Directory.countOf ⟨count.val, cs, offs⟩) (2 ^ 32 - 1) = true) := by
      counts_arith
    rw [tailOf_pass hcok]
    -- the hint index's key count
    obtain ⟨hk1, hk2⟩ := keys_eq w64 (UScalar.cast .U32 counts.val[0]!) (UScalar.cast .U32 counts.val[7]!)
    rw [hk1]
    simp only [Std.bind_ok]
    have hsz := usize_size_64 w64
    have h1 : (1#usize : Usize).val = 1 := by scalar_tac
    by_cases d1 : (counts.val[12]! != (Usize.wrapping_add (Usize.wrapping_add
        (UScalar.cast .Usize (UScalar.cast .U32 counts.val[0]!))
        (UScalar.cast .Usize (UScalar.cast .U32 counts.val[7]!))) 1#usize).wrapping_add 1#usize) = true
    · simp only [d1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [hintsTail_keys]
      · rfl
      · hint_arith
    simp only [d1, ↓reduceIte, Bool.false_eq_true]
    have hkok : ¬ (⟨count.val, cs, offs⟩ : Directory).countOf HINT_TABLE ≠
        hintKeys ((⟨count.val, cs, offs⟩ : Directory).countOf PACKED_NODES)
          ((⟨count.val, cs, offs⟩ : Directory).countOf NAMES) + 1 := by
      hint_arith
    rw [hintsTail_keys_pass hkok]
    -- the hint directory's last offset
    obtain ⟨-, -, he10, hb10⟩ := hinv 12 (by omega)
    have hw10 : widths[12]! = 4 := rfl
    rw [hw10] at he10 hb10
    have hk10 : 2 ≤ cs[12]! := by
      simp only [ne_eq, not_not, Directory.countOf, hintKeys, HINT_TABLE, PACKED_NODES, NAMES,
        List.getD_eq_getElem?_getD, Nat.reduceSub] at hkok
      rw [List.getElem!_eq_getElem?_getD]
      change 2 ≤ cs[12]?.getD 0
      omega
    have hsize := bytesOf_size all
    have h4 : (4#usize : Usize).val = 4 := by scalar_tac
    have he4 : 4 ≤ (ends.val[12]!).val := by omega
    have hlt : (ends.val[12]!).val < 2 ^ 64 := by
      have := (ends.val[12]!).hBounds
      simpa [UScalarTy.numBits, w64] using this
    have hsub : ((ends.val[12]!).wrapping_sub 4#usize).val = (ends.val[12]!).val - 4 := by
      rw [Usize.wrapping_sub_val_eq, h4, hsz,
        show (ends.val[12]!).val + (2 ^ 64 - 4) = 2 ^ 64 + ((ends.val[12]!).val - 4) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hrange : (ends.val[12]!).wrapping_sub 4#usize ≤ ends.val[12]! ∧ ends.val[12]! ≤ all.length := by
      simp only [UScalar.le_equiv, hsub]
      exact ⟨by omega, by change _ ≤ all.val.length; omega⟩
    simp only [core.slice.index.Slice.index]
    have hR1 : ((ends.val[12]!).wrapping_sub 4#usize).val ≤ (ends.val[12]!).val := by rw [hsub]; omega
    have hR2 : (ends.val[12]!).val ≤ all.length := by change _ ≤ all.val.length; omega
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨last, hlast, hlastlen⟩
    rw [hsub] at hlast hlastlen
    step as ⟨i53, h53⟩
    step as ⟨i55, h55⟩
    step as ⟨i59, h59⟩
    step as ⟨i63, h63⟩
    have hR2' : (ends.val[12]!).val ≤ all.val.length := hR2
    have g : ∀ k (hk : k < 4), last.val[k]? = all.val[(ends.val[12]!).val - 4 + k]? := by
      intro k hk; rw [hlast, slice_getElem? _ _ _ _ (by omega)]
    have byte : ∀ (k : Nat) (hk : k < 4) (x : U8), (∃ h, x = last.val[k]'h) →
        x = all.val[(ends.val[12]!).val - 4 + k]'(by omega) := by
      rintro k hk x ⟨h, rfl⟩
      have := g k hk
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have e53 := byte 0 (by decide) i53 ⟨_, h53⟩
    have e55 := byte 1 (by decide) i55 ⟨_, h55⟩
    have e59 := byte 2 (by decide) i59 ⟨_, h59⟩
    have e63 := byte 3 (by decide) i63 ⟨_, h63⟩
    have hsum := le4_val i53 i55 i59 i63
    have hXv : (UScalar.cast .Usize (((UScalar.cast .U32 i53 |||
        Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i55) 8#i32) |||
        Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i59) 16#i32) |||
        Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i63) 24#i32)).val =
        i53.val + 256 * (i55.val + 256 * (i59.val + 256 * i63.val)) := by
      rw [UScalar.cast_val_eq, hsum]
      have b0 := i53.hBounds; have b1 := i55.hBounds; have b2 := i59.hBounds; have b3 := i63.hBounds
      have hw : 2 ^ UScalarTy.Usize.numBits = 2 ^ 64 := by simp [UScalarTy.numBits, w64]
      simp only [UScalarTy.numBits, Nat.reducePow] at b0 b1 b2 b3
      rw [hw]
      apply Nat.mod_eq_of_lt; omega
    have hrng : ((⟨count.val, cs, offs⟩ : Directory).rangeOf HINT_TABLE).2 = (ends.val[12]!).val := by
      rw [he10]
      simp [Directory.rangeOf, Directory.countOf, HINT_TABLE, List.getD_eq_getElem?_getD,
        List.getElem!_eq_getElem?_getD, widths]
    have hleN := leNat4_bytesOf all ((ends.val[12]!).val - 4)
    rw [dite_eq_left (by omega)] at hleN
    simp only [Nat.add_zero] at e53
    simp only [← e53, ← e55, ← e59, ← e63] at hleN
    by_cases d2 : ((UScalar.cast .Usize (((UScalar.cast .U32 i53 |||
        Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i55) 8#i32) |||
        Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i59) 16#i32) |||
        Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i63) 24#i32)) != counts.val[11]!) = true
    · simp only [d2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [hrng, hleN]
        rw [bne_val, hXv] at d2
        simp only [ne_eq, Option.some.injEq, Directory.countOf, HINTS, List.getD_eq_getElem?_getD,
          Nat.reduceSub]
        omega
    simp only [d2, ↓reduceIte, Bool.false_eq_true]
    have hnot : ¬ (leNat (bytesOf all) (((⟨count.val, cs, offs⟩ : Directory).rangeOf HINT_TABLE).2 - 4) 4 ≠
        some ((⟨count.val, cs, offs⟩ : Directory).countOf HINTS)) := by
      rw [hrng, hleN]
      rw [bne_val, hXv, not_not] at d2
      simp only [ne_eq, Option.some.injEq, Directory.countOf, HINTS, List.getD_eq_getElem?_getD,
        Nat.reduceSub, not_not]
      omega
    rw [ite_eq_right hnot]
    -- the table capacities
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, Array.make_val, Std.bind_ok]
    rw [Kernel.flat.read_directory_loop0_loop0]
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair, idx_LEVEL_TABLE, idx_LEVELS, arr_13, arr_6, lift]
    have h2 : (2#usize : Usize).val = 2 := by scalar_tac
    have h16 : (16#usize : Usize).val = 16 := by scalar_tac
    -- table 1
    obtain ⟨q1, hq1, hqv1⟩ := UScalar.div_spec (counts.val[13]!) (y := 2#usize) (by scalar_tac)
    rw [h2] at hqv1
    simp only [hq1, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Std.bind_ok]
    by_cases a1 : counts.val[13]! < 16#usize
    · simp only [a1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [UScalar.lt_equiv, h16, v13] at a1
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        left
        rintro ⟨h, -, -⟩; omega
    simp only [a1, ↓reduceIte]
    rw [UScalar.lt_equiv, h16, v13, Nat.not_lt] at a1
    by_cases b1 : (counts.val[13]!).val.isPowerOfTwo
    swap
    · simp only [b1, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [v13] at b1
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        left
        rintro ⟨-, h, -⟩; exact b1 h
    simp only [b1, decide_true, ↓reduceIte]
    rw [v13] at b1
    by_cases c1 : counts.val[6]! > q1
    · simp only [c1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [gt_iff_lt, UScalar.lt_equiv, hqv1, v13, v6] at c1
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        left
        rintro ⟨-, -, h⟩; omega
    simp only [c1, ↓reduceIte]
    rw [gt_iff_lt, UScalar.lt_equiv, hqv1, v13, v6, Nat.not_lt] at c1
    rw [Kernel.flat.read_directory_loop0_loop0]
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair, idx_NAME_TABLE, idx_NAMES, arr_14,
      arr_7, lift]
    -- table 2
    obtain ⟨q2, hq2, hqv2⟩ := UScalar.div_spec (counts.val[14]!) (y := 2#usize) (by scalar_tac)
    rw [h2] at hqv2
    simp only [hq2, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Std.bind_ok]
    by_cases a2 : counts.val[14]! < 16#usize
    · simp only [a2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [UScalar.lt_equiv, h16, v14] at a2
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        right; left
        rintro ⟨h, -, -⟩; omega
    simp only [a2, ↓reduceIte]
    rw [UScalar.lt_equiv, h16, v14, Nat.not_lt] at a2
    by_cases b2 : (counts.val[14]!).val.isPowerOfTwo
    swap
    · simp only [b2, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [v14] at b2
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        right; left
        rintro ⟨-, h, -⟩; exact b2 h
    simp only [b2, decide_true, ↓reduceIte]
    rw [v14] at b2
    by_cases c2 : counts.val[7]! > q2
    · simp only [c2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [gt_iff_lt, UScalar.lt_equiv, hqv2, v14, v7] at c2
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        right; left
        rintro ⟨-, -, h⟩; omega
    simp only [c2, ↓reduceIte]
    rw [gt_iff_lt, UScalar.lt_equiv, hqv2, v14, v7, Nat.not_lt] at c2
    rw [Kernel.flat.read_directory_loop0_loop0]
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair, idx_NAMES, idx_DISPLAY_TABLE,
      arr_15, arr_7, lift]
    -- table 3
    obtain ⟨q3, hq3, hqv3⟩ := UScalar.div_spec (counts.val[15]!) (y := 2#usize) (by scalar_tac)
    rw [h2] at hqv3
    simp only [hq3, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Std.bind_ok]
    by_cases a3 : counts.val[15]! < 16#usize
    · simp only [a3, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [UScalar.lt_equiv, h16, v15] at a3
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        right; right
        rintro ⟨h, -, -⟩; omega
    simp only [a3, ↓reduceIte]
    rw [UScalar.lt_equiv, h16, v15, Nat.not_lt] at a3
    by_cases b3 : (counts.val[15]!).val.isPowerOfTwo
    swap
    · simp only [b3, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [v15] at b3
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        right; right
        rintro ⟨-, h, -⟩; exact b3 h
    simp only [b3, decide_true, ↓reduceIte]
    rw [v15] at b3
    by_cases c3 : counts.val[7]! > q3
    · simp only [c3, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [ite_eq_left]
      · rfl
      · rw [gt_iff_lt, UScalar.lt_equiv, hqv3, v15, v7] at c3
        simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
          List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq]
        right; right
        rintro ⟨-, -, h⟩; omega
    simp only [c3, ↓reduceIte]
    rw [gt_iff_lt, UScalar.lt_equiv, hqv3, v15, v7, Nat.not_lt] at c3
    rw [Kernel.flat.read_directory_loop0_loop0]
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair,
      lift]
    simp only [WP.spec_ok, SumAgrees, Agrees]
    rw [ite_eq_right (by
      simp only [capacityOK, Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
        List.getD_eq_getElem?_getD, Nat.reduceSub, decide_eq_true_eq, not_or, not_not]
      exact ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, a3, b3, c3⟩)]
    refine ⟨rfl, by rw [hcs, hi20]; rfl, by rw [hoffs, hi20]; rfl, fun j hj => ?_⟩
    obtain ⟨-, hs, he, -⟩ := hinv j (by simp only [sectionCount] at hj; omega)
    exact ⟨hs, he⟩
  | succ n ih =>
    intro i pos endv counts starts ends cs offs hn hcs hoffs hinv
    have hi : i < Kernel.flat.SECTIONS := by
      have : Kernel.flat.SECTIONS.val = sectionCount := by unfold Kernel.flat.SECTIONS; rfl
      simp only [sectionCount] at hn this; scalar_tac
    unfold Kernel.flat.read_directory_loop0
    simp only [hi, ↓reduceIte]
    simp only [readEntries, readEntry, readWord]
    simp only [Std.bind_assoc]
    step as ⟨rp0, h0⟩
    obtain ⟨r0, p0⟩ := rp0
    simp only [uncurry_apply_pair]
    try dsimp only at h0
    split
    swap
    · rename_i e
      split at h0
      · obtain ⟨_, hc, -⟩ := h0; cases hc
      rename_i hl0
      cases h0
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      simp only [except_ok_bind, ne_eq, hl0, except_error_bind]
      rfl
    rename_i val0
    split at h0
    swap; · cases h0
    rename_i w0 hl0
    obtain ⟨v0, hv0, hval0, hp0⟩ := h0
    cases hv0
    step as ⟨rp1, h1⟩
    obtain ⟨r1, p1⟩ := rp1
    simp only [uncurry_apply_pair]
    try dsimp only at h1
    rw [hp0] at h1
    split
    swap
    · rename_i e
      split at h1
      · obtain ⟨_, hc, -⟩ := h1; cases hc
      rename_i hl1
      cases h1
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      simp only [except_ok_bind, ne_eq, hl0, hl1, except_error_bind]
      rfl
    rename_i val1
    split at h1
    swap; · cases h1
    rename_i w1 hl1
    obtain ⟨v1, hv1, hval1, hp1⟩ := h1
    cases hv1
    step as ⟨rp2, h2⟩
    obtain ⟨r2, p2⟩ := rp2
    simp only [uncurry_apply_pair]
    try dsimp only at h2
    rw [hp1] at h2
    split
    swap
    · rename_i e
      split at h2
      · obtain ⟨_, hc, -⟩ := h2; cases hc
      rename_i hl2
      cases h2
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      simp only [except_ok_bind, ne_eq, hl0, hl1, hl2, except_error_bind]
      rfl
    rename_i val2
    split at h2
    swap; · cases h2
    rename_i w2 hl2
    obtain ⟨v2, hv2, hval2, hp2⟩ := h2
    cases hv2
    step as ⟨rp3, h3⟩
    obtain ⟨r3, p3⟩ := rp3
    simp only [uncurry_apply_pair]
    try dsimp only at h3
    rw [hp2] at h3
    split
    swap
    · rename_i e
      split at h3
      · obtain ⟨_, hc, -⟩ := h3; cases hc
      rename_i hl3
      cases h3
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      simp only [except_ok_bind, ne_eq, hl0, hl1, hl2, hl3, except_error_bind]
      rfl
    rename_i val3
    split at h3
    swap; · cases h3
    rename_i w3 hl3
    obtain ⟨v3, hv3, hval3, hp3⟩ := h3
    cases hv3
    -- the section's byte size
    have hU : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    have hmul := U64.checked_mul_bv_spec val2 val1
    rcases hm : val2.checked_mul val1 with _ | prod
    · rw [hm] at hmul
      simp only [lift, Std.bind_ok, core.option.Option.ok_or_none, WP.spec_ok, SumAgrees, Agrees]
      have hc : checkedU64 (w2 * w1) = none := checkedU64_ge (by rw [← hval2, ← hval1]; omega)
      simp only [except_ok_bind, ne_eq, hl0, hl1, hl2, hl3, hc, except_error_bind]
      rfl
    rw [hm] at hmul
    obtain ⟨hmb, hprod, -⟩ := hmul
    simp only [lift, Std.bind_ok, core.option.Option.ok_or_some]
    have hcm : checkedU64 (w2 * w1) = some (w2 * w1) := checkedU64_lt (by rw [← hval2, ← hval1]; omega)
    rw [hval2, hval1] at hprod
    -- the directory checks
    have hi1 : (UScalar.cast .U64 (i.wrapping_add 1#usize)).val = i.val + 1 := by
      have hsz := usize_size_64 w64
      have h1 : (1#usize : Usize).val = 1 := by scalar_tac
      have : i.val < 20 := by simp only [sectionCount] at hn; omega
      rw [UScalar.cast_val_eq, Usize.wrapping_add_val_eq, h1, hsz]
      simp only [UScalarTy.U64_numBits_eq]; omega
    rw [arr_index Kernel.flat.WIDTHS i (by simp only [sectionCount] at hn; omega)]
    have hw := widths_val i.val (by simp only [sectionCount] at hn; omega)
    by_cases d1 : (val0 != UScalar.cast .U64 (i.wrapping_add 1#usize)) = true
    · simp only [d1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [bne_val, hi1, hval0] at d1
      simp only [except_ok_bind, ne_eq, not_false_eq_true, hl0, hl1, hl2, hl3, hcm, d1, except_error_bind]
      rfl
    simp only [d1, ↓reduceIte, Bool.false_eq_true, Std.bind_ok]
    rw [bne_val, hi1, hval0, not_not] at d1
    by_cases d2 : (val1 != Kernel.flat.WIDTHS.val[i.val]!) = true
    · simp only [d2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [bne_val, hw, hval1] at d2
      simp only [except_ok_bind, ne_eq, not_true_eq_false, not_false_eq_true, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, d2, except_error_bind]
      rfl
    simp only [d2, ↓reduceIte, Bool.false_eq_true]
    rw [bne_val, hw, hval1, not_not] at d2
    by_cases d3 : (val3 != endv) = true
    · simp only [d3, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [bne_val, hval3] at d3
      simp only [except_ok_bind, ne_eq, not_true_eq_false, not_false_eq_true, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, d3, except_error_bind]
      rfl
    simp only [d3, ↓reduceIte, Bool.false_eq_true]
    rw [bne_val, hval3, not_not] at d3
    step as ⟨i8, hi8⟩
    have h8 : (8#u64 : U64).val = 8 := by scalar_tac
    have hz : (0#u64 : U64).val = 0 := by scalar_tac
    by_cases d4 : (i8 != 0#u64) = true
    · simp only [d4, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [bne_val, hi8, hz, hval3] at d4
      simp only [except_ok_bind, ne_eq, not_true_eq_false, not_false_eq_true, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, iff_true_intro d3, d4, except_error_bind]
      rfl
    simp only [d4, ↓reduceIte, Bool.false_eq_true]
    rw [bne_val, hi8, hz, hval3, not_not] at d4
    -- the section's end
    have hadd := U64.checked_add_bv_spec val3 prod
    rcases ha : val3.checked_add prod with _ | sm
    · rw [ha] at hadd
      simp only [core.option.Option.ok_or_none, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      have hc : checkedU64 (w3 + w2 * w1) = none := checkedU64_ge (by rw [← hval3, ← hprod]; omega)
      simp only [except_ok_bind, ne_eq, not_true_eq_false, ↓reduceIte, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, iff_true_intro d3, iff_true_intro d4, or_self, false_or, hc, except_error_bind]
      rfl
    rw [ha] at hadd
    obtain ⟨-, hsmv, -⟩ := hadd
    rw [hval3, hprod] at hsmv
    simp only [core.option.Option.ok_or_some, Std.bind_ok]
    have hcs1 : checkedU64 (w3 + w2 * w1) = some (w3 + w2 * w1) := checkedU64_lt (by
      rw [← hsmv]; have := sm.hBounds; simpa [UScalarTy.U64_numBits_eq] using this)
    have h7 : (7#u64 : U64).val = 7 := by scalar_tac
    have hadd7 := U64.checked_add_bv_spec sm 7#u64
    rcases hb : sm.checked_add 7#u64 with _ | pad
    · rw [hb] at hadd7
      simp only [core.option.Option.ok_or_none, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      have hc : checkedU64 (w3 + w2 * w1 + 7) = none := checkedU64_ge (by rw [← hsmv, ← h7]; omega)
      simp only [except_ok_bind, ne_eq, not_true_eq_false, ↓reduceIte, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, iff_true_intro d3, iff_true_intro d4, or_self, false_or, hcs1, hc, except_error_bind]
      rfl
    rw [hb] at hadd7
    obtain ⟨-, hpadv, -⟩ := hadd7
    rw [hsmv, h7] at hpadv
    simp only [core.option.Option.ok_or_some, Std.bind_ok]
    have hcs2 : checkedU64 (w3 + w2 * w1 + 7) = some (w3 + w2 * w1 + 7) := checkedU64_lt (by
      rw [← hpadv]; have := pad.hBounds; simpa [UScalarTy.U64_numBits_eq] using this)
    have hend : (pad &&& ~~~7#u64).val = alignDown8 (w3 + w2 * w1 + 7) := by rw [and_not7_val, hpadv]
    have hmax : (IScalar.hcast .U64 core.num.Isize.MAX).val = Isize.max.toNat := by
      rw [IScalar.hcast_val_eq]
      simp [core.num.Isize.MAX, Isize.max, Isize.numBits, w64, UScalarTy.U64_numBits_eq]
    by_cases e1 : pad &&& ~~~7#u64 > file_len
    · simp only [e1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [gt_iff_lt, UScalar.lt_equiv, hend, hfl] at e1
      simp only [except_ok_bind, ne_eq, not_true_eq_false, ↓reduceIte, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, iff_true_intro d3, iff_true_intro d4, or_self, false_or, hcs1, hcs2, gt_iff_lt, e1, true_or, except_error_bind]
      rfl
    simp only [e1, ↓reduceIte]
    rw [gt_iff_lt, UScalar.lt_equiv, hend, hfl] at e1
    by_cases e2 : prod > IScalar.hcast .U64 core.num.Isize.MAX
    · simp only [e2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [gt_iff_lt, UScalar.lt_equiv, hmax, hprod] at e2
      simp only [except_ok_bind, ne_eq, not_true_eq_false, ↓reduceIte, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, iff_true_intro d3, iff_true_intro d4, or_self, false_or, hcs1, hcs2, gt_iff_lt, hfi, e2, or_true, except_error_bind]
      rfl
    simp only [e2, ↓reduceIte]
    rw [gt_iff_lt, UScalar.lt_equiv, hmax, hprod] at e2
    -- the section's count
    step as ⟨r7, hr7⟩
    split at hr7
    swap
    · rename_i hcnt
      subst hr7
      simp only [core.result.Result.map_err_err,
        Kernel.flat.read_directory.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection,
        Kernel.flat.read_directory.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection.call_once,
        Std.bind_ok, bind_tc_ok, WP.spec_ok, SumAgrees, Agrees]
      rw [hval2] at hcnt
      have hgt : f.usizeMax < w2 := by rw [hfu]; omega
      simp only [except_ok_bind, ne_eq, not_true_eq_false, ↓reduceIte, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, iff_true_intro d3, iff_true_intro d4, or_self, or_false, false_or, hcs1, hcs2, gt_iff_lt, e1, hfi, e2, hgt, except_error_bind]
      rfl
    rename_i hcnt
    obtain ⟨val7, rfl, hval7⟩ := hr7
    have hcnt' : ¬ w2 > f.usizeMax := by rw [hfu, ← hval2]; omega
    simp only [core.result.Result.map_err_ok, Std.bind_ok]
    -- the next state
    have hi20 : i.val < 20 := by simp only [sectionCount] at hn; omega
    simp only [arr_update _ i hi20, Std.bind_ok, uncurry_apply_pair]
    simp only [except_ok_bind, ne_eq, not_true_eq_false, ↓reduceIte, hl0, hl1, hl2, hl3, hcm, iff_true_intro d1, iff_true_intro d2, iff_true_intro d3, iff_true_intro d4, or_self, or_false, false_or, hcs1, hcs2, gt_iff_lt, e1, hfi, e2, hfu]
    have hcnt2 : ¬ Usize.max < w2 := by rw [hval2] at hcnt; omega
    simp only [hcnt2, ↓reduceIte, except_ok_bind]
    have hsz := usize_size_64 w64
    have h1 : (1#usize : Usize).val = 1 := by scalar_tac
    have hiv : (i.wrapping_add 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, h1, hsz]; omega
    have hcl : cs.length = i.val := hcs
    have key := ih (i.wrapping_add 1#usize) p3 (pad &&& ~~~7#u64) (counts.set i val7)
      (starts.set i (UScalar.cast .Usize val3)) (ends.set i (UScalar.cast .Usize (val3.wrapping_add prod)))
      (cs ++ [w2]) (offs ++ [w3]) (by rw [hiv]; omega) (by simp [hcs, hiv]) (by simp [hoffs, hiv]) ?inv
    · rw [hiv, hend, hp3] at key
      simpa only [List.append_assoc, List.singleton_append] using key
    case inv =>
      intro j hj
      rw [hiv] at hj
      rw [set_getElem! _ _ _ _ hi20, set_getElem! _ _ _ _ hi20, set_getElem! _ _ _ _ hi20]
      by_cases hji : j = i.val
      · subst hji
        simp only [↓reduceIte]
        have ec : (cs ++ [w2])[i.val]! = w2 := by rw [← hcl]; exact append_get_eq
        have eo : (offs ++ [w3])[i.val]! = w3 := by rw [← hoffs]; exact append_get_eq
        have hwj : widths[i.val]! = w1 := by rw [d2, List.getElem!_eq_getElem?_getD]; rfl
        rw [ec, eo, hwj]
        have hw : 2 ^ UScalarTy.Usize.numBits = 2 ^ 64 := by simp [UScalarTy.numBits, w64]
        have b3 : w3 < 2 ^ 64 := by rw [← hval3]; have := val3.hBounds; simpa using this
        have bs : w3 + w2 * w1 < 2 ^ 64 := by rw [← hsmv]; have := sm.hBounds; simpa using this
        refine ⟨by rw [hval7, hval2], ?_, ?_, ?_⟩
        · rw [UScalar.cast_val_eq, hval3, hw, Nat.mod_eq_of_lt b3]
        · rw [UScalar.cast_val_eq, U64.wrapping_add_val_eq, hval3, hprod, hw]
          have : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
          rw [this, Nat.mod_eq_of_lt bs, Nat.mod_eq_of_lt bs]
        · simp only [alignDown8, Nat.not_lt] at e1
          omega
      · have hjl : j < i.val := by omega
        simp only [hji, ↓reduceIte]
        rw [append_get_lt (by omega), append_get_lt (by omega)]
        exact hinv j hjl

theorem read_directory_spec (all : Slice U8) (source : U64 × U64) (fp : U64)
    (w64 : System.Platform.numBits = 64) :
    Kernel.flat.read_directory all source fp ⦃ r =>
      Agrees r (loadDirectory (formatOf source fp) (bytesOf all)) ⦄ := by
  obtain ⟨s1, s2⟩ := source
  unfold Kernel.flat.read_directory
  step as ⟨file_len, hfl⟩
  step as ⟨r0, p0, h0⟩
  split
  · rename_i val
    split at h0
    swap; · cases h0
    rename_i hle0
    obtain ⟨s0, hs0, hsv0, hp0⟩ := h0
    cases hs0
    have hb0 := bytesAt_ok all hle0 hsv0
    step as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok]
      rename_i hbt
      have hne : u8s val.val ≠ magic := by
        rw [← magic_eq, Ne, u8s_inj]; simpa [hbt] using hb.symm
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hne, ne_eq, not_false_eq_true, ↓reduceIte,
        except_error_bind]
      rfl
    rename_i hbf
    have hmg : u8s val.val = magic := by
      rw [← magic_eq, u8s_inj]; simpa [hbf] using hb.symm
    -- the version word
    step as ⟨r1, p1, h1⟩
    rw [hp0] at h1
    split
    swap
    · rename_i e
      split at h1
      · obtain ⟨_, hc, -⟩ := h1; cases hc
      rename_i hl1
      cases h1
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte,
        readWord, Nat.reduceAdd, hl1, except_error_bind]
      rfl
    rename_i val1
    split at h1
    swap; · cases h1
    rename_i w1 hl1
    obtain ⟨v1, hv1, hval1, hp1⟩ := h1
    cases hv1
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, version_val, hval1] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte,
        readWord, Nat.reduceAdd, hl1, hne, not_false_eq_true, except_error_bind]
      rfl
    rename_i hver
    rw [bne_val, version_val, hval1, not_not] at hver
    -- the hash identifier
    step as ⟨r2, p2, h2⟩
    rw [hp1] at h2
    split
    swap
    · rename_i e
      split at h2
      · obtain ⟨_, hc, -⟩ := h2; cases hc
      rename_i hle2
      cases h2
      simp only [WP.spec_ok]
      have hb2 : bytesAt (bytesOf all) (0 + 8 + 8) 24 = none := by rw [bytesAt_bytesOf, ite_eq_right hle2]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, hb2, except_error_bind]
      rfl
    rename_i val2
    split at h2
    swap; · cases h2
    rename_i hle2
    obtain ⟨s2, hs2, hsv2, hp2⟩ := h2
    cases hs2
    have hb2 := bytesAt_ok all hle2 hsv2
    step as ⟨b2, hb2'⟩
    split
    · simp only [WP.spec_ok]
      rename_i hbt
      have hne : u8s val2.val ≠ hashId := by
        rw [← hash_eq, Ne, u8s_inj]; simpa [hbt] using hb2'.symm
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, not_false_eq_true, hb2, hne, except_error_bind]
      rfl
    rename_i hbf2
    have hhs : u8s val2.val = hashId := by
      rw [← hash_eq, u8s_inj]; simpa [hbf2] using hb2'.symm
    -- the ABI fingerprint
    step as ⟨r3, p3, h3⟩
    rw [hp2] at h3
    split
    swap
    · rename_i e
      split at h3
      · obtain ⟨_, hc, -⟩ := h3; cases hc
      rename_i hl3
      cases h3
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, hb2, hhs, hl3, except_error_bind]
      rfl
    rename_i val3
    split at h3
    swap; · cases h3
    rename_i w3 hl3
    obtain ⟨v3, hv3, hval3, hp3⟩ := h3
    cases hv3
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hval3] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, not_false_eq_true, hb2, hhs, hl3, hne, except_error_bind]
      rfl
    rename_i hc3
    rw [bne_val, hval3, not_not] at hc3
    -- the export identity
    step as ⟨r4, p4, h4⟩
    rw [hp3] at h4
    split
    swap
    · rename_i e
      split at h4
      · obtain ⟨_, hc, -⟩ := h4; cases hc
      rename_i hl4
      cases h4
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, hb2, hhs, hl3, hc3, hl4, except_error_bind]
      rfl
    rename_i val4
    split at h4
    swap; · cases h4
    rename_i w4 hl4
    obtain ⟨v4, hv4, hval4, hp4⟩ := h4
    cases hv4
    step as ⟨r5, p5, h5⟩
    rw [hp4] at h5
    split
    swap
    · rename_i e
      split at h5
      · obtain ⟨_, hc, -⟩ := h5; cases hc
      rename_i hl5
      cases h5
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, hb2, hhs, hl3, hc3, hl4, hl5, except_error_bind]
      rfl
    rename_i val5
    split at h5
    swap; · cases h5
    rename_i w5 hl5
    obtain ⟨v5, hv5, hval5, hp5⟩ := h5
    cases hv5
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hval4] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hne, except_error_bind, false_and]
      rfl
    rename_i hc4
    rw [bne_val, hval4, not_not] at hc4
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hval5] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hne, except_error_bind]
      rfl
    rename_i hc5
    rw [bne_val, hval5, not_not] at hc5
    -- the declaration count
    step as ⟨r6, p6, h6⟩
    rw [hp5] at h6
    split
    swap
    · rename_i e
      split at h6
      · obtain ⟨_, hc, -⟩ := h6; cases hc
      rename_i hl6
      cases h6
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, except_error_bind]
      rfl
    rename_i val6
    split at h6
    swap; · cases h6
    rename_i w6 hl6
    obtain ⟨v6, hv6, hval6, hp6⟩ := h6
    cases hv6
    step as ⟨r7, hr7⟩
    split at hr7
    swap
    · rename_i hcnt
      subst hr7
      simp only [core.result.Result.map_err_err,
        Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection,
        Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection.call_once,
        Std.bind_ok, bind_tc_ok, WP.spec_ok]
      have hgt : Usize.max < w6 := by omega
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hgt, except_error_bind]
      rfl
    rename_i hcnt
    obtain ⟨val7, rfl, hval7⟩ := hr7
    simp only [core.result.Result.map_err_ok, Std.bind_ok]
    have hcnt' : ¬ Usize.max < w6 := by omega
    -- the section count
    step as ⟨r8, p8, h8⟩
    rw [hp6] at h8
    split
    swap
    · rename_i e
      split at h8
      · obtain ⟨_, hc, -⟩ := h8; cases hc
      rename_i hl8
      cases h8
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, except_error_bind]
      rfl
    rename_i val8
    split at h8
    swap; · cases h8
    rename_i w8 hl8
    obtain ⟨v8, hv8, hval8, hp8⟩ := h8
    cases hv8
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = sectionCount := by
      rw [hi3]; unfold Kernel.flat.SECTIONS; rw [UScalar.cast_val_eq]; simp [sectionCount]
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hi3v, hval8] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hne, except_error_bind]
      rfl
    rename_i hc8
    rw [bne_val, hi3v, hval8, not_not] at hc8
    -- the file length
    step as ⟨r9, p9, h9⟩
    rw [hp8] at h9
    split
    swap
    · rename_i e
      split at h9
      · obtain ⟨_, hc, -⟩ := h9; cases hc
      rename_i hl9
      cases h9
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hc8, hl9, except_error_bind]
      rfl
    rename_i val9
    split at h9
    swap; · cases h9
    rename_i w9 hl9
    obtain ⟨v9, hv9, hval9, hp9⟩ := h9
    cases hv9
    have hflv : file_len.val = (bytesOf all).size := by
      rw [hfl, bytesOf_size, UScalar.cast_val_eq, Slice.len_val]
      apply Nat.mod_eq_of_lt
      have := Slice.length_ineq all
      have : Usize.max < 2 ^ 64 := by simp [Usize.max, Usize.numBits, w64]
      simp only [UScalarTy.numBits]
      have : all.length = all.val.length := rfl
      omega
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hflv, hval9] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hc8, hl9, hne, except_error_bind]
      rfl
    rename_i hc9
    rw [bne_val, hflv, hval9, not_not] at hc9
    step with header_spec as ⟨hd, hhd⟩
    have hload : loadDirectory (formatOf (s1, s2) fp) (bytesOf all) =
        (readEntries (formatOf (s1, s2) fp) (bytesOf all) 20 0 headerLen 88 >>= fun x =>
          tailOf (bytesOf all) val7.val x.1 x.2.1 x.2.2) := by
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, true_and, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hc8, hl9, hval7, hval6, hc9, not_true_eq_false]
      rfl
    rw [hload]
    have hp9' : p9.val = 88 := by rw [hp9]
    step with loop_spec all (formatOf (s1, s2) fp) rfl rfl w64 s1 s2 fp file_len hflv val val2 val4 val5 val7
      Kernel.flat.HASH Kernel.flat.MAGIC Kernel.flat.VERSION Kernel.flat.SECTIONS hd 20 0#usize p9 hd
      (Array.repeat 20#usize 0#usize) (Array.repeat 20#usize 0#usize) (Array.repeat 20#usize 0#usize) [] []
      (by simp [sectionCount]) (by simp) (by simp) (by simp) as ⟨sres, hsres⟩
    rw [hp9', hhd] at hsres
    split <;> simp only [WP.spec_ok] <;> simpa [SumAgrees] using hsres
  · rename_i e
    split at h0
    · obtain ⟨s, hs, -⟩ := h0; cases hs
    rename_i h0'
    cases h0
    simp only [WP.spec_ok]
    have hb : bytesAt (bytesOf all) 0 8 = none := by
      rw [bytesAt_bytesOf, ite_eq_right h0']
    unfold loadDirectory
    simp only [readBytes, hb]
    rfl

/-- An iterator's successive `next` calls returning `xs`, then nothing. -/
inductive Runs {I T : Type _} (inst : core.iter.traits.iterator.Iterator I T) : I → List T → Prop where
  | done {i j} (next : inst.next i = .ok (none, j)) : Runs inst i []
  | more {i j x xs} (next : inst.next i = .ok (some x, j)) (rest : Runs inst j xs) :
    Runs inst i (x :: xs)

/-- Collecting an iterator gives what its `next` calls return, in order. -/
theorem iterToList_of_runs {I T : Type _} {inst : core.iter.traits.iterator.Iterator I T}
    {i xs} (h : Runs inst i xs) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList inst i acc = .ok (acc.reverse ++ xs) := by
  induction h generalizing acc with
  | done next =>
    rw [alloc.vec.FromIteratorVec.iterToList, next]
    simp
  | @more i j x xs next rest ih =>
    rw [alloc.vec.FromIteratorVec.iterToList, next]
    simp [ih]

/-- The end-of-input rejection becomes the error `read_exact` gives on an empty input. -/
theorem into_io_eof : Kernel.flat.Rejection.into_io .Eof = ok alloc.io.read.readExactEof := by
  unfold Kernel.flat.Rejection.into_io
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, Std.bind_ok, lift, Array.to_slice_mut, Array.make,
    Std.Array.empty, Std.Array.to_slice, Shared0SliceU8.Insts.AllocIoReadRead.read_exact,
    core.result.Result.unwrap_err, core.slice.index.Slice.index]
  simp

/-- An observation of a backing reads the backing's bytes. -/
theorem observe_read {mapped : _root_.flat.mapped.Mapped} {all : Slice U8} {aligned : Bool}
    (hobs : Kernel.flat.observe mapped = ok (all, aligned)) : _root_.flat.mapped.Mapped.read mapped = ok all := by
  unfold Kernel.flat.observe at hobs
  obtain ⟨a, ha, hobs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hobs
  obtain ⟨_, -, hobs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hobs
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hobs)
  exact ha

/-- The sections `from_mapped` collects run through the backing's range between each pair of
bounds. -/
theorem runs_sections (mapped : _root_.flat.mapped.Mapped) :
    ∀ (xs ys : List Usize), xs.length = ys.length →
      Runs (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
              (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 20#usize)
              (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 20#usize))
            Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize)
          Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData)
        ⟨⟨⟨⟨xs⟩, ⟨ys⟩⟩, ()⟩, mapped⟩
        (List.zipWith (fun s e => Kernel.flat.Data.Loaded mapped ⟨s, e⟩) xs ys)
  | [], [], _ => .done (by
      simp [Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
        Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair,
        Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, StdModel.mapIterator,
        StdModel.mapNext, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
        StdModel.arrayNext,
        Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize.call_mut,
        Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData.call_mut,
        _root_.flat.mapped.Mapped.Insts.CoreCloneClone.clone]
      rfl)
  | x :: xs, y :: ys, h => .more (by
      simp [Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
        Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair,
        Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, StdModel.mapIterator,
        StdModel.mapNext, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
        StdModel.arrayNext,
        Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize.call_mut,
        Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData.call_mut,
        _root_.flat.mapped.Mapped.Insts.CoreCloneClone.clone]) (runs_sections mapped xs ys (by simpa using h))
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A loaded image is a directory's: its declaration count, and each section the backing's byte
range the directory gives it. -/
def ImageOf (mapped : _root_.flat.mapped.Mapped) :
    core.result.Result (alloc.sync.Arc Kernel.flat.Image) core.io.error.Error →
      Except LoadError Directory → Prop
  | .Ok img, .ok d => img.count.val = d.count ∧ img.sections.val.length = sectionCount ∧
      ∀ i < sectionCount, ∃ range : core.ops.range.Range Usize,
        img.sections.val[i]? = some (Kernel.flat.Data.Loaded mapped range) ∧
          range.start.val = d.offsets[i]! ∧ range.end.val = d.offsets[i]! + d.counts[i]! * widths[i]!
  | .Err _, .error _ => True
  | _, _ => False

/-- `Image::from_mapped` over a backing observed 8-byte aligned. -/
theorem from_mapped_spec (mapped : _root_.flat.mapped.Mapped) (source : U64 × U64) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) {fp : U64}
    (hfp : _root_.flat.fingerprint = ok fp) (w64 : System.Platform.numBits = 64) :
    Kernel.flat.Image.from_mapped mapped source ⦃ r =>
      ImageOf mapped r (loadDirectory (formatOf source fp) (bytesOf all)) ⦄ := by
  unfold Kernel.flat.Image.from_mapped
  rw [hobs]
  simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hfp]
  step with read_directory_spec all source _ w64 as ⟨r, hr⟩
  rcases hl : loadDirectory (formatOf source fp) (bytesOf all) with e' | d <;>
    rw [hl] at hr <;> rcases r with l | e <;> simp only [Agrees] at hr
  · -- a rejection
    simp only [core.result.Result.map_err_err,
      Kernel.flat.Rejection.into_io.Insts.CoreOpsFunctionFnOnceTupleRejectionError,
      Kernel.flat.Rejection.into_io.Insts.CoreOpsFunctionFnOnceTupleRejectionError.call_once]
    cases e
    case Eof =>
      simp [into_io_eof, WP.spec_ok, ImageOf]
    all_goals simp [Kernel.flat.Rejection.into_io, _root_.flat.bad, WP.spec_ok, ImageOf]
  · -- an acceptance
    obtain ⟨hcount, hcl, hol, hrange⟩ := hr
    have hs : l.starts.val.length = l.ends.val.length := by
      rw [l.starts.property, l.ends.property]
    simp only [core.result.Result.map_err_ok, Std.bind_ok,
      Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.map,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.map,
      core.iter.traits.iterator.Iterator.collect.default,
      alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      iterToList_of_runs (runs_sections mapped _ _ hs), List.reverse_nil, List.nil_append, lift]
    have h20s : l.starts.val.length = 20 := l.starts.property
    have h20e : l.ends.val.length = 20 := l.ends.property
    have hlen : (List.zipWith (fun s e => Kernel.flat.Data.Loaded mapped ⟨s, e⟩) l.starts.val
        l.ends.val).length = 20 := by simp [h20s, h20e]
    have hmax : (List.zipWith (fun s e => Kernel.flat.Data.Loaded mapped ⟨s, e⟩) l.starts.val
        l.ends.val).length ≤ Usize.max := by rw [hlen]; scalar_tac
    rw [dite_eq_left hmax]
    simp only [Std.bind_ok, WP.spec_ok, ImageOf, alloc.sync.Arc.new]
    refine ⟨hcount, ?_, fun i hi => ?_⟩
    · simp only [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, hlen]; rfl
    have hi20 : i < 20 := by simpa [sectionCount] using hi
    obtain ⟨hst, hen⟩ := hrange i hi
    refine ⟨⟨l.starts.val[i]!, l.ends.val[i]!⟩, ?_, hst, hen⟩
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.getElem?_zipWith, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < l.starts.val.length),
      List.getElem?_eq_getElem (by omega : i < l.ends.val.length)]

/-- `Image::load`, the loader's entry point, over a backing observed 8-byte aligned. -/
theorem load_spec (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8))))
    (source : U64 × U64) (all : Slice U8)
    (hobs : Kernel.flat.observe (⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ : _root_.flat.mapped.Mapped) = ok (all, true)) {fp : U64}
    (hfp : _root_.flat.fingerprint = ok fp) (w64 : System.Platform.numBits = 64) :
    Kernel.flat.Image.load backing source ⦃ r =>
      ImageOf (⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ : _root_.flat.mapped.Mapped) r (loadDirectory (formatOf source fp) (bytesOf all)) ⦄ := by
  unfold Kernel.flat.Image.load
  simp only [_root_.flat.mapped.Mapped.new, Std.bind_ok]
  exact from_mapped_spec _ source all hobs hfp w64

/-! ### The section accessors -/

/-- Each section of a laid directory ends within the file. -/
theorem laid_bound {size : Nat} :
    ∀ {i e : Nat} {ns offs : List Nat} {last : Nat}, Laid size i e ns offs last →
      ∀ j < ns.length, offs[j]! + ns[j]! * widths.getD (i + j) 0 ≤ size
  | _, _, [], [], _, _, j, hj => absurd hj (by simp)
  | i, e, n :: ns, o :: offs, last, ⟨_, _, hle, hrest⟩, j, hj => by
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero, Nat.add_zero]
      simp only [alignUp8, alignDown8] at hle
      omega
    | succ j =>
      have := laid_bound hrest j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  | _, _, [], _ :: _, _, h, _, _ | _, _, _ :: _, [], _, h, _, _ => h.elim

/-- The sections of an accepted directory lie within the file. -/
theorem rangeOf_le {f : ImageFormat} {b : ByteArray} {d : Directory} (h : loadDirectory f b = .ok d)
    {id : Nat} (h1 : 1 ≤ id) (h17 : id ≤ sectionCount) : (d.rangeOf id).2 ≤ b.size := by
  obtain ⟨hlen, hlaid, -⟩ := loadDirectory_ok h
  have := laid_bound hlaid (id - 1) (by rw [hlen]; simp only [sectionCount] at h17 ⊢; omega)
  simp only [Directory.rangeOf, Directory.countOf, List.getD_eq_getElem?_getD, Nat.zero_add] at this ⊢
  simpa [List.getElem!_eq_getElem?_getD] using this

/-- The bytes of a section loaded from an observed backing: the backing's range. -/
theorem data_bytes_loaded (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) (r : core.ops.range.Range Usize)
    (h1 : r.start.val ≤ r.end.val) (h2 : r.end.val ≤ all.val.length) :
    Kernel.flat.Data.bytes (.Loaded mapped r) ⦃ s => s.val = all.val.slice r.start.val r.end.val ⦄ := by
  unfold Kernel.flat.Data.bytes
  simp only [Kernel.flat.mapped_bytes, observe_read hobs, Std.bind_ok, uncurry_apply_pair,
    core.ops.range.Range.Insts.CoreCloneClone.clone, core.clone.impls.CloneUsize.clone,
    core.slice.index.Slice.index]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ ?_ ?_)
  · intro s hs; exact hs.1
  · simpa [UScalar.le_equiv] using h1
  · exact h2

theorem wrapping_sub_one_val (id : Usize) (h1 : 1 ≤ id.val) :
    (id.wrapping_sub 1#usize).val = id.val - 1 := by
  have h1' : (1#usize : Usize).val = 1 := by scalar_tac
  have := usize_size_ge
  rw [Usize.wrapping_sub_val_eq, h1']
  rw [show id.val + (UScalar.size .Usize - 1) = UScalar.size .Usize + (id.val - 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by have := id.hBounds; rw [UScalar.size_def]; omega)]

/-- `Image::section_bytes` of an image `from_mapped` returned: the file's bytes in the section's
range. -/
theorem section_bytes_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) :
    Kernel.flat.Image.section_bytes img id ⦃ s =>
      s.val = all.val.slice (d.rangeOf id.val).1 (d.rangeOf id.val).2 ⦄ := by
  obtain ⟨-, -, hsec⟩ := himg
  obtain ⟨range, hget, hst, hen⟩ := hsec (id.val - 1) (by omega)
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  have hsub := wrapping_sub_one_val id h1
  have hr : (d.rangeOf id.val).1 = range.start.val ∧ (d.rangeOf id.val).2 = range.end.val := by
    simp only [Directory.rangeOf, Directory.countOf, List.getD_eq_getElem?_getD]
    simp only [hst, hen, List.getElem!_eq_getElem?_getD]
    exact ⟨rfl, rfl⟩
  rw [hr.2] at hle
  rw [hr.1, hr.2]
  unfold Kernel.flat.Image.section_bytes
  simp only [lift, Std.bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hsub]
  have hget' : img.sections[id.val - 1]? = some (Kernel.flat.Data.Loaded mapped range) := hget
  simp only [hget', Std.bind_ok]
  exact data_bytes_loaded mapped all hobs range (by rw [hen, hst]; omega) hle

/-- The little-endian number of a list of bytes. -/
def leValue : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leValue l

theorem pow_bytes_succ (n : Nat) : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  rw [Nat.mul_succ, Nat.pow_add]

theorem leValue_lt : ∀ l : List (BitVec 8), leValue l < 2 ^ (8 * l.length)
  | [] => by simp [leValue]
  | b :: l => by
    have ih := leValue_lt l
    have hb : b.toNat < 256 := b.isLt
    rw [List.length_cons, pow_bytes_succ]
    unfold leValue
    omega

theorem fromLEBytes_toNat : ∀ l : List (BitVec 8), (BitVec.fromLEBytes l).toNat = leValue l
  | [] => by simp [BitVec.fromLEBytes, leValue]
  | b :: l => by
    have ih := fromLEBytes_toNat l
    have hl := leValue_lt l
    have hb : b.toNat < 256 := b.isLt
    have e := pow_bytes_succ l.length
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, ih, List.length_cons, e]
    have h1 : b.toNat < 2 ^ (8 * l.length) * 256 := by omega
    have h2 : leValue l < 2 ^ (8 * l.length) * 256 := by omega
    have h3 : leValue l <<< 8 < 2 ^ (8 * l.length) * 256 := by rw [Nat.shiftLeft_eq]; omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, or_shl_add _ _ _ (by omega)]
    change _ = b.toNat + 256 * leValue l
    omega

theorem mapM_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_some_map f g l (fun y hy => h y (by simp [hy]))]
    rfl

/-- `u32::from_le_bytes`: the little-endian number of the four bytes. -/
theorem from_le_bytes_u32_val (a : Std.Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = leValue (a.val.map U8.bv) := by
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_toNat]

/-- The `u32` words of a byte list whose length is a multiple of four. -/
theorem decode_u32 (bs : List U8) (h : bs.length % 4 = 0) (hmax : bs.length / 4 ≤ Usize.max) :
    ∃ ws : Slice U32, KernelModel.FlatCast.decode core.num.U32.from_le_bytes bs = some ws ∧
      ws.val.length = bs.length / 4 ∧
      ∀ j < bs.length / 4, (ws.val[j]!).val = leValue (((bs.drop (j * 4)).take 4).map U8.bv) := by
  have h4 : (4#usize : Usize).val = 4 := by scalar_tac
  unfold KernelModel.FlatCast.decode
  simp only [h4, h, ne_eq, not_true_eq_false, or_false, OfNat.ofNat_ne_zero, ↓reduceIte]
  let g : Nat → U32 := fun i =>
    if hl : (List.take 4 (List.drop (i * 4) bs)).length = 4 then
      core.num.U32.from_le_bytes (Std.Array.from (List.take 4 (List.drop (i * 4) bs)) (by rw [hl]; rfl))
    else 0#u32
  have hlen : ∀ i ∈ List.range (bs.length / 4), (List.take 4 (List.drop (i * 4) bs)).length = 4 := by
    intro i hi
    simp only [List.mem_range] at hi
    simp only [List.length_take, List.length_drop]
    omega
  rw [mapM_some_map _ g _ (fun i hi => by simp only [g, hlen i hi, _root_.dite_true])]
  have hb : (List.map g (List.range (bs.length / 4))).length ≤ Usize.max := by simpa using hmax
  refine ⟨Slice.from _ hb, ?_, by simp, fun j hj => ?_⟩
  · simp [KernelModel.FlatCast.bounded]; exact hmax
  · have hl := hlen j (List.mem_range.mpr hj)
    simp only [Slice.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, g, hl, _root_.dite_true, from_le_bytes_u32_val, Std.Array.from_val]

theorem leValue_four (l : List U8) (h : l.length = 4) :
    leValue (l.map U8.bv) = (l[0]'(by omega)).val + 256 * ((l[1]'(by omega)).val + 256 *
      ((l[2]'(by omega)).val + 256 * (l[3]'(by omega)).val)) := by
  match l, h with
  | [a, b, c, e], _ =>
    simp only [List.map, leValue, Nat.mul_zero, Nat.add_zero]
    rfl

theorem u32s_eq (img : alloc.sync.Arc Kernel.flat.Image) (id : Usize) :
    Kernel.flat.Image.u32s img id = Std.bind (Kernel.flat.Image.section_bytes img id) (fun s =>
      bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U8.Insts.BytemuckPodPod)
        (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U32.Insts.BytemuckPodPod) s) := by
  unfold Kernel.flat.Image.u32s Kernel.flat.Image.section_bytes
  rw [Std.bind_assoc]; congr 1; funext i; rw [Std.bind_assoc]

/-- The `u32` words of a section's bytes: the reading's `u32At`. -/
theorem cast_u32_spec (all : Slice U8) (d : Directory) (id : Nat) (hle : d.hi id ≤ all.val.length)
    (hw : (d.hi id - d.lo id) % 4 = 0) (s : Slice U8) (hs : s.val = all.val.slice (d.lo id) (d.hi id)) :
    bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U8.Insts.BytemuckPodPod)
        (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U32.Insts.BytemuckPodPod) s ⦃ ws =>
      ws.val.length = (d.hi id - d.lo id) / 4 ∧
        ∀ j < ws.val.length, u32At (bytesOf all) d id j = some (ws.val[j]!).val ⦄ := by
  have hlohi : d.lo id ≤ d.hi id := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hslen : s.val.length = d.hi id - d.lo id := by
    rw [hs]; simp [List.slice]; omega
  have hmax : s.val.length / 4 ≤ Usize.max := by
    have := Slice.length_ineq s; omega
  obtain ⟨ws, hdec, hwl, hwv⟩ := decode_u32 s.val (by rw [hslen]; exact hw) hmax
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32, hdec, WP.spec_ok]
  refine ⟨by rw [hwl, hslen], fun j hj => ?_⟩
  rw [hwl, hslen] at hj
  have hin : d.lo id + 4 * (j + 1) ≤ d.hi id := by omega
  have hall : d.lo id + 4 * j + 4 ≤ all.val.length := by omega
  simp only [u32At, wordAt, ite_eq_left hin, leNat4_bytesOf, dite_eq_left hall]
  have h4 : (List.take 4 (List.drop (j * 4) s.val)).length = 4 := by simp; omega
  rw [hwv j (by rw [hslen]; exact hj), leValue_four _ h4]
  simp only [hs, List.slice, List.getElem_take, List.getElem_drop]
  simp only [Nat.mul_comm j 4, ← Nat.add_assoc, Nat.add_zero]

/-- `Image::u32s` of an image `from_mapped` returned: the section's little-endian words, each the
reading's `u32At`. -/
theorem u32s_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 4 = 0) :
    Kernel.flat.Image.u32s img id ⦃ ws => ws.val.length = (d.hi id.val - d.lo id.val) / 4 ∧
      ∀ j < ws.val.length, u32At (bytesOf all) d id.val j = some (ws.val[j]!).val ⦄ := by
  rw [u32s_eq]
  apply WP.spec_bind (section_bytes_spec mapped all hobs hd himg id h1 h17)
  intro s hs
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  exact cast_u32_spec all d id.val hle hw s hs

/-- `u64::from_le_bytes`: the little-endian number of the eight bytes. -/
theorem from_le_bytes_u64_val (a : Std.Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leValue (a.val.map U8.bv) := by
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_toNat]

/-- The `u64` words of a byte list whose length is a multiple of eight. -/
theorem decode_u64 (bs : List U8) (h : bs.length % 8 = 0) (hmax : bs.length / 8 ≤ Usize.max) :
    ∃ ws : Slice U64, KernelModel.FlatCast.decode core.num.U64.from_le_bytes bs = some ws ∧
      ws.val.length = bs.length / 8 ∧
      ∀ j < bs.length / 8, (ws.val[j]!).val = leValue (((bs.drop (j * 8)).take 8).map U8.bv) := by
  have h4 : (8#usize : Usize).val = 8 := by scalar_tac
  unfold KernelModel.FlatCast.decode
  simp only [h4, h, ne_eq, not_true_eq_false, or_false, OfNat.ofNat_ne_zero, ↓reduceIte]
  let g : Nat → U64 := fun i =>
    if hl : (List.take 8 (List.drop (i * 8) bs)).length = 8 then
      core.num.U64.from_le_bytes (Std.Array.from (List.take 8 (List.drop (i * 8) bs)) (by rw [hl]; rfl))
    else 0#u64
  have hlen : ∀ i ∈ List.range (bs.length / 8), (List.take 8 (List.drop (i * 8) bs)).length = 8 := by
    intro i hi
    simp only [List.mem_range] at hi
    simp only [List.length_take, List.length_drop]
    omega
  rw [mapM_some_map _ g _ (fun i hi => by simp only [g, hlen i hi, _root_.dite_true])]
  have hb : (List.map g (List.range (bs.length / 8))).length ≤ Usize.max := by simpa using hmax
  refine ⟨Slice.from _ hb, ?_, by simp, fun j hj => ?_⟩
  · simp [KernelModel.FlatCast.bounded]; exact hmax
  · have hl := hlen j (List.mem_range.mpr hj)
    simp only [Slice.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, g, hl, _root_.dite_true, from_le_bytes_u64_val, Std.Array.from_val]

theorem leValue_eight (l : List U8) (h : l.length = 8) :
    leValue (l.map U8.bv) = (l[0]'(by omega)).val + 256 * ((l[1]'(by omega)).val + 256 *
      ((l[2]'(by omega)).val + 256 * ((l[3]'(by omega)).val + 256 * ((l[4]'(by omega)).val + 256 *
      ((l[5]'(by omega)).val + 256 * ((l[6]'(by omega)).val + 256 * (l[7]'(by omega)).val)))))) := by
  match l, h with
  | [a, b, c, e, g, k, m, o], _ =>
    simp only [List.map, leValue, Nat.mul_zero, Nat.add_zero]
    rfl

theorem u64s_eq (img : alloc.sync.Arc Kernel.flat.Image) (id : Usize) :
    Kernel.flat.Image.u64s img id = Std.bind (Kernel.flat.Image.section_bytes img id) (fun s =>
      bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U8.Insts.BytemuckPodPod)
        (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U64.Insts.BytemuckPodPod) s) := by
  unfold Kernel.flat.Image.u64s Kernel.flat.Image.section_bytes
  rw [Std.bind_assoc]; congr 1; funext i; rw [Std.bind_assoc]

/-- `Image::u64s` of an image `from_mapped` returned: the section's little-endian words, each the
reading's `u64At`. -/
theorem u64s_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 8 = 0) :
    Kernel.flat.Image.u64s img id ⦃ ws => ws.val.length = (d.hi id.val - d.lo id.val) / 8 ∧
      ∀ j < ws.val.length, u64At (bytesOf all) d id.val j = some (ws.val[j]!).val ⦄ := by
  rw [u64s_eq]
  apply WP.spec_bind (section_bytes_spec mapped all hobs hd himg id h1 h17)
  intro s hs
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  have hlohi : d.lo id.val ≤ d.hi id.val := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hslen : s.val.length = d.hi id.val - d.lo id.val := by
    change s.val = all.val.slice (d.lo id.val) (d.hi id.val) at hs
    rw [hs]; simp [List.slice]; omega
  have hmax : s.val.length / 8 ≤ Usize.max := by
    have := Slice.length_ineq s; omega
  obtain ⟨ws, hdec, hwl, hwv⟩ := decode_u64 s.val (by rw [hslen]; exact hw) hmax
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU64, hdec, WP.spec_ok]
  refine ⟨by rw [hwl, hslen], fun j hj => ?_⟩
  rw [hwl, hslen] at hj
  have hin : d.lo id.val + 8 * (j + 1) ≤ d.hi id.val := by omega
  have hall : d.lo id.val + 8 * j + 8 ≤ all.val.length := by omega
  simp only [u64At, wordAt, ite_eq_left hin, leNat_bytesOf, dite_eq_left hall]
  have h4 : (List.take 8 (List.drop (j * 8) s.val)).length = 8 := by simp; omega
  rw [hwv j (by rw [hslen]; exact hj), leValue_eight _ h4]
  change s.val = all.val.slice (d.lo id.val) (d.hi id.val) at hs
  simp only [hs, List.slice, List.getElem_take, List.getElem_drop]
  simp only [Nat.mul_comm j 8, ← Nat.add_assoc, Nat.add_zero]

theorem records_eq (img : alloc.sync.Arc Kernel.flat.Image) (id : Usize) :
    Kernel.flat.Image.records img id = Std.bind (Kernel.flat.Image.section_bytes img id) (fun s => do
      let i2 ← lift (Std.Usize.wrapping_sub id 1#usize)
      let i3 ← Std.Array.index_usize Kernel.flat.WIDTHS i2
      let i4 ← lift (UScalar.cast .Usize i3)
      Slice.len s / i4) := by
  unfold Kernel.flat.Image.records Kernel.flat.Image.section_bytes
  rw [Std.bind_assoc]; congr 1; funext i; rw [Std.bind_assoc]

/-- `Image::records` of an image `from_mapped` returned: the section's record count. -/
theorem records_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) :
    Kernel.flat.Image.records img id ⦃ n => n.val = d.countOf id.val ⦄ := by
  rw [records_eq]
  apply WP.spec_bind (section_bytes_spec mapped all hobs hd himg id h1 h17)
  intro s hs
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  change s.val = all.val.slice (d.lo id.val) (d.hi id.val) at hs
  have hsub := wrapping_sub_one_val id h1
  have hid : (id.wrapping_sub 1#usize).val < 20 := by rw [hsub]; simp only [sectionCount] at h17; omega
  have hw := widths_val (id.val - 1) (by simp only [sectionCount] at h17; omega)
  have hwpos : 0 < widths.getD (id.val - 1) 0 := by
    have : id.val - 1 < 20 := by simp only [sectionCount] at h17; omega
    revert this; generalize id.val - 1 = k; revert k; decide
  simp only [lift, Std.bind_ok, arr_index Kernel.flat.WIDTHS _ hid, hsub]
  have hcast : (UScalar.cast .Usize (Kernel.flat.WIDTHS.val[id.val - 1]!)).val =
      widths.getD (id.val - 1) 0 := by
    rw [UScalar.cast_val_eq, hw]
    apply Nat.mod_eq_of_lt
    have : widths.getD (id.val - 1) 0 ≤ 32 := by
      have : id.val - 1 < 20 := by simp only [sectionCount] at h17; omega
      revert this; generalize id.val - 1 = k; revert k; decide
    have := usize_size_ge; rw [UScalar.size_def] at this; omega
  apply WP.spec_mono (Usize.div_spec (Slice.len s) (by rw [hcast]; omega))
  intro q hq
  rw [hq, Slice.len_val, hcast]
  have hslen : s.val.length = d.countOf id.val * widths.getD (id.val - 1) 0 := by
    rw [hs]
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, List.getD_eq_getElem?_getD] at hle ⊢
    simp [List.slice]; omega
  change s.val.length / _ = _
  rw [hslen, Nat.mul_div_cancel _ hwpos]

/-- The declaration index of an image `from_mapped` returned: its word view is the reading's
`DECL_INDEX` words. -/
theorem denseIndex_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) :
    Kernel.storage.packed.DenseIndex.new img Kernel.flat.DECL_INDEX ⦃ di =>
      Kernel.storage.packed.DenseIndex.as_slice di ⦃ ws =>
        ws.val.length = (d.hi DECL_INDEX - d.lo DECL_INDEX) / 4 ∧
          ∀ j < ws.val.length, u32At (bytesOf all) d DECL_INDEX j = some (ws.val[j]!).val ⦄ ⦄ := by
  have hid : (Kernel.flat.DECL_INDEX : Usize).val = DECL_INDEX := by
    unfold Kernel.flat.DECL_INDEX; rfl
  obtain ⟨-, -, hsec⟩ := himg
  obtain ⟨range, hget, hst, hen⟩ := hsec (DECL_INDEX - 1) (by decide)
  have hle := rangeOf_le hd (id := DECL_INDEX) (by decide) (by decide)
  rw [bytesOf_size] at hle
  have hsub := wrapping_sub_one_val Kernel.flat.DECL_INDEX (by rw [hid]; decide)
  rw [hid] at hsub
  unfold Kernel.storage.packed.DenseIndex.new Kernel.flat.Image.section
  simp only [lift, Std.bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hsub]
  have hget' : img.sections[DECL_INDEX - 1]? = some (Kernel.flat.Data.Loaded mapped range) := hget
  simp only [hget', Std.bind_ok, Kernel.flat.Data.Insts.CoreCloneClone.clone,
    _root_.flat.mapped.Mapped.Insts.CoreCloneClone.clone, core.ops.range.Range.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneUsize.clone, WP.spec_ok]
  unfold Kernel.storage.packed.DenseIndex.as_slice
  have hr : (d.rangeOf DECL_INDEX).1 = range.start.val ∧ (d.rangeOf DECL_INDEX).2 = range.end.val := by
    simp only [Directory.rangeOf, Directory.countOf, List.getD_eq_getElem?_getD]
    simp only [hst, hen, List.getElem!_eq_getElem?_getD]
    exact ⟨rfl, rfl⟩
  apply WP.spec_bind (data_bytes_loaded mapped all hobs range (by rw [hen, hst]; omega) (by rw [← hr.2]; exact hle))
  intro s hs
  apply cast_u32_spec all d DECL_INDEX hle ?_ s (by rw [hs, ← hr.1, ← hr.2])
  simp [Directory.hi, Directory.lo, Directory.rangeOf, widths, DECL_INDEX]

/-- `snapshot::decode::record` of an image `from_mapped` returned, in range: the reading's record. -/
theorem record_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hobs : Kernel.flat.observe mapped = ok (all, true)) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 4 = 0) (width i : Usize)
    (hin : i.val * width.val + width.val ≤ (d.hi id.val - d.lo id.val) / 4) :
    Kernel.snapshot.decode.record img id width i ⦃ s =>
      record (bytesOf all) d id.val width.val i.val = some (s.val.map (·.val)) ⦄ := by
  unfold Kernel.snapshot.decode.record
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  have hlen := Slice.length_ineq all
  have hmax : i.val * width.val + width.val ≤ Usize.max := by
    have : (d.hi id.val - d.lo id.val) / 4 ≤ all.val.length := by omega
    omega
  have hmul := Usize.checked_mul_bv_spec i width
  rcases hm : i.checked_mul width with _ | z
  · rw [hm] at hmul; omega
  rw [hm] at hmul
  obtain ⟨-, hz, -⟩ := hmul
  simp only [lift, Std.bind_ok, core.option.Option.expect, ofOption]
  apply WP.spec_bind (u32s_spec mapped all hobs hd himg id h1 h17 hw)
  intro ws ⟨hwl, hwv⟩
  have hadd : (z.wrapping_add width).val = i.val * width.val + width.val := by
    have hm : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    rw [Usize.wrapping_add_val_eq, hz, Nat.mod_eq_of_lt (by omega)]
  simp only [core.slice.index.Slice.index]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ ?_ ?_)
  · rintro s1 ⟨hs1, -⟩
    have hs : s1.val = (List.range width.val).map (fun k => ws.val[i.val * width.val + k]!) := by
      apply List.ext_getElem?
      intro k
      rw [hs1, hadd, hz]
      by_cases hk : k < width.val
      · rw [slice_getElem? _ _ _ _ (by omega), List.getElem?_map, List.getElem?_range hk]
        simp [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val * width.val + k < ws.val.length by omega)]
      · rw [List.getElem?_eq_none (by simp [List.slice]; omega),
          List.getElem?_eq_none (by simp; omega)]
    rw [hs, List.map_map]
    unfold record u32Slice
    rw [ite_eq_left hin]
    exact mapM_some_map _ _ _ (fun k hk => by rw [List.mem_range] at hk; exact hwv _ (by omega))
  · simp only [UScalar.le_equiv, hadd, hz]; omega
  · rw [hadd]; have : ws.length = ws.val.length := rfl; omega

/-! ### The input a loaded image gives -/

/-- `refresh_context` without forcing changes only the spelling context and its generation. -/
theorem refresh_context_shape {self r : Kernel.parse.Input}
    (h : Kernel.parse.views.Input.refresh_context self false = ok r) :
    ∃ c g, r = { self with context := c, generations := g } := by
  unfold Kernel.parse.views.Input.refresh_context at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  iterate 6 (obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h)
  split at h
  · cases Result.ok_injective h; exact ⟨_, _, rfl⟩
  · iterate 4 (obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h)
    cases Result.ok_injective h; exact ⟨_, _, rfl⟩

theorem refresh_context_env {self r : Kernel.parse.Input}
    (h : Kernel.parse.views.Input.refresh_context self false = ok r) : r.env = self.env := by
  obtain ⟨_, _, rfl⟩ := refresh_context_shape h
  rfl

/-- A returned `from_image` input's declaration map: the dense map over the `DECLS` base that
`base` builds and the `DECL_INDEX` index. -/
theorem from_image_decls {img : alloc.sync.Arc Kernel.flat.Image}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input}
    (h : Kernel.snapshot.thaw.from_image img threads = ok (.Ok input)) :
    ∃ n b di, Kernel.flat.Image.records img Kernel.flat.DECLS = ok n ∧
      Kernel.snapshot.thaw.base Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord img n = ok b ∧
      Kernel.storage.packed.DenseIndex.new img Kernel.flat.DECL_INDEX = ok di ∧
      Kernel.storage.Map.from_mapped_dense Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
        Kernel.U32.Insts.Leap_kernelStorageStableHash b di = ok input.env.decls := by
  unfold Kernel.snapshot.thaw.from_image at h
  iterate 50 (obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h)
  split at h
  swap
  · cases Result.ok_injective h
  obtain ⟨i19, e_i19, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a9, e_a9, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i20, e_i20, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i21, e_i21, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b8, e_b8, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨names, e_names, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a10, e_a10, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i22, e_i22, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i23, e_i23, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b9, e_b9, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨name_keys, e_name_keys, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a11, e_a11, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i24, e_i24, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i25, e_i25, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b10, e_b10, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i26, e_i26, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hs1, e_hs1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨name_map, e_name_map, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a12, e_a12, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i27, e_i27, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i28, e_i28, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b11, e_b11, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i29, e_i29, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hs2, e_hs2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨name_intern, e_name_intern, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a13, e_a13, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i30, e_i30, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i31, e_i31, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b12, e_b12, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i32, e_i32, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨di, e_di, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨decls, e_decls, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨input0, e_input0, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨e, e_e, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i33, e_i33, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨input1, e_input1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have ha13 : a13 = img := (Result.ok_injective e_a13).symm
  have hi30 : i30 = img := (Result.ok_injective e_i30).symm
  have hi32 : i32 = img := (Result.ok_injective e_i32).symm
  rw [hi30] at e_i31
  rw [ha13] at e_b12
  rw [hi32] at e_di
  refine ⟨i31, b12, di, e_i31, e_b12, e_di, ?_⟩
  have hin := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at hin
  subst hin
  rw [refresh_context_env e_input1]
  unfold Kernel.env.Environment.from_loaded at e_e
  obtain ⟨_, -, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  obtain ⟨a1, ea1, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  obtain ⟨_, -, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  have := Result.ok_injective e_e
  subst this
  have ha1 : a1 = decls := (Result.ok_injective ea1).symm
  subst ha1
  exact e_decls

/-- The page cache of a returned `from_image` input's declarations: the cache `Pages.new` built
over the `DECLS` records with the `(u32, Arc<Decl>)` page record, behind the `Base` of its map. -/
theorem from_image_decl_pages {img : alloc.sync.Arc Kernel.flat.Image}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input}
    (h : Kernel.snapshot.thaw.from_image img threads = ok (.Ok input)) :
    ∃ n pages b di, Kernel.flat.Image.records img Kernel.flat.DECLS = ok n ∧
      Kernel.storage.page_cache.Pages.new Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
        img n = ok pages ∧
      Kernel.storage.Base.from_packed Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord n pages = ok b ∧
      Kernel.storage.packed.DenseIndex.new img Kernel.flat.DECL_INDEX = ok di ∧
      Kernel.storage.Map.from_mapped_dense Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
        Kernel.U32.Insts.Leap_kernelStorageStableHash b di = ok input.env.decls := by
  obtain ⟨n, b, di, hn, hb, hdi, hm⟩ := from_image_decls h
  unfold Kernel.snapshot.thaw.base at hb
  obtain ⟨pages, hp, hb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
  exact ⟨n, pages, b, di, hn, hp, hb, hdi, hm⟩

end Leap.Image
