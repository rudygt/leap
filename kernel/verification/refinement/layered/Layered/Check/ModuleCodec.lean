import Kernel.Funs
import Layered.Check.ModuleUtf8
import LeapRefinement.Decode
import LeapRefinement.EndStatement.ModuleWire
import LeapRefinement.Models.Host

/-! # Section reader fields at their actual cursor -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement.ModuleWire
open Leap.Refinement.Models (vec_push_val)

namespace Layered.Check.ModuleCodec

def remainingBytes (r : parse.artifact.wire.Reader) : WireBytes :=
  r.remaining.val.map fun b => UInt8.ofNat b.val

/-- A successful slice lookup selects the head of the suffix at its index. -/
private theorem slice_drop_head {α : Type} {xs : Slice α} {i : Usize} {item : α}
    (read : Slice.index_usize xs i = Result.ok item) :
    xs.val.drop i.val = item :: xs.val.drop (i.val + 1) := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at read
  cases occurrence : xs.val[i.val]? with
  | none => simp [occurrence] at read
  | some selected =>
    simp only [occurrence] at read
    cases Result.ok_injective read
    obtain ⟨within, found⟩ := List.getElem?_eq_some_iff.mp occurrence
    rw [List.drop_eq_getElem_cons within, found]

/-- A successful byte read returns the requested prefix and keeps its complementary suffix. -/
theorem bytes_split {reader tail : parse.artifact.wire.Reader} {len : Usize} {field : Slice U8}
    (call : parse.artifact.wire.Reader.bytes reader len = Result.ok (.Ok field, tail)) :
    len.val ≤ reader.remaining.val.length ∧
    field.val = reader.remaining.val.take len.val ∧
    tail.remaining.val = reader.remaining.val.drop len.val := by
  by_cases truncated : len > Slice.len reader.remaining
  · simp only [parse.artifact.wire.Reader.bytes, ite_eq_left truncated] at call
    obtain ⟨_, _, rejected⟩ := bind_eq_ok call
    have impossible := congrArg Prod.fst (Result.ok_injective rejected)
    cases impossible
  · simp only [parse.artifact.wire.Reader.bytes, ite_eq_right truncated] at call
    obtain ⟨head, foundPrefix, call⟩ := bind_eq_ok call
    obtain ⟨suffix, foundSuffix, call⟩ := bind_eq_ok call
    have returned := Result.ok_injective call
    have prefixEq : head = field := by
      have same := congrArg Prod.fst returned
      injection same
    have suffixEq : suffix = tail.remaining :=
      congrArg (fun out => out.2.remaining) returned
    change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = Result.ok head at foundPrefix
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at foundPrefix
    have prefixSpec : len.val ≤ reader.remaining.val.length ∧
        head.val = reader.remaining.val.take len.val := by
      split at foundPrefix
      · rename_i bounded
        cases Result.ok_injective foundPrefix
        exact ⟨by scalar_tac, by simp [Slice.from_val, List.slice]⟩
      · simp at foundPrefix
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = Result.ok suffix at foundSuffix
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at foundSuffix
    have suffixSpec : suffix.val = reader.remaining.val.drop len.val := by
      split at foundSuffix
      · cases Result.ok_injective foundSuffix
        exact Slice.getElem!_val_drop _ _
      · simp at foundSuffix
    exact ⟨prefixSpec.1, prefixEq ▸ prefixSpec.2, suffixEq ▸ suffixSpec⟩

theorem reader_bytes_fields {r r' : parse.artifact.wire.Reader} {len : Usize} {field : Slice U8}
    (h : parse.artifact.wire.Reader.bytes r len = Result.ok (.Ok field, r')) :
    reads (takeBytes len.val) (remainingBytes r) (field.val.map fun b => UInt8.ofNat b.val)
      (remainingBytes r') := by
  obtain ⟨bound, hField, hRest⟩ := bytes_split h
  simp [reads, takeBytes, remainingBytes, bound, hField, hRest, List.map_take, List.map_drop]

private theorem fromLEBytes_value (bytes : List (BitVec 8)) :
    (BitVec.fromLEBytes bytes).toNat = bytes.foldr (fun b n => b.toNat + 256 * n) 0 := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    have width : 8 * bytes.length + 8 ≤ 8 * (b :: bytes).length := by simp [Nat.mul_add]
    rw [BitVec.fromLEBytes, BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
      BitVec.toNat_setWidth_of_le width, BitVec.toNat_append_eq_mul_add, ih]
    simp [Nat.add_comm, Nat.mul_comm]

private theorem word_value (bytes : Array U8 4#usize) :
    (core.num.U32.from_le_bytes bytes).val =
      leValue (bytes.val.map fun b => UInt8.ofNat b.val) := by
  change ((BitVec.fromLEBytes (bytes.val.map U8.bv)).cast (by simp) : BitVec 32).toNat = _
  rw [BitVec.toNat_cast, fromLEBytes_value]
  simp only [leValue, List.foldr_map]
  congr 1
  funext b n
  have h : b.val < 256 := b.bv.isLt
  simp [Nat.mod_eq_of_lt h]

theorem u128_from_le_bytes_val (bytes : Array U8 16#usize) :
    (core.num.U128.from_le_bytes bytes).val =
      leValue (bytes.val.map fun b => UInt8.ofNat b.val) := by
  change ((BitVec.fromLEBytes (bytes.val.map U8.bv)).cast (by simp) : BitVec 128).toNat = _
  rw [BitVec.toNat_cast, fromLEBytes_value]
  simp only [leValue, List.foldr_map]
  congr 1
  funext b n
  have h : b.val < 256 := b.bv.isLt
  simp [Nat.mod_eq_of_lt h]

theorem reader_u32_fields {r r' : parse.artifact.wire.Reader} {word : U32}
    (h : parse.artifact.wire.Reader.u32 r = Result.ok (.Ok word, r')) :
    reads readU32 (remainingBytes r) word.val (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.u32 at h
  obtain ⟨⟨result, tail⟩, hBytes, h⟩ := bind_eq_ok h
  cases result with
  | Err _ => cases Result.ok_injective h
  | Ok field =>
    obtain ⟨b₀, hb₀, h⟩ := bind_eq_ok h
    obtain ⟨b₁, hb₁, h⟩ := bind_eq_ok h
    obtain ⟨b₂, hb₂, h⟩ := bind_eq_ok h
    obtain ⟨b₃, hb₃, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨hWord, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases core.result.Result.Ok.inj hWord
    obtain ⟨bound, hField, _⟩ := bytes_split hBytes
    have length : field.val.length = 4 := by
      rw [hField, List.length_take, Nat.min_eq_left bound]
      rfl
    have h₀ : field.val = b₀ :: field.val.drop 1 := by
      simpa using slice_drop_head hb₀
    have h₁ : field.val.drop 1 = b₁ :: field.val.drop 2 := slice_drop_head hb₁
    have h₂ : field.val.drop 2 = b₂ :: field.val.drop 3 := slice_drop_head hb₂
    have h₃ : field.val.drop 3 = b₃ :: field.val.drop 4 := slice_drop_head hb₃
    have items : field.val = [b₀, b₁, b₂, b₃] := by
      rw [h₀, h₁, h₂, h₃, List.drop_eq_nil_of_le length.le]
    have hTake := reader_bytes_fields hBytes
    change takeBytes 4 (remainingBytes r) = some (_, remainingBytes tail) at hTake
    unfold reads readU32
    simp [hTake, items, word_value, Array.make_val]

theorem reader_byte_fields {r r' : parse.artifact.wire.Reader} {byte : U8}
    (h : parse.artifact.wire.Reader.byte r = Result.ok (.Ok byte, r')) :
    reads readByte (remainingBytes r) (UInt8.ofNat byte.val) (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.byte at h
  obtain ⟨⟨result, tail⟩, hBytes, h⟩ := bind_eq_ok h
  cases result with
  | Err _ => cases Result.ok_injective h
  | Ok field =>
    obtain ⟨first, hFirst, h⟩ := bind_eq_ok h
    obtain ⟨hByte, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases core.result.Result.Ok.inj hByte
    obtain ⟨_, hField, hRest⟩ := bytes_split hBytes
    have hHead : field.val = [byte] := by
      have hLen : field.val.length ≤ 1 := by
        rw [hField, List.length_take]
        exact Nat.min_le_left _ _
      have hFirstAndRest := slice_drop_head hFirst
      change field.val = byte :: field.val.drop 1 at hFirstAndRest
      simpa only [List.drop_eq_nil_of_le hLen] using hFirstAndRest
    change field.val = r.remaining.val.take 1 at hField
    change tail.remaining.val = r.remaining.val.drop 1 at hRest
    have hAll := List.take_append_drop 1 r.remaining.val
    rw [← hField, ← hRest] at hAll
    change readByte (List.map (fun b : U8 => UInt8.ofNat b.val) r.remaining.val) = _
    rw [← hAll, hHead]
    rfl

theorem reader_count_fields {r r' : parse.artifact.wire.Reader} {width count : Usize}
    (positive : 0 < width.val)
    (h : parse.artifact.wire.Reader.count r width = Result.ok (.Ok count, r')) :
    reads (readCount width.val) (remainingBytes r) count.val (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.count at h
  obtain ⟨⟨result, tail⟩, hWord, h⟩ := bind_eq_ok h
  cases result with
  | Err _ => cases Result.ok_injective h
  | Ok word =>
    simp only [lift, bind_ok] at h
    obtain ⟨limit, hLimit, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · rename_i hBound
      obtain ⟨hCount, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hCast := core.result.Result.Ok.inj hCount
      have hVal : count.val = word.val := by rw [← hCast]; scalar_tac
      obtain ⟨quotient, hQuotient, hQuotientVal⟩ :=
        UScalar.div_spec (Slice.len tail.remaining) (y := width) (by scalar_tac)
      have hLimitVal : limit.val = tail.remaining.val.length / width.val := by
        cases Result.ok_injective (hQuotient.symm.trans hLimit)
        simpa only [Slice.len_val] using hQuotientVal
      rw [hCast] at hBound
      have bound : word.val ≤ (remainingBytes tail).length / width.val := by
        rw [← hVal, remainingBytes, List.length_map, ← hLimitVal]
        exact Nat.le_of_not_gt (fun h => hBound (show limit < count from h))
      have hRead := reader_u32_fields hWord
      change readU32 (remainingBytes r) = some (word.val, remainingBytes tail) at hRead
      simp [reads, readCount, hRead, positive, bound, hVal]

theorem reader_end_fields {r : parse.artifact.wire.Reader}
    (h : parse.artifact.wire.Reader.end r = Result.ok (.Ok ())) :
    remainingBytes r = [] := by
  unfold parse.artifact.wire.Reader.end at h
  obtain ⟨empty, hEmpty, h⟩ := bind_eq_ok h
  cases empty with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | true =>
    have hLength : r.remaining.val.length = 0 := by
      simpa [core.slice.Slice.is_empty, Slice.len] using hEmpty
    simp [remainingBytes, List.length_eq_zero_iff.mp hLength]

theorem reader_flag_fields {r r' : parse.artifact.wire.Reader} {flag : Bool}
    (h : parse.artifact.wire.Reader.flag r = Result.ok (.Ok flag, r')) :
    reads readFlag (remainingBytes r) flag (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.flag at h
  obtain ⟨⟨field, tail⟩, hByte, h⟩ := bind_eq_ok h
  cases field with
  | Err _ => cases Result.ok_injective h
  | Ok byte =>
    have hRead := reader_byte_fields hByte
    change readByte (remainingBytes r) = some (UInt8.ofNat byte.val, remainingBytes tail) at hRead
    change (match byte with
      | 0#uscalar => Result.ok (core.result.Result.Ok false, tail)
      | 1#uscalar => Result.ok (core.result.Result.Ok true, tail)
      | _ => _) = _ at h
    simp only [reads, readFlag, Bind.bind, StateT.bind]
    split at h
    · obtain ⟨hFlag, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hFlag
      rw [hRead]
      rfl
    · obtain ⟨hFlag, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hFlag
      rw [hRead]
      rfl
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h

theorem reader_blob_fields {r r' : parse.artifact.wire.Reader} {field : Slice U8}
    (h : parse.artifact.wire.Reader.blob r = Result.ok (.Ok field, r')) :
    reads (do let size ← readCount 1; takeBytes size)
      (remainingBytes r) (field.val.map fun b => UInt8.ofNat b.val) (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.blob at h
  obtain ⟨⟨size, tail⟩, hSize, h⟩ := bind_eq_ok h
  cases size with
  | Err _ => cases Result.ok_injective h
  | Ok size =>
    have hCount := reader_count_fields (by decide : 0 < (1#usize).val) hSize
    have hBytes := reader_bytes_fields h
    change readCount 1 (remainingBytes r) = some (size.val, remainingBytes tail) at hCount
    change takeBytes size.val (remainingBytes tail) =
      some (field.val.map fun b => UInt8.ofNat b.val, remainingBytes r') at hBytes
    change (do let (size, tail) ← readCount 1 (remainingBytes r); takeBytes size tail) = _
    simp [hCount, hBytes]

theorem reader_text_fields {r r' : parse.artifact.wire.Reader} {field : Str}
    (h : parse.artifact.wire.Reader.text r = Result.ok (.Ok field, r')) :
    ∃ text, Leap.EndStatement.strToUTF8? field = some text ∧
      reads readText (remainingBytes r) text (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.text at h
  obtain ⟨⟨blob, tail⟩, hBlob, h⟩ := bind_eq_ok h
  cases blob with
  | Err _ => cases Result.ok_injective h
  | Ok bytes =>
    change (do
      let decoded ← core.str.converts.from_utf8 bytes
      let returned ← core.result.Result.map_err
        parse.artifact.wire.Reader.text.closure.Insts.CoreOpsFunctionFnOnceTupleUtf8ErrorErrorDiagnostic
        decoded ()
      Result.ok (returned, tail)) = _ at h
    obtain ⟨decoded, hDecoded, h⟩ := bind_eq_ok h
    obtain ⟨returned, hReturned, h⟩ := bind_eq_ok h
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    subst returned
    cases valid : StdModel.utf8Error bytes.val 0 with
    | none =>
      simp only [core.str.converts.from_utf8, valid] at hDecoded
      cases Result.ok_injective hDecoded
      change Result.ok (core.result.Result.Ok bytes) = _ at hReturned
      cases core.result.Result.Ok.inj (Result.ok_injective hReturned)
      have validBytes := utf8Error_none_valid _ _ valid
      let text := String.fromUTF8 _ validBytes
      have hText : String.fromUTF8? (field.val.map (fun b => UInt8.ofNat b.val)).toByteArray = some text := by
        unfold String.fromUTF8?
        split
        · rfl
        · rename_i invalid
          exact (invalid validBytes).elim
      have hText' : String.fromUTF8? ⟨(field.val.map (fun b => UInt8.ofNat b.val)).toArray⟩ = some text := by
        rw [← List.data_toByteArray]
        exact hText
      refine ⟨text, ?_, ?_⟩
      · simpa only [Leap.EndStatement.strToUTF8?, List.map_toArray] using hText'
      · have decoded := reader_blob_fields hBlob
        change (readCount 1 (remainingBytes r)).bind (fun (n, remaining) => takeBytes n remaining) =
          _ at decoded
        simp only [reads, readText, Bind.bind, StateT.bind]
        rw [← Option.bind_assoc, decoded, Option.bind_some, hText']
        rfl
    | some err =>
      simp only [core.str.converts.from_utf8, valid] at hDecoded
      cases Result.ok_injective hDecoded
      unfold core.result.Result.map_err at hReturned
      obtain ⟨_, _, hReturned⟩ := bind_eq_ok hReturned
      cases Result.ok_injective hReturned

theorem reader_digest_fields {r r' : parse.artifact.wire.Reader} {field : Slice U8}
    (h : parse.artifact.wire.Reader.bytes r 32#usize = Result.ok (.Ok field, r')) :
    ∃ digest : Digest, digest.toArray = (field.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      reads readDigest (remainingBytes r) digest (remainingBytes r') := by
  obtain ⟨bound, hField, hRest⟩ := bytes_split h
  have length : (field.val.map (fun b => UInt8.ofNat b.val)).toArray.size = 32 := by
    simpa [hField, List.length_take, Nat.min_eq_left bound]
  refine ⟨⟨_, length⟩, rfl, ?_⟩
  have fits : 32 ≤ r.remaining.val.length := bound
  have count : (32#usize).val = 32 := rfl
  simp [reads, readDigest, remainingBytes, fits, hField, hRest, count, List.map_take, List.map_drop]

theorem reader_dependency_fields {r middle tail : parse.artifact.wire.Reader}
    {field : Str} {hash : Slice U8}
    (hName : parse.artifact.wire.Reader.text r = Result.ok (.Ok field, middle))
    (hHash : parse.artifact.wire.Reader.bytes middle 32#usize = Result.ok (.Ok hash, tail)) :
    ∃ moduleName digest, Leap.EndStatement.strToUTF8? field = some moduleName ∧
      digest.toArray = (hash.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      reads readDependency (remainingBytes r) (moduleName, digest) (remainingBytes tail) := by
  obtain ⟨moduleName, hText, hReadText⟩ := reader_text_fields hName
  obtain ⟨digest, hDigest, hReadDigest⟩ := reader_digest_fields hHash
  refine ⟨moduleName, digest, hText, hDigest, ?_⟩
  change readText (remainingBytes r) = some (moduleName, remainingBytes middle) at hReadText
  change readDigest (remainingBytes middle) = some (digest, remainingBytes tail) at hReadDigest
  simp only [reads, readDependency, Bind.bind, StateT.bind, hReadText, Option.bind_some, hReadDigest]
  rfl

private theorem u8_list_zip_eq : ∀ (a b : List U8), a.length = b.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = Result.ok (decide (a = b))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hl => by
    simp only [List.zip_cons_cons, List.allM]
    have hxy : liftFun2 core.cmp.impls.PartialEqU8.eq x y = Result.ok (decide (x = y)) := by
      by_cases h : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU8.eq, h]
    rw [hxy]
    change (Std.bind (Result.ok (decide (x = y))) _) = _
    rw [bind_ok]
    by_cases h : x = y
    · subst h
      simp only [decide_true]
      exact (u8_list_zip_eq xs ys (by simpa using hl)).trans (by simp)
    · simp [h, Pure.pure]

private theorem u8_array_eq {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = Result.ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.val.length = b.val.length := a.property.trans b.property.symm
  simp only [hlen, ↓reduceIte]
  have compare :
      (fun p : U8 × U8 => match p with
        | (x, y) => do
          let different ← core.cmp.PartialEqU8.ne x y
          Result.ok (decide (different ≠ true))) =
      (fun (x, y) => core.cmp.PartialEqU8.eq x y) := by
    funext p
    rcases p with ⟨x, y⟩
    by_cases same : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU8.eq, same]
  rw [compare, u8_list_zip_eq _ _ hlen]
  by_cases same : a.val = b.val
  · simp only [Std.Array.ext _ _ same, decide_true]
  · have different : a ≠ b := fun eq => same (congrArg Std.Array.val eq)
    simp only [same, different, decide_false]

theorem u8_array_ne {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = Result.ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [u8_array_eq]
  by_cases same : a = b <;> simp [same]

theorem slice_u8_ne_false {a b : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      a b = Result.ok false) : a = b := by
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at h
  obtain ⟨answer, hAnswer, h⟩ := bind_eq_ok h
  have yes : answer = true := by simpa using Result.ok_injective h
  subst answer
  have compared := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y
    by_cases same : x = y <;> simp [same])
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = Result.ok true at hAnswer
  rw [hAnswer] at compared
  exact ((WP.spec_ok true).mp compared).mp rfl

theorem str_ne_false {a b : Str}
    (h : core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr a b = Result.ok false) :
    a = b := by
  by_contra different
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    Str.Insts.CoreCmpPartialEqStr.eq, different] at h

theorem reader_row_fields {r r' : parse.artifact.wire.Reader} {v : parse.artifact.wire.Row}
    (h : parse.artifact.wire.Reader.row r = Result.ok (.Ok v, r')) :
    reads readRawRow (remainingBytes r) (v.slot.val, v.index.val) (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.row at h
  obtain ⟨⟨first, middle⟩, hFirst, h⟩ := bind_eq_ok h
  cases first with
  | Err _ => cases Result.ok_injective h
  | Ok slot =>
    obtain ⟨⟨second, tail⟩, hSecond, h⟩ := bind_eq_ok h
    cases second with
    | Err _ => cases Result.ok_injective h
    | Ok index =>
      obtain ⟨hRow, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hRow
      have hSlot := reader_u32_fields hFirst
      have hIndex := reader_u32_fields hSecond
      simp only [reads] at hSlot hIndex
      change (do
        let (s, mid) ← readU32 (remainingBytes r)
        let (i, rest) ← readU32 mid
        pure ((s, i), rest)) = _
      simp [hSlot, hIndex]

theorem append_bytes {before after : alloc.vec.Vec U8} {payload : Slice U8}
    (extended : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 before payload = Result.ok after) :
    after.val = before.val ++ payload.val := by
  unfold alloc.vec.Vec.extend_from_slice at extended
  split at extended
  · obtain ⟨_, copied, extended⟩ := bind_eq_ok extended
    have clone := List.clone_spec (clone := core.clone.CloneU8.clone)
      (l := payload.val) (by intros; rfl)
    rw [copied, WP.spec_ok] at clone
    cases Result.ok_injective extended
    simp only [alloc.vec.Vec.from_val, clone.1]
  · simp at extended

theorem write_u32_bytes {before after : parse.artifact.wire.Writer} {word : U32}
    (call : parse.artifact.wire.Writer.u32 before word = Result.ok after) :
    after.bytes.val = before.bytes.val ++ (core.num.U32.to_le_bytes word).val := by
  simp only [parse.artifact.wire.Writer.u32, lift, Aeneas.Std.bind_ok] at call
  obtain ⟨_, extended, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simpa only [Array.to_slice, Slice.from_val] using append_bytes extended

/-- A row appends two consecutive little-endian words. -/
theorem write_row_bytes {before after : parse.artifact.wire.Writer} {row : parse.artifact.wire.Row}
    (call : before.row row = Result.ok after) :
    after.bytes.val = before.bytes.val ++ ((core.num.U32.to_le_bytes row.slot).val ++
      (core.num.U32.to_le_bytes row.index).val) := by
  unfold parse.artifact.wire.Writer.row at call
  obtain ⟨middle, slot, index⟩ := bind_eq_ok call
  rw [write_u32_bytes index, write_u32_bytes slot, List.append_assoc]

private theorem canonical_word_value (word : U32) :
    leValue ((core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val) = word.val := by
  let encoded := core.num.U32.to_le_bytes word
  have readback : core.num.U32.from_le_bytes encoded = word := by
    apply U32.bv_eq_imp_eq
    have octets : List.map U8.bv encoded.val = word.bv.toLEBytes := by
      simp only [encoded, core.num.U32.to_le_bytes, Aeneas.Std.Array.from_val, List.map_map]
      change List.map id _ = _
      exact List.map_id _
    apply BitVec.eq_of_toNat_eq
    change (BitVec.fromLEBytes (List.map U8.bv encoded.val)).toNat = word.bv.toNat
    rw [octets, BitVec.fromLEBytes_toLEBytes (by decide : 32 % 8 = 0), BitVec.toNat_cast]
  exact (word_value encoded).symm.trans (congrArg UScalar.val readback)

theorem u128_to_le_bytes_val (word : U128) :
    leValue ((core.num.U128.to_le_bytes word).val.map fun b => UInt8.ofNat b.val) = word.val := by
  let encoded := core.num.U128.to_le_bytes word
  have readback : core.num.U128.from_le_bytes encoded = word := by
    apply U128.bv_eq_imp_eq
    have octets : List.map U8.bv encoded.val = word.bv.toLEBytes := by
      simp only [encoded, core.num.U128.to_le_bytes, Aeneas.Std.Array.from_val, List.map_map]
      change List.map id _ = _
      exact List.map_id _
    apply BitVec.eq_of_toNat_eq
    change (BitVec.fromLEBytes (List.map U8.bv encoded.val)).toNat = word.bv.toNat
    rw [octets, BitVec.fromLEBytes_toLEBytes (by decide : 128 % 8 = 0), BitVec.toNat_cast]
  exact (u128_from_le_bytes_val encoded).symm.trans (congrArg UScalar.val readback)

theorem canonical_word_reads (word : U32) (suffix : WireBytes) :
    reads readU32 (((core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val) ++ suffix)
      word.val suffix := by
  let bytes := (core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val
  have length : bytes.length = 4 := by simp [bytes]
  have bound : 4 ≤ (bytes ++ suffix).length := by simp [length]
  change readU32 (bytes ++ suffix) = _
  unfold readU32 takeBytes
  simp only [bound, ↓reduceIte]
  rw [← length, List.take_left, List.drop_left]
  simp [bytes, canonical_word_value]

def writerBytes (w : parse.artifact.wire.Writer) : WireBytes :=
  w.bytes.val.map fun b => UInt8.ofNat b.val

theorem writer_u32_fields {before after : parse.artifact.wire.Writer} {word : U32}
    (call : before.u32 word = Result.ok after) (suffix : WireBytes) :
    reads readU32 ((writerBytes after).drop (writerBytes before).length ++ suffix) word.val suffix := by
  simpa only [writerBytes, write_u32_bytes call, List.map_append, List.drop_left] using
    canonical_word_reads word suffix

theorem writer_row_fields {w w' : parse.artifact.wire.Writer} {row : parse.artifact.wire.Row}
    (h : parse.artifact.wire.Writer.row w row = Result.ok w') (suffix : WireBytes) :
    reads readRawRow ((writerBytes w').drop (writerBytes w).length ++ suffix)
      (row.slot.val, row.index.val) suffix := by
  simp only [writerBytes, write_row_bytes h, List.map_append, List.drop_left, List.append_assoc]
  let indexBytes := (core.num.U32.to_le_bytes row.index).val.map fun b => UInt8.ofNat b.val
  have hSlot := canonical_word_reads row.slot (indexBytes ++ suffix)
  have hIndex := canonical_word_reads row.index suffix
  simp only [reads] at hSlot hIndex
  change (do
    let (slot, mid) ← readU32
      (((core.num.U32.to_le_bytes row.slot).val.map fun (b : U8) => UInt8.ofNat b.val) ++ (indexBytes ++ suffix))
    let (index, rest) ← readU32 mid
    pure ((slot, index), rest)) = _
  simp [hSlot, hIndex, indexBytes]

theorem index32_value {index : Usize} {value : U32}
    (call : parse.artifact.wire.index32 index = Result.ok (.Ok value)) :
    value.val = index.val := by
  unfold parse.artifact.wire.index32 at call
  obtain ⟨converted, conversion, call⟩ := bind_eq_ok call
  unfold core.result.Result.map_err at call
  cases converted with
  | Err error =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  | Ok word =>
    have checked := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec index
    rw [conversion, WP.spec_ok] at checked
    by_cases bounded : index.val ≤ U32.max
    · obtain ⟨exactWord, sameWord, equal⟩ := checked.1 bounded
      have eq := Result.ok_injective call
      injection eq with wordValue
      injection sameWord with wordExact
      exact (congrArg (fun w : U32 => w.val) (wordValue.symm.trans wordExact)).trans equal
    · cases checked.2 (Nat.lt_of_not_ge bounded)

theorem write_byte_bytes {before after : parse.artifact.wire.Writer} {value : U8}
    (written : before.byte value = Result.ok after) :
    after.bytes.val = before.bytes.val ++ [value] := by
  unfold parse.artifact.wire.Writer.byte at written
  obtain ⟨bytes, pushed, returned⟩ := bind_eq_ok written
  cases Result.ok_injective returned
  exact vec_push_val pushed

theorem written_count_word {before after : parse.artifact.wire.Writer} {count : Usize}
    (written : parse.artifact.wire.Writer.count before count = Result.ok (.Ok (), after)) :
    ∃ word, parse.artifact.wire.index32 count = Result.ok (.Ok word) ∧
      parse.artifact.wire.Writer.u32 before word = Result.ok after := by
  unfold parse.artifact.wire.Writer.count at written
  obtain ⟨converted, narrowed, written⟩ := bind_eq_ok written
  cases converted with
  | Err error => cases congrArg Prod.fst (Result.ok_injective written)
  | Ok word =>
    obtain ⟨after1, wroteWord, returned⟩ := bind_eq_ok written
    have same : after1 = after := congrArg Prod.snd (Result.ok_injective returned)
    subst after
    exact ⟨word, narrowed, wroteWord⟩

theorem write_blob_fields {before after : parse.artifact.wire.Writer} {payload : Slice U8}
    (written : before.blob payload = Result.ok (.Ok (), after)) :
    ∃ header, before.count (Slice.len payload) = Result.ok (.Ok (), header) ∧
      after.bytes.val = header.bytes.val ++ payload.val := by
  unfold parse.artifact.wire.Writer.blob at written
  obtain ⟨⟨status, header⟩, counted, written⟩ := bind_eq_ok written
  cases status with
  | Err error => cases congrArg Prod.fst (Result.ok_injective written)
  | Ok accepted =>
    obtain ⟨bytes, extended, returned⟩ := bind_eq_ok written
    cases Result.ok_injective returned
    exact ⟨header, counted, append_bytes extended⟩

theorem readMany_append_of_reads {α : Type} {parse : Leap.EndStatement.ModuleWire.Field α}
    {m n : Nat} {xs ys : List α} {before middle tail : WireBytes}
    (first : reads (readMany m parse) before xs middle)
    (rest : reads (readMany n parse) middle ys tail) :
    reads (readMany (m + n) parse) before (xs ++ ys) tail := by
  induction m generalizing before xs with
  | zero =>
    simp only [reads, readMany, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at first
    obtain ⟨rfl, rfl⟩ := first
    simpa using rest
  | succ m ih =>
    simp only [reads, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at first
    cases take : parse before with
    | none => simp [take] at first
    | some element =>
      rcases element with ⟨value, next⟩
      cases decoded : readMany m parse next with
      | none => simp [take, decoded] at first
      | some content =>
        rcases content with ⟨values, after⟩
        simp only [take, decoded, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl⟩ := first
        have following := ih (before := next) decoded
        simp only [reads] at following
        simp only [reads, Nat.succ_add, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
          List.cons_append, take, following, Option.bind_some]

end Layered.Check.ModuleCodec
