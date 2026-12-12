import Layered.Check.Iter
import Layered.Check.EnvOK

/-! # Exact NDJSON object field checks -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint

namespace Layered.Check

noncomputable section

private abbrev memberMapper :=
  json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue

private abbrev memberPredicate :=
  json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool

private abbrev MemberIterator :=
  core.iter.adapters.map.Map (core.slice.iter.ChunksExact U32) json.Value.members.closure

private def cowKey : alloc.borrow.Cow Str String → Result Str
  | .Borrowed key => Result.ok key
  | .Owned text => StdModel.strOfString text

private def chunkKey (v : json.Value) (chunk : Slice U32) : Option Str :=
  match (memberMapper.call_mut v chunk).match with
  | .ok ((.Ok raw, _), _) =>
    match (cowKey raw).match with
    | .ok key => some key
    | _ => none
  | _ => none

private def memberKeys (m : MemberIterator) : List Str :=
  m.iter.chunks.filterMap (chunkKey m.f)

private theorem mapper_keeps_value {v v' : json.Value} {chunk : Slice U32} {pair}
    (call : memberMapper.call_mut v chunk = Result.ok (pair, v')) : v' = v := by
  change json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue.call_mut
    v chunk = Result.ok (pair, v') at call
  unfold json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue.call_mut at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact ((Prod.mk.inj (Result.ok_injective call)).2).symm

private theorem matching_chunk_key {v : json.Value} {chunk : Slice U32} {pair v'}
    {key next : Str} (member : memberMapper.call_mut v chunk = Result.ok (pair, v'))
    (compared : memberPredicate.call_mut key pair = Result.ok (true, next)) :
    chunkKey v chunk = some key := by
  rcases pair with ⟨found, child⟩
  change json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool.call_mut
    key (found, child) = Result.ok (true, next) at compared
  cases found with
  | Err err => simp [json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool.call_mut,
      core.result.Result.as_ref, core.result.Result.is_ok_and, bind_ok] at compared
  | Ok raw =>
    simp only [json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool.call_mut,
      core.result.Result.as_ref, core.result.Result.is_ok_and,
      json.Value.get.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Cow2StrStringBool.call_once,
      bind_ok] at compared
    obtain ⟨answer, test, compared⟩ := bind_eq_ok compared
    have answerTrue := (Prod.mk.inj (Result.ok_injective compared)).1
    subst answer
    change (do let s ← cowKey raw; Result.ok (decide (s = key))) = Result.ok true at test
    obtain ⟨s, read, test⟩ := bind_eq_ok test
    have h := Result.ok_injective test
    simp only [decide_eq_true_eq] at h
    change json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue.call_mut
      v chunk = Result.ok ((.Ok raw, child), v') at member
    simp only [chunkKey, member, read, Result.match.ok, h]

private theorem member_predicate_keeps_key {key next : Str} {pair b}
    (call : memberPredicate.call_mut key pair = Result.ok (b, next)) : next = key := by
  change json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool.call_mut
    key pair = Result.ok (b, next) at call
  unfold json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool.call_mut at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact ((Prod.mk.inj (Result.ok_injective call)).2).symm

private theorem member_find_key :
    ∀ m key pair tail,
      StdModel.find (StdModel.mapIterator (core.iter.traits.iterator.IteratorChunksExact U32)
        memberMapper) memberPredicate m key = Result.ok (some pair, tail) → key ∈ memberKeys m := by
  partial_induct StdModel.find
  intro loop ih m key pair tail call
  dsimp! only at call
  obtain ⟨⟨found, next⟩, step, call⟩ := bind_eq_ok call
  change StdModel.mapNext (core.iter.traits.iterator.IteratorChunksExact U32)
    memberMapper m = Result.ok (found, next) at step
  unfold StdModel.mapNext at step
  obtain ⟨⟨chunk, iter⟩, popped, step⟩ := bind_eq_ok step
  change core.slice.iter.IteratorChunksExact.next m.iter = Result.ok (chunk, iter) at popped
  cases h : m.iter.chunks with
  | nil =>
    simp only [core.slice.iter.IteratorChunksExact.next, h] at popped
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective popped)
    cases Result.ok_injective step
    cases Result.ok_injective call
  | cons hd tl =>
    simp only [core.slice.iter.IteratorChunksExact.next, h] at popped
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective popped)
    obtain ⟨⟨val, nextValue⟩, mapped, step⟩ := bind_eq_ok step
    cases Result.ok_injective step
    obtain ⟨⟨answer, nextKey⟩, tested, call⟩ := bind_eq_ok call
    by_cases keep : answer = true
    · subst answer
      exact List.mem_filterMap.mpr ⟨hd, by simp [h], matching_chunk_key mapped tested⟩
    · have kept := member_predicate_keeps_key tested
      subst nextKey
      have preserved := mapper_keeps_value mapped
      subst nextValue
      simp only [keep] at call
      have mem := ih _ _ _ _ call
      rw [memberKeys, h, List.filterMap_cons]
      cases chunkKey m.f hd <;> simp_all [memberKeys]

private theorem get_key {v : json.Value} {m : MemberIterator} {key : Str} {child : json.Value}
    (members : v.members = Result.ok m) (call : v.get key = Result.ok (some child)) :
    key ∈ memberKeys m := by
  unfold json.Value.get at call
  rw [members, bind_ok] at call
  obtain ⟨⟨found, tail⟩, searched, call⟩ := bind_eq_ok call
  cases found with
  | none => cases Result.ok_injective call
  | some pair => exact member_find_key _ _ _ _ searched

private theorem chunks_length_le (bytes : List U32) (positive : 0 < 2) :
    2 * (List.toChunksExact 2 positive bytes).1.length ≤ bytes.length := by
  rw [List.toChunksExact]
  split
  · simp
  · simp only [List.length_cons]
    have h := chunks_length_le (bytes.drop 2) positive
    simp only [List.length_drop] at h
    omega
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

private theorem member_count_le {v : json.Value} {m : MemberIterator}
    (len : v.len = Result.ok 4#usize) (members : v.members = Result.ok m) :
    (memberKeys m).length ≤ 4 := by
  unfold json.Value.len at len
  obtain ⟨item, itemAt, len⟩ := bind_eq_ok len
  unfold json.Value.members at members
  rw [itemAt, bind_ok] at members
  have chunksBound : m.iter.chunks.length ≤ 4 := by
    have readChunks (first width : Usize)
        (widthSmall : width.val ≤ 8)
        (read : (do
          let links ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32)
            v.doc.links {start := first, «end» := first.wrapping_add width}
          let chunks ← core.slice.Slice.chunks_exact links 2#usize
          core.iter.traits.iterator.Iterator.map.default
            (core.iter.traits.iterator.IteratorChunksExact U32) memberMapper chunks v) = Result.ok m) :
        m.iter.chunks.length ≤ 4 := by
      obtain ⟨links, sliced, read⟩ := bind_eq_ok read
      obtain ⟨chunks, chunked, read⟩ := bind_eq_ok read
      have linksBound : links.val.length ≤ 8 := by
        simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at sliced
        split at sliced
        · cases Result.ok_injective sliced
          have stopBound : (first.wrapping_add width).val ≤ first.val + width.val := by
            rw [Usize.wrapping_add_val_eq]
            exact Nat.mod_le _ _
          simp only [Slice.from_val, List.slice_length]
          omega
        · simp at sliced
      unfold core.slice.Slice.chunks_exact at chunked
      split at chunked
      · rename_i positive
        cases Result.ok_injective chunked
        unfold core.iter.traits.iterator.Iterator.map.default at read
        cases Result.ok_injective read
        simp only [List.length_map, List.length_attach]
        have width : (2#usize : Usize).val = 2 := rfl
        have h := chunks_length_le links.val (show 0 < 2 by decide)
        simp only [width] at *
        omega
      · simp at chunked
    cases item with
    | Object first count =>
      have same := Result.ok_injective len
      simp only [lift, bind_ok] at members
      rw [same] at members
      apply readChunks _ _ _ members
      rw [Usize.wrapping_mul_val_eq]
      apply Nat.mod_le
    | Array first count =>
      simp only [lift, bind_ok] at members
      apply readChunks _ _ _ members
      rw [Usize.wrapping_mul_val_eq]
      change 0 % _ ≤ 8
      simp
    | _ =>
      cases Result.ok_injective len
  exact (List.length_filterMap_le _ _).trans chunksBound

private theorem exact_fields {v accepted : json.Value} {keys : Slice Str}
    (call : ingest.exactly v keys = Result.ok (.Ok accepted)) :
    v.len = Result.ok keys.len ∧ ∀ k ∈ keys.val, ∃ out, v.get k = Result.ok (some out) := by
  unfold ingest.exactly at call
  obtain ⟨len, lenAt, call⟩ := bind_eq_ok call
  dsimp! only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  · rename_i lenEqual
    simp only [core.slice.Slice.iter, bind_ok] at call
    obtain ⟨⟨missing, tail⟩, scanned, call⟩ := bind_eq_ok call
    dsimp! only at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · rename_i noMiss
      have sameLength : len = keys.len := UScalar.eq_of_val_eq (by simpa using lenEqual)
      have missingFalse : missing = false := Bool.eq_false_of_not_eq_true noMiss
      subst missing
      refine ⟨sameLength ▸ lenAt, ?_⟩
      have all := any_false slice_pops
        (pred := ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool)
        (Q := fun key => ∃ out, v.get key = Result.ok (some out)) (p0 := v)
        (by
          intro key answer next read
          change ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool.call_mut v key =
            Result.ok (answer, next) at read
          unfold ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool.call_mut at read
          obtain ⟨found, lookup, read⟩ := bind_eq_ok read
          obtain ⟨flag, same⟩ := Prod.mk.inj (Result.ok_injective read)
          refine ⟨same.symm, ?_⟩
          intro absent
          cases found with
          | none => simp [core.option.Option.is_none, absent] at flag
          | some out => exact ⟨out, lookup⟩) _ v tail scanned rfl
      simpa only [sliceRest, List.drop_zero] using all

private def quotientKeys : List Str :=
  [toStr "name", toStr "levelParams", toStr "type", toStr "kind"]

/-- The four required quotient fields exhaust the member slots of a valid quotient record. -/
theorem ndjson_quotient_no_unsafe {v accepted : json.Value} {keys : Slice Str} {value : Option json.Value}
    (exactly : ingest.exactly v keys = Result.ok (.Ok accepted)) (keyList : keys.val = [toStr "name", toStr "levelParams", toStr "type", toStr "kind"])
    (lookup : v.get (toStr "isUnsafe") = Result.ok value) : value = none := by
  cases value with
  | none => rfl
  | some field =>
    change keys.val = quotientKeys at keyList
    obtain ⟨len, fields⟩ := exact_fields exactly
    have lookup' := lookup
    unfold json.Value.get at lookup'
    obtain ⟨m, members, _⟩ := bind_eq_ok lookup'
    have unexpected := get_key members lookup
    have lenFour : v.len = Result.ok 4#usize := by
      have count : keys.len = 4#usize := UScalar.eq_of_val_eq (by simp [Slice.len, keyList, quotientKeys])
      simpa only [count] using len
    have bound := member_count_le lenFour members
    let allKeys := toStr "isUnsafe" :: quotientKeys
    have distinct : allKeys.Nodup := by
      simp (disch := (rw [U32.max_eq]; decide)) [allKeys, quotientKeys, toStr_eq_iff]
    have allPresent : allKeys ⊆ memberKeys m := by
      intro key present
      rcases List.mem_cons.mp present with rfl | required
      · exact unexpected
      · obtain ⟨out, read⟩ := fields key (by rw [keyList]; exact required)
        exact get_key members read
    have five := distinct.length_le_of_subset allPresent
    change 5 ≤ _ at five
    omega

end
end Layered.Check
