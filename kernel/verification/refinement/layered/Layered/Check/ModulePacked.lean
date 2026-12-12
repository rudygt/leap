import Layered.Check.ModuleBinds
import Layered.Check.Iter

/-! # Packing the published section tables at their actual arena bounds (`stateful-layer-m6.md` §5.2) -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_index_val vec_push_val)

namespace Layered.Check.ModuleCodec

/-- Bound check performed by `MappedArtifactRows.{name, level, term}` against the arena extent. -/
def boundedId (key : U32) (bound : Usize) : Option U32 :=
  if key.val < bound.val then some key else none

private theorem committed_displays (input : parse.Input) (rows : parse.artifact.arena.Rows) :
    ∀ (i : Usize) (before after : alloc.vec.Vec U32),
      parse.artifact.InstalledRows.from_owned_loop input rows before i = Result.ok after →
      ∃ displays, after.val = before.val ++ displays ∧
        List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = Result.ok display)
          (rows.declarations.val.drop i.val) displays := by
  intro i before after
  generalize length : rows.declarations.val.length - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing i before after with
  | h remaining ih =>
    intro h
    rw [parse.artifact.InstalledRows.from_owned_loop] at h
    split at h
    · rename_i hMore
      obtain ⟨key, indexed, h⟩ := bind_eq_ok h
      obtain ⟨display, lookup, h⟩ := bind_eq_ok h
      obtain ⟨appended, pushed, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      have more : i.val < rows.declarations.val.length := by
        change i.val < (alloc.vec.Vec.len rows.declarations).val at hMore
        simpa only [alloc.vec.Vec.len_val] using hMore
      let next := i.wrapping_add 1#usize
      have advanced : next.val = i.val + 1 := usize_wrapping_succ_val i more (by scalar_tac)
      have shorter : rows.declarations.val.length - next.val < remaining := by omega
      obtain ⟨displays, afterEq, paired⟩ := ih _ shorter next appended after rfl h
      rw [alloc.vec.Vec.index_slice_index] at indexed
      obtain ⟨within, hKey⟩ := vec_index_val indexed
      refine ⟨display :: displays, ?_, ?_⟩
      · rw [afterEq, vec_push_val pushed, List.append_assoc]
        rfl
      · rw [List.drop_eq_getElem_cons within, ← hKey, ← advanced]
        exact .cons lookup paired
    · rename_i hDone
      cases Result.ok_injective h
      have done := Nat.le_of_not_gt hDone
      change rows.declarations.val.length ≤ i.val at done
      rw [List.drop_eq_nil_of_le done]
      exact ⟨[], by simp, .nil⟩

/-- The wrapper writes all four tables in order. Declaration displays come
from the committed input, and pool IDs are checked against that input's arena extents. -/
theorem installed_rows_pack {input : parse.Input} {rows : parse.artifact.arena.Rows}
    {addresses : Slice (Array U8 32#usize × U32)} {installed : parse.artifact.InstalledRows}
    (call : parse.artifact.InstalledRows.from_owned input rows addresses = Result.ok installed) :
    ∃ (displays : alloc.vec.Vec U32) (nameBound levelBound termBound : Usize),
      List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = Result.ok display)
        rows.declarations.val displays.val ∧
      verified_arena.Arena.len input.env.names = Result.ok nameBound ∧
      verified_arena.Arena.len input.t.u.levels = Result.ok levelBound ∧
      scope_backend.Storage.node_len input.t.scope = Result.ok termBound ∧
      storage.packed.MappedArtifactRows.from_owned rows.names.deref rows.levels.deref
        rows.level_parameters.deref rows.terms.deref rows.declarations.deref displays.deref
        addresses nameBound levelBound termBound = Result.ok installed := by
  unfold parse.artifact.InstalledRows.from_owned at call
  obtain ⟨displays, readDisplays, call⟩ := bind_eq_ok call
  obtain ⟨listed, displayList, displayed⟩ := committed_displays input rows 0#usize _ displays readDisplays
  change displays.val = listed at displayList
  simp only [env.Environment.impl.names, bind_ok] at call
  obtain ⟨names, nameBound, call⟩ := bind_eq_ok call
  obtain ⟨levels, levelBound, call⟩ := bind_eq_ok call
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨terms, termBound, call⟩ := bind_eq_ok call
  obtain ⟨value, packed, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨displays, names, levels, terms, ?_, nameBound, levelBound, termBound, packed⟩
  have zero : (0#usize).val = 0 := rfl
  simpa only [displayList, zero, List.drop_zero] using displayed

open storage.packed

private theorem encodedRows_length {α : Type} (entries : List α) (encode : α → List U8)
    (width : Nat) (size : ∀ entry, (encode entry).length = width) :
    (entries.flatMap encode).length = width * entries.length := by
  induction entries with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, size x, ih]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

private def packedU32 (word : U32) : List U8 :=
  (core.num.U32.to_le_bytes word).val

private def packedLevel (entry : U32 × Bool) : List U8 :=
  packedU32 entry.1 ++ [if entry.2 then 1#u8 else 0#u8]

private def packedDeclaration (entry : (U32 × U32) × (Array U8 32#usize × U32)) : List U8 :=
  packedU32 entry.1.1 ++ packedU32 entry.1.2 ++ entry.2.1.val ++ packedU32 entry.2.2

private theorem packedU32_length (word : U32) : (packedU32 word).length = 4 :=
  (core.num.U32.to_le_bytes word).property

private theorem packedLevel_length (entry : U32 × Bool) : (packedLevel entry).length = 5 := by
  simp [packedLevel, packedU32_length]

private theorem packedDeclaration_length (entry : (U32 × U32) × (Array U8 32#usize × U32)) :
    (packedDeclaration entry).length = 44 := by
  simp [packedDeclaration, packedU32_length, entry.2.1.property]

private theorem u32_from_to_le_bytes (word : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes word) = word := by
  apply U32.bv_eq_imp_eq
  have octets : List.map U8.bv (core.num.U32.to_le_bytes word).val = word.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes, Aeneas.Std.Array.from_val, List.map_map]
    change List.map id _ = _
    exact List.map_id _
  apply BitVec.eq_of_toNat_eq
  change (BitVec.fromLEBytes (List.map U8.bv (core.num.U32.to_le_bytes word).val)).toNat = word.bv.toNat
  rw [octets, BitVec.fromLEBytes_toLEBytes (by decide : 32 % 8 = 0), BitVec.toNat_cast]

private theorem slice_index_usize_eq {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : s.val[i.val]? = some x) : Slice.index_usize s i = Result.ok x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, h]

private theorem artifact_id_prefix {s : Slice U8} {word : U32} {rest : List U8}
    (h : s.val = packedU32 word ++ rest) :
    storage.packed.artifact_id s = Result.ok word := by
  let enc := core.num.U32.to_le_bytes word
  have hlen : enc.val.length = 4 := enc.property
  have hp : (packedU32 word).length = 4 := packedU32_length word
  have h0 : s.val[(0#usize).val]? = some (enc.val[0]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [hp]), List.getElem?_eq_getElem (by simp [hp])]; rfl
  have h1 : s.val[(1#usize).val]? = some (enc.val[1]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [hp]), List.getElem?_eq_getElem (by simp [hp])]; rfl
  have h2 : s.val[(2#usize).val]? = some (enc.val[2]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [hp]), List.getElem?_eq_getElem (by simp [hp])]; rfl
  have h3 : s.val[(3#usize).val]? = some (enc.val[3]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [hp]), List.getElem?_eq_getElem (by simp [hp])]; rfl
  unfold storage.packed.artifact_id
  rw [slice_index_usize_eq h0, bind_ok, slice_index_usize_eq h1, bind_ok,
    slice_index_usize_eq h2, bind_ok, slice_index_usize_eq h3, bind_ok]
  have harr : Array.make 4#usize [enc.val[0]'(by omega), enc.val[1]'(by omega),
      enc.val[2]'(by omega), enc.val[3]'(by omega)] = enc := by
    apply Aeneas.Std.Array.ext
    change [enc.val[0]'(by omega), enc.val[1]'(by omega),
      enc.val[2]'(by omega), enc.val[3]'(by omega)] = enc.val
    have h4 : ∀ (xs : List U8) (hx : xs.length = 4),
        [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] = xs := by
      intro xs hx
      rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · rfl
      · simp at hx
    exact h4 enc.val hlen
  rw [harr, u32_from_to_le_bytes]

private theorem usize_div_eq {a b : Usize} (hb : 0 < b.val) :
    (a / b : Result Usize) =
      Result.ok (UScalar.ofNatCore (a.val / b.val)
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.hBounds)) := by
  have hne : b.val ≠ 0 := Nat.ne_of_gt hb
  have hbv : (b.bv != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    exact hne (by change b.bv.toNat = 0; rw [h]; rfl)
  change UScalar.div a b = _
  unfold UScalar.div
  rw [ite_eq_left hbv]
  congr 1

private theorem from_owned_loop0_spec :
    ∀ (iter : core.slice.iter.Iter U32) (buf out : alloc.vec.Vec U8),
      MappedArtifactRows.from_owned_loop0 iter buf = Result.ok out →
      out.val = buf.val ++ (sliceRest iter).flatMap packedU32 := by
  intro iter buf out
  generalize hlen : (sliceRest iter).length = n
  induction n generalizing iter buf out with
  | zero =>
    intro h
    rw [MappedArtifactRows.from_owned_loop0] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    have hnil : sliceRest iter = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil] at ho
    cases ho
    cases Result.ok_injective h
    simp [hnil]
  | succ n ih =>
    intro h
    rw [MappedArtifactRows.from_owned_loop0] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    cases hsr : sliceRest iter with
    | nil => simp [hsr] at hlen
    | cons id rest =>
      rw [hsr] at ho hlen
      cases ho
      simp only [lift, bind_ok] at h
      obtain ⟨buf1, hext, h⟩ := bind_eq_ok h
      have hbuf1 : buf1.val = buf.val ++ packedU32 id := by
        simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hext
      have hrest1 : sliceRest iter1 = rest := by rw [hrest, hsr]; rfl
      have hout := ih iter1 buf1 out (by rw [hrest1]; simpa using hlen) h
      rw [hout, hbuf1, hrest1, List.flatMap_cons, List.append_assoc]

private theorem from_owned_loop2_spec :
    ∀ (iter : core.slice.iter.Iter U32) (buf out : alloc.vec.Vec U8),
      MappedArtifactRows.from_owned_loop2 iter buf = Result.ok out →
      out.val = buf.val ++ (sliceRest iter).flatMap packedU32 := by
  intro iter buf out
  generalize hlen : (sliceRest iter).length = n
  induction n generalizing iter buf out with
  | zero =>
    intro h
    rw [MappedArtifactRows.from_owned_loop2] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    have hnil : sliceRest iter = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil] at ho
    cases ho
    cases Result.ok_injective h
    simp [hnil]
  | succ n ih =>
    intro h
    rw [MappedArtifactRows.from_owned_loop2] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    cases hsr : sliceRest iter with
    | nil => simp [hsr] at hlen
    | cons id rest =>
      rw [hsr] at ho hlen
      cases ho
      simp only [lift, bind_ok] at h
      obtain ⟨buf1, hext, h⟩ := bind_eq_ok h
      have hbuf1 : buf1.val = buf.val ++ packedU32 id := by
        simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hext
      have hrest1 : sliceRest iter1 = rest := by rw [hrest, hsr]; rfl
      have hout := ih iter1 buf1 out (by rw [hrest1]; simpa using hlen) h
      rw [hout, hbuf1, hrest1, List.flatMap_cons, List.append_assoc]

private theorem from_owned_loop1_spec :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter Bool))
      (buf out : alloc.vec.Vec U8),
      MappedArtifactRows.from_owned_loop1 iter buf = Result.ok out →
      out.val = buf.val ++ ((sliceRest iter.fst).zip (sliceRest iter.snd)).flatMap packedLevel := by
  intro iter buf out
  generalize hlen : ((sliceRest iter.fst).zip (sliceRest iter.snd)).length = n
  induction n generalizing iter buf out with
  | zero =>
    intro h
    rw [MappedArtifactRows.from_owned_loop1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext
    obtain ⟨⟨oa, a'⟩, ha, hnext⟩ := bind_eq_ok hnext
    obtain ⟨hoa, hra⟩ := slice_next_rest ha
    cases haList : sliceRest iter.fst with
    | nil =>
      rw [haList] at hoa; cases hoa
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hnext)
      cases Result.ok_injective h
      simp
    | cons a restA =>
      rw [haList] at hoa; cases hoa
      obtain ⟨⟨ob, b'⟩, hb, hnext⟩ := bind_eq_ok hnext
      obtain ⟨hob, hrb⟩ := slice_next_rest hb
      cases hbList : sliceRest iter.snd with
      | nil =>
        rw [hbList] at hob; cases hob
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hnext)
        cases Result.ok_injective h
        simp
      | cons b restB =>
        simp [haList, hbList] at hlen
  | succ n ih =>
    intro h
    rw [MappedArtifactRows.from_owned_loop1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext
    obtain ⟨⟨oa, a'⟩, ha, hnext⟩ := bind_eq_ok hnext
    obtain ⟨hoa, hra⟩ := slice_next_rest ha
    cases haList : sliceRest iter.fst with
    | nil => simp [haList] at hlen
    | cons a restA =>
      rw [haList] at hoa; cases hoa
      obtain ⟨⟨ob, b'⟩, hb, hnext⟩ := bind_eq_ok hnext
      obtain ⟨hob, hrb⟩ := slice_next_rest hb
      cases hbList : sliceRest iter.snd with
      | nil => simp [hbList] at hlen
      | cons b restB =>
        rw [hbList] at hob; cases hob
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        simp only [lift, bind_ok] at h
        obtain ⟨buf1, hext, h⟩ := bind_eq_ok h
        obtain ⟨buf2, hpush, h⟩ := bind_eq_ok h
        have hbuf1 : buf1.val = buf.val ++ packedU32 a := by
          simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hext
        have hflag : core.convert.num.FromU8Bool.from b = if b then 1#u8 else 0#u8 := by
          cases b <;> rfl
        have hbuf2 : buf2.val = buf.val ++ packedLevel (a, b) := by
          rw [vec_push_val hpush, hbuf1, hflag, List.append_assoc]; rfl
        have hrest1 : sliceRest a' = restA := by rw [hra, haList]; rfl
        have hrest2 : sliceRest b' = restB := by rw [hrb, hbList]; rfl
        have hlen' : (restA.zip restB).length = n := by
          simp only [haList, hbList, List.zip_cons_cons, List.length_cons, Nat.succ.injEq] at hlen
          exact hlen
        have hout := ih ⟨a', b'⟩ buf2 out (by dsimp only; rw [hrest1, hrest2]; exact hlen') h
        dsimp only at hout
        rw [hout, hbuf2, hrest1, hrest2, List.zip_cons_cons, List.flatMap_cons, List.append_assoc]

private theorem from_owned_loop3_spec :
    ∀ (iter : core.iter.adapters.zip.Zip
        (core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter U32))
        (core.slice.iter.Iter (Array U8 32#usize × U32)))
      (buf out : alloc.vec.Vec U8),
      MappedArtifactRows.from_owned_loop3 iter buf = Result.ok out →
      out.val = buf.val ++
        (((sliceRest iter.fst.fst).zip (sliceRest iter.fst.snd)).zip (sliceRest iter.snd)).flatMap
          packedDeclaration := by
  intro iter buf out
  generalize hlen : (((sliceRest iter.fst.fst).zip (sliceRest iter.fst.snd)).zip (sliceRest iter.snd)).length = n
  induction n generalizing iter buf out with
  | zero =>
    intro h
    rw [MappedArtifactRows.from_owned_loop3] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext
    obtain ⟨⟨o12, ab'⟩, hab, hnext⟩ := bind_eq_ok hnext
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hab
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hab
    obtain ⟨⟨oa, a'⟩, ha, hab⟩ := bind_eq_ok hab
    obtain ⟨hoa, _⟩ := slice_next_rest ha
    cases haList : sliceRest iter.fst.fst with
    | nil =>
      rw [haList] at hoa; cases hoa
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hab)
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hnext)
      cases Result.ok_injective h
      simp
    | cons a restA =>
      rw [haList] at hoa; cases hoa
      obtain ⟨⟨ob, b'⟩, hb, hab⟩ := bind_eq_ok hab
      obtain ⟨hob, _⟩ := slice_next_rest hb
      cases hbList : sliceRest iter.fst.snd with
      | nil =>
        rw [hbList] at hob; cases hob
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hab)
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hnext)
        cases Result.ok_injective h
        simp
      | cons b restB =>
        rw [hbList] at hob; cases hob
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hab)
        obtain ⟨⟨oc, c'⟩, hc, hnext⟩ := bind_eq_ok hnext
        obtain ⟨hoc, _⟩ := slice_next_rest hc
        cases hcList : sliceRest iter.snd with
        | nil =>
          rw [hcList] at hoc; cases hoc
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hnext)
          cases Result.ok_injective h
          simp
        | cons c restC =>
          simp [haList, hbList, hcList] at hlen
  | succ n ih =>
    intro h
    rw [MappedArtifactRows.from_owned_loop3] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext
    obtain ⟨⟨o12, ab'⟩, hab, hnext⟩ := bind_eq_ok hnext
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hab
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hab
    obtain ⟨⟨oa, a'⟩, ha, hab⟩ := bind_eq_ok hab
    obtain ⟨hoa, hra⟩ := slice_next_rest ha
    cases haList : sliceRest iter.fst.fst with
    | nil => simp [haList] at hlen
    | cons a restA =>
      rw [haList] at hoa; cases hoa
      obtain ⟨⟨ob, b'⟩, hb, hab⟩ := bind_eq_ok hab
      obtain ⟨hob, hrb⟩ := slice_next_rest hb
      cases hbList : sliceRest iter.fst.snd with
      | nil => simp [hbList] at hlen
      | cons b restB =>
        rw [hbList] at hob; cases hob
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hab)
        obtain ⟨⟨oc, c'⟩, hc, hnext⟩ := bind_eq_ok hnext
        obtain ⟨hoc, hrc⟩ := slice_next_rest hc
        cases hcList : sliceRest iter.snd with
        | nil => simp [hcList] at hlen
        | cons c restC =>
          rw [hcList] at hoc; cases hoc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
          rcases c with ⟨digest, member⟩
          simp only [lift, bind_ok] at h
          obtain ⟨buf1, hext1, h⟩ := bind_eq_ok h
          obtain ⟨buf2, hext2, h⟩ := bind_eq_ok h
          obtain ⟨buf3, hext3, h⟩ := bind_eq_ok h
          obtain ⟨buf4, hext4, h⟩ := bind_eq_ok h
          have h1 : buf1.val = buf.val ++ packedU32 a := by
            simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hext1
          have h2 : buf2.val = buf1.val ++ packedU32 b := by
            simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hext2
          have h3 : buf3.val = buf2.val ++ digest.val := by
            simpa only [Array.to_slice, Slice.from_val] using append_bytes hext3
          have h4 : buf4.val = buf3.val ++ packedU32 member := by
            simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hext4
          have hbuf4 : buf4.val = buf.val ++ packedDeclaration ((a, b), (digest, member)) := by
            rw [h4, h3, h2, h1]; simp only [packedDeclaration, List.append_assoc]
          have hrest1 : sliceRest a' = restA := by rw [hra, haList]; rfl
          have hrest2 : sliceRest b' = restB := by rw [hrb, hbList]; rfl
          have hrest3 : sliceRest c' = restC := by rw [hrc, hcList]; rfl
          have hlen' : ((restA.zip restB).zip restC).length = n := by
            simp only [haList, hbList, hcList, List.zip_cons_cons, List.length_cons, Nat.succ.injEq] at hlen
            exact hlen
          have hout := ih ⟨⟨a', b'⟩, c'⟩ buf4 out
            (by dsimp only; rw [hrest1, hrest2, hrest3]; exact hlen') h
          dsimp only at hout
          rw [hout, hbuf4, hrest1, hrest2, hrest3, List.zip_cons_cons, List.zip_cons_cons,
            List.flatMap_cons, List.append_assoc]

/-- Selecting a row of a fixed-width table reads its encoding from the
backing at the actual byte offset, including rows unused by declarations. -/
private theorem packed_row {α : Type} (out : storage.packed.MappedArtifactRows)
    (bufArc : alloc.sync.Arc (alloc.vec.Vec U8))
    (hdata : out.data = flat.Data.Bytes bufArc)
    (prefixBytes suffixBytes : List U8) (entries : List α) (encode : α → List U8)
    {width : Usize} (positive : 0 < width.val) (size : ∀ entry, (encode entry).length = width.val)
    (backing : (alloc.sync.Arc.deref bufArc).val = prefixBytes ++ entries.flatMap encode ++ suffixBytes)
    (table : core.ops.range.Range Usize)
    (hstart : table.start.val = prefixBytes.length)
    (hend : table.«end».val = prefixBytes.length + width.val * entries.length) (i : Usize) :
    ∃ o, out.row table width i = Result.ok o ∧ o.map (·.val) = entries[i.val]?.map encode := by
  have hlenVec : (alloc.sync.Arc.deref bufArc).val.length ≤ Usize.max :=
    (alloc.sync.Arc.deref bufArc).slice.property
  have hrangeLen : table.«end».val - table.start.val = width.val * entries.length := by omega
  have hdivVal : (table.«end».val - table.start.val) / width.val = entries.length := by
    rw [hrangeLen, Nat.mul_comm, Nat.mul_div_cancel _ positive]
  unfold storage.packed.MappedArtifactRows.row
  unfold core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len
  rw [bind_ok, usize_div_eq positive, bind_ok]
  by_cases within : i.val < entries.length
  · split
    · rename_i hge
      change i.val ≥ (table.«end».val - table.start.val) / width.val at hge
      rw [hdivVal] at hge
      omega
    · simp only [lift, bind_ok]
      have hbackLen : prefixBytes.length + width.val * entries.length + suffixBytes.length =
          (alloc.sync.Arc.deref bufArc).val.length := by
        rw [backing]
        simp only [List.length_append, encodedRows_length _ _ width.val size]
      have hEndLt : table.«end».val < UScalar.size .Usize := by
        have := table.«end».hBounds
        simp only [UScalar.size, UScalarTy.Usize_numBits_eq] at this ⊢
        exact this
      have hmulBound : i.val * width.val < width.val * entries.length := by
        rw [Nat.mul_comm width.val entries.length]
        exact Nat.mul_lt_mul_of_pos_right within positive
      have hmulVal : (Std.Usize.wrapping_mul i width).val = i.val * width.val := by
        rw [Std.Usize.wrapping_mul_val_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have hstVal : (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)).val =
          prefixBytes.length + i.val * width.val := by
        rw [Std.Usize.wrapping_add_val_eq, hmulVal, hstart]
        exact Nat.mod_eq_of_lt (by omega)
      have hendStep : (i.val + 1) * width.val ≤ width.val * entries.length := by
        rw [Nat.mul_comm width.val entries.length]
        exact Nat.mul_le_mul_right width.val within
      have hstepEq : i.val * width.val + width.val = (i.val + 1) * width.val := by
        rw [Nat.succ_mul]
      have hi3Val : (Std.Usize.wrapping_add (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) width).val =
          prefixBytes.length + i.val * width.val + width.val := by
        rw [Std.Usize.wrapping_add_val_eq, hstVal]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hdata]
      simp only [flat.Data.bytes, lift, bind_ok]
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
        core.slice.index.SliceIndexRangeUsizeSlice.index
      dsimp only
      have hok :
          (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) ≤
            (Std.Usize.wrapping_add (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) width) ∧
          (Std.Usize.wrapping_add (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) width).val ≤
            (alloc.sync.Arc.deref bufArc).deref.val.length := by
        refine ⟨?_, ?_⟩
        · change (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)).val ≤ _
          rw [hstVal, hi3Val]; omega
        · simp only [alloc.vec.Vec.deref, Slice.from_val, hi3Val]; omega
      rw [ite_eq_left hok, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.getElem?_eq_getElem within, Option.map_some, Option.map_some]
      simp only [Slice.from_val, List.slice, alloc.vec.Vec.deref, hstVal, hi3Val, Nat.add_sub_cancel_left]
      let before := (entries.take i.val).flatMap encode
      let after := (entries.drop (i.val + 1)).flatMap encode
      have splitEntries : entries = entries.take i.val ++ entries[i.val] :: entries.drop (i.val + 1) := by
        conv_lhs => rw [← List.take_append_drop i.val entries]
        rw [List.drop_eq_getElem_cons within]
      have entryBytes : (alloc.sync.Arc.deref bufArc).val =
          (prefixBytes ++ before) ++ encode entries[i.val] ++ (after ++ suffixBytes) := by
        have splitBytes := congrArg (fun xs => xs.flatMap encode) splitEntries
        simp only [List.flatMap_append, List.flatMap_cons] at splitBytes
        rw [backing, splitBytes]
        simp only [before, after, List.append_assoc]
      have offsetEq : (prefixBytes ++ before).length = prefixBytes.length + i.val * width.val := by
        rw [List.length_append, encodedRows_length _ _ width.val size, List.length_take,
          Nat.min_eq_left within.le, Nat.mul_comm]
      rw [entryBytes, ← offsetEq, List.append_assoc, List.drop_left,
        List.take_append_of_le_length (size _).ge, List.take_of_length_le (size _).le]
  · split
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt within)]
      exact ⟨none, rfl, rfl⟩
    · rename_i hlt
      have hlt' : i.val < (table.«end».val - table.start.val) / width.val := Nat.lt_of_not_ge hlt
      rw [hdivVal] at hlt'
      omega

/-- The four packed ranges retain each argument row and all arena bounds.
The declaration range includes the display and the full qualified address. -/
theorem packed_rows {names levels terms declarations displays : Slice U32} {params : Slice Bool}
    {addresses : Slice (Array U8 32#usize × U32)} {nb lb tb : Usize}
    {out : storage.packed.MappedArtifactRows}
    (call : storage.packed.MappedArtifactRows.from_owned names levels params terms declarations
      displays addresses nb lb tb = Result.ok out) :
    out.name_bound = nb ∧ out.level_bound = lb ∧ out.term_bound = tb ∧
    (∀ i : Usize, ∃ o, out.row out.names 4#usize i = Result.ok o ∧
      o.map (·.val) = names.val[i.val]?.map packedU32) ∧
    (∀ i : Usize, ∃ o, out.row out.levels 5#usize i = Result.ok o ∧
      o.map (·.val) = (levels.val.zip params.val)[i.val]?.map packedLevel) ∧
    (∀ i : Usize, ∃ o, out.row out.terms 4#usize i = Result.ok o ∧
      o.map (·.val) = terms.val[i.val]?.map packedU32) ∧
    (∀ i : Usize, ∃ o, out.row out.declarations 44#usize i = Result.ok o ∧
      o.map (·.val) = ((declarations.val.zip displays.val).zip addresses.val)[i.val]?.map packedDeclaration) ∧
    levels.val.length = params.val.length ∧ declarations.val.length = displays.val.length ∧
      declarations.val.length = addresses.val.length := by
  unfold storage.packed.MappedArtifactRows.from_owned at call
  obtain ⟨_, hEq1, call⟩ := bind_eq_ok call
  obtain ⟨_, hEq2, call⟩ := bind_eq_ok call
  obtain ⟨_, hEq3, call⟩ := bind_eq_ok call
  have hLen1 : levels.val.length = params.val.length := by
    unfold massert at hEq1; split at hEq1
    · rename_i h; simpa [Slice.len] using congrArg UScalar.val h
    · simp at hEq1
  have hLen2 : declarations.val.length = displays.val.length := by
    unfold massert at hEq2; split at hEq2
    · rename_i h; simpa [Slice.len] using congrArg UScalar.val h
    · simp at hEq2
  have hLen3 : declarations.val.length = addresses.val.length := by
    unfold massert at hEq3; split at hEq3
    · rename_i h; simpa [Slice.len] using congrArg UScalar.val h
    · simp at hEq3
  dsimp only [lift] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨i5, _, call⟩ := bind_eq_ok call
  rw [bind_ok, bind_ok] at call
  obtain ⟨buf1, hExt1, call⟩ := bind_eq_ok call
  obtain ⟨iter0, hIter0, call⟩ := bind_eq_ok call
  obtain ⟨buf2, hLoop0, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨i8, _, call⟩ := bind_eq_ok call
  rw [bind_ok, bind_ok] at call
  obtain ⟨buf3, hExt2, call⟩ := bind_eq_ok call
  obtain ⟨itL, hItL, call⟩ := bind_eq_ok call
  obtain ⟨iter1, hIter1, call⟩ := bind_eq_ok call
  obtain ⟨buf4, hLoop1, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨i12, _, call⟩ := bind_eq_ok call
  rw [bind_ok, bind_ok] at call
  obtain ⟨buf5, hExt3, call⟩ := bind_eq_ok call
  obtain ⟨iter2, hIter2, call⟩ := bind_eq_ok call
  obtain ⟨buf6, hLoop2, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨i15, _, call⟩ := bind_eq_ok call
  rw [bind_ok, bind_ok] at call
  obtain ⟨buf7, hExt4, call⟩ := bind_eq_ok call
  obtain ⟨itD, hItD, call⟩ := bind_eq_ok call
  obtain ⟨z12, hZ12, call⟩ := bind_eq_ok call
  obtain ⟨iter3, hIter3, call⟩ := bind_eq_ok call
  obtain ⟨buf8, hLoop3, call⟩ := bind_eq_ok call
  rw [bind_ok] at call
  have dataEq := Result.ok_injective call
  subst dataEq
  have hBuf0 (cap : Usize) : (alloc.vec.Vec.with_capacity U8 cap).val = [] := rfl
  have hB1 : buf1.val = packedU32 i5 := by
    have := append_bytes hExt1
    simpa only [Array.to_slice, Slice.from_val, packedU32, hBuf0, List.nil_append] using this
  have hSR0 : sliceRest iter0 = names.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hIter0
    cases Result.ok_injective hIter0; rfl
  have hB2 : buf2.val = packedU32 i5 ++ names.val.flatMap packedU32 := by
    rw [from_owned_loop0_spec _ _ _ hLoop0, hB1, hSR0]
  have hB3 : buf3.val = buf2.val ++ packedU32 i8 := by
    simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hExt2
  have hSR1a : sliceRest iter1.fst = levels.val ∧ sliceRest iter1.snd = params.val := by
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hItL hIter1
    cases Result.ok_injective hItL
    cases Result.ok_injective hIter1
    exact ⟨rfl, rfl⟩
  have hB4 : buf4.val = buf3.val ++ (levels.val.zip params.val).flatMap packedLevel := by
    rw [from_owned_loop1_spec _ _ _ hLoop1, hSR1a.1, hSR1a.2]
  have hB5 : buf5.val = buf4.val ++ packedU32 i12 := by
    simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hExt3
  have hSR2 : sliceRest iter2 = terms.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hIter2
    cases Result.ok_injective hIter2; rfl
  have hB6 : buf6.val = buf5.val ++ terms.val.flatMap packedU32 := by
    rw [from_owned_loop2_spec _ _ _ hLoop2, hSR2]
  have hB7 : buf7.val = buf6.val ++ packedU32 i15 := by
    simpa only [Array.to_slice, Slice.from_val, packedU32] using append_bytes hExt4
  have hSR3 : sliceRest iter3.fst.fst = declarations.val ∧
      sliceRest iter3.fst.snd = displays.val ∧ sliceRest iter3.snd = addresses.val := by
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hItD hZ12 hIter3
    cases Result.ok_injective hItD
    cases Result.ok_injective hZ12
    cases Result.ok_injective hIter3
    exact ⟨rfl, rfl, rfl⟩
  have hB8 : buf8.val = buf7.val ++
      ((declarations.val.zip displays.val).zip addresses.val).flatMap packedDeclaration := by
    rw [from_owned_loop3_spec _ _ _ hLoop3, hSR3.1, hSR3.2.1, hSR3.2.2]
  let nData := names.val.flatMap packedU32
  let lData := (levels.val.zip params.val).flatMap packedLevel
  let tData := terms.val.flatMap packedU32
  let dData := ((declarations.val.zip displays.val).zip addresses.val).flatMap packedDeclaration
  have hBack : (alloc.sync.Arc.deref (alloc.sync.Arc.new buf8)).val =
      packedU32 i5 ++ nData ++ packedU32 i8 ++ lData ++ packedU32 i12 ++ tData ++ packedU32 i15 ++ dData := by
    change buf8.val = _
    rw [hB8, hB7, hB6, hB5, hB4, hB3, hB2]
  have nSize : nData.length = 4 * names.val.length := encodedRows_length _ _ 4 packedU32_length
  have lSize : lData.length = 5 * (levels.val.zip params.val).length :=
    encodedRows_length _ _ 5 packedLevel_length
  have tSize : tData.length = 4 * terms.val.length := encodedRows_length _ _ 4 packedU32_length
  have dSize : dData.length = 44 * ((declarations.val.zip displays.val).zip addresses.val).length :=
    encodedRows_length _ _ 44 packedDeclaration_length
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, hLen1, hLen2, hLen3⟩
  · intro i
    exact packed_row _ (alloc.sync.Arc.new buf8) rfl (packedU32 i5)
      (packedU32 i8 ++ lData ++ packedU32 i12 ++ tData ++ packedU32 i15 ++ dData)
      names.val packedU32 (width := 4#usize) (by decide) (fun w => packedU32_length w)
      (by simp only [hBack, List.append_assoc]; rfl) _
      (by simp [hB1])
      (by simp [hB2, nData, nSize]) i
  · intro i
    exact packed_row _ (alloc.sync.Arc.new buf8) rfl (buf3.val)
      (packedU32 i12 ++ tData ++ packedU32 i15 ++ dData)
      (levels.val.zip params.val) packedLevel (width := 5#usize) (by decide) (fun e => packedLevel_length e)
      (by change buf8.val = _; rw [hB8, hB7, hB6, hB5, hB4]; simp only [tData, dData, List.append_assoc]) _
      (by simp)
      (by simp [hB4, lData, lSize]) i
  · intro i
    exact packed_row _ (alloc.sync.Arc.new buf8) rfl (buf5.val)
      (packedU32 i15 ++ dData)
      terms.val packedU32 (width := 4#usize) (by decide) (fun w => packedU32_length w)
      (by change buf8.val = _; rw [hB8, hB7, hB6]; simp only [dData, List.append_assoc]) _
      (by simp)
      (by simp [hB6, tData, tSize]) i
  · intro i
    exact packed_row _ (alloc.sync.Arc.new buf8) rfl (buf7.val) ([] : List U8)
      ((declarations.val.zip displays.val).zip addresses.val) packedDeclaration (width := 44#usize) (by decide)
      (fun e => packedDeclaration_length e)
      (by change buf8.val = _; rw [hB8]; simp only [List.append_nil]) _
      (by simp)
      (by simp [hB8, dData, dSize]) i

/-- A packed name projection checks the actual slot bound. -/
theorem packed_name_of_row {out : storage.packed.MappedArtifactRows} {i : Usize} {key : U32}
    {raw : Slice U8}
    (read : out.row out.names 4#usize i = Result.ok (some raw))
    (hraw : raw.val = packedU32 key) :
    out.name i = Result.ok (boundedId key out.name_bound) := by
  unfold storage.packed.MappedArtifactRows.name
  rw [read, bind_ok]
  dsimp only
  rw [artifact_id_prefix (rest := []) (by simpa using hraw), bind_ok]
  simp only [lift, bind_ok, core.bool.Bool.then_some, boundedId]
  by_cases h : key.val < out.name_bound.val
  · have hlt : (UScalar.cast .Usize key) < out.name_bound := by
      change (UScalar.cast .Usize key).val < out.name_bound.val
      rwa [U32.cast_Usize_val_eq]
    simp [h, hlt]
  · have hlt : ¬ ((UScalar.cast .Usize key) < out.name_bound) := by
      change ¬ ((UScalar.cast .Usize key).val < out.name_bound.val)
      rwa [U32.cast_Usize_val_eq]
    simp [h, hlt]

/-- A packed level projection returns its recorded parameter bit if the ID
falls within its bound. -/
theorem packed_level_of_row {out : storage.packed.MappedArtifactRows} {i : Usize} {key : U32}
    {param : Bool} {raw : Slice U8}
    (read : out.row out.levels 5#usize i = Result.ok (some raw))
    (hraw : raw.val = packedLevel (key, param)) :
    out.level i = Result.ok ((boundedId key out.level_bound).map (fun id => (id, param))) := by
  unfold storage.packed.MappedArtifactRows.level
  rw [read, bind_ok]
  dsimp only
  rw [artifact_id_prefix (rest := [if param then 1#u8 else 0#u8]) hraw, bind_ok]
  simp only [lift, bind_ok, boundedId]
  have hbit : raw.val[(4#usize).val]? = some (if param then 1#u8 else 0#u8) := by
    rw [hraw, packedLevel, List.getElem?_append_right (by rw [packedU32_length]; decide)]
    simp [packedU32_length]
  by_cases h : key.val < out.level_bound.val
  · have hge : ¬ ((UScalar.cast .Usize key) ≥ out.level_bound) := by
      change ¬ ((UScalar.cast .Usize key).val ≥ out.level_bound.val)
      rw [U32.cast_Usize_val_eq]; omega
    rw [ite_eq_right hge, slice_index_usize_eq hbit, bind_ok]
    cases param <;> simp [h]
  · have hge : (UScalar.cast .Usize key) ≥ out.level_bound := by
      change (UScalar.cast .Usize key).val ≥ out.level_bound.val
      rw [U32.cast_Usize_val_eq]; omega
    simp [h, hge]

/-- A packed term projection checks the actual slot bound. -/
theorem packed_term_of_row {out : storage.packed.MappedArtifactRows} {i : Usize} {key : U32}
    {raw : Slice U8}
    (read : out.row out.terms 4#usize i = Result.ok (some raw))
    (hraw : raw.val = packedU32 key) :
    out.term i = Result.ok (boundedId key out.term_bound) := by
  unfold storage.packed.MappedArtifactRows.term
  rw [read, bind_ok]
  dsimp only
  rw [artifact_id_prefix (rest := []) (by simpa using hraw), bind_ok]
  simp only [lift, bind_ok, core.bool.Bool.then_some, boundedId]
  by_cases h : key.val < out.term_bound.val
  · have hlt : (UScalar.cast .Usize key) < out.term_bound := by
      change (UScalar.cast .Usize key).val < out.term_bound.val
      rwa [U32.cast_Usize_val_eq]
    simp [h, hlt]
  · have hlt : ¬ ((UScalar.cast .Usize key) < out.term_bound) := by
      change ¬ ((UScalar.cast .Usize key).val < out.term_bound.val)
      rwa [U32.cast_Usize_val_eq]
    simp [h, hlt]

/-- The packed declaration and address projections recover the actual row key
and the stored address, and the intervening word recovers its display. -/
theorem packed_decl_of_row {out : storage.packed.MappedArtifactRows} {i : Usize}
    {key display member : U32} {digest : Array U8 32#usize} {raw : Slice U8}
    (read : out.row out.declarations 44#usize i = Result.ok (some raw))
    (hraw : raw.val = packedDeclaration ((key, display), (digest, member))) :
    out.declaration i = Result.ok (some key) ∧ out.address i = Result.ok (some (digest, member)) ∧
      (raw.val.drop 4).take 4 = packedU32 display := by
  have hlen : raw.val.length = 44 := by rw [hraw]; exact packedDeclaration_length _
  have hnames : (packedU32 key ++ packedU32 display).length = 8 := by
    simp [packedU32_length]
  have hpref : ((packedU32 key ++ packedU32 display) ++ digest.val).length = 40 := by
    rw [List.length_append, hnames, digest.property]
    rfl
  have hdigest : (raw.val.drop 8).take 32 = digest.val := by
    rw [hraw]
    change (((packedU32 key ++ packedU32 display) ++ digest.val ++ packedU32 member).drop 8).take 32 = _
    rw [List.append_assoc, ← hnames, List.drop_left]
    exact List.take_left' digest.property
  have htail40 : raw.val.drop 40 = packedU32 member := by
    rw [hraw]
    change ((packedU32 key ++ packedU32 display) ++ digest.val ++ packedU32 member).drop 40 = _
    rw [← hpref, List.drop_left]
  have hdisp : (raw.val.drop 4).take 4 = packedU32 display := by
    rw [hraw]
    simp only [packedDeclaration, List.append_assoc]
    rw [← packedU32_length key, List.drop_left, packedU32_length key,
      ← packedU32_length display, List.take_left' rfl]
  refine ⟨?_, ?_, hdisp⟩
  · unfold storage.packed.MappedArtifactRows.declaration
    rw [read, bind_ok]
    dsimp only
    rw [artifact_id_prefix (word := key) (rest := packedU32 display ++ digest.val ++ packedU32 member)
        (by rw [hraw]; simp [packedDeclaration, List.append_assoc]),
      bind_ok]
  · unfold storage.packed.MappedArtifactRows.address
    rw [read, bind_ok]
    dsimp only [lift]
    rw [bind_ok]
    change
      (do
        let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) raw
          { start := 8#usize, «end» := 40#usize }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
          (Array.to_slice (Array.repeat 32#usize 0#u8)) s1
        let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) raw
          { start := 40#usize }
        let i ← storage.packed.artifact_id s3
        Result.ok (some (Array.from_slice (Array.repeat 32#usize 0#u8) s2, i))) =
      Result.ok (some (digest, member))
    have hidx1 :
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) raw
          { start := 8#usize, «end» := 40#usize } =
        Result.ok (Slice.from digest.val (by rw [digest.property]; scalar_tac)) := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
        core.slice.index.SliceIndexRangeUsizeSlice.index
      dsimp only
      have hcond : (8#usize : Usize) ≤ 40#usize ∧ (40#usize).val ≤ raw.val.length :=
        ⟨by decide, by rw [hlen]; decide⟩
      rw [ite_eq_left hcond]
      congr 1
      apply Slice.ext
      simp only [Slice.from_val, List.slice]
      exact hdigest
    rw [hidx1, bind_ok]
    have hcopy :
        core.slice.Slice.copy_from_slice core.marker.CopyU8
          (Array.to_slice (Array.repeat 32#usize 0#u8))
          (Slice.from digest.val (by rw [digest.property]; scalar_tac)) =
        Result.ok (Slice.from digest.val (by rw [digest.property]; scalar_tac)) := by
      unfold core.slice.Slice.copy_from_slice
      simp only [Array.to_slice]
      simp
    rw [hcopy, bind_ok]
    have hidx2 :
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) raw
          { start := 40#usize } =
        Result.ok (Slice.from (packedU32 member) (by rw [packedU32_length]; scalar_tac)) := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
        core.slice.index.SliceIndexRangeFromUsizeSlice.index
      dsimp only
      have hcond : (40#usize).val ≤ raw.val.length := by rw [hlen]; decide
      simp only [hcond, ↓reduceIte]
      congr 1
      apply Slice.ext
      simp only [Slice.drop, Slice.from_val]
      exact htail40
    rw [hidx2, bind_ok, artifact_id_prefix (word := member) (rest := []) (by simp [Slice.from_val]), bind_ok]
    congr 2
    congr 1
    apply Aeneas.Std.Array.ext
    simp [Array.from_slice, Slice.from_val]

private theorem row_length {table : storage.packed.MappedArtifactRows}
    {r : core.ops.range.Range Usize} {w i : Usize} {raw : Slice U8}
    (hw : 0 < w.val) (h : table.row r w i = Result.ok (some raw)) : raw.val.length = w.val := by
  unfold storage.packed.MappedArtifactRows.row
    core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len at h
  rw [bind_ok, usize_div_eq hw, bind_ok] at h
  split at h
  · cases Result.ok_injective h
  · rename_i hlt
    have hlt' : i.val < (r.«end».val - r.start.val) / w.val := Nat.lt_of_not_ge hlt
    have hleProd : (i.val + 1) * w.val ≤ r.«end».val - r.start.val := by
      have h1 : i.val + 1 ≤ (r.«end».val - r.start.val) / w.val := hlt'
      have h2 := Nat.mul_le_mul_right w.val h1
      exact h2.trans (Nat.div_mul_le_self _ _)
    have hrOrd : r.start.val < r.«end».val := by
      have : 0 < (i.val + 1) * w.val := Nat.mul_pos (Nat.succ_pos _) hw
      omega
    have hrEnd : r.«end».val < UScalar.size .Usize := by
      have := r.«end».hBounds
      simp only [UScalar.size, UScalarTy.Usize_numBits_eq] at this ⊢
      exact this
    have hstepEq : i.val * w.val + w.val = (i.val + 1) * w.val := by rw [Nat.succ_mul]
    have hmulVal : (Std.Usize.wrapping_mul i w).val = i.val * w.val := by
      rw [Std.Usize.wrapping_mul_val_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hstVal : (Std.Usize.wrapping_add r.start (Std.Usize.wrapping_mul i w)).val =
        r.start.val + i.val * w.val := by
      rw [Std.Usize.wrapping_add_val_eq, hmulVal]
      exact Nat.mod_eq_of_lt (by omega)
    have hi3Val : (Std.Usize.wrapping_add (Std.Usize.wrapping_add r.start (Std.Usize.wrapping_mul i w)) w).val =
        r.start.val + i.val * w.val + w.val := by
      rw [Std.Usize.wrapping_add_val_eq, hstVal]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [lift, bind_ok] at h
    obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases Option.some.inj (Result.ok_injective h)
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index at hs1
    dsimp only at hs1
    split at hs1
    · rename_i hcond
      cases Result.ok_injective hs1
      have hle : r.start.val + i.val * w.val + w.val ≤ s.val.length := by
        simpa only [hi3Val] using hcond.2
      simp only [Slice.from_val, List.slice, List.length_take, List.length_drop, hstVal, hi3Val]
      omega
    · simp at hs1

/-- The key and member-address getters read the same packed declaration
record. A successful key lookup supplies a complete address. -/
theorem packed_address_of_declaration {table : parse.artifact.InstalledRows} {index : Usize} {key : U32}
    (call : table.get .Declarations index = Result.ok (some key)) :
    ∃ address, table.address index = Result.ok (some address) := by
  change table.declaration index = _ at call
  unfold storage.packed.MappedArtifactRows.declaration at call
  obtain ⟨read, readAt, call⟩ := bind_eq_ok call
  cases read with
  | none => cases Result.ok_injective call
  | some raw =>
    have width : raw.val.length = 44 := row_length (by decide) readAt
    change ∃ address, storage.packed.MappedArtifactRows.address table index = Result.ok (some address)
    unfold storage.packed.MappedArtifactRows.address
    rw [readAt, bind_ok]
    dsimp only [lift]
    rw [bind_ok]
    change ∃ address,
      (do
        let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) raw
          { start := 8#usize, «end» := 40#usize }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
          (Array.to_slice (Array.repeat 32#usize 0#u8)) s1
        let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) raw
          { start := 40#usize }
        let i ← storage.packed.artifact_id s3
        Result.ok (some (Array.from_slice (Array.repeat 32#usize 0#u8) s2, i))) =
      Result.ok (some address)
    have hcond1 : (8#usize : Usize) ≤ 40#usize ∧ (40#usize).val ≤ raw.val.length :=
      ⟨by decide, by rw [width]; decide⟩
    let slice32 := Slice.from (raw.val.slice 8 40) (by simp only [List.slice, List.length_take, List.length_drop, width]; scalar_tac)
    have hidx1 :
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) raw
          { start := 8#usize, «end» := 40#usize } = Result.ok slice32 := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
        core.slice.index.SliceIndexRangeUsizeSlice.index
      dsimp only
      rw [ite_eq_left hcond1]
      rfl
    rw [hidx1, bind_ok]
    have hcopy :
        core.slice.Slice.copy_from_slice core.marker.CopyU8
          (Array.to_slice (Array.repeat 32#usize 0#u8)) slice32 =
        Result.ok slice32 := by
      unfold core.slice.Slice.copy_from_slice
      have hlen32 : slice32.val.length = 32 := by
        simp only [slice32, Slice.from_val, List.slice, List.length_take, List.length_drop, width]
        decide
      simp [hlen32]
    rw [hcopy, bind_ok]
    have hcond2 : (40#usize).val ≤ raw.val.length := by rw [width]; decide
    let tail4 := Slice.from (raw.val.drop 40) (by simp [width]; scalar_tac)
    have hidx2 :
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) raw
          { start := 40#usize } = Result.ok tail4 := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
        core.slice.index.SliceIndexRangeFromUsizeSlice.index
      dsimp only
      simp only [hcond2, ↓reduceIte]
      congr 1
    rw [hidx2, bind_ok]
    have htailLen : tail4.val.length = 4 := by simp [tail4, Slice.from_val, width]
    have hi0 : ∃ b0, Slice.index_usize tail4 0#usize = Result.ok b0 :=
      ⟨tail4.val[0]'(by omega), slice_index_usize_eq (List.getElem?_eq_getElem (by simp [htailLen]))⟩
    have hi1 : ∃ b1, Slice.index_usize tail4 1#usize = Result.ok b1 :=
      ⟨tail4.val[1]'(by omega), slice_index_usize_eq (List.getElem?_eq_getElem (by simp [htailLen]))⟩
    have hi2 : ∃ b2, Slice.index_usize tail4 2#usize = Result.ok b2 :=
      ⟨tail4.val[2]'(by omega), slice_index_usize_eq (List.getElem?_eq_getElem (by simp [htailLen]))⟩
    have hi3 : ∃ b3, Slice.index_usize tail4 3#usize = Result.ok b3 :=
      ⟨tail4.val[3]'(by omega), slice_index_usize_eq (List.getElem?_eq_getElem (by simp [htailLen]))⟩
    obtain ⟨b0, hb0⟩ := hi0
    obtain ⟨b1, hb1⟩ := hi1
    obtain ⟨b2, hb2⟩ := hi2
    obtain ⟨b3, hb3⟩ := hi3
    unfold storage.packed.artifact_id
    rw [hb0, bind_ok, hb1, bind_ok, hb2, bind_ok, hb3, bind_ok, bind_ok]
    exact ⟨_, rfl⟩

private theorem displays_at {input : parse.Input} {keys displays : List U32}
    (ordered : List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = Result.ok display)
      keys displays)
    {i : Nat} {key : U32} (keyAt : keys[i]? = some key) :
    ∃ display, displays[i]? = some display ∧ parse.views.Input.committed_display_name input key = Result.ok display := by
  induction ordered generalizing i with
  | nil => simp at keyAt
  | cons displayAt _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at keyAt
      cases keyAt
      exact ⟨_, rfl, displayAt⟩
    | succ i => exact ih keyAt

/-- The entry packed for publication retains the same key and supplied member
address at each flattened declaration index. Its display comes from the
committed input at that key. -/
theorem RegistryBinds.packed_member_at {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {hash : Array U8 32#usize} {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (binds : RegistryBinds before after cp arg tag hash imports rows addresses)
    {index : Usize} {key : U32} {address : Array U8 32#usize × U32}
    (keyAt : rows.declarations.val[index.val]? = some key)
    (addressAt : addresses.val[index.val]? = some address) :
    binds.packed.get .Declarations index = Result.ok (some key) ∧
    binds.packed.address index = Result.ok (some address) ∧
    ∃ display, parse.views.Input.committed_display_name before key = Result.ok display ∧
      ∃ raw : Slice U8, binds.packed.row binds.packed.declarations 44#usize index = Result.ok (some raw) ∧
        (raw.val.drop 4).take 4 = (core.num.U32.to_le_bytes display).val := by
  obtain ⟨displays, _, _, _, ordered, _, _, _, packed⟩ := installed_rows_pack binds.pack
  obtain ⟨display, displayAt, committed⟩ := displays_at ordered keyAt
  have entryAt : ((rows.declarations.val.zip displays.val).zip addresses.val)[index.val]? =
      some ((key, display), address) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_zip_eq_some.mpr ⟨keyAt, displayAt⟩, addressAt⟩
  obtain ⟨o, hrow, ho⟩ := (packed_rows packed).2.2.2.2.2.2.1 index
  simp only [alloc.vec.Vec.deref, Slice.from_val, entryAt, Option.map_some] at ho
  cases o with
  | none => cases ho
  | some raw =>
    have hraw : raw.val = packedDeclaration ((key, display), address) := Option.some.inj ho
    have recovered := packed_decl_of_row hrow hraw
    exact ⟨recovered.1, recovered.2.1, display, committed, raw, hrow, recovered.2.2⟩

/-- The projections read the emitted vectors with the extents at the
packing input. The declaration display is the stored word at each entry. -/
def PackedRowsAt (input : parse.Input) (rows : parse.artifact.arena.Rows)
    (addresses : Slice (Array U8 32#usize × U32)) (installed : parse.artifact.InstalledRows) : Prop :=
    ∃ (displays : List U32) (nameBound levelBound termBound : Usize),
      verified_arena.Arena.len input.env.names = Result.ok nameBound ∧
      verified_arena.Arena.len input.t.u.levels = Result.ok levelBound ∧
      scope_backend.Storage.node_len input.t.scope = Result.ok termBound ∧
      List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = Result.ok display)
        rows.declarations.val displays ∧
      (∀ i : Usize, installed.get .Names i =
        Result.ok (rows.names.val[i.val]?.bind (fun key => boundedId key nameBound))) ∧
      (∀ i : Usize, installed.level i =
        Result.ok ((rows.levels.val.zip rows.level_parameters.val)[i.val]?.bind fun (key, param) =>
          (boundedId key levelBound).map (fun id => (id, param)))) ∧
      (∀ i : Usize, installed.get .Levels i = (do
        let level ← installed.level i
        Result.ok (level.map Prod.fst))) ∧
      (∀ i : Usize, installed.get .Terms i =
        Result.ok (rows.terms.val[i.val]?.bind (fun key => boundedId key termBound))) ∧
      (∀ i : Usize, installed.get .Declarations i = Result.ok rows.declarations.val[i.val]?) ∧
      (∀ i : Usize, installed.address i = Result.ok addresses.val[i.val]?) ∧
      (∀ (i : Usize) (display : U32), displays[i.val]? = some display →
        ∃ bytes : Slice U8, installed.row installed.declarations 44#usize i = Result.ok (some bytes) ∧
          (bytes.val.drop 4).take 4 = (core.num.U32.to_le_bytes display).val)

/-- Every packed projection, including a miss beyond its vector, is fixed by
the actual construction. -/
theorem installed_rows_fields {input : parse.Input} {rows : parse.artifact.arena.Rows}
    {addresses : Slice (Array U8 32#usize × U32)} {installed : parse.artifact.InstalledRows}
    (call : parse.artifact.InstalledRows.from_owned input rows addresses = Result.ok installed) :
    PackedRowsAt input rows addresses installed := by
  obtain ⟨displays, names, levels, terms, displayFor, namesAt, levelsAt, termsAt, packed⟩ :=
    installed_rows_pack call
  obtain ⟨nameBound, levelBound, termBound, nameRows, levelRows, termRows, declRows,
    _, displayCount, addressCount⟩ := packed_rows packed
  simp only [alloc.vec.Vec.deref, Slice.from_val] at nameRows levelRows termRows declRows displayCount addressCount
  refine ⟨displays.val, names, levels, terms, namesAt, levelsAt, termsAt, displayFor,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change installed.name i = _
    obtain ⟨o, hrow, ho⟩ := nameRows i
    cases selected : rows.names.val[i.val]? with
    | none =>
      rw [selected, Option.map_none] at ho
      cases o with
      | none => simp [MappedArtifactRows.name, hrow]
      | some _ => cases ho
    | some key =>
      rw [selected, Option.map_some] at ho
      cases o with
      | none => cases ho
      | some raw =>
        simpa only [nameBound, Option.bind_some] using packed_name_of_row hrow (Option.some.inj ho)
  · intro i
    obtain ⟨o, hrow, ho⟩ := levelRows i
    cases selected : (rows.levels.val.zip rows.level_parameters.val)[i.val]? with
    | none =>
      rw [selected, Option.map_none] at ho
      cases o with
      | none =>
        change MappedArtifactRows.level installed i = Result.ok none
        unfold MappedArtifactRows.level
        rw [hrow, bind_ok]
      | some _ => cases ho
    | some entry =>
      obtain ⟨key, param⟩ := entry
      rw [selected, Option.map_some] at ho
      cases o with
      | none => cases ho
      | some raw =>
        simpa only [parse.artifact.InstalledRows.level, levelBound, Option.bind_some] using
          packed_level_of_row hrow (Option.some.inj ho)
  · intro i
    simp only [parse.artifact.InstalledRows.get]
    congr 1
    funext value
    cases value with
    | none => rfl
    | some level =>
      obtain ⟨key, param⟩ := level
      change Std.bind (Result.ok key) (fun mapped => Result.ok (some mapped)) = Result.ok (some key)
      rw [bind_ok]
  · intro i
    change installed.term i = _
    obtain ⟨o, hrow, ho⟩ := termRows i
    cases selected : rows.terms.val[i.val]? with
    | none =>
      rw [selected, Option.map_none] at ho
      cases o with
      | none => simp [MappedArtifactRows.term, hrow]
      | some _ => cases ho
    | some key =>
      rw [selected, Option.map_some] at ho
      cases o with
      | none => cases ho
      | some raw =>
        simpa only [termBound, Option.bind_some] using packed_term_of_row hrow (Option.some.inj ho)
  have member (i : Usize) :
      installed.get .Declarations i = Result.ok rows.declarations.val[i.val]? ∧
      installed.address i = Result.ok addresses.val[i.val]? ∧
      (∀ display, displays.val[i.val]? = some display →
        ∃ bytes : Slice U8, installed.row installed.declarations 44#usize i = Result.ok (some bytes) ∧
          (bytes.val.drop 4).take 4 = (core.num.U32.to_le_bytes display).val) := by
    obtain ⟨o, hrow, ho⟩ := declRows i
    by_cases inRange : i.val < rows.declarations.val.length
    · have displayRange : i.val < displays.val.length := displayCount ▸ inRange
      have addressRange : i.val < addresses.val.length := addressCount ▸ inRange
      have entry : ((rows.declarations.val.zip displays.val).zip addresses.val)[i.val]? =
          some ((rows.declarations.val[i.val], displays.val[i.val]), addresses.val[i.val]) :=
        List.getElem?_zip_eq_some.mpr ⟨List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_eq_getElem inRange, List.getElem?_eq_getElem displayRange⟩,
          List.getElem?_eq_getElem addressRange⟩
      rw [entry, Option.map_some] at ho
      cases o with
      | none => cases ho
      | some raw =>
        obtain ⟨decl, address, displayed⟩ := packed_decl_of_row hrow (Option.some.inj ho)
        refine ⟨?_, ?_, ?_⟩
        · change installed.declaration i = _
          rwa [List.getElem?_eq_getElem inRange]
        · rwa [List.getElem?_eq_getElem addressRange]
        · intro display atIndex
          rw [List.getElem?_eq_getElem displayRange, Option.some.injEq] at atIndex
          exact ⟨raw, hrow, displayed.trans (congrArg packedU32 atIndex)⟩
    · have keyMissing := List.getElem?_eq_none (l := rows.declarations.val) (Nat.le_of_not_gt inRange)
      have displayMissing : displays.val[i.val]? = none := List.getElem?_eq_none (by rw [← displayCount]; omega)
      have addressMissing : addresses.val[i.val]? = none := List.getElem?_eq_none (by rw [← addressCount]; omega)
      have entryMissing :
          ((rows.declarations.val.zip displays.val).zip addresses.val)[i.val]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_zip, ← displayCount, ← addressCount, Nat.min_self]
        omega
      rw [entryMissing, Option.map_none] at ho
      cases o with
      | some _ => cases ho
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · change installed.declaration i = _
          simp [MappedArtifactRows.declaration, hrow, keyMissing]
        · change MappedArtifactRows.address installed i = _
          unfold MappedArtifactRows.address
          rw [hrow, addressMissing, bind_ok]
        · intro display found
          rw [displayMissing] at found
          cases found
  exact ⟨fun i => (member i).1, fun i => (member i).2.1, fun i => (member i).2.2⟩

end Layered.Check.ModuleCodec
