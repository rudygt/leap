import Layered.Check.EnvInvariant
import LeapRefinement.Fixpoint
import LeapRefinement.Terms.NodeEq

/-! # Lookup in the kernel's fixed spelling table -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

private theorem searchTotal {T : Type _} {cmp : T → T → Result Ordering}
    (total : ∀ a b, ∃ ord, cmp a b = Result.ok ord) (xs : List T) (target : T)
    (base size : Nat) (bound : base + size ≤ xs.length) :
    ∃ r, StdModel.binarySearchAux cmp xs target base size bound = Result.ok r ∧
      (∀ i, r = .Ok i → i < xs.length) ∧ (∀ i, r = .Err i → i ≤ xs.length) := by
  rw [StdModel.binarySearchAux]
  split
  · refine ⟨_, rfl, ?_, ?_⟩ <;> intro i h <;> cases h
    omega
  split
  · dsimp only
    obtain ⟨ord, hOrd⟩ := total _ target
    rw [hOrd, bind_ok]
    exact searchTotal total xs target _ _ _
  · obtain ⟨ord, hOrd⟩ := total _ target
    rw [hOrd, bind_ok]
    cases ord <;> refine ⟨_, rfl, ?_, ?_⟩ <;> intro i h <;> cases h <;> omega
termination_by size
decreasing_by omega

private theorem searchHit {T : Type _} {cmp : T → T → Result Ordering}
    (identifies : ∀ a b, cmp a b = Result.ok .eq → a = b) (xs : List T) (target : T)
    (base size : Nat) (bound : base + size ≤ xs.length) (idx : Nat)
    (h : StdModel.binarySearchAux cmp xs target base size bound = Result.ok (.Ok idx)) :
    xs[idx]? = some target := by
  rw [StdModel.binarySearchAux] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · dsimp only at h
    obtain ⟨ord, _, rest⟩ := bind_eq_ok h
    exact searchHit identifies xs target _ _ _ idx rest
  · obtain ⟨ord, eq, rest⟩ := bind_eq_ok h
    cases ord <;> cases Result.ok_injective rest
    rw [List.getElem?_eq_getElem (by omega), identifies _ _ eq]
termination_by size
decreasing_by omega

set_option maxHeartbeats 6000000 in
-- the search is evaluated over the whole sorted table of 25 spellings
theorem spelling_search_indexed (i : Fin 25) :
    StdModel.binarySearchAux (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp
      synthetic.SPELLINGS.val (synthetic.SPELLINGS.val[i.val]'(by simp [synthetic.SPELLINGS.property]))
      0 25 (by simp [synthetic.SPELLINGS.property]) = Result.ok (.Ok i.val) := by
  unfold synthetic.SPELLINGS
  simp (disch := (rw [U32.max_eq]; decide +kernel)) only [Array.make_val, toStr_eq, toStrOfLe,
    Leap.Refinement.Terms.byteArray_toList_eq_data_toList, ← String.utf8Encode_toList]
  fin_cases i <;> iterate 6
    rw [StdModel.binarySearchAux]
    simp (config := { decide := true }) only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceDIte, Shared0A.Insts.CoreCmpOrd.cmp, Str.Insts.CoreCmpOrd.cmp, bind_ok]
  all_goals rfl

private theorem cmpByteList_eq : ∀ xs ys : List U8, StdModel.cmpByteList xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [StdModel.cmpByteList] at h
  | _ :: _, [], h => by simp [StdModel.cmpByteList] at h
  | a :: xs, b :: ys, h => by
    unfold StdModel.cmpByteList at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hab : a = b := UScalar.eq_of_val_eq (by omega)
        rw [hab, cmpByteList_eq xs ys h]

theorem synthetic_position_total_framing (text : Str) :
    ∃ o, synthetic.position text = Result.ok o ∧ ∀ idx, o = some idx → idx.val < spellingSlotCount.val := by
  unfold synthetic.position
  simp only [lift, bind_ok]
  unfold core.slice.Slice.binary_search
  have hStrTot : ∀ a b : Str, ∃ ord, (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok ord :=
    fun a b => ⟨StdModel.cmpByteList a.val b.val, rfl⟩
  have hLen : (Array.to_slice synthetic.SPELLINGS).val.length = spellingSlotCount.val := by
    simp [Array.to_slice]
  obtain ⟨r0, hr0, hOk, hErr⟩ := searchTotal hStrTot
    (Array.to_slice synthetic.SPELLINGS).val text 0 (Array.to_slice synthetic.SPELLINGS).val.length (by simp)
  rw [hr0, bind_ok]
  have hMax : spellingSlotCount.val < 2 ^ UScalarTy.Usize.numBits := spellingSlotCount.hBounds
  cases r0 with
  | Ok k =>
    have hlt : k < spellingSlotCount.val := hLen ▸ hOk k rfl
    have hltB : k < 2 ^ UScalarTy.Usize.numBits := Nat.lt_trans hlt hMax
    refine ⟨some (UScalar.ofNatCore k hltB), ?_, fun _ h => by cases Option.some.inj h; exact hlt⟩
    dsimp only
    rw [dite_eq_left hltB, bind_ok]
    rfl
  | Err k =>
    have hle : k ≤ spellingSlotCount.val := hLen ▸ hErr k rfl
    have hltB : k < 2 ^ UScalarTy.Usize.numBits := Nat.lt_of_le_of_lt hle hMax
    refine ⟨none, ?_, fun _ h => by cases h⟩
    dsimp only
    rw [dite_eq_left hltB, bind_ok]
    rfl

theorem synthetic_position_some_framing {text : Str} {idx : Usize}
    (h : synthetic.position text = Result.ok (some idx)) :
    synthetic.SPELLINGS.val[idx.val]? = some text := by
  unfold synthetic.position at h
  simp only [lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold core.result.Result.ok at h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok idx0 =>
    cases Option.some.inj (Result.ok_injective h)
    unfold core.slice.Slice.binary_search at hr
    obtain ⟨r0, hr0, hr⟩ := bind_eq_ok hr
    cases r0 with
    | Err _ =>
      dsimp only at hr
      split at hr
      · cases Result.ok_injective hr
      · simp at hr
    | Ok k =>
      dsimp only at hr
      split at hr
      · rename_i hklt
        cases core.result.Result.Ok.inj (Result.ok_injective hr)
        have hStrCmp : ∀ a b : Str,
            (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok .eq → a = b := by
          intro a b hab
          unfold Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd.cmp at hab
          exact (Slice.eq_iff a b).mpr (cmpByteList_eq a.val b.val (Result.ok_injective hab))
        have h0 := searchHit hStrCmp _ text _ _ _ k hr0
        simpa [Array.to_slice, UScalar.ofNatCore] using h0
      · simp at hr

end Layered.Check
