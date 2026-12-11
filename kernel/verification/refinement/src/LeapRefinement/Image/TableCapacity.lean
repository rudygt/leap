module

public import LeapRefinement.Image.VisitWrite
public import LeapRefinement.Image.Directory

/-!
# The capacity of a table `storage::table` builds

A table over `n` hashes has `max (next_power_of_two (2 n)) 16` slots: at least sixteen, a power of
two, and at most half full (`table_capacity`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

theorem table_loop_length (cap : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (slots v : alloc.vec.Vec U64),
      Kernel.storage.table_loop0 iter cap slots = Result.ok v → v.val.length = slots.val.length := by
  partial_induct Kernel.storage.table_loop0
  intro f ih iter slots v h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some p =>
    obtain ⟨i, hash⟩ := p
    iterate 9 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨x, back⟩, hix, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨-, hback⟩ := vec_index_mut_spec hix
    rw [ih _ _ _ h, hback, List.length_set]

theorem table_capacity {hashes : Slice U32} {v : alloc.vec.Vec U64} (h : Kernel.storage.table hashes = Result.ok v) :
    capacityOK v.val.length hashes.val.length = true := by
  unfold Kernel.storage.table at h
  have hmul := Usize.checked_mul_bv_spec (Slice.len hashes) 2#usize
  rcases hm : (Slice.len hashes).checked_mul 2#usize with _ | z
  · simp only [lift, Std.bind_ok, hm, core.option.Option.and_then, core.option.Option.expect, ofOption] at h
    simp at h
  rw [hm] at hmul
  obtain ⟨-, hz, -⟩ := hmul
  simp only [lift, Std.bind_ok, hm, core.option.Option.and_then,
    core.num.Usize.checked_next_power_of_two.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.num.Usize.checked_next_power_of_two] at h
  split at h
  swap
  · simp [core.option.Option.expect, ofOption] at h
  rename_i hp
  simp only [core.option.Option.expect, ofOption, Std.bind_ok] at h
  obtain ⟨slots, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  have hl := table_loop_length _ _ _ _ h
  have hsp := alloc.vec.from_elem_spec core.clone.CloneU64 0#u64
    (core.cmp.impls.OrdUsize.max (Usize.ofNatCore z.val.nextPowerOfTwo hp) 16#usize) rfl
  rw [hs, WP.spec_ok] at hsp
  rw [hl, hsp.1, List.length_replicate]
  have hpow := Nat.isPowerOfTwo_nextPowerOfTwo (z.val)
  have hge := Nat.le_nextPowerOfTwo (z.val)
  have hn : hashes.val.length * 2 = z.val := by rw [hz]; simp [Slice.len]
  have hm : (core.cmp.impls.OrdUsize.max (Usize.ofNatCore z.val.nextPowerOfTwo hp) 16#usize).val =
      max z.val.nextPowerOfTwo 16 := by
    rw [core.cmp.impls.OrdUsize.max_val]; rfl
  rw [hm]
  simp only [capacityOK, decide_eq_true_eq]
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · rcases le_total z.val.nextPowerOfTwo 16 with hle | hle
    · rw [max_eq_right hle]
      exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo
        (Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo Nat.isPowerOfTwo_one)))
    · rw [max_eq_left hle]; exact hpow
  · have : z.val.nextPowerOfTwo ≤ max z.val.nextPowerOfTwo 16 := le_max_left _ _
    omega

end Leap.Image
