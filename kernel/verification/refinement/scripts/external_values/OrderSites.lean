import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# `HashMap` iteration order at its map-building consumers

Rust's iteration order is a function of the map's history, the model's (`mapOrder`) a fixed but unspecified
permutation of the entries. The statements below quantify over every permutation `xs` of the entries
supplied at the call, so they hold for whatever order Rust produced.

* `Cache::retain_below`: for every permutation, the loop gives the same lookup at every key: the entry's
  value if below `length`, else absent.
* `Interner::freeze` (in-memory base): for every permutation of the tail, the merged base gives the same
  lookup at every key: the tail's value, else the old base's.
-/

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Models

namespace OrderSites

/-- Two entries of a list with distinct keys that share a key are the same entry. -/
theorem nodup_fst_eq {α β : Type _} {xs : List (α × β)} (hnd : (xs.map Prod.fst).Nodup)
    {p q : α × β} (hp : p ∈ xs) (hq : q ∈ xs) (hfst : p.1 = q.1) : p = q := by
  induction xs with
  | nil => cases hp
  | cons x tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hpt
    · rcases List.mem_cons.mp hq with rfl | hqt
      · rfl
      · exact absurd (hfst ▸ List.mem_map_of_mem hqt) hnd.1
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exact absurd (hfst.symm ▸ List.mem_map_of_mem hpt) hnd.1
      · exact ih hnd.2 hpt hqt

/-- On permutations of a list with distinct keys, the entry found for a key does not depend on the order. -/
theorem find_key_perm {α β : Type _} {xs ys : List (α × β)} (hperm : xs.Perm ys)
    (hnd : (ys.map Prod.fst).Nodup) (k : α) {dec : ∀ a : α, Decidable (a = k)} :
    xs.find? (fun p => @decide (p.1 = k) (dec p.1)) = ys.find? (fun p => @decide (p.1 = k) (dec p.1)) := by
  cases hf1 : xs.find? (fun p => decide (p.1 = k)) with
  | none =>
    symm
    rw [List.find?_eq_none]
    intro p hp
    exact (List.find?_eq_none.mp hf1) p (hperm.mem_iff.mpr hp)
  | some p =>
    have hpmem : p ∈ ys := hperm.mem_iff.mp (List.mem_of_find?_eq_some hf1)
    have hpk : p.1 = k := by simpa using List.find?_some hf1
    cases hf2 : ys.find? (fun q => decide (q.1 = k)) with
    | none =>
      have := List.find?_eq_none.mp hf2 p hpmem
      simp [hpk] at this
    | some q =>
      have hqmem : q ∈ ys := List.mem_of_find?_eq_some hf2
      have hqk : q.1 = k := by simpa using List.find?_some hf2
      exact congrArg some (nodup_fst_eq hnd hpmem hqmem (hpk.trans hqk.symm))

/-- `Cache::retain_below`'s loop on every permutation `xs` of the map's entries, from the empty map that
`retain_below` starts with: the same lookup at every key. -/
theorem retain_below_any_permutation (self : verified_cache.Cache) (length : Usize)
    (xs : List (U128 × U32)) (hxs : xs.Perm self.data.contents.entries) :
    ∃ out,
      verified_cache.Cache.retain_below_loop self length
        ⟨FiniteMap.empty, by simp [FiniteMap.empty]⟩
        (Usize.ofNatCore self.data.contents.entries.length (usize_lt_pow_of_le_max self.data.sizeBound))
        ⟨xs⟩ = ok out ∧
      ∀ k : U128,
        out.contents.lookup k =
          match self.data.contents.entries.find? (fun p => decide (p.1 = k)) with
          | some p => if p.2.val < length.val then some p.2 else none
          | none => none := by
  have hnodup : (xs.map Prod.fst).Nodup := (hxs.map Prod.fst).nodup_iff.mpr self.data.contents.unique
  have hlen : xs.length = self.data.contents.entries.length := hxs.length_eq
  obtain ⟨out, hout, hlu⟩ := cache_retain_below_loop_spec self length xs hnodup
    ⟨FiniteMap.empty, by simp [FiniteMap.empty]⟩
    (fun p _ => by simp [FiniteMap.lookup, FiniteMap.empty])
    (Usize.ofNatCore self.data.contents.entries.length (usize_lt_pow_of_le_max self.data.sizeBound))
    (by simp [hlen]) (by simp [FiniteMap.empty, hlen, self.data.sizeBound])
  refine ⟨out, hout, fun k => ?_⟩
  rw [hlu k, find_key_perm hxs self.data.contents.unique k]
  cases List.find? (fun p => decide (p.1 = k)) self.data.contents.entries <;>
    simp [FiniteMap.lookup, FiniteMap.empty]

open Classical in
/-- `Interner::freeze`'s loop on an in-memory base, on every permutation `xs` of the tail's entries: the same
lookup at every key, the tail's value or else the old base's. -/
theorem freeze_any_permutation {K V : Type _}
    (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hSH : storage.StableHash K) (hCopy : core.marker.Copy K) (hCV : core.clone.Clone V)
    (hPR : storage.PageRecord (K × V)) (hEq : EqSpec hE) (hClV : ∀ v, hCV.clone v = ok v)
    (tail : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (b : Bool) (leases : Usize) (base : storage.Map K V)
    (hflat : base.flat = none) (hundo : base.undo = none)
    (xs : List (K × V)) (hxs : xs.Perm tail.contents.entries)
    (remaining : Usize) (hrem : remaining.val = xs.length)
    (hbound : base.local.contents.entries.length + xs.length ≤ Usize.max) :
    ∃ base',
      verified_interner.Interner.freeze_loop hH hE hSH hCopy hCV hPR tail b leases base remaining ⟨xs⟩ =
        ok base' ∧
      base'.flat = none ∧ base'.undo = none ∧
      ∀ k : K,
        base'.local.contents.lookup k =
          match tail.contents.entries.find? (fun p => decide (p.1 = k)) with
          | some p => some p.2
          | none => base.local.contents.lookup k := by
  have hnodup : (xs.map Prod.fst).Nodup := (hxs.map Prod.fst).nodup_iff.mpr tail.contents.unique
  obtain ⟨base', hout, hf, hu, hlu⟩ := interner_freeze_loop_order_indep hH hE hSH hCopy hCV hPR hEq hClV tail b
    leases base hflat hundo xs hnodup remaining hrem hbound
  refine ⟨base', hout, hf, hu, fun k => ?_⟩
  rw [hlu k, find_key_perm hxs tail.contents.unique k]
  congr

end OrderSites
