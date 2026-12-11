module

public import LeapRefinement.Image.MappedLookup
public import LeapRefinement.Models.Sort
public import LeapRefinement.Models.Host

/-!
# The sorted sources of a declaration map

`Map::sorted_sources_uncached` (`storage/producer.rs`) lists the sources of a declaration map: the
positions of its flat base whose key, as `get_uncached` reads it, is neither shadowed by a local
entry nor removed (`flatSources`), and its local keys, sorted by key (`sorted_sources_spec`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint Leap.Refinement.Models

/-- Key `k` is shadowed in `m` by a local entry or removed. -/
noncomputable def shadowedB (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) (k : U32) : Bool :=
  (m.«local».contents.lookup k).isSome || (m.removed.map.contents.lookup k).isSome

/-- `get_uncached` reads key `k` at position `j` of a flat declaration base. -/
def FlatKey (b : Kernel.storage.Base (U32 × alloc.sync.Arc Kernel.env.Decl)) (j : Usize) (k : U32) : Prop :=
  ∃ er p, Kernel.storage.producer.Base.get_uncached DeclInst b j = Result.ok er ∧
    Kernel.storage.producer.EntryRef.as_ref er = Result.ok p ∧ p.1 = k

/-- The sources of positions `ps` with their keys: those whose key is not shadowed. -/
noncomputable def flatSources (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) (ps : List (Usize × U32)) :
    List (U32 × Kernel.storage.producer.SortedSource) :=
  ps.filterMap fun p => if shadowedB m p.2 then none else some (p.2, .Flat p.1)

theorem sorted_sources_loop0_spec (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl))
    (flat1 : alloc.sync.Arc (Kernel.storage.FlatMap U32 (alloc.sync.Arc Kernel.env.Decl))) :
    ∀ (order : alloc.vec.Vec (U32 × Kernel.storage.producer.SortedSource)) (i : Usize) r,
      Kernel.storage.producer.Map.sorted_sources_uncached_loop0 Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
        core.clone.CloneU32 DeclInst m order flat1 i = Result.ok r →
      ∃ ps : List (Usize × U32),
        ps.map (·.1.val) = List.range' i.val (flat1.entries.len.val - i.val) ∧
        (∀ p ∈ ps, FlatKey flat1.entries p.1 p.2) ∧
        r.val = order.val ++ flatSources m ps := by
  partial_induct Kernel.storage.producer.Map.sorted_sources_uncached_loop0
  intro f ih order i r h
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok, Kernel.storage.Base.impl.len] at h
  split at h
  · rename_i hlt
    obtain ⟨er, her, h⟩ := bind_eq_ok h
    obtain ⟨⟨k, dv⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    erw [hashMap_contains_key_spec _ _ _ eqSpec_u32] at hb
    cases Result.ok_injective hb
    obtain ⟨order1, ho1, h⟩ := bind_eq_ok h
    have hord : order1.val = order.val ++
        (if shadowedB m k then [] else [(k, Kernel.storage.producer.SortedSource.Flat i)]) := by
      unfold shadowedB
      split at ho1
      · rename_i hl
        cases Result.ok_injective ho1
        simp [hl]
      · rename_i hl
        obtain ⟨b1, hb1, ho1⟩ := bind_eq_ok ho1
        erw [hashSet_contains_spec _ _ _ eqSpec_u32] at hb1
        cases Result.ok_injective hb1
        split at ho1
        · rename_i hr
          cases Result.ok_injective ho1
          simp [hl, hr]
        · rename_i hr
          rw [vec_push_val ho1]
          simp at hl hr
          simp [hl, hr, core.clone.impls.CloneU32.clone]
    have hsz : i.val + 1 < UScalar.size .Usize := by
      have := (flat1.entries.len).hBounds
      rw [UScalar.lt_equiv] at hlt
      rw [UScalar.size_def]
      omega
    have hiv : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h1 : (1#usize : Usize).val = 1 := by scalar_tac
      rw [Usize.wrapping_add_val_eq, h1, Nat.mod_eq_of_lt hsz]
    obtain ⟨ps, hps, hkeys, hr⟩ := ih _ _ _ h
    rw [hiv] at hps
    rw [UScalar.lt_equiv] at hlt
    refine ⟨(i, k) :: ps, ?_, ?_, ?_⟩
    · rw [List.map_cons, hps]
      have : flat1.entries.len.val - i.val = (flat1.entries.len.val - (i.val + 1)) + 1 := by omega
      rw [this, List.range'_succ]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨er, (k, dv), her, hk, rfl⟩
      · exact hkeys p hp
    · rw [hr, hord, List.append_assoc]
      congr 1
      simp only [flatSources, List.filterMap_cons]
      split <;> simp
  · rename_i hge
    cases Result.ok_injective h
    refine ⟨[], ?_, by simp, by simp [flatSources]⟩
    rw [UScalar.lt_equiv] at hge
    simp only [List.map_nil]
    rw [show flat1.entries.len.val - i.val = 0 by omega]
    rfl

theorem sorted_sources_loop1_spec :
    ∀ (iter : std.collections.hash.map.Keys U32 (alloc.sync.Arc Kernel.env.Decl))
      (order : alloc.vec.Vec (U32 × Kernel.storage.producer.SortedSource)) r,
      Kernel.storage.producer.Map.sorted_sources_uncached_loop1 core.clone.CloneU32 iter order = Result.ok r →
      r.val = order.val ++ iter.remaining.map fun k => (k, .Local) := by
  partial_induct Kernel.storage.producer.Map.sorted_sources_uncached_loop1
  intro f ih iter order r h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next at hn
  split at hn
  · rename_i hv
    cases Result.ok_injective hn
    cases Result.ok_injective h
    simp [hv]
  · rename_i x xs hv
    cases Result.ok_injective hn
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    cases Result.ok_injective ht
    obtain ⟨order1, ho1, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, vec_push_val ho1, hv]
    simp

/-- The sources `sorted_sources_uncached` lists: the unshadowed positions of the flat base with
their keys, and the local keys, sorted by key. -/
theorem sorted_sources_spec {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)}
    {v : alloc.vec.Vec (U32 × Kernel.storage.producer.SortedSource)}
    (h : Kernel.storage.producer.Map.sorted_sources_uncached Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32 core.clone.CloneU32 DeclInst m = Result.ok v) :
    ∃ ps : List (Usize × U32),
      (match m.flat with
       | none => ps = []
       | some flat1 => ps.map (·.1.val) = List.range flat1.entries.len.val ∧
          ∀ p ∈ ps, FlatKey flat1.entries p.1 p.2) ∧
      v.val.Perm (flatSources m ps ++
        (KernelModel.mapOrder m.«local»).map fun e => (e.1, Kernel.storage.producer.SortedSource.Local)) ∧
      v.val.Pairwise fun x y => x.1.val ≤ y.1.val := by
  unfold Kernel.storage.producer.Map.sorted_sources_uncached at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨order1, ho1, h⟩ := bind_eq_ok h
  have hflat : ∃ ps : List (Usize × U32),
      (match m.flat with
       | none => ps = []
       | some flat1 => ps.map (·.1.val) = List.range flat1.entries.len.val ∧
          ∀ p ∈ ps, FlatKey flat1.entries p.1 p.2) ∧ order1.val = flatSources m ps := by
    split at ho1
    · rename_i hf
      cases Result.ok_injective ho1
      exact ⟨[], by rw [hf], by simp [alloc.vec.Vec.with_capacity, flatSources]⟩
    · rename_i flat1 hf
      obtain ⟨ps, hps, hkeys, hr⟩ := sorted_sources_loop0_spec m flat1 _ _ _ ho1
      refine ⟨ps, ?_, by rw [hr]; simp [alloc.vec.Vec.with_capacity]⟩
      rw [hf]
      have h0 : (0#usize : Usize).val = 0 := by scalar_tac
      rw [h0, Nat.sub_zero, ← List.range_eq_range'] at hps
      exact ⟨hps, hkeys⟩
  obtain ⟨ps, hps, hord1⟩ := hflat
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.keys at hiter
  cases Result.ok_injective hiter
  obtain ⟨order2, ho2, h⟩ := bind_eq_ok h
  have hord2 := sorted_sources_loop1_spec _ _ _ ho2
  simp only [lift, alloc.vec.Vec.deref_mut, Std.bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.slice.Slice.sort_by at hs1
  obtain ⟨sorted, hsorted, hs1⟩ := bind_eq_ok hs1
  dsimp only at hs1
  split at hs1
  swap
  · simp at hs1
  cases Result.ok_injective hs1
  have hc : ∀ a b : (U32 × Kernel.storage.producer.SortedSource),
      (do
        let (ord, _) ←
          Kernel.storage.producer.Map.sorted_sources_uncached.closure.Insts.CoreOpsFunctionFnMutPairShared0PairKSortedSourceShared1PairKSortedSourceOrdering.call_mut
            Kernel.U32.Insts.CoreHashHash core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash
            core.cmp.OrdU32 core.clone.CloneU32 DeclInst () (a, b)
        Result.ok ord) = Result.ok (compare ((fun p : U32 × Kernel.storage.producer.SortedSource => p.1.val) a)
          ((fun p : U32 × Kernel.storage.producer.SortedSource => p.1.val) b)) := by
    rintro ⟨ka, sa⟩ ⟨kb, sb⟩
    simp [Kernel.storage.producer.Map.sorted_sources_uncached.closure.Insts.CoreOpsFunctionFnMutPairShared0PairKSortedSourceShared1PairKSortedSourceOrdering.call_mut,
      Std.bind_ok]
  obtain ⟨hsrt, hperm⟩ := insertionSortByKey_spec hc hsorted
  have hdiag : ∀ x ∈ sorted, x.1 = x.2 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp (hperm.subset hx)
    rfl
  have hv : ∀ hh, (alloc.vec.Vec.val ((fun s => ({ slice := s } : alloc.vec.Vec (U32 × Kernel.storage.producer.SortedSource)))
      (Slice.from (List.map Prod.fst sorted) hh))) = sorted.map Prod.fst := fun hh => Slice.from_val _ _
  refine ⟨ps, hps, ?_, ?_⟩
  · rw [hv]
    have := hperm.map Prod.fst
    simp only [List.map_map, Function.comp_def, List.map_id'] at this
    refine this.trans ?_
    change order2.val.Perm _
    rw [hord2, hord1, List.map_map]
    exact List.Perm.refl _
  · rw [hv, List.pairwise_map]
    refine hsrt.imp_of_mem fun hx hy hxy => ?_
    rw [hdiag _ hx, hdiag _ hy]
    exact hxy

end Leap.Image
