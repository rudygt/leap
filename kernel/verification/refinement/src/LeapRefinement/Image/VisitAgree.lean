module

public import LeapRefinement.Image.SortedSources
public import LeapRefinement.Image.WriterSource

/-!
# The sorted sources are the map's lookups

Under `DeclRowsLookup`, `Map::sorted_sources_uncached` lists strictly ascending keys, each resolving
through `Map::get_sorted_value_uncached` to the map's lookup, and a key it does not list is looked
up as absent (`sorted_sources_agrees`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement Leap.Refinement.Models Leap.Refinement.Fixpoint

theorem finite_lookup_mem {V : Type} {m : KernelModel.FiniteMap U32 V} {k : U32} {v : V}
    (h : m.lookup k = some v) : (k, v) ∈ m.entries := by
  unfold KernelModel.FiniteMap.lookup at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk := List.find?_some hp
  have hm := List.mem_of_find?_eq_some hp
  simp only [decide_eq_true_eq] at hk
  obtain ⟨pk, pv⟩ := p
  simp only at hk; subst hk; exact hm

theorem finite_lookup_some {V : Type} (m : KernelModel.FiniteMap U32 V) (k : U32) (v : V) :
    m.lookup k = some v ↔ (k, v) ∈ m.entries := by
  refine ⟨finite_lookup_mem, fun h => ?_⟩
  cases hl : m.lookup k with
  | none =>
    unfold KernelModel.FiniteMap.lookup at hl
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hl
    have := hl (k, v) h
    simp at this
  | some v' =>
    have hm := finite_lookup_mem hl
    have := List.inj_on_of_nodup_map m.unique hm h rfl
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

theorem finite_lookup_none {V : Type} (m : KernelModel.FiniteMap U32 V) (k : U32) :
    m.lookup k = none ↔ ∀ v, (k, v) ∉ m.entries := by
  constructor
  · intro h v hv
    rw [(finite_lookup_some m k v).mpr hv] at h
    cases h
  · intro h
    cases hl : m.lookup k with
    | none => rfl
    | some v => exact absurd ((finite_lookup_some m k v).mp hl) (h v)

theorem lookup_local {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} {k : U32}
    {d : Kernel.env.Decl} (h : (k, d) ∈ m.«local».contents.entries) :
    lookupDeclInMap m k = Result.ok (some d) := by
  unfold lookupDeclInMap Kernel.storage.Map.get
  erw [hashMap_get_spec _ _ _ eqSpec_u32]
  rw [ (finite_lookup_some _ k d).mpr h]
  simp []

theorem lookup_removed {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} {k : U32}
    (hl : ∀ d, (k, d) ∉ m.«local».contents.entries) (hr : k ∈ m.removed.map.contents.entries.map Prod.fst) :
    lookupDeclInMap m k = Result.ok none := by
  unfold lookupDeclInMap Kernel.storage.Map.get
  erw [hashMap_get_spec _ _ _ eqSpec_u32]
  rw [ (finite_lookup_none _ k).mpr hl]
  simp only [Std.bind_ok]
  split
  · rfl
  · obtain ⟨⟨k', u⟩, hm, hk⟩ := List.mem_map.mp hr
    simp only at hk; subst hk
    have hs : (m.removed.map.contents.lookup k').isSome = true := by
      rw [(finite_lookup_some _ k' u).mpr hm]; rfl
    erw [hashSet_contains_spec _ _ _ eqSpec_u32]
    rw [hs]
    simp

theorem lookup_noflat {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} {k : U32}
    (hl : ∀ d, (k, d) ∉ m.«local».contents.entries) (hf : m.flat = none) :
    lookupDeclInMap m k = Result.ok none := by
  unfold lookupDeclInMap Kernel.storage.Map.get
  erw [hashMap_get_spec _ _ _ eqSpec_u32]
  rw [ (finite_lookup_none _ k).mpr hl]
  simp [hf, core.option.Option.is_none]


theorem shadowedB_iff (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) (k : U32) :
    shadowedB m k = true ↔ Shadowed m k := by
  unfold shadowedB Shadowed
  rw [Bool.or_eq_true]
  apply or_congr
  · constructor
    · intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      exact ⟨v, (finite_lookup_some _ _ _).mp hv⟩
    · rintro ⟨v, hv⟩
      rw [(finite_lookup_some _ _ _).mpr hv]
      rfl
  · constructor
    · intro h
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
      exact List.mem_map.mpr ⟨(k, u), (finite_lookup_some _ _ _).mp hu, rfl⟩
    · intro h
      obtain ⟨⟨k', u⟩, hm, hk⟩ := List.mem_map.mp h
      simp only at hk
      subst hk
      rw [(finite_lookup_some _ _ _).mpr hm]
      rfl

/-- A flat source resolves to the row `get_uncached` reads at its position. -/
theorem sorted_value_flat {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)}
    {fa : alloc.sync.Arc (Kernel.storage.FlatMap U32 (alloc.sync.Arc Kernel.env.Decl))} (hfa : m.flat = some fa)
    (k : U32) {i : Usize} {row : U32 × alloc.sync.Arc Kernel.env.Decl}
    (hrow : BaseUncached DeclInst fa.entries i row) :
    ∃ er, Kernel.storage.producer.Map.get_sorted_value_uncached Kernel.U32.Insts.CoreHashHash
        core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash DeclInst m k (.Flat i) = Result.ok er ∧
      Kernel.storage.producer.EntryRef.as_ref er = Result.ok row.2 := by
  obtain ⟨er, hg, ha⟩ := hrow
  unfold Kernel.storage.producer.Map.get_sorted_value_uncached
  simp only [hfa, core.option.Option.as_ref, core.option.Option.expect, lift, alloc.sync.Arc.deref,
    Std.bind_ok, ofOption, hg]
  cases er with
  | Borrowed p =>
    simp only [Kernel.storage.producer.EntryRef.as_ref] at ha
    cases Result.ok_injective ha
    exact ⟨_, rfl, rfl⟩
  | Owned p =>
    simp only [Kernel.storage.producer.EntryRef.as_ref] at ha
    cases Result.ok_injective ha
    exact ⟨_, rfl, rfl⟩

/-- A local source resolves to its local entry, which is the map's lookup. -/
theorem sorted_value_local {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} {k : U32}
    {d : alloc.sync.Arc Kernel.env.Decl} (hd : (k, d) ∈ m.«local».contents.entries) :
    ∃ er, Kernel.storage.producer.Map.get_sorted_value_uncached Kernel.U32.Insts.CoreHashHash
        core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash DeclInst m k .Local = Result.ok er ∧
      Kernel.storage.producer.EntryRef.as_ref er = Result.ok d := by
  unfold Kernel.storage.producer.Map.get_sorted_value_uncached
  simp only [std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index]
  erw [hashMap_get_spec _ _ _ eqSpec_u32]
  rw [(finite_lookup_some _ k d).mpr hd]
  simp only [Std.bind_ok]
  exact ⟨_, rfl, rfl⟩

/-- Two reads of one position agree. -/
theorem flatKey_row {b : Kernel.storage.Base (U32 × alloc.sync.Arc Kernel.env.Decl)} {j : Usize} {k : U32}
    {row : U32 × alloc.sync.Arc Kernel.env.Decl} (hk : FlatKey b j k) (hr : BaseUncached DeclInst b j row) :
    row.1 = k := by
  obtain ⟨er, p, hg, ha, rfl⟩ := hk
  obtain ⟨er', hg', ha'⟩ := hr
  rw [hg] at hg'
  cases Result.ok_injective hg'
  rw [ha] at ha'
  cases Result.ok_injective ha'
  rfl

theorem sorted_sources_agrees : SortedSourcesAgrees := by
  intro m v hrows hv
  obtain ⟨ps, hps, hperm, hsort⟩ := sorted_sources_spec hv
  -- every listed entry, flat or local, with what it resolves to
  have hloc : ∀ k, (k, Kernel.storage.producer.SortedSource.Local) ∈
      (KernelModel.mapOrder m.«local»).map (fun e => (e.1, Kernel.storage.producer.SortedSource.Local)) ↔
        ∃ d, (k, d) ∈ m.«local».contents.entries := by
    intro k
    constructor
    · intro h
      obtain ⟨⟨k', d⟩, hm, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨d, (KernelModel.mapOrder_perm _).subset hm⟩
    · rintro ⟨d, hd⟩
      exact List.mem_map.mpr ⟨(k, d), (KernelModel.mapOrder_perm _).symm.subset hd, rfl⟩
  -- the flat part: rows at every position, read as their keys
  have hflat : ∃ rows : List (U32 × Kernel.env.Decl),
      (∀ p ∈ ps, ∃ h : p.1.val < rows.length, rows[p.1.val].1 = p.2 ∧
        ∃ fa, m.flat = some fa ∧ BaseUncached DeclInst fa.entries p.1 rows[p.1.val]) ∧
      (∀ i (h : i < rows.length), ∃ p ∈ ps, p.1.val = i) ∧
      (rows.map Prod.fst).Nodup ∧
      ∀ k, (∀ d, (k, d) ∈ rows → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ rows) → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok none) := by
    cases hf : m.flat with
    | none =>
      rw [hf] at hps
      subst hps
      refine ⟨[], by simp, by simp, by simp, fun k => ⟨by simp, fun _ hs => ?_⟩⟩
      exact lookup_noflat (fun d hd => hs (Or.inl ⟨d, hd⟩)) hf
    | some fa =>
      rw [hf] at hps
      obtain ⟨hpos, hkeys⟩ := hps
      obtain ⟨rows, hlen, hread, hnodup, hlook⟩ := hrows fa hf
      refine ⟨rows, fun p hp => ?_, fun i hi => ?_, hnodup, hlook⟩
      · have hpl : p.1.val < rows.length := by
          have := List.mem_map_of_mem (f := fun x : Usize × U32 => x.1.val) hp
          rw [hpos, List.mem_range] at this
          omega
        have hr := hread p.1 hpl
        exact ⟨hpl, flatKey_row (hkeys p hp) hr, fa, rfl, hr⟩
      · have : i ∈ ps.map (fun x : Usize × U32 => x.1.val) := by
          rw [hpos, List.mem_range]
          omega
        obtain ⟨p, hp, he⟩ := List.mem_map.mp this
        exact ⟨p, hp, he⟩
  obtain ⟨rows, hpsrow, hcover, hnodup, hlook⟩ := hflat
  -- the positions of `ps` are distinct
  have hpsnd : (ps.map fun x : Usize × U32 => x.1.val).Nodup := by
    cases hf : m.flat with
    | none => rw [hf] at hps; rw [hps]; simp
    | some fa => rw [hf] at hps; rw [hps.1]; exact List.nodup_range
  -- flat entries
  have hflatmem : ∀ e ∈ flatSources m ps, ∃ p ∈ ps, e = (p.2, .Flat p.1) ∧ ¬ Shadowed m p.2 := by
    intro e he
    unfold flatSources at he
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp he
    split at he
    · cases he
    · rename_i hs
      cases he
      refine ⟨p, hp, rfl, fun h => hs ((shadowedB_iff m p.2).mpr h)⟩
  -- flat sources: distinct, and determined by their keys
  have hflatnd : (flatSources m ps).Nodup := by
    unfold flatSources
    refine (List.Nodup.of_map _ hpsnd).filterMap ?_
    intro a a' b ha ha'
    split at ha <;> split at ha' <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at ha ha'
    rw [← ha'] at ha
    simp only [Prod.mk.injEq, Kernel.storage.producer.SortedSource.Flat.injEq] at ha
    exact Prod.ext ha.2 ha.1
  have hflatkey : ∀ e₁ ∈ flatSources m ps, ∀ e₂ ∈ flatSources m ps, e₁.1 = e₂.1 → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hk
    obtain ⟨p, hp, rfl, -⟩ := hflatmem e₁ h₁
    obtain ⟨q, hq, rfl, -⟩ := hflatmem e₂ h₂
    simp only at hk
    obtain ⟨hpl, hpk, -⟩ := hpsrow p hp
    obtain ⟨hql, hqk, -⟩ := hpsrow q hq
    have hi : p.1.val = q.1.val := by
      have hnd := List.nodup_iff_injective_get.mp hnodup
      have := @hnd ⟨p.1.val, by simpa using hpl⟩ ⟨q.1.val, by simpa using hql⟩ (by simp [hpk, hqk, hk])
      simpa using this
    have : p.1 = q.1 := UScalar.eq_of_val_eq hi
    rw [hk, this]
  -- local keys are distinct and not flat
  have hlocnd : (((KernelModel.mapOrder m.«local»).map
      (fun e => (e.1, Kernel.storage.producer.SortedSource.Local))).map fun e => e.1.val).Nodup := by
    rw [List.map_map, show ((fun e : U32 × Kernel.storage.producer.SortedSource => e.1.val) ∘
        fun e : U32 × alloc.sync.Arc Kernel.env.Decl => (e.1, Kernel.storage.producer.SortedSource.Local)) =
        (fun k : U32 => k.val) ∘ Prod.fst from rfl, ← List.map_map]
    have hu := m.«local».contents.unique
    have hp := ((KernelModel.mapOrder_perm m.«local»).map Prod.fst).nodup_iff.mpr hu
    exact hp.map (fun a b h => UScalar.eq_of_val_eq h)
  have hkeysnd : (v.val.map fun e => e.1.val).Nodup := by
    refine (hperm.map fun e : U32 × Kernel.storage.producer.SortedSource => e.1.val).nodup_iff.mpr ?_
    rw [List.map_append, List.nodup_append]
    refine ⟨hflatnd.map_on fun e₁ h₁ e₂ h₂ hk => hflatkey e₁ h₁ e₂ h₂ (UScalar.eq_of_val_eq hk), hlocnd, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
    obtain ⟨p, -, rfl, hns⟩ := hflatmem e he
    obtain ⟨⟨k, d⟩, hm, rfl⟩ := List.mem_map.mp he'
    have : p.2 = k := UScalar.eq_of_val_eq hab
    subst this
    exact hns (Or.inl ⟨d, (KernelModel.mapOrder_perm _).subset hm⟩)
  refine ⟨?_, ?_, ?_⟩
  · -- strictly ascending
    have hle : (v.val.map fun e => e.1.val).Pairwise (· ≤ ·) := List.pairwise_map.mpr hsort
    exact (hle.and (List.nodup_iff_pairwise_ne.mp hkeysnd)).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  · -- every listed entry resolves to the map's lookup
    intro e he
    rcases List.mem_append.mp (hperm.subset he) with hf | hl
    · obtain ⟨p, hp, rfl, hns⟩ := hflatmem e hf
      obtain ⟨hpl, hpk, fa, hfa, hr⟩ := hpsrow p hp
      obtain ⟨er, her, has⟩ := sorted_value_flat hfa p.2 hr
      refine ⟨er, _, her, has, ?_⟩
      refine (hlook p.2).1 _ ?_ hns
      rw [← hpk]
      exact List.getElem_mem _
    · obtain ⟨⟨k, d⟩, hm, rfl⟩ := List.mem_map.mp hl
      have hd := (KernelModel.mapOrder_perm _).subset hm
      obtain ⟨er, her, has⟩ := sorted_value_local hd
      exact ⟨er, d, her, has, lookup_local hd⟩
  · -- a key not listed is absent
    intro k hk
    have hnl : ∀ d, (k, d) ∉ m.«local».contents.entries := by
      intro d hd
      exact hk .Local (hperm.symm.subset (List.mem_append_right _ ((hloc k).mpr ⟨d, hd⟩)))
    by_cases hrm : k ∈ m.removed.map.contents.entries.map Prod.fst
    · exact lookup_removed hnl hrm
    have hns : ¬ Shadowed m k := by
      rintro (⟨d, hd⟩ | h)
      · exact hnl d hd
      · exact hrm h
    refine (hlook k).2 (fun d hd => ?_) hns
    obtain ⟨i, hi, hik⟩ := List.getElem_of_mem hd
    obtain ⟨p, hp, hpi⟩ := hcover i hi
    obtain ⟨hpl, hpk, -⟩ := hpsrow p hp
    have hpk' : p.2 = k := by
      rw [← hpk]
      simp only [hpi, hik]
    subst hpk'
    have hmem : (p.2, Kernel.storage.producer.SortedSource.Flat p.1) ∈ flatSources m ps := by
      unfold flatSources
      refine List.mem_filterMap.mpr ⟨p, hp, ?_⟩
      have : shadowedB m p.2 = false := by
        cases hb : shadowedB m p.2
        · rfl
        · exact absurd ((shadowedB_iff m p.2).mp hb) hns
      simp [this]
    exact hk _ (hperm.symm.subset (List.mem_append_left _ hmem))

end Leap.Image
