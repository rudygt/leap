module

public import LeapRefinement.Image.WriterAgree

/-!
# The declaration visit is the map's lookups

Under `DeclRowsLookup`, the entries `try_for_each_sorted_uncached` visits have strictly ascending
keys and are the map's lookups, and a key it does not visit is looked up as absent
(`visit_agrees`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement Leap.Refinement.Models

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


/-- `UncachedBase` reads one value: its three cases exclude one another by the index, and each
fixes the value. -/
theorem uncachedBase_fun {D T : Type} {dec : Kernel.storage.Decoder D T}
    {image : alloc.sync.Arc Kernel.flat.Image} {b : Kernel.storage.Base T} {i : Usize} {v v' : T}
    (h : UncachedBase dec image b i v) (h' : UncachedBase dec image b i v') : v = v' := by
  rcases h with ⟨hl, rfl⟩ | ⟨hge, fl, hfl, ⟨hp, hpk⟩ | ⟨hp, -, hdec⟩⟩ <;>
  rcases h' with ⟨hl', rfl⟩ | ⟨hge', fl', hfl', ⟨hp', hpk'⟩ | ⟨hp', -, hdec'⟩⟩
  · rfl
  all_goals try (exfalso; omega)
  all_goals (rw [hfl] at hfl'; cases hfl')
  · rw [hpk] at hpk'
    have := Result.ok_injective hpk'
    simp only [Option.some.injEq] at this
    exact this
  · exfalso; omega
  · exfalso; omega
  · rw [hdec] at hdec'
    exact Result.ok_injective hdec'

theorem visited_rows {D : Type} {dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl)}
    {image : alloc.sync.Arc Kernel.flat.Image}
    {fa : Kernel.storage.FlatMap U32 (alloc.sync.Arc Kernel.env.Decl)} {vs rows : List (U32 × Kernel.env.Decl)}
    (hvl : vs.length = fa.entries.len.val)
    (hvs : ∀ i (h : i < vs.length), UncachedBase dec image fa.entries ⟨BitVec.ofNat _ i⟩ vs[i])
    (hrl : rows.length = fa.entries.len.val)
    (hrs : ∀ (i : Usize) (h : i.val < rows.length), UncachedBase dec image fa.entries i rows[i.val]) :
    vs = rows := by
  apply List.ext_getElem (by rw [hvl, hrl])
  intro j h1 h2
  have hb : j < 2 ^ UScalarTy.Usize.numBits := by
    have := fa.entries.len.hBounds; omega
  have hu : (⟨BitVec.ofNat _ j⟩ : Usize).val = j := by
    change (BitVec.ofNat _ j).toNat = j
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  have hr := hrs ⟨BitVec.ofNat _ j⟩ (by rw [hu]; exact h2)
  simp only [hu] at hr
  exact uncachedBase_fun (hvs j h1) hr

theorem visit_agrees : VisitAgrees := by
  intro D dec image m flat loc hrows hflat hloc
  obtain ⟨vs, hvs, hfl⟩ := hflat
  obtain ⟨hlnd, hlmem⟩ := hloc
  obtain ⟨rows, hvsr, hnd, hlk⟩ : ∃ rows : List (U32 × Kernel.env.Decl), vs = rows ∧
      (rows.map Prod.fst).Nodup ∧
      ∀ k, (∀ d, (k, d) ∈ rows → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ rows) → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok none) := by
    cases hmf : m.flat with
    | none =>
      rw [hmf] at hvs
      refine ⟨[], hvs, by simp, fun k => ⟨fun d hd => by simp at hd, fun _ hs => ?_⟩⟩
      exact lookup_noflat (fun d hd => hs (Or.inl ⟨d, hd⟩)) hmf
    | some fa =>
      rw [hmf] at hvs
      obtain ⟨rows, hrl, hrs, hnd, hlk⟩ := hrows fa hmf
      exact ⟨rows, visited_rows hvs.1 hvs.2 hrl hrs, hnd, hlk⟩
  subst hvsr
  -- membership in the flat part
  have hflatMem : ∀ e, e ∈ flat ↔ e ∈ vs ∧ ¬ Shadowed m e.1 := by
    intro e; rw [hfl, List.mem_filter]; simp
  have hlocMem : ∀ e, e ∈ loc ↔ e ∈ m.«local».contents.entries := hlmem
  -- distinct keys
  have hflatNd : (flat.map Prod.fst).Nodup := by
    rw [hfl]
    exact hnd.sublist (List.Sublist.map _ List.filter_sublist)
  have hdisj : ∀ a ∈ flat.map Prod.fst, a ∉ loc.map Prod.fst := by
    intro a ha hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', hk⟩ := List.mem_map.mp hb
    have hs := ((hflatMem e).mp he).2
    exact hs (Or.inl ⟨e'.2, by rw [← hk]; exact (hlocMem e').mp he'⟩)
  have hallNd : ((flat ++ loc).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hflatNd, hlnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hperm := List.mergeSort_perm (flat ++ loc) (fun a b => decide (a.1.val ≤ b.1.val))
  have hsorted := List.pairwise_mergeSort (le := fun (a b : U32 × Kernel.env.Decl) => decide (a.1.val ≤ b.1.val))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (flat ++ loc)
  have hesNd := (hperm.map Prod.fst).nodup_iff.mpr hallNd
  have hmem : ∀ e, e ∈ (flat ++ loc).mergeSort (fun a b => decide (a.1.val ≤ b.1.val)) ↔ e ∈ flat ++ loc :=
    fun e => hperm.mem_iff
  refine ⟨?_, fun k => ⟨fun d hd => ?_, fun hnot => ?_⟩⟩
  · rw [List.pairwise_map]
    have hne := (List.nodup_iff_pairwise_ne.mp hesNd)
    rw [List.pairwise_map] at hne
    refine (hsorted.and hne).imp ?_
    rintro a b ⟨hle, hab⟩
    simp only [decide_eq_true_eq] at hle
    have : a.1.val ≠ b.1.val := fun e => hab (UScalar.eq_of_val_eq e)
    omega
  · rcases List.mem_append.mp ((hmem _).mp hd) with hf | hl
    · obtain ⟨hr, hs⟩ := (hflatMem _).mp hf
      exact (hlk k).1 d hr hs
    · exact lookup_local ((hlocMem _).mp hl)
  · have hnl : ∀ d, (k, d) ∉ m.«local».contents.entries := fun d hd =>
      hnot d ((hmem _).mpr (List.mem_append_right _ ((hlocMem _).mpr hd)))
    by_cases hs : Shadowed m k
    · rcases hs with ⟨d, hd⟩ | hr
      · exact absurd hd (hnl d)
      · exact lookup_removed hnl hr
    · refine (hlk k).2 (fun d hd => ?_) hs
      exact hnot d ((hmem _).mpr (List.mem_append_left _ ((hflatMem _).mpr ⟨hd, hs⟩)))

end Leap.Image
