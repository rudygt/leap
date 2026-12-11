module

public import LeapRefinement.Host.Transfer.Exclusive
public import LeapRefinement.Host.Transfer.MapClone

/-!
# Branch-confluence transfers for `record_new_name` and `insert_arc` (`host-interface.md:224`)

Backs the two matched `Arc::get_mut` sites whose exclusive and shared branches return the exact
same result:
- `env.Environment.record_new_name` (`env.rs:635`, `[c34cd01426]`);
- `env.Environment.insert_arc` (`env.rs:809`, 89 callers).

In both functions, the exclusive branch calls `storage.Map.insert_if_absent` (`storage.rs:619-634`),
whose fast path (when `flat = none` and `undo = none`) uses `self.local.entry(key)` instead of
`self.contains_key(&key)` followed by `self.insert(key, value)`. The core model lemma
`map_entry_insert_if_absent_eq_contains_insert` is provable directly on `model-wave2`.
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated

namespace Leap.Host.Transfer

/-- Fast-path `entry` insertion matching `storage.rs:619-628` (`flat = none ∧ undo = none`).
Once `c34cd01426` lands, `storage.Map.insert_if_absent` unfolds to this expression on the fast
path and directly to `contains_key` + `insert` otherwise. -/
def mapLocalEntryInsertIfAbsent {K V : Type _}
    (hHash : core.hash.Hash K) (hEq : core.cmp.Eq K)
    (m : storage.Map K V) (key : K) (value : V) :
    Result (Bool × storage.Map K V) := do
  let (e, back) ←
    std.collections.hash.map.HashMap.entry hEq hHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.local key
  match e with
  | .Occupied o =>
    Result.ok (false, { m with «local» := back (.Occupied o) })
  | .Vacant v =>
    let (v', insBack) ← std.collections.hash.map.VacantEntry.insert v value
    Result.ok (true, { m with «local» := back (.Vacant (insBack v')) })

open Classical in
/-- Writing back the value a lookup found leaves a finite map unchanged (its keys are unique). -/
theorem updateValue_found {K V : Type _} (m : KernelModel.FiniteMap K V) (k : K)
    {p : K × V} (h : m.entries.find? (fun q => decide (q.1 = k)) = some p) :
    KernelModel.updateValue m p.1 p.2 = m := by
  obtain ⟨es, hu⟩ := m
  have hp : p ∈ es := List.mem_of_find?_eq_some h
  simp only [KernelModel.updateValue, KernelModel.FiniteMap.mk.injEq]
  conv_rhs => rw [← List.map_id es]
  refine List.map_congr_left fun q hq => ?_
  by_cases hk : q.1 = p.1
  · have := List.inj_on_of_nodup_map hu hq hp hk
    subst this
    simp
  · simp [hk]

/-- Core branch-confluence lemma (provable now on `model-wave2`): on any `storage.Map K V` with
`flat = none` and `undo = none` (and lawful `Eq` and identity `Borrow` on `K`), `entry`-based
`insert_if_absent` agrees identically with `contains_key` followed by `insert`. -/
theorem map_entry_insert_if_absent_eq_contains_insert
    {K V : Type _}
    (hHash : core.hash.Hash K) (hEq : core.cmp.Eq K)
    (hSH : storage.StableHash K) (hClone : core.clone.Clone K)
    (hBorrow : core.borrow.Borrow K K)
    (hE : KernelModel.EqSpec hEq)
    (hBorrowId : ∀ k, hBorrow.borrow k = Result.ok k)
    (m : storage.Map K V) (hflat : m.flat = none) (hundo : m.undo = none)
    (key : K) (value : V) :
    mapLocalEntryInsertIfAbsent hHash hEq m key value = (do
      let present ← storage.Map.contains_key hHash hEq hSH hHash hEq hSH hBorrow m key
      if present then Result.ok (false, m)
      else
        let m' ← storage.Map.insert hHash hEq hSH hClone m key value
        Result.ok (true, m')) := by
  classical
  have hS : ∀ es : List (K × V), KernelModel.FiniteMap.search hBorrow hEq key es =
      Result.ok (es.find? (fun p => p.1 = key)) :=
    fun es => KernelModel.search_spec hBorrow hEq id ⟨hBorrowId, hE⟩ key es
  have hI : ∀ es : List (K × V), KernelModel.FiniteMap.search ⟨fun k => Result.ok k⟩ hEq key es =
      Result.ok (es.find? (fun p => p.1 = key)) :=
    fun es => KernelModel.search_spec _ hEq id ⟨fun _ => rfl, hE⟩ key es
  obtain ⟨flat, ⟨⟨es, hu⟩, hb⟩, removed, len, undo⟩ := m
  simp only at hflat hundo
  subst hflat hundo
  cases hf : es.find? (fun p => decide (p.1 = key)) with
  | some p =>
    simp [mapLocalEntryInsertIfAbsent, std.collections.hash.map.HashMap.entry, hI, hf,
      storage.Map.contains_key, storage.Map.get, std.collections.hash.map.HashMap.get, hS,
      updateValue_found ⟨es, hu⟩ key hf]
  | none =>
    have hput : (({ entries := es, unique := hu } : KernelModel.FiniteMap K V).put key
        value).entries.length = es.length + 1 := by
      simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.length_cons]
      rw [List.filter_eq_self.mpr]
      intro q hq
      have := List.find?_eq_none.mp hf q hq
      simpa using this
    by_cases hlen : es.length < Usize.max
    · have h2 : (({ entries := es, unique := hu } : KernelModel.FiniteMap K V).put key
          value).entries.length ≤ Usize.max := by omega
      simp [mapLocalEntryInsertIfAbsent, std.collections.hash.map.HashMap.entry, hI, hf, hlen, h2,
        storage.Map.contains_key, storage.Map.get, std.collections.hash.map.HashMap.get, hS,
        storage.Map.insert, std.collections.hash.map.HashMap.insert, KernelModel.withContents,
        std.collections.hash.map.VacantEntry.insert]
    have h2 : ¬ (({ entries := es, unique := hu } : KernelModel.FiniteMap K V).put key
        value).entries.length ≤ Usize.max := by omega
    simp [mapLocalEntryInsertIfAbsent, std.collections.hash.map.HashMap.entry, hI, hf, hlen, h2,
      storage.Map.contains_key, storage.Map.get, std.collections.hash.map.HashMap.get, hS,
      storage.Map.insert, std.collections.hash.map.HashMap.insert, KernelModel.withContents,
      std.collections.hash.map.VacantEntry.insert]

/-- `[c34cd01426]` One-lemma branch-confluence transfer for `env.Environment.insert_arc`
(`env.rs:809`, 89 callers): both the `some` (`Map::insert_if_absent`) and `none` (`contains_key` +
`Arc::make_mut` + `insert`) branches of the matched `Arc::get_mut` on `self.decls` return the
exact same `(Result Unit Error × Environment)`. Once `gen-host-graph.py` emits `insertArcBody`
over `c34cd01426`, instantiate `insertArcBody` with the generated `BodyImplementation`. -/
theorem insert_arc_branch_confluent (harc : ArcGetMutIsModel)
    (ev : env.Environment) (d : alloc.sync.Arc env.Decl)
    (insertArcBody : BodyImplementation Generated.sourceCall (env.Environment.insert_arc ev d)) :
    HasTransfer insertArcBody.implementation.core (env.Environment.insert_arc ev d) := by
  sorry

/-- `[c34cd01426]` One-lemma branch-confluence transfer for `env.Environment.record_new_name`
(`env.rs:635`, verified preview signature:
`(self : env.Environment) (n : Std.U32) (key : env.NameKey) (display : alloc.sync.Arc Str) (track_all_displays : Bool) → Result (Std.U32 × env.Environment)`):
both the `some` (`Map::insert_if_absent`) and `none` (`contains_key` + `Arc::make_mut` + `insert`)
branches of the matched `Arc::get_mut` on `self.name_map` return the exact same
`(Std.U32 × Environment)`. -/
theorem record_new_name_branch_confluent (harc : ArcGetMutIsModel)
    (recordNewName : env.Environment → Std.U32 → env.NameKey → alloc.sync.Arc Str → Bool →
      Result (Std.U32 × env.Environment))
    (ev : env.Environment) (n : Std.U32) (key : env.NameKey)
    (display : alloc.sync.Arc Str) (trackAllDisplays : Bool)
    (recordNewNameBody : BodyImplementation Generated.sourceCall (recordNewName ev n key display trackAllDisplays)) :
    HasTransfer recordNewNameBody.implementation.core
      (recordNewName ev n key display trackAllDisplays) := by
  sorry

end Leap.Host.Transfer
