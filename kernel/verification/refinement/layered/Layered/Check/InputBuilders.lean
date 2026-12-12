import Layered.Check.InputNewWorld
import Layered.Check.InternName
import Layered.Check.EnvOps
import Layered.Check.Unwind
import Layered.Terms.Abstract
import LeapRefinement.Models.Host

/-! # Fresh inputs, arena builders and term storage -/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes termCell)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check

namespace Layered.Check

/-! ### 1. `parse.Input.new` Entry-Point Soundness -/

theorem levelArenaWF_of_cells_eq {a a' : verified_arena.Arena level_ast.Univ}
    (hlw : LevelArenaWF a) (hwf' : ArenaWF a')
    (hcells : ∀ k, arenaCell a' k = arenaCell a k) :
    LevelArenaWF a' :=
  { mem := hwf'
    earlier := fun i u hi => by
      rw [hcells] at hi
      exact hlw.earlier i u hi
    zeroAt0 := by rw [hcells]; exact hlw.zeroAt0 }

theorem envOK_change_ctx {t : term.Terms} {ev : env.Environment}
    {ctx ctx' : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hRN : ∀ text n, text ∈ reservedTexts → synthetic.resolve ev ctx' text = Result.ok (some n) →
      arenaCell ev.names n.val = some text) :
    EnvOK t ev ctx' rows :=
  { hE with reservedNamed := hRN }

theorem envOK_live_of_nameTablesOK {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (hnt : NameTablesOK ev) :
    EnvOK t ev synthetic.Context.LIVE rows :=
  envOK_change_ctx hE fun text n _ hr => by
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
    obtain ⟨o, ho, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    exact hnt.2.2.2.2.2.1 text n ho

theorem flushNameTablesOK_of_cells_eq {ev ev' : env.Environment}
    (hnt : FlushNameTablesOK ev)
    (hm : ev'.name_map = ev.name_map)
    (hwn' : ArenaWF ev'.names) (hwk' : ArenaWF ev'.name_keys)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hlk' : arenaLen ev'.name_keys = arenaLen ev.name_keys)
    (hcn' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hck' : ∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) :
    FlushNameTablesOK ev' := by
  sorry

theorem envOK_of_cells_eq {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hdecls : ev'.decls = ev.decls) (hnm : ev'.name_map = ev.name_map)
    (hcc : ev'.checking_cache = ev.checking_cache)
    (hwn' : ArenaWF ev'.names)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hcnE' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hcnT' : ∀ k, termCell t'.scope k = termCell t.scope k)
    (hllT' : arenaLen t'.u.levels = arenaLen t.u.levels) :
    EnvOK t' ev' ctx rows := by
  have hfnN : termCell t'.scope = termCell t.scope := funext hcnT'
  have hResEq : ∀ text, synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    intro text
    unfold synthetic.resolve env.Environment.impl.name_map
    rw [hnm]
  refine
    { table :=
        { map := fun n => by unfold Leap.EndStatement.lookupDeclInMap; rw [hdecls]; exact hE.table.map n
          names := hE.table.names
          dense := fun c ds hc => hE.table.dense c ds (hcc ▸ hc)
          metaAbsent := fun c ms hc => hE.table.metaAbsent c ms (hcc ▸ hc)
          metaClass := fun c ms hc => hE.table.metaClass c ms (hcc ▸ hc)
          metaNonrec := fun c ms hc => hE.table.metaNonrec c ms (hcc ▸ hc)
          metaPresent := fun c ms hc => hE.table.metaPresent c ms (hcc ▸ hc) }
      tyClosed := fun n d hd => by
        obtain ⟨raw, hr, hb⟩ := hE.tyClosed n d hd
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      valueClosed := fun n d val hints hd hk => by
        obtain ⟨raw, hr, hb⟩ := hE.valueClosed n d val hints hd hk
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr' => by
        obtain ⟨raw, hr, hb⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr'
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
        rw [hllT']; exact hE.resLevel n d np ni ctors rec refl nst all res idx hd hk
      ctorFields := hE.ctorFields
      reservedSafe := fun n d text hd hc ht => hE.reservedSafe n d text hd (by rw [← hcnE']; exact hc) ht
      reservedNamed := fun text n ht hr => by
        rw [hcnE']; exact hE.reservedNamed text n ht ((hResEq text).symm.trans hr)
      rowsNamed := fun n d hd => by rw [hln']; exact hE.rowsNamed n d hd
      namesWF := hwn'
      quotKind := hE.quotKind }

private theorem array_repeat_none_index {n idx : Usize} {res : Option U32}
    (h : Array.index_usize (Array.repeat n (none : Option U32)) idx = Result.ok res) :
    res = none := by
  have hget : (Array.repeat n (none : Option U32)).val[idx.val]? = some res := by
    unfold Array.index_usize at h
    split at h
    · simp at h
    · rename_i v hv
      cases Result.ok_injective h
      exact hv
  rw [Array.repeat_val, List.getElem?_replicate] at hget
  split at hget
  · exact (Option.some.inj hget).symm
  · cases hget

private theorem synthetic_resolve_repeat_none {ev : env.Environment} {ctx : synthetic.Context}
    (hlive : ctx.live = false) (hnames : ctx.names = Array.repeat spellingSlotCount none)
    {text : Str} {res : Option U32}
    (h : synthetic.resolve ev ctx text = Result.ok res) :
    res = none := by
  unfold synthetic.resolve at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  rw [hlive] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases o with
  | none =>
    unfold core.option.Option.and_then at h
    exact (Result.ok_injective h).symm
  | some idx =>
    unfold core.option.Option.and_then
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at h
    dsimp only at h
    rw [hnames] at h
    exact array_repeat_none_index h

private theorem synthetic_resolve_eq_context_new_call {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) spellingSlotCount} {k0 : nbe.Known} {text : Str} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

theorem knownOK_of_context_new {ev : env.Environment} {gen : U64}
    {names : Array (Option U32) spellingSlotCount} {c : synthetic.Context}
    (hc : synthetic.Context.new gen names = Result.ok c) :
    c.live = false ∧ c.generation = gen ∧ c.names = names ∧ KnownOK ev c c.known ∧
    synthetic.resolve ev c nbe.EAGER_REDUCE_NAME = Result.ok c.known.eager_reduce ∧
    synthetic.resolve ev c (toStr "And") = Result.ok c.known.and := by
  unfold synthetic.Context.new at hc
  obtain ⟨k0, hk0, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  unfold nbe.Known.resolved at hk0
  obtain ⟨o0, ho0, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o1, ho1, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o2, ho2, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o3, ho3, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o4, ho4, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o5, ho5, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o6, ho6, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o7, ho7, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o8, ho8, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o9, ho9, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o10, ho10, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o11, ho11, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o12, ho12, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o13, ho13, hk0⟩ := bind_eq_ok hk0
  cases Result.ok_injective hk0
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro slot text hmem
    simp only [knownSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [synthetic_resolve_eq_context_new_call]; exact ho0
    · rw [synthetic_resolve_eq_context_new_call]; exact ho1
    · rw [synthetic_resolve_eq_context_new_call]; exact ho2
    · rw [synthetic_resolve_eq_context_new_call]; exact ho3
    · rw [synthetic_resolve_eq_context_new_call]; exact ho4
    · rw [synthetic_resolve_eq_context_new_call]; exact ho5
    · rw [synthetic_resolve_eq_context_new_call]; exact ho6
    · rw [synthetic_resolve_eq_context_new_call]; exact ho7
    · rw [synthetic_resolve_eq_context_new_call]; exact ho8
    · rw [synthetic_resolve_eq_context_new_call]; exact ho9
    · rw [synthetic_resolve_eq_context_new_call]; exact ho10
    · rw [synthetic_resolve_eq_context_new_call]; exact ho11
  · rw [synthetic_resolve_eq_context_new_call]; exact ho12
  · rw [synthetic_resolve_eq_context_new_call]; exact ho13

private theorem cache_default_empty {c : verified_cache.Cache}
    (h : verified_cache.Cache.Insts.CoreDefaultDefault.default = Result.ok c) :
    c.data.contents.entries = [] := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  rfl

theorem cache_release_empty {c c' : verified_cache.Cache}
    (h : verified_cache.Cache.release c = Result.ok c') :
    c'.data.contents.entries = [] := by
  unfold verified_cache.Cache.release at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMap.clear at hcl
    cases Result.ok_injective hcl
    rfl
  · obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl

theorem cache_has_of_empty {c : verified_cache.Cache} (he : c.data.contents.entries = [])
    {a b d r : U32} (hc : CacheHas c a b d r) : False := by
  obtain ⟨k, _, hl⟩ := hc
  simp [KernelModel.FiniteMap.lookup, he] at hl

/-- The default term storage is empty: no cells, no free tail, empty caches and values, and well-formed (empty)
arenas. Route: unfold `scope_backend.Storage.Insts.CoreDefaultDefault.default` and peel the binds;
`arena_default_wf_empty` for the seven arenas, `cache_default_empty` for the four caches. -/
theorem storage_default_empty {s : scope_backend.Storage}
    (h : scope_backend.Storage.Insts.CoreDefaultDefault.default = Result.ok s) :
    (∀ k, termCell s k = none) ∧ termLen s = 0 ∧ s.free_tail.val = [] ∧ s.values.val = [] ∧
      s.free_names.data.contents.entries = [] ∧ s.subst_cache.data.contents.entries = [] ∧
      s.abstract_cache.data.contents.entries = [] ∧ s.block_cache.data.contents.entries = [] ∧
      arenaLen s.free_bounds = 0 ∧ s.base_len = 0#usize ∧ TermStoreWF s := by
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  obtain ⟨a3, ha3, h⟩ := bind_eq_ok h
  obtain ⟨a4, ha4, h⟩ := bind_eq_ok h
  obtain ⟨a5, ha5, h⟩ := bind_eq_ok h
  obtain ⟨a6, ha6, h⟩ := bind_eq_ok h
  obtain ⟨th, -, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
  obtain ⟨c3, hc3, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hwa, hla, hca⟩ := arena_default_wf_empty ha
  obtain ⟨hw1, hl1, hc1'⟩ := arena_default_wf_empty ha1
  obtain ⟨hw2, hl2, hc2'⟩ := arena_default_wf_empty ha2
  obtain ⟨hw3, hl3, hc3'⟩ := arena_default_wf_empty ha3
  obtain ⟨hw4, hl4, hc4'⟩ := arena_default_wf_empty ha4
  obtain ⟨hw5, hl5, hc5'⟩ := arena_default_wf_empty ha5
  obtain ⟨hw6, hl6, hc6'⟩ := arena_default_wf_empty ha6
  refine ⟨fun k => termCell_none_of_ge hwa (by rw [termLen, hla]; exact Nat.zero_le _),
    by rw [termLen, hla], rfl, rfl, cache_default_empty hc, cache_default_empty hc1,
    cache_default_empty hc2, cache_default_empty hc3, hl6, rfl, ?_⟩
  exact ⟨hwa, hw1, hw2, hw3, hw4, hw5, hw6,
    by rw [hla]; exact Nat.zero_le _, by rw [hl1, hla], by rw [hl4, hla], by rw [hl5, hla],
    by rw [hl2]; decide, by rw [hl3]; decide⟩

/-- The default term storage satisfies `StoreOK` over any well-formed level arena. Route, field by field, from
`storage_default_empty`'s facts:
- `terms.levelsWF`: `hL`; `terms.store`: its `TermStoreWF`;
- `terms.decodes`: vacuous, `e.val < termLen s = 0`;
- `terms.cells`: no packed cell (`termLen s = arenaLen s.packed = 0`, cells past the length are absent by
  `TermStoreWF`'s `packed.past`);
- `terms.levelsIn`: vacuous, every `termCell s e` is `none`;
- `terms.tailBase`: vacuous, `s.free_tail.val = []`;
- `terms.freeBounds` (`FreeBoundsOK`): `sorted`, `inStore`, `belowTail` are vacuous because `free_bounds` has no cell
  (`arenaLen s.free_bounds = 0` and `TermStoreWF`'s `free_bounds.past`); `tailEnd`, `tailSat` and the remaining tail
  clauses are vacuous because `s.free_tail.val = []`;
- `freeNames`: `sound` by `cache_has_of_empty`, `complete` vacuous (no cells); `abstracts`, `substs`, `blocks`:
  `cache_has_of_empty` with the empty caches;
- `values` (`ValuesOK`): vacuous, `s.values.val = []`. -/
theorem storeOK_of_storage_default {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hL : ArenaWF L) (h : scope_backend.Storage.Insts.CoreDefaultDefault.default = Result.ok s) :
    StoreOK L s := by
  obtain ⟨hcell, hlen, hft, hval, he1, he2, he3, he4, hlfb, hbl, hwf⟩ := storage_default_empty h
  have hlen0 : arenaLen s.packed = 0 := by simpa [termLen] using hlen
  have hpacked : ∀ k, arenaCell s.packed k = none :=
    fun k => hwf.packed.past k (by rw [hlen0]; exact Nat.zero_le _)
  have hfree : ∀ k, arenaCell s.free_bounds k = none :=
    fun k => hwf.free_bounds.past k (by rw [hlfb]; exact Nat.zero_le _)
  have hftv : s.free_tail.val = [] := hft
  refine ⟨⟨hL, hwf, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hlen] at he
    exact absurd he (by omega)
  · intro e p raw hp _
    rw [hpacked e.val] at hp
    cases hp
  · intro e n hn
    rw [hcell e] at hn
    cases hn
  · intro h
    exact (h hftv).elim
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j a b _ h1 _
      rw [hfree i] at h1
      cases h1
    · intro i a h1
      rw [hfree i] at h1
      cases h1
    · intro h
      exact (h hftv).elim
    · intro h
      exact (h hftv).elim
    · intro h
      exact (h hftv).elim
    · simp [hlen, hbl]
    · intro h
      exact (h hftv).elim
  · intro v idx hh
    exact (cache_has_of_empty he1 hh).elim
  · intro e v hh
    rw [hcell e.val] at hh
    cases hh
  · intro e t d r hh
    exact (cache_has_of_empty he3 hh).elim
  · intro e v d r hh
    exact (cache_has_of_empty he2 hh).elim
  · intro e d r hh
    exact (cache_has_of_empty he4 hh).elim
  · intro h hh
    rw [hval] at hh
    cases hh

/-- Fresh terms instantiate nothing. Route: unfold `term.Terms.new` at `ht` and take it apart with `peel` (from
`Layered.Check.Unwind`) before any `cases Result.ok_injective ht`, which would leave the components opaque. The hash map
default is two binds (the map and its `FxBuildHasher` default): `peel` each. Then unfold `InstOK` with `vals := []`:
`instance_levels` needs `v1.val = []` from the `Vec.new` step first (then `List.Forall₂.nil`); `CacheInst` holds over
the empty `instantiated` map, read through `KernelModel.FiniteMap.lookup` in `simp`. -/
theorem instOK_terms_new {t : term.Terms} (ht : term.Terms.new = Result.ok t) : InstOK t := by
  unfold term.Terms.new at ht
  unfold term.Terms.Insts.CoreDefaultDefault.default at ht
  peel ht as ⟨s, hs⟩
  peel ht as ⟨u, hu⟩
  peel ht as ⟨hm, hhm⟩
  peel ht as ⟨v, hv⟩
  peel ht as ⟨v1, hv1⟩
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv1
  try peel hv1 as ⟨w0, hw0⟩
  cases Result.ok_injective hv1
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  try peel hhm as ⟨h1, hh1⟩
  try peel hhm as ⟨h2, hh2⟩
  cases Result.ok_injective hhm
  cases Result.ok_injective ht
  unfold InstOK
  refine ⟨[], ?_, ?_⟩
  · exact List.Forall₂.nil
  · intro e r hl
    simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

/-- Fresh terms: a well-formed empty store over the initial level arena. Route: unfold `term.Terms.new` at `ht` and
`peel` it into `hu : term.Universes.Insts.CoreDefaultDefault.default = ok u` and
`hs : scope_backend.Storage.Insts.CoreDefaultDefault.default = ok s` with `t.u = u`, `t.scope = s`. Then the conjuncts
are, in order: `storeOK_of_storage_default (universes_default_wf hu).mem hs`; `universes_default_wf hu`
(`Nbe/Physical/InitEngine`); `instOK_terms_new ht`; the `termCell` conjunct of `storage_default_empty hs`;
`universes_default_cells hu` (`Check/InputNewWorld`). -/
theorem terms_new_invariants {t : term.Terms}
    (ht : term.Terms.new = Result.ok t) :
    StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
    (∀ k, termCell t.scope k = none) ∧
    (∀ k, arenaCell t.u.levels k = inputNewSrcLevels k) := by
  have hinst := instOK_terms_new ht
  unfold term.Terms.new at ht
  unfold term.Terms.Insts.CoreDefaultDefault.default at ht
  peel ht as ⟨s, hs⟩
  peel ht as ⟨u, hu⟩
  peel ht as ⟨hm, hhm⟩
  peel ht as ⟨v, hv⟩
  peel ht as ⟨v1, hv1⟩
  cases Result.ok_injective ht
  exact ⟨storeOK_of_storage_default (universes_default_wf hu).mem hs,
    universes_default_wf hu, hinst, (storage_default_empty hs).1,
    universes_default_cells hu⟩

private theorem storage_map_default_empty {K V : Type}
    {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) :
    m.flat = none ∧ m.«local».contents.entries = [] ∧ m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨rfl, rfl, rfl⟩

/-- `Environment::new` builds consistent name tables whose map resolves only the root's empty text. -/
private theorem map_default_get {K Q V : Type} [DecidableEq Q] {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {H1 : core.hash.Hash Q} {E1 : core.cmp.Eq Q} {S1 : storage.StableHash Q}
    {B : core.borrow.Borrow K Q} {f : K → Q} {P : storage.PageRecord (K × V)}
    (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1) {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) (q : Q) :
    storage.Map.get H E S H1 E1 S1 B P m q = Result.ok none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  unfold storage.Map.get
  rw [hashmap_get _ _ _ hB _ hE1]
  simp [KernelModel.FiniteMap.empty, core.option.Option.is_none]

theorem env_new_tables {e : env.Environment} (he : env.Environment.new = Result.ok e) :
    NameTablesOK e ∧ (∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32) := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨m, hm, he⟩ := bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hmut, he⟩ := bind_eq_ok he
  obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
  have hev := Result.ok_injective he
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨nms, hnms, he0⟩ := bind_eq_ok he0
  obtain ⟨nmap, hnmap, he0⟩ := bind_eq_ok he0
  obtain ⟨nks, hnks, he0⟩ := bind_eq_ok he0
  obtain ⟨nint, hnint, he0⟩ := bind_eq_ok he0
  iterate 5 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  have he0' := Result.ok_injective he0
  have hE0names : e0.names = nms := by rw [← he0']
  have hE0keys : e0.name_keys = nks := by rw [← he0']
  have hE0int : e0.name_intern = nint := by rw [← he0']
  have hE0map : e0.name_map = nmap := by rw [← he0']
  rw [hE0names] at ha1
  rw [hE0keys] at ha2
  rw [hE0int] at hm
  unfold alloc.sync.Arc.default at hnmap
  unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmut
  obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
  simp only [bind_ok] at hmut
  obtain ⟨hm1, hback⟩ := Prod.mk.inj (Result.ok_injective hmut)
  have hEmap : e.name_map = m2 := by rw [← hev, ← hback]
  have hEint : e.name_intern = m := by rw [← hev, ← hback]
  have hEnames : e.names = a1 := by rw [← hev, ← hback]
  have hEkeys : e.name_keys = a2 := by rw [← hev, ← hback]
  have hm1' : m1 = nmap := by rw [← hm1]; exact hE0map
  rw [hm1'] at hm2
  obtain ⟨wN, lN, cN⟩ := arena_default_wf_empty hnms
  obtain ⟨wK, lK, cK⟩ := arena_default_wf_empty hnks
  obtain ⟨wN', -, lN', cN0, -⟩ := arena_push_wf wN (by rw [lN]; scalar_tac) ha1
  obtain ⟨wK', -, lK', cK0, oK⟩ := arena_push_wf wK (by rw [lK]; scalar_tac) ha2
  rw [lN] at lN' cN0
  rw [lK] at lK' cK0
  have hcK : ∀ i k, arenaCell a2 i = some k → i = 0 ∧ k = .Root := by
    intro i k hk
    by_cases hi : i = 0
    · subst hi; rw [cK0] at hk; cases hk; exact ⟨rfl, rfl⟩
    · rw [oK i (by rw [lK]; exact hi), cK] at hk; cases hk
  have hint : ∀ k, internGet e k = if k = .Root then Result.ok (some 0#u32) else Result.ok none := by
    intro k
    unfold internGet
    rw [hEint, map_get_insert _ _ _ _ _ _ _ env.NameKey.Insts.CoreCloneClone lawfulEq_nameKey (f := id)
      (fun _ => rfl) lawfulEq_nameKey hm k]
    by_cases hk : k = .Root
    · rw [if_pos hk, if_pos (show k = id env.NameKey.Root from hk)]
    · rw [if_neg hk, if_neg (show ¬ k = id env.NameKey.Root from hk)]
      refine map_default_get (f := id) ?_ lawfulEq_nameKey hnint k
      intro _
      rfl
  have hget : ∀ q, nameGet e q = if q = toStr "" then Result.ok (some 0#u32) else Result.ok none := by
    intro q
    unfold nameGet
    rw [hEmap]
    simp only [alloc.sync.Arc.deref]
    rw [map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := id) (fun _ => rfl)
      lawfulEq_str hm2 q]
    by_cases hq : q = toStr ""
    · rw [if_pos hq, if_pos (show q = id (toStr "") from hq)]
    · rw [if_neg hq, if_neg (show ¬ q = id (toStr "") from hq)]
      refine map_default_get (f := id) ?_ lawfulEq_str hnmap q
      intro _
      rfl
  have hnameGet : ∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32 := by
    intro q n hq
    rw [hget] at hq
    split at hq
    · exact ⟨by assumption, (Option.some.inj (Result.ok_injective hq)).symm⟩
    · cases Result.ok_injective hq
  refine ⟨⟨by rw [hEnames]; exact wN', by rw [hEkeys]; exact wK', by rw [hEnames, hEkeys, lN', lK'],
    by rw [hEkeys]; exact cK0, by rw [hEnames]; exact cN0, fun q n hq => ?_, fun k n hk => ?_,
    fun i k hk => ?_, fun i k hi hk => ?_⟩, hnameGet⟩
  · obtain ⟨rfl, rfl⟩ := hnameGet q n hq
    rw [hEnames]
    exact cN0
  · rw [hint] at hk
    split at hk
    · rename_i hr
      subst hr
      cases Result.ok_injective hk
      rw [hEkeys]
      exact cK0
    · cases Result.ok_injective hk
  · rw [hEkeys] at hk
    obtain ⟨rfl, rfl⟩ := hcK i k hk
    exact ⟨0#u32, rfl, hint .Root⟩
  · rw [hEkeys] at hk
    obtain ⟨rfl, -⟩ := hcK i k hk
    omega

theorem env_new_invariants {e : env.Environment} {t : term.Terms}
    (he : env.Environment.new = Result.ok e) :
    EnvOK t e synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK e ∧
    (∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32) := by
  obtain ⟨hnt, hget⟩ := env_new_tables he
  refine ⟨?_, hnt, hget⟩
  sorry

/-- **§1 Headline Theorem (`parse.Input.new` Entry-Point Soundness):**
`parse.Input.new threads = Result.ok inp` produces a drained `parse.Input` with full physical
invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK` at BOTH `inp.context` and
`synthetic.Context.LIVE`, `KnownOK` at `inp.context`, `NameTablesOK`, `StoreInv`) and
couples directly to `initLogicalWorld` at `inp.context` with `WorldAgreesC` and
`ForallEnv (StepOK Entry.SetSupported)`. -/
theorem input_new_entry_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.jobs.val = [] ∧
    inp.stores.val = [] ∧
    inp.transaction_failed = false ∧
    inp.transaction = none ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.context.live = false ∧
    inp.generations = 1#u64 ∧
    inp.context.generation = 1#u64 ∧
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    EnvOK inp.t inp.env inp.context (fun _ => none) ∧
    EnvOK inp.t inp.env synthetic.Context.LIVE (fun _ => none) ∧
    KnownOK inp.env inp.context inp.context.known ∧
    NameTablesOK inp.env ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) ∧
    (initLogicalWorld inputNewSrcLevels).nodes = termCell inp.t.scope ∧
    (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell inp.t.u.levels ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.refl : (initLogicalWorld inputNewSrcLevels).E.as ⟶
        (initLogicalWorld inputNewSrcLevels).E.as) := by
  sorry

/-! ### 2. Term / Level / Name Builder Entry Points (`str_name`, `num_name`, `level`, `node`) -/

private theorem storeInv_of_same_rows {W : World} {G : Ghost} {s : nbe.Store}
    {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows) :
    StoreInv W G s ev' := by
  sorry

/-- `parse.Input.str_name` frames all non-environment fields, keeps `DeclsKept`, preserves
`NameTablesOK`, `EnvOK`, `StoreInv`, and extends `env.names`. -/
theorem input_str_name_sound {inp inp' : parse.Input} {pre n : U32} {part : Str}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  sorry

/-- `parse.Input.num_name` frames all non-environment fields, keeps `DeclsKept`, preserves
`NameTablesOK`, `EnvOK`, `StoreInv`, and extends `env.names`. -/
theorem input_num_name_sound {inp inp' : parse.Input} {pre n : U32}
    {part : num_bigint.biguint.BigUint} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  sorry

/-- `parse.Input.level` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.u.levels`, and installs `lv` at `idx`. -/
theorem input_level_sound {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with u := inp'.t.u } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
    arenaCell inp'.t.u.levels idx.val = some lv ∧
    EnvOK inp'.t inp'.env ctx rows := by
  sorry

/-- `parse.Input.node` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.scope` and `t.scope.meta`, and denotes `raw` at `idx`. -/
theorem input_node_sound {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    {raw : RawTerm} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (hraw : RawOfNode (termCell inp.t.scope) nd raw)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with scope := inp'.t.scope } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    TermArenasExtend inp.t.scope inp'.t.scope ∧
    RawTermDenotes (termCell inp'.t.scope) idx raw ∧
    EnvOK inp'.t inp'.env ctx rows := by
  sorry

/-! ### 3. Arena Freeze / Fork / Rewind, Snapshot Framing, and `submit_jobs` / `submit` / `flush` -/

/-- `verified_arena.Arena.freeze` preserves `ArenaWF`, `arenaLen`, and every `arenaCell`,
and leaves `tail.val = []` (delegates directly to `Leap.Refinement.Terms.arena_freeze_spec` under
the standard `Arc.get_mut` contract). -/
theorem arena_freeze_ok {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaLen a' = arenaLen a ∧
    (∀ k, arenaCell a' k = arenaCell a k) ∧ a'.tail.val = [] := by
  sorry

/-- `verified_arena.Arena.fork_leased` preserves `InMemoryArenaWF`, `arenaLen`, and every
`arenaCell` identically on BOTH the forked child and the updated parent, with `child.private = true`,
`child.tail.val = []`, and `child.base = a.base`. -/
theorem arena_fork_leased_ok {α : Type} [Leap.EndStatement.ArenaRecord α] {a child parent' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.fork_leased a = Result.ok ((child, lease), parent')) :
    InMemoryArenaWF child ∧ InMemoryArenaWF parent' ∧
    arenaLen child = arenaLen a ∧ arenaLen parent' = arenaLen a ∧
    (∀ k, arenaCell child k = arenaCell a k) ∧
    (∀ k, arenaCell parent' k = arenaCell a k) ∧
    child.private = true ∧ child.tail.val = [] ∧ child.base = a.base ∧
    parent'.base = a.base ∧ parent'.tail = a.tail := by
  unfold verified_arena.Arena.fork_leased at h
  obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hbEmp
  cases Result.ok_injective hbEmp
  obtain ⟨uM1, hM1, h⟩ := bind_eq_ok h
  cases uM1
  have hTailNil : a.tail.val = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using massert_ok hM1)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨le', _, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  have hlenC : arenaLen { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize } = arenaLen a := by
    simp [arenaLen, hTailNil, alloc.vec.Vec.new]
  have hwfC : InMemoryArenaWF { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize } :=
    ⟨hwf.unpacked, hwf.baseLen, by rw [hlenC]; exact hwf.bounded⟩
  have hwfP : InMemoryArenaWF { a with leases := le' } :=
    ⟨hwf.unpacked, hwf.baseLen, hwf.bounded⟩
  refine ⟨hwfC, hwfP, hlenC, rfl, ?_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro k
    rw [arenaCell_eq_append hwfC, arenaCell_eq_append hwf]
    simp [hTailNil, alloc.vec.Vec.new]

/-- `verified_arena.Arena.retire` preserves `base`, `tail`, `InMemoryArenaWF`, `arenaLen`, and
every `arenaCell`. -/
theorem arena_retire_ok {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (h : verified_arena.Arena.retire a lease = Result.ok a') :
    a'.base = a.base ∧ a'.tail = a.tail ∧
    arenaLen a' = arenaLen a ∧ (∀ k, arenaCell a' k = arenaCell a k) := by
  unfold verified_arena.Arena.retire at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- `term.Terms.retire` preserves `StoreOK`, `LevelArenaWF`, `InstOK`, `arenaLen`, and every
`arenaCell` of `nodes`, `meta`, and `levels` (only decrementing lease counters). -/
theorem terms_retire_ok {t t' : term.Terms} {lease : term.TermsLease}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.retire t lease = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    termLen t'.scope = termLen t.scope ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    (∀ k, termCell t'.scope k = termCell t.scope k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) := by
  sorry

/-- Truncating a private arena (`a.private = true`) back to `n = base.len` resets `tail` to `[]`
while keeping `base` and `private = true` unchanged. -/
theorem arena_truncate_private_at_base {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    (hpriv : a.private = true) (hn : n.val = (alloc.sync.Arc.deref a.base).len.val)
    (h : verified_arena.Arena.truncate a n = Result.ok (true, a')) :
    a'.base = a.base ∧ a'.tail.val = [] ∧ a'.private = true := by
  unfold verified_arena.Arena.truncate at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold storage.Base.impl.len at hi
  cases Result.ok_injective hi
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold storage.Base.impl.len at hi1
    cases Result.ok_injective hi1
    have hi2Zero : (n.wrapping_sub a.base.len).val = 0 := by
      change n.val = a.base.len.val at hn
      exact (Leap.Refinement.Models.uscalar_wrapping_sub_val n a.base.len hn.ge).trans (by omega)
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    unfold alloc.vec.Vec.truncate at hv
    cases Result.ok_injective hv
    refine ⟨rfl, ?_, hpriv⟩
    simp only [alloc.vec.Vec.from_val, hi2Zero, List.take_zero]
  · rename_i hlt
    simp only [alloc.sync.Arc.deref] at hn
    exact (hlt (by simp only [GE.ge, UScalar.le_equiv]; omega)).elim

/-- Draining a private arena (`a.private = true`) from `n = base.len` resets `tail` to `[]`
while keeping `base` and `private = true` unchanged. -/
theorem arena_drain_from_private_at_base {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α}
    (hpriv : a.private = true) (hn : n.val = (alloc.sync.Arc.deref a.base).len.val)
    (h : verified_arena.Arena.drain_from a n = Result.ok (some rem, a')) :
    a'.base = a.base ∧ a'.tail.val = [] ∧ a'.private = true := by
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold storage.Base.impl.len at hi
  cases Result.ok_injective hi
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold storage.Base.impl.len at hi1
    cases Result.ok_injective hi1
    have hi2Zero : (n.wrapping_sub a.base.len).val = 0 := by
      change n.val = a.base.len.val at hn
      exact (Leap.Refinement.Models.uscalar_wrapping_sub_val n a.base.len hn.ge).trans (by omega)
    obtain ⟨⟨v, v1⟩, hsp, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    unfold alloc.vec.Vec.split_off at hsp
    split at hsp
    · have hinj2 := Result.ok_injective hsp
      simp only [Prod.mk.injEq] at hinj2
      obtain ⟨_, rfl⟩ := hinj2
      refine ⟨rfl, ?_, hpriv⟩
      simp only [alloc.vec.Vec.from_val, hi2Zero, List.take_zero]
    · simp at hsp
  · rename_i hlt
    simp only [alloc.sync.Arc.deref] at hn
    exact (hlt (by simp only [GE.ge, UScalar.le_equiv]; omega)).elim

private theorem cache_fork_lookup {c c' : verified_cache.Cache}
    (h : verified_cache.Cache.fork c = Result.ok c') :
    ∀ k, c'.data.contents.lookup k = c.data.contents.lookup k := by
  unfold verified_cache.Cache.fork at h
  obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨m', hm', _, hlu⟩ := hashMap_clone_spec
    core.clone.CloneU128 core.clone.CloneU32
    rustc_hash.FxBuildHasher.Insts.CoreCloneClone
    core.clone.CloneGlobal
    (fun _ => rfl) (fun _ => rfl) c.data
  rw [hcl] at hm'
  cases Result.ok_injective hm'
  exact hlu

private theorem cache_has_congr_lookup {c c' : verified_cache.Cache}
    (hlu : ∀ k, c'.data.contents.lookup k = c.data.contents.lookup k)
    {a b d r : U32} : CacheHas c' a b d r ↔ CacheHas c a b d r := by
  constructor
  · rintro ⟨k, hk, hl⟩; exact ⟨k, hk, by rw [← hlu k]; exact hl⟩
  · rintro ⟨k, hk, hl⟩; exact ⟨k, hk, by rw [hlu k]; exact hl⟩

/-- `term.Terms.freeze` preserves `StoreOK`, `LevelArenaWF`, `InstOK`, every node/meta/level cell,
and leaves `nodes`/`meta`/`levels` with empty `tail`. -/
theorem terms_freeze_ok {t t' : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.freeze t = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    (∀ k, termCell t'.scope k = termCell t.scope k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
    termLen t'.scope = termLen t.scope ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    t'.scope.packed.tail.val = [] ∧ t'.scope.extra.tail.val = [] ∧ t'.u.levels.tail.val = [] := by
  sorry

/-- `term.Terms.fork_leased` produces a private worker `Terms` with identical `nodes`/`meta`/`levels`
arenas, empty `tail`s, `StoreOK`, `LevelArenaWF`, and `InstOK`, while leaving the parent's
`StoreOK`, `LevelArenaWF`, `InstOK`, and every cell unchanged. -/
theorem terms_fork_leased_ok {t child parent' : term.Terms} {lease : term.TermsLease}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    StoreOK child.u.levels child.scope ∧ LevelArenaWF child.u.levels ∧ InstOK child ∧
    StoreOK parent'.u.levels parent'.scope ∧ LevelArenaWF parent'.u.levels ∧ InstOK parent' ∧
    (∀ k, termCell child.scope k = termCell t.scope k) ∧
    (∀ k, arenaCell child.u.levels k = arenaCell t.u.levels k) ∧
    (∀ k, termCell parent'.scope k = termCell t.scope k) ∧
    (∀ k, arenaCell parent'.u.levels k = arenaCell t.u.levels k) ∧
    child.scope.packed.private = true ∧ child.scope.extra.private = true ∧ child.u.levels.private = true ∧
    child.scope.packed.tail.val = [] ∧ child.scope.extra.tail.val = [] ∧ child.u.levels.tail.val = [] ∧
    termLen child.scope = termLen t.scope ∧
    arenaLen child.u.levels = arenaLen t.u.levels ∧
    child.scope.packed.base = t.scope.packed.base ∧ child.scope.extra.base = t.scope.extra.base ∧
    child.u.levels.base = t.u.levels.base ∧
    parent'.scope.packed.base = t.scope.packed.base ∧ parent'.scope.extra.base = t.scope.extra.base ∧
    parent'.u.levels.base = t.u.levels.base := by
  sorry

end Layered.Check
