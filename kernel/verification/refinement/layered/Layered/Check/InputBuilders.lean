import Layered.Check.InputNewWorld
import Layered.Check.InternName
import Layered.Check.EnvOps
import Layered.Terms.Abstract
import LeapRefinement.Models.Host

/-! # Fresh inputs, arena builders and term storage -/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check

namespace Layered.Check

/-! ### 1. `parse.Input.new` Entry-Point Soundness -/

theorem levelArenaWF_of_cells_eq {a a' : verified_arena.Arena level_ast.Univ}
    (hlw : LevelArenaWF a) (hwf' : InMemoryArenaWF a')
    (hcells : ∀ k, arenaCell a' k = arenaCell a k) :
    LevelArenaWF a' :=
  { mem := hwf'
    earlier := fun i u hi => by
      rw [hcells] at hi
      exact hlw.earlier i u hi
    zeroAt0 := by rw [hcells]; exact hlw.zeroAt0 }

theorem arenasOK_of_cells_eq
    {L L' : verified_arena.Arena level_ast.Univ}
    {nodes nodes' : verified_arena.Arena expr_ast.Node}
    {metas metas' : verified_arena.Arena scope_backend.Meta}
    (h : ArenasOK L nodes metas)
    (hwl' : InMemoryArenaWF L') (hwn' : InMemoryArenaWF nodes') (hwm' : InMemoryArenaWF metas')
    (hll' : arenaLen L' = arenaLen L) (hln' : arenaLen nodes' = arenaLen nodes)
    (hlm' : arenaLen metas' = arenaLen metas)
    (hcl' : ∀ k, arenaCell L' k = arenaCell L k)
    (hcn' : ∀ k, arenaCell nodes' k = arenaCell nodes k)
    (hcm' : ∀ k, arenaCell metas' k = arenaCell metas k) :
    ArenasOK L' nodes' metas' := by
  have hfnN : arenaCell nodes' = arenaCell nodes := funext hcn'
  have hfnL : arenaCell L' = arenaCell L := funext hcl'
  refine
    { levelsWF := hwl'
      nodesWF := hwn'
      metasWF := hwm'
      len := by rw [hlm', hln']; exact h.len
      nodesBound := hln'.symm ▸ h.nodesBound
      decodes := fun e he => by rw [hfnN]; exact h.decodes e (hln' ▸ he)
      exact := fun e m raw hm hr => by
        rw [hcm'] at hm; rw [hfnN] at hr; exact h.exact e m raw hm hr
      poly := fun e m raw hm hr hp => by
        rw [hcm'] at hm; rw [hfnN] at hr; rw [hfnL]; exact h.poly e m raw hm hr hp
      levelsIn := fun e nd hn => by
        rw [hcn'] at hn; rw [hll']; exact h.levelsIn e nd hn }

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

private theorem nameTablesOK_of_cells_eq {ev ev' : env.Environment}
    (hnt : NameTablesOK ev)
    (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hwn' : InMemoryArenaWF ev'.names) (hwk' : InMemoryArenaWF ev'.name_keys)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hlk' : arenaLen ev'.name_keys = arenaLen ev.name_keys)
    (hcn' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hck' : ∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) :
    NameTablesOK ev' := by
  obtain ⟨hwn, hwk, hlen, hroot, hempty, hng, hig, hkey, hdisp⟩ := hnt
  have hNG : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  have hIG : ∀ k, internGet ev' k = internGet ev k := fun k => by unfold internGet; rw [hi]
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev'.names i = Result.ok (arenaCell ev'.names i.val) := by
      rw [arena_try_get_eq_append i hwn', arenaCell_eq_append hwn']
    have h2 : verified_arena.Arena.try_get ev.names i = Result.ok (arenaCell ev.names i.val) := by
      rw [arena_try_get_eq_append i hwn, arenaCell_eq_append hwn]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcn']
  have hJD : ∀ pre a, joinDisplay ev' pre a = joinDisplay ev pre a := by
    intro pre a
    unfold joinDisplay
    by_cases hp : pre = 0#u32
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hcast : ∀ i1 : Usize,
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i1 =
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i1 := hIdxN
      congr 1; funext i1; rw [hcast i1]
  have hKD : ∀ k, keyDisplay ev' k = keyDisplay ev k := by
    intro k; cases k <;> simp only [keyDisplay, hJD]
  refine ⟨hwn', hwk', by rw [hln', hlk']; exact hlen,
    by rw [hck']; exact hroot, by rw [hcn']; exact hempty,
    fun q n hq => by rw [hcn']; exact hng q n (hNG q ▸ hq),
    fun k n hk => by rw [hck']; exact hig k n (hIG k ▸ hk),
    fun i k hc => by rw [hck'] at hc; obtain ⟨n, hn, h0⟩ := hkey i k hc; exact ⟨n, hn, (hIG k).trans h0⟩,
    fun i k hpos hc => by
      rw [hck'] at hc
      obtain ⟨d, hd, h0⟩ := hdisp i k hpos hc
      exact ⟨d, (hKD k).trans hd, by rw [hcn']; exact h0⟩⟩

theorem flushNameTablesOK_of_cells_eq {ev ev' : env.Environment}
    (hnt : FlushNameTablesOK ev)
    (hm : ev'.name_map = ev.name_map)
    (hwn' : InMemoryArenaWF ev'.names) (hwk' : InMemoryArenaWF ev'.name_keys)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hlk' : arenaLen ev'.name_keys = arenaLen ev.name_keys)
    (hcn' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hck' : ∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) :
    FlushNameTablesOK ev' := by
  obtain ⟨hwn, hwk, hlen, hroot, hempty, hng, hdisp⟩ := hnt
  have hNG : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev'.names i = Result.ok (arenaCell ev'.names i.val) := by
      rw [arena_try_get_eq_append i hwn', arenaCell_eq_append hwn']
    have h2 : verified_arena.Arena.try_get ev.names i = Result.ok (arenaCell ev.names i.val) := by
      rw [arena_try_get_eq_append i hwn, arenaCell_eq_append hwn]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcn']
  have hJD : ∀ pre a, joinDisplay ev' pre a = joinDisplay ev pre a := by
    intro pre a
    unfold joinDisplay
    by_cases hp : pre = 0#u32
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hcast : ∀ i1 : Usize,
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i1 =
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i1 := hIdxN
      congr 1; funext i1; rw [hcast i1]
  have hKD : ∀ k, keyDisplay ev' k = keyDisplay ev k := by
    intro k; cases k <;> simp only [keyDisplay, hJD]
  refine ⟨hwn', hwk', by rw [hln', hlk']; exact hlen,
    by rw [hck']; exact hroot, by rw [hcn']; exact hempty,
    fun q n hq => by rw [hcn']; exact hng q n (hNG q ▸ hq),
    fun i k hpos hc => by
      rw [hck'] at hc
      obtain ⟨d, hd, h0⟩ := hdisp i k hpos hc
      exact ⟨d, (hKD k).trans hd, by rw [hcn']; exact h0⟩⟩

theorem envOK_of_cells_eq {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hdecls : ev'.decls = ev.decls) (hnm : ev'.name_map = ev.name_map)
    (hcc : ev'.checking_cache = ev.checking_cache)
    (hwn' : InMemoryArenaWF ev'.names)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hcnE' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hcnT' : ∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k)
    (hllT' : arenaLen t'.u.levels = arenaLen t.u.levels) :
    EnvOK t' ev' ctx rows := by
  have hfnN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes := funext hcnT'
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

private theorem arena_default_wf_local {α : Type} {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    InMemoryArenaWF a ∧ arenaLen a = 0 ∧ (∀ k, arenaCell a k = none) := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  cases Result.ok_injective h
  unfold storage.Base.new at hb
  cases Result.ok_injective hb
  have hwf : InMemoryArenaWF
      { base := { flat := none, values := alloc.vec.Vec.new α, len := 0#usize },
        tail := alloc.vec.Vec.new α, «private» := false, leases := 0#usize } :=
    ⟨rfl, rfl, by simp [arenaLen, alloc.vec.Vec.new]⟩
  refine ⟨hwf, rfl, fun k => ?_⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.vec.Vec.new]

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

theorem terms_new_invariants {t : term.Terms}
    (ht : term.Terms.new = Result.ok t) :
    StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
    (∀ k, arenaCell t.scope.nodes k = none) ∧
    (∀ k, arenaCell t.u.levels k = inputNewSrcLevels k) := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨st, hst, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  obtain ⟨hm, hhm, ht⟩ := bind_eq_ok ht
  obtain ⟨vp0, hvp0, ht⟩ := bind_eq_ok ht
  simp only [hvp0, bind_ok] at ht
  cases Result.ok_injective ht
  have hvp0E : vp0.val = [] := by
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvp0
    cases Result.ok_injective hvp0
    rfl
  have hlw : LevelArenaWF u.levels := universes_default_wf hu
  have huCells := universes_default_cells hu
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hst
  obtain ⟨an, han, hst⟩ := bind_eq_ok hst
  obtain ⟨am, ham, hst⟩ := bind_eq_ok hst
  obtain ⟨th, _, hst⟩ := bind_eq_ok hst
  obtain ⟨cfn, hcfn, hst⟩ := bind_eq_ok hst
  simp only [hcfn, bind_ok] at hst
  cases Result.ok_injective hst
  obtain ⟨hwn, hln, hnn⟩ := arena_default_wf_local han
  obtain ⟨hwm, hlm, hnm⟩ := arena_default_wf_local ham
  have hfnE := cache_default_empty hcfn
  have hhmE : hm.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  let sc0 : scope_backend.Storage :=
    { nodes := an, «meta» := am, hints := th, free_names := cfn,
      subst_cache := cfn, abstract_cache := cfn, block_cache := cfn,
      values := alloc.vec.Vec.new U32, base_len := 0#usize }
  have hTSOK : TermStoreOK u.levels sc0 :=
    { levelsWF := hlw.mem
      nodesWF := hwn
      metasWF := hwm
      len := by simp [sc0, hln, hlm]
      nodesBound := by simp [sc0, hln]
      decodes := fun e he => by simp [sc0, hln] at he
      exact := fun e m _ hm _ => by simp [sc0, hnm] at hm
      poly := fun e m _ hm _ _ => by simp [sc0, hnm] at hm
      levelsIn := fun i nd hi => by simp [sc0, hnn] at hi }
  have hSOK : StoreOK u.levels sc0 :=
    { terms := hTSOK
      freeNames := ⟨fun _ _ hc => (cache_has_of_empty hfnE hc).elim,
                    fun e _ hc => by simp [sc0, hnn] at hc⟩
      abstracts := fun _ _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      substs := fun _ _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      blocks := fun _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      values := fun _ hmem => by cases hmem }
  let t0 : term.Terms :=
    { scope := sc0, u := u, instantiated := hm,
      instance_params := vp0, instance_levels := vp0 }
  have hInst : InstOK t0 := by
    refine ⟨[], by simp [t0, hvp0E], fun e r hl => ?_⟩
    simp [t0, KernelModel.FiniteMap.lookup, hhmE] at hl
  exact ⟨hSOK, hlw, hInst, hnn, huCells⟩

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

theorem env_new_invariants {e : env.Environment} {t : term.Terms}
    (he : env.Environment.new = Result.ok e) :
    EnvOK t e synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK e ∧
    (∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32) := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  obtain ⟨a0, ha0, he⟩ := bind_eq_ok he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨mInt, hmInt, he⟩ := bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hnm, he⟩ := bind_eq_ok he
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
  obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  have ha0Eq : a0 = toStr "" := by
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at ha0
    cases Result.ok_injective ha0
    rfl
  subst ha0Eq
  unfold env.Environment.name_map_mut at hnm
  obtain ⟨⟨lab, lab1⟩, _, hnm⟩ := bind_eq_ok hnm
  obtain ⟨⟨m1', mkBack⟩, hmk, hnm⟩ := bind_eq_ok hnm
  unfold alloc.sync.Arc.make_mut at hmk
  have hmkEq := Result.ok_injective hmk
  simp only [Prod.mk.injEq] at hmkEq
  obtain ⟨rfl, rfl⟩ := hmkEq
  have hnmEq := Result.ok_injective hnm
  simp only [Prod.mk.injEq] at hnmEq
  obtain ⟨rfl, rfl⟩ := hnmEq
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨ad, had, he0⟩ := bind_eq_ok he0
  obtain ⟨an, han, he0⟩ := bind_eq_ok he0
  obtain ⟨anm, hanm, he0⟩ := bind_eq_ok he0
  obtain ⟨ank, hank, he0⟩ := bind_eq_ok he0
  obtain ⟨ani, hani, he0⟩ := bind_eq_ok he0
  obtain ⟨occ, hocc, he0⟩ := bind_eq_ok he0
  obtain ⟨ml, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨ow, _, he0⟩ := bind_eq_ok he0
  have he0Eq := Result.ok_injective he0
  unfold core.option.Option.Insts.CoreDefaultDefault.default at hocc
  cases Result.ok_injective hocc
  unfold alloc.sync.Arc.default at had hanm
  dsimp only [storage.Map.Insts.CoreDefaultDefault] at had hanm
  obtain ⟨hdF, hdE, _⟩ := storage_map_default_empty had
  obtain ⟨hnmF, hnmE, _⟩ := storage_map_default_empty hanm
  obtain ⟨hniF, hniE, _⟩ := storage_map_default_empty hani
  rw [← he0Eq] at ha1 ha2 hmInt hm2
  obtain ⟨hwn0, hln0, _⟩ := arena_default_wf_local han
  obtain ⟨hwk0, hlk0, hnoneK0⟩ := arena_default_wf_local hank
  obtain ⟨hwn1, _, hln1, hpushN0, _⟩ := arena_push_spec hwn0 (by rw [hln0]; scalar_tac) ha1
  obtain ⟨hwk1, _, hlk1, hpushK0, hpushKGt⟩ := arena_push_spec hwk0 (by rw [hlk0]; scalar_tac) ha2
  rw [hln0] at hpushN0 hln1
  rw [hlk0] at hpushK0 hpushKGt hlk1
  let eFinal : env.Environment := { e0 with
    names := a1, name_keys := a2, name_intern := mInt, name_map := m2,
    checking_cache := none, names_ledger := { e0.names_ledger with label := lab }, last_label := lab1 }
  have heFinalDecls : eFinal.decls = ad := by dsimp [eFinal]; rw [← he0Eq]
  have hTableEmpty : EnvRows eFinal (fun _ => none) :=
    { map := fun n => by
        unfold Leap.EndStatement.lookupDeclInMap
        rw [heFinalDecls]
        unfold storage.Map.get
        simp only [hdF]
        unfold std.collections.hash.map.HashMap.get
        rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩]
        simp [hdE]
      names := fun _ _ h => by cases h
      dense := fun _ _ hcc => by cases hcc
      metaAbsent := fun _ _ hcc => by cases hcc
      metaClass := fun _ _ hcc => by cases hcc
      metaNonrec := fun _ _ hcc => by cases hcc
      metaPresent := fun _ _ hcc => by cases hcc }
  have hNameGet : ∀ q n, nameGet eFinal q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32 := by
    intro q n hq
    unfold nameGet at hq
    dsimp only [eFinal] at hq
    rw [show alloc.sync.Arc.deref m2 = m2 from rfl,
      map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
        (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hm2 q] at hq
    by_cases hqq : q = toStr ""
    · subst hqq
      simp only [ite_true] at hq
      exact ⟨rfl, (Option.some.inj (Result.ok_injective hq)).symm⟩
    · simp only [hqq, ite_false] at hq
      exfalso
      unfold storage.Map.get at hq
      simp only [hnmF] at hq
      unfold std.collections.hash.map.HashMap.get at hq
      rw [KernelModel.search_spec _ _ (fun x : alloc.sync.Arc Str => x)
        ⟨fun _ => rfl, fun a b => by rw [lawfulEq_str a b]; congr 2⟩] at hq
      simp [hnmE] at hq
  have hInternGet : ∀ k n, internGet eFinal k = Result.ok (some n) ↔ k = env.NameKey.Root ∧ n = 0#u32 := by
    intro k n
    unfold internGet
    dsimp only [eFinal]
    rw [map_get_insert _ _ _ _ _ _ env.NameKey.Insts.CoreCloneClone lawfulEq_nameKey
      (B := core.borrow.Borrow.Blanket env.NameKey) (f := id) (fun _ => rfl) lawfulEq_nameKey hmInt k]
    constructor
    · intro hk
      by_cases hkr : k = env.NameKey.Root
      · subst hkr
        simp at hk
        exact ⟨rfl, hk.symm⟩
      · simp [hkr] at hk
        exfalso
        unfold storage.Map.get at hk
        simp only [hniF] at hk
        unfold std.collections.hash.map.HashMap.get at hk
        rw [KernelModel.search_spec _ _ id
          ⟨fun _ => rfl, fun a b => by rw [lawfulEq_nameKey a b]; congr 2⟩] at hk
        simp [hniE] at hk
    · rintro ⟨rfl, rfl⟩
      simp
  change EnvOK t eFinal synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK eFinal ∧
    (∀ q n, nameGet eFinal q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32)
  refine ⟨?_, ?_, hNameGet⟩
  · refine
      { table := hTableEmpty
        tyClosed := fun _ _ h => by cases h
        valueClosed := fun _ _ _ _ h => by cases h
        rhsClosed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
        resLevel := fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
        ctorFields := fun _ _ _ _ _ h => by cases h
        reservedSafe := fun _ _ _ h => by cases h
        reservedNamed := fun text n _ hr => by
          rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
          obtain ⟨o, ho, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          obtain ⟨rfl, rfl⟩ := hNameGet text n ho
          exact hpushN0
        rowsNamed := fun _ _ h => by cases h
        namesWF := hwn1
        quotKind := fun _ _ _ h => by cases h }
  · refine ⟨hwn1, hwk1, by rw [hln1, hlk1], hpushK0, hpushN0, ?_, ?_, ?_, ?_⟩
    · intro q n hq
      obtain ⟨rfl, rfl⟩ := hNameGet q n hq
      exact hpushN0
    · intro k n hk
      obtain ⟨rfl, rfl⟩ := (hInternGet k n).mp hk
      exact hpushK0
    · intro i k hk
      cases i with
      | zero =>
        rw [hpushK0] at hk
        cases Option.some.inj hk
        exact ⟨0#u32, rfl, (hInternGet .Root 0#u32).mpr ⟨rfl, rfl⟩⟩
      | succ i' =>
        rw [hpushKGt (i' + 1) (by omega), hnoneK0 (i' + 1)] at hk
        cases hk
    · intro i k hpos hk
      cases i with
      | zero => omega
      | succ i' =>
        rw [hpushKGt (i' + 1) (by omega), hnoneK0 (i' + 1)] at hk
        cases hk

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
    inp.pending.val = [] ∧
    inp.pending_batch = none ∧
    inp.stores.val = [] ∧
    inp.transaction_failed = false ∧
    inp.transaction = none ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.context.live = false ∧
    inp.generations = 0#u64 ∧
    inp.context.generation = 0#u64 ∧
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    EnvOK inp.t inp.env inp.context (fun _ => none) ∧
    EnvOK inp.t inp.env synthetic.Context.LIVE (fun _ => none) ∧
    KnownOK inp.env inp.context inp.context.known ∧
    NameTablesOK inp.env ∧
    (∀ W' ev', StoreInv W' Ghost.init inp.checks ev') ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) ∧
    (initLogicalWorld inputNewSrcLevels).nodes = arenaCell inp.t.scope.nodes ∧
    (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell inp.t.u.levels ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.refl : (initLogicalWorld inputNewSrcLevels).E.as ⟶
        (initLogicalWorld inputNewSrcLevels).E.as) := by
  have hWA := input_new_worldAgreesC (K := K) hnew hkn
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨dg, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s, hs, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
  obtain ⟨hm, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨hm1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
  obtain ⟨f, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  have hmvCur : mv.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash mv.«local» = Result.ok 0#usize := by
    unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
    iterate 15 obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨o, ho, hmv⟩ := bind_eq_ok hmv
    obtain ⟨m, hm, hmv⟩ := bind_eq_ok hmv
    iterate 3 obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    cases Result.ok_injective hmv
    unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
    obtain ⟨hmF, hmE, _⟩ := storage_map_default_empty hm
    refine ⟨(Result.ok_injective ho).symm, ?_⟩
    unfold storage.Map.impl.len std.collections.hash.map.HashMap.len
    simp [hmF, hmE, core.option.Option.is_none]
    rfl
  obtain ⟨hclive, hcgen, hcnames, hKnownOK, _, _⟩ := knownOK_of_context_new (ev := e) hc
  obtain ⟨hok, hlw, hinst, hnd0, hlv0⟩ := terms_new_invariants ht
  obtain ⟨hELive, hnt, _⟩ := env_new_invariants (t := t) he
  have hECtx : EnvOK t e c (fun _ => none) :=
    envOK_change_ctx hELive fun text n _ hr => by
      cases synthetic_resolve_repeat_none hclive hcnames hr
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmvCur.1, hmvCur.2, hclive, rfl, hcgen, hok, hlw, hinst, hECtx, hELive,
    hKnownOK, hnt, fun W' ev' => (store_default_inv hs).1, hWA, ?_, ?_, .refl⟩
  · funext k; exact (hnd0 k).symm
  · funext k; exact (hlv0 k).symm

/-! ### 2. Term / Level / Name Builder Entry Points (`str_name`, `num_name`, `level`, `node`) -/

private theorem storeInv_of_same_rows {W : World} {G : Ghost} {s : nbe.Store}
    {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows) :
    StoreInv W G s ev' := by
  refine h.transport h.clearable (fun _ _ h0 => h0) rfl rfl (fun _ _ h0 => h0)
    h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid (hnat := h.native) (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
  refine ⟨c, hslot, ?_, ?_⟩
  · intro vw hvw
    have hcl0 := hcls { vw with env := ev } rfl
    have hcl1 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl hcl0
    obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have hc'Eq := view_class_rows_env hE'.table hvw hc'
    rw [← hcl1] at hc'Eq
    rwa [hc'Eq] at hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have h1 := (contains_decl_rows hE.table hcont).mp rfl
    have h2 := (contains_decl_rows hE'.table hb).mpr h1
    rwa [h2] at hb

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
    (∀ W G, StoreInv W G inp.checks inp.env → StoreInv W G inp'.checks inp'.env) ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hnt', _, _, hxK⟩ := str_name_tables hnt hs
  obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hs
  have hE' := hE.intern hk hg hkeep hc
  exact ⟨rfl, hk, hg, hkeep, hc, (hkeep hE.namesWF).2, hnt', hE',
    fun _ _ hst => storeInv_of_same_rows hst hE hE', hxK⟩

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
    (∀ W G, StoreInv W G inp.checks inp.env → StoreInv W G inp'.checks inp'.env) ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  unfold parse.Input.num_name env.Environment.num_name at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hnt', _, _, hxK⟩ := intern_name_tables hnt hs
  have hk := intern_name_kept hs
  have hg := intern_name_grow hs
  have hkeep := intern_name_keep hs
  have hc := intern_name_cells hs
  have hE' := hE.intern hk hg hkeep hc
  exact ⟨rfl, hk, hg, hkeep, hc, (hkeep hE.namesWF).2, hnt', hE',
    fun _ _ hst => storeInv_of_same_rows hst hE hE', hxK⟩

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
  have hStep : term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.level at h
    cases lv with
    | Zero =>
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Param nm =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Succ _ | Max _ _ | IMax _ _ =>
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
  obtain ⟨hl, hinp'⟩ := hStep
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : inp'.t.scope = inp.t.scope := by rw [ht']
  refine ⟨hinp', ht', hok', hlw', hinst', hxL, hcell, ?_⟩
  rw [hinp']
  exact hE.grow (by rw [hsc]; exact ArenaExtends.refl _) hlw.mem hlw'.mem hxL

/-- `parse.Input.node` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.scope.nodes` and `t.scope.meta`, and denotes `raw` at `idx`. -/
theorem input_node_sound {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    {raw : RawTerm} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (hraw : RawOfNode (arenaCell inp.t.scope.nodes) nd raw)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with scope := inp'.t.scope } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
    ArenaExtends inp.t.scope.«meta» inp'.t.scope.«meta» ∧
    RawTermDenotes (arenaCell inp'.t.scope.nodes) idx raw ∧
    EnvOK inp'.t inp'.env ctx rows := by
  have hStep : term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.node at h
    cases nd with
    | Const _ _ | Proj _ _ _ =>
      simp only [bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
  obtain ⟨hn, hinp'⟩ := hStep
  obtain ⟨hok', hxN, huEq, hden⟩ := terms_node_store_ok hok hraw hn
  obtain ⟨_, _, _, _, hxM, _⟩ := terms_node_spec hok.terms.wf hn
  have hsc : inp'.t = { inp.t with scope := inp'.t.scope } := terms_node_scope hn
  have hinst' : InstOK inp'.t := by
    obtain ⟨vals, hv, hc⟩ := hinst
    refine ⟨vals, ?_, ?_⟩
    · rw [hsc]; exact hv
    · rw [hsc]; exact hc.mono hxN (ArenaExtends.refl _)
  refine ⟨hinp', hsc, hok', by rw [huEq]; exact hlw, hinst', hxN, hxM, hden, ?_⟩
  rw [hinp']
  exact hE.grow hxN hlw.mem (by rw [huEq]; exact hlw.mem) (by rw [huEq]; exact ArenaExtends.refl _)

/-! ### 3. Arena Freeze / Fork / Rewind, Snapshot Framing, and `submit_jobs` / `submit` / `flush` -/

/-- `verified_arena.Arena.freeze` preserves `InMemoryArenaWF`, `arenaLen`, and every `arenaCell`,
and leaves `tail.val = []` (delegates directly to `Leap.Refinement.Terms.arena_freeze_spec` under
the standard `Arc.get_mut` contract). -/
theorem arena_freeze_ok {α : Type} {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a)
    (hArcGetMut : ∀ (x : storage.Base α) (o : Option (storage.Base α)) (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaLen a' = arenaLen a ∧
    (∀ k, arenaCell a' k = arenaCell a k) ∧ a'.tail.val = [] := by
  obtain ⟨hwf', hlen', htail', hcell'⟩ := arena_freeze_spec hwf hArcGetMut h
  exact ⟨hwf', hlen', hcell', htail' rfl⟩

/-- `verified_arena.Arena.fork_leased` preserves `InMemoryArenaWF`, `arenaLen`, and every
`arenaCell` identically on BOTH the forked child and the updated parent, with `child.private = true`,
`child.tail.val = []`, and `child.base = a.base`. -/
theorem arena_fork_leased_ok {α : Type} {a child parent' : verified_arena.Arena α}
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
theorem arena_retire_ok {α : Type} {a a' : verified_arena.Arena α}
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
    arenaLen t'.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) := by
  unfold term.Terms.retire at h
  obtain ⟨s', hs', h⟩ := bind_eq_ok h
  obtain ⟨u', hu', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.retire at hs'
  obtain ⟨an', han', hs'⟩ := bind_eq_ok hs'
  obtain ⟨am', ham', hs'⟩ := bind_eq_ok hs'
  obtain ⟨th', _, hs'⟩ := bind_eq_ok hs'
  cases Result.ok_injective hs'
  unfold term.Universes.retire at hu'
  obtain ⟨al', hal', hu'⟩ := bind_eq_ok hu'
  obtain ⟨um', _, hu'⟩ := bind_eq_ok hu'
  cases Result.ok_injective hu'
  obtain ⟨hnb, hnt, hln, hcn⟩ := arena_retire_ok han'
  obtain ⟨hmb, hmt, hlm, hcm⟩ := arena_retire_ok ham'
  obtain ⟨hlb, hlt, hll, hcl⟩ := arena_retire_ok hal'
  have hwn' : InMemoryArenaWF an' :=
    ⟨by rw [hnb]; exact hok.terms.nodesWF.unpacked, by rw [hnb]; exact hok.terms.nodesWF.baseLen,
     by rw [hln]; exact hok.terms.nodesWF.bounded⟩
  have hwm' : InMemoryArenaWF am' :=
    ⟨by rw [hmb]; exact hok.terms.metasWF.unpacked, by rw [hmb]; exact hok.terms.metasWF.baseLen,
     by rw [hlm]; exact hok.terms.metasWF.bounded⟩
  have hwl' : InMemoryArenaWF al' :=
    ⟨by rw [hlb]; exact hlw.mem.unpacked, by rw [hlb]; exact hlw.mem.baseLen,
     by rw [hll]; exact hlw.mem.bounded⟩
  have hlw' : LevelArenaWF al' := levelArenaWF_of_cells_eq hlw hwl' hcl
  have hxN : ArenaExtends t.scope.nodes an' := fun k v hv => by rw [hcn]; exact hv
  have hxL : ArenaExtends t.u.levels al' := fun k v hv => by rw [hcl]; exact hv
  have hfnN : arenaCell an' = arenaCell t.scope.nodes := funext hcn
  have hok' : StoreOK al' { t.scope with nodes := an', «meta» := am', hints := th' } :=
    { terms := arenasOK_of_cells_eq hok.terms hwl' hwn' hwm' hll hln hlm hcl hcn hcm
      freeNames :=
        { sound := fun v idx hhas => by rw [hcn]; exact hok.freeNames.sound v idx hhas
          complete := fun e v hc => hok.freeNames.complete e v (by rw [← hcn]; exact hc) }
      abstracts := fun e k d r hhas => by
        obtain ⟨v, raw, h1, h2, h3⟩ := hok.abstracts e k d r hhas
        exact ⟨v, raw, by rw [hcn]; exact h1, by rw [hfnN]; exact h2, by rw [hfnN]; exact h3⟩
      substs := fun e v d r hhas => by
        obtain ⟨te, tv, h1, h2, h3⟩ := hok.substs e v d r hhas
        exact ⟨te, tv, by rw [hfnN]; exact h1, by rw [hfnN]; exact h2, by rw [hfnN]; exact h3⟩
      blocks := fun e d r hhas => by
        obtain ⟨te, args, h1, h2, h3⟩ := hok.blocks e d r hhas
        exact ⟨te, args, by rw [hfnN]; exact h1, by rw [hfnN]; exact h2, by rw [hfnN]; exact h3⟩
      values := fun h0 hm0 => by
        obtain ⟨r, hr⟩ := hok.values h0 hm0
        exact ⟨r, by rw [hfnN]; exact hr⟩ }
  have hinst' : InstOK { t with scope := { t.scope with nodes := an', «meta» := am', hints := th' }, u := { levels := al', map := um' } } := by
    obtain ⟨vals, hv, hc⟩ := hinst
    exact ⟨vals, hv.imp (fun _ _ h0 => h0.mono hxL), hc.mono hxN hxL⟩
  exact ⟨hok', hlw', hinst', hln, hll, hcn, hcm, hcl⟩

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
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : term.Terms.freeze t = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
    arenaLen t'.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    t'.scope.nodes.tail.val = [] ∧ t'.scope.«meta».tail.val = [] ∧ t'.u.levels.tail.val = [] := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨b, s⟩, hsf, h⟩ := bind_eq_ok h
  obtain ⟨uMb, hmb, h⟩ := bind_eq_ok h
  cases uMb
  have hbTrue : b = true := massert_ok hmb
  rw [hbTrue] at hsf
  obtain ⟨u, huf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.freeze at hsf
  obtain ⟨⟨bn, an⟩, han, hsf⟩ := bind_eq_ok hsf
  cases bn with
  | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
  | true =>
    obtain ⟨⟨bm, am⟩, ham, hsf⟩ := bind_eq_ok hsf
    cases bm with
    | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
    | true =>
      obtain ⟨⟨bh, ih⟩, _, hsf⟩ := bind_eq_ok hsf
      cases bh with
      | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
      | true =>
        obtain ⟨⟨bp, ip⟩, _, hsf⟩ := bind_eq_ok hsf
        have hinjS := Result.ok_injective hsf
        simp only [Prod.mk.injEq] at hinjS
        obtain ⟨rfl, rfl⟩ := hinjS
        unfold term.Universes.freeze at huf
        obtain ⟨⟨bl, al⟩, hal, huf⟩ := bind_eq_ok huf
        obtain ⟨uMbl, hmbl, huf⟩ := bind_eq_ok huf
        cases uMbl
        have hblTrue : bl = true := massert_ok hmbl
        rw [hblTrue] at hal
        obtain ⟨⟨bm2, im2⟩, _, huf⟩ := bind_eq_ok huf
        obtain ⟨_, _, huf⟩ := bind_eq_ok huf
        cases Result.ok_injective huf
        obtain ⟨hwn', hln', hcn', htn'⟩ := arena_freeze_ok hok.terms.nodesWF hArcGetMut han
        obtain ⟨hwm', hlm', hcm', htm'⟩ := arena_freeze_ok hok.terms.metasWF hArcGetMut ham
        obtain ⟨hwl', hll', hcl', htl'⟩ := arena_freeze_ok hlw.mem hArcGetMut hal
        have hxN : ArenaExtends t.scope.nodes an := fun k v hv => by rw [hcn']; exact hv
        have hxL : ArenaExtends t.u.levels al := fun k v hv => by rw [hcl']; exact hv
        have hlw' : LevelArenaWF al := levelArenaWF_of_cells_eq hlw hwl' hcl'
        have hok' : StoreOK al { t.scope with nodes := an, «meta» := am, hints := { t.scope.hints with heads := ih, previous := ip } } :=
          { terms := arenasOK_of_cells_eq hok.terms hwl' hwn' hwm' hll' hln' hlm' hcl' hcn' hcm'
            freeNames :=
              ⟨fun v idx hc => by rw [hcn']; exact hok.freeNames.sound v idx hc,
               fun e v hc => by rw [hcn'] at hc; exact hok.freeNames.complete e v hc⟩
            abstracts := fun e tg d r hc => by
              obtain ⟨v, raw, ht0, he0, hr0⟩ := hok.abstracts e tg d r hc
              exact ⟨v, raw, by rw [hcn']; exact ht0, he0.mono hxN, hr0.mono hxN⟩
            substs := hok.substs.mono hxN rfl
            blocks := hok.blocks.mono hxN rfl rfl
            values := fun h hmem => let ⟨r, hr⟩ := hok.values h hmem; ⟨r, hr.mono hxN⟩ }
        have hinst' : InstOK { t with scope := { t.scope with nodes := an, «meta» := am, hints := { t.scope.hints with heads := ih, previous := ip } }, u := { levels := al, map := im2 } } := by
          obtain ⟨vals, hv, hc⟩ := hinst
          exact ⟨vals, hv.imp (fun _ _ h => h.mono hxL), hc.mono hxN hxL⟩
        exact ⟨hok', hlw', hinst', hcn', hcm', hcl', hln', hll', htn', htm', htl'⟩

/-- `term.Terms.fork_leased` produces a private worker `Terms` with identical `nodes`/`meta`/`levels`
arenas, empty `tail`s, `StoreOK`, `LevelArenaWF`, and `InstOK`, while leaving the parent's
`StoreOK`, `LevelArenaWF`, `InstOK`, and every cell unchanged. -/
theorem terms_fork_leased_ok {t child parent' : term.Terms} {lease : term.TermsLease}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    StoreOK child.u.levels child.scope ∧ LevelArenaWF child.u.levels ∧ InstOK child ∧
    StoreOK parent'.u.levels parent'.scope ∧ LevelArenaWF parent'.u.levels ∧ InstOK parent' ∧
    (∀ k, arenaCell child.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell child.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell child.u.levels k = arenaCell t.u.levels k) ∧
    (∀ k, arenaCell parent'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell parent'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell parent'.u.levels k = arenaCell t.u.levels k) ∧
    child.scope.nodes.private = true ∧ child.scope.«meta».private = true ∧ child.u.levels.private = true ∧
    child.scope.nodes.tail.val = [] ∧ child.scope.«meta».tail.val = [] ∧ child.u.levels.tail.val = [] ∧
    arenaLen child.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen child.u.levels = arenaLen t.u.levels ∧
    child.scope.nodes.base = t.scope.nodes.base ∧
    child.scope.«meta».base = t.scope.«meta».base ∧
    child.u.levels.base = t.u.levels.base ∧
    parent'.scope.nodes.base = t.scope.nodes.base ∧
    parent'.scope.«meta».base = t.scope.«meta».base ∧
    parent'.u.levels.base = t.u.levels.base := by
  unfold term.Terms.fork_leased at h
  obtain ⟨⟨⟨sc, sl⟩, s'⟩, hsf, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨uc, ⟨ll, ml⟩⟩, u'⟩, huf, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  unfold scope_backend.Storage.fork_leased at hsf
  obtain ⟨⟨⟨nc, _⟩, np⟩, hnf, hsf⟩ := bind_eq_ok hsf
  obtain ⟨⟨⟨mc, _⟩, mp⟩, hmf, hsf⟩ := bind_eq_ok hsf
  obtain ⟨⟨⟨hc, _⟩, hp⟩, _, hsf⟩ := bind_eq_ok hsf
  obtain ⟨fnC, hfnC, hsf⟩ := bind_eq_ok hsf
  obtain ⟨c1, hc1, hsf⟩ := bind_eq_ok hsf
  obtain ⟨c2, hc2, hsf⟩ := bind_eq_ok hsf
  obtain ⟨c3, hc3, hsf⟩ := bind_eq_ok hsf
  obtain ⟨blen, _, hsf⟩ := bind_eq_ok hsf
  have hinjS := Result.ok_injective hsf
  simp only [Prod.mk.injEq] at hinjS
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinjS
  unfold term.Universes.fork_leased at huf
  obtain ⟨⟨⟨lc, _⟩, lp⟩, hlf, huf⟩ := bind_eq_ok huf
  obtain ⟨⟨⟨mlc, _⟩, mlp⟩, _, huf⟩ := bind_eq_ok huf
  have hinjU := Result.ok_injective huf
  simp only [Prod.mk.injEq] at hinjU
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinjU
  obtain ⟨hwnc, hwnp, hlnc, hlnp, hcnc, hcnp, hpnc, htnc, hbnc, hbnp, _⟩ := arena_fork_leased_ok hok.terms.nodesWF hnf
  obtain ⟨hwmc, hwmp, hlmc, hlmp, hcmc, hcmp, hpmc, htmc, hbmc, hbmp, _⟩ := arena_fork_leased_ok hok.terms.metasWF hmf
  obtain ⟨hwlc, hwlp, hllc, hllp, hclc, hclp, hplc, htlc, hblc, hblp, _⟩ := arena_fork_leased_ok hlw.mem hlf
  have hfnLu := cache_fork_lookup hfnC
  have hc1E := cache_default_empty hc1
  have hhmE : hm.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hxNp : ArenaExtends t.scope.nodes np := fun k v hv => by rw [hcnp]; exact hv
  have hxLp : ArenaExtends t.u.levels lp := fun k v hv => by rw [hclp]; exact hv
  have hlwC : LevelArenaWF lc := levelArenaWF_of_cells_eq hlw hwlc hclc
  have hlwP : LevelArenaWF lp := levelArenaWF_of_cells_eq hlw hwlp hclp
  let scC : scope_backend.Storage :=
    { nodes := nc, «meta» := mc, hints := hc, free_names := fnC,
      subst_cache := c1, abstract_cache := c2, block_cache := c3,
      values := alloc.vec.Vec.new U32, base_len := blen }
  have hokC : StoreOK lc scC :=
    { terms := arenasOK_of_cells_eq hok.terms hwlc hwnc hwmc hllc hlnc hlmc hclc hcnc hcmc
      freeNames :=
        ⟨fun v idx hch => by rw [hcnc]; exact hok.freeNames.sound v idx ((cache_has_congr_lookup hfnLu).mp hch),
         fun e v hch => by rw [hcnc] at hch; exact (cache_has_congr_lookup hfnLu).mpr (hok.freeNames.complete e v hch)⟩
      abstracts := fun _ _ _ _ hch => (cache_has_of_empty (cache_default_empty hc2) hch).elim
      substs := fun _ _ _ _ hch => (cache_has_of_empty hc1E hch).elim
      blocks := fun _ _ _ hch => (cache_has_of_empty (cache_default_empty hc3) hch).elim
      values := fun _ hmem => by cases hmem }
  have hokP : StoreOK lp { t.scope with nodes := np, «meta» := mp, hints := hp } :=
    { terms := arenasOK_of_cells_eq hok.terms hwlp hwnp hwmp hllp hlnp hlmp hclp hcnp hcmp
      freeNames :=
        ⟨fun v idx hch => by rw [hcnp]; exact hok.freeNames.sound v idx hch,
         fun e v hch => by rw [hcnp] at hch; exact hok.freeNames.complete e v hch⟩
      abstracts := fun e tg d r hch => by
        obtain ⟨v, raw, ht0, he0, hr0⟩ := hok.abstracts e tg d r hch
        exact ⟨v, raw, by rw [hcnp]; exact ht0, he0.mono hxNp, hr0.mono hxNp⟩
      substs := hok.substs.mono hxNp rfl
      blocks := hok.blocks.mono hxNp rfl rfl
      values := fun h hmem => let ⟨r, hr⟩ := hok.values h hmem; ⟨r, hr.mono hxNp⟩ }
  let tC : term.Terms :=
    { scope := scC, u := { levels := lc, map := mlc }, instantiated := hm,
      instance_params := alloc.vec.Vec.new U32, instance_levels := alloc.vec.Vec.new U32 }
  have hinstC : InstOK tC := by
    refine ⟨[], .nil, fun e r hl => ?_⟩
    simp [tC, KernelModel.FiniteMap.lookup, hhmE] at hl
  let tP : term.Terms := { t with
    scope := { t.scope with nodes := np, «meta» := mp, hints := hp },
    u := { levels := lp, map := mlp } }
  have hinstP : InstOK tP := by
    obtain ⟨vals, hv, hc⟩ := hinst
    exact ⟨vals, hv.imp (fun _ _ h => h.mono hxLp), hc.mono hxNp hxLp⟩
  exact ⟨hokC, hlwC, hinstC, hokP, hlwP, hinstP, hcnc, hcmc, hclc, hcnp, hcmp, hclp,
    hpnc, hpmc, hplc, htnc, htmc, htlc, hlnc, hllc, hbnc, hbmc, hblc, hbnp, hbmp, hblp⟩

/-- Rewinding a private worker `Terms` back to its initial checkpoint `base` restores the exact
initial `nodes`/`meta`/`levels` cells and preserves `StoreOK`, `LevelArenaWF`, `InstOK`,
`private = true`, `tail = []`, and `meta.free = 0`. -/
theorem terms_rewind_private_at_base {t0 tVal t' : term.Terms} {base : Usize × Usize}
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (htail0 : t0.scope.nodes.tail.val = [] ∧ t0.scope.«meta».tail.val = [] ∧ t0.u.levels.tail.val = [])
    (hckpt : term.Terms.checkpoint t0 = Result.ok base)
    (hSameBase : tVal.scope.nodes.base = t0.scope.nodes.base ∧
      tVal.scope.«meta».base = t0.scope.«meta».base ∧
      tVal.u.levels.base = t0.u.levels.base ∧
      tVal.scope.nodes.private = true ∧ tVal.scope.«meta».private = true ∧ tVal.u.levels.private = true)
    (hokVal : StoreOK tVal.u.levels tVal.scope)
    (hrew : term.Terms.rewind tVal base = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    t'.scope.nodes.base = t0.scope.nodes.base ∧
    t'.scope.«meta».base = t0.scope.«meta».base ∧
    t'.u.levels.base = t0.u.levels.base ∧
    t'.scope.nodes.private = true ∧ t'.scope.«meta».private = true ∧ t'.u.levels.private = true ∧
    t'.scope.nodes.tail.val = [] ∧ t'.scope.«meta».tail.val = [] ∧ t'.u.levels.tail.val = [] ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t0.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t0.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t0.u.levels k) := by
  have hBaseEq : base.1.val = (alloc.sync.Arc.deref t0.scope.nodes.base).len.val ∧
      base.2.val = (alloc.sync.Arc.deref t0.u.levels.base).len.val := by
    unfold term.Terms.checkpoint term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hckpt
    simp only [bind_ok] at hckpt
    obtain ⟨i1, hi1, hckpt⟩ := bind_eq_ok hckpt
    obtain ⟨i2, hi2, hckpt⟩ := bind_eq_ok hckpt
    cases Result.ok_injective hckpt
    have h1 := arena_len_spec hok0.terms.nodesWF hi1
    have h2 := arena_len_spec hlw0.mem hi2
    simp only [arenaLen, htail0.1, htail0.2.2, List.length_nil, Nat.add_zero] at h1 h2
    simp only [alloc.sync.Arc.deref]
    exact ⟨h1, h2⟩
  have hMetaBaseLen : (alloc.sync.Arc.deref t0.scope.«meta».base).len.val =
      (alloc.sync.Arc.deref t0.scope.nodes.base).len.val := by
    have hlen := hok0.terms.len
    simp only [arenaLen, htail0.1, htail0.2.1, List.length_nil, Nat.add_zero] at hlen
    simp only [alloc.sync.Arc.deref]
    exact hlen
  unfold term.Terms.rewind at hrew
  obtain ⟨self1, hrewN, hrew⟩ := bind_eq_ok hrew
  obtain ⟨u', hur, hrew⟩ := bind_eq_ok hrew
  cases Result.ok_injective hrew
  unfold term.Terms.rewind_nodes at hrewN
  obtain ⟨hm', hhm', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨vp', hvp', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨vl', hvl', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨⟨bs, s'⟩, hsr, hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨uMbs, hmbs, hrewN⟩ := bind_eq_ok hrewN
  cases uMbs
  have hbsTrue : bs = true := massert_ok hmbs
  rw [hbsTrue] at hsr
  cases Result.ok_injective hrewN
  have hhmE : hm'.contents.entries = [] := by
    unfold std.collections.hash.map.HashMap.clear at hhm'
    cases Result.ok_injective hhm'; rfl
  have hvpE : vp'.val = [] := by
    unfold alloc.vec.Vec.clear at hvp'; cases Result.ok_injective hvp'; rfl
  have hvlE : vl'.val = [] := by
    unfold alloc.vec.Vec.clear at hvl'; cases Result.ok_injective hvl'; rfl
  -- Extract level rewind:
  unfold term.Universes.rewind at hur
  obtain ⟨⟨bu, al', im'⟩, hvr, hur⟩ := bind_eq_ok hur
  obtain ⟨uMbu, hmbu, hur⟩ := bind_eq_ok hur
  cases uMbu
  have hbuTrue : bu = true := massert_ok hmbu
  rw [hbuTrue] at hvr
  cases Result.ok_injective hur
  unfold verified_level_store.rewind at hvr
  obtain ⟨⟨orem, al1⟩, hdrL, hvr⟩ := bind_eq_ok hvr
  cases orem with
  | none => cases (Prod.mk.inj (Result.ok_injective hvr)).1
  | some remL =>
    obtain ⟨_, _, hvr⟩ := bind_eq_ok hvr
    have hinjL := Result.ok_injective hvr
    simp only [Prod.mk.injEq] at hinjL
    obtain ⟨_, rfl, _⟩ := hinjL
    obtain ⟨hLb, hLt, hLp⟩ := arena_drain_from_private_at_base hSameBase.2.2.2.2.2
      (by rw [hSameBase.2.2.1]; exact hBaseEq.2) hdrL
    -- Extract storage rewind (both branches preserve exact nodes/meta/caches):
    have hStoragePost :
        s'.nodes.base = t0.scope.nodes.base ∧ s'.nodes.tail.val = [] ∧ s'.nodes.private = true ∧
        s'.«meta».base = t0.scope.«meta».base ∧ s'.«meta».tail.val = [] ∧ s'.«meta».private = true ∧
        s'.subst_cache.data.contents.entries = [] ∧
        s'.abstract_cache.data.contents.entries = [] ∧
        s'.block_cache.data.contents.entries = [] ∧
        s'.values.val = [] ∧
        verified_cache.Cache.retain_below tVal.scope.free_names base.1 = Result.ok s'.free_names := by
      have hRewLoopFrame : ∀ (rem : alloc.vec.Vec expr_ast.Node) (st st' : scope_backend.Storage) (len : Usize),
          scope_backend.Storage.rewind_loop rem st len = Result.ok (Sum.inl st') →
          st'.nodes = st.nodes ∧ st'.«meta» = st.«meta» ∧ st'.free_names = st.free_names ∧
          st'.subst_cache = st.subst_cache ∧ st'.abstract_cache = st.abstract_cache ∧
          st'.block_cache = st.block_cache ∧ st'.values = st.values := by
        intro rem st st' len hrl
        induction rem using WellFounded.induction (r := fun a b : alloc.vec.Vec expr_ast.Node => a.val.length < b.val.length)
          (InvImage.wf (fun x : alloc.vec.Vec expr_ast.Node => x.val.length) Nat.lt_wfRel.wf) generalizing st with
        | h rem ih =>
          unfold scope_backend.Storage.rewind_loop at hrl
          obtain ⟨⟨o, rem1⟩, hpop, hrl⟩ := bind_eq_ok hrl
          cases o with
          | none =>
            have := Sum.inl.inj (Result.ok_injective hrl)
            subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some nd =>
            have hlt : rem1.val.length < rem.val.length := by
              unfold alloc.vec.Vec.pop at hpop
              cases hrv : rem.val using List.reverseRecOn with
              | nil => simp [hrv] at hpop
              | append_singleton xs x =>
                simp [hrv] at hpop
                rw [← hpop.2]; simp
            obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
            obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
            simp only [lift, bind_ok] at hrl
            obtain ⟨⟨b0, th0⟩, _, hrl⟩ := bind_eq_ok hrl
            cases b0 with
            | true => exact ih rem1 hlt { st with hints := th0 } hrl
            | false => cases Result.ok_injective hrl
      unfold scope_backend.Storage.rewind at hsr
      obtain ⟨c0, hc0, hsr⟩ := bind_eq_ok hsr
      obtain ⟨c1, hc1, hsr⟩ := bind_eq_ok hsr
      obtain ⟨c2, hc2, hsr⟩ := bind_eq_ok hsr
      obtain ⟨v0, hv0, hsr⟩ := bind_eq_ok hsr
      have hv0E : v0.val = [] := by unfold alloc.vec.Vec.clear at hv0; cases Result.ok_injective hv0; rfl
      have hc0E := cache_release_empty hc0
      have hc1E := cache_release_empty hc1
      have hc2E := cache_release_empty hc2
      obtain ⟨sum0, hsum0, hsr⟩ := bind_eq_ok hsr
      cases sum0 with
      | inr p =>
        have hinjS := Result.ok_injective hsr
        cases hinjS
        split at hsum0
        · split at hsum0
          · obtain ⟨⟨bn, an⟩, htn, hsum0⟩ := bind_eq_ok hsum0
            cases bn with
            | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
            | true =>
              obtain ⟨⟨bm, am⟩, htm, hsum0⟩ := bind_eq_ok hsum0
              cases bm with
              | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
              | true =>
                obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
                obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
                obtain ⟨c3, hc3, hsum0⟩ := bind_eq_ok hsum0
                have hinjP := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))
                obtain ⟨_, rfl⟩ := hinjP
                obtain ⟨hNb, hNt, hNp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.1
                  (by rw [hSameBase.1]; exact hBaseEq.1) htn
                obtain ⟨hMb, hMt, hMp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.2.1
                  (by rw [hSameBase.2.1, hMetaBaseLen]; exact hBaseEq.1) htm
                exact ⟨hNb.trans hSameBase.1, hNt, hNp, hMb.trans hSameBase.2.1, hMt, hMp,
                  hc0E, hc1E, hc2E, hv0E, hc3⟩
          · cases Result.ok_injective hsum0
        · cases Result.ok_injective hsum0
      | inl _ =>
        obtain ⟨⟨on, an⟩, hdn, hsr⟩ := bind_eq_ok hsr
        cases on with
        | none => cases (Prod.mk.inj (Result.ok_injective hsr)).1
        | some remN =>
          obtain ⟨⟨bm, am⟩, htm, hsr⟩ := bind_eq_ok hsr
          cases bm with
          | false => cases (Prod.mk.inj (Result.ok_injective hsr)).1
          | true =>
            obtain ⟨c3, hc3, hsr⟩ := bind_eq_ok hsr
            obtain ⟨s1, hs1, hsr⟩ := bind_eq_ok hsr
            cases s1 with
            | inr _ => cases (Prod.mk.inj (Result.ok_injective hsr)).1
            | inl s2 =>
              have hinjS := Prod.mk.inj (Result.ok_injective hsr)
              obtain ⟨_, rfl⟩ := hinjS
              obtain ⟨hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv⟩ := hRewLoopFrame remN _ s2 base.1 hs1
              obtain ⟨hNb, hNt, hNp⟩ := arena_drain_from_private_at_base hSameBase.2.2.2.1
                (by rw [hSameBase.1]; exact hBaseEq.1) hdn
              obtain ⟨hMb, hMt, hMp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.2.1
                (by rw [hSameBase.2.1, hMetaBaseLen]; exact hBaseEq.1) htm
              rw [hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv]
              exact ⟨hNb.trans hSameBase.1, hNt, hNp, hMb.trans hSameBase.2.1, hMt, hMp,
                hc0E, hc1E, hc2E, hv0E, hc3⟩
    obtain ⟨hNb, hNt, hNp, hMb, hMt, hMp, hScE, hAcE, hBcE, hValE, hRet⟩ := hStoragePost
    have hLb0 : al1.base = t0.u.levels.base := hLb.trans hSameBase.2.2.1
    have hln' : arenaLen s'.nodes = arenaLen t0.scope.nodes := by
      simp [arenaLen, hNb, hNt, htail0.1]
    have hlm' : arenaLen s'.«meta» = arenaLen t0.scope.«meta» := by
      simp [arenaLen, hMb, hMt, htail0.2.1]
    have hll' : arenaLen al1 = arenaLen t0.u.levels := by
      simp [arenaLen, hLb0, hLt, htail0.2.2]
    have hwn' : InMemoryArenaWF s'.nodes :=
      ⟨by rw [hNb]; exact hok0.terms.nodesWF.unpacked, by rw [hNb]; exact hok0.terms.nodesWF.baseLen,
       by rw [hln']; exact hok0.terms.nodesWF.bounded⟩
    have hwm' : InMemoryArenaWF s'.«meta» :=
      ⟨by rw [hMb]; exact hok0.terms.metasWF.unpacked, by rw [hMb]; exact hok0.terms.metasWF.baseLen,
       by rw [hlm']; exact hok0.terms.metasWF.bounded⟩
    have hwl' : InMemoryArenaWF al1 :=
      ⟨by rw [hLb0]; exact hlw0.mem.unpacked, by rw [hLb0]; exact hlw0.mem.baseLen,
       by rw [hll']; exact hlw0.mem.bounded⟩
    have hcn' : ∀ k, arenaCell s'.nodes k = arenaCell t0.scope.nodes k := fun k => by
      rw [arenaCell_eq_append hwn', arenaCell_eq_append hok0.terms.nodesWF]
      simp [hNb, hNt, htail0.1]
    have hcm' : ∀ k, arenaCell s'.«meta» k = arenaCell t0.scope.«meta» k := fun k => by
      rw [arenaCell_eq_append hwm', arenaCell_eq_append hok0.terms.metasWF]
      simp [hMb, hMt, htail0.2.1]
    have hcl' : ∀ k, arenaCell al1 k = arenaCell t0.u.levels k := fun k => by
      rw [arenaCell_eq_append hwl', arenaCell_eq_append hlw0.mem]
      simp [hLb0, hLt, htail0.2.2]
    have hlw' : LevelArenaWF al1 := levelArenaWF_of_cells_eq hlw0 hwl' hcl'
    have hFreeNames' : FreeNamesOK s' := by
      obtain ⟨outC, houtEq, houtLu⟩ := cache_retain_below_order_indep tVal.scope.free_names base.1
      rw [hRet] at houtEq
      cases Result.ok_injective houtEq
      have hSameBelow : ∀ k, k < base.1.val → arenaCell tVal.scope.nodes k = arenaCell t0.scope.nodes k := by
        intro k hk
        rw [arenaCell_eq_append hokVal.terms.nodesWF, arenaCell_eq_append hok0.terms.nodesWF]
        rw [hSameBase.1, htail0.1, List.append_nil]
        have hlt : k < (alloc.sync.Arc.deref t0.scope.nodes.base).values.val.length := by
          simp only [alloc.sync.Arc.deref] at hBaseEq ⊢
          rw [← hok0.terms.nodesWF.baseLen, ← hBaseEq.1]; exact hk
        exact List.getElem?_append_left hlt
      constructor
      · intro v idx ⟨k, hk, hl⟩
        rw [houtLu k] at hl
        cases h0 : tVal.scope.free_names.data.contents.lookup k with
        | none => simp only [h0] at hl; cases hl
        | some v0 =>
          simp only [h0] at hl
          split at hl
          · rename_i hlt
            cases Option.some.inj hl
            have hnd := hokVal.freeNames.sound v idx ⟨k, hk, h0⟩
            rw [hSameBelow idx.val hlt] at hnd
            rw [hcn']; exact hnd
          · cases hl
      · intro e v hce
        rw [hcn'] at hce
        have hlt : e.val < base.1.val := by
          have h1 := arenaCell_some_lt hok0.terms.nodesWF hce
          simp only [arenaLen, htail0.1, List.length_nil, Nat.add_zero] at h1
          simp only [alloc.sync.Arc.deref] at hBaseEq
          rw [← hBaseEq.1] at h1
          exact h1
        have hceVal : arenaCell tVal.scope.nodes e.val = some (.Free v) := by
          rw [hSameBelow e.val hlt]; exact hce
        obtain ⟨k, hk, hl⟩ := hokVal.freeNames.complete e v hceVal
        refine ⟨k, hk, ?_⟩
        rw [houtLu k, hl]
        simp [hlt]
    have hok' : StoreOK al1 s' :=
      { terms := arenasOK_of_cells_eq hok0.terms hwl' hwn' hwm' hll' hln' hlm' hcl' hcn' hcm'
        freeNames := hFreeNames'
        abstracts := fun _ _ _ _ hch => (cache_has_of_empty hAcE hch).elim
        substs := fun _ _ _ _ hch => (cache_has_of_empty hScE hch).elim
        blocks := fun _ _ _ hch => (cache_has_of_empty hBcE hch).elim
        values := fun _ hmem => by rw [hValE] at hmem; cases hmem }
    let tOut : term.Terms :=
      { scope := s', u := { levels := al1, map := im' },
        instantiated := hm', instance_params := vp', instance_levels := vl' }
    have hinst' : InstOK tOut := by
      refine ⟨[], by simp [tOut, hvlE], fun e r hl => ?_⟩
      simp [tOut, KernelModel.FiniteMap.lookup, hhmE] at hl
    exact ⟨hok', hlw', hinst', hNb, hMb, hLb0, hNp, hMp, hLp, hNt, hMt, hLt, hcn', hcm', hcl'⟩

end Layered.Check
