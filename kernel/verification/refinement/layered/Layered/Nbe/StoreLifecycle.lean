import Layered.Nbe.TableClearable
import Layered.Nbe.IdIndex
import Layered.Nbe.LossyTable
import Layered.Nbe.Reads

/-!
# NBE Store Lifecycle: `StoreClearable`, `init`, `default`, `clear`, `for_context`, `new_local_context`

Route-independent lifecycle proofs for `nbe.Store` at pin `9f5a5d8b4d` (`src/nbe.rs:446-704`):
- `StoreClearable`: every `table.Table` (all 17 scalar tables + 6 array tables in
  `equal`/`unequal`/`incongruent`), both `EnvIndex`es (`frame_ids`, `extended`),
  `NeuIndex` (`neus`), and `Lossy` (`insts`) satisfy their clearability invariants;
- `StoreCachesEmpty` & `StorePostInit`: post-`init` state of every table, index, arena,
  and cache map;
- `store_init_spec`, `store_default_spec`, `store_clear_spec` (retaining `signatures`,
  `native`, and `generation`), `store_for_context_spec` (the generation barrier at
  `nbe.rs:659-665`), and `store_new_local_context_spec` (bumping `context` and clearing
  `insts` while preserving `StoreClearable` and `StoreExtends`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-- Every clearable table, open-addressing index, and epoch-cleared lossy table in `s`
satisfies its physical clearability invariant. -/
structure StoreClearable (s : nbe.Store) : Prop where
  imported : TableClearable s.imported
  frame_ids : IdIndexReady s.frame_ids
  sparse_keys : TableClearable s.sparse_keys
  complete_envs : TableClearable s.complete_envs
  list1 : TableClearable s.list1
  list2 : TableClearable s.list2
  neus : IdIndexReady s.neus
  heads : TableClearable s.heads
  vars : TableClearable s.vars
  insts : LossyReady s.insts
  sorts : TableClearable s.sorts
  extended : IdIndexReady s.extended
  subst_ids : TableClearable s.subst_ids
  subst_levels : TableClearable s.subst_levels
  subst_lists : TableClearable s.subst_lists
  eval : TableClearable s.eval
  consts : TableClearable s.consts
  const_infer : TableClearable s.const_infer
  const_lists : TableClearable s.const_lists
  const_subst_lists : TableClearable s.const_subst_lists
  infer : TableClearable s.infer
  checked : TableClearable s.checked
  equal0 : TableClearable s.equal.val[0]
  equal1 : TableClearable s.equal.val[1]
  unequal0 : TableClearable s.unequal.val[0]
  unequal1 : TableClearable s.unequal.val[1]
  incongruent0 : TableClearable s.incongruent.val[0]
  incongruent1 : TableClearable s.incongruent.val[1]
  valsBound : s.vals.val.length ≤ U32.max
  envsBound : s.envs.val.length ≤ U32.max
  listsBound : s.lists.val.length ≤ U32.max
  substsBound : s.substs.val.length ≤ U32.max
  initialized : s.spines.val ≠ [] → s.vals.val ≠ [] ∧ s.envs.val ≠ []

theorem StoreClearable.set_val {s : nbe.Store} {i : Usize} {slot : nbe.Slot}
    (h : StoreClearable s) : StoreClearable { s with vals := s.vals.set i slot } :=
  { h with
    valsBound := by simpa [alloc.vec.Vec.set_val_eq] using h.valsBound
    initialized := fun hs => by
      obtain ⟨nonempty, envs⟩ := h.initialized hs
      refine ⟨?_, envs⟩
      intro empty
      have size := congrArg List.length empty
      simp [alloc.vec.Vec.set_val_eq] at size
      exact nonempty size }

/-- Every cache table, index, and clearable map in `s` is empty (leaving `signatures`,
`native`, `generation`, and `list_ids` explicit). -/
structure StoreCachesEmpty (s : nbe.Store) : Prop where
  level_eqs : s.level_eqs.contents.entries = []
  imported : ∀ k v, ¬ TableHas s.imported k v
  frame_ids : ∀ h, ¬ EnvIndexHas s.frame_ids h
  exact_vars : s.exact_vars.contents.entries = []
  sparse_envs : s.sparse_envs.contents.entries = []
  sparse_keys : ∀ k v, ¬ TableHas s.sparse_keys k v
  complete_envs : ∀ k v, ¬ TableHas s.complete_envs k v
  sparse_bytes : s.sparse_bytes = 0#usize
  list1 : ∀ k v, ¬ TableHas s.list1 k v
  list2 : ∀ k v, ¬ TableHas s.list2 k v
  nat_ids : s.nat_ids.contents.entries = []
  neus : ∀ h, ¬ NeuIndexHas s.neus h
  heads : ∀ k v, ¬ TableHas s.heads k v
  vars : ∀ k v, ¬ TableHas s.vars k v
  insts : ∀ k v, ¬ LossyHas s.insts k v
  sorts : ∀ k v, ¬ TableHas s.sorts k v
  prop_val : s.prop_val = nbe.UNUSED
  extended : ∀ h, ¬ EnvIndexHas s.extended h
  subst_ids : ∀ k v, ¬ TableHas s.subst_ids k v
  local_ids : s.local_ids.contents.entries = []
  context : s.context = 0#u32
  literals : s.literals.contents.entries = []
  subst_levels : ∀ k v, ¬ TableHas s.subst_levels k v
  subst_lists : ∀ k v, ¬ TableHas s.subst_lists k v
  eval : ∀ k v, ¬ TableHas s.eval k v
  consts : ∀ k v, ¬ TableHas s.consts k v
  const_infer : ∀ k v, ¬ TableHas s.const_infer k v
  const_lists : ∀ k v, ¬ TableHas s.const_lists k v
  const_subst_lists : ∀ k v, ¬ TableHas s.const_subst_lists k v
  const_types : s.const_types.contents.entries = []
  unfolded : s.unfolded.contents.entries = []
  rules : s.rules.contents.entries = []
  infer : ∀ k v, ¬ TableHas s.infer k v
  types : s.types.contents.entries = []
  checked : ∀ k v, ¬ TableHas s.checked k v
  props : s.props.contents.entries = []
  closed : s.closed.val = []
  equal0 : ∀ k v, ¬ TableHas s.equal.val[0] k v
  equal1 : ∀ k v, ¬ TableHas s.equal.val[1] k v
  unequal0 : ∀ k v, ¬ TableHas s.unequal.val[0] k v
  unequal1 : ∀ k v, ¬ TableHas s.unequal.val[1] k v
  incongruent0 : ∀ k v, ¬ TableHas s.incongruent.val[0] k v
  incongruent1 : ∀ k v, ¬ TableHas s.incongruent.val[1] k v
  scopes : s.scopes.contents.entries = []
  last_scope_id : s.last_scope.2.2.2 = 0#u32

/-- Canonical root environment node pushed at index `0` by `nbe.Store.init`. -/
def rootEnvNode : nbe.EnvNode :=
  { parent := nbe.ROOT, value := 0#u32, len := 0#u32, subst := nbe.NONE,
    link := nbe.ROOT, pruned := nbe.ROOT, presence := 0#u64 }

/-- Canonical empty slice pushed at index `0` of `s.lists` by `nbe.Store.init`. -/
def emptyU32Slice : Slice Std.U32 :=
  Std.Array.to_slice (Std.Array.empty Std.U32 : Array Std.U32 0#usize)

/-- Full structural post-condition of `nbe.Store.init` (and hence `default` and `clear`). -/
structure StorePostInit (s : nbe.Store) : Prop where
  clearable : StoreClearable s
  empty : StoreCachesEmpty s
  vals : s.vals.val = [{ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE }]
  spines : s.spines.val = [{ start := 0#u32, len := 0#u32 }]
  spine_args : s.spine_args.val = []
  envs : s.envs.val = [rootEnvNode]
  frame_values : s.frame_values.val = []
  lists : s.lists.val = [emptyU32Slice]
  nats : s.nats.val = []
  substs : s.substs.val = []
  locals : s.locals.val = []
  list_ids_empty_only : ∀ k v, (k, v) ∈ s.list_ids.contents.entries → k = emptyU32Slice ∧ v = 0#u32

theorem StorePostInit.withGeneration {s : nbe.Store} (h : StorePostInit s) (g : Option Std.U64) :
    StorePostInit { s with generation := g } := by
  cases h with
  | mk hcl hemp hvals hspines hsa henvs hfv hlists hnats hsubsts hlocals hlids =>
    exact ⟨by cases hcl; constructor <;> assumption,
      by cases hemp; constructor <;> assumption,
      hvals, hspines, hsa, henvs, hfv, hlists, hnats, hsubsts, hlocals, hlids⟩

private theorem vec_push_nil {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (hnil : v.val = []) (hp : alloc.vec.Vec.push v x = ok v') :
    v'.val = [x] := by
  have hsp := alloc.vec.Vec.push_spec v x
  rw [hp, WP.spec_ok] at hsp
  have hlt : v.val.length < Usize.max := by
    have hbits := System.Platform.numBits_eq
    rcases hbits with hbits | hbits <;>
      simp [hnil, Usize.max, Usize.numBits, UScalarTy.numBits, hbits]
  simpa [hnil] using hsp hlt

private theorem hashmap_insert_empty_entries {K V S A H : Type}
    {eqI : core.cmp.Eq K} {hashI : core.hash.Hash K} {bhI : core.hash.BuildHasher S H}
    {m m' : std.collections.hash.map.HashMap K V S A} {old : Option V} {k : K} {v : V}
    (hemp : m.contents.entries = [])
    (hins : std.collections.hash.map.HashMap.insert eqI hashI bhI m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → k' = k ∧ v' = v := by
  unfold std.collections.hash.map.HashMap.insert at hins
  rw [hemp] at hins
  simp only [KernelModel.FiniteMap.search, bind_ok] at hins
  obtain ⟨m'', hm'', hok⟩ := bind_eq_ok hins
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  unfold KernelModel.withContents at hm''
  split at hm''
  · cases Result.ok_injective hm''
    intro k' v' hmem
    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, hemp,
      List.filter_nil, List.mem_singleton, Prod.mk.injEq] at hmem
    exact hmem
  · exact absurd hm'' (by simp)

/-- `nbe.Store.init` initializes the four sentinel arenas and `list_ids` while preserving
all other fields (`signatures`, `native`, `generation`, and all cache tables). -/
theorem store_init_spec {s s' : nbe.Store}
    (hcl : StoreClearable s) (hemp : StoreCachesEmpty s)
    (hvals : s.vals.val = []) (hspines : s.spines.val = [])
    (hsa : s.spine_args.val = []) (henvs : s.envs.val = [])
    (hfv : s.frame_values.val = []) (hlists : s.lists.val = [])
    (hnats : s.nats.val = []) (hsubsts : s.substs.val = [])
    (hlocals : s.locals.val = []) (hlids : s.list_ids.contents.entries = [])
    (h : nbe.Store.init s = ok s') :
    StorePostInit s' ∧
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, hm⟩, hhm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨⟨?_,
    by cases hemp; constructor <;> assumption,
    vec_push_nil hvals hv, vec_push_nil hspines hv1, hsa,
    vec_push_nil henvs hv2, hfv, vec_push_nil hlists hv3, hnats, hsubsts, hlocals,
    hashmap_insert_empty_entries hlids hhm⟩, rfl, rfl, rfl⟩
  cases hcl
  constructor <;> first | assumption | simp [vec_push_nil hvals hv, vec_push_nil henvs hv2,
    vec_push_nil hlists hv3, U32.max, U32.numBits]

private theorem array2_default_tables {a : Array (table.Table Unit) 2#usize}
    (h : core.default.DefaultArray.default 2#usize
      (table.Table.Insts.CoreDefaultDefault (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault) = ok a) :
    (TableClearable a.val[0] ∧ ∀ k v, ¬ TableHas a.val[0] k v) ∧
    (TableClearable a.val[1] ∧ ∀ k v, ¬ TableHas a.val[1] k v) := by
  unfold core.default.DefaultArray.default at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hcl : TableClearable t := TableClearable.default (C := BuiltinCopy Unit) ht
  have hemp : ∀ k v, ¬ TableHas t k v := table_default_empty (C := BuiltinCopy Unit) ht
  simp only [Array.repeat]
  exact ⟨⟨hcl, hemp⟩, ⟨hcl, hemp⟩⟩

private theorem array2_clear_tables {a a' : Array (table.Table Unit) 2#usize}
    {t0 t0' t1 t1' : table.Table Unit} {b0 b1}
    (h0 : TableClearable a.val[0]) (h1 : TableClearable a.val[1])
    (hm0 : Array.index_mut_usize a 0#usize = ok (t0, b0))
    (hc0 : table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t0 = ok t0')
    (hm1 : Array.index_mut_usize (b0 t0') 1#usize = ok (t1, b1))
    (hc1 : table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t1 = ok t1')
    (heq : b1 t1' = a') :
    (TableClearable a'.val[0] ∧ ∀ k v, ¬ TableHas a'.val[0] k v) ∧
    (TableClearable a'.val[1] ∧ ∀ k v, ¬ TableHas a'.val[1] k v) := by
  subst heq
  have hlen : a.val.length = 2 := a.property
  have hsp0 := Array.index_mut_usize_spec a 0#usize (by simp [hlen])
  rw [hm0, WP.spec_ok] at hsp0
  obtain ⟨ht0, hb0⟩ := hsp0
  have hsp1 := Array.index_mut_usize_spec (b0 t0') 1#usize (by simp [(b0 t0').property])
  rw [hm1, WP.spec_ok] at hsp1
  obtain ⟨ht1, hb1⟩ := hsp1
  have ht0' : t0 = a.val[0] := ht0
  have hb0' : (b0 t0').val = a.val.set 0 t0' := by rw [hb0]; simp
  have ht1' : t1 = a.val[1] := by
    rw [ht1]
    have : (b0 t0').val[1] = (a.val.set 0 t0')[1]'(by simp [hlen]) := by simp [hb0']
    simpa [hlen] using this
  subst ht0'; subst ht1'
  have hcl0 := h0.clear hc0
  have hemp0 := table_clear_empty h0 hc0
  have hcl1 := h1.clear hc1
  have hemp1 := table_clear_empty h1 hc1
  have hval' : (b1 t1').val = (a.val.set 0 t0').set 1 t1' := by
    rw [hb1]; simp [hb0']
  have hget0 : (b1 t1').val[0] = t0' := by
    have : (b1 t1').val[0] = ((a.val.set 0 t0').set 1 t1')[0]'(by simp [hlen]) := by simp [hval']
    simpa [hlen] using this
  have hget1 : (b1 t1').val[1] = t1' := by
    have : (b1 t1').val[1] = ((a.val.set 0 t0').set 1 t1')[1]'(by simp [hlen]) := by simp [hval']
    simpa [hlen] using this
  rw [hget0, hget1]
  exact ⟨⟨hcl0, hemp0⟩, ⟨hcl1, hemp1⟩⟩

/-- `nbe.Store.default` produces a `StorePostInit` store with empty `signatures`, empty `native`,
and `generation = none`. -/
theorem store_default_spec {s : nbe.Store}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) :
    StorePostInit s ∧
    s.signatures.contents.entries = [] ∧ s.native.contents.entries = [] ∧ s.generation = none := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, hLevelEqs, h⟩ := bind_eq_ok h
  obtain ⟨_, hImported, h⟩ := bind_eq_ok h
  obtain ⟨_, hVals, h⟩ := bind_eq_ok h
  obtain ⟨_, hSpines, h⟩ := bind_eq_ok h
  obtain ⟨_, hSpineArgs, h⟩ := bind_eq_ok h
  obtain ⟨_, hEnvs, h⟩ := bind_eq_ok h
  obtain ⟨_, hFrameValues, h⟩ := bind_eq_ok h
  obtain ⟨_, hFrameIds, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, hExactVars, h⟩ := bind_eq_ok h
  obtain ⟨_, hSparseEnvs, h⟩ := bind_eq_ok h
  obtain ⟨_, hSparseKeys, h⟩ := bind_eq_ok h
  obtain ⟨_, hCompleteEnvs, h⟩ := bind_eq_ok h
  obtain ⟨_, hLists, h⟩ := bind_eq_ok h
  obtain ⟨_, hList1, h⟩ := bind_eq_ok h
  obtain ⟨_, hList2, h⟩ := bind_eq_ok h
  obtain ⟨_, hListIds, h⟩ := bind_eq_ok h
  obtain ⟨_, hNats, h⟩ := bind_eq_ok h
  obtain ⟨_, hNatIds, h⟩ := bind_eq_ok h
  obtain ⟨_, hSubsts, h⟩ := bind_eq_ok h
  obtain ⟨_, hLocals, h⟩ := bind_eq_ok h
  obtain ⟨_, hNeus, h⟩ := bind_eq_ok h
  obtain ⟨_, hHeads, h⟩ := bind_eq_ok h
  obtain ⟨_, hVars, h⟩ := bind_eq_ok h
  obtain ⟨_, hInsts, h⟩ := bind_eq_ok h
  obtain ⟨_, hSorts, h⟩ := bind_eq_ok h
  obtain ⟨_, hExtended, h⟩ := bind_eq_ok h
  obtain ⟨_, hSubstIds, h⟩ := bind_eq_ok h
  obtain ⟨_, hLocalIds, h⟩ := bind_eq_ok h
  obtain ⟨_, hLiterals, h⟩ := bind_eq_ok h
  obtain ⟨_, hSubstLevels, h⟩ := bind_eq_ok h
  obtain ⟨_, hSubstLists, h⟩ := bind_eq_ok h
  obtain ⟨_, hEval, h⟩ := bind_eq_ok h
  obtain ⟨_, hConsts, h⟩ := bind_eq_ok h
  obtain ⟨_, hConstInfer, h⟩ := bind_eq_ok h
  obtain ⟨_, hConstLists, h⟩ := bind_eq_ok h
  obtain ⟨_, hConstSubstLists, h⟩ := bind_eq_ok h
  obtain ⟨_, hConstTypes, h⟩ := bind_eq_ok h
  obtain ⟨_, hUnfolded, h⟩ := bind_eq_ok h
  obtain ⟨_, hRules, h⟩ := bind_eq_ok h
  obtain ⟨_, hInfer, h⟩ := bind_eq_ok h
  obtain ⟨_, hTypes, h⟩ := bind_eq_ok h
  obtain ⟨_, hChecked, h⟩ := bind_eq_ok h
  obtain ⟨_, hProps, h⟩ := bind_eq_ok h
  obtain ⟨_, hClosed, h⟩ := bind_eq_ok h
  obtain ⟨_, hEqual, h⟩ := bind_eq_ok h
  obtain ⟨_, hUnequal, h⟩ := bind_eq_ok h
  obtain ⟨_, hIncongruent, h⟩ := bind_eq_ok h
  obtain ⟨_, hScopes, h⟩ := bind_eq_ok h
  obtain ⟨_, hNative, h⟩ := bind_eq_ok h
  obtain ⟨_, hSignatures, h⟩ := bind_eq_ok h
  have hdefVec : ∀ {α : Type} {x : alloc.vec.Vec α},
      alloc.vec.Vec.Insts.CoreDefaultDefault.default α = ok x → x.val = [] := by
    intro α x hx
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hx
    cases Result.ok_injective hx
    simp [alloc.vec.Vec.new]
  have hdefHm : ∀ {K V : Type} {x : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global},
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok x →
      x.contents.entries = [] := by
    intro K V x hx
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hx
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    rfl
  obtain ⟨hFrameIdsReady, hFrameIdsEmpty⟩ := id_index_default_empty envIdCodec hFrameIds
  obtain ⟨hExtendedReady, hExtendedEmpty⟩ := id_index_default_empty envIdCodec hExtended
  obtain ⟨hNeusReady, hNeusEmpty⟩ := id_index_default_empty vCodec hNeus
  obtain ⟨hInstsReady, hInstsEmpty⟩ := lossy_default_empty hInsts
  obtain ⟨⟨hEqual0Ready, hEqual0Empty⟩, ⟨hEqual1Ready, hEqual1Empty⟩⟩ := array2_default_tables hEqual
  obtain ⟨⟨hUnequal0Ready, hUnequal0Empty⟩, ⟨hUnequal1Ready, hUnequal1Empty⟩⟩ := array2_default_tables hUnequal
  obtain ⟨⟨hIncongruent0Ready, hIncongruent0Empty⟩, ⟨hIncongruent1Ready, hIncongruent1Empty⟩⟩ := array2_default_tables hIncongruent
  have hinit := store_init_spec
    ⟨TableClearable.default hImported, hFrameIdsReady, TableClearable.default hSparseKeys,
     TableClearable.default hCompleteEnvs, TableClearable.default hList1, TableClearable.default hList2, hNeusReady,
     TableClearable.default hHeads, TableClearable.default hVars, hInstsReady,
     TableClearable.default hSorts, hExtendedReady, TableClearable.default hSubstIds,
     TableClearable.default hSubstLevels, TableClearable.default hSubstLists, TableClearable.default hEval,
     TableClearable.default hConsts, TableClearable.default hConstInfer,
     TableClearable.default hConstLists, TableClearable.default hConstSubstLists,
     TableClearable.default hInfer, TableClearable.default hChecked, hEqual0Ready, hEqual1Ready,
     hUnequal0Ready, hUnequal1Ready, hIncongruent0Ready, hIncongruent1Ready, by simp [hdefVec hVals],
     by simp [hdefVec hEnvs], by simp [hdefVec hLists], by simp [hdefVec hSubsts],
     fun hs => (hs (hdefVec hSpines)).elim⟩
    ⟨hdefHm hLevelEqs, table_default_empty hImported, hFrameIdsEmpty, hdefHm hExactVars,
     hdefHm hSparseEnvs, table_default_empty hSparseKeys, table_default_empty hCompleteEnvs, rfl,
     table_default_empty hList1, table_default_empty hList2, hdefHm hNatIds, hNeusEmpty, table_default_empty hHeads,
     table_default_empty hVars, hInstsEmpty, table_default_empty hSorts, rfl, hExtendedEmpty,
     table_default_empty hSubstIds, hdefHm hLocalIds, rfl, hdefHm hLiterals,
     table_default_empty hSubstLevels, table_default_empty hSubstLists, table_default_empty hEval,
     table_default_empty hConsts, table_default_empty hConstInfer, table_default_empty hConstLists,
     table_default_empty hConstSubstLists, hdefHm hConstTypes, hdefHm hUnfolded, hdefHm hRules,
     table_default_empty hInfer, hdefHm hTypes, table_default_empty hChecked, hdefHm hProps,
     hdefVec hClosed, hEqual0Empty, hEqual1Empty, hUnequal0Empty, hUnequal1Empty, hIncongruent0Empty,
     hIncongruent1Empty, hdefHm hScopes, rfl⟩
    (hdefVec hVals) (hdefVec hSpines) (hdefVec hSpineArgs) (hdefVec hEnvs) (hdefVec hFrameValues)
    (hdefVec hLists) (hdefVec hNats) (hdefVec hSubsts) (hdefVec hLocals) (hdefHm hListIds) h
  exact ⟨hinit.1, hinit.2.1 ▸ hdefHm hSignatures, hinit.2.2.1 ▸ hdefHm hNative, hinit.2.2.2⟩

/-- `nbe.Store.clear` on a clearable store re-establishes `StorePostInit` while preserving
`signatures`, `native`, and `generation` verbatim (generation-scoped cache retention). -/
theorem store_clear_spec {s s' : nbe.Store} (hcl : StoreClearable s)
    (h : nbe.Store.clear s = ok s') :
    StorePostInit s' ∧
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.clear at h
  obtain ⟨u, _, h⟩ := bind_eq_ok h
  obtain ⟨level_eqs, hlevel_eqs, h⟩ := bind_eq_ok h
  obtain ⟨imported, himported, h⟩ := bind_eq_ok h
  obtain ⟨vals, hvals, h⟩ := bind_eq_ok h
  obtain ⟨spines, hspines, h⟩ := bind_eq_ok h
  obtain ⟨spine_args, hspine_args, h⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
  obtain ⟨frame_values, hframe_values, h⟩ := bind_eq_ok h
  obtain ⟨frame_ids, hframe_ids, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨exact_vars, hexact_vars, h⟩ := bind_eq_ok h
  obtain ⟨sparse_envs, hsparse_envs, h⟩ := bind_eq_ok h
  obtain ⟨sparse_keys, hsparse_keys, h⟩ := bind_eq_ok h
  obtain ⟨complete_envs, hcomplete_envs, h⟩ := bind_eq_ok h
  obtain ⟨lists, hlists, h⟩ := bind_eq_ok h
  obtain ⟨list1, hlist1, h⟩ := bind_eq_ok h
  obtain ⟨list2, hlist2, h⟩ := bind_eq_ok h
  obtain ⟨list_ids, hlist_ids, h⟩ := bind_eq_ok h
  obtain ⟨nats, hnats, h⟩ := bind_eq_ok h
  obtain ⟨nat_ids, hnat_ids, h⟩ := bind_eq_ok h
  obtain ⟨substs, hsubsts, h⟩ := bind_eq_ok h
  obtain ⟨locals, hlocals, h⟩ := bind_eq_ok h
  obtain ⟨neus, hneus, h⟩ := bind_eq_ok h
  obtain ⟨heads, hheads, h⟩ := bind_eq_ok h
  obtain ⟨vars, hvars, h⟩ := bind_eq_ok h
  obtain ⟨insts, hinsts, h⟩ := bind_eq_ok h
  obtain ⟨sorts, hsorts, h⟩ := bind_eq_ok h
  obtain ⟨extended, hextended, h⟩ := bind_eq_ok h
  obtain ⟨subst_ids, hsubst_ids, h⟩ := bind_eq_ok h
  obtain ⟨local_ids, hlocal_ids, h⟩ := bind_eq_ok h
  obtain ⟨literals, hliterals, h⟩ := bind_eq_ok h
  obtain ⟨subst_levels, hsubst_levels, h⟩ := bind_eq_ok h
  obtain ⟨subst_lists, hsubst_lists, h⟩ := bind_eq_ok h
  obtain ⟨eval, heval, h⟩ := bind_eq_ok h
  obtain ⟨consts, hconsts, h⟩ := bind_eq_ok h
  obtain ⟨const_infer, hconst_infer, h⟩ := bind_eq_ok h
  obtain ⟨const_lists, hconst_lists, h⟩ := bind_eq_ok h
  obtain ⟨const_subst_lists, hconst_subst_lists, h⟩ := bind_eq_ok h
  obtain ⟨const_types, hconst_types, h⟩ := bind_eq_ok h
  obtain ⟨unfolded, hunfolded, h⟩ := bind_eq_ok h
  obtain ⟨rules, hrules, h⟩ := bind_eq_ok h
  obtain ⟨infer, hinfer, h⟩ := bind_eq_ok h
  obtain ⟨types, htypes, h⟩ := bind_eq_ok h
  obtain ⟨checked, hchecked, h⟩ := bind_eq_ok h
  obtain ⟨props, hprops, h⟩ := bind_eq_ok h
  obtain ⟨closed, hclosed, h⟩ := bind_eq_ok h
  obtain ⟨⟨te0, be0⟩, hme0, h⟩ := bind_eq_ok h
  obtain ⟨te0', hce0, h⟩ := bind_eq_ok h
  obtain ⟨⟨te1, be1⟩, hme1, h⟩ := bind_eq_ok h
  obtain ⟨te1', hce1, h⟩ := bind_eq_ok h
  obtain ⟨⟨tu0, bu0⟩, hmu0, h⟩ := bind_eq_ok h
  obtain ⟨tu0', hcu0, h⟩ := bind_eq_ok h
  obtain ⟨⟨tu1, bu1⟩, hmu1, h⟩ := bind_eq_ok h
  obtain ⟨tu1', hcu1, h⟩ := bind_eq_ok h
  obtain ⟨⟨ti0, bi0⟩, hmi0, h⟩ := bind_eq_ok h
  obtain ⟨ti0', hci0, h⟩ := bind_eq_ok h
  obtain ⟨⟨ti1, bi1⟩, hmi1, h⟩ := bind_eq_ok h
  obtain ⟨ti1', hci1, h⟩ := bind_eq_ok h
  obtain ⟨scopes, hscopes, h⟩ := bind_eq_ok h
  rcases hls : s.last_scope with ⟨ls_v, ls_b, ls_b1, ls_id⟩
  rw [hls] at h
  dsimp only at h
  have hclVec : ∀ {α : Type} {x y : alloc.vec.Vec α},
      alloc.vec.Vec.clear alloc.alloc.Global x = ok y → y.val = [] := by
    intro α x y hxy
    unfold alloc.vec.Vec.clear at hxy
    cases Result.ok_injective hxy
    simp [alloc.vec.Vec.new]
  have hclHm : ∀ {K V S A : Type} {x y : std.collections.hash.map.HashMap K V S A},
      std.collections.hash.map.HashMap.clear x = ok y → y.contents.entries = [] := by
    intro K V S A x y hxy
    unfold std.collections.hash.map.HashMap.clear at hxy
    cases Result.ok_injective hxy
    rfl
  obtain ⟨hfiR, hfiE⟩ := id_index_clear_empty envIdCodec hcl.frame_ids hframe_ids
  obtain ⟨hextR, hextE⟩ := id_index_clear_empty envIdCodec hcl.extended hextended
  obtain ⟨hneuR, hneuE⟩ := id_index_clear_empty vCodec hcl.neus hneus
  obtain ⟨hinstR, hinstE⟩ := lossy_clear_empty hcl.insts hinsts
  obtain ⟨⟨he0R, he0E⟩, ⟨he1R, he1E⟩⟩ :=
    array2_clear_tables hcl.equal0 hcl.equal1 hme0 hce0 hme1 hce1 rfl
  obtain ⟨⟨hu0R, hu0E⟩, ⟨hu1R, hu1E⟩⟩ :=
    array2_clear_tables hcl.unequal0 hcl.unequal1 hmu0 hcu0 hmu1 hcu1 rfl
  obtain ⟨⟨hi0R, hi0E⟩, ⟨hi1R, hi1E⟩⟩ :=
    array2_clear_tables hcl.incongruent0 hcl.incongruent1 hmi0 hci0 hmi1 hci1 rfl
  have hres := store_init_spec
    ⟨hcl.imported.clear himported, hfiR, hcl.sparse_keys.clear hsparse_keys,
     hcl.complete_envs.clear hcomplete_envs, hcl.list1.clear hlist1, hcl.list2.clear hlist2,
     hneuR, hcl.heads.clear hheads, hcl.vars.clear hvars, hinstR,
     hcl.sorts.clear hsorts, hextR, hcl.subst_ids.clear hsubst_ids,
     hcl.subst_levels.clear hsubst_levels, hcl.subst_lists.clear hsubst_lists,
     hcl.eval.clear heval, hcl.consts.clear hconsts, hcl.const_infer.clear hconst_infer,
     hcl.const_lists.clear hconst_lists, hcl.const_subst_lists.clear hconst_subst_lists,
     hcl.infer.clear hinfer, hcl.checked.clear hchecked,
     he0R, he1R, hu0R, hu1R, hi0R, hi1R,
     by simp [hclVec hvals], by simp [hclVec henvs], by simp [hclVec hlists],
     by simp [hclVec hsubsts], fun h => (h (hclVec hspines)).elim⟩
    ⟨hclHm hlevel_eqs, table_clear_empty hcl.imported himported, hfiE,
     hclHm hexact_vars, hclHm hsparse_envs,
     table_clear_empty hcl.sparse_keys hsparse_keys,
     table_clear_empty hcl.complete_envs hcomplete_envs, rfl,
     table_clear_empty hcl.list1 hlist1, table_clear_empty hcl.list2 hlist2,
     hclHm hnat_ids, hneuE, table_clear_empty hcl.heads hheads,
     table_clear_empty hcl.vars hvars, hinstE, table_clear_empty hcl.sorts hsorts,
     rfl, hextE, table_clear_empty hcl.subst_ids hsubst_ids, hclHm hlocal_ids, rfl,
     hclHm hliterals, table_clear_empty hcl.subst_levels hsubst_levels,
     table_clear_empty hcl.subst_lists hsubst_lists,
     table_clear_empty hcl.eval heval, table_clear_empty hcl.consts hconsts,
     table_clear_empty hcl.const_infer hconst_infer,
     table_clear_empty hcl.const_lists hconst_lists,
     table_clear_empty hcl.const_subst_lists hconst_subst_lists,
     hclHm hconst_types, hclHm hunfolded, hclHm hrules,
     table_clear_empty hcl.infer hinfer, hclHm htypes,
     table_clear_empty hcl.checked hchecked, hclHm hprops,
     hclVec hclosed, he0E, he1E, hu0E, hu1E, hi0E, hi1E, hclHm hscopes, rfl⟩
    (hclVec hvals) (hclVec hspines) (hclVec hspine_args) (hclVec henvs) (hclVec hframe_values)
    (hclVec hlists) (hclVec hnats) (hclVec hsubsts) (hclVec hlocals) (hclHm hlist_ids) h
  exact hres

private theorem option_name_eq (x y : Option U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y =
      ok (decide (x = y)) := by
  cases x <;> cases y <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      liftFun2, core.cmp.impls.PartialEqU32.eq]

private theorem and_then_decide (p q : Prop) [Decidable p] [Decidable q] :
    (if p then ok (decide q) else ok false) = ok (decide (p ∧ q)) := by
  by_cases hp : p <;> simp [hp]

/-- The extracted cache-key comparison examines every field of the resolved builtins. -/
theorem verdict_known_eq (a b : nbe.Known) :
    nbe.Known.Insts.CoreCmpPartialEqKnown.eq a b =
      ok (@decide (a = b) (Classical.propDecidable _)) := by
  classical
  cases a
  cases b
  simp only [nbe.Known.Insts.CoreCmpPartialEqKnown.eq, option_name_eq, bind_ok,
    decide_eq_true_eq, and_then_decide, nbe.Known.mk.injEq]

theorem keep_verdicts_for_spec (s : nbe.Store) (k : nbe.Known) :
    nbe.Store.keep_verdicts_for s k =
      @ite _ (s.verdict_known = k) (Classical.propDecidable _) (ok s)
        (do let vs ← std.collections.hash.map.HashMap.clear s.native
            ok { s with native := vs, verdict_known := k }) := by
  classical
  unfold nbe.Store.keep_verdicts_for core.cmp.PartialEq.ne.trait_default
  change (do let b ← (do let same ← nbe.Known.Insts.CoreCmpPartialEqKnown.eq s.verdict_known k
                         ok (!same))
             if b then _ else _) = _
  rw [verdict_known_eq]
  by_cases hk : s.verdict_known = k <;> simp [hk]

/-- The key selects the native map independently of the generation that selected the value store. -/
theorem store_for_context_spec {s s' : nbe.Store} {ctx : synthetic.Context}
    (h : nbe.Store.for_context s ctx = ok s') :
    ∃ k base vs, synthetic.Context.impl.known ctx = ok k ∧
      ((s.generation = none ∨ s.generation = some ctx.generation) → base = s) ∧
      (∀ g, s.generation = some g → g ≠ ctx.generation →
        ∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = ok fresh ∧
          base = { fresh with native := s.native, verdict_known := s.verdict_known }) ∧
      (s.verdict_known = k → vs = s.native) ∧
      (s.verdict_known ≠ k → std.collections.hash.map.HashMap.clear s.native = ok vs) ∧
      s' = { base with native := vs, generation := some ctx.generation, verdict_known := k } := by
  classical
  suffices hbase : ∃ base, ((s.generation = none ∨ s.generation = some ctx.generation) → base = s) ∧
      (∀ g, s.generation = some g → g ≠ ctx.generation →
        ∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = ok fresh ∧
          base = { fresh with native := s.native, verdict_known := s.verdict_known }) ∧
      base.native = s.native ∧ base.verdict_known = s.verdict_known ∧
      (do let k ← synthetic.Context.impl.known ctx
          let out ← nbe.Store.keep_verdicts_for base k
          ok { out with generation := some ctx.generation }) = ok s' by
    obtain ⟨base, same, reset, hn, hk, tail⟩ := hbase
    obtain ⟨k, hctx, tail⟩ := bind_eq_ok tail
    obtain ⟨out, hout, tail⟩ := bind_eq_ok tail
    cases Result.ok_injective tail
    rw [keep_verdicts_for_spec, hk] at hout
    by_cases eq : s.verdict_known = k
    · simp only [eq, ↓reduceIte] at hout
      cases Result.ok_injective hout
      exact ⟨k, base, base.native, hctx, same, reset, fun _ => hn, fun ne => (ne eq).elim,
        by rw [← eq, ← hk]⟩
    · simp only [ite_eq_right eq] at hout
      obtain ⟨vs, hm, hout⟩ := bind_eq_ok hout
      cases Result.ok_injective hout
      exact ⟨k, base, vs, hctx, same, reset, fun he => (eq he).elim, fun _ => hn ▸ hm, rfl⟩
  unfold nbe.Store.for_context at h
  obtain ⟨changed, hc, h⟩ := bind_eq_ok h
  unfold core.option.Option.is_some_and at hc
  by_cases retained : s.generation = none ∨ s.generation = some ctx.generation
  · have noChange : changed = false := by
      rcases retained with hg | hg <;> rw [hg] at hc
      · exact (Result.ok_injective hc).symm
      · simpa [nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool,
          nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once] using
          (Result.ok_injective hc).symm
    subst changed
    refine ⟨s, fun _ => rfl, ?_, rfl, rfl, h⟩
    intro g hg hne
    rcases retained with he | he <;> rw [hg] at he
    · cases he
    · exact (hne (Option.some.inj he)).elim
  · cases hg : s.generation with
    | none => exact (retained (.inl hg)).elim
    | some g =>
      have hne : g ≠ ctx.generation := fun he => retained (.inr (he ▸ hg))
      rw [hg] at hc
      unfold nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
        nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once at hc
      cases Result.ok_injective hc
      simp only [bne_iff_ne, ite_eq_left hne] at h
      obtain ⟨⟨map, _⟩, htake, h⟩ := bind_eq_ok h
      unfold core.mem.take at htake
      obtain ⟨_, _, htake⟩ := bind_eq_ok htake
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htake)
      obtain ⟨fresh, hf, h⟩ := bind_eq_ok h
      exact ⟨_, fun hd => (retained (hg ▸ hd)).elim, fun _ _ _ => ⟨fresh, hf, rfl⟩, rfl, rfl, h⟩

/-- `nbe.Store.new_local_context` bumps `context` by 1 and clears `insts`, preserving
`StoreClearable`, `StoreExtends` on every reading, `signatures`, `native`, and `generation`. -/
theorem store_new_local_context_spec {s s' : nbe.Store} (hcl : StoreClearable s)
    (h : nbe.Store.new_local_context s = ok s') :
    StoreClearable s' ∧
    (∀ k v, ¬ LossyHas s'.insts k v) ∧
    s'.context.val = s.context.val + 1 ∧
    (∀ env, StoreExtends ⟨s, env⟩ ⟨s', env⟩) ∧
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.new_local_context at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hlR, hlE⟩ := lossy_clear_empty hcl.insts hl
  have hadd : i.val = s.context.val + 1 := by
    simpa using Leap.Refinement.Models.uscalar_checked_add_expect_val hi
  refine ⟨{ hcl with insts := hlR }, hlE, hadd, fun env => ?_, rfl, rfl, rfl⟩
  exact ⟨fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx,
    fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx,
    fun _ _ hx => hx, fun _ _ hx => hx⟩

#print axioms store_new_local_context_spec

end Layered.Nbe
