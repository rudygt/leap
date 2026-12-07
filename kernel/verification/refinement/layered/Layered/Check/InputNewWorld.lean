import Layered.Check.DeclStreamSoundness
import Layered.Check.CheckSoundness

/-! # Logical world of a fresh input -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable denoteCoord ExprDenotes fixedSpellings
   litC litN)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

private theorem arena_default_wf' {α : Type} {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    InMemoryArenaWF a ∧ Leap.EndStatement.arenaLen a = 0 ∧
      ∀ i, Leap.EndStatement.arenaCell a i = none := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  have hlen : Leap.EndStatement.arenaLen {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } = 0 := by
    simp [Leap.EndStatement.arenaLen, alloc.sync.Arc.new, alloc.vec.Vec.new]
  have hwf : InMemoryArenaWF {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } :=
    ⟨rfl, by simp [alloc.sync.Arc.new, alloc.vec.Vec.new], by rw [hlen]; omega⟩
  refine ⟨hwf, hlen, fun i => ?_⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.sync.Arc.new, alloc.vec.Vec.new]

/-- Exact cell characterization of `term.Universes.default`: slot `0` holds `Univ::Zero` and all
other slots are `none`. -/
theorem universes_default_cells {u : term.Universes}
    (h : term.Universes.Insts.CoreDefaultDefault.default = Result.ok u) :
    ∀ k : Nat, Leap.EndStatement.arenaCell u.levels k = inputNewSrcLevels k := by
  unfold term.Universes.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, u'⟩, hlv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hwA, hlenA, hcellA⟩ := arena_default_wf' ha
  unfold term.Universes.level at hlv
  obtain ⟨⟨o, a1, m1⟩, hint, hlv⟩ := bind_eq_ok hlv
  obtain ⟨i1, hi1, hlv⟩ := bind_eq_ok hlv
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hlv)
  cases o with
  | none =>
    unfold core.option.Option.expect at hi1
    simp at hi1
  | some idx =>
    unfold verified_level_store.intern at hint
    obtain ⟨length, -, hint⟩ := bind_eq_ok hint
    obtain ⟨b, hb, hint⟩ := bind_eq_ok hint
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hint
      obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint)
      cases hno
    | true =>
      simp only [↓reduceIte] at hint
      obtain ⟨o0, _, hint⟩ := bind_eq_ok hint
      obtain ⟨s, hs, hint⟩ := bind_eq_ok hint
      have hsInl : s = .inl () := by
        cases o0 with
        | none => cases Result.ok_injective hs; rfl
        | some j =>
          simp only [lift, bind_ok] at hs
          obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
          cases o1 with
          | none => simp only [bind_ok] at hs; cases Result.ok_injective hs; rfl
          | some old =>
            have hcell := arena_try_get ho1 hwA
            rw [hcellA] at hcell; cases hcell
      subst hsInl
      dsimp only at hint
      split at hint
      · obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint); cases hno
      · simp only [lift, bind_ok] at hint
        split at hint
        · obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint); cases hno
        · obtain ⟨a2, hpush, hint⟩ := bind_eq_ok hint
          obtain ⟨m2, _, hint⟩ := bind_eq_ok hint
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hint)
          have hbound : Leap.EndStatement.arenaLen a < Usize.max := by rw [hlenA]; scalar_tac
          obtain ⟨_, _, hzero, hother⟩ := level_arena_push_spec hwA hbound hpush
          intro k
          by_cases hk : k = 0
          · subst hk
            simp only [inputNewSrcLevels, ↓reduceIte]
            simpa [hlenA] using hzero
          · simp only [inputNewSrcLevels, hk, ↓reduceIte]
            cases hc : Leap.EndStatement.arenaCell a1 k with
            | none => rfl
            | some nd =>
              rcases hother k nd hc with ⟨hk0, _⟩ | hprev
              · rw [hlenA] at hk0; exact absurd hk0 hk
              · rw [hcellA] at hprev; cases hprev

private theorem array_repeat_index_usize {α : Type} {n idx : Usize} {x res : α}
    (h : Array.index_usize (Array.repeat n x) idx = Result.ok res) :
    res = x := by
  have hget : (Array.repeat n x).val[idx.val]? = some res := by
    unfold Array.index_usize at h
    split at h
    · simp at h
    · rename_i v hv
      cases Result.ok_injective h
      exact hv
  have hrep : (Array.repeat n x).val = List.replicate n.val x := by
    simp [Array.repeat]
  rw [hrep, List.getElem?_replicate] at hget
  split at hget
  · exact (Option.some.inj hget).symm
  · cases hget

/-- Every lookup in `synthetic.Context.new`'s initial all-`none` table returns `none`. -/
private theorem synthetic_context_new_call_none {s : Str} {res : Option U32}
    (h : synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
      (Array.repeat spellingSlotCount (none : Option U32)) s = Result.ok res) :
    res = none := by
  unfold synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    unfold core.option.Option.and_then at h
    exact (Result.ok_injective h).symm
  | some idx =>
    unfold core.option.Option.and_then
      synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
      synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at h
    exact array_repeat_index_usize h

/-- **Concrete `parse.Input.new` base-world theorem:** for any freshly constructed `parse.Input`
(whose `Terms::new` / `Universes::default` pre-seeds slot `0` with `Univ::Zero`), the initial
`staticWorld` satisfies `WorldAgreesC` with `initLogicalWorld inputNewSrcLevels` for every
footprint predicate `K`. -/
theorem input_new_worldAgreesC {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) := by
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨dg, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
  obtain ⟨hm, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨hm1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨f, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  -- 1. Term store: `nodes` is empty, `u.levels` has `Univ::Zero` at 0 and `none` elsewhere.
  have hTerms : (∀ x : U32, Leap.EndStatement.arenaCell t.scope.nodes x.val = none) ∧
      (∀ k : Nat, Leap.EndStatement.arenaCell t.u.levels k = inputNewSrcLevels k) := by
    unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
    obtain ⟨st, hst, ht⟩ := bind_eq_ok ht
    obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
    iterate 3 obtain ⟨_, _, ht⟩ := bind_eq_ok ht
    cases Result.ok_injective ht
    refine ⟨?_, universes_default_cells hu⟩
    unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hst
    obtain ⟨an, han, hst⟩ := bind_eq_ok hst
    iterate 6 obtain ⟨_, _, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    exact fun x => (arena_default_wf' han).2.2 x.val
  -- 2. Environment: `checking_cache = none` and `decls` is the empty `storage.Map`.
  have hEnvEmpty : e.checking_cache = none ∧
      (alloc.sync.Arc.deref e.decls).flat = none ∧
      (alloc.sync.Arc.deref e.decls).«local».contents.entries = [] := by
    unfold env.Environment.new at he
    obtain ⟨e0, he0, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨⟨m1, back⟩, hnm, he⟩ := bind_eq_ok he
    simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
    obtain ⟨m2, _, he⟩ := bind_eq_ok he
    cases Result.ok_injective he
    unfold env.Environment.name_map_mut at hnm
    obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm
    obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm
    cases Result.ok_injective hnm
    unfold env.Environment.Insts.CoreDefaultDefault.default at he0
    obtain ⟨ad, had, he0⟩ := bind_eq_ok he0
    iterate 4 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨occ, hocc, he0⟩ := bind_eq_ok he0
    iterate 3 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    cases Result.ok_injective he0
    unfold core.option.Option.Insts.CoreDefaultDefault.default at hocc
    cases Result.ok_injective hocc
    unfold alloc.sync.Arc.default at had
    dsimp only [storage.Map.Insts.CoreDefaultDefault] at had
    unfold storage.Map.Insts.CoreDefaultDefault.default at had
    obtain ⟨dm, hdm, had⟩ := bind_eq_ok had
    obtain ⟨_, _, had⟩ := bind_eq_ok had
    cases Result.ok_injective had
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdm
    obtain ⟨_, _, hdm⟩ := bind_eq_ok hdm
    cases Result.ok_injective hdm
    exact ⟨rfl, rfl, rfl⟩
  have hDeclNone : ∀ n, (staticWorld t e c kn).decl n = none := by
    intro n
    simp only [staticWorld]
    split
    · rename_i hex
      obtain ⟨d, hd⟩ := hex
      obtain ⟨r, hr, hd⟩ := bind_eq_ok hd
      unfold env.Environment.get env.Environment.impl.checking_cache at hr
      rw [hEnvEmpty.1] at hr
      simp only [core.option.Option.as_deref, bind_ok, core.option.Option.and_then, lift] at hr
      obtain ⟨o2, ho2, hr⟩ := bind_eq_ok hr
      have ho2_none : o2 = none := by
        unfold storage.Map.get std.collections.hash.map.HashMap.get at ho2
        obtain ⟨o0, ho0, ho2⟩ := bind_eq_ok ho2
        have ho0_none : o0 = none := by
          obtain ⟨q0, hq0, ho0⟩ := bind_eq_ok ho0
          rw [hEnvEmpty.2.2] at hq0
          simp only [KernelModel.FiniteMap.search] at hq0
          cases Result.ok_injective hq0
          exact (Result.ok_injective ho0).symm
        subst ho0_none
        rw [hEnvEmpty.2.1] at ho2
        simp only [core.option.Option.is_none] at ho2
        exact (Result.ok_injective ho2).symm
      subst ho2_none
      simp only [core.option.Option.map, bind_ok, core.option.Option.ok_or_else] at hr
      obtain ⟨err0, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
      obtain ⟨_, _, hd⟩ := bind_eq_ok hd
      cases Result.ok_injective hd
    · rfl
  -- 3. Known builtins: `c.live = false` and `c.known = emptyKnown`.
  have hKnEq : kn = emptyKnown := by
    unfold synthetic.Context.new at hc
    obtain ⟨k0, hk0, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    unfold nbe.Known.new synthetic.known at hkn
    simp only [Bool.false_eq_true, ↓reduceIte] at hkn
    cases Result.ok_injective hkn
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
    simp only [synthetic_context_new_call_none ho0, synthetic_context_new_call_none ho1,
      synthetic_context_new_call_none ho2, synthetic_context_new_call_none ho3,
      synthetic_context_new_call_none ho4, synthetic_context_new_call_none ho5,
      synthetic_context_new_call_none ho6, synthetic_context_new_call_none ho7,
      synthetic_context_new_call_none ho8, synthetic_context_new_call_none ho9,
      synthetic_context_new_call_none ho10, synthetic_context_new_call_none ho11,
      synthetic_context_new_call_none ho12, synthetic_context_new_call_none ho13]
    rfl
  refine initWorld_worldAgreesC inputNewSrcLevels hDeclNone hTerms.1 ?_ ?_ hKnEq
  · intro l u hsrc
    simp only [staticWorld] at hsrc
    rw [hTerms.2 l.val] at hsrc
    exact hsrc
  · intro l u hlvl
    simp only [staticWorld] at hlvl
    split at hlvl
    · rename_i hex
      cases Option.some.inj hlvl
      have hlv' : LvlEval inputNewSrcLevels l hex.choose := by
        simpa [funext hTerms.2] using hex.choose_spec
      exact rawUnivEval_of_lvlEval hlv'
    · cases hlvl

end Layered.Check
