import Layered.Session.Core
import Layered.Check.MapFlat

/-!
# The physical core at allocation

A fresh input satisfies `InputCore` with no rows and no open frames: its environment holds only the root name, its term arena is empty and its level arena holds only `Zero`, its module views and fingerprint caches are empty, and no table is packed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

private theorem arena_default_inMemory {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    InMemoryArenaWF a ∧ arenaLen a = 0 ∧ (∀ i, arenaCell a i = none) ∧ a.base.flat = none := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  have hlen : arenaLen {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } = 0 := by
    simp [arenaLen, alloc.sync.Arc.new, alloc.vec.Vec.new]
  have hwf : InMemoryArenaWF {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } :=
    ⟨rfl, by simp [alloc.sync.Arc.new, alloc.vec.Vec.new], by rw [hlen]; omega⟩
  refine ⟨hwf, hlen, fun i => ?_, rfl⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.sync.Arc.new, alloc.vec.Vec.new]

theorem arena_default_empty {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    ArenaWF a ∧ arenaLen a = 0 ∧ ∀ i, arenaCell a i = none := by
  obtain ⟨hwf, hlen, hnone, -⟩ := arena_default_inMemory h
  exact ⟨ArenaWF.of_inMemory hwf, hlen, hnone⟩

private theorem arena_push_base {α : Type} {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = Result.ok b) : b.base = a.base := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h; rfl

private theorem level_intern_base {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) : a'.base = a.base := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); rfl
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; rfl
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; rfl
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact arena_push_base ha1
    | inr p =>
      have hp := hsEq p rfl
      cases Result.ok_injective h
      dsimp only at hp
      rw [hp]
  · cases Result.ok_injective h; rfl

private theorem terms_new_arenas_flat {t : term.Terms} (ht : term.Terms.new = Result.ok t) :
    t.scope.packed.base.flat = none ∧ t.scope.extra.base.flat = none ∧
    t.scope.level_args.base.flat = none ∧ t.scope.wide_masks.base.flat = none ∧
    t.scope.nats.base.flat = none ∧ t.scope.strs.base.flat = none ∧
    t.scope.free_bounds.base.flat = none ∧ t.u.levels.base.flat = none := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨sc, hsc, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  iterate 3 obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hsc
  obtain ⟨a0, ha0, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a1, ha1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a2, ha2, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a3, ha3, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a4, ha4, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a5, ha5, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a6, ha6, hsc⟩ := bind_eq_ok hsc
  iterate 5 obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  unfold term.Universes.Insts.CoreDefaultDefault.default at hu
  obtain ⟨al, hal, hu⟩ := bind_eq_ok hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨_, u'⟩, hlv, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  unfold term.Universes.level at hlv
  obtain ⟨⟨_, al', _⟩, hint, hlv⟩ := bind_eq_ok hlv
  obtain ⟨_, _, hlv⟩ := bind_eq_ok hlv
  cases Result.ok_injective hlv
  have hbase := level_intern_base hint
  exact ⟨(arena_default_inMemory ha0).2.2.2, (arena_default_inMemory ha1).2.2.2,
    (arena_default_inMemory ha2).2.2.2, (arena_default_inMemory ha3).2.2.2,
    (arena_default_inMemory ha4).2.2.2, (arena_default_inMemory ha5).2.2.2,
    (arena_default_inMemory ha6).2.2.2, by rw [hbase]; exact (arena_default_inMemory hal).2.2.2⟩

theorem terms_new_map_flat (hArc : ArcGetMutLaw) {t : term.Terms} (ht : term.Terms.new = Result.ok t) :
    t.u.map.base.flat = none := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  iterate 3 obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  unfold term.Universes.Insts.CoreDefaultDefault.default at hu
  obtain ⟨a, _, hu⟩ := bind_eq_ok hu
  obtain ⟨i, hi, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨_, u'⟩, hlv, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  rw [universes_level_flat hArc hlv]
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at hi
  obtain ⟨m, hm, hi⟩ := bind_eq_ok hi
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  exact (mapEmpty_default hm).1.1

private theorem env_new_shape_full {e : env.Environment} (he : env.Environment.new = Result.ok e) :
    (∀ i k, arenaCell e.name_keys i = some k → i = 0 ∧ k = .Root) ∧
    e.decls.flat = none ∧ e.name_map.flat = none ∧ e.name_intern.flat = none ∧
    e.names.base.flat = none ∧ e.name_keys.base.flat = none ∧ e.compact_name_intern = none := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  obtain ⟨a0, _, he⟩ := bind_eq_ok he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨mInt, hmInt, he⟩ := bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hnm, he⟩ := bind_eq_ok he
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
  obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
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
  obtain ⟨acomp, hacomp, he0⟩ := bind_eq_ok he0
  iterate 4 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  have he0Eq := Result.ok_injective he0
  unfold alloc.sync.Arc.default at had hanm
  dsimp only [storage.Map.Insts.CoreDefaultDefault] at had hanm
  unfold core.option.Option.Insts.CoreDefaultDefault.default at hacomp
  cases Result.ok_injective hacomp
  subst he0Eq
  obtain ⟨hwk0, hlk0, hnoneK0, hflatK0⟩ := arena_default_inMemory hank
  obtain ⟨_, _, _, hflatN0⟩ := arena_default_inMemory han
  obtain ⟨_, _, _, hpushK0, hpushKGt⟩ := arena_push_spec hwk0 (by rw [hlk0]; scalar_tac) ha2
  rw [hlk0] at hpushK0 hpushKGt
  refine ⟨fun i k hk => ?_, (mapEmpty_default had).1.1, ?_, ?_, ?_, ?_, rfl⟩
  · cases i with
    | zero =>
      rw [hpushK0] at hk
      exact ⟨rfl, (Option.some.inj hk).symm⟩
    | succ i' =>
      rw [hpushKGt (i' + 1) (by omega), hnoneK0 (i' + 1)] at hk
      cases hk
  · change m2.flat = none
    rw [map_insert_flat hm2]
    exact (mapEmpty_default hanm).1.1
  · change mInt.flat = none
    rw [map_insert_flat hmInt]
    exact (mapEmpty_default hani).1.1
  · change a1.base.flat = none
    rw [arena_push_base ha1]
    exact hflatN0
  · change a2.base.flat = none
    rw [arena_push_base ha2]
    exact hflatK0

/-- A fresh environment's key arena holds only the root, and none of its maps is packed. -/
theorem env_new_shape {e : env.Environment} (he : env.Environment.new = Result.ok e) :
    (∀ i k, arenaCell e.name_keys i = some k → i = 0 ∧ k = .Root) ∧
    e.decls.flat = none ∧ e.name_map.flat = none ∧ e.name_intern.flat = none := by
  obtain ⟨h1, h2, h3, h4, -⟩ := env_new_shape_full he
  exact ⟨h1, h2, h3, h4⟩

theorem owner_default_idle {o : storage.packed.OwnerMap}
    (h : storage.packed.OwnerMap.Insts.CoreDefaultDefault.default = Result.ok o) :
    o.base = none ∧ o.«local».contents.entries = [] ∧ o.len = 0#usize ∧ o.undo = none := by
  unfold storage.packed.OwnerMap.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.option.Option.Insts.CoreDefaultDefault.default at hb hu
  cases Result.ok_injective hb
  cases Result.ok_injective hu
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem owner_idle_len {o : storage.packed.OwnerMap} (hb : o.base = none)
    (he : o.«local».contents.entries = []) : storage.packed.OwnerMap.impl.len o = Result.ok 0#usize := by
  unfold storage.packed.OwnerMap.impl.len
  simp only [core.option.Option.is_none, hb, Option.isNone, ↓reduceIte,
    std.collections.hash.map.HashMap.len, he]
  rfl

theorem owner_idle_get {o : storage.packed.OwnerMap} (hb : o.base = none)
    (he : o.«local».contents.entries = []) (n : U32) :
    storage.packed.OwnerMap.lookup_entry o n = Result.ok none := by
  unfold storage.packed.OwnerMap.lookup_entry
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp [he, hb, core.option.Option.as_ref]

/-- Default module views mask no partial definition. -/
theorem views_default_partial {mv : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.Insts.CoreDefaultDefault.default = Result.ok mv) :
    mv.partial_definitions.val = [] := by
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at h
  iterate 18 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv2
  cases Result.ok_injective hv2
  rfl

theorem views_default_idle {mv : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.Insts.CoreDefaultDefault.default = Result.ok mv) :
    mv.current = none ∧ MapEmpty mv.«local» ∧ MapEmpty mv.minted ∧
    MapEmpty mv.copies ∧ mv.copies.undo = none ∧ MapEmpty mv.copy_of ∧ mv.copy_of.undo = none ∧
    mv.owners.base = none ∧ mv.owners.«local».contents.entries = [] ∧ mv.owners.len = 0#usize ∧
    mv.owners.undo = none := by
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨om, hom, h⟩ := bind_eq_ok h
  iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨_, copyOfAt, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨_, localAt, h⟩ := bind_eq_ok h
  obtain ⟨_, mintedAt, h⟩ := bind_eq_ok h
  iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
  cases Result.ok_injective ho
  obtain ⟨copyEmpty, copyUndo⟩ := mapEmpty_default copyOfAt
  obtain ⟨hm4E, hm4U⟩ := mapEmpty_default hm4
  obtain ⟨hob, hol, hon, hou⟩ := owner_default_idle hom
  exact ⟨rfl, (mapEmpty_default localAt).1, (mapEmpty_default mintedAt).1, hm4E, hm4U, copyEmpty, copyUndo, hob, hol, hon, hou⟩

theorem anonymous_not_fixed : Lean.Name.anonymous ∉ fixedSpellings := by
  simp [fixedSpellings]

/-- A fresh input satisfies the physical core with no rows and no open frames. -/
theorem input_new_core (hArc : ArcGetMutLaw)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner} {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp) : InputCore inp (fun _ => none) 0 := by
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  iterate 7 obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
  obtain ⟨f, hf, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  obtain ⟨hok, hlw, hinst, hnd0, hlv0⟩ := terms_new_invariants ht
  obtain ⟨hELive, hnt, _⟩ := env_new_invariants (t := t) he
  obtain ⟨hkeys, hdF, hnmF, hniF, hnF, hkF, hcomp⟩ := env_new_shape_full he
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hfl⟩ := terms_new_arenas_flat ht
  obtain ⟨hcur, hloc, hmin, hcp, hcpU, hco, hcoU, hob, hol, hon, hou⟩ := views_default_idle hmv
  refine
    { rows := hELive.table
      partialShape := fun n d hd _ => ?_
      keys :=
        { tables := hnt
          strParent := fun i _ _ h => by cases (hkeys i _ h).2
          numParent := fun i _ _ h => by cases (hkeys i _ h).2
          utf8 := fun i _ _ h => by cases (hkeys i _ h).2
          spelling := fun sp hsp n _ hd _ => ?_ }
      compactNone := hcomp
      store := hok
      levels := hlw
      inst := hinst
      unpacked := ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hfl, terms_new_map_flat hArc ht,
        hnF, hkF, hnmF, hniF, hdF⟩
      views :=
        { root := rfl
          current := hcur
          localMap := ⟨hloc.len, hloc.get⟩
          minted := ⟨hmin.len, hmin.get⟩
          copies := ⟨hcp.len, hcp.get, (journaled_none hcpU).mpr rfl⟩
          copyOf := ⟨hco.len, hco.get, (journaled_none hcoU).mpr rfl⟩
          ownerBase := hob
          ownerEntries := hol
          ownerStoredLen := hon
          ownerLen := owner_idle_len hob hol
          ownerGet := owner_idle_get hob hol
          partialDefs := views_default_partial hmv
          ownerUndo := by simp only [hou] }
      fingerprints := FingerprintsValidFor.empty hf }
  · have hm := (hELive.table.map n).symm.trans hd
    cases Result.ok_injective hm
  · cases hd with
    | root _ => exact absurd hsp anonymous_not_fixed
    | str h _ _ => cases (hkeys _ _ h).2
    | num h _ => cases (hkeys _ _ h).2

end Layered.Session
