import Layered.Session.BlockDeps
import Layered.Session.Declare

/-!
# The formers' metadata rows

`inductive::install_inductive_metadata` (`inductive.rs:2925-2955`) replaces each former's row, present since the
block was declared, by its row with the inductive metadata. Replacing a present row keeps the physical core, the
journal and the tracked cache, and writes only the former's name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `Environment::put` keeps the environment's journal. -/
theorem env_put_journaled {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps) (hpu : env.Environment.put ev d = Result.ok ev') : EnvJournaled ev' snaps := by
  have hmut : ∀ (m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl))
      (back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment) (ev0 : env.Environment),
      env.Environment.decls_mut ev0 = Result.ok (m1, back) → ev0.decls = ev.decls → ev0.names = ev.names →
      ev0.name_map = ev.name_map → ev0.name_keys = ev.name_keys → ev0.name_intern = ev.name_intern →
      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m1
        (alloc.sync.Arc.deref d).name d = Result.ok m2 → EnvJournaled (back m2) snaps := by
    intro m1 m2 back ev0 hdm hd hn hm hk hint hins
    obtain ⟨hm1, hdecls, -, hnames, hmap, hkeys, hint'⟩ := decls_mut_back hdm m2
    rw [hd] at hm1
    subst hm1
    obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
    obtain ⟨hjd', hfd'⟩ := journaled_insert _ _ _ _ lawfulKey_u32 hjd hins
    unfold EnvJournaled
    rw [hdecls, hmap.trans hm, hint'.trans hint]
    exact ⟨hjd', fun e he => (hfd e he).trans hfd'.symm, hjn, hfn, hji, hfi,
      pairwise_snoc_replace hpw (by rw [hnames, hn]) (by rw [hkeys, hk])⟩
  unfold env.Environment.put at hpu
  cases hw : ev.written with
  | none =>
    rw [hw] at hpu; dsimp only at hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    simp only [lift, bind_ok] at hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact hmut m1 m2 back ev hdm rfl rfl rfl rfl rfl hins
  | some w =>
    rw [hw] at hpu; dsimp only at hpu
    simp only [lift, bind_ok] at hpu
    obtain ⟨w1, _, hpu⟩ := bind_eq_ok hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact hmut m1 m2 back _ hdm rfl rfl rfl rfl rfl hins
private theorem env_put_compact {ev0 ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev0 d = Result.ok ev') :
    ev'.compact_name_intern = ev0.compact_name_intern := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back_fields hdm m2).2.2.2.1
  · simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨w1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    obtain ⟨m2, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back_fields hdm m2).2.2.2.1

/-- Replacing a present row keeps the core with the row function updated at its name. -/
theorem InputCore.replace {inp out : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {d : env.Decl}
    (hc : InputCore inp rows k) (h : inductive.replace inp d = Result.ok out)
    (hpart : d.«partial» = true → plainKind d.kind) :
    InputCore out (Function.update rows d.name (some d)) k := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hpu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hrows, hn, hm, hk, hi⟩ := env_put_rows hc.rows hpu rfl rfl rfl rfl rfl
  have hkeys := Layered.Session.NameKeysOK.congr_names hc.keys hn hm hk hi
  have hcl : InputCellsLe inp { inp with env := e } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun i y hy => by change arenaCell e.name_keys i = _; rw [hk]; exact hy,
      fun n x hx => by
        by_cases hnd : n = d.name
        · subst hnd; exact ⟨d, by change lookupDeclInMap e.decls _ = _; rw [hrows.map, Function.update_self]⟩
        · have hrx : rows n = some x := Result.ok_injective ((hc.rows.map n).symm.trans hx)
          exact ⟨x, by change lookupDeclInMap e.decls n = _; rw [hrows.map n, Function.update_of_ne hnd, hrx]⟩⟩
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := hc.unpacked
  refine
    { rows := hrows
      partialShape := fun n x hx hpx => ?_
      keys := hkeys
      compactNone := by change e.compact_name_intern = none; rw [env_put_compact hpu]; exact hc.compactNone
      store := hc.store
      levels := hc.levels
      inst := hc.inst
      unpacked := ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9,
        by change e.names.base.flat = none; rw [hn]; exact u10,
        by change e.name_keys.base.flat = none; rw [hk]; exact u11,
        by change e.name_map.flat = none; rw [hm]; exact u12,
        by change e.name_intern.flat = none; rw [hi]; exact u13,
        by change e.decls.flat = none; rw [env_put_decls_flat hpu]; exact u14⟩
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprintsTo hcl rfl (hc.views.congr rfl rfl) hc.store hc.levels hkeys.tables.2.1 }
  change lookupDeclInMap e.decls n = _ at hx
  rw [hrows.map n] at hx
  by_cases hnd : n = d.name
  · subst hnd
    simp only [Function.update_self] at hx
    cases Result.ok_injective hx
    exact hpart hpx
  · rw [Function.update_of_ne hnd] at hx
    exact hc.partialShape n x (by rw [hc.rows.map]; exact hx) hpx

/-- Replacing a present row is a step that writes only its name. -/
theorem replace_step {U : U32 → Prop} {inp out : parse.Input} {d : env.Decl}
    (h : inductive.replace inp d = Result.ok out) (hpart : d.«partial» = true → plainKind d.kind)
    (hp : ∃ x, lookupDeclInMap inp.env.decls d.name = Result.ok (some x)) (hU : U d.name) :
    TrackedFrame U out inp := fun rows _ hc => by
  have hcore := hc.replace h hpart
  have hT : CacheTracked inp → CacheTracked out := fun T => T.replace hp h
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hpu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hrows, hn, -, hk, -⟩ := env_put_rows hc.rows hpu rfl rfl rfl rfl rfl
  refine ⟨⟨_, hcore⟩, InputOuterEq.refl inp, rfl, ContextProgress.refl inp, hT, TermsPrefix.refl _,
    ⟨by rw [show e.names = inp.env.names from hn], by rw [show e.name_keys = inp.env.name_keys from hk]⟩,
    fun m x hx hm => ?_, fun _ hj => env_put_journaled hj hpu, fun _ _ hs => hs⟩
  have hne : m ≠ d.name := fun he => hm (he ▸ hU)
  have hrx : rows m = some x := Result.ok_injective ((hc.rows.map m).symm.trans hx)
  change lookupDeclInMap e.decls m = _
  rw [hrows.map m, Function.update_of_ne hne, hrx]

/-- `inductive::install_inductive_metadata`'s loop (`inductive.rs:2925-2955`) replaces each former's present row,
writing only the formers' names. -/
theorem install_metadata_loop_step {U : U32 → Prop} (recursive reflexive : Bool) (nested : Usize) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok res →
      ∀ rows k, InputCore inp rows k →
      (∀ i ∈ sliceRest iter.fst, (rows i.d.name).isSome ∧ i.d.«partial» = false ∧ U i.d.name) →
      StepPost CacheTracked CacheTracked U res inp k := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h rows k hc hfs
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, hfst, -⟩
  · simp only at h1
    cases Result.ok_injective h1
    exact StepFrame.refl inp rows k hc
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
    obtain ⟨a, -, h5⟩ := bind_eq_ok h4
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h5
    have hdd := decl_clone_eq hd
    subst d
    rw [hfst] at hfs
    obtain ⟨hpres, hpart, hU⟩ := hfs i1 List.mem_cons_self
    have hp : ∃ x, lookupDeclInMap inp.env.decls i1.d.name = Result.ok (some x) := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hpres
      exact ⟨x, by rw [hc.rows.map, hx]⟩
    have p1 := replace_step (U := U) hrep (fun hp' => absurd (hpart.symm.trans hp') Bool.false_ne_true) hp hU rows k hc
    have hc1 := hc.replace hrep (fun hp' => absurd (hpart.symm.trans hp') Bool.false_ne_true)
    have p2 := ih iter1 inp1 res h6 _ k hc1 (fun i hi => by
      obtain ⟨h1', h2', h3'⟩ := hfs i (List.mem_cons_of_mem _ hi)
      refine ⟨?_, h2', h3'⟩
      by_cases hn : i.d.name = i1.d.name
      · rw [hn, Function.update_self]; rfl
      · rw [Function.update_of_ne hn]; exact h1')
    exact p1.trans p2

/-- `inductive::install_inductive_metadata` (`inductive.rs:2925-2955`) on formers whose rows are present writes only
their names. -/
theorem install_metadata_step {U : U32 → Prop} {inp inp' : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels =
      Result.ok inp')
    (hfs : ∀ i ∈ inds.val, (∃ x, lookupDeclInMap inp.env.decls i.d.name = Result.ok (some x)) ∧
      i.d.«partial» = false ∧ U i.d.name) :
    TrackedFrame U inp' inp := fun rows k hc => by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  exact install_metadata_loop_step recursive reflexive nested result _ inp inp' h2 rows k hc (fun i hi => by
    have hi' : i ∈ inds.val := by simpa [sliceRest] using hi
    obtain ⟨⟨x, hx⟩, h2, h3⟩ := hfs i hi'
    refine ⟨?_, h2, h3⟩
    have := (hc.rows.map i.d.name).symm.trans hx
    rw [Result.ok_injective this]; rfl)

end Layered.Session
