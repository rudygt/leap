import Layered.Session.Names
import Layered.Session.TermBuilders
import Layered.Check.Transaction
import LeapRefinement.Image.Install

/-!
# The physical core across a checkpoint after its flush

Opening a checkpoint freezes the term arenas without changing a cell, journals the environment maps keeping every reading, and journals the module views, whose idle maps save their empty state once more.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Environments that agree -/

theorem NameKeysOK.agree {before after : env.Environment} (keys : NameKeysOK before)
    (environment : EnvAgrees after before) (namesWF : ArenaWF after.names)
    (keysWF : ArenaWF after.name_keys) : NameKeysOK after := by
  have sameKeys := arenaCell_agree keys.tables.2.1 keysWF environment.2.2.2.2.2.2.2
  have sameNames := arenaCell_agree keys.tables.1 namesWF environment.2.2.2.2.2.2.1
  refine ⟨keys.tables.agree environment namesWF keysWF, ?_, ?_, ?_, ?_⟩
  · intro i p s found
    exact keys.strParent i p s (by simpa only [sameKeys] using found)
  · intro i p n found
    exact keys.numParent i p n (by simpa only [sameKeys] using found)
  · intro i p s found
    exact keys.utf8 i p s (by simpa only [sameKeys] using found)
  · intro sp fixed n q denoted named
    rw [nameGet_agree environment]
    exact keys.spelling sp fixed n q (by simpa only [sameKeys] using denoted)
      (by simpa only [sameNames] using named)

/-- The core reads an environment only through what agreeing environments share, and the name arenas'
backing (in memory or mapped). -/
theorem InputCore.envAgree {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {ev' : env.Environment}
    (hc : InputCore inp rows k) (hE : EnvAgrees ev' inp.env)
    (hcc : ev'.checking_cache = none ∨ ev'.checking_cache = inp.env.checking_cache)
    (hwN : ArenaWF ev'.names) (hwK : ArenaWF ev'.name_keys)
    (hflat : ev'.names.base.flat.isNone = inp.env.names.base.flat.isNone ∧
      ev'.name_keys.base.flat.isNone = inp.env.name_keys.base.flat.isNone)
    (hcomp : ev'.compact_name_intern = inp.env.compact_name_intern) :
    InputCore { inp with env := ev' } rows k := by
  have keep : ∀ {β : Type} {o o' : Option β}, o'.isNone = o.isNone → o = none → o' = none := by
    intro β o o' he ho
    subst ho
    simpa using he
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := hc.unpacked
  have hv : ViewsIdle { inp with env := ev' } k := hc.views.congr rfl rfl
  have hkeys : NameKeysOK ev' := NameKeysOK.agree hc.keys hE hwN hwK
  have hcellK : ∀ i, arenaCell ev'.name_keys i = arenaCell inp.env.name_keys i := fun i => by
    rw [arenaCell_eq_vals hwK, arenaCell_eq_vals hc.keys.tables.2.1, hE.2.2.2.2.2.2.2]
  exact ⟨hc.rows.agree hE hcc,
    fun n d hd => hc.partialShape n d ((lookupDeclInMap_agree hE n).symm.trans hd),
    hkeys, by rw [hcomp]; exact hc.compactNone, hc.store, hc.levels, hc.inst,
    ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, keep hflat.1 u10, keep hflat.2 u11,
      (by rw [hE.2.2.2.1]; exact u12), (by rw [hE.2.2.2.2.2.1]; exact u13), (by rw [hE.2.1]; exact u14)⟩,
    hv,
    hc.fingerprintsTo ⟨fun _ _ h => h, fun _ _ h => h, fun i x hx => (by rw [hcellK]; exact hx),
      fun n d hd => ⟨d, (lookupDeclInMap_agree hE n).trans hd⟩⟩ rfl hv hc.store hc.levels hwK⟩

/-! ### Freezing the term arenas -/

theorem interner_freeze_loop_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)} :
    ∀ (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global) (b : Bool) (i : Usize)
      (base : storage.Map K V) (remaining : Usize) (entries : std.collections.hash.map.Iter K V) (out : storage.Map K V),
      verified_interner.Interner.freeze_loop H E S CK CV P hm b i base remaining entries = Result.ok out →
        out.flat = base.flat := by
  partial_induct verified_interner.Interner.freeze_loop
  intro loop ih hm b i base remaining entries out h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨⟨o, e1⟩, -, hs⟩ := bind_eq_ok hs
    cases o with
    | none =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
    | some p =>
      obtain ⟨key, value⟩ := p
      obtain ⟨t, -, hs⟩ := bind_eq_ok hs
      obtain ⟨base1, hb1, hs⟩ := bind_eq_ok hs
      obtain ⟨r1, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact (ih _ _ _ _ _ _ _ h).trans (Leap.Image.map_insert_flat hb1)
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

theorem interner_freeze_flat (hArc : ArcGetMutLaw) {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)}
    {m m' : verified_interner.Interner K V} {b : Bool}
    (h : verified_interner.Interner.freeze H E S CK CV P m = Result.ok (b, m')) : m'.base.flat = m.base.flat := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok (fun x o gb hg => hArc x o gb hg) hex
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨base1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  show (back base1).flat = _
  rw [hback]
  exact interner_freeze_loop_flat _ _ _ _ _ _ _ hb1

theorem terms_freeze_map_flat (hArc : ArcGetMutLaw) {t t' : term.Terms} (h : term.Terms.freeze t = Result.ok t') :
    t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.freeze at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.freeze at hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨b1, i⟩, hi, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  exact interner_freeze_flat hArc hi

end Layered.Session

namespace Layered.Stateful

open Layered.Session

/-- What appending a level or a node keeps of a term store's representation: the arenas' leases,
whether they are mapped, the hint index's leases and packed index, and the base length. -/
def TermsBackingKept (t t' : term.Terms) : Prop :=
  t'.scope.packed.leases = t.scope.packed.leases ∧ t'.scope.extra.leases = t.scope.extra.leases ∧
  t'.scope.level_args.leases = t.scope.level_args.leases ∧
  t'.scope.wide_masks.leases = t.scope.wide_masks.leases ∧
  t'.scope.nats.leases = t.scope.nats.leases ∧ t'.scope.strs.leases = t.scope.strs.leases ∧
  t'.scope.free_bounds.leases = t.scope.free_bounds.leases ∧
  t'.scope.packed.base.flat.isNone = t.scope.packed.base.flat.isNone ∧
  t'.scope.extra.base.flat.isNone = t.scope.extra.base.flat.isNone ∧
  t'.scope.level_args.base.flat.isNone = t.scope.level_args.base.flat.isNone ∧
  t'.scope.wide_masks.base.flat.isNone = t.scope.wide_masks.base.flat.isNone ∧
  t'.scope.nats.base.flat.isNone = t.scope.nats.base.flat.isNone ∧
  t'.scope.strs.base.flat.isNone = t.scope.strs.base.flat.isNone ∧
  t'.scope.free_bounds.base.flat.isNone = t.scope.free_bounds.base.flat.isNone ∧
  t'.scope.hints.heads.leases = t.scope.hints.heads.leases ∧
  t'.scope.hints.previous.leases = t.scope.hints.previous.leases ∧
  t'.scope.hints.packed = t.scope.hints.packed ∧ t'.scope.base_len = t.scope.base_len ∧
  t'.u.levels.leases = t.u.levels.leases ∧ t'.u.levels.base.flat.isNone = t.u.levels.base.flat.isNone ∧
  t'.u.map.leases = t.u.map.leases ∧ t'.u.map.base.flat.isNone = t.u.map.base.flat.isNone

theorem InputUnpacked.of_backing {s s' : parse.Input} (h : InputUnpacked s)
    (he : EnvBackingKept s.env s'.env) (ht : TermsBackingKept s.t s'.t) : InputUnpacked s' := by
  have keep : ∀ {β : Type} {o o' : Option β}, o'.isNone = o.isNone → o = none → o' = none := by
    intro β o o' he ho
    subst ho
    simpa using he
  obtain ⟨-, -, -, -, e5, e6, e7, e8, e9, -, -, -⟩ := he
  obtain ⟨-, -, -, -, -, -, -, t8, t9, t10, t11, t12, t13, t14, -, -, -, -, -, t20, -, t22⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨keep t8 h1, keep t9 h2, keep t10 h3, keep t11 h4, keep t12 h5, keep t13 h6, keep t14 h7,
    keep t20 h8, keep t22 h9, keep e5 h10, keep e6 h11, keep e7 h12, keep e8 h13, keep e9 h14⟩

theorem arc_exclusive_mut_eq {T : Type} {a : alloc.sync.Arc T} {t : T} {back : T → alloc.sync.Arc T}
    (h : verified_exclusive.arc_exclusive_mut a = Result.ok (t, back)) : t = a ∧ ∀ y, back y = y := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp only [alloc.sync.Arc.get_mut.source, bind_ok, core.option.Option.expect0Mut1T0,
    core.option.Option.unwrapMut0T0, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, fun _ => rfl⟩

theorem base_append_isNone {α : Type} {b b' : storage.Base α} {tail tail' : alloc.vec.Vec α}
    (h : storage.Base.append b tail = Result.ok (b', tail')) : b'.flat.isNone = b.flat.isNone := by
  unfold storage.Base.append at h
  cases hf : b.flat with
  | none =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      split at h
      · simp only [core.mem.swap] at h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | some fl =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      split at h
      · simp only [core.mem.swap] at h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl

/-- Freezing an arena keeps its leases and whether its base is mapped. -/
theorem base_truncate_isNone {α : Type} {b b' : storage.Base α} {n : Usize}
    (h : storage.Base.truncate b n = Result.ok b') : b'.flat.isNone = b.flat.isNone := by
  unfold storage.Base.truncate at h
  cases hf : b.flat with
  | none =>
    simp only [hf] at h
    iterate 2 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h; rfl
  | some f =>
    simp only [hf] at h
    iterate 4 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem arena_truncate_backing {α : Type} {a a' : verified_arena.Arena α} {n : Usize} {b : Bool}
    (h : verified_arena.Arena.truncate a n = Result.ok (b, a')) :
    a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone := by
  unfold verified_arena.Arena.truncate at h
  iterate 2 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · iterate 4 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
    obtain ⟨⟨base0, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨rfl, hback⟩ := arc_exclusive_mut_eq hex
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨base1, hb1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      try dsimp only at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, by simp only [hback]; exact base_truncate_isNone hb1⟩
    · try dsimp only at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, by simp only [hback]⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩

theorem arena_freeze_backing {α : Type} {a a' : verified_arena.Arena α} {b : Bool}
    (h : verified_arena.Arena.freeze a = Result.ok (b, a')) :
    a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone := by
  unfold verified_arena.Arena.freeze at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  obtain ⟨⟨base0, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_eq hex
  obtain ⟨⟨b1, v1⟩, happ, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, by simp only [hback]; exact base_append_isNone happ⟩

theorem flush_loop_backing (start stop : Usize) :
    ∀ (s : scope_backend.Storage) (j : Usize) (s' : scope_backend.Storage),
      scope_backend.Storage.flush_free_tail_loop s start stop j = Result.ok s' →
      s'.free_bounds.leases = s.free_bounds.leases ∧ s'.free_bounds.base = s.free_bounds.base ∧
      ∃ fb, s' = { s with free_bounds := fb } := by
  partial_induct scope_backend.Storage.flush_free_tail_loop
  intro loop ih s j s' h
  dsimp only at h
  split at h
  · obtain ⟨pn, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨fi, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨a, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨i1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hab : a.leases = s.free_bounds.leases ∧ a.base = s.free_bounds.base := by
      split at ha
      · obtain ⟨_, -, ha⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ha
        obtain ⟨_, -, ha⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ha
        obtain ⟨_, -, ha⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ha
        exact arena_push_backing ha
      · cases Result.ok_injective ha
        exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2, fb, rfl⟩ := ih _ _ _ h
    exact ⟨h1.trans hab.1, h2.trans hab.2, fb, rfl⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, _, rfl⟩

theorem flush_free_tail_backing {s s1 : scope_backend.Storage}
    (h : scope_backend.Storage.flush_free_tail s = Result.ok s1) :
    s1.free_bounds.leases = s.free_bounds.leases ∧ s1.free_bounds.base = s.free_bounds.base ∧
    ∃ fb ft ftb, s1 = { s with free_bounds := fb, free_tail := ft, free_tail_base := ftb } := by
  unfold scope_backend.Storage.flush_free_tail at h
  obtain ⟨b, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, _, _, _, rfl⟩
  · obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨h1, h2, fb, rfl⟩ := flush_loop_backing _ _ _ _ _ hs2
    exact ⟨h1, h2, fb, _, _, rfl⟩

theorem interner_freeze_leases {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)}
    {m m' : verified_interner.Interner K V} {b : Bool}
    (h : verified_interner.Interner.freeze H E S CK CV P m = Result.ok (b, m')) : m'.leases = m.leases := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  iterate 5 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h; rfl

/-- `Terms::freeze` keeps the representation a term store's leases and mappings describe. -/
theorem terms_freeze_backing {t t' : term.Terms} (h : term.Terms.freeze t = Result.ok t') :
    TermsBackingKept t t' := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨b, sc⟩, hsc, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, hb, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨u, hu, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  have hbt : b = true := massert_ok hb
  subst hbt
  unfold term.Universes.freeze at hu
  obtain ⟨⟨b1, a⟩, ha, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨⟨b2, i⟩, hi, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  cases Result.ok_injective hu
  obtain ⟨hlL, hlF⟩ := arena_freeze_backing ha
  have hmL := interner_freeze_leases hi
  have hmF := interner_freeze_flat Layered.Check.arcGetMutLaw hi
  unfold scope_backend.Storage.freeze at hsc
  obtain ⟨l0, -, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  cases l0
  case true =>
    rw [if_pos rfl] at hsc
    cases (Prod.mk.inj (Result.ok_injective hsc)).1
  rw [if_neg Bool.false_ne_true] at hsc
  obtain ⟨l1, -, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  cases l1
  case true =>
    rw [if_pos rfl] at hsc
    cases (Prod.mk.inj (Result.ok_injective hsc)).1
  rw [if_neg Bool.false_ne_true] at hsc
  obtain ⟨l2, -, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  cases l2
  case true =>
    rw [if_pos rfl] at hsc
    cases (Prod.mk.inj (Result.ok_injective hsc)).1
  rw [if_neg Bool.false_ne_true] at hsc
  obtain ⟨s1, hs1, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  obtain ⟨⟨b3, pk⟩, hpk, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, th, ok1⟩, hrest, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsc)
  obtain ⟨f1, f2, fb, ft, ftb, rfl⟩ := flush_free_tail_backing hs1
  have hpkB := arena_freeze_backing hpk
  split at hrest
  case isFalse => cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
    (Prod.mk.inj (Result.ok_injective hrest)).2).2).2).2).2).2).2
  obtain ⟨⟨c1, x1⟩, h1, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  cases c1
  case false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    exact absurd (congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective hrest)) Bool.false_ne_true
  try simp only [↓reduceIte] at hrest
  obtain ⟨⟨c2, x2⟩, h2, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  cases c2
  case false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    exact absurd (congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective hrest)) Bool.false_ne_true
  try simp only [↓reduceIte] at hrest
  obtain ⟨⟨c3, x3⟩, h3, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  cases c3
  case false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    exact absurd (congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective hrest)) Bool.false_ne_true
  try simp only [↓reduceIte] at hrest
  obtain ⟨⟨c4, x4⟩, h4, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  cases c4
  case false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    exact absurd (congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective hrest)) Bool.false_ne_true
  try simp only [↓reduceIte] at hrest
  obtain ⟨⟨c5, x5⟩, h5, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  cases c5
  case false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    exact absurd (congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective hrest)) Bool.false_ne_true
  try simp only [↓reduceIte] at hrest
  obtain ⟨⟨c6, x6⟩, h6, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  cases c6
  case false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    exact absurd (congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective hrest)) Bool.false_ne_true
  try simp only [↓reduceIte] at hrest
  obtain ⟨⟨c7, x7⟩, h7, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  cases c7
  case false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    exact absurd (congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective hrest)) Bool.false_ne_true
  try simp only [↓reduceIte] at hrest
  obtain ⟨⟨c8, x8⟩, h8, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  try dsimp only at hrest
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := by simpa only [Prod.mk.injEq] using Result.ok_injective hrest
  obtain ⟨e1, e1'⟩ := arena_freeze_backing h1
  obtain ⟨e2, e2'⟩ := arena_freeze_backing h2
  obtain ⟨e3, e3'⟩ := arena_freeze_backing h3
  obtain ⟨e4, e4'⟩ := arena_freeze_backing h4
  obtain ⟨e5, e5'⟩ := arena_freeze_backing h5
  obtain ⟨e6, e6'⟩ := arena_freeze_backing h6
  have e7 := interner_freeze_leases h7
  have e8 := interner_freeze_leases h8
  have f2' : fb.base.flat.isNone = t.scope.free_bounds.base.flat.isNone := by rw [f2]
  exact ⟨hpkB.1, e1, e2, e3, e4, e5, e6.trans f1, hpkB.2, e1', e2', e3', e4', e5', e6'.trans f2', e7, e8, rfl, rfl,
    hlL, hlF, hmL, by rw [hmF]⟩


end Layered.Stateful

namespace Layered.Session

open Layered.Stateful

/-- Freezing the term arenas keeps the core. -/
theorem InputCore.freeze (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {t' : term.Terms} (hc : InputCore inp rows k) (h : term.Terms.freeze inp.t = Result.ok t') :
    InputCore { inp with t := t' } rows k := by
  obtain ⟨hok, hlw, hinst, hcellN, hcellL, -, -, -, -, -⟩ := terms_freeze_ok hc.store hc.levels hc.inst h
  obtain ⟨-, -, -, -, -, -, -, f1, f2, f3, f4, f5, f6, f7, -, -, -, -, -, fL, -, fM⟩ := terms_freeze_backing h
  have keep : ∀ {β : Type} {o o' : Option β}, o'.isNone = o.isNone → o = none → o' = none := by
    intro β o o' he ho
    subst ho
    simpa using he
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := hc.unpacked
  have hv : ViewsIdle { inp with t := t' } k := hc.views.congr rfl rfl
  exact ⟨hc.rows, hc.partialShape, hc.keys, hc.compactNone, hok, hlw, hinst,
    ⟨keep f1 u1, keep f2 u2, keep f3 u3, keep f4 u4, keep f5 u5, keep f6 u6, keep f7 u7, keep fL u8,
      keep fM u9, u10, u11, u12, u13, u14⟩,
    hv,
    hc.fingerprintsTo ⟨fun i x hx => (by rw [hcellN]; exact hx), fun i x hx => (by rw [hcellL]; exact hx),
      fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩ rfl hv hok hlw hc.keys.tables.2.1⟩

/-! ### Journaling the module views -/

theorem map_begin_frame {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.begin H E S m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.begin at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

end Layered.Session

namespace Layered.Stateful

open Layered.Session

/-- `Environment::begin_transaction` on an accepted begin agrees with the environment it began from,
with well-formed name arenas and the name count as its result. -/
theorem env_begin_agrees {ev ev' : env.Environment} {n : Usize}
    (h : env.Environment.begin_transaction ev = Result.ok (.Ok n, ev'))
    (hwN : ArenaWF ev.names) (hwK : ArenaWF ev.name_keys) :
    EnvAgrees ev' ev ∧ ArenaWF ev'.names ∧ ArenaWF ev'.name_keys ∧ n.val = arenaLen ev.names ∧
      ev'.names.base.flat.isNone = ev.names.base.flat.isNone ∧
      ev'.name_keys.base.flat.isNone = ev.name_keys.base.flat.isNone := by
  unfold env.Environment.begin_transaction at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨⟨b3, a⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  have hb3t : b3 = true := massert_ok hb3
  rw [hb3t] at ha
  obtain ⟨⟨b4, a1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb4, h⟩ := bind_eq_ok h
  have hb4t : b4 = true := massert_ok hb4
  rw [hb4t] at ha1
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hb⟩ := arc_exclusive_mut_eq hex
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hb1⟩ := arc_exclusive_mut_eq hex1
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨hn, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [hb m1, hb1 m3, map_begin_frame hm1, map_begin_frame hm3, map_begin_frame hm4]
  obtain ⟨wfN', valsN⟩ := arena_freeze_vals Layered.Check.arcGetMutLaw hwN ha
  obtain ⟨wfK', valsK⟩ := arena_freeze_vals Layered.Check.arcGetMutLaw hwK ha1
  obtain ⟨-, lenN, -⟩ := arena_freeze_wf Layered.Check.arcGetMutLaw hwN ha
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, valsN, valsK⟩, wfN', wfK', ?_, (arena_freeze_backing ha).2,
    (arena_freeze_backing ha1).2⟩
  cases hn
  rw [← lenN]
  exact arena_len_of_bounded wfN'.bounded hi

end Layered.Stateful

namespace Layered.Session

open Layered.Stateful

theorem MapIdle.begin {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m k)
    (hb : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' (k + 1) := by
  obtain ⟨hlen, hlook, hj⟩ := h
  obtain ⟨hj', hsnap, hflat⟩ := journaled_begin _ _ _ hj hb
  have hfr := map_begin_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · rw [hfr]; exact hlen
  · have hget : lookupU32Key m' n = lookupU32Key m n :=
      map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
        (congrArg Prod.fst hsnap) hflat n
    rw [hget]; exact hlook n
  · rw [List.replicate_succ', hsnap]
    exact hj'

theorem owner_begin_frame {o o' : storage.packed.OwnerMap} (h : storage.packed.OwnerMap.begin o = Result.ok o') :
    o' = { o with undo := o'.undo } ∧
      ∃ u v, o'.undo = some { u with checkpoints := v } ∧ v.val = u.checkpoints.val ++ [(alloc.vec.Vec.len u.entries, o.len)] ∧
        (o.undo = none → u.entries.val = [] ∧ u.checkpoints.val = []) ∧ (∀ u0, o.undo = some u0 → u = u0) := by
  unfold storage.packed.OwnerMap.begin at h
  obtain ⟨⟨u, back⟩, hg, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.option.Option.get_or_insert_with core.option.Option.unwrap_or_else at hg
  cases hu : o.undo with
  | none =>
    rw [hu] at hg
    simp only [storage.packed.OwnerMap.begin.closure.Insts.CoreOpsFunctionFnOnceTupleOwnerUndo.call_once,
      bind_ok] at hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
    exact ⟨rfl, _, v, rfl, vec_push_val hv, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  | some u0 =>
    rw [hu] at hg
    simp only [bind_ok] at hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
    exact ⟨rfl, u0, v, rfl, vec_push_val hv, fun h => by simp at h, fun _ h => Option.some.inj h⟩

/-- Journaling idle module views records one more empty checkpoint. -/
theorem ViewsIdle.begin {inp : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (h : ViewsIdle inp k)
    (hb : parse.views.ModuleViews.begin inp.views = Result.ok (mark, mv)) :
    ViewsIdle { inp with views := mv } (k + 1) := by
  unfold parse.views.ModuleViews.begin at hb
  obtain ⟨m, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m1, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m2, -, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨_, -, hb⟩ := bind_eq_ok hb
  obtain ⟨_, -, hb⟩ := bind_eq_ok hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
  obtain ⟨hfr, u, v, hu, hv, hnone, hsome⟩ := owner_begin_frame hom
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := h
  refine ⟨v1, v2, v3, v4, v5.begin hm3, v6.begin hm4, by rw [hfr]; exact v7, by rw [hfr]; exact v8,
    by rw [hfr]; exact v9, by rw [hfr]; exact v10, fun n => by rw [hfr]; exact v11 n, v12, ?_⟩
  show match om.undo with
    | none => k + 1 = 0
    | some u => 0 < k + 1 ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize)
  rw [hu]
  have hlen0 : inp.views.owners.len = 0#usize := v9
  cases ho : inp.views.owners.undo with
  | none =>
    rw [ho] at v13
    obtain ⟨he, hc⟩ := hnone ho
    subst v13
    refine ⟨Nat.zero_lt_one, he, ?_⟩
    rw [hv, hc, hlen0]
    simp [alloc.vec.Vec.len, he]
    rfl
  | some u0 =>
    rw [ho] at v13
    obtain rfl := hsome u0 ho
    obtain ⟨hk, he, hc⟩ := v13
    refine ⟨Nat.succ_pos _, he, ?_⟩
    rw [hv, hc, hlen0, List.replicate_succ']
    simp [alloc.vec.Vec.len, he]
    rfl

/-- New idle views replace the views of the core. -/
theorem InputCore.withViews {inp : parse.Input} {rows : U32 → Option env.Decl} {k k' : Nat}
    {mv : parse.views.ModuleViews} (hc : InputCore inp rows k) (hv : ViewsIdle { inp with views := mv } k') :
    InputCore { inp with views := mv } rows k' :=
  { rows := hc.rows, partialShape := hc.partialShape, keys := hc.keys, compactNone := hc.compactNone,
    store := hc.store, levels := hc.levels, inst := hc.inst, unpacked := hc.unpacked, views := hv,
    fingerprints := hc.fingerprintsTo ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩ rfl hv hc.store hc.levels
      hc.keys.tables.2.1 }

/-- A refused journal start only clears the checking cache. -/
theorem begin_transaction_err {ev ev' : env.Environment} {e : error_ast.Error error.Diagnostic}
    (h : env.Environment.begin_transaction ev = Result.ok (.Err e, ev')) :
    ev' = { ev with checking_cache := none } := by
  unfold env.Environment.begin_transaction at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  iterate 10 obtain ⟨_, -, h⟩ := bind_eq_ok h
  simp at h

theorem envAgrees_cache (ev : env.Environment) : EnvAgrees { ev with checking_cache := none } ev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Opening a checkpoint after its flush keeps the core, with one more open frame on success. -/
theorem InputCore.checkpointAfterFlush (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {k : Nat} {snaps : List env.Environment} {owner : Option U64}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hc : InputCore inp rows k) (hj : EnvJournaled inp.env snaps)
    (h : parse.transaction.Input.checkpoint_after_flush inp owner = Result.ok (r, inp')) :
    InputCore inp' rows (match r with | .Ok _ => k + 1 | .Err _ => k) := by
  unfold parse.transaction.Input.checkpoint_after_flush at h
  obtain ⟨r0, -, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    try simp only at h
    obtain ⟨e1, -, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hc
  | Ok o =>
    try simp only at h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    have hf := hc.freeze hArc ht
    obtain ⟨⟨r1, e⟩, hbeg, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r1 with
    | Err e1 =>
      try simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have he := begin_transaction_err hbeg
      subst he
      exact hf.envAgree (envAgrees_cache _) (.inl rfl) hc.keys.tables.1 hc.keys.tables.2.1 ⟨rfl, rfl⟩ rfl
    | Ok n =>
      try simp only at h
      obtain ⟨im, -, h⟩ := bind_eq_ok h
      obtain ⟨im1, -, h⟩ := bind_eq_ok h
      obtain ⟨im2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨mark, mv⟩, hmv, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨parent, o'⟩, -, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨tc, -, h⟩ := bind_eq_ok h
      obtain ⟨deps, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨-, hag, -, hwN, hwK, hcc⟩ := env_begin_journaled hArc hj hc.keys.tables.1 hc.keys.tables.2.1 hbeg
      obtain ⟨-, -, -, -, hfN, hfK⟩ :=
        Layered.Stateful.env_begin_agrees hbeg hc.keys.tables.1 hc.keys.tables.2.1
      have hcomp : e.compact_name_intern = inp.env.compact_name_intern := by
        unfold env.Environment.begin_transaction at hbeg
        dsimp only at hbeg
        obtain ⟨_, -, hbeg⟩ := bind_eq_ok hbeg
        obtain ⟨b1, -, hbeg⟩ := bind_eq_ok hbeg
        split at hbeg
        · obtain ⟨_, -, hbeg⟩ := bind_eq_ok hbeg
          cases (Prod.mk.inj (Result.ok_injective hbeg)).1
        obtain ⟨b2, -, hbeg⟩ := bind_eq_ok hbeg
        split at hbeg
        · obtain ⟨_, -, hbeg⟩ := bind_eq_ok hbeg
          cases (Prod.mk.inj (Result.ok_injective hbeg)).1
        iterate 10 obtain ⟨_, -, hbeg⟩ := bind_eq_ok hbeg
        cases (Prod.mk.inj (Result.ok_injective hbeg)).2
        rfl
      have he := hf.envAgree hag (.inl hcc) hwN hwK ⟨hfN, hfK⟩ hcomp
      have hw := he.withViews (ViewsIdle.begin he.views hmv)
      exact hw.congr rfl rfl rfl rfl rfl

/-! ### Committing the innermost checkpoint -/

theorem map_commit_frame {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.commit H E S m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.commit at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, _⟩, _, h⟩ := bind_eq_ok h
  cases o1 <;>
    simp only [Aeneas.Std.uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none,
      Option.isNone_some, ↓reduceIte, Bool.false_eq_true] at h <;>
    cases Result.ok_injective h <;> rfl

theorem MapIdle.commit {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' k := by
  obtain ⟨hlen, hlook, hj⟩ := h
  rw [List.replicate_succ'] at hj
  obtain ⟨hj', hsnap, hflat⟩ := journaled_commit _ _ _ hj hb
  have hfr := map_commit_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · rw [hfr]; exact hlen
  · have hget : lookupU32Key m' n = lookupU32Key m n :=
      map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
        (congrArg Prod.fst hsnap) hflat n
    rw [hget]; exact hlook n
  · rw [hsnap]
    exact hj'

theorem owner_commit_frame {o o' : storage.packed.OwnerMap} (h : storage.packed.OwnerMap.commit o = Result.ok o') :
    o' = { o with undo := o'.undo } ∧ ∃ u, o.undo = some u ∧
      ((u.checkpoints.val.dropLast = [] ∧ o'.undo = none) ∨
        ∃ v, u.checkpoints.val.dropLast ≠ [] ∧ v.val = u.checkpoints.val.dropLast ∧
          o'.undo = some { u with checkpoints := v }) := by
  unfold storage.packed.OwnerMap.commit at h
  split at h
  · simp at h
  · rename_i u hu
    obtain ⟨⟨o1, v⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hv := (vec_pop_last hp).1
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, u, hu, .inl ⟨?_, rfl⟩⟩
      rw [← hv]
      simpa using hemp
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, u, hu, .inr ⟨v, ?_, hv, rfl⟩⟩
      rw [← hv]
      simpa using hemp

/-- Committing idle module views drops one empty checkpoint. -/
theorem ViewsIdle.commit {inp : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (h : ViewsIdle inp (k + 1)) (hm : mark.current = none)
    (hb : parse.views.ModuleViews.commit inp.views mark = Result.ok mv) :
    ViewsIdle { inp with views := mv } k := by
  unfold parse.views.ModuleViews.commit at hb
  obtain ⟨m, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m1, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m2, -, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := h
  dsimp only at hb
  simp only [hm, v2, core.option.Option.is_none, core.option.Option.is_some, Option.isNone_none,
    Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hb
  cases Result.ok_injective hb
  obtain ⟨hfr, u, hu, hcases⟩ := owner_commit_frame hom
  refine ⟨v1, by simpa using v2, v3, v4, v5.commit hm3, v6.commit hm4, by rw [hfr]; exact v7, by rw [hfr]; exact v8,
    by rw [hfr]; exact v9, by rw [hfr]; exact v10, fun n => by rw [hfr]; exact v11 n, v12, ?_⟩
  show match om.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)
  rw [hu] at v13
  obtain ⟨-, he, hc⟩ := v13
  rw [hc, List.replicate_succ', List.dropLast_concat] at hcases
  rcases hcases with ⟨hnil, hnone⟩ | ⟨v, hne, hv, hsome⟩
  · rw [hnone]
    simpa using hnil
  · rw [hsome]
    exact ⟨Nat.pos_of_ne_zero fun h0 => hne (by rw [h0]; rfl), he, hv⟩

/-- Committing the environment journal keeps the core. -/
theorem InputCore.envCommit (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {snaps : List env.Environment} {e0 ev' : env.Environment} (hc : InputCore inp rows k)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (h : env.Environment.commit_transaction inp.env = Result.ok ev') :
    InputCore { inp with env := ev' } rows k := by
  obtain ⟨-, hag, hn, hk, hcc⟩ := env_commit_journaled hArc hj h
  have hcomp : ev'.compact_name_intern = inp.env.compact_name_intern := by
    unfold env.Environment.commit_transaction at h
    iterate 9 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  exact hc.envAgree hag (.inr hcc) (hn ▸ hc.keys.tables.1) (hk ▸ hc.keys.tables.2.1) ⟨by rw [hn], by rw [hk]⟩ hcomp

end Layered.Session
