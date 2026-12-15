import Layered.Session.Transactions
import Layered.Session.Import
import Layered.Check.FlushFrames
import Layered.Check.CallFacts

/-!
# The physical core across a flush

A flush settles the pending batch, dispatches the queued jobs and settles them again. Settling and dispatching retire, freeze and fork the term arenas without changing a cell, check against a snapshot of the environment that is retired with the batch, and write only the terms, the environment's snapshot leases, the queues, the store pool and the poison bit: the views, the root flag and the fingerprint caches are untouched. The verdict's diagnostic is then imported into the settled terms, which keeps the core as well.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Terms -/

/-- New terms with every node and level cell of the input's terms and the same arena backings keep the core. -/
theorem InputCore.terms {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {t' : term.Terms}
    (hc : InputCore inp rows k) (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels)
    (hinst : InstOK t') (hcN : ∀ i, termCell t'.scope i = termCell inp.t.scope i)
    (hcL : ∀ i, arenaCell t'.u.levels i = arenaCell inp.t.u.levels i)
    (hback : TermsFlatBasesKept inp.t t') :
    InputCore { inp with t := t' } rows k := by
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := hc.unpacked
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hback
  have hv : ViewsIdle { inp with t := t' } k := hc.views.congr rfl rfl
  exact ⟨hc.rows, hc.partialShape, hc.keys, hc.compactNone, hok, hlw, hinst,
    ⟨b1.trans u1, b2.trans u2, b3.trans u3, b4.trans u4, b5.trans u5, b6.trans u6, b7.trans u7,
      b8.trans u8, b9.trans u9, u10, u11, u12, u13, u14⟩,
    hv,
    hc.fingerprintsTo ⟨fun i x hx => (by rw [hcN]; exact hx), fun i x hx => (by rw [hcL]; exact hx),
      fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩ rfl hv⟩

theorem terms_retire_map_flat {t t' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.retire t lease = Result.ok t') : t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.retire at h
  obtain ⟨s, _, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.retire at hu
  obtain ⟨a, _, hu⟩ := bind_eq_ok hu
  obtain ⟨i, hi, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  unfold verified_interner.Interner.retire at hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  rfl

/-- The worker shares the caller’s universe map base. -/
theorem terms_fork_leased_child_map_base {t child parent' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.fork_leased t = .ok ((child, lease), parent')) :
    child.u.map.base = t.u.map.base := by
  unfold term.Terms.fork_leased at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨u, lv, mp⟩, u1⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).1).1
  unfold term.Universes.fork_leased at hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨m, ml⟩, i⟩, hi, hu⟩ := bind_eq_ok hu
  cases (Prod.mk.inj (Result.ok_injective hu)).1
  unfold verified_interner.Interner.fork_leased at hi
  iterate 5 obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨base, cloned, hi⟩ := bind_eq_ok hi
  change Result.ok t.u.map.base = .ok base at cloned
  cases Result.ok_injective cloned
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hi)).1).1
  rfl

theorem terms_fork_leased_map_flat {t child parent' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    parent'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.fork_leased at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨u, lv, mp⟩, u1⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  unfold term.Universes.fork_leased at hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨m, ml⟩, i⟩, hi, hu⟩ := bind_eq_ok hu
  cases (Prod.mk.inj (Result.ok_injective hu)).2
  unfold verified_interner.Interner.fork_leased at hi
  iterate 7 (obtain ⟨_, _, hi⟩ := bind_eq_ok hi)
  cases (Prod.mk.inj (Result.ok_injective hi)).2
  rfl

private theorem terms_retire_backing {t t' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.retire t lease = Result.ok t') : TermsFlatBasesKept t t' := by
  have hmap := terms_retire_map_flat h
  unfold term.Terms.retire at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.retire at hs
  obtain ⟨a0, h0, hs⟩ := bind_eq_ok hs
  obtain ⟨a1, h1, hs⟩ := bind_eq_ok hs
  obtain ⟨a2, h2, hs⟩ := bind_eq_ok hs
  obtain ⟨a3, h3, hs⟩ := bind_eq_ok hs
  obtain ⟨a4, h4, hs⟩ := bind_eq_ok hs
  obtain ⟨a5, h5, hs⟩ := bind_eq_ok hs
  obtain ⟨a6, h6, hs⟩ := bind_eq_ok hs
  obtain ⟨_, -, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  unfold term.Universes.retire at hu
  obtain ⟨al, hl, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  exact ⟨by rw [(arena_retire_ok h0).1], by rw [(arena_retire_ok h1).1],
    by rw [(arena_retire_ok h2).1], by rw [(arena_retire_ok h3).1],
    by rw [(arena_retire_ok h4).1], by rw [(arena_retire_ok h5).1],
    by rw [(arena_retire_ok h6).1], by rw [(arena_retire_ok hl).1], hmap⟩

private theorem arena_fork_leased_parent_same {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a child parent : verified_arena.Arena α} {lease : verified_arena.ArenaLease}
    (h : verified_arena.Arena.fork_leased a = Result.ok ((child, lease), parent)) :
    a.tail.val = [] ∧ child.base = a.base ∧ child.tail.val = [] ∧
      parent.base = a.base ∧ parent.tail = a.tail := by
  unfold verified_arena.Arena.fork_leased at h
  obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hbEmp
  cases Result.ok_injective hbEmp
  obtain ⟨uM1, hM1, h⟩ := bind_eq_ok h
  cases uM1
  have hTailNil : a.tail.val = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using massert_ok hM1)
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, -⟩, rfl⟩ := hinj
  exact ⟨hTailNil, rfl, rfl, rfl, rfl⟩

private theorem arenaReads_of_base_tail {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a b : verified_arena.Arena α} (hb : b.base = a.base) (ht : b.tail = a.tail) :
    Layered.Stateful.ArenaReads a b := by
  have hcell : arenaCell b = arenaCell a := by
    funext k
    unfold arenaCell verified_arena.Arena.try_get
    rw [hb, ht]
  have hlen : arenaLen b = arenaLen a := by
    change b.base.len.val + b.tail.val.length = a.base.len.val + a.tail.val.length
    rw [hb, ht]
  exact ⟨fun hw => {
    cells := fun i hi => by rw [hcell]; exact hw.cells i (hlen ▸ hi)
    past := fun i hi => by rw [hcell]; exact hw.past i (hlen ▸ hi)
    base := hb ▸ hw.base
    bounded := by rw [hlen]; exact hw.bounded }, hcell, hlen⟩

private theorem arenaReads_of_fork_child {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a b : verified_arena.Arena α} (ht0 : a.tail.val = []) (hb : b.base = a.base) (ht : b.tail.val = []) :
    Layered.Stateful.ArenaReads a b := by
  have hteq : b.tail = a.tail := by
    cases hbt : b.tail with | mk vb hbp =>
    cases hat : a.tail with | mk va hap =>
    simp only [hbt, hat] at ht ht0
    subst ht; subst ht0; rfl
  exact arenaReads_of_base_tail hb hteq

private theorem terms_fork_leased_parent {t child parent' : term.Terms} {lease : term.TermsLease}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    StoreOK parent'.u.levels parent'.scope ∧ LevelArenaWF parent'.u.levels ∧ InstOK parent' ∧
      (∀ k, termCell parent'.scope k = termCell t.scope k) ∧
      (∀ k, arenaCell parent'.u.levels k = arenaCell t.u.levels k) ∧
      TermsFlatBasesKept t parent' := by
  have hmap := terms_fork_leased_map_flat h
  unfold term.Terms.fork_leased at h
  obtain ⟨⟨⟨scC, _⟩, scP⟩, hsc, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨uC, _, _⟩, uP⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, -⟩, rfl⟩ := hinj
  unfold scope_backend.Storage.fork_leased at hsc
  obtain ⟨⟨⟨pC, _⟩, pP⟩, hp, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨eC, _⟩, eP⟩, he, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨laC, _⟩, laP⟩, hla, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨wC, _⟩, wP⟩, hw, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨nC, _⟩, nP⟩, hn, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨stC, _⟩, stP⟩, hst, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨fbC, _⟩, fbP⟩, hfb, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨hC, _⟩, hP⟩, hh, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, -, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, -, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, -, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, -, hsc⟩ := bind_eq_ok hsc
  obtain ⟨lenI, hlenI, hsc⟩ := bind_eq_ok hsc
  have hscInj := Result.ok_injective hsc
  simp only [Prod.mk.injEq] at hscInj
  obtain ⟨⟨rfl, -⟩, rfl⟩ := hscInj
  unfold term.Universes.fork_leased at hu
  obtain ⟨⟨⟨lC, _⟩, lP⟩, hl, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨_, _⟩, _⟩, -, hu⟩ := bind_eq_ok hu
  have huInj := Result.ok_injective hu
  simp only [Prod.mk.injEq] at huInj
  obtain ⟨⟨rfl, -⟩, rfl⟩ := huInj
  obtain ⟨tp0, cpB, cpT, ppB, ppT⟩ := arena_fork_leased_parent_same hp
  obtain ⟨te0, ceB, ceT, peB, peT⟩ := arena_fork_leased_parent_same he
  obtain ⟨tla0, claB, claT, plaB, plaT⟩ := arena_fork_leased_parent_same hla
  obtain ⟨tw0, cwB, cwT, pwB, pwT⟩ := arena_fork_leased_parent_same hw
  obtain ⟨tn0, cnB, cnT, pnB, pnT⟩ := arena_fork_leased_parent_same hn
  obtain ⟨ts0, csB, csT, psB, psT⟩ := arena_fork_leased_parent_same hst
  obtain ⟨-, -, -, pfbB, pfbT⟩ := arena_fork_leased_parent_same hfb
  obtain ⟨-, -, -, plB, plT⟩ := arena_fork_leased_parent_same hl
  have rP := arenaReads_of_base_tail ppB ppT
  have rE := arenaReads_of_base_tail peB peT
  have rLA := arenaReads_of_base_tail plaB plaT
  have rW := arenaReads_of_base_tail pwB pwT
  have rN := arenaReads_of_base_tail pnB pnT
  have rS := arenaReads_of_base_tail psB psT
  have rFB := arenaReads_of_base_tail pfbB pfbT
  have rL := arenaReads_of_base_tail plB plT
  have rPC := arenaReads_of_fork_child tp0 cpB cpT
  have rEC := arenaReads_of_fork_child te0 ceB ceT
  have rLAC := arenaReads_of_fork_child tla0 claB claT
  have rWC := arenaReads_of_fork_child tw0 cwB cwT
  have rNC := arenaReads_of_fork_child tn0 cnB cnT
  have rSC := arenaReads_of_fork_child ts0 csB csT
  let s0 : scope_backend.Storage := t.scope
  let scP : scope_backend.Storage :=
    { s0 with packed := pP, extra := eP, level_args := laP, wide_masks := wP,
      nats := nP, strs := stP, free_bounds := fbP, hints := hP }
  have hTO : Layered.Stateful.TermStoreSame t.scope scP :=
    ⟨rP, rE, rLA, rW, rN, rS, rFB, rfl, fun _ => rfl,
      by change t.scope.base_len.val ≤ arenaLen pP; rw [rP.len]; exact hok.terms.freeBounds.baseLen,
      hok.terms.freeBounds.baseBelowTail⟩
  have hblF : lenI.val = termLen t.scope := by
    have := arena_len_of_bounded (rP.wf hok.terms.store.packed).bounded hlenI
    rw [this, rP.len]; rfl
  have ⟨-, hcO⟩ := hok.hints.of_fork_leased
    ⟨fun k x hx => by rw [rPC.cell]; exact hx, fun k x hx => by rw [rEC.cell]; exact hx,
     fun k x hx => by rw [rLAC.cell]; exact hx, fun k x hx => by rw [rWC.cell]; exact hx,
     fun k x hx => by rw [rNC.cell]; exact hx, fun k x hx => by rw [rSC.cell]; exact hx⟩
    rPC.len hblF
    ⟨fun k x hx => by rw [rP.cell]; exact hx, fun k x hx => by rw [rE.cell]; exact hx,
     fun k x hx => by rw [rLA.cell]; exact hx, fun k x hx => by rw [rW.cell]; exact hx,
     fun k x hx => by rw [rN.cell]; exact hx, fun k x hx => by rw [rS.cell]; exact hx⟩
    rP.len rfl hh
  have hSS : Layered.Stateful.StoreSame t.scope scP :=
    ⟨hTO, rfl, rfl, rfl, rfl, rfl, hcO⟩
  have hPhys := Layered.Stateful.TermsPhysOK.of_same ⟨hok, hlw, hinst⟩ hSS rL rfl rfl rfl
  exact ⟨hPhys.store, hPhys.levels, hPhys.inst, fun k => congrFun hTO.termCell k,
    fun k => congrFun rL.cell k,
    ⟨by rw [ppB], by rw [peB], by rw [plaB], by rw [pwB], by rw [pnB], by rw [psB],
      by rw [pfbB], by rw [plB], hmap⟩⟩

/-! ### The settlement loop -/

/-- Every returned run of the settlement loop retires leases only: the terms keep every cell, their well-formedness and the level-interner base, whatever the workers returned. -/
theorem settle_loop_terms (batch : parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (inp : parse.Input) (seen : alloc.vec.Vec Bool)
      (count : Usize) (coverage : Bool) (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (out : parse.Input × alloc.vec.Vec Bool × Usize × Bool ×
        Option (Usize × (error_ast.Error error.Diagnostic)) × Option (Usize × (error_ast.Error error.Diagnostic))),
      StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      parse.Input.settle_batch_loop iter inp batch seen count coverage earliest panic1 = Result.ok out →
      out.1 = { inp with t := out.1.t, large_checking_release := out.1.large_checking_release, stores := out.1.stores } ∧
      StoreOK out.1.t.u.levels out.1.t.scope ∧ LevelArenaWF out.1.t.u.levels ∧ InstOK out.1.t ∧
      (∀ k, termCell out.1.t.scope k = termCell inp.t.scope k) ∧
      (∀ k, arenaCell out.1.t.u.levels k = arenaCell inp.t.u.levels k) ∧
      TermsFlatBasesKept inp.t out.1.t := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter inp seen count coverage earliest panic1 out hok hlw hinst h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, hok, hlw, hinst, fun _ => rfl, fun _ => rfl, TermsFlatBasesKept.refl _⟩
  | some d =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybe_store, large_release, lost, covered⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨e1, p2⟩, -, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, alloc.vec.Vec.deref_mut, bind_ok] at h
    obtain ⟨⟨o1, s3⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨hok', hlw', hinst', -, -, hcN', hcL'⟩ := terms_retire_ok hok hlw hinst ht'
    have hbk' := terms_retire_backing ht'
    cases o1 with
    | none =>
      obtain ⟨hfr, hok2, hlw2, hinst2, hcN2, hcL2, hbk2⟩ := ih _ _ _ _ _ _ _ _ hok' hlw' hinst' h
      exact ⟨by rw [hfr], hok2, hlw2, hinst2, fun k => (hcN2 k).trans (hcN' k),
        fun k => (hcL2 k).trans (hcL' k), hbk'.trans hbk2⟩
    | some n =>
      obtain ⟨hfr, hok2, hlw2, hinst2, hcN2, hcL2, hbk2⟩ := ih _ _ _ _ _ _ _ _ hok' hlw' hinst' h
      exact ⟨by rw [hfr], hok2, hlw2, hinst2, fun k => (hcN2 k).trans (hcN' k),
        fun k => (hcL2 k).trans (hcL' k), hbk'.trans hbk2⟩

/-! ### Steps of a settlement -/

/-- `b` keeps what the core reads of `a`: the views, root flag and fingerprint caches, every term cell
with the terms' well-formedness and whether each term/level/map arena has a flat backing (`isNone`,
rather than flat-tail identity, since `Terms::freeze` can append to a flat tail), and an agreeing
environment with the same checking cache, compact interner and name arenas with the same backing
presence. -/
structure SettleFrame (a b : parse.Input) : Prop where
  views : b.views = a.views
  root : b.root = a.root
  fingerprints : b.fingerprints = a.fingerprints
  store : StoreOK b.t.u.levels b.t.scope
  levels : LevelArenaWF b.t.u.levels
  inst : InstOK b.t
  nodes : ∀ k, termCell b.t.scope k = termCell a.t.scope k
  levelCells : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k
  termsBacking :
    b.t.scope.packed.base.flat.isNone = a.t.scope.packed.base.flat.isNone ∧
    b.t.scope.extra.base.flat.isNone = a.t.scope.extra.base.flat.isNone ∧
    b.t.scope.level_args.base.flat.isNone = a.t.scope.level_args.base.flat.isNone ∧
    b.t.scope.wide_masks.base.flat.isNone = a.t.scope.wide_masks.base.flat.isNone ∧
    b.t.scope.nats.base.flat.isNone = a.t.scope.nats.base.flat.isNone ∧
    b.t.scope.strs.base.flat.isNone = a.t.scope.strs.base.flat.isNone ∧
    b.t.scope.free_bounds.base.flat.isNone = a.t.scope.free_bounds.base.flat.isNone ∧
    b.t.u.levels.base.flat.isNone = a.t.u.levels.base.flat.isNone ∧
    b.t.u.map.base.flat.isNone = a.t.u.map.base.flat.isNone
  env : EnvAgrees b.env a.env
  cache : b.env.checking_cache = a.env.checking_cache
  compact : b.env.compact_name_intern = a.env.compact_name_intern
  namesWF : ArenaWF b.env.names
  keysWF : ArenaWF b.env.name_keys
  backing : b.env.names.base.flat.isNone = a.env.names.base.flat.isNone ∧
    b.env.name_keys.base.flat.isNone = a.env.name_keys.base.flat.isNone

theorem SettleFrame.trans {a b c : parse.Input} (h₁ : SettleFrame a b) (h₂ : SettleFrame b c) : SettleFrame a c where
  views := h₂.views.trans h₁.views
  root := h₂.root.trans h₁.root
  fingerprints := h₂.fingerprints.trans h₁.fingerprints
  store := h₂.store
  levels := h₂.levels
  inst := h₂.inst
  nodes k := (h₂.nodes k).trans (h₁.nodes k)
  levelCells k := (h₂.levelCells k).trans (h₁.levelCells k)
  termsBacking :=
    ⟨h₂.termsBacking.1.trans h₁.termsBacking.1,
     h₂.termsBacking.2.1.trans h₁.termsBacking.2.1,
     h₂.termsBacking.2.2.1.trans h₁.termsBacking.2.2.1,
     h₂.termsBacking.2.2.2.1.trans h₁.termsBacking.2.2.2.1,
     h₂.termsBacking.2.2.2.2.1.trans h₁.termsBacking.2.2.2.2.1,
     h₂.termsBacking.2.2.2.2.2.1.trans h₁.termsBacking.2.2.2.2.2.1,
     h₂.termsBacking.2.2.2.2.2.2.1.trans h₁.termsBacking.2.2.2.2.2.2.1,
     h₂.termsBacking.2.2.2.2.2.2.2.1.trans h₁.termsBacking.2.2.2.2.2.2.2.1,
     h₂.termsBacking.2.2.2.2.2.2.2.2.trans h₁.termsBacking.2.2.2.2.2.2.2.2⟩
  env := h₂.env.trans h₁.env
  cache := h₂.cache.trans h₁.cache
  compact := h₂.compact.trans h₁.compact
  namesWF := h₂.namesWF
  keysWF := h₂.keysWF
  backing := ⟨h₂.backing.1.trans h₁.backing.1, h₂.backing.2.trans h₁.backing.2⟩

/-- The core moves along a settlement frame. -/
theorem InputCore.settle {a b : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore a rows k) (hf : SettleFrame a b) : InputCore b rows k := by
  have keep : ∀ {β : Type} {o o' : Option β}, o'.isNone = o.isNone → o = none → o' = o := by
    intro β o o' he ho
    subst ho
    simpa using he
  have h1 := hc.envAgree hf.env (.inr hf.cache) hf.namesWF hf.keysWF hf.backing hf.compact
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, -⟩ := hc.unpacked
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hf.termsBacking
  have hback : TermsFlatBasesKept a.t b.t :=
    ⟨keep f1 u1, keep f2 u2, keep f3 u3, keep f4 u4, keep f5 u5, keep f6 u6, keep f7 u7,
      keep f8 u8, keep f9 u9⟩
  have h2 := h1.terms (t' := b.t) hf.store hf.levels hf.inst hf.nodes hf.levelCells hback
  exact h2.congr rfl rfl hf.views hf.root hf.fingerprints

/-- A settlement step that rewrites only terms with the same cells, well-formedness and arena backings, or fields the core does not read. -/
theorem SettleFrame.ofTerms {a : parse.Input} (hnt : FlushNameTablesOK a.env) {b : parse.Input}
    (hv : b.views = a.views) (hr : b.root = a.root) (hfp : b.fingerprints = a.fingerprints) (he : b.env = a.env)
    (hok' : StoreOK b.t.u.levels b.t.scope) (hlw' : LevelArenaWF b.t.u.levels) (hinst' : InstOK b.t)
    (hcN : ∀ k, termCell b.t.scope k = termCell a.t.scope k)
    (hcL : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k)
    (hback : TermsFlatBasesKept a.t b.t) : SettleFrame a b where
  views := hv
  root := hr
  fingerprints := hfp
  store := hok'
  levels := hlw'
  inst := hinst'
  nodes := hcN
  levelCells := hcL
  termsBacking :=
    ⟨congrArg Option.isNone hback.1, congrArg Option.isNone hback.2.1,
     congrArg Option.isNone hback.2.2.1, congrArg Option.isNone hback.2.2.2.1,
     congrArg Option.isNone hback.2.2.2.2.1, congrArg Option.isNone hback.2.2.2.2.2.1,
     congrArg Option.isNone hback.2.2.2.2.2.2.1, congrArg Option.isNone hback.2.2.2.2.2.2.2.1,
     congrArg Option.isNone hback.2.2.2.2.2.2.2.2⟩
  env := he ▸ EnvAgrees.refl a.env
  cache := congrArg env.Environment.checking_cache he
  compact := congrArg env.Environment.compact_name_intern he
  namesWF := he ▸ hnt.1
  keysWF := he ▸ hnt.2.1
  backing := ⟨by rw [he], by rw [he]⟩

/-- Rechecking a reordered batch on a forked copy of the frozen terms is a settlement step. -/
theorem recheck_frame {a b : parse.Input} {batch : parse.Batch} {seen : Slice Bool}
    {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.recheck a batch seen before = Result.ok (o, b)) :
    SettleFrame a b ∧ b.env = a.env := by
  unfold parse.Input.recheck at h
  obtain ⟨⟨⟨terms, lease⟩, t⟩, hfk, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨store, self1⟩, hps, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, progress⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨hok1, hlw1, hinst1, hcN1, hcL1, hbk1⟩ := terms_fork_leased_parent hok hlw hinst hfk
  obtain ⟨hpsEq, -, -⟩ := pooled_store_frame hps
  have ht1 : self1.t = t := by rw [hpsEq]
  have hev1 : self1.env = a.env := by rw [hpsEq]
  have hvw1 : self1.views = a.views := by rw [hpsEq]
  have hrt1 : self1.root = a.root := by rw [hpsEq]
  have hfp1 : self1.fingerprints = a.fingerprints := by rw [hpsEq]
  cases r with
  | Ok p =>
    rcases p with ⟨found, store1⟩
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t1, hret, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hok2, hlw2, hinst2, -, -, hcN2, hcL2⟩ := terms_retire_ok (ht1 ▸ hok1) (ht1 ▸ hlw1) (ht1 ▸ hinst1) hret
    have hbk2 := hbk1.trans (ht1 ▸ terms_retire_backing hret)
    exact ⟨SettleFrame.ofTerms hnt hvw1 hrt1 hfp1 hev1 hok2 hlw2 hinst2
      (fun k => (hcN2 k).trans (by rw [ht1]; exact hcN1 k))
      (fun k => (hcL2 k).trans (by rw [ht1]; exact hcL1 k)) hbk2, hev1⟩
  | Err _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t1, hret, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hok2, hlw2, hinst2, -, -, hcN2, hcL2⟩ := terms_retire_ok (ht1 ▸ hok1) (ht1 ▸ hlw1) (ht1 ▸ hinst1) hret
    have hbk2 := hbk1.trans (ht1 ▸ terms_retire_backing hret)
    exact ⟨SettleFrame.ofTerms hnt hvw1 hrt1 hfp1 hev1 hok2 hlw2 hinst2
      (fun k => (hcN2 k).trans (by rw [ht1]; exact hcN1 k))
      (fun k => (hcL2 k).trans (by rw [ht1]; exact hcL1 k)) hbk2, hev1⟩

theorem FlushNameTablesOK.agree {ev ev' : env.Environment} (h : FlushNameTablesOK ev) (hE : EnvAgrees ev' ev)
    (hwN' : ArenaWF ev'.names) (hwK' : ArenaWF ev'.name_keys) : FlushNameTablesOK ev' := by
  obtain ⟨hwN, hwK, hlen, hk0, hn0, hname, hdisp⟩ := h
  have hcN := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  refine ⟨hwN', hwK', ?_, ?_, ?_, fun q n hq => ?_, fun i k hi hk => ?_⟩
  · rw [arenaLen_agree hwN hwN' hE.2.2.2.2.2.2.1, arenaLen_agree hwK hwK' hE.2.2.2.2.2.2.2, hlen]
  · rw [hcK]; exact hk0
  · rw [hcN]; exact hn0
  · rw [nameGet_agree hE] at hq; rw [hcN]; exact hname q n hq
  · rw [hcK] at hk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi hk
    exact ⟨d, by rw [keyDisplay_agree hwN hwN' hE.2.2.2.2.2.2.1]; exact hd, by rw [hcN]; exact hc⟩

private theorem release_batch_frame {a b : parse.Input} {batch : parse.Batch}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.release_batch a batch = Result.ok b) :
    SettleFrame a b ∧ FlushNameTablesOK b.env := by
  unfold parse.Input.release_batch at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨e, hret, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.retire_snapshot at hret
  obtain ⟨aN, haN, hret⟩ := bind_eq_ok hret
  obtain ⟨aK, haK, hret⟩ := bind_eq_ok hret
  obtain ⟨dl, -, hret⟩ := bind_eq_ok hret
  obtain ⟨nl, -, hret⟩ := bind_eq_ok hret
  cases Result.ok_injective hret
  obtain ⟨hnb, hntail, -, -⟩ := arena_retire_ok haN
  obtain ⟨hkb, hktail, -, -⟩ := arena_retire_ok haK
  have rN := arenaReads_of_base_tail hnb hntail
  have rK := arenaReads_of_base_tail hkb hktail
  have hwN' := rN.wf hnt.1
  have hwK' := rK.wf hnt.2.1
  have hE : EnvAgrees { a.env with names := aN, name_keys := aK, decls_ledger := dl, names_ledger := nl } a.env :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rN.vals hnt.1, rK.vals hnt.2.1⟩
  refine ⟨{
    views := rfl, root := rfl, fingerprints := rfl
    store := hok, levels := hlw, inst := hinst
    nodes := fun _ => rfl, levelCells := fun _ => rfl
    termsBacking := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    env := hE, cache := rfl, compact := rfl
    namesWF := hwN', keysWF := hwK'
    backing := ⟨by rw [hnb], by rw [hkb]⟩ }, hnt.agree hE hwN' hwK'⟩

/-- Every returned settlement is a settlement step followed by the import of its verdict's diagnostic into the settled terms. -/
theorem settle_batch_pre {a out : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.settle_batch a dispatched batch = Result.ok (r, out)) :
    ∃ (mid : parse.Input) (verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      SettleFrame a mid ∧ FlushNameTablesOK mid.env ∧
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 verdict mid.t =
        Result.ok (r, out.t) ∧
      out = { mid with t := out.t } := by
  have htail : ∀ {s : parse.Input} (verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      SettleFrame a s → FlushNameTablesOK s.env →
      (do
        let self2 ← parse.Input.release_batch s batch
        let (r1, c) ← core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 verdict self2.t
        Result.ok (r1, { self2 with t := c })) = Result.ok (r, out) →
      ∃ (mid : parse.Input) (v : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        SettleFrame a mid ∧ FlushNameTablesOK mid.env ∧
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 v mid.t =
          Result.ok (r, out.t) ∧ out = { mid with t := out.t } := by
    intro s verdict hfs hnts ht
    obtain ⟨self2, hrel, ht⟩ := bind_eq_ok ht
    obtain ⟨⟨r1, c⟩, hmap, ht⟩ := bind_eq_ok ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
    obtain ⟨hfr, hntr⟩ := release_batch_frame hfs.store hfs.levels hfs.inst hnts hrel
    exact ⟨self2, verdict, hfs.trans hfr, hntr, hmap, rfl⟩
  unfold parse.Input.settle_batch at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨seen, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, seen1, covered_count, coverage_ok, earliest, panic1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨hfr1, hok1, hlw1, hinst1, hcN1, hcL1, hbk1⟩ :=
    settle_loop_terms batch _ _ _ _ _ _ _ _ hok hlw hinst hloop
  dsimp only at hfr1 h
  have hev1 : self1.env = a.env := by rw [hfr1]
  have hsf1 : SettleFrame a self1 :=
    SettleFrame.ofTerms hnt (by rw [hfr1]) (by rw [hfr1]) (by rw [hfr1]) hev1
      hok1 hlw1 hinst1 hcN1 hcL1 hbk1
  have hnt1 : FlushNameTablesOK self1.env := hev1.symm ▸ hnt
  cases panic1 with
  | some p =>
    rcases p with ⟨_, err⟩
    exact htail (.Err err) hsf1 hnt1 h
  | none =>
    cases earliest with
    | none =>
      split at h
      · split at h
        · obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨b, _⟩, -, h⟩ := bind_eq_ok h
          split at h
          · exact htail (.Ok ()) hsf1 hnt1 h
          · obtain ⟨e, -, h⟩ := bind_eq_ok h
            exact htail (.Err e) hsf1 hnt1 h
        · obtain ⟨e, -, h⟩ := bind_eq_ok h
          exact htail (.Err e) hsf1 hnt1 h
      · obtain ⟨e, -, h⟩ := bind_eq_ok h
        exact htail (.Err e) hsf1 hnt1 h
    | some p =>
      rcases p with ⟨err_idx, err⟩
      split at h
      · split at h
        · obtain ⟨⟨o, self2⟩, hrec, h⟩ := bind_eq_ok h
          simp only [lift, bind_ok] at h
          obtain ⟨hfr2, hev2⟩ := recheck_frame hok1 hlw1 hinst1 hnt1 hrec
          exact htail (.Err (core.option.Option.unwrap_or o err)) (hsf1.trans hfr2) (hev2.symm ▸ hnt1) h
        · exact htail (.Err err) hsf1 hnt1 h
      · exact htail (.Err err) hsf1 hnt1 h

/-! ### Dispatch -/

/-- Joining the workers of an abandoned dispatch retires their leases only. -/
theorem join_abandoned_loop_frame :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (a b : parse.Input),
      StoreOK a.t.u.levels a.t.scope → LevelArenaWF a.t.u.levels → InstOK a.t → FlushNameTablesOK a.env →
      parse.Input.join_abandoned_loop iter a = Result.ok b → SettleFrame a b := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter a b hok hlw hinst hnt h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact SettleFrame.ofTerms hnt rfl rfl rfl rfl hok hlw hinst (fun _ => rfl) (fun _ => rfl)
      (TermsFlatBasesKept.refl _)
  | some d =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    obtain ⟨⟨_, store, large_release, _, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨hok', hlw', hinst', -, -, hcN', hcL'⟩ := terms_retire_ok hok hlw hinst ht'
    have hbk' := terms_retire_backing ht'
    cases store with
    | none =>
      have hsf1 : SettleFrame a { a with t := t', large_checking_release := a.large_checking_release || large_release } :=
        SettleFrame.ofTerms hnt rfl rfl rfl rfl hok' hlw' hinst' hcN' hcL' hbk'
      exact hsf1.trans (ih _ _ _ hok' hlw' hinst' hnt h)
    | some store1 =>
      obtain ⟨v, -, h⟩ := bind_eq_ok h
      have hsf1 : SettleFrame a { a with t := t', large_checking_release := a.large_checking_release || large_release, stores := v } :=
        SettleFrame.ofTerms hnt rfl rfl rfl rfl hok' hlw' hinst' hcN' hcL' hbk'
      exact hsf1.trans (ih _ _ _ hok' hlw' hinst' hnt h)

/-- Dispatching workers forks the terms for each one and, when a spawn fails, joins those already running: on either verdict a settlement step. -/
theorem dispatch_loop_frame {T1 : Type}
    (iM : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) parse.Work) :
    ∀ (it : core.ops.range.Range Usize) (a b : parse.Input) (wk : T1) (d : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String),
      StoreOK a.t.u.levels a.t.scope → LevelArenaWF a.t.u.levels → InstOK a.t → FlushNameTablesOK a.env →
      parse.Input.dispatch_loop iM it a wk d = Result.ok (r, b) → SettleFrame a b := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih it a b wk d r hok hlw hinst hnt h
  obtain ⟨⟨o, it1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact SettleFrame.ofTerms hnt rfl rfl rfl rfl hok hlw hinst (fun _ => rfl) (fun _ => rfl)
      (TermsFlatBasesKept.refl _)
  | some worker_id =>
    obtain ⟨⟨⟨terms, lease⟩, t⟩, hfk, h⟩ := bind_eq_ok h
    obtain ⟨⟨store, self1⟩, hps, h⟩ := bind_eq_ok h
    obtain ⟨⟨w, wk1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨runR, -, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hlw1, hinst1, hcN1, hcL1, hbk1⟩ := terms_fork_leased_parent hok hlw hinst hfk
    obtain ⟨hpsEq, -, -⟩ := pooled_store_frame hps
    have ht1 : self1.t = t := by rw [hpsEq]
    have hev1 : self1.env = a.env := by rw [hpsEq]
    have hsf1 : SettleFrame a self1 :=
      SettleFrame.ofTerms hnt (by rw [hpsEq]) (by rw [hpsEq]) (by rw [hpsEq]) hev1
        (ht1 ▸ hok1) (ht1 ▸ hlw1) (ht1 ▸ hinst1)
        (fun k => by rw [ht1]; exact hcN1 k) (fun k => by rw [ht1]; exact hcL1 k) (ht1 ▸ hbk1)
    have hnt1 : FlushNameTablesOK self1.env := hev1.symm ▸ hnt
    cases runR with
    | Ok handle =>
      obtain ⟨d1, -, h⟩ := bind_eq_ok h
      exact hsf1.trans (ih _ _ _ _ _ _ hsf1.store hsf1.levels hsf1.inst hnt1 h)
    | Err e =>
      obtain ⟨t1, hret, h⟩ := bind_eq_ok h
      obtain ⟨self2, hja, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hok2, hlw2, hinst2, -, -, hcN2, hcL2⟩ :=
        terms_retire_ok hsf1.store hsf1.levels hsf1.inst hret
      have hbk2 := terms_retire_backing hret
      have hsf2 : SettleFrame self1 { self1 with t := t1 } :=
        SettleFrame.ofTerms hnt1 rfl rfl rfl rfl hok2 hlw2 hinst2 hcN2 hcL2 hbk2
      unfold parse.Input.join_abandoned at hja
      obtain ⟨iterJ, -, hja⟩ := bind_eq_ok hja
      exact (hsf1.trans hsf2).trans (join_abandoned_loop_frame iterJ _ _ hok2 hlw2 hinst2 hnt1 hja)

private theorem snapshot_for_checking_frame {ev ev' : env.Environment}
    {env1 : alloc.sync.Arc env.Environment} {snap : env.SnapshotLease}
    (hnt : FlushNameTablesOK ev)
    (h : env.Environment.snapshot_for_checking ev = Result.ok ((env1, snap), ev')) :
    EnvAgrees ev' ev ∧ ev'.checking_cache = ev.checking_cache ∧
      ev'.compact_name_intern = ev.compact_name_intern ∧
      ArenaWF ev'.names ∧ ArenaWF ev'.name_keys ∧
      ev'.names.base.flat.isNone = ev.names.base.flat.isNone ∧
      ev'.name_keys.base.flat.isNone = ev.name_keys.base.flat.isNone ∧
      FlushNameTablesOK ev' := by
  unfold env.Environment.snapshot_for_checking at h
  obtain ⟨⟨b, a⟩, hfrN, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨uMb, hMb, h⟩ := bind_eq_ok h
  cases uMb
  have hbt : b = true := massert_ok hMb
  subst hbt
  obtain ⟨⟨b1, a1⟩, hfrK, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨uMb1, hMb1, h⟩ := bind_eq_ok h
  cases uMb1
  have hb1t : b1 = true := massert_ok hMb1
  subst hb1t
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨⟨⟨_, _⟩, a3⟩, hfkN, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨_, _⟩, a4⟩, hfkK, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  obtain ⟨-, rfl⟩ := Prod.mk.inj hinj
  obtain ⟨hwfN1, -, hcN1⟩ := arena_freeze_wf hnt.1 hfrN
  obtain ⟨hwfK1, -, hcK1⟩ := arena_freeze_wf hnt.2.1 hfrK
  have hbkN1 := (Layered.Stateful.arena_freeze_backing hfrN).2
  have hbkK1 := (Layered.Stateful.arena_freeze_backing hfrK).2
  obtain ⟨-, -, -, hnb3, hnt3⟩ := arena_fork_leased_parent_same hfkN
  obtain ⟨-, -, -, hkb4, hkt4⟩ := arena_fork_leased_parent_same hfkK
  have rN3 := arenaReads_of_base_tail hnb3 hnt3
  have rK4 := arenaReads_of_base_tail hkb4 hkt4
  have hwfN3 := rN3.wf hwfN1
  have hwfK4 := rK4.wf hwfK1
  have hvN3 : arenaVals a3 = arenaVals ev.names :=
    (rN3.vals hwfN1).trans (arenaVals_eq_of_cells hnt.1 hwfN1 (fun k => congrFun hcN1 k))
  have hvK4 : arenaVals a4 = arenaVals ev.name_keys :=
    (rK4.vals hwfK1).trans (arenaVals_eq_of_cells hnt.2.1 hwfK1 (fun k => congrFun hcK1 k))
  have hE : EnvAgrees { ev with names := a3, name_keys := a4, decls_ledger := _, names_ledger := _ } ev :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hvN3, hvK4⟩
  exact ⟨hE, rfl, rfl, hwfN3, hwfK4, by rw [hnb3]; exact hbkN1, by rw [hkb4]; exact hbkK1,
    hnt.agree hE hwfN3 hwfK4⟩

/-- Dispatching the queued jobs as a batch is a settlement step on either verdict. -/
theorem dispatch_batch_frame {a b : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch) (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.dispatch_batch a budgets useNsLex = Result.ok (r, b)) :
    SettleFrame a b ∧ FlushNameTablesOK b.env := by
  rcases budgets with ⟨store_base, store_max⟩
  unfold parse.Input.dispatch_batch at h
  obtain ⟨t, hfr, h⟩ := bind_eq_ok h
  obtain ⟨⟨v, v1⟩, -, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨sm, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨v3, order⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨env1, snap1⟩, e⟩, hsnap, h⟩ := bind_eq_ok h
  simp only [alloc.sync.Arc.clone] at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨workers, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, dispatched⟩, hdisp, h⟩ := bind_eq_ok h
  obtain ⟨hokF, hlwF, hinstF, hcNF, hcLF, -, -, -, -, -⟩ := terms_freeze_ok hok hlw hinst hfr
  obtain ⟨-, -, -, -, -, -, -, f1, f2, f3, f4, f5, f6, f7, -, -, -, -, -, fL, -, fM, -⟩ :=
    Layered.Stateful.terms_freeze_backing hfr
  obtain ⟨hEe, hccE, hciE, hwNe, hwKe, hbkNe, hbkKe, hnte⟩ := snapshot_for_checking_frame hnt hsnap
  have hsf0 : SettleFrame a { a with t := t, env := e, jobs := v3, stream_memo := sm } :=
    { views := rfl, root := rfl, fingerprints := rfl
      store := hokF, levels := hlwF, inst := hinstF
      nodes := hcNF, levelCells := hcLF
      termsBacking := ⟨f1, f2, f3, f4, f5, f6, f7, fL, fM⟩
      env := hEe, cache := hccE, compact := hciE
      namesWF := hwNe, keysWF := hwKe, backing := ⟨hbkNe, hbkKe⟩ }
  have hsf1 : SettleFrame { a with t := t, env := e, jobs := v3, stream_memo := sm } self1 := by
    split at hdisp
    · obtain ⟨⟨d1, s2⟩, hd, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      unfold parse.Input.dispatch at hd
      exact dispatch_loop_frame _ _ _ _ _ _ _ hokF hlwF hinstF hnte hd
    · obtain ⟨_, -, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨_, -, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨_, -, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨⟨d1, s2⟩, hd, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      unfold parse.Input.dispatch at hd
      exact dispatch_loop_frame _ _ _ _ _ _ _ hokF hlwF hinstF hnte hd
  have hsf01 : SettleFrame a self1 := hsf0.trans hsf1
  have hnt1 : FlushNameTablesOK self1.env := FlushNameTablesOK.agree hnte hsf1.env hsf1.namesWF hsf1.keysWF
  cases dispatched with
  | Ok dispatched1 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hsf01, hnt1⟩
  | Err e1 =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hsf2, hnt2⟩ := release_batch_frame hsf01.store hsf01.levels hsf01.inst hnt1 hrel
    exact ⟨hsf01.trans hsf2, hnt2⟩

/-! ### Checking the queued jobs and flush -/

/-- The core after every returned check of the queued jobs: dispatch and settlement are settlement steps, and the
settlement's verdict imports its diagnostic into the settled terms. -/
theorem InputCore.check_queued {a out : parse.Input} {budgets : Usize × Usize}
    {useNsLex : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.check_queued_with_order a budgets useNsLex = Result.ok (r, out)) : InputCore out rows k := by
  unfold parse.Input.check_queued_with_order at h
  obtain ⟨empty, -, h⟩ := bind_eq_ok h
  cases empty with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    delta parse.Input.guarded at h
    simp only [core.mem.replace,
      parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once] at h
    obtain ⟨⟨r1, self1⟩, hbody, hret⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    obtain ⟨⟨rd, inpD⟩, hdisp, hbody⟩ := bind_eq_ok hbody
    have hcP : InputCore { a with transaction_failed := true } rows k := hc.congr rfl rfl rfl rfl rfl
    obtain ⟨hfd, hntd⟩ := dispatch_batch_frame hcP.store hcP.levels hcP.inst hcP.keys.tables.flush hdisp
    have hcD : InputCore inpD rows k := hcP.settle hfd
    cases rd with
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
      exact hcD.congr rfl rfl rfl rfl rfl
    | Ok val =>
      rcases val with ⟨dispatched, batch⟩
      obtain ⟨mid, verdict, hfs, -, hmap, hOutEq⟩ :=
        settle_batch_pre hcD.store hcD.levels hcD.inst hntd hbody
      have hcMid : InputCore mid rows k := hcD.settle hfs
      have hcSelf1 : InputCore self1 rows k := by
        cases verdict with
        | Ok u =>
          cases u
          unfold core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 at hmap
          simp only [bind_ok] at hmap
          have htEq : self1.t = mid.t := (Prod.mk.inj (Result.ok_injective hmap)).2.symm
          have hEq : self1 = mid := by rw [hOutEq, htEq]
          exact hEq ▸ hcMid
        | Err e =>
          unfold core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 at hmap
          obtain ⟨⟨r2, b2, c2⟩, hinner, hmap⟩ := bind_eq_ok hmap
          unfold parse.Input.settle_batch.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once at hinner
          obtain ⟨⟨e1, t1⟩, himp, hinner⟩ := bind_eq_ok hinner
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hinner)
          simp only [Bool.false_eq_true, ↓reduceIte] at hmap
          have htEq : self1.t = t1 := (Prod.mk.inj (Result.ok_injective hmap)).2.symm
          have hcImp := (hcMid.importDiag himp).1
          rw [hOutEq, htEq]
          exact hcImp
      exact hcSelf1.congr rfl rfl rfl rfl rfl

/-- The core after every returned flush. -/
theorem InputCore.flush {a out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.flush a = Result.ok (r, out)) : InputCore out rows k :=
  input_flush_preserves (fun s => InputCore s rows k)
    (fun ha hq => ha.check_queued hq)
    (fun ha _ => ha.congr rfl rfl rfl rfl rfl) hc h

end Layered.Session
