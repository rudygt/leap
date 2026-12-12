import Layered.Stateful.Phys
import Layered.Check.TermsPrivExt
import Layered.Check.Transaction

/-! A rewind to the verifier's checkpoint truncates the tails of the term arenas and the levels. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

private def KeepsBase {α : Type} (a b : verified_arena.Arena α) : Prop :=
  b.base = a.base ∧ b.private = a.private

private theorem truncate_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.truncate a n = Result.ok (true, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.truncate at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private theorem drain_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize} {rem}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.drain_from a n = Result.ok (some rem, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.drain_from at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private theorem verifier_checkpoint_coords {t : term.Terms} {cp : term.TermsCheckpoint}
    (store : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (call : term.Terms.checkpoint t = .ok cp) :
    cp.storage.packed.val = termLen t.scope ∧ cp.storage.extra.val = arenaLen t.scope.extra ∧
      cp.storage.level_args.val = arenaLen t.scope.level_args ∧
      cp.storage.wide_masks.val = arenaLen t.scope.wide_masks ∧
      cp.storage.nats.val = arenaLen t.scope.nats ∧ cp.storage.strs.val = arenaLen t.scope.strs ∧
      cp.levels.val = arenaLen t.u.levels := by
  unfold term.Terms.checkpoint at call
  obtain ⟨sc, storage, call⟩ := bind_eq_ok call
  obtain ⟨l, level, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold scope_backend.Storage.checkpoint at storage
  obtain ⟨_, hp, storage⟩ := bind_eq_ok storage
  obtain ⟨_, he, storage⟩ := bind_eq_ok storage
  obtain ⟨_, ha, storage⟩ := bind_eq_ok storage
  obtain ⟨_, hw, storage⟩ := bind_eq_ok storage
  obtain ⟨_, hn, storage⟩ := bind_eq_ok storage
  obtain ⟨_, hs, storage⟩ := bind_eq_ok storage
  cases Result.ok_injective storage
  exact ⟨arena_len_of_bounded store.packed.bounded hp,
    arena_len_of_bounded store.extra.bounded he,
    arena_len_of_bounded store.level_args.bounded ha,
    arena_len_of_bounded store.wide_masks.bounded hw,
    arena_len_of_bounded store.nats.bounded hn,
    arena_len_of_bounded store.strs.bounded hs,
    arena_len_of_bounded levels.bounded level⟩

private theorem arena_try_get_below_base {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    (wf : ArenaWF a) {i : Usize} (before : i.val < a.base.len.val) :
    verified_arena.Arena.try_get ArenaRecord.record a i =
      storage.Base.get ArenaRecord.record a.base i := by
  have cap := wf.bounded
  change a.base.len.val + a.tail.val.length ≤ Usize.max at cap
  have scalarSize : UScalar.size .Usize = Usize.max + 1 := by
    rw [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have positive : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have scalarSize' : Usize.size = Usize.max + 1 := by
    rwa [UScalar.size_UScalarTyUsize] at scalarSize
  have absent : a.tail.val[(i.val + (Usize.size - a.base.len.val)) % Usize.size]? = none := by
    rw [scalarSize', Nat.mod_eq_of_lt (by omega), List.getElem?_eq_none (by omega)]
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail storage.Base.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec,
    alloc.vec.Vec.deref, Slice.from_val]
  cases a.base.values.val[i.val]? with
  | some _ => rfl
  | none =>
    cases hflat : a.base.flat with
    | none => simp [storage.Base.get_packed, hflat, core.option.Option.as_ref, core.option.Option.is_none, absent]
    | some _ => simp [core.option.Option.is_none, absent]

private theorem shared_base_cell {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
    (aOK : ArenaWF a) (bOK : ArenaWF b) (base : b.base = a.base) {i : Nat}
    (below : i < a.base.len.val) :
    arenaCell b i = arenaCell a i := by
  refine arenaCell_congr fun j hj => ?_
  rw [arena_try_get_below_base bOK (by rwa [base, hj]),
    arena_try_get_below_base aOK (by rwa [hj]), base]

/-- Rewinding an extended verifier store to its entry checkpoint restores the entry's cells and keeps
every fork field. -/
theorem verifier_rewind_frame (arc : ArcBaseGetMutLaw) {entry built out : term.Terms} {cp : term.TermsCheckpoint}
    (store : StoreOK entry.u.levels entry.scope) (levels : LevelArenaWF entry.u.levels)
    (inst : InstOK entry) (checkpoint : term.Terms.checkpoint entry = Result.ok cp) (ext : TermsPrivExt entry built)
    (call : term.Terms.rewind built cp = Result.ok out) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
    TermArenasEq out.scope entry.scope ∧ arenaVals out.u.levels = arenaVals entry.u.levels ∧
    StorageForkKeep entry.scope out.scope ∧ ArenaForkKeep entry.u.levels out.u.levels := by
  obtain ⟨hp, he, ha, hw, hn, hs, hl⟩ := verifier_checkpoint_coords store.terms.store levels.mem checkpoint
  have extNodes := ext.nodesExt
  have extLevels := ext.levelsExt
  obtain ⟨storeBuilt, levelBuilt, instBuilt, keeps, keepsLevels, _, _, baseLen⟩ := ext
  have prefixes : TermsPrefix entry built :=
    ⟨arenaVals_prefix_of_extends store.terms.store.packed storeBuilt.terms.store.packed extNodes.packed,
      arenaVals_prefix_of_extends store.terms.store.extra storeBuilt.terms.store.extra extNodes.extra,
      arenaVals_prefix_of_extends store.terms.store.level_args storeBuilt.terms.store.level_args extNodes.level_args,
      arenaVals_prefix_of_extends store.terms.store.wide_masks storeBuilt.terms.store.wide_masks extNodes.wide_masks,
      arenaVals_prefix_of_extends store.terms.store.nats storeBuilt.terms.store.nats extNodes.nats,
      arenaVals_prefix_of_extends store.terms.store.strs storeBuilt.terms.store.strs extNodes.strs,
      arenaVals_prefix_of_extends levels.mem levelBuilt.mem extLevels⟩
  have inside : built.scope.base_len.val ≤ termLen entry.scope := by
    rw [baseLen]
    exact store.terms.freeBounds.baseLen
  obtain ⟨phys, nodes, levs⟩ := Layered.Stateful.terms_rewind_store_frame
    ⟨store, levels, inst⟩ ⟨storeBuilt, levelBuilt, instBuilt⟩ prefixes inside checkpoint call
  unfold term.Terms.rewind at call
  obtain ⟨nodesMid, nodeCall, call⟩ := bind_eq_ok call
  obtain ⟨universes, universeCall, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Terms.rewind_nodes at nodeCall
  iterate 3 obtain ⟨_, _, nodeCall⟩ := bind_eq_ok nodeCall
  obtain ⟨⟨flag, sc⟩, rewound, nodeCall⟩ := bind_eq_ok nodeCall
  obtain ⟨_, checked, nodeCall⟩ := bind_eq_ok nodeCall
  rw [Layered.Terms.massert_ok checked] at rewound
  cases Result.ok_injective nodeCall
  obtain ⟨cut, _, after, packedCall, extraCall, argsCall, masksCall, natsCall, strsCall, fbCall, _⟩ :=
    storage_rewind_post storeBuilt.terms.store.free_bounds storeBuilt.terms.freeBounds.sorted rewound
  have aBound {T : Type} [ArenaRecord T] (a : verified_arena.Arena T) :
      a.base.len.val ≤ arenaLen a := Nat.le_add_right _ _
  have bound {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (rel : ArenaForkKeep a b) {i : Usize} (size : i.val = arenaLen a) :
      b.base.len.val ≤ i.val := by rw [rel.1, size]; exact aBound _
  have boundsCut : built.scope.free_bounds.base.len.val ≤ cut.val := by
    by_contra tooSoon
    have oldLt : cut.val < entry.scope.free_bounds.base.len.val := by
      rw [← keeps.free_bounds.1]
      omega
    obtain ⟨item, cell⟩ := store.terms.store.free_bounds.cells _ (lt_of_lt_of_le oldLt (aBound _))
    have same := shared_base_cell store.terms.store.free_bounds storeBuilt.terms.store.free_bounds
      keeps.free_bounds.1 oldLt
    have cutoff := after cut.val item (Nat.le_refl _) (same.symm ▸ cell)
    have old := store.terms.freeBounds.inStore cut.val item cell
    omega
  refine ⟨phys.store, phys.levels, phys.inst, nodes, levs, ?_, ?_⟩
  · have done {T : Type} {a b c : verified_arena.Arena T} (p : ArenaForkKeep a b) {i : Usize}
        (le : b.base.len.val ≤ i.val) (call : verified_arena.Arena.truncate b i = .ok (true, c)) :
        ArenaForkKeep a c := by
      obtain ⟨base, priv⟩ := truncate_keeps_base le call
      exact ⟨base.trans p.1, priv.trans p.2⟩
    exact ⟨done keeps.packed (bound keeps.packed hp) packedCall,
      done keeps.extra (bound keeps.extra he) extraCall,
      done keeps.level_args (bound keeps.level_args ha) argsCall,
      done keeps.wide_masks (bound keeps.wide_masks hw) masksCall,
      done keeps.nats (bound keeps.nats hn) natsCall,
      done keeps.strs (bound keeps.strs hs) strsCall, done keeps.free_bounds boundsCut fbCall⟩
  · unfold term.Universes.rewind at universeCall
    obtain ⟨⟨b, a, im⟩, rewind, universeCall⟩ := bind_eq_ok universeCall
    obtain ⟨_, yes, universeCall⟩ := bind_eq_ok universeCall
    rw [Layered.Terms.massert_ok yes] at rewind
    cases Result.ok_injective universeCall
    unfold verified_level_store.rewind at rewind
    obtain ⟨⟨o, mid⟩, drain, rewind⟩ := bind_eq_ok rewind
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective rewind)).1
    | some removed =>
      obtain ⟨_, _, rewind⟩ := bind_eq_ok rewind
      have eq := Result.ok_injective rewind
      simp only [Prod.mk.injEq] at eq
      obtain ⟨_, rfl, _⟩ := eq
      obtain ⟨base, priv⟩ := drain_keeps_base (bound keepsLevels hl) drain
      exact ⟨base.trans keepsLevels.1, priv.trans keepsLevels.2⟩

end Layered.Check
