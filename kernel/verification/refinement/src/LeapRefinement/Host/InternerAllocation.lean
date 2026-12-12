module

public import LeapRefinement.Host.ArcEvents

/-! The allocation observation at the fresh universe interner's insert bind. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel
namespace Leap.Host

abbrev LevelInterner := verified_interner.Interner level_ast.Univ U32
abbrev LevelMap := OpeningArc.Value .levelInterner

/-- The suffix of the generated exclusive borrow after its call to Arc.get_mut. -/
def exclusiveFromRead {T : Type} (read : Result (Option T × (Option T → alloc.sync.Arc T))) :
    Result (T × (T → alloc.sync.Arc T)) := do
  let (value, write) ← read
  let (v, back) ← core.option.Option.expect0Mut1T0 value
    (toStr "an allocation no family holds has no other holder")
  ok (v, fun next => write (back next))

theorem exclusiveFromRead_extracted {T : Type} (arc : alloc.sync.Arc T) :
    exclusiveFromRead (alloc.sync.Arc.get_mut alloc.alloc.Global arc) =
      verified_exclusive.arc_exclusive_mut arc := rfl

noncomputable def levelMapInsert (m : LevelMap) (key : level_ast.Univ) (value : U32) :=
  storage.Map.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
    PairUnivU32.Insts.Leap_kernelStoragePageRecord m key value

noncomputable def levelInsertFromRead (self : LevelInterner) (key : level_ast.Univ) (value : U32)
    (read : Result (Option LevelMap × (Option LevelMap → alloc.sync.Arc LevelMap))) : Result LevelInterner := do
  let (map, back) ← exclusiveFromRead read
  let inserted ← levelMapInsert map key value
  ok { self with base := back inserted }

theorem levelInsertFromRead_extracted (self : LevelInterner) (key : level_ast.Univ) (value : U32)
    (publicBase : self.private = false) (empty : std.collections.hash.map.HashMap.is_empty self.tail = ok true)
    (unleased : self.leases = 0#usize) :
    verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key value =
    levelInsertFromRead self key value (alloc.sync.Arc.get_mut alloc.alloc.Global self.base) := by
  unfold verified_interner.Interner.insert
  rw [ite_eq_right (by simp [publicBase]), empty, bind_ok]
  simp only [ite_true]
  rw [ite_eq_right (show ¬ self.leases > 0#usize by simp [unleased])]
  rfl

/-- A returned unique loan exposes the map at this bind. The only writeback
used by the generated continuation is the replacement for its Some branch. -/
theorem levelInsertFromRead_borrow (self : LevelInterner) (key : level_ast.Univ) (value : U32)
    (inserted : LevelMap) (step : levelMapInsert self.base key value = ok inserted) :
    levelInsertFromRead self key value (ok (some self.base, fun next => next.getD self.base)) =
      ok { self with base := inserted } := by
  simp [levelInsertFromRead, exclusiveFromRead, core.option.Option.expect0Mut1T0,
    core.option.Option.unwrapMut0T0, bind_ok, uncurry_apply_pair]
  simp only [bind_ok, step]

/-- At the fresh base branch the physical read and the generated map insertion
feed the writeback on the same strong handle and borrow position. -/
theorem fresh_interner_insert {p} (self : LevelInterner) (key : level_ast.Univ) (value : U32)
    (inserted : LevelMap) (step : levelMapInsert self.base key value = ok inserted)
    (h : WorkerHeap p) (lane : ResourceId p .lane) (ticket : ResourceId p .invocation)
    (pos endPos : Nat) (later : pos < endPos) :
    ∃ (owner : ArcHandle p .levelInterner .strong) (allocated held final : WorkerHeap p),
      (ArcOp.new .levelInterner self.base).step lane ticket pos h = some (owner, allocated) ∧
      (ArcOp.getMut owner).step lane ticket (pos + 1) allocated = some (some self.base, held) ∧
      levelInsertFromRead self key value (ok (some self.base, fun next => next.getD self.base)) =
        ok { self with base := inserted } ∧
      (ArcOp.writeBack owner (pos + 1) inserted).step lane ticket (endPos + 1) held = some ((), final) ∧
      final.read owner.key = some (ArcCell.fresh inserted) := by
  obtain ⟨owner, allocated, held, final, made, read, write, found, _⟩ :=
    ArcOp.fresh_borrow_write .levelInterner h self.base inserted lane ticket pos endPos later
  exact ⟨owner, allocated, held, final, made, read, levelInsertFromRead_borrow self key value inserted step,
    write, found⟩

/-- The actual default level interner and insertion of universe zero both have
returning map operations on the linked representation. -/
theorem default_level_insert : ∃ self : verified_interner.Interner level_ast.Univ U32,
    verified_interner.Interner.Insts.CoreDefaultDefault.default level_ast.Univ U32 = ok self ∧
    storage.Map.Insts.CoreDefaultDefault.default level_ast.Univ U32 = ok self.base ∧
    self.private = false ∧ self.leases = 0#usize ∧
    std.collections.hash.map.HashMap.is_empty self.tail = ok true ∧
    ∃ updated, levelMapInsert self.base .Zero 0#u32 = ok updated := by
  simp only [verified_interner.Interner.Insts.CoreDefaultDefault.default,
    storage.Map.Insts.CoreDefaultDefault.default, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
    bind_ok, lift]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have fits : 1 ≤ Usize.max := by scalar_tac
  simp [levelMapInsert, storage.Map.insert, core.option.Option.is_none, alloc.sync.Arc.new,
    std.collections.hash.map.HashMap.insert, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.search,
    KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, KernelModel.withContents, bind_ok,
    uncurry_apply_pair, fits]

/-- A closed constructor and zero insert for a fresh universe interner. Each
invocation obtains its own allocation even when the projected default maps agree. -/
theorem new_level_zero {p} (h : WorkerHeap p) (lane : ResourceId p .lane)
    (ticket : ResourceId p .invocation) (pos : Nat) :
    ∃ (self : LevelInterner) (inserted : LevelMap) (owner : ArcHandle p .levelInterner .strong)
      (allocated held final : WorkerHeap p),
      verified_interner.Interner.Insts.CoreDefaultDefault.default level_ast.Univ U32 = ok self ∧
      storage.Map.Insts.CoreDefaultDefault.default level_ast.Univ U32 = ok self.base ∧
      self.private = false ∧ self.leases = 0#usize ∧ std.collections.hash.map.HashMap.is_empty self.tail = ok true ∧
      (ArcOp.new .levelInterner self.base).step lane ticket pos h = some (owner, allocated) ∧
      (ArcOp.getMut owner).step lane ticket (pos + 1) allocated = some (some self.base, held) ∧
      levelInsertFromRead self .Zero 0#u32 (ok (some self.base, fun next => next.getD self.base)) =
        ok {self with base := inserted} ∧
      (ArcOp.writeBack owner (pos + 1) inserted).step lane ticket (pos + 2) held = some ((), final) ∧
      final.read owner.key = some (ArcCell.fresh inserted) := by
  obtain ⟨self, initial, map, publicBase, unleased, empty, inserted, insert⟩ := default_level_insert
  obtain ⟨owner, allocated, held, final, newArc, read, localInsert, written, found⟩ :=
    fresh_interner_insert self .Zero 0#u32 inserted insert h lane ticket pos (pos + 1) (Nat.lt_succ_self _)
  exact ⟨self, inserted, owner, allocated, held, final, initial, map, publicBase, unleased, empty,
    newArc, read, localInsert, written, found⟩

end Leap.Host
