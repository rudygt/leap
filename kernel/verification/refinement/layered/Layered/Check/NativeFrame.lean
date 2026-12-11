import Layered.Check.EnvInvariant

/-!
# Name arena reads under extension
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

theorem arena_cell_try_get {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {x : α} :
    arenaCell a i.val = some x ↔ verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) := by
  have hEq : ∀ hle, Usize.ofNatCore i.val hle = i := fun _ => UScalar.eq_of_val_eq rfl
  constructor
  · intro hc
    unfold arenaCell at hc
    split at hc
    · dsimp only at hc
      split at hc
      · rename_i hle hex
        have hspec := Classical.choose_spec hex
        rw [hc] at hspec
        simpa [hEq] using hspec
      · cases hc
    · cases hc
  · intro h
    unfold arenaCell
    split
    · dsimp only
      split
      · rename_i hex
        exact (Result.ok_injective (h.symm.trans ((congrArg (verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a) (hEq _)).symm.trans
          (Classical.choose_spec hex)))).symm
      · rename_i hn
        exact absurd ⟨_, by rw [hEq]; exact h⟩ hn
    · rename_i hgt
      exact absurd (by scalar_tac) hgt

/-- An arena read answers exactly the arena's cell, whatever the arena's shape. -/
theorem index_cell_iff {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {x : α} :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i = Result.ok x ↔ arenaCell a i.val = some x := by
  rw [arena_cell_try_get]
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record verified_arena.Arena.get
    verified_arena.Arena.try_get
  simp only [alloc.sync.Arc.deref, lift, bind_ok]
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    unfold core.option.Option.expect at h
    cases o with
    | none => simp at h
    | some y => cases Result.ok_injective h; exact ho
  · intro h
    rw [h, bind_ok]
    rfl

theorem index_ext {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} {i : Usize} {x : α} (hx : ArenaExtends a b)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i = Result.ok x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record b i = Result.ok x :=
  index_cell_iff.mpr (hx _ _ (index_cell_iff.mp h))

theorem IndexExtends.of_extends {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hx : ArenaExtends a b) :
    IndexExtends a b := fun _ _ h => index_ext hx h

end Layered.Check
