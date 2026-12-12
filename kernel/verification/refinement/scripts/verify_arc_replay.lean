import LeapRefinement.Host.InternerAllocation
import LeapRefinement.Host.ResourceReplay

open Leap.Host Leap.Host.Occurrence
namespace ArcControl

private abbrev loan : ArcBorrow 0 := ⟨⟨1⟩, ⟨9⟩, 12⟩
private abbrev fresh : ArcCell 0 Nat := ArcCell.fresh 37

/-- A second strong handle and a weak handle each prevent an exclusive borrow.
Releasing that handle permits the original owner to borrow again. -/
example (role : ArcRole) :
    (do
      let (extra, shared) ← fresh.issue 0 role
      let (denied, unchanged) ← shared.getMut 0 loan
      let some unique ← unchanged.release role extra | none
      let (read, held) ← unique.getMut 0 loan
      let final ← held.writeBack 0 loan 41
      return (denied, read, final.value)) = some (none, some 37, some 41) := by
  cases role <;> rfl

example (other : ArcBorrow 0) (different : other ≠ loan) :
    ({ fresh with borrowedAt := some loan } : ArcCell 0 Nat).writeBack 0 other 41 = none := by
  simp [ArcCell.writeBack, fresh, ArcCell.fresh, different.symm, guard]

#print axioms ArcOp.new_distinct
#print axioms new_level_zero
#print axioms heapEffect_arc_iff

end ArcControl
