module

public import LeapRefinement.Image.Metadata

/-!
# Ownership in a bootstrap registry

The forward and reverse owner/row projections the bootstrap loader checks (`read_module`,
`decode_bootstrap_registry`): the declaration record of each module row carries that row's
`(ordinal, row)` pair in the owner table, every declaration record is owned by exactly one module
row, and the owner table has one pair per declaration record. A level entry of a module's row table
whose byte is `0` names a closed level: the reader takes that byte as the level's polymorphism flag when it
imports the level into a later section, and a term built on it is then marked not polymorphic.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The declaration record of key `k`. -/
def recordOf (V : ImageProjection) (k : Nat) : Option Nat := V.decls.findIdx? (·.name = k)

/-- Row `r` of module `o` has name `n`. -/
def RowOf (R : RegistryProjection) (o r n : Nat) : Prop :=
  ∃ m row, R.modules[o]? = some m ∧ m.rows[r]? = some row ∧ row.name = n

/-- The owner table of `R` is the two-sided projection of its module rows onto `V`'s
declaration records. -/
def RegistryOwnership (V : ImageProjection) (R : RegistryProjection) : Prop :=
  R.owners.length = V.decls.size ∧
    (∀ o r n, RowOf R o r n → ∃ i, recordOf V n = some i ∧ R.owners[i]? = some (o, r)) ∧
    (∀ i < V.decls.size, ∃ o r row, R.owners[i]? = some (o, r) ∧ V.decls[i]? = some row ∧
      RowOf R o r row.name)

/-- Every level entry of a module's row table marked without parameters names a closed level of `V`. -/
def RegistryLevelsClosed (V : ImageProjection) (R : RegistryProjection) : Prop :=
  ∀ m ∈ R.modules, ∀ e ∈ m.levels, e.2 = 0 → LevelClosed V.levels e.1

end Leap.Image
