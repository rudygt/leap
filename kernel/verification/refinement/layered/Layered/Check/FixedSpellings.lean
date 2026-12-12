import Layered.Check.StageObligations
import SessionTheory.Heads

/-!
# The fixed spellings are the kernel's spelling registry

`fixedSpellings`, the domain of `BindingTable.support`, has as display strings exactly the entries of the kernel's one
spelling registry `synthetic::SPELLINGS` (`synthetic.rs:16-33` at `f7b82d7bdb`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement

namespace Layered.Check

theorem fixedSpellings_registry :
    ((Leap.EndStatement.fixedSpellings).map fun k => toStr (k.toStringWithSep "." false)).Perm synthetic.SPELLINGS.val := by
  change (((Leap.EndStatement.fixedSpellings).map fun k => k.toStringWithSep "." false).map toStr).Perm _
  rw [spellings_val]
  exact List.Perm.map toStr (by decide)

end Layered.Check
