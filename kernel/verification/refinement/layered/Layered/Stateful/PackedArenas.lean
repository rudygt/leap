import Layered.Stateful.Module

/-!
# The packed representation's arenas and name map

An input in the packed representation (`RepPacked`), whose arenas and maps may be backed by a mapped
image, has well-formed arenas in the sense that covers both representations, and a name map that
answers every lookup. These are what the Check layer's invariants ask of an input inside a module
view.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Layered.Check
open Leap.Refinement.Terms (ArenaWF)

namespace Layered.Stateful

/-- The level arena of a packed input is well formed. -/
theorem RepPacked.levelsWF {s : parse.Input} {rows : U32 → Option env.Decl} (h : RepPacked s rows) :
    ArenaWF s.t.u.levels where
  cells i hi := Option.isSome_iff_exists.mp (h.terms.levelsOK i hi)
  past _ hi := Leap.Refinement.Terms.arenaCell_past h.levelsBase hi
  base := h.levelsBase
  bounded := h.bounded.levels

/-- The name map of a packed input answers every lookup. -/
theorem RepPacked.nameMapTotal {s : parse.Input} {rows : U32 → Option env.Decl} (h : RepPacked s rows) :
    NameMapTotal s.env :=
  fun k => h.nameMapFlat.total k trivial

end Layered.Stateful
