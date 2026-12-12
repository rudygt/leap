module

public import LeapRefinement.EndStatement.ModuleWire
public import SessionTheory.World

/-! # Section sources

`ideas/kernel-soundness/module-interface.md`, "Source and overlap equations": the prefix family of a section
source, "In the following record `sourcePrefix` ranges over the dependency slice and successive local block
prefixes."
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open Metalean Metalean.Checker.Value CategoryTheory Leap.SessionTheory
open ModuleWire (RowAddress)

structure PrefixFamily (top : TWorld) (blocks : List (List RowAddress)) where
  atPrefix : Fin (blocks.length + 1) → TWorld
  last : atPrefix (Fin.last blocks.length) = top
  extension : ∀ j : Fin blocks.length,
    (atPrefix j.castSucc).E.as ⟶ (atPrefix j.succ).E.as
  addedRoles : ∀ j : Fin blocks.length,
    List (Placement × RoleCoord (ζ := (atPrefix j.succ).ζ))

end Leap.EndStatement
