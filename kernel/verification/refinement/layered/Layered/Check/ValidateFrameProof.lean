import Layered.Check.CheckBlockBasics
import Layered.Check.BuiltinsValidateFrame

/-! # `builtins::validate` keeps the term store's invariants on every verdict -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel

namespace Layered.Check

/-- Every return of `builtins.validate` privately extends the terms it was given, so the frame holds. -/
theorem builtinsValidateFrame : BuiltinsValidateFrame := by
  intro t t' ev ctx d r h hok hlw hinst
  have hx := builtins_validate_priv_ext hok hlw hinst h
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.nodesExt, hx.levelsExt⟩

end Layered.Check
