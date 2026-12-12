module

public meta import Lean

/-!
# Pinned definitions

`check_definition_pinned c := v` fails unless the definition `c` the build uses is definitionally equal to the reviewed
term `v`, elaborated at `c`'s type. A model whose source is pinned on the Rust side (`check-opaque-sources.py`) is
pinned here on the Lean side: a change to either side fails a check until the pin is reviewed again.
-/

public meta section

open Lean Meta Elab Command Term

elab "check_definition_pinned " c:ident " := " v:term : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverload c
  let info ← getConstInfo name
  let .defnInfo d := info | throwError "{name} is not a definition"
  let pinned ← instantiateMVars (← elabTermEnsuringType v d.type)
  if pinned.hasMVar then throwError "the pinned term of {name} has metavariables"
  unless ← withTransparency .default <| isDefEq d.value pinned do
    throwError "{name} is not the pinned definition"
  logInfo m!"{name} is the pinned definition"
