open Lean Elab Command in
/-- Look through local input fixtures. Imported model definitions form the boundary of the check. -/
elab "#check_case_reference " doc:ident target:ident : command => do
  let env ← getEnv
  let ci ← getConstInfo doc.getId
  let expr ← if ci.isTheorem then pure ci.type else
    match ci.value? (allowOpaque := true) with
    | some v => pure v
    | none => throwError "case has no expression"
  let mut todo := expr.getUsedConstantsAsSet.toList
  let mut seen : Std.HashSet Name := {}
  while let n :: rest := todo do
    todo := rest
    if n == target.getId then
      logInfo m!"LoaderCaseReference {doc.getId} {target.getId}"
      return
    if seen.contains n then continue
    seen := seen.insert n
    if (env.getModuleIdxFor? n).isSome then continue
    if let some (.defnInfo d) := env.find? n then
      todo := d.value.getUsedConstantsAsSet.toList ++ todo
  throwError "comparison does not reference {target.getId}"
