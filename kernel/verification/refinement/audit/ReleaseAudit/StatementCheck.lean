import Lean

open Lean Meta Elab Command

namespace ReleaseAudit

/-- The declaration kind a reader sees: `abbrev` for a reducible definition, `instance` for an instance. -/
private def kindOf (name : Name) (ci : ConstantInfo) : MetaM String := do
  let base := match ci with
    | .defnInfo _ => "def"
    | .thmInfo _ => "theorem"
    | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quot"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  if (← getEnv).isProjectionFn name then return "field"
  if ← isInstance name then return "instance"
  if base == "def" && (← getReducibilityStatus name) == .reducible then return "abbrev"
  return base

/-- Declarations Lean derives from an inductive type: recursors, `casesOn`/`recOn`, `noConfusion` and the
constructor eliminators. -/
private def isDerived (env : Environment) (name : Name) (ci : ConstantInfo) : Bool :=
  ci matches .recInfo _ || isAuxRecursor env name || isNoConfusion env name ||
    (["elim", "ctorElim", "ctorElimType", "noConfusionType", "ctorIdx", "toCtorIdx"].contains
        (match name with | .str _ s => s | _ => "") &&
      (env.find? name.getPrefix).any (fun c => c matches .inductInfo _ | .ctorInfo _))

/-- The source range a declaration was elaborated from, if it has one. -/
private def rangeOf (name : Name) : MetaM (Option DeclarationRange) :=
  return (← findDeclarationRanges? name).map (·.range)

/-- One row per import of `mod` (its name only) and per declaration of `mod` that has a source range: module, kind,
full name, and `private` or `public`. A declaration whose name is internal (`_x`, `match_1`, `proof_1`, `eq_1`) or
derived from an inductive type (recursors, `casesOn`/`recOn`, `noConfusion`, constructor eliminators) is left out only
when it has no range of its own: none, or the range of the declaration it is named under. Structure fields are listed
as `field`. -/
def statementRows (mod : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "statement module {mod} is not imported"
  let mut rows := #[]
  for imp in env.header.moduleData[idx.toNat]!.imports do
    let row := s!"{mod}\timport\t{imp.module}\t-"
    unless rows.contains row do rows := rows.push row
  for (name, ci) in env.constants.map₁.toList do
    unless env.getModuleIdxFor? name == some idx do continue
    let user := (privateToUserName? name).getD name
    let some range ← rangeOf name | continue
    if user.isInternalDetail || isDerived env name ci then
      if (← rangeOf name.getPrefix) == some range then continue
    let visibility := if isPrivateName name then "private" else "public"
    rows := rows.push s!"{mod}\t{← kindOf name ci}\t{user}\t{visibility}"
  return rows

/-- Compare the declarations and imports of the statement modules, read from the built environment, with the
reviewed table at `path`, and require that the theorem `thmId` is the forwarding proof `prfId` applied to its binders. A
mismatch leaves the current table beside the build artifacts. -/
elab "#audit_statement_files " path:str thmId:ident " := " prfId:ident mods:ident* : command => do
  let rows ← liftTermElabM do
    let thm ← realizeGlobalConstNoOverloadWithInfo thmId
    let prf ← realizeGlobalConstNoOverloadWithInfo prfId
    let ci ← getConstInfo thm
    unless ci.isTheorem do throwErrorAt thmId "expected a theorem: {thm}"
    let some value := ci.value? (allowOpaque := true) | throwErrorAt thmId "no value for {thm}"
    unless value.eta.isConstOf prf do
      throwErrorAt prfId "{thm} is not the forwarding proof {prf}: {value}"
    let mut rows := #[]
    for m in mods do
      rows := rows ++ (← statementRows m.getId)
    return rows
  let text := String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n"
  let expected : System.FilePath := path.getString
  let output := System.FilePath.mk ".lake/build/release-audit" / expected.fileName.get!
  IO.FS.createDirAll output.parent.get!
  IO.FS.writeFile output text
  unless (← IO.FS.readFile expected) == text do
    throwError "statement declarations changed; compare {expected} and {output}"
  logInfo m!"Checked {rows.size} imports and declarations of {mods.size} statement modules."

end ReleaseAudit
