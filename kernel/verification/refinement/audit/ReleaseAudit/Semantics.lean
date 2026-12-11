import ReleaseAudit.Dependencies

open Lean Meta Elab Command

namespace ReleaseAudit

private local instance : Repr QuotKind := ⟨fun k _ => match k with
  | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"⟩

initialize claimRoots : EnvExtension (Array Name) ← registerEnvExtension (pure #[])
initialize conditionalRoots : EnvExtension NameSet ← registerEnvExtension (pure {})

/-- Postorder node numbers preserve sharing without depending on Lean's in-memory sharing.
A fresh numbering per declaration lets reviewers identify exactly which declarations changed. -/
private structure Terms where
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]

private partial def encode (e : Expr) : StateM Terms Nat := do
  if let .mdata _ body := e then return ← encode body
  if let some i := (← get).ids.get? e then return i
  let node ← match e with
    | .app f x => pure (toJson ("app", ← encode f, ← encode x))
    | .forallE n t b bi | .lam n t b bi =>
      pure (toJson (if e.isForall then "pi" else "lam", toString n.eraseMacroScopes,
        reprStr bi, ← encode t, ← encode b))
    | .letE n ty val body _ =>
      pure (toJson ("let", toString n.eraseMacroScopes, ← encode ty, ← encode val, ← encode body))
    | .proj n i x => pure (toJson ("proj", n, i, ← encode x))
    | .const n ls => pure (toJson ("const", n, ls.map reprStr))
    | .sort u => pure (toJson ("sort", reprStr u))
    | .bvar i => pure (toJson ("var", i))
    | .lit l => pure (toJson ("literal", reprStr l))
    | _ => panic! "expected a closed declaration"
  let i := (← get).nodes.size
  modify fun s => { ids := s.ids.insert e i, nodes := s.nodes.push node }
  return i

private def infoTerms (ci : ConstantInfo) : List Expr :=
  ci.type :: match ci with
  | .defnInfo d => [d.value]
  | .opaqueInfo d => [d.value]
  | .recInfo r => r.rules.map (·.rhs)
  | _ => []

private def shape (ci : ConstantInfo) : Json := match ci with
  | .inductInfo v => toJson ("inductive", v.all, v.ctors, v.numParams, v.numIndices)
  | .recInfo v => toJson ("recursor", v.all, v.numParams, v.numIndices, v.k,
      v.rules.map fun r => (r.ctor, r.nfields))
  | .ctorInfo v => toJson ("constructor", v.induct, v.cidx, v.numParams, v.numFields)
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo v => toJson ("quotient", reprStr v.kind)

/-- Start from claim types, following definitions, nested type arguments and each constructor.
Proof bodies have a separate transitive axiom check. -/
def writeContracts (env : Environment) (roots : Array Name) (out : IO.FS.Handle) : IO Unit := do
  let conditional := conditionalRoots.getState env
  out.putStrLn (toJson (roots.map fun n => (toString n, conditional.contains n))).compress
  let mut queue := roots
  let mut seen := NameSet.ofList roots.toList
  let mut i := 0
  while h : i < queue.size do
    let name := queue[i]
    i := i + 1
    let some ci := env.find? name | throw (IO.userError s!"missing contract dependency {name}")
    let terms := infoTerms ci
    let mut deps := terms.foldl (fun ds e => e.foldConsts ds fun n s => s.insert n) ({} : NameSet)
    match ci with
    | .inductInfo v => deps := deps ++ NameSet.ofList (v.all ++ v.ctors)
    | .recInfo v => deps := deps ++ NameSet.ofList (v.all ++ v.rules.map (·.ctor))
    | _ => pure ()
    let (indices, dag) := (terms.mapM encode).run {}
    let row := toJson (toString (modNameOf env name), toString name, ci.levelParams.map toString,
      shape ci, indices, dag.nodes)
    out.putStrLn row.compress
    for d in deps do
      unless seen.contains d do
        seen := seen.insert d
        queue := queue.push d
  out.flush

/-- The expected manifest is an input to Lake. A mismatch leaves the candidate beside
the build artifacts so a reviewer can see the exact changes before updating the baseline. -/
elab "#audit_contracts " path:str : command => do
  let env ← getEnv
  let expected : System.FilePath := path.getString
  let output := System.FilePath.mk ".lake/build/release-audit" / expected.fileName.get!
  IO.FS.createDirAll output.parent.get!
  IO.FS.withTempFile fun handle tmp => do
    writeContracts env (claimRoots.getState env) handle
    let result ← IO.Process.output { cmd := "python3", args := #[
      "audit/contracts/manifest.py", tmp.toString, output.toString] }
    unless result.exitCode == 0 do throwError "could not encode contract manifest: {result.stderr}"
  unless (← IO.FS.readFile expected) == (← IO.FS.readFile output) do
    throwError "contract manifest changed; compare {expected} and {output}"
  logInfo m!"Checked the semantic contracts of {(claimRoots.getState env).size} registered exports."

end ReleaseAudit
