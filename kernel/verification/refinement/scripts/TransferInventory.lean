import TransferProofs
import Layered.Stateful.EvalPollSimBind
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.ForEachExpr

open Lean

namespace TransferInventory

private def twinPrefix := "Leap.Host.Twin.Body."
private def sitePrefix := "Leap.Statement.PureSite."

private def isTwin (n : Name) : Bool :=
  n.toString.startsWith twinPrefix

private def isAccessor (n : Name) : Bool :=
  n.toString.startsWith "Leap.Host.Accessors."

private def isReplayNamespace (n : Name) : Bool :=
  let s := (privateToUserName n).toString
  s.startsWith "Leap.Host.Transfer." || s.startsWith "Layered."

private partial def stripLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ value body _ => stripLets (body.instantiate1 value)
  | expr => expr

-- Both exports publish the same non-vacuity theorem. Their universal halves
-- select different pure programs whose actual generated entry bodies we walk.
private partial def exportHalves (env : Environment) (proof : Expr) :
    Option (Expr × Expr) := do
  let proof := proof.consumeMData
  if proof.isLambda then
    exportHalves env proof.bindingBody!
  else if proof.isAppOfArity ``And.intro 4 then
    some (proof.getArg! 2, proof.getArg! 3)
  else
    let declName ← proof.getAppFn.constName?
    let some (.thmInfo info) := env.find? declName | none
    exportHalves env info.value

private def programOfExport (env : Environment) (exportName universal program : Name) :
    CoreM Name := do
  let some proof := (env.find? exportName).bind (·.value? (allowOpaque := true))
    | throwError "missing export {exportName}"
  let some (witness, soundness) := exportHalves env proof
    | throwError "{exportName} does not expose a witness and a universal proof"
  unless witness.isAppOf `Leap.Statement.non_vacuous_of_host &&
      soundness.getUsedConstants.contains universal do
    throwError "{exportName} has a different witness or universal proof"
  let some type := (env.find? universal).map ConstantInfo.type
    | throwError "missing universal proof {universal}"
  unless type.getUsedConstants.contains program do
    throwError "the type of {universal} does not refer to {program}"
  logInfo m!"EXPORT\t{exportName}\t{universal}\t{program}\tLeap.Statement.non_vacuous_of_host"
  return program

private def bodyRoots (env : Environment) (program : Name) : Array Name := Id.run do
  let mut pending := #[program]
  let mut seen : NameSet := {}
  let mut roots := #[]
  while let some declName := pending.back? do
    pending := pending.pop
    if seen.contains declName then continue
    seen := seen.insert declName
    let some content := (env.find? declName).bind ConstantInfo.value? | continue
    for called in content.getUsedConstants do
      let spelling := called.toString
      if isTwin called && !spelling.endsWith ".recovers" then
        roots := roots.push called
      else if spelling.startsWith "Leap.Statement.pure" then
        pending := pending.push called
  return roots

-- MBody.call encodes a named mutual call by the input family and a literal
-- index. The selected member occurs in the family's Fin.cases dispatcher.
private partial def finMember (family : Expr) (index : Nat) : Option Name := do
  let family := family.consumeMData
  unless family.isAppOfArity ``Fin.cases 4 do none
  let args := family.getAppArgs
  if index == 0 then args[2]!.consumeMData.constName? else finMember args[3]! (index - 1)

private def mutualCallees (env : Environment) (code : Expr) : MetaM (Array Name) := do
  let targets ← IO.mkRef #[]
  code.forEach fun expr => do
    unless expr.isAppOfArity `Leap.Host.Occurrence.MBody.call 6 do return
    let args := expr.getAppArgs
    let some inputFamily := args[2]!.constName? | return
    unless isTwin inputFamily && inputFamily.getString! == "In" do return
    let family := inputFamily.getPrefix ++ `members
    let some value := (env.find? family).bind ConstantInfo.value?
      | throwError "missing Twin member family {family}"
    let index ← Meta.whnf (mkProj ``Fin 0 args[4]!)
    let some index ← Meta.getNatValue? index | throwError "non-literal member of {family}"
    let some target := finMember value index | throwError "missing member {index} of {family}"
    targets.modify (·.push target)
  targets.get

private structure BodyWalk where
  pending : Array Name := #[]
  seen : NameSet := {}

private def startBodies (env : Environment) (program : Name) (exportName : Option Name) :
    CoreM (Array Name) := do
  let roots := bodyRoots env program
  if roots.isEmpty then
    throwError "{program} has no Twin entry bodies"
  for root in roots do
    match exportName with
    | none => logInfo m!"ROOT\t{root}"
    | some exportDecl => logInfo m!"EXPORT_ROOT\t{exportDecl}\t{root}"
  return roots

private def emitBodyBatch (env : Environment) (work : BodyWalk) : MetaM BodyWalk := do
  let mut pending := work.pending
  let mut seen := work.seen
  for _ in [:64] do
    let some declName := pending.back? | break
    pending := pending.pop
    if seen.contains declName then continue
    seen := seen.insert declName
    let some info := env.find? declName
      | throwError "missing Twin body: {declName}"
    let some body := ((env.find? (declName ++ `eq_body)).map ConstantInfo.type).orElse
      (fun _ => info.value?)
      | throwError "Twin body has no equation or value: {declName}"
    let used := body.getUsedConstants
    let recursiveCall := used.contains `Leap.Host.Occurrence.MBody.call
    let recursive := recursiveCall || used.contains `Leap.Host.Occurrence.Body.mutual
    let auxiliary ← Meta.forallTelescope info.type fun _ result =>
      pure (result.isAppOf `Leap.Host.Occurrence.MBody)
    let members ← if recursiveCall then mutualCallees env body else pure #[]
    let deps := (used ++ members).filter fun dep => dep != declName && isTwin dep
    let sites := used.filter fun dep => dep.toString.startsWith sitePrefix
    if sites.isEmpty &&
        (used.contains `Leap.Host.Occurrence.Body.read || used.contains `Leap.Host.Occurrence.MBody.read) then
      throwError "unidentified host site in {declName}"
    logInfo m!"BODY\t{declName}\t{recursive}\t{auxiliary}\t{words sites}\t{words deps}"
    -- Returning entries count toward coverage without adding a call edge.
    let entries := members.map (·.getPrefix)
    for entry in entries do logInfo m!"ENTRY\t{declName}\t{entry}"
    pending := pending ++ deps ++ entries
  return { pending, seen }
where
  words (names : Array Name) : String := String.intercalate " " (names.toList.map Name.toString)

-- The suffix on a specialized Twin body is absent from the source declaration.
private def originalSource (env : Environment) (body : Name) : Option Name := Id.run do
  let mut candidate := (body.toString.drop twinPrefix.length).toString.toName
  while !candidate.isAnonymous do
    if env.contains candidate then return some candidate
    candidate := candidate.getPrefix
  return none

-- A forwarding alias introduces no new source instantiation. The referenced body may occur only in a lemma.
private def emitAliases (env : Environment) : CoreM Unit := do
  for (declName, info) in env.constants.toList do
    if !isTwin declName then continue
    let some value := info.value? | continue
    let some target := value.constName? | continue
    if isTwin target && target != declName then
      let some source := originalSource env declName | continue
      if originalSource env target == some source then
        logInfo m!"ALIAS\t{declName}\t{target}"

-- The arguments of a generic accessor may select among several generated body instantiations.
private def bodiesIn (env : Environment) (code : Expr) : Array Name := Id.run do
  if let some declName := code.getAppFn.constName? then
    if isTwin declName then return #[declName]
  let mut pending := code.getUsedConstants
  let mut seen : NameSet := {}
  let mut bodies := #[]
  while let some declName := pending.back? do
    pending := pending.pop
    if seen.contains declName then continue
    seen := seen.insert declName
    if isTwin declName then
      bodies := bodies.push declName
    else if isAccessor declName || isReplayNamespace declName then
      if let some (.defnInfo definition) := env.find? declName then
        pending := pending ++ definition.value.getUsedConstants
  return bodies

private partial def sourceHead (env : Environment) (lhs : Expr) : Option Name := do
  let lhs := stripLets lhs
  let fn := lhs.getAppFn
  let declName ← fn.constName?
  if isReplayNamespace declName then
    let some (.defnInfo definition) := env.find? declName | none
    let rhs := definition.value.instantiateLevelParams definition.levelParams fn.constLevels!
    sourceHead env (mkAppN rhs lhs.getAppArgs).headBeta
  else
    some declName

private partial def sourceEquations (env : Environment) (type : Expr) : Array (Name × Expr) :=
  let type := stripLets type
  if type.isAppOfArity ``And 2 then
    sourceEquations env (type.getArg! 0) ++ sourceEquations env (type.getArg! 1)
  else
    match type.eq? with
    | some (_, lhs, rhs) =>
      if rhs.isAppOf `Aeneas.Std.Result.ok then
        ((sourceHead env lhs).map fun n => (n, rhs.appArg!)).toArray
      else #[]
    | none => #[]

-- A flat map premise may ask for the base invariant only in the inhabited flat branch.
private partial def arenaPremise (type : Expr) : Bool :=
  if type.isForall then arenaPremise type.bindingBody!
  else if type.isAppOfArity ``And 2 then
    arenaPremise (type.getArg! 0) && arenaPremise (type.getArg! 1)
  else
    type.isAppOf `Leap.Refinement.Terms.ArenaWF || type.isAppOf `Leap.Refinement.Terms.FlatBaseOK ||
      type.isAppOf `Leap.Refinement.Terms.TermStoreWF

private def proofShape (env : Environment) (type : Expr) :
    MetaM (Array Name × Array Name × Bool) :=
  Meta.forallTelescope type fun binders conclusion => do
    let equations := sourceEquations env conclusion
    if equations.isEmpty then return (#[], #[], false)
    let mut bodies := #[]
    let mut sources := #[]
    let mut runCursors := #[]
    let mut legalCursors := #[]
    let mut extraPremise := false
    for binder in binders do
      let domain := stripLets (← Meta.inferType binder)
      if let some (_, lhs, rhs) := domain.eq? then
        if lhs.isAppOf `Leap.Host.Occurrence.Body.eval &&
            rhs.isAppOf `Aeneas.Std.Result.ok && rhs.appArg!.isAppOfArity ``Prod.mk 4 then
          let code := lhs.getArg! (lhs.getAppNumArgs - 3)
          let returned := rhs.appArg!.getArg! 2
          let matching := equations.filter fun (_, r) => returned == r
          if !matching.isEmpty then
            bodies := bodies ++ bodiesIn env code
            sources := sources ++ matching.map Prod.fst
            runCursors := runCursors.push lhs.appArg!
            continue
      if domain.isAppOf `Leap.Host.AllReplies &&
          domain.getUsedConstants.contains `Leap.Host.PureRun.LegalReply then
        legalCursors := legalCursors.push domain.appArg!
      else if (← Meta.isProp domain) && !arenaPremise domain then
        extraPremise := true
    let covers := !extraPremise && runCursors.size == 1 && runCursors.all legalCursors.contains
    return (sources, bodies, covers)

private def proofNames (env : Environment) : Array Name :=
  env.constants.toList.filterMap (fun (declName, info) =>
    if (isReplayNamespace declName || isAccessor declName) && info.isTheorem then some declName else none) |>.toArray

private def emitProofBatch (env : Environment) (names : Array Name) : MetaM Unit := do
  for declName in names do
    let some (.thmInfo theoremInfo) := env.find? declName
      | throwError "missing transfer theorem {declName}"
    let (sources, bodies, covers) ← proofShape env theoremInfo.type
    if bodies.isEmpty then continue
    let axioms ← collectAxioms declName
    let kind := if isAccessor declName then "accessor" else "transfer"
    let status := if axioms.contains `sorryAx then "sorry" else if covers then "clean" else "conditional"
    let names := String.intercalate " " (sources.toList.map Name.toString)
    let codes := String.intercalate " " (bodies.toList.map Name.toString)
    logInfo m!"PROOF\t{declName}\t{kind}\t{status}\t{names}\t{codes}"

private def inventoryRoots (env : Environment) : CoreM (Array Name) := do
  if (← IO.getEnv "LEAP_TRANSFER_EXPORTS") == some "both" then
    let session := `Leap.Statement.kernel_sound
    let dag := `Layered.Stateful.kernel_sound_dag
    let sessionProgram ← programOfExport env session
      `Layered.Stateful.pure_kernel_sound `Leap.Statement.pureSessionProgram
    let dagProgram ← programOfExport env dag
      `Layered.Stateful.pure_kernel_sound_multi_process `Leap.Statement.pureM6Program
    return (← startBodies env sessionProgram (some session)) ++
      (← startBodies env dagProgram (some dag))
  startBodies env `Leap.Statement.pureSessionProgram none

end TransferInventory

-- The command elaborator schedules bounded term elaboration tasks. The body
-- work list retains visited nodes across batches, including recursive edges.
run_cmd do
  let env ← getEnv
  let roots ← Elab.Command.liftCoreM (TransferInventory.inventoryRoots env)
  let mut work : TransferInventory.BodyWalk := { pending := roots }
  while !work.pending.isEmpty do
    work ← Elab.Command.liftTermElabM (TransferInventory.emitBodyBatch env work)

run_cmd do
  let env ← getEnv
  Elab.Command.liftCoreM (TransferInventory.emitAliases env)

run_cmd do
  let env ← getEnv
  let names := TransferInventory.proofNames env
  for offset in [:names.size:32] do
    Elab.Command.liftTermElabM (TransferInventory.emitProofBatch env (names.extract offset (offset + 32)))
