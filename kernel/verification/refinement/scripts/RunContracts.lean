import Lean.Util.CollectAxioms

open Lean Meta

namespace RunContracts

private def twinPrefix := "Leap.Host.Twin.Body."

private partial def familyMembers (code : Expr) : Array Name :=
  let code := code.consumeMData
  if code.isAppOfArity ``Fin.cases 4 then
    let args := code.getAppArgs
    if let some declName := args[2]!.consumeMData.constName? then
      #[declName] ++ familyMembers args[3]!
    else #[]
  else #[]

private def indexedMembers (family index : Expr) : MetaM (Array Name) := do
  let some declName := family.constName? | return #[]
  unless declName.toString.startsWith twinPrefix && declName.getString! == "members" do return #[]
  let some value := ((← getEnv).find? declName).bind ConstantInfo.value? | return #[]
  let members := familyMembers value
  let value ← whnf (mkProj ``Fin 0 index)
  if let some i ← getNatValue? value then
    return (members[i]?).toArray
  -- A group statement can quantify over the index. The mapping review
  -- establishes that its hypotheses select the mapped member.
  if index.isFVar then return members
  return #[]

private partial def bodiesOf (fuel : Nat) (body : Expr) : MetaM (Array (Name × String)) := do
  if fuel == 0 then return #[]
  let body := body.consumeMData.headBeta
  if let .letE _ _ value body _ := body then
    return ← bodiesOf (fuel - 1) (body.instantiate1 value)
  let head := body.getAppFn.constName?.getD .anonymous
  let args := body.getAppArgs
  if head.toString.startsWith twinPrefix then return #[(head, "direct")]
  if head == `Leap.Host.Occurrence.Body.mutual && args.size == 7 then
    return (← indexedMembers args[4]! args[5]!).map (·, "indexed")
  if head == `Leap.Host.Occurrence.MBody.ofBody then
    return ← bodiesOf (fuel - 1) body.appArg!
  if head == `Leap.Host.Occurrence.Body.bind || head == `Leap.Host.Occurrence.MBody.bind then
    return #[]
  if let some next ← unfoldDefinition? body then
    return ← bodiesOf (fuel - 1) next
  return #[]

private partial def returningBody (fuel : Nat) (run : Expr) : MetaM (Array (Name × String)) := do
  if fuel == 0 then return #[]
  let run := run.consumeMData.headBeta
  if let .letE _ _ value body _ := run then
    return ← returningBody (fuel - 1) (body.instantiate1 value)
  let head := run.getAppFn.constName?.getD .anonymous
  let args := run.getAppArgs
  let bodyPosition :=
    if head == `Leap.Host.Occurrence.Body.eval then some 2
    else if head == `Leap.Host.PureRun.bodyAt then some 1
    else if head == `Leap.Host.Occurrence.MBody.evalWith then some 6
    else none
  if let some position := bodyPosition then
    let some body := args[position]? | return #[]
    return ← bodiesOf 16 body
  if head == `Aeneas.Std.bind || head == `Leap.Host.bindCore then return #[]
  if let some next ← unfoldDefinition? run then
    return ← returningBody (fuel - 1) next
  return #[]

private partial def fromPremise (fuel : Nat) (premise : Expr) : MetaM (Array (Name × String)) := do
  if fuel == 0 then return #[]
  let premise := premise.consumeMData.headBeta
  if let .letE _ _ value body _ := premise then
    return ← fromPremise (fuel - 1) (body.instantiate1 value)
  if let some (_, lhs, rhs) := premise.eq? then
    if rhs.isAppOf `Aeneas.Std.Result.ok then
      return ← returningBody 16 lhs
    if lhs.isAppOf `Aeneas.Std.Result.ok then
      return ← returningBody 16 rhs
    return #[]
  if premise.isAppOfArity ``And 2 then
    return (← fromPremise (fuel - 1) (premise.getArg! 0)) ++
      (← fromPremise (fuel - 1) (premise.getArg! 1))
  if let some unfolded ← unfoldDefinition? premise then
    -- A named run wrapper can reduce to an equality. Do not mine invariant
    -- predicates for nested runs by unfolding their conjunctions.
    unless unfolded.isAppOf ``And do return ← fromPremise (fuel - 1) unfolded
  return #[]

private def indexedMembersCallback (family index : Expr) : MetaM (Array (Name × String)) := do
  let some declName := family.constName? | return #[(.anonymous, "indexed-unresolved")]
  unless declName.toString.startsWith twinPrefix && declName.getString! == "members" do
    return #[(declName, "indexed-unresolved")]
  let some value := ((← getEnv).find? declName).bind ConstantInfo.value?
    | return #[(declName, "indexed-unresolved")]
  let members := familyMembers value
  if members.isEmpty then return #[(declName, "indexed-unresolved")]
  let value ← whnf (mkProj ``Fin 0 index)
  if let some i ← getNatValue? value then
    if let some member := members[i]? then
      return #[(member, "indexed-callback")]
    return #[(declName, "indexed-unresolved")]
  if index.isFVar then
    return members.map (·, "indexed-callback")
  return #[(declName, "indexed-unresolved")]

private def isRunHead (n : Name) : Bool :=
  n == `Leap.Host.Occurrence.Body.eval ||
  n == `Leap.Host.PureRun.bodyAt ||
  n == `Leap.Host.Occurrence.MBody.evalWith

private def mentionsRunHead (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .const n _ => isRunHead n
    | _ => false).isSome

private partial def bodiesOfCallback (fuel : Nat) (body : Expr) : MetaM (Array (Name × String)) := do
  let body := body.consumeMData.headBeta
  if let .letE _ _ value body _ := body then
    return ← bodiesOfCallback fuel (body.instantiate1 value)
  let head := body.getAppFn.constName?.getD .anonymous
  let args := body.getAppArgs
  if head.toString.startsWith twinPrefix then return #[(head, "callback")]
  if head == `Leap.Host.Occurrence.Body.mutual && args.size == 7 then
    return ← indexedMembersCallback args[4]! args[5]!
  if head == `Leap.Host.Occurrence.MBody.ofBody then
    return ← bodiesOfCallback fuel body.appArg!
  if head == `Leap.Host.Occurrence.Body.bind || head == `Leap.Host.Occurrence.MBody.bind then
    return #[(head, "callback-unresolved")]
  if let some next ← unfoldDefinition? body then
    if fuel == 0 then return #[(head, "callback-unresolved")]
    return ← bodiesOfCallback (fuel - 1) next
  return #[(.anonymous, "callback-unresolved")]

private partial def returningBodyCallback (fuel : Nat) (run : Expr) : MetaM (Array (Name × String)) := do
  let run := run.consumeMData.headBeta
  if let .letE _ _ value body _ := run then
    return ← returningBodyCallback fuel (body.instantiate1 value)
  let head := run.getAppFn.constName?.getD .anonymous
  let args := run.getAppArgs
  let bodyPosition :=
    if head == `Leap.Host.Occurrence.Body.eval then some 2
    else if head == `Leap.Host.PureRun.bodyAt then some 1
    else if head == `Leap.Host.Occurrence.MBody.evalWith then some 6
    else none
  if let some position := bodyPosition then
    let some body := args[position]? | return #[(head, "callback-unresolved")]
    let found ← bodiesOfCallback 16 body
    if found.isEmpty then return #[(.anonymous, "callback-unresolved")]
    return found
  if head == `Aeneas.Std.bind || head == `Leap.Host.bindCore then return #[]
  if let some next ← unfoldDefinition? run then
    if fuel == 0 then return #[(head, "callback-unresolved")]
    return ← returningBodyCallback (fuel - 1) next
  return #[]

private partial def scanRunsInCallback (fuel : Nat) (expr : Expr) : MetaM (Array (Name × String)) := do
  let expr := expr.consumeMData.headBeta
  if let .letE _ _ value body _ := expr then
    return ← scanRunsInCallback fuel (body.instantiate1 value)
  if expr.isForall then
    return ← forallTelescope expr fun args body => do
      let mut out := #[]
      for arg in args do
        out := out ++ (← scanRunsInCallback fuel (← inferType arg))
      return out ++ (← scanRunsInCallback fuel body)
  if expr.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope (expr.getArg! 1) fun xs body => do
      let mut out := #[]
      for x in xs do
        out := out ++ (← scanRunsInCallback fuel (← inferType x))
      return out ++ (← scanRunsInCallback fuel body)
  if expr.isAppOfArity ``And 2 || expr.isAppOfArity ``Or 2 || expr.isAppOfArity ``Iff 2 then
    return (← scanRunsInCallback fuel (expr.getArg! 0)) ++
      (← scanRunsInCallback fuel (expr.getArg! 1))
  if expr.isAppOfArity ``Not 1 then
    return ← scanRunsInCallback fuel (expr.getArg! 0)
  if let some (_, lhs, rhs) := expr.eq? then
    return (← returningBodyCallback 16 lhs) ++ (← returningBodyCallback 16 rhs)
  if let some unfolded ← unfoldDefinition? expr then
    let unfolded := unfolded.consumeMData.headBeta
    if unfolded.eq?.isSome || unfolded.isLet then
      if fuel == 0 then return #[(expr.getAppFn.constName?.getD .anonymous, "callback-unresolved")]
      return ← scanRunsInCallback (fuel - 1) unfolded
  return #[]

private partial def callbacksFromPremise (unfoldFuel : Nat) (inStruct : Bool) (premise : Expr) :
    MetaM (Array (Name × String)) := do
  let premise := premise.consumeMData.headBeta
  if let .letE _ _ value body _ := premise then
    return ← callbacksFromPremise unfoldFuel inStruct (body.instantiate1 value)
  if premise.isForall then
    let found ← scanRunsInCallback 12 premise
    if found.isEmpty && mentionsRunHead premise then
      return #[(.anonymous, "callback-unresolved")]
    return found
  if premise.isAppOfArity ``Not 1 then
    let inner := premise.getArg! 0
    let found ← scanRunsInCallback 12 inner
    if found.isEmpty && mentionsRunHead inner then
      return #[(.anonymous, "callback-unresolved")]
    return found
  if premise.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope (premise.getArg! 1) fun xs body => do
      let mut out := #[]
      for x in xs do
        out := out ++ (← callbacksFromPremise unfoldFuel inStruct (← inferType x))
      return out ++ (← callbacksFromPremise unfoldFuel inStruct body)
  if premise.isAppOfArity ``And 2 || premise.isAppOfArity ``Or 2 || premise.isAppOfArity ``Iff 2 then
    return (← callbacksFromPremise unfoldFuel inStruct (premise.getArg! 0)) ++
      (← callbacksFromPremise unfoldFuel inStruct (premise.getArg! 1))
  let fn := premise.getAppFn
  if !inStruct && (← isProp premise) then
    if let some fnName := fn.constName? then
      let env ← getEnv
      if isStructure env fnName && fnName != ``And && fnName != ``Exists && fnName != ``Prod &&
          fnName != ``Or && fnName != ``Iff then
        let ctor := getStructureCtor env fnName
        let args := premise.getAppArgs
        if ctor.numParams ≤ args.size then
          let ctorHead := mkAppN (mkConst ctor.name fn.constLevels!) (args.extract 0 ctor.numParams)
          let ctorType ← inferType ctorHead
          return ← forallTelescope ctorType fun fields _ => do
            let mut out := #[]
            for field in fields do
              out := out ++ (← callbacksFromPremise unfoldFuel true (← inferType field))
            return out
  if unfoldFuel > 0 then
    if let some unfolded ← withTransparency .all (unfoldDefinition? premise) then
      if unfolded.isForall || unfolded.isAppOf ``And || unfolded.isAppOf ``Or ||
          unfolded.isAppOf ``Iff || unfolded.isAppOf ``Not || unfolded.isAppOf ``Exists ||
          unfolded.isLet then
        return ← callbacksFromPremise (unfoldFuel - 1) inStruct unfolded
      else if !inStruct then
        return ← callbacksFromPremise (unfoldFuel - 1) inStruct unfolded
  return #[]

private def emitDeclaration (env : Environment) (declName : Name) : MetaM Unit := do
  let some info := env.find? declName
    | logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str "missing", .arr #[], .arr #[], .arr #[]]).compress}"
      return
  let .thmInfo thm := info
    | logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str "not-theorem", .arr #[], .arr #[], .arr #[]]).compress}"
      return
  let axioms ← collectAxioms declName
  let (runs, callbacks) ← forallTelescope thm.type fun premises _ => do
    let runs ← premises.mapM fun premise => do fromPremise 12 (← inferType premise)
    let callbacks ← premises.mapM fun premise => do callbacksFromPremise 2 false (← inferType premise)
    return (runs.flatten, callbacks.flatten)
  let runs := runs.map fun (body, mode) => Json.arr #[.str body.toString, .str mode]
  let callbacks := callbacks.map fun (body, mode) => Json.arr #[.str body.toString, .str mode]
  let status := if axioms.contains `sorryAx then "open" else "checked"
  logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str status, toJson (axioms.map Name.toString), .arr runs, .arr callbacks]).compress}"

end RunContracts

run_cmd do
  let some path ← IO.getEnv "LEAP_RUN_CONTRACT_DECLARATIONS"
    | throwError "The mapping tool supplies the reviewed declaration names"
  let names := (← IO.FS.readFile path).splitOn "\n"
  let env ← getEnv
  Elab.Command.liftTermElabM do
    for declName in names do
      unless declName.isEmpty do RunContracts.emitDeclaration env declName.toName
