module

public import LeapRefinement.Host.Recorded
public meta import Lean

/-! Synthesize a consuming body from its unfolded, elaborated source equation. -/

public meta section

open Lean Meta Elab Tactic

namespace Leap.Host

/-- Each named constant is an effectful callee in this body. Its implementation can
be specialized to this instruction's site or to a concrete callback dictionary. -/
syntax "derive_host_body" "[" (ident " := " term),+ "]" : tactic

/-- The pointwise core and factorization at the exact telescope of a source function. -/
syntax "host_impl% " term:max term:max " for " term:max : term

elab_rules : term
  | `(host_impl% $sig $call for $src) => do
    let sig ← Term.elabTerm sig (some (mkConst ``Signature))
    let src ← Term.elabTerm src none
    let call ← Term.elabTerm call none
    forallTelescope (← inferType src) fun args _ => do
      mkForallFVars args (← mkAppOptM ``Implementation #[some sig, none, some call, some (mkAppN src args)])

/-- The typed program at every instantiation of the source function. -/
elab "body_impl% " "for " src:term:max : term => do
  let src ← Term.elabTerm src none
  forallTelescope (← inferType src) fun args _ => do
    mkForallFVars args (← mkAppM `Leap.Host.Occurrence.BodyImplementation #[mkAppN src args])

private def implementationType (type : Expr) : Option Name := do
  let head ← type.getAppFn.constName?
  if head == ``Implementation || head.toString == "Leap.Host.Occurrence.BodyImplementation" then some head
  else none

private partial def deriveBody (rules : Array (Name × Expr)) (goal : MVarId) : TacticM Unit :=
  goal.withContext do
    let ty ← whnf (← instantiateMVars (← goal.getType))
    if ty.isForall then
      let (_, sub) ← goal.intro1P
      return ← deriveBody rules sub
    let some implementation := implementationType ty
      | throwError "expected a host implementation, got {ty}"
    let body := ty.appArg!.headBeta
    let marked (x : Expr) := (x.find? fun e => e.isConst && rules.any (fun r => e.isConstOf r.1)).isSome
    if !marked body then
      let [] ← goal.apply (← mkConstWithFreshMVarLevels (Name.str implementation "lift"))
        | throwError "failed to lift {body}"
      return
    let head := body.getAppFn
    let candidates := rules.filter fun r => head.isConstOf r.1
    unless candidates.isEmpty do
      if body.getAppArgs.any marked then throwError "nested host instruction at {body}"
      for candidate in candidates do
        if let some () ← observing? (do
          let [] ← goal.apply candidate.2 | throwError "incomplete specialization"
          pure ()) then return
      throwError "no host implementation for the arguments at {body}"
    if head.isConstOf ``Bind.bind || head.isConstOf ``Aeneas.Std.bind then
      let subs ← goal.apply (← mkConstWithFreshMVarLevels (Name.str implementation "bind"))
      for sub in subs do deriveBody rules sub
      return
    if head.isConstOf ``Aeneas.Std.uncurry then
      let some next ← unfoldDefinition? body | throwError "failed to open tuple continuation"
      return ← deriveBody rules (← goal.change (mkApp ty.appFn! next))
    if body.isLet then
      return ← deriveBody rules (← goal.change (mkApp ty.appFn! (body.letBody!.instantiate1 body.letValue!)))
    if let some m ← matchMatcherApp? body (alsoCasesOn := true) then
      if m.discrs.any marked then throwError "host instruction in match discriminant: {body}"
      if m.discrs.size == 1 && m.alts.size == 1 then
        let d := m.discrs[0]!
        if (← inferType d).isAppOf ``Prod then
          let pair ← mkAppM ``Prod.mk #[← mkAppM ``Prod.fst #[d], ← mkAppM ``Prod.snd #[d]]
          let args := body.getAppArgs.set! (m.numParams + 1) pair
          if let some next ← reduceRecMatcher? (mkAppN head args) then
            return ← deriveBody rules (← goal.change (mkApp ty.appFn! next))
    if let some next ← reduceRecMatcher? body then
      return ← deriveBody rules (← goal.change (mkApp ty.appFn! next))
    if let some m ← matchMatcherApp? body (alsoCasesOn := true) then
      if let some d := m.discrs[0]? then
        let stx ← Term.exprToSyntax d
        setGoals [goal]
        evalTactic (← `(tactic| cases ($stx)))
        for sub in ← getGoals do deriveBody rules sub
        return
    unless head.isConstOf ``ite || head.isConstOf ``dite do
      throwError "unsupported host call in {body}"
    if marked body.getAppArgs[1]! then throwError "host instruction in branch condition: {body}"
    setGoals [goal]
    try evalTactic (← `(tactic| split))
    catch e => throwError "cannot translate head {head}: {e.toMessageData}"
    let subs ← getGoals
    for sub in subs do deriveBody rules sub

elab_rules : tactic
  | `(tactic| derive_host_body [$[$names:ident := $impls:term],*]) => withMainContext do
    let rules ← (names.zip impls).mapM fun entry => do
      return (← realizeGlobalConstNoOverloadWithInfo entry.1, ← elabTerm entry.2 none)
    let goal ← getMainGoal
    let target ← whnf (← instantiateMVars (← goal.getType))
    unless (implementationType target).isSome do throwError "expected host implementation, got {target}"
    let body := target.appArg!
    for rule in rules do
      unless (body.find? (·.isConstOf rule.1)).isSome do
        throwError "expected call to {rule.1} in the unfolded source equation"
    deriveBody rules goal
    setGoals []

end Leap.Host
