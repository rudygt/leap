import Layered.Nbe.Physical.CoreBodies
import Layered.Nbe.Physical.CoreBodiesA1
import Layered.Nbe.Physical.CoreBodiesB
import Layered.Nbe.Physical.CoreBodiesC1
import Layered.Nbe.Physical.CoreBodiesC2
import Layered.Nbe.Physical.CoreBodiesD
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Check.Unwind

/-! # Term-field preservation in the evaluator

The core evaluator changes its local evaluator state while retaining its
input terms. The induction ranges over the generated mutual fixpoint,
including closure captures, error payloads and callbacks that return an
engine. Each component's proof follows the extracted binds.
-/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Lean Elab Meta Command Tactic
set_option maxRecDepth 20000
set_option linter.unusedTactic false

/-- Returned engines and bare term stores, including those inside a product
or sum, retain the input terms. A returned closure preserves the same
property when supplied with a capture satisfying it. -/
class KeepsTerms (α : Type) where
  keeps : term.Terms → α → Prop

private instance (priority := low) keepsUntracked {α : Type} : KeepsTerms α := ⟨fun _ _ => True⟩
instance : KeepsTerms nbe.Engine := ⟨fun t e => e.t = t⟩
instance : KeepsTerms term.Terms := ⟨fun t out => out = t⟩
instance {α β} [KeepsTerms α] [KeepsTerms β] : KeepsTerms (α × β) :=
  ⟨fun t p => KeepsTerms.keeps t p.1 ∧ KeepsTerms.keeps t p.2⟩
instance {α β} [KeepsTerms α] [KeepsTerms β] : KeepsTerms (α ⊕ β) :=
  ⟨fun t => Sum.elim (KeepsTerms.keeps t) (KeepsTerms.keeps t)⟩

instance {α β} [KeepsTerms α] [KeepsTerms β] : KeepsTerms (α → β) :=
  ⟨fun t f => ∀ x, KeepsTerms.keeps t x → KeepsTerms.keeps t (f x)⟩
instance : KeepsTerms nbe.Engine.conv_lambdas.closure :=
  ⟨fun t c => c.2.2.1.t = t⟩
instance : KeepsTerms nbe.Engine.conv_pis.closure :=
  ⟨fun t c => c.2.2.1.t = t⟩

private partial def engineInput (x : Expr) (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  if ty.isConstOf ``nbe.Engine then return some x
  else if ty.isAppOfArity ``Prod 2 then
    if let some e ← engineInput (← mkAppM ``Prod.fst #[x]) ty.appFn!.appArg! then return some e
    else engineInput (← mkAppM ``Prod.snd #[x]) ty.appArg!
  else return none

private def frameParameters (fnName : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels fnName
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let fiName := fnName ++ `fixpoint_induct
  let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv) fnName
    | return Array.replicate arity false
  if info.declNames.size != 1 then return Array.replicate arity false
  executeReservedNameAction fiName
  let fi ← mkConstWithFreshMVarLevels fiName
  let all ← forallTelescope (← inferType fn)
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fixed ← forallTelescope (← inferType fi) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return all.map (fun x => fixed.contains x)

private def frameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

/-- Check the result shape after unfolding generated type aliases so that
the fallback for ordinary values cannot hide a retained engine or store. -/
private partial def checkTermCarriers (ty : Expr) : MetaM Bool := do
  let shape ← whnf ty
  let carriesTerms ←
    if shape.isConstOf ``nbe.Engine || shape.isConstOf ``term.Terms then
      pure true
    else if shape.isAppOfArity ``Prod 2 || shape.isAppOfArity ``Sum 2 then
      let left ← checkTermCarriers shape.appFn!.appArg!
      let right ← checkTermCarriers shape.appArg!
      pure (left || right)
    else if shape.isForall then
      let domain ← checkTermCarriers shape.bindingDomain!
      let codomain ← withLocalDeclD `x shape.bindingDomain! fun x =>
        checkTermCarriers (shape.bindingBody!.instantiate1 x)
      pure (domain || codomain)
    else
      pure ((shape.find? fun e => e.isConstOf ``nbe.Engine || e.isConstOf ``term.Terms).isSome)
  if carriesTerms then
    let inst ← synthInstance (mkApp (mkConst ``KeepsTerms) ty)
    if inst.getAppFn.isConstOf ``keepsUntracked then
      throwError "term-field frame is missing a carrier in {ty}"
  return carriesTerms

private def frameType (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  forallTelescopeReducing (← inferType fn) fun xs result => do
    let mut foundInput := none
    for x in xs do
      if let some found ← engineInput x (← inferType x) then
        foundInput := some found
        break
    let some en := foundInput | throwError "engine input not found for {fn}"
    -- A helper that receives the engine fields as separate arguments rebuilds
    -- its returned engine from the explicit term store.
    let explicitTerms ← xs.findM? fun x => return (← whnf (← inferType x)).isConstOf ``term.Terms
    let t ← match explicitTerms with
      | some t => pure t
      | none => mkAppM ``nbe.Engine.t #[en]
    unless result.isAppOfArity ``Result 1 do
      throwError "expected evaluator result for {fn}, got {result}"
    discard <| checkTermCarriers result.appArg!
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let keeps ← mkAppM ``KeepsTerms.keeps #[t, out]
      let implication ← mkArrow eq keeps
      mkForallFVars ((frameArgs xs parameters).push out) implication

elab "core_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let pred ← frameType (mkApp (mkConst getter) fs) (Array.replicate (← forallTelescope (← inferType (mkApp (mkConst getter) fs)) fun xs _ => pure xs.size) false)
    let declName := getter ++ `terms_frame
    let value ← mkLambdaFVars #[fs] pred
    let type ← inferType value
    addDecl (.defnDecl {
      «name» := declName
      levelParams := []
      type := type
      value := value
      hints := .regular 0
      safety := .safe })


open Lean.Order

private def mkFrameAdm (getter : Name) : TermElabM (Expr × Expr) := do
  let fnType ← withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs =>
    inferType (mkApp (mkConst getter) fs)
  withLocalDeclD `f fnType fun f => do
    let frame ← frameType f (Array.replicate (← forallTelescope (← inferType f) fun xs _ => pure xs.size) false)
    let pred ← mkLambdaFVars #[f] frame
    let lift := mkApp (mkConst (getter ++ `admissible)) pred
    let admTy ← inferType lift
    let proof ← Term.elabTermEnsuringType (← `(by admissible_call_eq_ok)) admTy.bindingDomain!
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    pure (pred, mkApp lift proof)

-- Assemble admissibility from every component of the generated tuple.
set_option maxHeartbeats 6000000 in
-- one elaboration checks the admissibility of every component of the evaluator block
run_cmd do
  liftTermElabM do
    let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv) ``Kernel.nbe.reduction.Engine.scoped_whnf
      | throwError "missing evaluator block"
    let proofs ← info.declNames.toList.mapM fun decl => do
      let getter := `Proof.Core ++ decl.replacePrefix `Kernel.nbe.Engine .anonymous
      return (← mkFrameAdm getter).2
    let mut some proof := proofs.getLast? | throwError "empty evaluator block"
    for next in proofs.dropLast.reverse do
      let p ← inferType next
      let q ← inferType proof
      proof ← mkAppOptM ``Lean.Order.admissible_and
        #[p.getArg! 0, p.getArg! 1, p.getArg! 2, q.getArg! 2, next, proof]
    let type ← inferType proof
    let predicate := type.getArg! 2
    let predicateType ← inferType predicate
    addDecl (.defnDecl {
      «name» := `CoreTermFrames
      levelParams := []
      type := predicateType
      value := predicate
      hints := .regular 0
      safety := .safe })
    let checked := mkApp3 (mkConst ``Lean.Order.admissible [1]) (type.getArg! 0) (type.getArg! 1)
      (mkConst `CoreTermFrames)
    addDecl (.thmDecl {
      «name» := `CoreTermFrames.admissible
      levelParams := []
      type := checked
      value := proof })
    logInfo m!"Term frame admissibility covers {proofs.length} evaluator components."

private def evaluatorComponents : CoreM (Array Name) := do
  let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv) ``Kernel.nbe.reduction.Engine.scoped_whnf
    | throwError "missing evaluator block"
  return info.declNames.map fun orig => `Proof.Core ++ orig.replacePrefix `Kernel.nbe.Engine .anonymous

private def frameProjection (i count : Nat) (frames : Expr) : Expr :=
  let tail := (List.range i).foldl (fun p _ => mkProj ``And 1 p) frames
  if i + 1 = count then tail else mkProj ``And 0 tail

-- Select the frame by the exact function used by the extracted bind.
elab "name_last_early " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

syntax "finish_core_frame " ident ident : tactic
syntax "finish_atomic_core_frame " ident ident : tactic

private def collectCallbackFrame (h : LocalDecl) (head : Name) (args : Array Expr) (out : Expr)
    (frames : Ident) : TacticM Ident := do
  let en := args[3]!
  let lhs ← mkAppM ``nbe.Engine.t #[← mkAppM ``Prod.snd #[out]]
  let rhs ← mkAppM ``nbe.Engine.t #[en]
  let statement ← Term.exprToSyntax (← mkEq lhs rhs)
  let fresh := mkIdent (← mkFreshUserName `callbackFrame)
  let call := mkIdent h.userName
  let rule := mkIdent (if head == ``nbe.Engine.guarded then `Layered.Check.guarded_keeps_terms
    else `Layered.Check.under_keeps_terms)
  evalTactic (← `(tactic|
    have $fresh:ident : $statement := by
      refine $rule:ident ?_ $call:ident
      intros
      name_last_early callback
      core_opaque (try dsimp only at callback)
      unwind callback
      all_goals finish_atomic_core_frame callback $frames:ident))
  pure fresh

private def helperFrames (loopName ihName : Ident) (recursive : Bool) (frames : Option Ident := none) (callbacks : Bool := true) : TacticM (Array Ident) := withMainContext do
  let loop ← if recursive then pure (some (← getLocalDeclFromUserName loopName.getId).toExpr) else pure none
  let ih ← if recursive then pure (some (← getLocalDeclFromUserName ihName.getId).toExpr) else pure none
  let env ← getEnv
  let core ← if frames.isSome then evaluatorComponents else pure #[]
  let frameHyp ← frames.mapM fun frameId => return (← getLocalDeclFromUserName frameId.getId).toExpr
  let hyps := (← getLCtx).getFVarIds
  let mut facts := #[]
  for h in hyps do
    let ty ← instantiateMVars (← h.getDecl).type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.isAppOf ``Result.ok do continue
    let fn := lhs.consumeMData.getAppFn
    let mut args := lhs.getAppArgs
    if let some frameId := if callbacks then frames else none then
      if let some callee := fn.constName? then
        if callee == ``nbe.Engine.guarded || callee == ``nbe.Engine.under then
          let discovered ← collectCallbackFrame (← h.getDecl) callee args rhs.appArg! frameId
          facts := facts.push discovered
          continue
    let frame ← if loop == some fn then pure ih else
      match fn.constName? with
      | none => pure none
      | some n =>
        if let some i := core.idxOf? n then
          args := args.extract 1 args.size
          pure (frameHyp.map (frameProjection i core.size))
        else
          let frameName := n ++ `terms_kept
          if env.contains frameName then
            args := frameArgs args (← frameParameters n)
            pure (some (mkConst frameName fn.constLevels!))
          else pure none
    let some frame := frame | continue
    let proof := mkApp2 (mkAppN frame args) rhs.appArg! (.fvar h)
    let type ← inferType proof
    let localName ← mkFreshUserName `termFrame
    let g ← (← getMainGoal).assert localName type proof
    let (_, g) ← g.intro1P
    replaceMainGoal [g]
    facts := facts.push (mkIdent localName)
  return facts

private def finishTermFrames (call loop ih : Ident) (recursive : Bool) (frames : Option Ident := none) (callbacks : Bool := true) : TacticM Unit := do
  let callHead ← withMainContext do
    let ty := (← getLocalDeclFromUserName call.getId).type
    pure (ty.eq?.bind fun (_, lhs, _) => lhs.getAppFn.constName?)
  if callHead == some ``Result.fail then
    evalTactic (← `(tactic| exact (vis_not_ok $call:ident).elim))
    return
  if callHead == some ``Result.div then
    evalTactic (← `(tactic| exact (div_not_ok $call:ident).elim))
    return
  let impossible ← withMainContext do
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      if rhs.isAppOf ``Result.ok then
        if lhs.isAppOf ``Result.fail then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (vis_not_ok $h:ident).elim))
          return true
        if lhs.isAppOf ``Result.div then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (div_not_ok $h:ident).elim))
          return true
    return false
  if impossible then return
  let facts ← helperFrames loop ih recursive frames callbacks
  let facts ← withMainContext do
    let mut result := facts
    for ld in ← getLCtx do
      if ld.userName.toString.startsWith "joinedFrame" then
        result := result.push (mkIdent ld.userName)
    return result
  evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))
  let casesAt ← withMainContext do
    let mut casesAt := #[]
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      let constructed (e : Expr) := e.isAppOf ``Sum.inl || e.isAppOf ``Sum.inr || e.isAppOf ``Prod.mk
      if constructed rhs && !constructed lhs then
        casesAt := casesAt.push (mkIdent ld.userName)
      else if constructed lhs && !constructed rhs then
        let reversed ← mkAppM ``Eq.symm #[ld.toExpr]
        let n ← mkFreshUserName `constructorAt
        let g ← (← getMainGoal).assert n (← inferType reversed) reversed
        let (_, g) ← g.intro1P
        replaceMainGoal [g]
        casesAt := casesAt.push (mkIdent n)
    pure casesAt
  evalTactic (← `(tactic| simp only [KeepsTerms.keeps, true_and, and_true, Sum.elim_inl, Sum.elim_inr,
    Prod.fst, Prod.snd, $[$casesAt:ident],*] at $[$facts]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let mut equalities := #[]
      let mut shapes := #[]
      for f in facts do
        let ld ← getLocalDeclFromUserName f.getId
        if let some (ty, _, _) := ld.type.eq? then
          if ty.isConstOf ``term.Terms then
            equalities := equalities.push f
          else
            shapes := shapes.push f
        else
          shapes := shapes.push f
      unless equalities.isEmpty do
        evalTactic (← `(tactic| try simp only [$[$equalities:ident],*] at $[$shapes]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    try
      evalTactic (← `(tactic|
        first
        | assumption
        | (simp only [$[$facts:ident],*] <;> (repeat' constructor) <;> assumption)
        | (repeat' first
             | assumption
             | rfl
             | apply True.intro
             | apply And.intro
             | (rintro ⟨_, _, _, _⟩ held; exact held)
             | intro
           done)
        | (obtain ⟨introKeep, _, _, backKeep⟩ := $(facts.back?.getD (mkIdent `unknown)):ident
           exact backKeep _ introKeep)
        | solve_by_elim only [Eq.refl, True.intro, And.intro, $[$facts:ident],*]))
    catch _ =>
      withMainContext do
        let target ← getMainTarget
        let mut detail := #[]
        for ld in ← getLCtx do
          if casesAt.any (fun n => n.getId == ld.userName) || facts.any (fun n => n.getId == ld.userName) then
            detail := detail.push ld.type
        let callType := (← getLocalDeclFromUserName call.getId).type
        let lhs := (callType.eq?.map fun (_, lhs, _) => lhs.consumeMData).getD callType
        let head := lhs.getAppFn
        let arg := lhs.getAppArgs[lhs.getAppNumArgs - 2]?
        let argHead := arg.map fun x => x.consumeMData.getAppFn
        throwError "term-frame goal {target}; call head: {head}; bound head: {argHead}; frame facts: {detail}"

elab_rules : tactic
  | `(tactic| finish_core_frame $call:ident $frames:ident) =>
    finishTermFrames call (mkIdent `_) (mkIdent `_) false (some frames)
  | `(tactic| finish_atomic_core_frame $call:ident $frames:ident) =>
    finishTermFrames call (mkIdent `_) (mkIdent `_) false (some frames) false

elab "expose_tuple_aliases" : tactic => withMainContext do
  let locals := (← getLCtx).getFVarIds
  for fvar in locals do
    let decl ← fvar.getDecl
    if let some n := decl.type.getAppFn.constName? then
      if n.toString.endsWith ".closure" || n.toString.contains ".closure_" then
        let type ← whnf decl.type
        if type.isAppOf ``Prod then
          let g ← (← getMainGoal).changeLocalDecl fvar type
          replaceMainGoal [g]

private theorem kept_bind {α β} [KeepsTerms α] [KeepsTerms β]
    {t : term.Terms} {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = ok out)
    (bound : ∀ v, a = ok v → KeepsTerms.keeps t v)
    (then_ : ∀ v, KeepsTerms.keeps t v → k v = ok out → KeepsTerms.keeps t out) :
    KeepsTerms.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  exact then_ v (bound v h) h'

open Layered.Check in
partial def runCoreFrame (call frames : Ident) (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "frame proof did not terminate"
  let next ← withMainContext do
    let decl ← getLocalDeclFromUserName call.getId
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | return false
    let lhs := lhs.consumeMData
    let normalize := fun (e : Expr) =>
      let head := e.getAppFn.consumeMData
      match head with
      | .letE _ _ value body _ => (mkAppN (body.instantiate1 value) e.getAppArgs).headBeta.consumeMData
      | .lam .. => (mkAppN head e.getAppArgs).headBeta.consumeMData
      | _ => e
    let mut lhs' := normalize lhs
    for _ in [:10] do
      let step := normalize lhs'
      if step == lhs' then break
      lhs' := step
    if lhs' != lhs then
      let goal ← (← getMainGoal).changeLocalDecl decl.fvarId (← mkEq lhs' rhs)
      replaceMainGoal [goal]
    let lhs := lhs'
    unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do return false
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    if x.isAppOf ``ite || x.isAppOf ``dite || (← isMatcherApp x) then
      evalTactic (← `(tactic| refine kept_bind $call:ident ?_ ?_))
      return true
    return false
  if next then
    match ← getGoals with
    | [left, right] =>
      setGoals [left]
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $call:ident))
      runCoreFrame call frames (fuel - 1)
      let leftGoals ← getGoals
      setGoals [right]
      let frame := mkIdent (← mkFreshUserName `joinedFrame)
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $call:ident))
      runCoreFrame call frames (fuel - 1)
      setGoals (leftGoals ++ (← getGoals))
    | _ => throwError "unexpected number of frame obligations"
  else
    let reduced ← try
      withMainContext do
        let ty := (← getLocalDeclFromUserName call.getId).type
        let some (_, lhs, _) := ty.eq? | throwError "expected returned-call equation"
        if lhs.isAppOf ``ite || lhs.isAppOf ``dite then
          let proposition ← Term.exprToSyntax (lhs.getArg! 1)
          let test := mkIdent (← mkFreshUserName `branch)
          evalTactic (← `(tactic| by_cases $test:ident : $proposition))
          let [yes, no] ← getGoals | throwError "expected two branches"
          setGoals [yes]
          if lhs.isAppOf ``ite then
            evalTactic (← `(tactic| rw [ite_eq_left $test:ident] at $call:ident))
          else
            evalTactic (← `(tactic| rw [dif_pos $test:ident] at $call:ident))
          let positive ← getGoals
          setGoals [no]
          if lhs.isAppOf ``ite then
            evalTactic (← `(tactic| rw [ite_eq_right $test:ident] at $call:ident))
          else
            evalTactic (← `(tactic| rw [dif_neg $test:ident] at $call:ident))
          setGoals (positive ++ (← getGoals))
        else
          evalTactic (← `(tactic| unwind_step $call:ident))
      pure true
    catch _ => pure false
    if reduced then
      let goals ← getGoals
      let mut remaining := #[]
      for goal in goals do
        setGoals [goal]
        runCoreFrame call frames (fuel - 1)
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else
      finishTermFrames call (mkIdent `_) (mkIdent `_) false (some frames)

elab "joined_frame " call:ident " from " frames:ident : tactic =>
  runCoreFrame call frames 500

macro "core_frame_close " call:ident " from " frames:ident : tactic =>
  `(tactic| (core_opaque (expose_tuple_aliases; joined_frame $call:ident from $frames:ident)))

elab "name_last " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

elab "finish_external_frame " call:ident : tactic =>
  finishTermFrames call (mkIdent `_) (mkIdent `_) false

elab "finish_loop_frame " call:ident loop:ident ih:ident : tactic =>
  finishTermFrames call loop ih true

elab "helper_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  let levels := (← getConstInfo getter).levelParams
  let pred ← frameType (mkConst getter (levels.map mkLevelParam)) (← frameParameters getter)
  addDecl (.defnDecl {
    «name» := getter ++ `TermsFrame
    levelParams := levels
    type := mkSort .zero
    value := pred
    hints := .regular 0
    safety := .safe })

elab "intro_fixed_frame " n:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo n
  let n := (← frameParameters declName).count true
  let (_, g) ← (← getMainGoal).introN n
  replaceMainGoal [g]

open Layered.Check



/-- Elaborate a generated command with a heartbeat budget of `n` thousand. -/
def elabWithHeartbeats (n : Nat) (cmd : Syntax) : CommandElabM Unit :=
  withScope (fun sc => { sc with opts := maxHeartbeats.set sc.opts n }) (elabCommand cmd)

/-- Prove the term-field frame of a non-mutual evaluator helper. A recursive
helper uses its generated partial fixpoint induction. Each frame unwinds one
extracted body, beyond the default heartbeat budget. -/
elab "derive_terms_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let frameType := mkIdent (declName ++ `TermsFrame)
  let theoremName := mkIdent (declName ++ `terms_kept)
  let recursive ← liftTermElabM do
    let env ← getEnv
    pure (PartialFixpoint.eqnInfoExt.find? env declName).isSome
  elabCommand (← `(command| helper_frame_type $fn))
  if recursive then
    elabWithHeartbeats 250000 (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro_fixed_frame $fn
        partial_induct $fn
        intro loop ih
        intros
        name_last call
        unwind call
        all_goals finish_loop_frame call loop ih))
  else
    elabWithHeartbeats 250000 (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intros
        name_last call
        unfold $fn at call
        unwind call
        all_goals finish_external_frame call))

derive_terms_frame Kernel.nbe.reduction.ReductionCheckpoint.restore
derive_terms_frame Kernel.nbe.Engine.whnf_walk_loop1
derive_terms_frame Kernel.nbe.Engine.fail
derive_terms_frame Kernel.nbe.Engine.heartbeat
derive_terms_frame Kernel.nbe.Engine.charge_probe
derive_terms_frame Kernel.nbe.Engine.fail_depth_limit
derive_terms_frame Kernel.nbe.Engine.level_eq
derive_terms_frame Kernel.nbe.Engine.fail_str
derive_terms_frame Kernel.nbe.Engine.push
derive_terms_frame Kernel.nbe.Engine.nat
derive_terms_frame Kernel.nbe.Engine.neutral_apply_head
derive_terms_frame Kernel.nbe.Engine.neutral_apply_slice
derive_terms_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_terms_frame Kernel.nbe.diagnostic.Engine.diagnostic
derive_terms_frame Kernel.nbe.Engine.fail_lookup
derive_terms_frame Kernel.nbe.Engine.lookup
derive_terms_frame Kernel.nbe.Engine.intern_frame_one
derive_terms_frame Kernel.nbe.Engine.intern_frame
derive_terms_frame Kernel.nbe.Engine.prune_pushed
derive_terms_frame Kernel.nbe.Engine.extend
derive_terms_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_terms_frame Kernel.nbe.Engine.prune
derive_terms_frame Kernel.nbe.Engine.masked_key
derive_terms_frame Kernel.nbe.Engine.exact_vars
derive_terms_frame Kernel.nbe.Engine.complete_env_loop0
derive_terms_frame Kernel.nbe.Engine.complete_env
derive_terms_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_terms_frame Kernel.nbe.Engine.sparse_key_loop1
derive_terms_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_terms_frame Kernel.nbe.Engine.sparse_frame
derive_terms_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_terms_frame Kernel.nbe.Engine.prune_sparse
derive_terms_frame Kernel.nbe.Engine.sparse_key
derive_terms_frame Kernel.nbe.Engine.fast_key_env_slow
derive_terms_frame Kernel.nbe.Engine.fast_key_env_inline
derive_terms_frame Kernel.nbe.Engine.neutral_proj
derive_terms_frame Kernel.nbe.Engine.unknown_decl
derive_terms_frame Kernel.nbe.Engine.decl
derive_terms_frame Kernel.nbe.Engine.never_zero
derive_terms_frame Kernel.nbe.Engine.projection_error
derive_terms_frame Kernel.nbe.Engine.import_level
derive_terms_frame Kernel.nbe.Engine.subst_level
derive_terms_frame Kernel.nbe.Engine.sort
derive_terms_frame Kernel.nbe.Engine.const_levels_loop
derive_terms_frame Kernel.nbe.Engine.list
derive_terms_frame Kernel.nbe.Engine.const_levels
derive_terms_frame Kernel.nbe.Engine.subst_list_loop
derive_terms_frame Kernel.nbe.Engine.subst_list
derive_terms_frame Kernel.nbe.Engine.check_constant
derive_terms_frame Kernel.nbe.Engine.impl.known
derive_terms_frame Kernel.nbe.Engine.constant
derive_terms_frame Kernel.nbe.Engine.named
derive_terms_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_terms_frame Kernel.nbe.Engine.string_type
derive_terms_frame Kernel.nbe.Engine.fresh
derive_terms_frame Kernel.nbe.diagnostic.Engine.binder_failure
derive_terms_frame Kernel.nbe.Engine.closed_loop
derive_terms_frame Kernel.nbe.Engine.closed
derive_terms_frame Kernel.nbe.diagnostic.Engine.source_binder
derive_terms_frame Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_terms_frame Kernel.nbe.Engine.take_error_if_msg
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_terms_frame Kernel.nbe.Engine.binds_unused
derive_terms_frame Kernel.nbe.Engine.literal
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_terms_frame Kernel.nbe.Engine.conv_loop1
derive_terms_frame Kernel.nbe.Engine.same_closure
derive_terms_frame Kernel.nbe.Engine.nat_predecessor
derive_terms_frame Kernel.nbe.Engine.levels_eq_loop
derive_terms_frame Kernel.nbe.Engine.levels_eq
derive_terms_frame Kernel.nbe.Engine.same_head
derive_terms_frame Kernel.nbe.Engine.neutral_apply
derive_terms_frame Kernel.nbe.Engine.nat_constructor
derive_terms_frame Kernel.nbe.Engine.value_type_expected
derive_terms_frame Kernel.nbe.Engine.subst_root
derive_terms_frame Kernel.nbe.Engine.string_parts
derive_terms_frame Kernel.nbe.Engine.absent_arguments
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_terms_frame Kernel.nbe.Engine.pi_uses_binder
derive_terms_frame Kernel.nbe.Engine.eval_const_head
derive_terms_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.major_function_expected
derive_terms_frame Kernel.nbe.Engine.native_count
derive_terms_frame Kernel.nbe.Engine.finish_increment_pending_loop
derive_terms_frame Kernel.nbe.Engine.finish_increment_pending

namespace Layered.Check
private theorem guarded_keeps_terms {α β : Type}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail}
    (keep : ∀ (input output : nbe.Engine) result,
      f.call_once action input = ok (result, output) → output.t = input.t)
    (call : nbe.Engine.guarded f en action = ok (r, out)) : out.t = en.t := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  split at call
  · obtain ⟨⟨_, _⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [KeepsTerms.keeps, true_and] using nbe.Engine.fail_depth_limit.terms_kept _ _ failed
  · obtain ⟨⟨_, _⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [] using keep _ _ _ ran


private theorem under_keeps_terms {α β : Type}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail} {dom : nbe.V}
    (keep : ∀ (input output : nbe.Engine) arg result,
      f.call_once action (input, arg) = ok (result, output) → output.t = input.t)
    (call : nbe.Engine.under f en dom action = ok (r, out)) : out.t = en.t := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨_, fresh⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨r, ran⟩, evaluated, call⟩ := bind_eq_ok call
  have kept : ran.t = en.t := (keep _ _ _ _ evaluated).trans ((nbe.Engine.fresh.terms_kept _ _ _ _ made).2)
  unwind call
  all_goals first
    | (cases Result.ok_injective call; exact kept)
    | (cases Result.ok_injective call
       refine Eq.trans ?_ kept
       have failed := nbe.diagnostic.Engine.binder_failure.terms_kept _ _ _
         ‹nbe.diagnostic.Engine.binder_failure _ _ = ok _›
       simp only [KeepsTerms.keeps, true_and] at failed
       exact failed)

end Layered.Check

/- Read the flattened evaluator bodies from the same fixpoint metadata as
the induction principle, keeping each recursive call opaque. Each step unwinds
a whole component body, beyond the default heartbeat budget. -/
-- the generated names extend the extracted closures' names, which repeat `closure`
set_option linter.dupNamespace false in
run_cmd do
  let components ← liftTermElabM do return ← evaluatorComponents
  for component in components do
    let getter := mkIdent component
    unless (← getEnv).contains (component ++ `body) do
      elabCommand (← `(command| core_component_body $getter))
    elabCommand (← `(command| core_frame_type $getter))
    let body := mkIdent (component ++ `body)
    let eqBody := mkIdent (component ++ `eq_body)
    let frame := mkIdent (component ++ `terms_frame)
    let step := mkIdent (component ++ `terms_step)
    elabWithHeartbeats 15000000 (← `(command|
      theorem $step:ident {fs : Proof.Core.Functions} (frames : CoreTermFrames fs) :
          $frame (Proof.Core.body fs) := by
        unfold $frame
        intros
        name_last call
        rw [$eqBody:term] at call
        core_opaque dsimp only [$body:term] at call
        core_frame_close call from frames))

elab "assemble_term_frames " frames:ident : tactic => do
  let names ← evaluatorComponents
  let steps ← names.mapM fun component =>
    `(term| $(mkIdent (component ++ `terms_step)) $frames:ident)
  let some last := steps.back? | throwError "empty evaluator block"
  let proof ← (steps.pop.toList.reverse).foldlM
    (fun rest step => `(term| And.intro $step $rest)) last
  evalTactic (← `(tactic| exact $proof))

namespace Layered.Check

-- The induction hypothesis and conclusion are both the full component tuple.
set_option maxHeartbeats 8000000 in
-- the induction carries the full component tuple through every component's step
private theorem evaluator_keeps_terms : CoreTermFrames Proof.Core.functions := by
  apply Proof.Core.induct CoreTermFrames CoreTermFrames.admissible
  intro fs frames
  unfold CoreTermFrames
  assemble_term_frames frames

open Lean Elab Tactic Meta in
elab "terms_from_core " call:ident : tactic => withMainContext do
  let h ← getLocalDeclFromUserName call.getId
  let some (_, lhs, rhs) := h.type.eq? | throwError "expected evaluator equation"
  let n := lhs.getAppFn.constName?.getD .anonymous
  let names ← evaluatorComponents
  let some i := names.idxOf? n | throwError "expected evaluator call"
  let proof := mkApp2 (mkAppN (frameProjection i names.size (mkConst ``evaluator_keeps_terms))
    (lhs.getAppArgs.extract 1 lhs.getAppNumArgs)) rhs.appArg! h.toExpr
  let result := mkProj ``And 1 proof
  let goal ← getMainGoal
  goal.assign result
  replaceMainGoal []

theorem engine_infer_terms_frame {input output : nbe.Engine} {checked : Bool}
    {envId : nbe.EnvId} {term : U32} {result : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.infer input checked envId term = ok (result, output)) : output.t = input.t := by
  rw [← Proof.Core.infer.eq_functions] at call
  terms_from_core call

theorem engine_whnf_terms_frame {input output : nbe.Engine} {value : nbe.V}
    {result : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.whnf input value = ok (result, output)) : output.t = input.t := by
  rw [← Proof.Core.whnf.eq_functions] at call
  terms_from_core call

end Layered.Check

#print axioms Layered.Check.engine_infer_terms_frame
#print axioms Layered.Check.engine_whnf_terms_frame
