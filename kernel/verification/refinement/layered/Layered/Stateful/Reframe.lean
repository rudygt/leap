import Lean

/-!
# `reframe`: transferring a predicate across a structure update

`reframe h using [l₁, …] with [f₁, …]` closes `G s'` from `h : G s` when `s'` agrees with `s` on
every field `G` reads, e.g. `s' = { s with large_checking_release := false }` for a
`parse.Input` `s`. It goes under
binders (transferring a premise backwards when needed), through `∃`, `∨`, `if`, and `match`
(eliminating with the matcher's splitter and rewriting with its equations), rebuilds
structure-typed goals field by field from projections of `h`, and closes the remaining leaves by
reducible defeq, by a transfer lemma `lᵢ` whose premises are discharged from `h` and the facts
`fᵢ`, by re-applying the constructor `h` was built with, or by contradiction.
-/

set_option autoImplicit false

namespace Layered.Stateful

open Lean Meta Elab Tactic in
/-- Closes `goal` by applying one of `lemmas` and discharging every premise by defeq with `h`
(first) or with one of `facts`. -/
def reframeLeaf (h : Expr) (lemmas facts : Array Expr) (rec : Expr → MVarId → MetaM Unit)
    (goal : MVarId) : MetaM Bool := do
  let gHead := (← whnfR (← goal.getType)).getAppFn
  for l in lemmas do
    let lHead ← forallTelescopeReducing (← inferType l) fun _ c => return c.getAppFn
    unless gHead.isConst && lHead.isConst && gHead.constName! == lHead.constName! do continue
    let saved ← saveState
    try
      let gs ← goal.apply l
      let hty ← inferType h
      let mut rest := #[]
      let mut usedH := false
      for g in gs do
        if !usedH && (← isDefEq (← g.getType) hty) then
          g.assign h; usedH := true
        else rest := rest.push g
      unless usedH do throwError "reframe: lemma does not consume the hypothesis"
      for g in rest do
        unless ← g.isAssigned do
          let mut done := false
          for f in facts do
            unless done do
              if ← isDefEq (← g.getType) (← inferType f) then
                g.assign f; done := true
          unless done do
            let (xs, g') ← g.intros
            if xs.isEmpty then throwError "reframe: unresolved premise"
            g'.withContext do rec (mkFVar xs.back!) g'
      return true
    catch _ =>
      saved.restore
  return false

open Lean Meta Elab Tactic in
/-- Closes an inductive-predicate `goal` by casing on `h` and re-applying the same constructor,
closing every constructor premise by defeq with a case field. -/
def reframeCtor (h : Expr) (goal : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let tgt ← whnf (← goal.getType)
    let some n := tgt.getAppFn.constName? | throwError "reframe: no head"
    if n == ``Eq || n == ``HEq then throwError "reframe: equations are not cased on"
    let some (.inductInfo info) := (← getEnv).find? n | throwError "reframe: not inductive"
    let g ← goal.assert `hre (← inferType h) h
    let (fv, g) ← g.intro1
    let subs ← g.cases fv
    for sub in subs do
      let mut closed := false
      for c in info.ctors do
        unless closed do
          let s2 ← saveState
          try
            let gs ← sub.mvarId.apply (mkConst c tgt.getAppFn.constLevels!)
            for g in gs do
              unless ← g.isAssigned do g.assumption
            closed := true
          catch _ => s2.restore
      unless closed do throwError "reframe: no constructor fits"
    return true
  catch _ =>
    saved.restore
    return false

open Lean Meta Elab Tactic in
/-- Unfolds `e` one definition at a time (with `whnfCore` in between) until `p` holds. -/
partial def reframeUnfoldUntil (e : Expr) (p : Expr → MetaM Bool) (fuel : Nat := 64) : MetaM Expr := do
  let e ← whnfCore e
  if fuel = 0 || (← p e) then return e
  match ← unfoldDefinition? e with
  | some e' => reframeUnfoldUntil e' p (fuel - 1)
  | none => return e

open Lean Meta Elab Tactic in
/-- Closes `goal` from `h` as described in the module docstring. -/
partial def reframeCore (lemmas facts : Array Expr) (h : Expr) (goal : MVarId) : MetaM Unit :=
  goal.withContext do
  let tgt ← goal.getType
  let hty ← inferType h
  if ← withReducible (isDefEq tgt hty) then
    goal.assign h; return
  for f in facts do
    if ← withReducible (isDefEq tgt (← inferType f)) then
      goal.assign f; return
  if tgt.getAppFn.isConst && tgt.getAppFn == hty.getAppFn &&
      tgt.getAppNumArgs == hty.getAppNumArgs then
    let saved ← saveState
    if ← (tgt.getAppArgs.zip hty.getAppArgs).allM fun (a, b) => isDefEq a b then
      goal.assign h; return
    saved.restore
  if ← reframeLeaf h lemmas facts (reframeCore lemmas facts) goal then return
  let tgt ← whnfCore tgt
  let goal ← goal.replaceTargetDefEq tgt
  if tgt.isForall then
    let (x, g') ← goal.intro1
    g'.withContext do
      let hty ← reframeUnfoldUntil (← inferType h) fun e => return e.isForall
      let .forallE _ dom _ _ := hty | throwError "reframe: hypothesis is not a function: {hty}"
      let xty ← inferType (mkFVar x)
      if ← isDefEq dom xty then
        reframeCore lemmas facts (mkApp h (mkFVar x)) g'
      else
        let y ← mkFreshExprSyntheticOpaqueMVar dom
        reframeCore lemmas facts (mkFVar x) y.mvarId!
        reframeCore lemmas facts (mkApp h y) g'
    return
  if tgt.isAppOfArity ``ite 5 || tgt.isAppOfArity ``dite 5 then
    let isD := tgt.isAppOfArity ``dite 5
    let hty' ← reframeUnfoldUntil hty fun e => return e.isAppOfArity (if isD then ``dite else ``ite) 5
    let ga := tgt.getAppArgs
    let ha := hty'.getAppArgs
    if ha.size != 5 then throwError "reframe: hypothesis is not an if"
    let c := ga[1]!
    let gs ← goal.byCases c
    for (sub, pos) in [(gs.1, true), (gs.2, false)] do
      sub.mvarId.withContext do
        let hc := mkFVar sub.fvarId
        let thm := if isD then (if pos then ``dif_pos else ``dif_neg) else (if pos then ``if_pos else ``if_neg)
        let eqG ← mkAppOptM thm #[ga[1]!, ga[2]!, hc, ga[0]!, ga[3]!, ga[4]!]
        let eqH ← mkAppOptM thm #[ha[1]!, ha[2]!, hc, ha[0]!, ha[3]!, ha[4]!]
        let (_, rhsG) := (← inferType eqG).eq?.get!.2
        let body ← mkFreshExprSyntheticOpaqueMVar rhsG.headBeta
        sub.mvarId.assign (← mkEqMPR eqG body)
        reframeCore lemmas facts (← mkEqMP eqH (← mkExpectedTypeHint h hty')) body.mvarId!
    return
  if let some mg ← matchMatcherApp? tgt then
    -- eliminate with the splitter, motive `fun ds => match_h ds → match_g ds`, then rewrite each
    -- alternative with the match equations
    let hty' ← reframeUnfoldUntil hty fun e => return (← matchMatcherApp? e).isSome
    let some mh ← matchMatcherApp? hty' | throwError "reframe: hypothesis is not a match"
    unless mh.matcherName == mg.matcherName do throwError "reframe: different matchers"
    let some info ← getMatcherInfo? mg.matcherName | throwError "reframe: no matcher info"
    let some uPos := info.uElimPos? | throwError "reframe: matcher eliminates only into Prop"
    let eqns ← Match.getEquationsFor mg.matcherName
    let motiveTy ← inferType mg.motive
    let mkM (m : MatcherApp) (ds : Array Expr) := mkAppN (mkConst m.matcherName m.matcherLevels.toList)
      (m.params ++ #[m.motive] ++ ds ++ m.alts)
    let motiveQ ← forallTelescope motiveTy fun ds _ => do
      mkLambdaFVars ds (← mkArrow (mkM mh ds) (mkM mg ds))
    let lvls := mg.matcherLevels.set! uPos Level.zero
    let f := mkAppN (mkConst eqns.splitterName lvls.toList) (mg.params ++ #[motiveQ] ++ mg.discrs)
    let (alts, _, _) ← forallMetaTelescopeReducing (← inferType f) (some mg.alts.size)
    let e := mkApp (mkAppN f alts) (← mkExpectedTypeHint h hty')
    unless ← isDefEq (← inferType e) tgt do throwError "reframe: matcher motive mismatch"
    goal.assign e
    for a in alts, k in [0:alts.size] do
      let (ys, ag) ← a.mvarId!.introN eqns.splitterMatchInfo.altNumParams[k]!
      ag.withContext do
        let ag ← ag.replaceTargetDefEq (← whnfCore (← ag.getType))
        let (hx, ag) ← ag.intro1
        ag.withContext do
          let hxTy ← inferType (mkFVar hx)
          let gTy ← ag.getType
          -- instantiate the k-th match equation against a match term, closing overlap premises from `ys`
          let inst (lhs : Expr) : MetaM Expr := do
            let thm ← mkConstWithFreshMVarLevels eqns.eqnNames[k]!
            let (args, _, ty) ← forallMetaTelescopeReducing (← inferType thm)
            let some (_, l, _) := ty.eq? | throwError "reframe: equation is not an Eq"
            let lhs := (← instantiateMVars lhs).headBeta
            unless l.getAppNumArgs == lhs.getAppNumArgs &&
                (← (l.getAppArgs.zip lhs.getAppArgs).allM fun (x, y) => isDefEq x y) do
              throwError "reframe: equation does not match {l}"
            for arg in args do
              unless ← arg.mvarId!.isAssigned do
                let mut done := false
                for y in ys do
                  unless done do
                    if ← isDefEq (← inferType arg) (← inferType (mkFVar y)) then
                      arg.mvarId!.assign (mkFVar y); done := true
                unless done do throwError "reframe: unresolved equation premise"
            instantiateMVars (mkAppN thm args)
          let eqH ← inst hxTy
          let eqG ← inst gTy
          let some (_, _, rhsG) := (← inferType eqG).eq? | throwError "reframe: bad equation"
          let body ← mkFreshExprSyntheticOpaqueMVar rhsG.headBeta
          ag.assign (← mkEqMPR eqG body)
          reframeCore lemmas facts (← mkEqMP eqH (mkFVar hx)) body.mvarId!
    return
  if tgt.isAppOfArity ``Exists 2 then
    let g ← goal.assert `hre hty h
    let (fv, g) ← g.intro1
    let subs ← g.cases fv
    for sub in subs do
      sub.mvarId.withContext do
        let w := sub.fields[0]!
        let hw := sub.fields[1]!
        let t ← whnfCore (← sub.mvarId.getType)
        let α := t.appFn!.appArg!
        let p := t.appArg!
        let body ← mkFreshExprSyntheticOpaqueMVar (mkApp p w).headBeta
        sub.mvarId.assign (mkAppN (mkConst ``Exists.intro t.getAppFn.constLevels!) #[α, p, w, body])
        reframeCore lemmas facts hw body.mvarId!
    return
  if tgt.isAppOfArity ``Or 2 then
    let g ← goal.assert `hre hty h
    let (fv, g) ← g.intro1
    let subs ← g.cases fv
    for sub in subs, ctor in [``Or.inl, ``Or.inr] do
      sub.mvarId.withContext do
        let hw := sub.fields[0]!
        let t ← whnfCore (← sub.mvarId.getType)
        let a := t.appFn!.appArg!
        let b := t.appArg!
        let body ← mkFreshExprSyntheticOpaqueMVar (if ctor == ``Or.inl then a else b)
        sub.mvarId.assign (mkAppN (mkConst ctor) #[a, b, body])
        reframeCore lemmas facts hw body.mvarId!
    return
  if let some n := tgt.getAppFn.constName? then
    if let some info := getStructureInfo? (← getEnv) n then
      let gs ← goal.constructor { newGoals := .all }
      let fields := info.fieldNames
      if gs.length != fields.size then throwError "reframe: field count mismatch at {n}"
      for (g, f) in gs.zip fields.toList do
        reframeCore lemmas facts (← mkProjection h f) g
      return
  if let some tgt' ← unfoldDefinition? tgt then
    reframeCore lemmas facts h (← goal.replaceTargetDefEq tgt')
    return
  let hty ← whnfR hty
  if ← withReducible (isDefEq tgt hty) then
    goal.assign h; return
  if ← reframeCtor h goal then return
  let saved ← saveState
  try
    let g ← goal.assert `hre hty h
    let (_, g) ← g.intro1
    g.contradiction
    return
  catch _ => saved.restore
  throwError "reframe: cannot transfer {tgt} from {hty}"

open Lean Elab Tactic in
/-- `reframe h using [l₁, …] with [f₁, …]`: see `reframeCore`. -/
elab "reframe " h:term " using " "[" ls:term,* "]" " with " "[" fs:term,* "]" : tactic => withMainContext do
  let h ← elabTerm h none
  let ls ← ls.getElems.mapM fun l => elabTerm l none
  let fs ← fs.getElems.mapM fun f => elabTerm f none
  liftMetaTactic fun g => do reframeCore ls fs h g; return []

end Layered.Stateful
