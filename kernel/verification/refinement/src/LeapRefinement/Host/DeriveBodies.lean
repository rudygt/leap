module

public import LeapRefinement.Host.BodyComposition
public meta import Lean

/-!
# Deriving the body of every site-reaching function instance

`derive_host_bodies I [refused] f₁ … fₙ` declares, for each monomorphic source function `fᵢ` and every instance it
reaches, a core `Leap.Host.I.Body.fᵢ : ∀ args, Body α` of the host instance `I` (`Generated`, the fine host, or
`Pure`) that names no source function. A generic function
applied to its type and dictionary arguments (the binders that are types, or whose names end in `Inst`) gets one core
per instance, `Body.g.i<hash>.<module>`, which later commands of the same host instance reuse.
`derive_host_recovers I [refused] f₁ … fₙ`, in a
module of its own, declares `Body.fᵢ.recovers : ∀ args, Recovers sourceCall (fᵢ args) ((Body.fᵢ args).eval …)` for
the same cores. A mutual block also gets its argument and result families `In`, `Out` and its members' family as cores,
each member's local body `Body.fⱼ.member`, and, beside the recoveries, its `target` family.

Both commands derive a `BodyImplementation` of the instance from its unfolded source: binds, tuple continuations,
`let`s, matches and conditionals keep their shape, and a subterm that reaches no host site and no listed refused
symbol is lifted. A conditional is `BodyImplementation.dite`, and a match the `casesOn` of its first discriminant,
so that the derivation's body is a term of `Body` operations alone. The core is that term; the recovery is the
derivation's, whose body is the core by definition. A call is implemented by, in order:
* a rule, a definition in `Leap.Host.I.Rule` whose type is `∀ args, BodyImplementation sourceCall (callee args)`. Its
  leading binders of finite enumeration types (the site kinds) range over every value. Exactly one instantiation must
  apply, or exactly one named for the function being derived, or exactly one whose binders are named as the call's
  arguments;
* the projection of a concrete dictionary, reduced to the method it names;
* the core of the callee's instance. A single `partial_fixpoint` callee is compiled by `BodyImplementation.fix`, a
  mutual block by `BodyImplementation.mutual`: a member's local body unfolds its equation, and its recursive calls are
  `MBodyImpl.call`.

A site-reaching subterm in an argument, a match discriminant or a condition, and a rule with no or several applying
instantiations are errors.
-/

public meta section

open Lean Meta Elab Tactic Command

namespace Leap.Host.DeriveBodies

/-- The namespace of a host instance's cores. -/
def bodyNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Body
/-- The namespace of a host instance's rules. -/
def ruleNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Rule

/-- The core of each instance, by host instance and instance. A core module cannot name its instances' source
functions, so the map is kept beside the constants. -/
initialize coreExt : SimplePersistentEnvExtension ((Name × Expr) × Name) (Std.HashMap (Name × Expr) Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, n) => m.insert k n
    addImportedFn := fun arrs => arrs.foldl (fun m a => a.foldl (fun m (k, n) => m.insert k n) m) {} }

structure Context where
  /-- The host instance whose cores are derived. -/
  inst : Name
  /-- The instance's site signature, `Leap.Host.I.signature`. -/
  sig : Expr
  /-- The instance's source call of each site, `Leap.Host.I.sourceCall`. -/
  call : Expr
  /-- Rule constants by the source function they implement. -/
  rules : NameMap (Array Name)
  /-- Constants whose value reaches a rule's source function or a listed refused symbol. -/
  reaching : NameSet
  /-- Whether the command declares recoveries rather than cores. -/
  recovers : Bool
  /-- The instances whose cores or recoveries are being derived. -/
  pending : IO.Ref (Std.HashSet Expr)
  /-- The source function whose body is being derived: a site rule named for it wins over the others. -/
  owner : IO.Ref Name

/-- The source function a `∀ args, BodyImplementation sourceCall (f …)` type implements. -/
def implementedHead (type : Expr) : MetaM (Option Name) :=
  forallTelescopeReducing type fun _ ty => do
    let ty ← whnfR ty
    unless ty.isAppOf ``Leap.Host.Occurrence.BodyImplementation do return none
    return ty.appArg!.getAppFn.constName?

def kernelName (n : Name) : Bool := n.getRoot == `Kernel

/-- A declaration of the kernel's external models, which `Kernel.FunsExternal` declares outside the `Kernel` namespace.
One defined over a refused std operation (`CancelToken::poll` over `AtomicBool::load`) reaches a site; a derivation
unfolds it in place, as a library function. -/
def externalModel (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => env.allImportedModuleNames[i.toNat]! == `Kernel.FunsExternal

def context (inst : Name) (refused : Array Name) (recovers : Bool) : MetaM Context := do
  let env ← getEnv
  let mut rules : NameMap (Array Name) := {}
  let mut uses : Std.HashMap Name (Array Name) := {}
  for (n, info) in env.constants.toList do
    if (ruleNs inst).isPrefixOf n && !n.isInternal then
      if let some head ← implementedHead info.type then
        rules := rules.insert head ((rules.getD head #[]).push n)
    if kernelName n || externalModel env n then
      if let some value := info.value? (allowOpaque := true) then
        for c in value.getUsedConstants do
          uses := uses.insert c ((uses.getD c #[]).push n)
  let mut reaching : NameSet := {}
  -- A rule for `ok (back v)` names a local function the host handed out, not a source function: it marks nothing.
  let heads := rules.toList.map (·.1) |>.filter (· != ``Aeneas.Std.Result.ok)
  let mut stack : Array Name := heads.toArray ++ refused
  while h : stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if reaching.contains n then continue
    reaching := reaching.insert n
    stack := stack ++ uses.getD n #[]
  return { inst, sig := mkConst (`Leap.Host ++ inst ++ `signature), call := mkConst (`Leap.Host ++ inst ++ `sourceCall),
           rules, reaching, recovers, pending := ← IO.mkRef {}, owner := ← IO.mkRef .anonymous }

/-- `f` is a `partial_fixpoint`: its value, or the auxiliary definition it is packed into (its own, or its mutual
block's, named after another member), is a `Lean.Order.fix`. -/
def isFixpoint (f : Name) : MetaM Bool := do
  let .defnInfo d ← getConstInfo f | return false
  let fix (e : Expr) := (e.find? (·.isConstOf ``Lean.Order.fix)).isSome
  if fix d.value then return true
  for c in d.value.getUsedConstants do
    if c != f && d.all.any (·.isPrefixOf c) then
      if let some v := (← getConstInfo c).value? then
        if fix v then return true
  return false

def marked (cx : Context) (e : Expr) : Bool :=
  (e.find? fun s => s.isConst && cx.reaching.contains s.constName!).isSome

/-- Whether `e` applies the back function an `OnceLock::get_mut` reply hands out: the second component of a local
pair whose second type is a function into `OnceLock`, as `r.2 v` or `Prod.snd r v`. -/
def appliesBackFn (e : Expr) : MetaM Bool := do
  let some (f, r) := (match e.getAppFn with
    | .proj ``Prod 1 r => if e.isApp then some (e.getAppFn, r) else none
    | .const ``Prod.snd _ =>
      if e.getAppNumArgs ≥ 4 then some (mkAppN e.getAppFn (e.getAppArgs.extract 0 3), e.getArg! 2) else none
    | _ => none) | return false
  unless r.isFVar && !f.hasLooseBVars do return false
  let .forallE _ _ out _ ← whnf (← inferType f) | return false
  return out.getAppFn.isConstOf ``std.sync.once_lock.OnceLock

/-- Whether `e` applies such a back function anywhere: its write-back is a site. -/
def appliesGetMutBack (e : Expr) : MetaM Bool := do
  let found ← IO.mkRef false
  forEachExpr e fun s => do
    if s.isApp then
      if ← appliesBackFn s then found.set true
  found.get

/-- Every value of a finite enumeration type, built from constructors whose arguments are finite enumerations. -/
partial def enumerate (type : Expr) : MetaM (Option (Array Expr)) := do
  let type ← whnf type
  let some n := type.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  unless info.numParams == 0 && info.numIndices == 0 && !info.isRec do return none
  let mut out := #[]
  for ctor in info.ctors do
    let some values ← forallTelescope (← inferType (.const ctor [])) fun xs _ => do
        let mut products : Array (Array Expr) := #[#[]]
        for x in xs do
          let some vs ← enumerate (← inferType x) | return none
          products := products.flatMap fun p => vs.map p.push
        return some (products.map (mkAppN (.const ctor [])))
      | return none
    out := out ++ values
  return some out

/-- The rule's instantiations at every value of its leading kind binders. -/
partial def instantiate (e : Expr) : MetaM (Array Expr) := do
  match ← whnfR (← inferType e) with
  | .forallE _ d _ _ =>
    match ← enumerate d with
    | some vs => vs.flatMapM fun v => instantiate (mkApp e v)
    | none => return #[e]
  | _ => return #[e]

def instantiations (rule : Name) : MetaM (Array Expr) := do
  instantiate (← mkConstWithFreshMVarLevels rule)

def implementationName (type : Expr) : Option Name := do
  let head ← type.getAppFn.constName?
  if head == ``Leap.Host.Occurrence.BodyImplementation || head == ``Leap.Host.Occurrence.MBodyImpl then some head
  else none

/-- Close `goal` with `term : BodyImplementation sourceCall original`, through `MBodyImpl.ofBody` in a local member. -/
def applyBody (goal : MVarId) (term : Expr) : MetaM Bool := do
  let s ← saveState
  try
    let ty ← whnfR (← goal.getType)
    let goal ← if ty.isAppOf ``Leap.Host.Occurrence.MBodyImpl then do
        let [g] ← goal.apply (← mkConstWithFreshMVarLevels ``Leap.Host.Occurrence.MBodyImpl.ofBody)
          | throwError "ofBody"
        pure g
      else pure goal
    let [] ← goal.apply term | throwError "incomplete"
    return true
  catch _ =>
    s.restore
    return false

/-- How a rule instantiation's remaining binders name the call's arguments: `none` when one names a local variable
other than the argument passed there, else how many name the argument passed. -/
def nameScore (inst : Expr) (args : Array Expr) : MetaM (Option Nat) := do
  let lctx ← getLCtx
  let localName (e : Expr) : Option Name := match e with
    | .fvar id => (lctx.find? id).map (·.userName.eraseMacroScopes)
    | _ => none
  forallTelescopeReducing (← inferType inst) fun xs _ => do
    if xs.size > args.size then return none
    let passed := args.extract (args.size - xs.size) args.size
    let binderLctx ← getLCtx
    let mut score := 0
    for x in xs, a in passed do
      let some binder := match x with
          | .fvar id => (binderLctx.find? id).map (·.userName.eraseMacroScopes)
          | _ => none
        | continue
      if localName a == some binder then
        score := score + 1
      else if lctx.any fun d => d.userName.eraseMacroScopes == binder then
        return none
    return some score

/-- A dictionary type: a structure whose fields are all functions or dictionaries. -/
partial def isDictionary (type : Expr) : MetaM Bool := do
  let type ← whnf type
  let some n := type.getAppFn.constName? | return false
  let some info := getStructureInfo? (← getEnv) n | return false
  let some ctor := (← getEnv).find? (n ++ `mk) | return false
  forallTelescope (← instantiateForall ctor.type type.getAppArgs) fun fields _ => do
    if fields.size != info.fieldNames.size then return false
    fields.allM fun x => do
      let t ← inferType x
      pure (← whnf t).isForall <||> isDictionary t

/-- The type and dictionary arguments that select a generic function's instance: a prefix of its binders, which are
types, or dictionaries (named `…Inst` in generated code; in a library function, dictionaries and functions). -/
def staticArity (f : Expr) : MetaM Nat := do
  let generated := f.getAppFn.constName?.any kernelName
  forallTelescope (← inferType f) fun xs _ => do
    let mut n := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let nm := d.userName.eraseMacroScopes.toString
      let isSort := (← whnf d.type).isSort
      let base := (nm.toList.reverse.dropWhile Char.isDigit).reverse.asString
      let dictionary ← if generated then pure (base.endsWith "Inst")
        else pure (← whnf d.type).isForall <||> isDictionary d.type
      if !(isSort || dictionary) then break
      n := n + 1
    return n

/-- A concrete dictionary's field, for a projection applied to one. -/
def reduceProjection (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? c | return none
  let args := e.getAppArgs
  if h : info.numParams < args.size then
    let s ← whnf args[info.numParams]
    if s.isAppOf info.ctorName then
      let field := s.getArg! ((← getConstInfoCtor info.ctorName).numParams + info.i)
      return some (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta
  return none

/-- `e` with every dictionary that reaches a site only as data specialized away: a concrete dictionary's projection
is reduced, and a function that reaches no site itself but is applied to such a dictionary is unfolded. Definitionally
`e`; site calls are kept. -/
def specialize (cx : Context) (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let some c := e.getAppFn.constName? | return .continue
    unless marked cx e do return .continue
    if cx.reaching.contains c then return .continue
    if let some field ← reduceProjection e then return .visit field
    if (← getConstInfo c).isDefinition && !(← isMatcher c) then
      if let some next ← unfoldDefinition? e then return .visit next.headBeta
    return .continue)

/-- The recursive calls a local member resolves: the instances of its group, and how to build a call to one. -/
structure Local where
  keys : Array Expr
  call : Nat → Array Expr → MetaM Expr

/-- Tuple types, projections and tuples of a function's arguments, nested to the right; `Unit` for none. -/
def tupleType (tys : Array Expr) : MetaM Expr := do
  if tys.isEmpty then return mkConst ``Unit
  tys.pop.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) tys.back!

def untuple (n : Nat) (p : Expr) : MetaM (Array Expr) := do
  if n == 0 then return #[]
  let mut out := #[]
  let mut cur := p
  for _ in [0:n - 1] do
    out := out.push (← mkAppM ``Prod.fst #[cur])
    cur ← mkAppM ``Prod.snd #[cur]
  return out.push cur

def tuple (vs : Array Expr) : MetaM Expr := do
  if vs.isEmpty then return mkConst ``Unit.unit
  vs.pop.foldrM (fun v acc => mkAppM ``Prod.mk #[v, acc]) vs.back!

/-- A function's tupled argument type `A`, its result type, and `F := fun p : A => f p.1 … pₙ`. -/
def tupled (key : Expr) : MetaM (Nat × Expr × Expr × Expr) := do
  forallTelescope (← inferType key) fun xs res => do
    let res ← whnfR res
    unless res.isApp do throwError "{key} does not return a Result"
    let out := res.appArg!
    let tys ← xs.mapM fun x => inferType x
    if tys.any (fun t => t.hasAnyFVar fun fv => xs.contains (.fvar fv)) || out.hasAnyFVar (fun fv => xs.contains (.fvar fv)) then
      throwError "dependent arguments of {key}"
    let A ← tupleType tys
    let F ← withLocalDeclD `p A fun p => do mkLambdaFVars #[p] (mkAppN key (← untuple xs.size p))
    return (xs.size, A, out, F)

/-- `∀ i : Fin m, motive i` from one case per index, by nested `Fin.cases`. -/
partial def finFamily (m : Nat) (motive : Expr) (cases : Array Expr) : MetaM Expr := do
  if m == 0 then
    return ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 0)) fun i => do
      mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[(mkApp motive i).headBeta, i])
  let pred := mkApp (mkConst ``Fin) (mkNatLit (m - 1))
  let succMotive ← withLocalDeclD `i pred fun i => do
    mkLambdaFVars #[i] (mkApp motive (← mkAppM ``Fin.succ #[i])).headBeta
  let rest ← finFamily (m - 1) succMotive (cases.extract 1 cases.size)
  mkAppOptM ``Fin.cases #[mkNatLit (m - 1), motive, cases[0]!, rest]

def finLit (n j : Nat) : MetaM Expr := do
  mkAppOptM ``Fin.mk #[mkNatLit n, mkNatLit j, ← mkDecideProof (← mkLt (mkNatLit j) (mkNatLit n))]

/-- Declare a noncomputable definition whose value importing modules see: a recovery reduces the core it states. -/
def declare (nm : Name) (type value : Expr) : MetaM Unit := do
  let value ← instantiateMVars value
  if value.hasMVar then throwError "{nm} has metavariables"
  withExporting (addDecl (.defnDecl (DefinitionVal.mk ⟨nm, [], type⟩ value .abbrev .safe [nm])))
  modifyEnv (addNoncomputable · nm)

/-- Declare a theorem. -/
def declareTheorem (nm : Name) (type value : Expr) : MetaM Unit := do
  let value ← instantiateMVars value
  if value.hasMVar then throwError "{nm} has metavariables"
  addDecl (.thmDecl (TheoremVal.mk ⟨nm, [], type⟩ value [nm]))

/-- Declare a derived body and its one-layer equation `nm.eq_body`: the definition at its arguments, with the bodies it
calls named rather than unfolded. -/
def declareBody (nm : Name) (type value : Expr) : MetaM Unit := do
  declare nm type value
  let value ← instantiateMVars value
  let (eq, proof) ← forallTelescope type fun xs _ => do
    let lhs := mkAppN (mkConst nm) xs
    pure (← mkForallFVars xs (← mkEq lhs (value.beta xs)), ← mkLambdaFVars xs (← mkEqRefl lhs))
  declareTheorem (nm ++ `eq_body) eq proof

/-! ### Bodies of derivations -/

section bodies
open Leap.Host.Occurrence

/-- `fun x => body (t x)`, eta-expanding `t`. -/
def mapFun (t : Expr) (body : Expr → MetaM Expr) : MetaM Expr := do
  match t.headBeta with
  | .lam n d b bi => withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← body (b.instantiate1 x))
  | t =>
    let .forallE n d _ bi ← whnf (← inferType t) | throwError "not a function: {t}"
    withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← body (mkApp t x))

mutual

/-- The body of a derivation of a `BodyImplementation`: the term of `Body` operations its `body` field reduces to. -/
partial def bodyOf (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if let .letE _ _ v b _ := e then return ← bodyOf (b.instantiate1 v)
  let args := e.getAppArgs
  let some c := e.getAppFn.constName? | throwError "no body for {e}"
  -- A derivation's arguments open with the signature and the source call (`[σ, call, …]`); a body's with the
  -- signature alone.
  if c == ``BodyImplementation.lift then return mkAppN (mkConst ``Body.lift) #[args[0]!, args[2]!, args[3]!]
  if c == ``BodyImplementation.read then return mkAppN (mkConst ``Body.read) #[args[0]!, args[2]!, args[3]!]
  if c == ``BodyImplementation.bind then
    return mkAppN (mkConst ``Body.bind) #[args[0]!, args[2]!, args[3]!, ← bodyOf args[6]!, ← mapFun args[7]! bodyOf]
  if c == ``BodyImplementation.of_eq then return ← bodyOf args[6]!
  if c == ``BodyImplementation.dite then
    let α := mkAppN (mkConst ``Body) #[args[0]!, args[2]!]
    return mkAppN (mkConst ``dite [← getLevel α])
      #[α, args[4]!, args[5]!, ← mapFun args[6]! bodyOf, ← mapFun args[7]! bodyOf]
  if c == ``BodyImplementation.mk then return (← unproject args[4]!).headBeta
  if c == ``BodyImplementation.fix then
    let unit := mkConst ``Unit
    let members ← withLocalDeclD `i unit fun i => do mkLambdaFVars #[i] (← mapFun args[5]! bodyOfM)
    return mkAppN (mkConst ``Body.mutual)
      #[args[0]!, unit, mkLambda `_ .default unit args[2]!, mkLambda `_ .default unit args[3]!, members,
        mkConst ``Unit.unit, args[6]!]
  if c == ``BodyImplementation.mutual then
    let members ← mapFun args[6]! fun i => do mapFun (mkApp args[6]! i) bodyOfM
    return mkAppN (mkConst ``Body.mutual) #[args[0]!, args[2]!, args[3]!, args[4]!, members, args[7]!, args[8]!]
  let some next ← unfoldDefinition? e | throwError "no body for {e}"
  bodyOf next

/-- The body of a derivation of a local member `MBodyImpl`. -/
partial def bodyOfM (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if let .letE _ _ v b _ := e then return ← bodyOfM (b.instantiate1 v)
  let args := e.getAppArgs
  let some c := e.getAppFn.constName? | throwError "no local body for {e}"
  -- A member derivation's arguments open with `[σ, call, I, In, Out, target, …]`, a local body's with
  -- `[σ, I, In, Out, …]`; the structure's own parameters are `[σ, I, In, Out, call, target, α, original]`.
  -- Only an `MBodyImpl` combinator has the group's arguments; any other head is unfolded below.
  let group (_ : Unit) := #[args[0]!, args[2]!, args[3]!, args[4]!]
  if c == ``MBodyImpl.lift then return mkAppN (mkConst ``MBody.lift) (group () ++ #[args[6]!, args[7]!])
  if c == ``MBodyImpl.read then return mkAppN (mkConst ``MBody.read) (group () ++ #[args[6]!, args[7]!])
  if c == ``MBodyImpl.call then return mkAppN (mkConst ``MBody.call) (group () ++ #[args[6]!, args[7]!])
  if c == ``MBodyImpl.bind then
    return mkAppN (mkConst ``MBody.bind)
      (group () ++ #[args[6]!, args[7]!, ← bodyOfM args[10]!, ← mapFun args[11]! bodyOfM])
  if c == ``MBodyImpl.ofBody then return mkAppN (mkConst ``MBody.ofBody) (group () ++ #[args[6]!, ← bodyOf args[8]!])
  if c == ``MBodyImpl.of_eq then return ← bodyOfM args[10]!
  if c == ``MBodyImpl.dite then
    let α := mkAppN (mkConst ``MBody) (group () ++ #[args[6]!])
    return mkAppN (mkConst ``dite [← getLevel α])
      #[α, args[8]!, args[9]!, ← mapFun args[10]! bodyOfM, ← mapFun args[11]! bodyOfM]
  if c == ``MBodyImpl.mk then return (← unproject args[8]!).headBeta
  let some next ← unfoldDefinition? e | throwError "no local body for {e}"
  bodyOfM next

/-- A `Body` term in which the `body` field of each derivation it names is replaced by that derivation's body. -/
partial def unproject (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let args := e.getAppArgs
    if e.isAppOfArity ``BodyImplementation.body 5 then return .done (← bodyOf args[4]!)
    if e.isAppOfArity ``MBodyImpl.body 9 then return .done (← bodyOfM args[8]!)
    return .continue)

end

/-- `fun x₁ … xₙ => k (e x₁ … xₙ)`. -/
partial def underFields (e : Expr) (n : Nat) (k : Expr → MetaM Expr) : MetaM Expr :=
  if n == 0 then k e else mapFun e fun x => underFields x (n - 1) k

/-- The type of an instance's core: `∀ args, Body α`. -/
def coreType (sig key : Expr) : MetaM Expr := do
  forallTelescope (← inferType key) fun xs res => do
    let res ← whnfR res
    mkForallFVars xs (mkAppN (mkConst ``Body) #[sig, res.appArg!])

/-- The type of an instance's recovery: `∀ args, Recovers sourceCall (f args) ((core args).eval …)`. -/
def recoversType (sig call key core : Expr) : MetaM Expr := do
  forallTelescope (← inferType key) fun xs _ => do
    let b := mkAppN core xs
    let run ← mkAppM ``Body.eval #[b, ← mkAppM ``Body.entry #[b]]
    mkForallFVars xs (← mkAppOptM ``Leap.Host.Recovers #[sig, none, call, mkAppN key xs, run])

/-- An instance's implementation from its core and its recovery; while cores are derived, the recovery is not
needed and is left as a placeholder that is never declared. -/
def instanceImpl (key core : Name) (cx : Context) (keyE : Expr) : MetaM Expr := do
  let _ := key
  forallTelescope (← inferType keyE) fun xs _ => do
    let b := mkAppN (mkConst core) xs
    let proof ← if cx.recovers then pure (mkAppN (mkConst (core ++ `recovers)) xs) else do
      let ty ← instantiateForall (← recoversType cx.sig cx.call keyE (mkConst core)) xs
      mkSorry ty false
    mkLambdaFVars xs (← mkAppM ``BodyImplementation.mk #[b, proof])

end bodies

/-- Whether the match `body` reduces once its discriminant `d` is any constructor of its type. -/
def splitsByConstructor (body d : Expr) : MetaM Bool := do
  let .const ind us := (← whnf (← inferType d)).getAppFn | return false
  let .inductInfo info ← getConstInfo ind | return false
  let params := (← whnf (← inferType d)).getAppArgs
  let srcFun := mkLambda `x .default (← inferType d) (← kabstract body d)
  info.ctors.allM fun ctor => do
    forallTelescope (← instantiateForall (← inferType (mkConst ctor us)) (params.extract 0 info.numParams)) fun fields _ => do
      let value := mkAppN (mkConst ctor us) (params.extract 0 info.numParams ++ fields)
      return (← reduceRecMatcher? (mkApp srcFun value).headBeta).isSome

mutual

partial def derive (cx : Context) (loc : Option Local) (goal : MVarId) : TacticM Unit := do
  try deriveStep cx loc goal
  catch e =>
    let msg ← e.toMessageData.toString
    if msg.startsWith "unknown free variable" then
      throwError "{msg} while deriving {← goal.withContext do ppGoal goal}"
    throw e

partial def deriveStep (cx : Context) (loc : Option Local) (goal : MVarId) : TacticM Unit :=
  goal.withContext do
    let ty ← whnf (← instantiateMVars (← goal.getType))
    if ty.isForall then
      let (_, sub) ← goal.intro1P
      return ← derive cx loc sub
    let some impl := implementationName ty | throwError "expected a host implementation, got {ty}"
    let body := ty.appArg!.headBeta
    if body != ty.appArg! then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! body))
    let lift := do
      let [] ← goal.apply (← mkConstWithFreshMVarLevels (impl ++ `lift)) | throwError "failed to lift {body}"
    let writesBack ← appliesGetMutBack body
    let isMarked := marked cx body || writesBack ||
      (loc.any fun l => l.keys.any fun k => (body.find? (·.isConstOf k.getAppFn.constName!)).isSome)
    if !isMarked then return ← lift
    -- A pure subterm naming a dictionary that reaches a site only as data is lifted once specialized.
    if loc.isNone || !(loc.any fun l => l.keys.any fun k => (body.find? (·.isConstOf k.getAppFn.constName!)).isSome) then
      let special ← specialize cx body
      if !marked cx special && !writesBack then
        let g ← goal.change (mkApp ty.appFn! special)
        let [] ← g.apply (← mkConstWithFreshMVarLevels (impl ++ `lift)) | throwError "failed to lift {special}"
        return
    let head := body.getAppFn
    let args := body.getAppArgs
    if let .const c us := head then
      -- The local member's recursive call.
      if let some l := loc then
        if let some j := l.keys.findIdx? (·.getAppFn.constName! == c) then
          let key := l.keys[j]!
          let n := key.getAppNumArgs
          unless (← isDefEq (mkAppN head (args.extract 0 n)) key) do throwError "recursive call at another instance: {body}"
          let call ← l.call j (args.extract n args.size)
          unless (← isDefEq (← inferType call) ty) do throwError "recursive call type: {body}"
          goal.assign call
          return
      -- Rules.
      if let some rules := cx.rules.get? c then
        let mut applying := #[]
        for r in rules do
          for inst in ← instantiations r do
            let s ← saveState
            if (← applyBody goal inst) then applying := applying.push (r, inst)
            s.restore
        -- Sites of one source function at several callers carry the caller's name.
        if applying.size > 1 then
          let owner := (← cx.owner.get).replacePrefix `Kernel .anonymous |>.toString.replace "." "_"
          let named := applying.filter fun (r, _) => r.getString!.endsWith owner
          if named.size == 1 then applying := named
        -- Sites of one source function within one caller take the arguments their binders name.
        if applying.size > 1 then
          let scored ← applying.filterMapM fun (r, inst) => do
            try return (← nameScore inst args).map ((r, inst), ·)
            catch e => throwError "naming {r}: {e.toMessageData}"
          let best := scored.foldl (fun m (_, n) => max m n) 0
          let named := scored.filter (·.2 == best) |>.map (·.1)
          if named.size == 1 then applying := named
        match applying with
        | #[(_, inst)] => let _ ← applyBody goal inst; return
        | #[] => throwError "no rule for {c} applies to {body} : {← inferType body}, with arguments {← args.mapM fun a => inferType a}"
        | _ =>
          let names ← args.filterMapM fun a => if a.isFVar then some <$> a.fvarId!.getUserName else pure none
          throwError "{applying.size} rules for {c} apply to {body} (local arguments {names}): {applying.map (·.1)}"
      -- A cast whose motive ignores the index (a literal match's branch) is the cast value.
      if c == ``Eq.rec && args.size ≥ 6 then
        let constant ← lambdaTelescope args[2]! fun xs b => do
          let b ← Core.betaReduce (← instantiateMVars b)
          return xs.size == 2 && !xs.any fun x => b.containsFVar x.fvarId!
        if constant then
          let extra := args.extract 6 args.size
          let eq ← match extra with
            | #[] => mkAppM ``Leap.Host.Occurrence.eqRec_const #[args[3]!, args[5]!]
            | #[x] => mkAppM ``Leap.Host.Occurrence.eqRec_const_apply #[args[3]!, args[5]!, x]
            | _ => throwError "a cast applied to {extra.size} arguments: {body}"
          let sub ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! (mkAppN args[3]! extra).headBeta)
          goal.assign (← mkAppM (impl ++ `of_eq) #[eq, sub])
          return ← derive cx loc sub.mvarId!
      -- A concrete dictionary's method.
      if let some next ← reduceProjection body then
        return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
      -- A library function (`core.mem.take` and the like) reaching a site through its arguments is unfolded in place.
      let structural := [``Bind.bind, ``Aeneas.Std.bind, ``Aeneas.Std.uncurry, ``ite, ``dite]
      if !kernelName c && !structural.contains c && (← getConstInfo c).isDefinition && !(← isMatcher c) &&
          !(← isFixpoint c) then
        if let some next ← unfoldDefinition? body then
          return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
      -- The callee instance's core; a callee whose dictionary names this group's members is unfolded in place.
      if !structural.contains c && (← getConstInfo c).isDefinition && !(← isMatcher c) &&
          !isCasesOnRecursor (← getEnv) c then
        let n ← staticArity head
        if args.size < n then throwError "partial application {body}"
        let static := args.extract 0 n
        let dynamic := args.extract n args.size
        if dynamic.any (marked cx) then throwError "nested host instruction at {body}"
        let ofGroup := loc.any fun l => static.any fun a => l.keys.any fun k =>
          (a.find? (·.isConstOf k.getAppFn.constName!)).isSome
        if ofGroup then
          if ← isFixpoint c then throwError "recursive {c} at a dictionary of its caller's group: {body}"
          let some next ← unfoldDefinition? body | throwError "cannot unfold {c}"
          return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
        let key ← instantiateMVars (mkAppN head static)
        let core ← ensureCore cx c us static
        unless (← applyBody goal (← instanceImpl c core cx key)) do
          throwError "the core {core} does not implement {body}"
        return
    if head.isConstOf ``Bind.bind || head.isConstOf ``Aeneas.Std.bind then
      let subs ← goal.apply (← mkConstWithFreshMVarLevels (impl ++ `bind))
      for sub in subs do derive cx loc sub
      return
    if head.isConstOf ``Aeneas.Std.uncurry then
      let some next ← unfoldDefinition? body | throwError "failed to open tuple continuation"
      return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
    -- A local function the host handed out, applied in a `let` (the back function of `OnceLock::get_mut`), is the
    -- site a rule for `ok (back v)` names: the source is `ok (back v) >>= rest`.
    let backLet ← if body.isLet then
        pure (body.letValue!.getAppFn.isFVar || (← appliesBackFn body.letValue!)) else pure false
    if backLet then
      if let some rules := cx.rules.get? ``Aeneas.Std.Result.ok then
        let v := body.letValue!
        let okv ← mkAppM ``Aeneas.Std.Result.ok #[v]
        let readType ← if impl == ``Leap.Host.Occurrence.MBodyImpl then
            pure (mkAppN ty.getAppFn (ty.getAppArgs.extract 0 6 ++ #[← inferType v, okv]))
          else mkAppM ``Leap.Host.Occurrence.BodyImplementation #[cx.call, okv]
        let mut found := #[]
        for r in rules do
          for inst in ← instantiations r do
            let m ← mkFreshExprMVar readType
            let s ← saveState
            if (← applyBody m.mvarId! inst) then found := found.push (← instantiateMVars m)
            else s.restore
        if found.size == 1 then
          let k := Expr.lam body.letName! body.letType! body.letBody! .default
          let bound ← mkAppM ``Aeneas.Std.bind #[okv, k]
          let eq ← mkAppM ``Eq.symm #[← mkAppM ``Aeneas.Std.bind_ok #[v, k]]
          let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! bound)
          goal.assign (← mkAppM (impl ++ `of_eq) #[eq, m])
          let subs ← m.mvarId!.apply (← mkConstWithFreshMVarLevels (impl ++ `bind))
          let [first, rest] := subs | throwError "bind of {bound}"
          first.assign found[0]!
          return ← derive cx loc rest
        if found.size > 1 then throwError "{found.size} rules apply to {v}"
    if body.isLet then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! (body.letBody!.instantiate1 body.letValue!)))
    if let some m ← matchMatcherApp? body (alsoCasesOn := true) then
      if m.discrs.any (marked cx) then throwError "host instruction in match discriminant: {body}"
      -- A destructuring of a structure (a pair, or a record such as a pool task) reduces at its projections.
      if m.discrs.size == 1 && m.alts.size == 1 then
        let d := m.discrs[0]!
        let dty ← whnf (← inferType d)
        if let .const tn us := dty.getAppFn then
          if isStructure (← getEnv) tn then
            let ctor := getStructureCtor (← getEnv) tn
            let projs ← (getStructureFields (← getEnv) tn).mapM fun field => mkProjection d field
            let eta := mkAppN (mkConst ctor.name us) (dty.getAppArgs ++ projs)
            let margs := args.set! (m.numParams + 1) eta
            if let some next ← reduceRecMatcher? (mkAppN head margs) then
              return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
    if let some next ← reduceRecMatcher? body then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
    if let some m ← matchMatcherApp? body (alsoCasesOn := true) then
      if let some d := m.discrs[0]? then
        -- A match whose patterns are not the constructors of its first discriminant (numeric literals) does not
        -- reduce at a constructor: it is unfolded to the case tree it compiles to.
        if (← isMatcher head.constName!) && !(← splitsByConstructor body d) then
          let .const c us := head | throwError "a match without a matcher head: {body}"
          let next := (mkAppN (← instantiateValueLevelParams (← getConstInfo c) us) args).headBeta
          -- `isDefEq` does not unfold a matcher's definition; the kernel does, and checks this ascription.
          let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! next)
          goal.assign (← mkExpectedTypeHint m (← goal.getType))
          return ← derive cx loc m.mvarId!
        return ← deriveCases cx loc goal ty body d
    unless head.isConstOf ``ite || head.isConstOf ``dite do
      let detail ← match head with
        | .const c _ => pure m!" {c}, definition {(← getConstInfo c).isDefinition}, matcher {← isMatcher c}, {args.size} arguments{if c == ``Eq.rec then m!", motive {args[2]!}" else m!""}"
        | _ => pure m!""
      throwError "unsupported host call in {body} (head {head.ctorName}{detail})"
    if marked cx args[1]! then throwError "host instruction in branch condition: {body}"
    -- Each branch is the conditional's value under its hypothesis.
    let (α, c, inst, t, e) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
    let dep := head.isConstOf ``dite
    let mut subs := #[]
    let mut branches := #[]
    for (pos, hyp) in [(true, c), (false, mkNot c)] do
      let (branch, m) ← withLocalDeclD `h hyp fun h => do
        let value := if pos then (if dep then mkApp t h else t) else (if dep then mkApp e h else e)
        let eq ← mkAppOptM (if dep then (if pos then ``dif_pos else ``dif_neg) else (if pos then ``if_pos else ``if_neg))
          #[c, inst, h, α, t, e]
        let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! value.headBeta)
        return (← mkLambdaFVars #[h] (← mkAppM (impl ++ `of_eq) #[eq, m]), m.mvarId!)
      subs := subs.push m
      branches := branches.push branch
    let implicits := if impl == ``Leap.Host.Occurrence.MBodyImpl then 8 else 4
    goal.assign (← mkAppOptM (impl ++ `dite)
      ((Array.replicate implicits none) ++ #[some c, some inst, some branches[0]!, some branches[1]!]))
    for sub in subs do derive cx loc sub

/-- A match on `d`: the `casesOn` of `d`'s type, whose body is the `casesOn` of the cases' bodies and whose recovery
is the `casesOn` of theirs. -/
partial def deriveCases (cx : Context) (loc : Option Local) (goal : MVarId) (ty body d : Expr) : TacticM Unit := do
  let dType ← whnf (← inferType d)
  let .const ind us := dType.getAppFn | throwError "match on {d} : {dType}"
  let .inductInfo info ← getConstInfo ind | throwError "match on {d} : {dType}"
  unless info.numIndices == 0 do throwError "match on an indexed family {dType}"
  let params := dType.getAppArgs
  let implArgs := ty.getAppArgs
  let prefixArgs := implArgs.pop
  let impl := ty.getAppFn
  let mk := mkConst ((impl.constName! ++ `mk)) impl.constLevels!
  let bodyField := mkConst ((impl.constName! ++ `body)) impl.constLevels!
  let recoversField := mkConst ((impl.constName! ++ `recovers)) impl.constLevels!
  let srcFun := mkLambda `x .default dType (← kabstract body d)
  -- The cases, each derived at its constructor.
  let mut alts := #[]
  for ctor in info.ctors do
    let alt ← forallTelescope (← instantiateForall (← inferType (mkConst ctor us)) params) fun fields _ => do
      let value := mkAppN (mkConst ctor us) (params ++ fields)
      let sub ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! (mkApp srcFun value).headBeta)
      derive cx loc sub.mvarId!
      mkLambdaFVars fields (← instantiateMVars sub)
    alts := alts.push alt
  let bodyType := (← whnf (← inferType (mkAppN mk (prefixArgs.push body)))).bindingDomain!
  let casesOn := mkCasesOnName ind
  let elim (motive : Expr) (major : Expr) (minors : Array Expr) : MetaM Expr := do
    let level ← getLevel (← withLocalDeclD `x dType fun x => do pure (mkApp motive x).headBeta)
    let levels := if (← getConstInfo casesOn).levelParams.length > us.length then level :: us else us
    return mkAppN (mkConst casesOn levels) (params ++ #[motive, major] ++ minors)
  let arities ← info.ctors.toArray.mapM fun ctor => do
    forallTelescope (← instantiateForall (← inferType (mkConst ctor us)) params) fun fields _ => pure fields.size
  let field (proj : Expr) (alt : Expr) (arity : Nat) : MetaM Expr :=
    underFields alt arity fun a => do
      let aTy ← whnf (← inferType a)
      pure (mkAppN proj (prefixArgs ++ #[aTy.appArg!, a]))
  let bodyAlts ← (alts.zip arities).mapM fun (alt, arity) => field bodyField alt arity
  let bodyMotive := mkLambda `x .default dType bodyType
  let bodyFn ← withLocalDeclD `x dType fun x => do mkLambdaFVars #[x] (← elim bodyMotive x bodyAlts)
  let proofAlts ← (alts.zip arities).mapM fun (alt, arity) => field recoversField alt arity
  -- The cases' bodies are bound once: the recovery's motive names them through `B`, so a nested split's body is not
  -- copied into every enclosing motive.
  let value ← withLetDecl `B (← mkArrow dType bodyType) bodyFn fun B => do
    let proofMotive ← withLocalDeclD `x dType fun x => do
      let src := (mkApp srcFun x).headBeta
      mkLambdaFVars #[x] (← whnf (← inferType (mkAppN mk (prefixArgs ++ #[src, mkApp B x])))).bindingDomain!
    let proof ← elim proofMotive d proofAlts
    mkLetFVars #[B] (mkAppN mk (prefixArgs ++ #[body, mkApp B d, proof]))
  goal.assign value

/-- The core of `f` at its static arguments, declared on first use; or, in a recovery module, its recovery. -/
partial def ensureCore (cx : Context) (f : Name) (us : List Level) (static : Array Expr) : TacticM Name := do
  let key ← instantiateMVars (mkAppN (.const f us) static)
  if key.hasMVar || key.hasFVar || key.hasLevelParam then throwError "open instance {key}"
  let known := (coreExt.getState (← getEnv))[(cx.inst, key)]?
  if let some n := known then
    if !cx.recovers || (← getEnv).contains (n ++ `recovers) then return n
  else if cx.recovers then throwError "no core for {key}"
  if (← cx.pending.get).contains key then throwError "{f} is mutually recursive with an instance in progress"
  cx.pending.modify (·.insert key)
  let outer ← cx.owner.get
  cx.owner.set f
  let module ← getMainModule
  let nm := known.getD (if static.isEmpty then bodyNs cx.inst ++ f
    else bodyNs cx.inst ++ f ++ .mkSimple s!"i{hash key}" ++ module)
  let info ← getConstInfo f
  if info.all.length > 1 then
    unless static.isEmpty do throwError "generic mutual block {info.all}"
    mutualBodies cx info.all.toArray
    cx.owner.set outer
    let some n := (coreExt.getState (← getEnv))[(cx.inst, key)]? | throwError "mutual block {info.all} misses {f}"
    return n
  let implementation ← withLCtx {} {} do
    let type ← forallTelescope (← inferType key) fun xs _ => do
      mkForallFVars xs (← mkAppM ``Leap.Host.Occurrence.BodyImplementation #[cx.call, mkAppN key xs])
    let mvar ← mkFreshExprMVar type
    unless info.value?.isSome do throwError "{f} has no definition"
    if ← isFixpoint f then
      fixBody cx f key mvar.mvarId!
    else
      let remaining ← Tactic.run mvar.mvarId! do
        let goal ← getMainGoal
        let (_, goal) ← goal.intros
        goal.withContext do
          let ty ← whnf (← goal.getType)
          -- A static (`@[irreducible]` in the extraction, like the pool's `CHECKERS`) unfolds too.
          let some next ← withTransparency .all (unfoldDefinition? ty.appArg!) | throwError "cannot unfold {f}"
          derive cx none (← withTransparency .all (goal.change (mkApp ty.appFn! next)))
      unless remaining.isEmpty do throwError "unsolved body goals for {f}"
    instantiateMVars mvar
  withLCtx {} {} do
    if cx.recovers then
      let value ← forallTelescope (← inferType key) fun xs _ => do
        mkLambdaFVars xs (← mkAppM ``Leap.Host.Occurrence.BodyImplementation.recovers #[mkAppN implementation xs])
      declareTheorem (nm ++ `recovers) (← recoversType cx.sig cx.call key (mkConst nm)) value
    else
      let value ← forallTelescope (← inferType key) fun xs _ => do
        mkLambdaFVars xs (← bodyOf (mkAppN implementation xs))
      declareBody nm (← coreType cx.sig key) value
      modifyEnv (coreExt.addEntry · ((cx.inst, key), nm))
  cx.owner.set outer
  return nm

/-- A single `partial_fixpoint` instance, through `BodyImplementation.fix` over its tupled arguments. -/
partial def fixBody (cx : Context) (f : Name) (key : Expr) (goal : MVarId) : TacticM Unit := do
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for {f}"
  let (arity, A, out, F) ← tupled key
  forallTelescope (← inferType key) fun xs _ => do
    let I := mkConst ``Unit
    let In := mkLambda `_ .default I A
    let Out := mkLambda `_ .default I out
    let target := mkLambda `_ .default I F
    let memberType ← withLocalDeclD `p A fun p => do
      mkForallFVars #[p] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
        #[cx.sig, I, In, Out, cx.call, target, out, mkApp F p |>.headBeta])
    let member ← mkFreshExprMVar memberType
    let loc : Local := { keys := #[key], call := fun _ vs => do
      mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.call #[cx.sig, cx.call, I, In, Out, target, mkConst ``Unit.unit, ← tuple vs] }
    let remaining ← Tactic.run member.mvarId! do
      let (p, g) ← (← getMainGoal).intro1P
      g.withContext do
        let eq := mkAppN (mkConst eqn key.getAppFn.constLevels!) (key.getAppArgs ++ (← untuple arity (.fvar p)))
        let some (_, lhs, rhs) := (← instantiateMVars (← inferType eq)).eq? | throwError "equation of {f}"
        let m ← mkFreshExprMVar (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
          #[cx.sig, I, In, Out, cx.call, target, out, rhs])
        g.assign (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.of_eq
          #[cx.sig, cx.call, I, In, Out, target, out, lhs, rhs, eq, m])
        derive cx loc m.mvarId!
    unless remaining.isEmpty do throwError "unsolved member goals for {f}"
    let body ← mkAppOptM ``Leap.Host.Occurrence.BodyImplementation.fix
      #[cx.sig, cx.call, A, out, F, ← instantiateMVars member, ← tuple xs]
    goal.assign (← mkLambdaFVars xs body)

/-- A mutual block of monomorphic `partial_fixpoint`s, through `BodyImplementation.mutual` indexed by `Fin n`. Cores:
the block's argument and result families `Body.f₀.{In, Out}`, each member's local body `Body.fⱼ.member`, their family
`Body.f₀.members`, and each member's `Body.fⱼ`, the block at its index. Recoveries: the block's `Body.f₀.target`, each
local body's `Body.fⱼ.member.recovers`, and each member's `Body.fⱼ.recovers`. -/
partial def mutualBodies (cx : Context) (fs : Array Name) : TacticM Unit := do
  let keys := fs.map (Expr.const · [])
  for key in keys do cx.pending.modify (·.insert key)
  let shapes ← keys.mapM fun k => tupled k
  let n := fs.size
  let base := bodyNs cx.inst ++ fs[0]!
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let typeFamily ← mkArrow I (mkSort Level.one)
  let constMotive := mkLambda `_ .default I (mkSort Level.one)
  unless cx.recovers do
    declare (base ++ `In) typeFamily (← finFamily n constMotive (shapes.map (·.2.1)))
    declare (base ++ `Out) typeFamily (← finFamily n constMotive (shapes.map (·.2.2.1)))
  let In := mkConst (base ++ `In)
  let Out := mkConst (base ++ `Out)
  let targetMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp In i) (← mkAppM ``Aeneas.Std.Result #[mkApp Out i]))
  let targetType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp targetMotive i).headBeta
  let targetFamily ← finFamily n targetMotive (shapes.map (·.2.2.2))
  let target ← if cx.recovers then do
      declare (base ++ `target) targetType targetFamily
      pure (mkConst (base ++ `target))
    else pure targetFamily
  let loc : Local := { keys, call := fun j vs => do
    mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.call #[cx.sig, cx.call, I, In, Out, target, ← finLit n j, ← tuple vs] }
  let mut memberRecovers := #[]
  for j in [0:n] do
    let f := fs[j]!
    let (arity, A, out, F) := shapes[j]!
    let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for {f}"
    let memberType ← withLocalDeclD `p A fun p => do
      mkForallFVars #[p] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
        #[cx.sig, I, In, Out, cx.call, target, out, (mkApp F p).headBeta])
    let outer ← cx.owner.get
    cx.owner.set f
    let member ← withLCtx {} {} do
      let member ← mkFreshExprMVar memberType
      let remaining ← Tactic.run member.mvarId! do
        let (p, g) ← (← getMainGoal).intro1P
        g.withContext do
          let eq := mkAppN (mkConst eqn []) (← untuple arity (.fvar p))
          let some (_, lhs, rhs) := (← instantiateMVars (← inferType eq)).eq? | throwError "equation of {f}"
          let m ← mkFreshExprMVar (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
            #[cx.sig, I, In, Out, cx.call, target, out, rhs])
          g.assign (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.of_eq
            #[cx.sig, cx.call, I, In, Out, target, out, lhs, rhs, eq, m])
          derive cx loc m.mvarId!
      unless remaining.isEmpty do throwError "unsolved member goals for {f}"
      instantiateMVars member
    cx.owner.set outer
    let localName := bodyNs cx.inst ++ f ++ `member
    if cx.recovers then
      withLCtx {} {} do
        let (type, value) ← withLocalDeclD `p A fun p => do
          let recovers ← mkAppM ``Leap.Host.Occurrence.MBodyImpl.recovers #[mkApp member p]
          let ty ← inferType recovers
          let stated := mkAppN ty.getAppFn (ty.getAppArgs.set! (ty.getAppNumArgs - 1) (mkApp (mkConst localName) p))
          pure (← mkForallFVars #[p] stated, ← mkLambdaFVars #[p] recovers)
        declareTheorem (localName ++ `recovers) type value
      memberRecovers := memberRecovers.push (mkConst (localName ++ `recovers))
    else withLCtx {} {} do
        let type ← withLocalDeclD `p A fun p => do
          mkForallFVars #[p] (mkAppN (mkConst ``Leap.Host.Occurrence.MBody) #[cx.sig, I, In, Out, out])
        let value ← withLocalDeclD `p A fun p => do mkLambdaFVars #[p] (← bodyOfM (mkApp member p))
        declareBody localName type value
        declare (bodyNs cx.inst ++ f ++ `index) I (← finLit n j)
  let membersMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp In i) fun x => do
      mkForallFVars #[x] (mkAppN (mkConst ``Leap.Host.Occurrence.MBody) #[cx.sig, I, In, Out, mkApp Out i]))
  let membersType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp membersMotive i).headBeta
  let members := mkConst (base ++ `members)
  unless cx.recovers do
    declare (base ++ `members) membersType (← finFamily n membersMotive (fs.map (mkConst <| bodyNs cx.inst ++ · ++ `member)))
  -- The members' recoveries as one family over the block's indices.
  let hrec ← if cx.recovers then do
      let first ← inferType (mkConst (bodyNs cx.inst ++ fs[0]! ++ `member ++ `recovers))
      let P ← forallTelescope first fun _ ty => pure ty.getAppArgs[4]!
      let motive ← withLocalDeclD `i I fun i => do
        mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp In i) fun x => do
          mkForallFVars #[x] (mkAppN (mkConst ``Leap.Host.Occurrence.MBodyRecovers)
            #[cx.sig, I, In, Out, P, target, mkApp Out i, mkApp (mkApp target i) x, mkApp (mkApp members i) x]))
      some <$> finFamily n motive memberRecovers
    else pure none
  for j in [0:n] do
    let key := keys[j]!
    let core := bodyNs cx.inst ++ fs[j]!
    withLCtx {} {} do
      if cx.recovers then
        let value ← forallTelescope (← inferType key) fun xs _ => do
          mkLambdaFVars xs (← mkAppM ``Leap.Host.Occurrence.Body.mutual_recovers
            #[members, hrec.get!, ← finLit n j, ← tuple xs])
        declareTheorem (core ++ `recovers) (← recoversType cx.sig cx.call key (mkConst core)) value
      else
        let value ← forallTelescope (← inferType key) fun xs _ => do
          mkLambdaFVars xs (← mkAppM ``Leap.Host.Occurrence.Body.mutual #[members, ← finLit n j, ← tuple xs])
        declareBody core (← coreType cx.sig key) value
        modifyEnv (coreExt.addEntry · ((cx.inst, key), core))

end

end Leap.Host.DeriveBodies

open Leap.Host.DeriveBodies in
/-- Declare the cores of the host instance `I` for the named monomorphic source functions and every instance they
reach. A subterm that reaches a listed refused symbol is never lifted. -/
elab "derive_host_bodies " inst:ident " [" refused:ident,* "]" fs:(ppSpace ident)* : command => liftTermElabM do
  let refused ← refused.getElems.filterMapM fun id => do
    try some <$> realizeGlobalConstNoOverload id catch _ => pure none
  let m := (← getEnv).mainModule
  unless (`LeapRefinement.Host ++ inst.getId ++ `Bodies).isPrefixOf m do
    throwError "derive_host_bodies {inst.getId} runs in {m}, not in a Bodies module of {inst.getId}"
  let cx ← context inst.getId refused false
  if fs.isEmpty then throwError "derive_host_bodies {inst.getId} names no function"
  for f in fs do
    let nm ← realizeGlobalConstNoOverloadWithInfo f
    let info ← getConstInfo nm
    let mvar ← mkFreshExprMVar (mkConst ``Unit)
    let _ ← Tactic.run mvar.mvarId! do
      let _ ← ensureCore cx nm (info.levelParams.map fun _ => Level.zero) #[]
      (← getMainGoal).assign (mkConst ``Unit.unit)

open Leap.Host.DeriveBodies in
/-- Declare the recoveries of the cores `derive_host_bodies` declared for the named functions and their instances. -/
elab "derive_host_recovers " inst:ident " [" refused:ident,* "]" fs:(ppSpace ident)* : command => liftTermElabM do
  let refused ← refused.getElems.filterMapM fun id => do
    try some <$> realizeGlobalConstNoOverload id catch _ => pure none
  let m := (← getEnv).mainModule
  unless (`LeapRefinement.Host ++ inst.getId ++ `Recovers).isPrefixOf m do
    throwError "derive_host_recovers {inst.getId} runs in {m}, not in a Recovers module of {inst.getId}"
  let cx ← context inst.getId refused true
  if fs.isEmpty then throwError "derive_host_recovers {inst.getId} names no function"
  for f in fs do
    let nm ← realizeGlobalConstNoOverloadWithInfo f
    let info ← getConstInfo nm
    let mvar ← mkFreshExprMVar (mkConst ``Unit)
    let _ ← Tactic.run mvar.mvarId! do
      let _ ← ensureCore cx nm (info.levelParams.map fun _ => Level.zero) #[]
      (← getMainGoal).assign (mkConst ``Unit.unit)

open Leap.Host.DeriveBodies in
/-- Realize the unfolding equation of every `partial_fixpoint` of the generated kernel, its models and the Aeneas
standard library whose definitions this module sees, so that the core modules, which may declare nothing that names a
source function, find them imported. -/
elab "realize_unfold_equations" : command => liftTermElabM do
  let env ← getEnv
  for (n, info) in env.constants.map₁.toList do
    unless info.isDefinition && !n.isInternal do continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[idx.toNat]!
    unless m.getRoot ∈ [`Kernel, `KernelModel] || (`Aeneas.Std).isPrefixOf m do continue
    if ← isFixpoint n then
      let _ ← getUnfoldEqnFor? n (nonRec := true)
