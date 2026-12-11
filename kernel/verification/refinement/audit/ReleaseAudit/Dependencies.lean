import Lean

namespace ReleaseAudit

open Lean

/-- Index all `Kernel.*` closure invocation methods (`*.call_once`, `*.call_mut`, `*.call`)
by their enclosing closure type prefix, so callbacks passed to higher-order externals
(`catch_unwind`, `catch_worker`, `checkers.run`, `OnceLock.get_or_init`) are discovered
mechanically from the environment rather than hand-listed. -/
def buildClosureMethodIndex (env : Environment) : Std.HashMap String (Array Name) := Id.run do
  let mut idx : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.map₁.toList do
    let s := n.toString
    if s.startsWith "Kernel." &&
        (s.endsWith ".call_once" || s.endsWith ".call_mut" || s.endsWith ".call") then
      match s.splitOn ".Insts." with
      | prefixStr :: _ :: _ =>
        let cur := idx.getD prefixStr #[]
        idx := idx.insert prefixStr (cur.push n)
      | _ => pure ()
  return idx

/-- Walk the elaborated Lean environment from `roots`, recording:
  - BFS parent map (`node -> Option parent`)
  - All direct dependency edges `(caller, callee)` for reachable constants.
When `followCallbacks = true`, reaching any closure type `T` also enqueues every
`T.Insts.*.call_{once,mut}` method present in the environment. -/
def walkEnv (env : Environment) (closureIdx : Std.HashMap String (Array Name))
    (roots : List Name) (followCallbacks : Bool) :
    Std.HashMap Name (Option Name) × Array (Name × Name) := Id.run do
  let mut parent : Std.HashMap Name (Option Name) := {}
  let mut edges : Array (Name × Name) := #[]
  let mut queue : Array Name := #[]
  for r in roots do
    if !parent.contains r then
      parent := parent.insert r none
      queue := queue.push r
  let mut head : Nat := 0
  while h : head < queue.size do
    let u := queue[head]
    head := head + 1
    if let some ci := env.find? u then
      let mut deps : NameSet := {}
      deps := ci.type.foldConsts deps (fun c s => s.insert c)
      if let some val := ci.value? (allowOpaque := true) then
        deps := val.foldConsts deps (fun c s => s.insert c)
      match ci with
      | .inductInfo ii =>
        for ctor in ii.ctors do
          deps := deps.insert ctor
      | _ => pure ()
      if followCallbacks then
        if let some methods := closureIdx[u.toString]? then
          for m in methods do
            deps := deps.insert m
      for d in deps do
        edges := edges.push (u, d)
        if !parent.contains d then
          parent := parent.insert d (some u)
          queue := queue.push d
  return (parent, edges)

/-- The native reference groups, their static slots and their initializer methods share
these generated name prefixes. Check the full dependency graph, including transparent code. -/
def checkNativeReferenceExclusion (root : String) (reachable : Std.HashMap Name (Option Name)) :
    Except String Unit := do
  for (name, caller) in reachable.toList do
    if [`Kernel.native.reference, `Kernel.native.Reference, `native.reference, `native.Reference].any
        (fun rootName => Name.isPrefixOf rootName name) then
      throw s!"{root} reaches native reference code {name} via {caller}"

def modNameOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.allImportedModuleNames[idx.toNat]!
  | none => env.mainModule

end ReleaseAudit
