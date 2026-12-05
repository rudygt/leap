module
import all KernelModel.BigUint
import all KernelModel.BigUintTypes
import all KernelModel.Collections
import all KernelModel.CollectionsTypes
import all KernelModel.FxHash
import all KernelModel.HashExternal
import all KernelModel.Packed
import all KernelModel.PackedTypes
import all KernelModel.PollToken
import all KernelModel.Std
import all KernelModel.StdExtra
import all KernelModel.StdTypes
import all KernelModel.FlatCast
import all Kernel.Loader
import all Kernel.FunsExternal
import all Kernel.TypesExternal
import Lean

open Lean Meta Elab Command

private def linkedModule (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod := env.allImportedModuleNames[idx.toNat]!
  guard (mod == `Kernel.Loader || mod == `Kernel.FunsExternal || mod == `Kernel.TypesExternal || (`KernelModel).isPrefixOf mod)
  return mod

/-- Resolve generated equation-compiler helpers back to source declarations. -/
private def modelCalls (env : Environment) (origin : Name) (body : Expr) : CommandElabM (List String) := do
  let mut seen : Std.HashSet Name := {origin}
  let mut names := []
  let mut queue := body.getUsedConstantsAsSet.toList
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if seen.contains n then continue
    seen := seen.insert n
    unless (linkedModule env n).isSome do continue
    let some ci := env.find? n | continue
    if ci.isTheorem then continue
    if (← findDeclarationRangesCore? n).isSome then
      names := n.toString :: names
    else if let some v := ci.value? (allowOpaque := true) then
      queue := v.getUsedConstantsAsSet.toList ++ queue
  return names

run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.map₁ do
    let some mod := linkedModule env n | continue
    let some value := ci.value? (allowOpaque := true) | continue
    unless ci.isDefinition || (ci matches .opaqueInfo _) do continue
    let some span ← findDeclarationRangesCore? n | continue
    let isValue ← liftTermElabM do
      forallTelescopeReducing ci.type fun _ t => do
        return !(← whnf t).isSort && !(← isProp t)
    unless isValue do continue
    let deps ← modelCalls env n value
    IO.println (Json.compress (Json.mkObj [
      ("name", toJson n.toString), ("module", toJson mod.toString),
      ("projection", toJson (env.isProjectionFn n)), ("start", toJson span.range.pos.line), ("end", toJson span.range.endPos.line),
      ("selection", toJson span.selectionRange.pos.line),
      ("deps", toJson deps)]))
