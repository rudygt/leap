import Lean.Data.Json
import Lean.Environment
import Lean.Util.Path

/-!
Compare classic `.olean` files with the Lean toolchain that produced them.

```
elan run leanprover/lean4:v4.36.0 lean --run bench/edit-loop/CompareBeamModules.lean \
  STOCK_LIB_DIR BEAM_LIB_DIR Module.Name [More.Modules ...]
```

Each line of JSON reports one module. Declaration differences include changes to types and
proof or definition bodies. The extension comparison reports the number of entries under each name.
-/

open Lean

private def sameDeclaration (stock beam : ConstantInfo) : Bool :=
  -- Expr.equal checks binder names and annotations as well as the expression structure.
  stock == beam && stock.type.equal beam.type &&
    match stock.value? (allowOpaque := true), beam.value? (allowOpaque := true) with
    | some a, some b => a.equal b
    | none, none => true
    | _, _ => false

private def extensionDifference (name : Name) (stock beam : Option Nat) : Json :=
  Json.mkObj [("name", name.toString), ("stock", toJson stock), ("beam", toJson beam)]

private def extensionDifferences (stock beam : ModuleData) : Array Json := Id.run do
  let mut differences := #[]
  for (name, entries) in stock.entries do
    let other := beam.entries.find? (fun entry => entry.1 == name)
    let beamCount := other.map (fun entry => entry.2.size)
    if beamCount != some entries.size then
      differences := differences.push (extensionDifference name (some entries.size) beamCount)
  for (name, entries) in beam.entries do
    unless stock.entries.any (fun entry => entry.1 == name) do
      differences := differences.push (extensionDifference name none (some entries.size))
  return differences

private def compareModule (moduleName : String) (stock beam : ModuleData) : Json := Id.run do
  let beamByName := beam.constants.foldl (init := ({} : NameMap ConstantInfo))
    fun index decl => index.insert decl.name decl
  let stockNames := stock.constants.foldl (init := ({} : NameSet))
    fun names decl => names.insert decl.name
  let mut changed := #[]
  let mut theoremCount := 0
  for decl in stock.constants do
    if decl matches .thmInfo _ then theoremCount := theoremCount + 1
    unless (beamByName.find? decl.name).any (sameDeclaration decl) do
      changed := changed.push decl.name.toString
  let unexpected := beam.constants.filterMap fun decl =>
    if stockNames.contains decl.name then none else some decl.name.toString
  return Json.mkObj [
    ("module", moduleName),
    ("stock_constants", toJson stock.constants.size),
    ("beam_constants", toJson beam.constants.size),
    ("stock_theorems", toJson theoremCount),
    ("imports_equal", toJson (stock.imports == beam.imports)),
    ("ordered_names_equal", toJson (stock.constNames == beam.constNames)),
    ("extra_const_names_equal", toJson (stock.extraConstNames == beam.extraConstNames)),
    ("changed_or_missing", toJson changed),
    ("unexpected", toJson unexpected),
    ("extension_count_differences", toJson (extensionDifferences stock beam))]

def main (args : List String) : IO Unit := do
  let stockDir :: beamDir :: first :: rest := args
    | throw <| IO.userError "expected stock and Beam library directories followed by module names"
  for moduleName in first :: rest do
    let name := moduleName.toName
    let (stock, _) ← readModuleData (modToFilePath stockDir name "olean")
    let (beam, _) ← readModuleData (modToFilePath beamDir name "olean")
    if stock.isModule || beam.isModule then
      throw <| IO.userError s!"{moduleName} has module-system parts. This comparison requires classic modules."
    IO.println (compareModule moduleName stock beam).compress
