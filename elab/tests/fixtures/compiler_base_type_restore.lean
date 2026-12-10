import Lean.Compiler.LCNF.StructProjCases
import Lean.Elab.Command

open Lean Compiler LCNF

run_meta do
  let nat := mkConst ``Nat
  let initial ← getOtherDeclBaseType ``Nat []
  unless (← baseTypeExt.find? ``Nat) == some initial do
    throwError "the computed base type was not published"
  unless (← toMonoType nat) == nat do
    throwError "unexpected initial mono type"
  withoutModifyingEnv do
    baseTypeExt.insert ``Nat erasedExpr
    unless (← getOtherDeclBaseType ``Nat []) == erasedExpr do
      throwError "the base-type lookup ignored the local entry"
    unless (← toMonoType nat) == erasedExpr do
      throwError "mono conversion ignored the local base type"
  unless (← getOtherDeclBaseType ``Nat []) == initial && (← toMonoType nat) == nat do
    throwError "the temporary base type escaped its environment"

structure CompilerFixtureBox where
  number : Nat
  flag : Bool

run_meta do
  let box := mkConst ``CompilerFixtureBox
  let nat := mkConst ``Nat
  withoutModifyingEnv do
    -- Swapping field types makes a lookup through baseTypeExt observably different.
    baseTypeExt.insert ``CompilerFixtureBox.mk <| .forallE `number (mkConst ``Bool)
      (.forallE `flag nat box .default) .default
    CompilerM.run (phase := .mono) do
      let p ← mkParam (pu := .pure) `box box false
      let field ← mkLetDecl `number nat (.proj ``CompilerFixtureBox 0 p.fvarId)
      let decl : Decl .pure := {
        name := `projectFixture, levelParams := [], type := .forallE `box box nat .default
        params := #[p], inlineAttr? := none, value := .code (.let field (.return field.fvarId)) }
      let result ← (StructProjCases.visitDecl decl).run
      let .code (.cases cases) := result.value | throwError "expected case split"
      let #[.alt _ fields _] := cases.alts | throwError "expected structure fields"
      unless fields.map (·.type) == #[nat, mkConst ``Bool] do
        throwError "case fields did not come from the constructor's declaration"
