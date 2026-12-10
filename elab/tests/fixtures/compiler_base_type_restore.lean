import Lean.Compiler.LCNF.MonoTypes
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
