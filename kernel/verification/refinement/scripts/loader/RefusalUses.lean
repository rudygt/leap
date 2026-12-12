module
import all Kernel.Funs
public meta import Lean

open Lean Elab Command Aeneas Aeneas.Std

/-- Check the literal passed to the refusal at its generated call site. -/
elab "#check_thaw_refusal " caller:ident message:str : command => do
  let env ← getEnv
  let some ci := env.find? (← resolveGlobalConstNoOverload caller) | throwError "missing thaw caller {caller}"
  let some body := ci.value? (allowOpaque := true) | throwError "missing body for {caller}"
  let found ← IO.mkRef []
  body.forEach' fun e => do
    unless e.getAppFn.isConstOf ``snapshot.thaw.refused do return true
    let #[arg] := e.getAppArgs | throwError "unexpected refused application in {caller}"
    unless arg.getAppFn.isConstOf ``toStr do throwError "expected toStr in {caller}"
    let #[.lit (.strVal s)] := arg.getAppArgs | throwError "expected refusal literal in {caller}"
    found.modify (s :: ·)
    return false
  unless (← found.get) == [message.getString] do
    throwError "refused argument in {caller} differs from the Rust observation"
  logInfo m!"checked {caller} refused message {message.getString}"
