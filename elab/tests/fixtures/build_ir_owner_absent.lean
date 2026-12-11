import Lean

open Lean Meta

#eval show MetaM Unit from do
  try
    let v ← unsafe evalConst (Nat → Nat) `Shared.f
    logInfo m!"{v 4}"
  catch e => logInfo m!"absent: {e.toMessageData}"
