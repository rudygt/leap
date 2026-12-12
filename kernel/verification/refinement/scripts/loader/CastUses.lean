module
import all Kernel.Funs
import Lean

open Lean Elab Command Aeneas Aeneas.Std

/-- Look at applications in elaborated bodies, including bodies of generated auxiliaries. -/
private partial def collectCasts (e : Expr) (found : IO.Ref (List (Name × Name))) : CommandElabM Unit :=
  e.forEach' fun t => do
    unless t.getAppFn.isConstOf ``bytemuck.cast_slice do return true
    let args := t.getAppArgs
    unless args.size == 5 do throwError "partially applied or unexpected cast_slice: {t}"
    let a := args[0]!.constName?
    let b := args[1]!.constName?
    let (some a, some b) := (a, b) | throwError "nonconcrete cast_slice: {t}"
    found.modify ((a, b) :: ·)
    for arg in args do collectCasts arg found
    return false

run_cmd do
  let env ← getEnv
  let typedCasts := [(``Kernel.storage.packed.DenseIndex.as_slice, (``U8, ``U32)),
                        (``Kernel.storage.packed.HashSlots.as_slice, (``U8, ``U64)),
                        (``Kernel.flat.writer.Writer.u32s, (``U32, ``U8)),
                        (``Kernel.flat.writer.Writer.u64s, (``U64, ``U8))]
  for (reader, expected) in typedCasts do
    let some ci := env.find? reader | throwError "missing cast caller {reader}"
    let some body := ci.value? (allowOpaque := true) | throwError "no body for {reader}"
    let sites ← IO.mkRef []
    collectCasts body sites
    unless (← sites.get) == [expected] do throwError "unexpected cast in {reader}"
    logInfo m!"checked {reader}: {expected}"
  let found ← IO.mkRef []
  for (n, ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless env.allImportedModuleNames[idx.toNat]! == `Kernel.Funs do continue
    let some body := ci.value? (allowOpaque := true) | continue
    if body.getUsedConstantsAsSet.contains ``bytemuck.cast_slice then
      collectCasts body found
  let observed ← found.get
  let expected := [(``U32, ``U8), (``U64, ``U8), (``U8, ``U32), (``U8, ``U64)]
  unless expected.all observed.contains && observed.all expected.contains do
    throwError "cast_slice type pairs {observed}; expected {expected}"
  logInfo m!"checked cast_slice type pairs {observed}"
