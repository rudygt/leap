module

public import CompPoly.Data.Bytes.Bias
public import CompPoly.Data.Classes.LawfulBEq

public section

theorem checkpointFixtureCrashes : 2 + 2 = 4 := checkpointFixtureUsesDup

/-! With `LEAP_TEST_KILL_KERNEL_ONCE` set, the first build of this module asks for the build's kernel process to be killed
once it is built (the `killed` marker, which the test binary's injected fault, `build::faults::kill_kernel`, acts on): the
build starts another, and builds every module. -/
#eval show IO Unit from do
  if let some dir ← IO.getEnv "LEAP_TEST_KILL_KERNEL_ONCE" then
    let marker := System.FilePath.mk dir / "killed"
    unless (← marker.pathExists) do
      IO.FS.writeFile marker ""

theorem checkpointFixtureAfterKill : 2 + 2 = 4 := checkpointFixtureCrashes
