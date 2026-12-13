module

public import CompPoly.Data.Bytes.Bias
public import CompPoly.Data.Classes.LawfulBEq

public section

theorem checkpointFixtureCrashes : 2 + 2 = 4 := checkpointFixtureUsesDup

/-! The module after which the test kills the build's kernel process (`LEAP_TEST_KILL_KERNEL_MODULE`, acted on by the
`fault-injection` binary's `build::faults::kill_kernel`): the build starts another, and builds every module. -/

theorem checkpointFixtureAfterKill : 2 + 2 = 4 := checkpointFixtureCrashes
