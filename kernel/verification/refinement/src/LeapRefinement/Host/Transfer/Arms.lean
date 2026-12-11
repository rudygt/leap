module

public import LeapRefinement.Host.SessionProgram

/-!
# Arm transfers: a replayed session call returns its source's value

A derived arm's core runs on the replies of the cursor its activation consumes. Those replies are not the stand-ins'
answers (`Matches sourceCall`), only the ones the replay's site rows allow; the page-cache, `OnceLock` and `Mutex`
replies are fixed by the cell history from session start. For the arms whose returned value these rows determine
(`TransferArm`), the replayed call's return is the source's: `SourceEq`. The other derived arms read host replies that
legitimately change their value (worker budgets from `Store::size`, the worker pool's scheduling, the checkpoint
counter), so they have no transfer to a single source value.
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-- The arms whose returned value the site rows and the cell replay determine. -/
def TransferArm : Call → Prop
  | .newInput _ | .strName .. | .numName .. | .level .. | .node .. | .releaseMem _ => True
  | .inspect .. | .viewOp .. | .takeRelease _ => True
  | _ => False

/-- A replayed session call of a transfer arm, from session start, returns its source's value. -/
theorem sourceEq_of_replay {p : Nat} {code : CodeTable sessionABI} {ops : PublicOps sessionABI p}
    {atom s t prior inner later} {owner : Activation p}
    (ev : CallEvent) (harm : TransferArm ev.call)
    (args : SessionArgs ev.call) (out : SessionWriteback ev.call args ev.ret)
    (entry : code (.abi ev.call args) = sessionEntryCode ev.call args)
    (run : BoundaryReplay ops atom [] s (prior ++ ⟨owner, .enterABI ev.call args⟩ ::
      (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later)) t)
    (initial : s.activations = Activations.empty code) (cells : s.cells = CellState.empty p) :
    SourceEq ev (sessionArmWitness ev.call args ev.ret out) := by
  sorry

end Leap.EndStatement
