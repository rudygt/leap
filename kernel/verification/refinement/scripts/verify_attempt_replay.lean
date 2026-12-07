import LeapRefinement.Host.AttemptFinish
import LeapRefinement.Host.BudgetPoll

/-! A pass preserves its ticket and token across observations on another lane. -/
open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Occurrence KernelModel

namespace AttemptControl

private abbrev owner : Activation 0 := ⟨⟨1⟩, ⟨10⟩⟩
private abbrev other : Activation 0 := ⟨⟨2⟩, ⟨12⟩⟩
private abbrev otherTicket : Activation 0 := ⟨⟨1⟩, ⟨11⟩⟩
private abbrev flag : Flag 0 := .allocated ⟨3⟩
private def stream (i : Nat) : Bool := i == 1
private abbrev token (i : Nat) := PollToken.atLoc 3 stream i
private def poll (A : ABI) (who : Activation 0) (f : Flag 0) (v : Bool) : Label A 0 :=
  ⟨who, .poll f .initial v⟩

example (A : ABI) :
    AttemptPolls.scan owner flag 5 (token 0)
      [poll A owner flag false, poll A other flag true, poll A owner flag true] =
      some (token 2, [5, 7], [false, true]) := by rfl

example (A : ABI) : AttemptPolls.scan owner flag 0 (token 0) [poll A owner flag true] = none := by rfl

example (A : ABI) : AttemptPolls.scan owner flag 0 (token 0) [poll A owner .never false] = none := by rfl

example (A : ABI) : AttemptPolls.scan owner flag 0 (token 0) [poll A otherTicket flag false] = none := by rfl

example (A : ABI) : AttemptPolls.scan owner .never 0 .never [poll A owner .never false] =
    some (.never, [0], [false]) := by rfl

/-- A false poll of the immutable flag leaves the entire unlimited budget unchanged.
The position still occurs in the process log. -/
example : let b : limits.Budget := ⟨core.num.U64.MAX, PollToken.never, none⟩
    limits.Budget.beat b = Result.ok (.Ok (), b) := by
  let b : limits.Budget := ⟨core.num.U64.MAX, PollToken.never, none⟩
  change limits.Budget.beat b = Result.ok (.Ok (), b)
  rw [beat_after_poll b (bit := false) (token := PollToken.never) rfl]
  rfl

#print axioms BoundaryReplay.pass_reads
#print axioms declarationChecks_of_return
#print axioms BoundaryReplay.checked_pass_reads
end AttemptControl
