module

public import LeapRefinement.Host.Generated
public import LeapRefinement.Host.Runtime

/-! Entry code for the two closures submitted to the checking pool. The capture
selects the generated worker entry and the matching catch instruction. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Leap.Host.Generated

noncomputable def workerEntryCode {A : ABI} (capture : WorkerClosure) :
    EntryCode (Entry.work (A := A) capture) :=
  match capture with
  | .cursor c => ⟨_, (runClosureProgram_0 c ()).body, id⟩
  | .shared c => ⟨_, (runClosureProgram_1 c ()).body, id⟩

end Leap.Host.Occurrence
