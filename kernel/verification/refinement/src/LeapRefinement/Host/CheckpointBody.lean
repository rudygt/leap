module

public import LeapRefinement.Host.Generated

/-! The checkpoint caller's typed program. After a successful flush it reads the
process static, consumes the draw at that bind, and executes the generated tail on
the actual returned receiver. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Kernel
open Leap.Host.Generated

structure Compiled {α : Type} (core : Core signature α) where
  body : Body α
  correct : body.MatchesCore core

noncomputable def Compiled.lift {α : Type} (v : Result α) : Compiled (liftCore v) :=
  ⟨Body.lift v, Body.MatchesCore.lift v⟩

noncomputable def Compiled.read (site : Site) (arg : Arg site) : Compiled (takeReply site arg) :=
  ⟨Body.read site arg, Body.MatchesCore.read site arg⟩

def Compiled.bind {α β} {f : Core signature α} {g : α → Core signature β}
    (first : Compiled f) (next : ∀ a, Compiled (g a)) : Compiled (bindCore f g) :=
  ⟨first.body.bind (fun a => (next a).body), first.correct.bind (fun a => (next a).correct)⟩

noncomputable def checkpointBinds (inp : parse.Input) : Compiled (checkpointCore inp).core := by
  apply Compiled.bind ⟨(flushProgram inp).body, (flushProgram inp).agrees⟩
  intro (r, settled)
  cases r with
  | Err err => exact Compiled.lift (.ok (core.result.Result.Err err, settled))
  | Ok _ =>
    apply Compiled.bind (Compiled.lift parse.transaction.CHECKPOINTS)
    intro counter
    apply Compiled.bind (Compiled.read .draw_parse_transaction_Input_checkpoint counter)
    intro owner
    exact ⟨(afterFlushBody settled owner).body, (afterFlushBody settled owner).agrees⟩

/-- The public checkpoint program, including the complete flush before its static lookup. -/
noncomputable def checkpointProgram (inp : parse.Input) :
    BodyImplementation (parse.transaction.Input.checkpoint inp) :=
  let compiled := checkpointBinds inp
  ⟨⟨(checkpointCore inp).core, checkpointCore_factors inp⟩, compiled.body, compiled.correct⟩

end Leap.Host.Occurrence
