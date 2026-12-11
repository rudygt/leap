module

public import LeapRefinement.Statement.KernelAPI
public import LeapRefinement.Host.Concurrent
public import LeapRefinement.Statement.Host

/-!
# Runs of a build

The transcripts a process running build `b` can show. This is the interim definition over the concurrent host
runtime (`ExecPinnedConcurrent`, a `RustPrefix` of call events), whose caller is well behaved
(`Leap.Statement.WellBehavedCaller`, `LeapRefinement.Statement.Host`); the layered host statement replaces it.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Leap.EndStatement

/-- `tr` is what some run of build `b` showed: the normally returning public calls (including
concurrent overlapping spans on distinct receivers under Rust's aliasing rule), in return order. -/
def Runs (b : BuildIdentity) (tr : Transcript) : Prop :=
  ∃ pref : RustPrefix,
    ExecPinnedConcurrent b pref ∧
    pref.map (fun ev => (⟨ev.call, ev.ret⟩ : Event)) = tr

end Leap.Statement
