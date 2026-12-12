module

public import LeapRefinement.Host.ArcEvents
public import LeapRefinement.Host.ArenaCapacity

/-! The one worker-pool event outside a site: a channel endpoint going away. Aeneas extracts no drops, so a
disconnect is the host's, at any point; every other channel and mutex operation is a site, checked at its return. -/

@[expose] public section

open Aeneas.Std Kernel

namespace Leap.Host

inductive WorkerOp (p : Nat) where
  | dropEnd (kind : MessageKind) (role : EndRole) (e : ResourceId p .endpoint)

def WorkerOp.Reply {p : Nat} : WorkerOp p → Type
  | .dropEnd kind .. => List (Sent kind.Msg)

structure WorkerEffect {p : Nat} (op : WorkerOp p) where
  reply : op.Reply
  heap : WorkerHeap p
  synchronizedFrom : List Nat

noncomputable def WorkerOp.step {p : Nat} (_lane : ResourceId p .lane)
    (_ticket : ResourceId p .invocation) (_atEvent : Nat) (h : WorkerHeap p) :
    (op : WorkerOp p) → Option (WorkerEffect op)
  | .dropEnd kind role id => do
    let (drops, h') ← h.dropEnd kind role id
    return ⟨drops, h', []⟩

/-- A fixed label determines the post-state and the synchronization edges. -/
theorem WorkerOp.step_agrees {p lane ticket pos h} {op : WorkerOp p} {a b : WorkerEffect op}
    (left : op.step lane ticket pos h = some a) (right : op.step lane ticket pos h = some b) :
    a = b := Option.some.inj (left.symm.trans right)

end Leap.Host
