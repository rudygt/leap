module

public import LeapRefinement.Host.ArcEvents
public import LeapRefinement.Host.ArenaCapacity

/-! Primitive queue and lock events of the worker pool. Receive and lock acquisition
recover their synchronization predecessor from the cell at the event. -/

@[expose] public section

open Aeneas.Std Kernel

namespace Leap.Host

inductive WorkerLock where
  | idle | interval | handle

def WorkerLock.Protected (p : Nat) : WorkerLock → Type
  | .idle => List (ResourceId p .endpoint)
  | .interval => WorkInterval
  | .handle => ResourceId p .endpoint

/-- All three mutex types share the mutex counter. A read checks the representation tag. -/
noncomputable def WorkerLock.read {p : Nat} (kind : WorkerLock) (h : WorkerHeap p)
    (id : ResourceId p .mutex) : Option (Mutex p (kind.Protected p)) := by
  cases kind with
  | idle => exact h.read ⟨.mutex, id, .idle⟩
  | interval => exact h.read ⟨.mutex, id, .interval⟩
  | handle => exact h.read ⟨.mutex, id, .handle⟩

noncomputable def WorkerLock.replace {p : Nat} (kind : WorkerLock) (h : WorkerHeap p)
    (id : ResourceId p .mutex) (m : Mutex p (kind.Protected p)) : Option (WorkerHeap p) := by
  cases kind with
  | idle => exact h.replace ⟨.mutex, id, .idle⟩ m
  | interval => exact h.replace ⟨.mutex, id, .interval⟩ m
  | handle => exact h.replace ⟨.mutex, id, .handle⟩ m

inductive WorkerOp (p : Nat) where
  | channelNew (kind : MessageKind)
  | cloneSender (kind : MessageKind) (tx : ResourceId p .endpoint)
  | dropEnd (kind : MessageKind) (role : EndRole) (e : ResourceId p .endpoint)
  | send (kind : MessageKind) (tx : ResourceId p .endpoint) (value : Message p kind)
  | recv (kind : MessageKind) (rx : ResourceId p .endpoint)
  | lock (kind : WorkerLock) (id : ResourceId p .mutex) (panicking : Bool)
  | unlock (kind : WorkerLock) (id : ResourceId p .mutex) (panicking : Bool)
      (value : kind.Protected p)
  | takeHandle (handle : ResourceId p .mutex)
  | capacity (op : CapacityOp p)
  | arc (op : ArcOp p)
  | slotWrite (slot : ResourceId p .slot) (value : parse.Progress)

def WorkerOp.Reply {p : Nat} : WorkerOp p → Type
  | .channelNew _ => ResourceId p .channel × ResourceId p .endpoint × ResourceId p .endpoint
  | .cloneSender .. => ResourceId p .endpoint
  | .dropEnd kind .. => List (Sent (Message p kind))
  | .send kind .. => Except (Message p kind) Unit
  | .recv kind _ => Option (Message p kind)
  | .lock kind .. => Bool × kind.Protected p
  | .capacity op => op.Reply
  | .arc op => op.Reply
  | .takeHandle _ => ResourceId p .endpoint
  | .unlock .. | .slotWrite .. => Unit

structure WorkerEffect {p : Nat} (op : WorkerOp p) where
  reply : op.Reply
  heap : WorkerHeap p
  synchronizedFrom : List Nat

noncomputable def WorkerOp.step {p : Nat} (lane : ResourceId p .lane)
    (ticket : ResourceId p .invocation) (atEvent : Nat) (h : WorkerHeap p) :
    (op : WorkerOp p) → Option (WorkerEffect op)
  | .channelNew kind => do
    let (c, tx, rx, h') := h.createChannel kind
    return ⟨(c, tx, rx), h', []⟩
  | .cloneSender kind tx => do
    let (id, h') ← h.cloneSender kind tx
    return ⟨id, h', []⟩
  | .dropEnd kind role id => do
    let (drops, h') ← h.dropEnd kind role id
    return ⟨drops, h', []⟩
  | .send kind tx v => do
    let (result, h') ← h.send kind tx atEvent v
    return ⟨result, h', []⟩
  | .recv kind rx => do
    let (received, h') ← h.receive kind rx
    return ⟨received.map Sent.value, h', (received.map Sent.position).toList⟩
  | .lock kind id panicking => do
    let m ← kind.read h id
    let (acquired, held) ← m.acquire lane panicking
    let h' ← kind.replace h id held
    return ⟨acquired, h', m.lastRelease.toList⟩
  | .unlock kind id panicking v => do
    let m ← kind.read h id
    let free ← m.release lane atEvent panicking v
    let h' ← kind.replace h id free
    return ⟨(), h', []⟩
  | .takeHandle handle => do
    let (rx, h') ← h.takeHandle handle
    return ⟨rx, h', []⟩
  | .capacity op => do
    let (reply, updated) ← op.step h
    return ⟨reply, updated, []⟩
  | .arc op => do
    let (reply, updated) ← op.step lane ticket atEvent h
    return ⟨reply, updated, []⟩
  | .slotWrite id value => do
    let key : CellKey p (workerCells p) := ⟨.slot, id, .progress⟩
    let (borrower, _) ← h.read key
    guard (borrower = ticket)
    let h' ← h.replace key (ticket, value)
    return ⟨(), h', []⟩

/-- A fixed label determines the post-state and the synchronization edges. -/
theorem WorkerOp.step_agrees {p lane ticket pos h} {op : WorkerOp p} {a b : WorkerEffect op}
    (left : op.step lane ticket pos h = some a) (right : op.step lane ticket pos h = some b) :
    a = b := Option.some.inj (left.symm.trans right)

end Leap.Host
