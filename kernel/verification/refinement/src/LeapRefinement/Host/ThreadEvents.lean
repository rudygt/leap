module

public import LeapRefinement.Host.WorkerResources

/-! Thread-local limits and checking-pool selection. Scope guards survive until their drop on the owning lane. -/

@[expose] public section

open Aeneas Aeneas.Std Kernel

namespace Leap.Host.WorkerHeap

variable {p : Nat}

def createPool (h : WorkerHeap p) : ResourceId p .pool × WorkerHeap p :=
  let (lock, allocated) := h.allocate .mutex .idle ⟨[], none, false, none⟩
  allocated.allocate .pool .pool lock

def createLane (h : WorkerHeap p) : ResourceId p .lane × WorkerHeap p :=
  h.allocate .lane .threadLocal ⟨ScopedLimits.initial p, [], none⟩

noncomputable def bindPool (h : WorkerHeap p) (lane : ResourceId p .lane) (pool : ResourceId p .pool) :
    Option (WorkerHeap p) := do
  let loc := (⟨.lane, lane, .threadLocal⟩ : CellKey p (workerCells p))
  let tls ← h.read loc
  let _ ← h.read ⟨.pool, pool, .pool⟩
  h.replace loc { tls with boundPool := some pool }

noncomputable def selectedPool (h : WorkerHeap p) (lane : ResourceId p .lane) (processPool : ResourceId p .pool) :
    Option (ResourceId p .pool × ResourceId p .mutex) := do
  let tls ← h.read ⟨.lane, lane, .threadLocal⟩
  let pool := tls.boundPool.getD processPool
  let idle ← h.read ⟨.pool, pool, .pool⟩
  return (pool, idle)

noncomputable def requireFlag (h : WorkerHeap p) : Flag p → Option Unit
  | .never => some ()
  | .allocated id => (h.read ⟨.flag, id, .externalFlag⟩).map (fun _ => ())

noncomputable def scopePush (h : WorkerHeap p) (lane : ResourceId p .lane)
    (heartbeats : U64) (depth : U32) (flag : Flag p) :
    Option (ResourceId p .scope × WorkerHeap p) := do
  let loc := (⟨.lane, lane, .threadLocal⟩ : CellKey p (workerCells p))
  let tls ← h.read loc
  let _ ← requireFlag h flag
  let (guardId, allocated) := h.allocate .scope .restoreLimits ⟨lane, tls.limits⟩
  let updated ← allocated.replace loc { tls with limits := .withLimits heartbeats depth flag, guards := guardId :: tls.guards }
  return (guardId, updated)

noncomputable def scopePop (h : WorkerHeap p) (lane : ResourceId p .lane) (guardId : ResourceId p .scope) :
    Option (WorkerHeap p) := do
  let loc := (⟨.lane, lane, .threadLocal⟩ : CellKey p (workerCells p))
  let tls ← h.read loc
  let current :: remaining := tls.guards | none
  guard (current = guardId)
  let (restore, released) ← h.remove ⟨.scope, guardId, .restoreLimits⟩
  guard (restore.lane = lane)
  released.replace loc { tls with limits := restore.saved, guards := remaining }

noncomputable def declaring (h : WorkerHeap p) (lane : ResourceId p .lane) : Option (ScopedLimits p) :=
  (h.read ⟨.lane, lane, .threadLocal⟩).map ThreadLocal.limits

theorem createLane_declaring (h : WorkerHeap p) :
    (createLane h).2.declaring (createLane h).1 = some (ScopedLimits.initial p) := by
  unfold createLane declaring
  rw [Heap.read_allocated h .lane .threadLocal ⟨ScopedLimits.initial p, [], none⟩]
  rfl

theorem scopePush_declaring {h updated : WorkerHeap p} {lane heartbeats depth flag guardId}
    (pushed : h.scopePush lane heartbeats depth flag = some (guardId, updated)) :
    updated.declaring lane = some (ScopedLimits.withLimits heartbeats depth flag) := by
  unfold scopePush at pushed
  obtain ⟨tls, _, pushed⟩ := Option.bind_eq_some_iff.mp pushed
  obtain ⟨_, _, pushed⟩ := Option.bind_eq_some_iff.mp pushed
  obtain ⟨post, write, pushed⟩ := Option.bind_eq_some_iff.mp pushed
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj pushed)
  unfold declaring
  rw [Heap.read_after_replace write]
  rfl

end Leap.Host.WorkerHeap
