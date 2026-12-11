module

public import LeapRefinement.Host.Cells
public import Kernel

/-! Interpretation of the mutex segments used by the local and stealing arms of claim_range. -/

@[expose] public section

namespace Leap.Host

/-- Queue endpoints index the worker schedule and fit in a target usize. -/
structure WorkInterval where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  bounded : hi ≤ Aeneas.Std.Usize.max
  deriving DecidableEq

namespace WorkInterval

def remaining (i : WorkInterval) := i.hi - i.lo

def takeFront (i : WorkInterval) : Option (WorkInterval × WorkInterval) :=
  if i.hi ≤ i.lo then none else
    let amount := min i.remaining Kernel.parse.LOCAL_CHUNK.val
    have cut : i.lo + amount ≤ i.hi := by
      have bound : amount ≤ i.hi - i.lo := Nat.min_le_left ..
      have := i.ordered
      omega
    some (⟨i.lo, i.lo + amount, by omega, Nat.le_trans cut i.bounded⟩,
          ⟨i.lo + amount, i.hi, cut, i.bounded⟩)

def takeBack (i : WorkInterval) : Option (WorkInterval × WorkInterval) :=
  if i.hi ≤ i.lo then none else
    let amount := min (min (max (i.remaining / 2) 1) Kernel.parse.STEAL_MAX.val) i.remaining
    have cut : i.lo ≤ i.hi - amount := by
      have bound : amount ≤ i.hi - i.lo := Nat.min_le_right ..
      have := i.ordered
      omega
    some (⟨i.hi - amount, i.hi, Nat.sub_le .., i.bounded⟩,
          ⟨i.lo, i.hi - amount, cut, Nat.le_trans (Nat.sub_le ..) i.bounded⟩)

theorem takeFront_partition {i taken rest : WorkInterval} (h : i.takeFront = some (taken, rest)) :
    taken.lo = i.lo ∧ taken.hi = rest.lo ∧ rest.hi = i.hi ∧ taken.lo < taken.hi := by
  unfold takeFront at h
  split at h
  · cases h
  · cases h
    simp only [true_and]
    have lim : 0 < Kernel.parse.LOCAL_CHUNK.val := by simp [Kernel.parse.LOCAL_CHUNK]
    unfold remaining
    omega

theorem takeBack_partition {i taken rest : WorkInterval} (h : i.takeBack = some (taken, rest)) :
    rest.lo = i.lo ∧ rest.hi = taken.lo ∧ taken.hi = i.hi ∧ taken.lo < taken.hi := by
  unfold takeBack at h
  split at h
  · cases h
  · cases h
    simp only [true_and]
    have lim : 0 < Kernel.parse.STEAL_MAX.val := by simp [Kernel.parse.STEAL_MAX]
    unfold remaining
    omega

end WorkInterval

/-- A lock bracket in the chronological trace. The enclosing replay supplies the
matching typed lock and unlock, value, lane and invocation at these positions. -/
structure QueueSegment (p : Nat) where
  cell : ResourceId p .mutex
  acquire : Nat
  release : Nat
  unpoisoned : Bool
  before : WorkInterval
  after : WorkInterval

namespace QueueSegment

variable {p : Nat}

abbrev Scan (p : Nat) := StateT (List (QueueSegment p)) Option

def next (cell : ResourceId p .mutex) : Scan p (QueueSegment p) := fun segments => do
  let s :: rest := segments | none
  guard (s.cell = cell ∧ s.acquire < s.release ∧ s.unpoisoned)
  return (s, rest)

def observe (cell : ResourceId p .mutex) : Scan p Nat := do
  let s ← next cell
  guard (s.before = s.after)
  return s.before.remaining

def claimAt (cell : ResourceId p .mutex) (f : WorkInterval → Option (WorkInterval × WorkInterval)) :
    Scan p (Option WorkInterval) := do
  let s ← next cell
  match f s.before with
  | none => guard (s.before = s.after); return none
  | some (taken, rest) => guard (s.after = rest); return some taken

noncomputable def claim (queues : List (ResourceId p .mutex)) (worker : Nat) : Scan p (Option WorkInterval) := do
  let some own := queues[worker]? | failure
  if let some taken ← claimAt own WorkInterval.takeFront then return some taken
  let mut best : Option (ResourceId p .mutex) := none
  let mut largest := 0
  for (cell, idx) in queues.zipIdx do
    if idx ≠ worker then
      let remaining ← observe cell
      if remaining > largest then
        largest := remaining
        best := some cell
  match best with
  | none => return none
  | some victim => claimAt victim WorkInterval.takeBack

def ClaimAt (queues : List (ResourceId p .mutex)) (worker : Nat) (segments : List (QueueSegment p))
    (result : Option WorkInterval) : Prop :=
  segments.Pairwise (fun a b => a.release < b.acquire) ∧
  (claim queues worker).run segments = some (result, [])

end QueueSegment
end Leap.Host
