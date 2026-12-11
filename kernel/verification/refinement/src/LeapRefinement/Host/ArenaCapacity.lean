module

public import LeapRefinement.Host.WorkerResources

/-! Capacity reads and backing allocations of the arena vectors frozen by a checkpoint. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel
namespace Leap.Host

/-- All three arena element types have positive size. A vector without backing has zero capacity. -/
inductive VecBacking (p : Nat) (k : ArenaVector) where
  | empty
  | allocated (id : ResourceId p .allocation)
  deriving DecidableEq

noncomputable def VecBacking.capacity {p k} (h : WorkerHeap p) : VecBacking p k → Option Usize
  | .empty => some 0#usize
  | .allocated id => h.read ⟨.allocation, id, .vector k⟩

theorem VecBacking.capacity_allocated {p} (k : ArenaVector) (h : WorkerHeap p) (capacity : Usize) :
    let (id, updated) := h.allocate .allocation (.vector k) capacity
    (VecBacking.allocated (k := k) id).capacity updated = some capacity :=
  Heap.read_allocated h .allocation (.vector k) capacity

inductive CapacityOp (p : Nat) where
  | allocate (k : ArenaVector) (capacity : Usize)
  | read {k : ArenaVector} (receiver : alloc.vec.Vec k.Element) (backing : VecBacking p k)

def CapacityOp.Reply {p} : CapacityOp p → Type
  | .allocate k _ => VecBacking p k
  | .read .. => Usize

noncomputable def CapacityOp.step {p} (h : WorkerHeap p) :
    (op : CapacityOp p) → Option (op.Reply × WorkerHeap p)
  | .allocate k capacity => do
    guard (capacity.val > 0)
    let (id, updated) := h.allocate .allocation (.vector k) capacity
    return (.allocated id, updated)
  | .read receiver backing => do
    let cap ← backing.capacity h
    guard (receiver.val.length ≤ cap.val)
    return (cap, h)

/-- The two reads in the empty-destination branch, in generated order. -/
def emptyAppendFromReads {T : Type} (base : storage.Base T) (tail : alloc.vec.Vec T)
    (tailRead baseRead : Result Usize) : Result (storage.Base T × alloc.vec.Vec T) := do
  let tailCapacity ← tailRead
  let baseCapacity ← baseRead
  if tailCapacity >= baseCapacity then
    let (values, rest) := core.mem.swap base.values tail
    ok (⟨values, Usize.wrapping_add base.len (alloc.vec.Vec.len tail), none⟩, rest)
  else
    let (values, rest) ← alloc.vec.Vec.append alloc.alloc.Global base.values tail
    ok (⟨values, Usize.wrapping_add base.len (alloc.vec.Vec.len tail), none⟩, rest)

theorem emptyAppendFromReads_extracted {T : Type} (base : storage.Base T) (tail : alloc.vec.Vec T)
    (flat : base.flat = none) (empty : base.values.val = []) :
    storage.Base.append base tail = emptyAppendFromReads base tail
      (alloc.vec.Vec.capacity alloc.alloc.Global tail) (alloc.vec.Vec.capacity alloc.alloc.Global base.values) := by
  unfold storage.Base.append emptyAppendFromReads
  simp only [flat, bind_ok, lift, uncurry_apply_pair, alloc.vec.Vec.is_empty, empty, List.isEmpty_nil, ↓reduceIte]

noncomputable def VecBacking.appendEmpty {p k} (h : WorkerHeap p)
    (base tail : VecBacking p k) : Option (VecBacking p k × VecBacking p k) := do
  let tailCap ← tail.capacity h
  let baseCap ← base.capacity h
  return if tailCap >= baseCap then (tail, base) else (base, tail)

/-- The tail supplies every element. Swapping exchanges both backing IDs; appending into the
larger empty destination keeps both buffers. That destination can hold the tail without growing. -/
theorem arena_empty_append {p k} (h : WorkerHeap p) (base : storage.Base k.Element) (tail : alloc.vec.Vec k.Element)
    (baseBacking tailBacking : VecBacking p k) (baseCap tailCap : Usize)
    (baseRead : baseBacking.capacity h = some baseCap) (tailRead : tailBacking.capacity h = some tailCap)
    (empty : base.values.val = []) (fits : tail.val.length ≤ tailCap.val) :
    ∃ (dest rest : VecBacking p k) (newBaseCap newTailCap : Usize),
      emptyAppendFromReads base tail (ok tailCap) (ok baseCap) =
        ok (⟨tail, Usize.wrapping_add base.len (alloc.vec.Vec.len tail), none⟩, base.values) ∧
      VecBacking.appendEmpty h baseBacking tailBacking = some (dest, rest) ∧
      dest.capacity h = some newBaseCap ∧ rest.capacity h = some newTailCap ∧
      (if tailCap >= baseCap then dest = tailBacking ∧ rest = baseBacking
       else dest = baseBacking ∧ rest = tailBacking ∧ tail.val.length ≤ baseCap.val) := by
  have append : alloc.vec.Vec.append alloc.alloc.Global base.values tail = ok (tail, base.values) := by
    unfold alloc.vec.Vec.append
    have size : base.values.val.length + tail.val.length ≤ Usize.max := by simp [empty]
    rw [dite_eq_left size]
    congr 1
    apply Prod.ext
    · exact alloc.vec.Vec.ext _ _ (by simp [empty])
    · exact alloc.vec.Vec.ext _ _ empty.symm
  have backing : VecBacking.appendEmpty h baseBacking tailBacking =
      some (if tailCap >= baseCap then (tailBacking, baseBacking) else (baseBacking, tailBacking)) := by
    unfold VecBacking.appendEmpty
    rw [tailRead]
    change (do let b ← baseBacking.capacity h; pure _) = _
    rw [baseRead]
    rfl
  by_cases swap : tailCap >= baseCap
  · refine ⟨tailBacking, baseBacking, tailCap, baseCap, ?_, ?_, tailRead, baseRead, by simp [swap]⟩
    · simp only [emptyAppendFromReads, bind_ok, ite_eq_left swap, core.mem.swap]
      rfl
    · simpa only [ite_eq_left swap] using backing
  · have below : tailCap.val < baseCap.val := Nat.lt_of_not_ge swap
    refine ⟨baseBacking, tailBacking, baseCap, tailCap, ?_, ?_, baseRead, tailRead,
      by simp [swap, Nat.le_trans fits (Nat.le_of_lt below)]⟩
    · simp only [emptyAppendFromReads, bind_ok, ite_eq_right swap, append]
      rfl
    · simpa only [ite_eq_right swap] using backing

end Leap.Host
