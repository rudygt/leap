module

public import LeapRefinement.Host.WorkerResources

/-! Typed allocation and borrow operations on the process heap. -/

@[expose] public section

namespace Leap.Host

inductive ArcOp (p : Nat) where
  | new (k : OpeningArc) (value : k.Value)
  | issue {k : OpeningArc} (owner : ArcHandle p k .strong) (role : ArcRole)
  | release {k : OpeningArc} {role : ArcRole} (handle : ArcHandle p k role)
  | getMut {k : OpeningArc} (owner : ArcHandle p k .strong)
  | writeBack {k : OpeningArc} (owner : ArcHandle p k .strong) (borrowPos : Nat) (value : k.Value)

def ArcOp.Reply {p : Nat} : ArcOp p → Type
  | .new k _ => ArcHandle p k .strong
  | .issue (k := k) _ role => ArcHandle p k role
  | .release .. | .writeBack .. => Unit
  | .getMut (k := k) _ => Option k.Value

def ArcHandle.key {p k role} (handle : ArcHandle p k role) : CellKey p (workerCells p) :=
  ⟨.allocation, handle.allocation, .arc k⟩

noncomputable def ArcOp.step {p} (lane : ResourceId p .lane) (ticket : ResourceId p .invocation)
    (pos : Nat) (h : WorkerHeap p) :
    (op : ArcOp p) → Option (op.Reply × WorkerHeap p)
  | .new k value => do
    let (id, updated) := h.allocate .allocation (.arc k) (ArcCell.fresh value)
    return (⟨id, 0⟩, updated)
  | .issue owner role => do
    let cell ← h.read owner.key
    let (serial, next) ← cell.issue owner.serial role
    let updated ← h.replace owner.key next
    return (⟨owner.allocation, serial⟩, updated)
  | .release (role := role) handle => do
    let cell ← h.read handle.key
    let next ← cell.release role handle.serial
    match next with
    | none =>
      let (_, updated) ← h.remove handle.key
      return ((), updated)
    | some next =>
      let updated ← h.replace handle.key next
      return ((), updated)
  | .getMut owner => do
    let cell ← h.read owner.key
    let (reply, held) ← cell.getMut owner.serial ⟨lane, ticket, pos⟩
    match reply with
    | none => return (none, h)
    | some value =>
      let updated ← h.replace owner.key held
      return (some value, updated)
  | .writeBack owner borrowPos value => do
    guard (borrowPos < pos)
    let cell ← h.read owner.key
    let released ← cell.writeBack owner.serial ⟨lane, ticket, borrowPos⟩ value
    let updated ← h.replace owner.key released
    return ((), updated)

/-- The first owner of a newly allocated cell can borrow and write it. The
writeback changes exactly this cell, including when another cell has equal contents. -/
theorem ArcOp.fresh_borrow_write {p} (k : OpeningArc) (h : WorkerHeap p) (v w : k.Value)
    (lane : ResourceId p .lane) (ticket : ResourceId p .invocation) (pos endPos : Nat)
    (later : pos < endPos) :
    ∃ (owner : ArcHandle p k .strong) (allocated held final : WorkerHeap p),
      (ArcOp.new k v).step lane ticket pos h = some (owner, allocated) ∧
      (ArcOp.getMut owner).step lane ticket (pos + 1) allocated = some (some v, held) ∧
      (ArcOp.writeBack owner (pos + 1) w).step lane ticket (endPos + 1) held = some ((), final) ∧
      final.read owner.key = some (ArcCell.fresh w) ∧
      ∀ key : CellKey p (workerCells p), key.kind ≠ .allocation ∨ key.id.serial ≠ owner.allocation.serial →
        final.read key = allocated.read key := by
  let owner : ArcHandle p k .strong := ⟨⟨h.next .allocation⟩, 0⟩
  let allocated := (h.allocate .allocation (.arc k) (ArcCell.fresh v)).2
  have found : allocated.read owner.key = some (ArcCell.fresh v) :=
    Heap.read_allocated h .allocation (.arc k) _
  let loan : ArcBorrow p := ⟨lane, ticket, pos + 1⟩
  let cell : ArcCell p k.Value := { ArcCell.fresh (p := p) v with borrowedAt := some loan }
  let held := allocated.setEntry .allocation owner.allocation (some ⟨.arc k, cell⟩)
  have update : allocated.replace owner.key cell = some held := by
    simp only [Heap.replace, found]; rfl
  have locked := Heap.read_after_replace update
  let final := held.setEntry .allocation owner.allocation (some ⟨.arc k, ArcCell.fresh w⟩)
  have write : held.replace owner.key (ArcCell.fresh w) = some final := by
    simp only [Heap.replace, locked]; rfl
  refine ⟨owner, allocated, held, final, rfl, ?_, ?_, Heap.read_after_replace write, ?_⟩
  · have get := ArcCell.fresh_getMut v loan
    change (ArcCell.fresh v).getMut owner.serial ⟨lane, ticket, pos + 1⟩ = some (some v, cell) at get
    simp [ArcOp.step, found, get, update, Option.bind]
    rfl
  · have commit := ArcCell.fresh_writeBack v w loan
    change cell.writeBack owner.serial ⟨lane, ticket, pos + 1⟩ w = some (ArcCell.fresh w) at commit
    simp [ArcOp.step, guard, later, locked, commit, write, Option.bind]
    rfl
  · intro key away
    have separate : owner.key.kind ≠ key.kind ∨ owner.key.id.serial ≠ key.id.serial :=
      away.elim (fun h => .inl (Ne.symm h)) (fun h => .inr (Ne.symm h))
    exact (Heap.read_after_replace_away write key separate).trans
      (Heap.read_after_replace_away update key separate)

theorem ArcOp.new_distinct {p k} (h : WorkerHeap p) (v : k.Value)
    (lane : ResourceId p .lane) (ticket : ResourceId p .invocation) (pos : Nat)
    {first second h₁ h₂}
    (one : (ArcOp.new k v).step lane ticket pos h = some (first, h₁))
    (two : (ArcOp.new k v).step lane ticket (pos + 1) h₁ = some (second, h₂)) :
    first.allocation ≠ second.allocation := by
  cases Option.some.inj one
  cases Option.some.inj two
  intro same
  have serial := congrArg ResourceId.serial same
  change h.next .allocation = (h.allocate .allocation (.arc k) (ArcCell.fresh v)).2.next .allocation at serial
  simp [Heap.allocate] at serial

end Leap.Host
