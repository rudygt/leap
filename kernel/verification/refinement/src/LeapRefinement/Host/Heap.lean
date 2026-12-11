module

public import LeapRefinement.Host.Cells

/-! Incarnation-indexed storage for the typed resource cells of a process. -/

@[expose] public section

namespace Leap.Host

/-- All representations of one resource kind share its fresh-ID counter. -/
structure CellSignature where
  Tag : IdKind → Type
  Value : {k : IdKind} → Tag k → Type

structure CellKey (p : Nat) (s : CellSignature) where
  kind : IdKind
  id : ResourceId p kind
  tag : s.Tag kind

structure Heap (p : Nat) (s : CellSignature) where
  entry : (k : IdKind) → ResourceId p k → Option ((t : s.Tag k) × s.Value t)
  next : IdKind → Nat

namespace Heap

variable {p : Nat} {s : CellSignature}

def empty : Heap p s := ⟨fun _ _ => none, fun _ => 0⟩

noncomputable def read (h : Heap p s) (key : CellKey p s) : Option (s.Value key.tag) := by
  classical
  exact do
    let ⟨tag, v⟩ ← h.entry key.kind key.id
    if eq : tag = key.tag then some (eq ▸ v) else none

def setEntry (h : Heap p s) (k : IdKind) (id : ResourceId p k)
    (value : Option ((t : s.Tag k) × s.Value t)) : Heap p s :=
  { h with entry := fun k' other =>
      if eq : k = k' then
        if id.serial = other.serial then eq ▸ value else h.entry k' other
      else h.entry k' other }

theorem setEntry_here (h : Heap p s) (k : IdKind) (id : ResourceId p k) (v) :
    (h.setEntry k id v).entry k id = v := by simp [setEntry]

theorem setEntry_away (h : Heap p s) (k : IdKind) (id : ResourceId p k) (v)
    (k' : IdKind) (other : ResourceId p k') (away : k ≠ k' ∨ id.serial ≠ other.serial) :
    (h.setEntry k id v).entry k' other = h.entry k' other := by
  rcases away with different | different <;> simp [setEntry, different]

def allocate (h : Heap p s) (k : IdKind) (t : s.Tag k) (v : s.Value t) :
    ResourceId p k × Heap p s :=
  let id : ResourceId p k := ⟨h.next k⟩
  let inserted := h.setEntry k id (some ⟨t, v⟩)
  (id, { inserted with next := fun k' => if k' = k then h.next k + 1 else h.next k' })

noncomputable def replace (h : Heap p s) (key : CellKey p s) (v : s.Value key.tag) :
    Option (Heap p s) := do
  let _ ← h.read key
  return h.setEntry key.kind key.id (some ⟨key.tag, v⟩)

noncomputable def remove (h : Heap p s) (key : CellKey p s) : Option (s.Value key.tag × Heap p s) := do
  let old ← h.read key
  return (old, h.setEntry key.kind key.id none)

def Fresh (h : Heap p s) : Prop :=
  ∀ k (id : ResourceId p k), h.next k ≤ id.serial → h.entry k id = none

theorem empty_fresh : (empty : Heap p s).Fresh := by intro _ _ _; rfl

theorem allocate_fresh {h : Heap p s} (fresh : h.Fresh) (k : IdKind) (t : s.Tag k) (v : s.Value t) :
    (h.allocate k t v).2.Fresh := by
  intro k' other high
  by_cases eq : k' = k
  · subst k'
    simp only [allocate, ↓reduceIte] at high
    apply Eq.trans (setEntry_away _ _ _ _ _ _ (.inr (by dsimp; omega)))
    exact fresh _ _ (by omega)
  · simp only [allocate, eq, ↓reduceIte] at high
    exact (setEntry_away _ _ _ _ _ _ (.inl (Ne.symm eq))).trans (fresh _ _ high)

theorem read_allocated (h : Heap p s) (k : IdKind) (t : s.Tag k) (v : s.Value t) :
    (h.allocate k t v).2.read ⟨k, (h.allocate k t v).1, t⟩ = some v := by
  simp [allocate, read, setEntry]

theorem read_after_replace {h updated : Heap p s} {key : CellKey p s} {v : s.Value key.tag}
    (step : h.replace key v = some updated) : updated.read key = some v := by
  classical
  unfold replace at step
  cases found : h.read key with
  | none => simp [found] at step
  | some old =>
    simp [found] at step
    subst updated
    simp [read, setEntry]

theorem read_after_replace_away {h updated : Heap p s} {key : CellKey p s} {v : s.Value key.tag}
    (step : h.replace key v = some updated) (other : CellKey p s)
    (away : key.kind ≠ other.kind ∨ key.id.serial ≠ other.id.serial) :
    updated.read other = h.read other := by
  classical
  unfold replace at step
  cases found : h.read key with
  | none => simp [found] at step
  | some old =>
    simp [found] at step
    subst updated
    unfold read
    rw [setEntry_away _ _ _ _ _ _ away]

theorem replace_fresh {h updated : Heap p s} {key : CellKey p s} {v : s.Value key.tag}
    (fresh : h.Fresh) (step : h.replace key v = some updated) : updated.Fresh := by
  classical
  unfold replace at step
  cases found : h.read key with
  | none => simp [found] at step
  | some old =>
    simp [found] at step
    subst updated
    intro k other high
    apply Eq.trans (setEntry_away _ _ _ _ _ _ ?_) (fresh _ _ high)
    by_cases eq : key.kind = k
    · subst k
      right
      intro serial
      have empty := fresh key.kind key.id (by simpa only [setEntry, serial] using high)
      simp [read, empty] at found
    · exact .inl eq

theorem remove_cells {h updated : Heap p s} {key : CellKey p s} {old : s.Value key.tag}
    (step : h.remove key = some (old, updated)) :
    h.read key = some old ∧ updated.read key = none ∧
    ∀ other : CellKey p s, key.kind ≠ other.kind ∨ key.id.serial ≠ other.id.serial →
      updated.read other = h.read other := by
  classical
  unfold remove at step
  cases found : h.read key with
  | none => simp [found] at step
  | some previous =>
    simp [found] at step
    obtain ⟨rfl, rfl⟩ := step
    refine ⟨rfl, by simp [read, setEntry], ?_⟩
    intro other away
    unfold read
    rw [setEntry_away _ _ _ _ _ _ away]

theorem remove_fresh {h updated : Heap p s} {key : CellKey p s} {old : s.Value key.tag}
    (fresh : h.Fresh) (step : h.remove key = some (old, updated)) : updated.Fresh := by
  classical
  unfold remove at step
  cases found : h.read key with
  | none => simp [found] at step
  | some previous =>
    simp [found] at step
    obtain ⟨_, rfl⟩ := step
    intro k other high
    by_cases eq : key.kind = k
    · subst k
      by_cases serial : key.id.serial = other.serial
      · simp [setEntry, serial]
      · exact (setEntry_away _ _ _ _ _ _ (.inr serial)).trans (fresh _ _ high)
    · exact (setEntry_away _ _ _ _ _ _ (.inl eq)).trans (fresh _ _ high)

end Heap
end Leap.Host
