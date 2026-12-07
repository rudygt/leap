module

public import LeapRefinement.Host.PublicReplay

/-! Extending the atomic execution preserves the resource replay of its recorded prefix. -/

@[expose] public section

namespace Leap.Host.Occurrence

theorem CellReplay.atomicEvent {A p atom start s t} {labels : List (Label A p)}
    (run : CellReplay atom start s labels t) {i l} (atLabel : labels[i]? = some l) :
    ∃ predecessors, atom.event (start + i) = some ⟨l.activation.lane, predecessors, l.action⟩ := by
  induction run generalizing i with
  | nil => simp at atLabel
  | @cons pos s hd mid ls t head _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj atLabel
      obtain ⟨predecessors, _, event⟩ := head.heapAndAtomic
      exact ⟨predecessors, by simpa using event⟩
    | succ i =>
      obtain ⟨predecessors, event⟩ := ih (i := i) atLabel
      exact ⟨predecessors, by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using event⟩

/-- Each position in the chronological prefix has one atomic event, including positions
with no atomic action. Its synchronization predecessors come from the actual cell step. -/
theorem BoundaryReplay.atomic_prefix {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t labels} (run : BoundaryReplay (code := code) ops atom [] s labels t) :
    ∃ events : List (AtomicEvent p), events.length = labels.length ∧ atom.Covers events := by
  classical
  have found (i : Fin labels.length) : ∃ event, atom.event i.val = some event := by
    obtain ⟨_, event⟩ := run.cells.atomicEvent (List.getElem?_eq_getElem i.isLt)
    exact ⟨_, by simpa using event⟩
  let events := List.ofFn (fun i : Fin labels.length => (found i).choose)
  refine ⟨events, List.length_ofFn, ?_⟩
  intro i
  have bound : i.val < labels.length := by simpa [events] using i.isLt
  simpa [events] using (found ⟨i.val, bound⟩).choose_spec

theorem atomic_prefix_unique {p : Nat} {atom : AtomicExecution p}
    {xs ys : List (AtomicEvent p)} (length : xs.length = ys.length)
    (left : atom.Covers xs) (right : atom.Covers ys) : xs = ys := by
  apply List.ext_getElem length
  intro i hi hj
  exact Option.some.inj ((left ⟨i, hi⟩).symm.trans (right ⟨i, hj⟩))

private theorem transport_segment {A p} {code : CodeTable A} {ops : PublicOps A p}
    {earlier later : AtomicExecution p} {history s ls t}
    (run : BoundaryReplay (code := code) ops earlier history s ls t)
    {events : List (AtomicEvent p)} (covered : earlier.Covers events)
    (extension : later.ExtendsOn earlier events) (bound : history.length + ls.length ≤ events.length) :
    BoundaryReplay ops later history s ls t := by
  induction run with
  | nil => exact .nil _ _
  | @cons history s l mid labels t head _ ih =>
    have inside : history.length < events.length := by simp only [List.length_cons] at bound; omega
    let i : Fin events.length := ⟨history.length, inside⟩
    obtain ⟨preds, effect, old⟩ := head.cells.heapAndAtomic
    have same : events[i] = ⟨l.activation.lane, preds, l.action⟩ := Option.some.inj ((covered i).symm.trans old)
    have new := (extension.covers i).trans (congrArg some same)
    refine .cons ⟨head.publicEffect, ⟨head.cells.draw, ⟨preds, effect, new⟩, ?_⟩, head.stack⟩ (ih ?_)
    · intro loc src bit poll
      have read : events[i].action = .read loc bit := by rw [same]; simp [Label.action, poll]
      exact (extension.source i loc bit read).trans (head.cells.readSource loc src bit poll)
    · simpa [Nat.add_assoc, Nat.add_comm 1 labels.length] using bound

/-- The extension uses the same predecessor lists and the same reads-from sources at
recorded polls. It can therefore replay the prefix through exactly the same states. -/
theorem BoundaryReplay.extend_atomic {A p} {code : CodeTable A} {ops : PublicOps A p}
    {earlier later : AtomicExecution p} {s ls t} {events : List (AtomicEvent p)}
    (run : BoundaryReplay (code := code) ops earlier [] s ls t)
    (length : events.length = ls.length) (covered : earlier.Covers events)
    (extension : later.ExtendsOn earlier events) :
    BoundaryReplay ops later [] s ls t :=
  transport_segment run covered extension (by simp [length])

/-- A boundary continuation can use an extended atomic witness while preserving the
public, cell and stack states reached by the earlier prefix. -/
theorem BoundaryReplay.append_extension {A p} {code : CodeTable A} {ops : PublicOps A p}
    {earlier later : AtomicExecution p} {s prior mid span t} {events : List (AtomicEvent p)}
    (front : BoundaryReplay (code := code) ops earlier [] s prior mid)
    (length : events.length = prior.length) (covered : earlier.Covers events)
    (extension : later.ExtendsOn earlier events) (back : BoundaryReplay ops later prior mid span t) :
    BoundaryReplay ops later [] s (prior ++ span) t :=
  (front.extend_atomic length covered extension).append (by simpa using back)

end Leap.Host.Occurrence
