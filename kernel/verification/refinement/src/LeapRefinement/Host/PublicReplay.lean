module

public import LeapRefinement.Host.ActivationReplay

/-! Public handle transitions on the same labels that advance the lane's stack and
resource cells. The ABI specialization supplies its handle table operations. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- An operation can refuse an invalid boundary by returning none. The prefix is
the chronological process log before this label, including the matching entry
of a returning invocation. -/
structure PublicOps (A : ABI) (p : Nat) where
  enter : List (Label A p) → Activation p → ScopedLimits p → (c : A.Call) →
    A.Args c → A.State → Option A.State
  leave : List (Label A p) → Activation p → (c : A.Call) → (args : A.Args c) →
    (ret : A.Return c) → A.Writeback c args ret → A.State → Option A.State
  drop : List (Label A p) → Activation p → A.Drop → A.State → Option A.State

/-- A caller enters under the scoped limits of its own lane. All other resource
events preserve the public handle table unless they carry an explicit drop or return. -/
def PublicStep {A p} {code : CodeTable A} (ops : PublicOps A p)
    (history : List (Label A p)) (s : Resources code p) (l : Label A p)
    (t : Resources code p) : Prop :=
  match l.observation with
  | .enterABI c a => ∃ limits, s.cells.heap.declaring l.activation.lane = some limits ∧
      ops.enter history l.activation limits c a s.public = some t.public
  | .leaveABI c a r out => ops.leave history l.activation c a r out s.public = some t.public
  | .dropPublic what => ops.drop history l.activation what s.public = some t.public
  | _ => t.public = s.public

/-- These projections have the same source, destination, label and log offset. -/
structure BoundaryStep {A p} {code : CodeTable A} (ops : PublicOps A p)
    (atom : AtomicExecution p) (history : List (Label A p))
    (s : Resources code p) (l : Label A p) (t : Resources code p) : Prop where
  publicEffect : PublicStep ops history s l t
  cells : CellStep atom history.length s.cells l t.cells
  stack : ActivationStep s.activations l t.activations

/-- Every step sees the actual prefix, including interleaved operations on other lanes. -/
inductive BoundaryReplay {A p} {code : CodeTable A} (ops : PublicOps A p)
    (atom : AtomicExecution p) : List (Label A p) → Resources code p →
      List (Label A p) → Resources code p → Prop where
  | nil (history state) : BoundaryReplay ops atom history state [] state
  | cons {history state label mid labels final} (head : BoundaryStep ops atom history state label mid)
      (tail : BoundaryReplay ops atom (history ++ [label]) mid labels final) :
      BoundaryReplay ops atom history state (label :: labels) final

namespace BoundaryReplay

variable {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p} {atom : AtomicExecution p}
    {history first later labels : List (Label A p)} {s t u : Resources code p}

theorem append (front : BoundaryReplay ops atom history s first t)
    (back : BoundaryReplay ops atom (history ++ first) t later u) :
    BoundaryReplay ops atom history s (first ++ later) u := by
  induction front with
  | nil => simpa using back
  | cons head _ ih => exact .cons head (ih (by simpa using back))

theorem split (run : BoundaryReplay ops atom history s (first ++ later) u) :
    ∃ t, BoundaryReplay ops atom history s first t ∧
      BoundaryReplay ops atom (history ++ first) t later u := by
  induction first generalizing history s with
  | nil => exact ⟨s, .nil _ _, by simpa using run⟩
  | cons label first ih =>
    cases run with
    | cons head tail =>
      obtain ⟨mid, before, after⟩ := ih tail
      exact ⟨mid, .cons head before, by simpa using after⟩

theorem stepAt {label : Label A p} (run : BoundaryReplay ops atom history s (first ++ label :: later) u) :
    ∃ before after, BoundaryReplay ops atom history s first before ∧
      BoundaryStep ops atom (history ++ first) before label after ∧
      BoundaryReplay ops atom ((history ++ first) ++ [label]) after later u := by
  obtain ⟨before, front, back⟩ := run.split
  cases back with
  | cons step tail => exact ⟨_, _, front, step, tail⟩

theorem cells (run : BoundaryReplay ops atom history s labels t) :
    CellReplay atom history.length s.cells labels t.cells := by
  induction run with
  | nil => exact .nil _ _
  | cons head _ ih => exact .cons head.cells (by simpa using ih)

theorem activations (run : BoundaryReplay ops atom history s labels t) :
    ActivationReplay s.activations labels t.activations := by
  induction run with
  | nil => exact .nil _
  | cons head _ ih => exact .cons head.stack ih

theorem draws (run : BoundaryReplay ops atom history s labels t) :
    DrawReplay s.cells.draws (labels.map Label.drawEvent) t.cells.draws :=
  run.cells.drawReplay

end BoundaryReplay

end Leap.Host.Occurrence
