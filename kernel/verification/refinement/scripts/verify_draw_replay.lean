import LeapRefinement.Host.DrawHistory

/-! A parent returning the results of two calls to the same process counter. -/

open Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Aeneas.Std

namespace DrawControl

abbrev Readout := Generated.Reply DrawSite

def abi : ABI := ⟨Unit, Empty, Unit, fun _ => Unit, fun _ => Readout × Readout, fun _ _ _ => Unit⟩

inductive Parent where
  | first
  | second (x : Readout)
  | done (x y : Readout)

def parent (arg : Generated.Arg DrawSite) : Body (Readout × Readout) where
  Frame := Parent
  entry := .first
  next
    | .first => .read DrawSite arg .second
    | .second x => .read DrawSite arg (.done x)
    | .done x y => .done (x, y)

def code (arg : Generated.Arg DrawSite) : CodeTable abi
  | .abi _ _ => ⟨_, parent arg, fun r => r.1⟩
  | .site .draw_parse_transaction_Input_checkpoint a => drawEntryCode a
  | e => ⟨_, Body.lift (.fail .panic : Result e.Return), id⟩

abbrev lane : ResourceId 0 .lane := ⟨0⟩
abbrev owner : Activation 0 := ⟨lane, ⟨0⟩⟩
abbrev label (o : Observation abi 0) : Label abi 0 := ⟨owner, o⟩

def api : PublicOps abi 0 :=
  ⟨fun _ _ _ _ _ s => some s, fun _ _ _ _ _ _ s => some s, fun _ _ d => nomatch d⟩

def atom : AtomicExecution 0 :=
  AtomicExecution.fromInitial (fun pos => if pos < 8 then some ⟨lane, [], .other⟩ else none)
    (fun loc => match loc with | .never => some false | .allocated _ => none)

theorem atomic_order : atom.Consistent := by
  apply AtomicExecution.fromInitial_consistent rfl
  · intro i e found loc bit
    split at found <;> cases found
    exact fun eq => nomatch eq
  · intro i e found loc bit read
    split at found <;> cases found
    cases read
  · intro i j e found predecessor
    split at found <;> cases found
    cases predecessor

def heap : WorkerHeap 0 := (WorkerHeap.createLane Heap.empty).2

theorem read_lane : heap.read ⟨.lane, lane, .threadLocal⟩ =
    some ⟨ScopedLimits.initial 0, [], none⟩ :=
  Heap.read_allocated (s := workerCells 0) Heap.empty .lane .threadLocal _

noncomputable def state {arg : Generated.Arg DrawSite} (draws : DrawState 0) (next : Nat)
    (frames : List (Saved (code arg) 0)) : Resources (code arg) 0 :=
  ⟨(), ⟨heap, draws⟩, fun id => if id = lane then frames else [], next⟩

def parentFrame {arg : Generated.Arg DrawSite} (f : CursorState Parent) : Saved (code arg) 0 :=
  ⟨owner, none, .abi () (), f⟩

def leaf {arg : Generated.Arg DrawSite} (t : ResourceId 0 .invocation) (f : Option Readout) :
    Saved (code arg) 0 := ⟨⟨lane, t⟩, some owner, .site DrawSite arg, .running f⟩

def record (arg : Generated.Arg DrawSite) (ticket : Nat) (answer : Option UInt64) : DrawRecord 0 :=
  ⟨⟨lane, owner.ticket, ⟨ticket⟩, arg⟩, answer⟩

def value (x : Option UInt64) : Readout := x.map (fun v => ⟨v.toBitVec⟩)

private theorem edge {arg : Generated.Arg DrawSite} {hist : List (Label abi 0)} {o d d' n m fs gs}
    (bracket : BracketStep (code arg) owner n fs (label o).bracket m gs)
    (pub : PublicStep api hist (state d n fs) (label o) (state d' m gs))
    (physical : DrawAt d (label o) d')
    (effect : heapEffect heap (label o) hist.length = some (heap, []))
    (pos : hist.length < 8) (action : (label o).action = .other) :
    BoundaryStep api atom hist (state d n fs) (label o) (state d' m gs) := by
  refine ⟨pub, ⟨physical, ⟨[], effect, ?_⟩, ?_⟩,
    ⟨by simpa [Resources.activations, state] using bracket, ?_⟩⟩
  · simp [atom, AtomicExecution.fromInitial, pos, action, label, owner]
  · intro loc src bit atPoll
    change o = .poll loc src bit at atPoll
    subst o
    cases action
  · intro l away
    simp [Resources.activations, state, show l ≠ lane from away]

def transcript (arg : Generated.Arg DrawSite) (x y : Option UInt64) : List (Label abi 0) :=
  [label (.enterABI () ()), label (.beginSite ⟨1⟩ DrawSite arg), label (.draw ⟨1⟩ arg x),
   label (.returnSite (record arg 1 x).reply), label (.beginSite ⟨2⟩ DrawSite arg),
   label (.draw ⟨2⟩ arg y), label (.returnSite (record arg 2 y).reply),
   label (.leaveABI () () (value x, value y) ())]

def issued (d : DrawState 0) (r : DrawRecord 0) (next : UInt64) : DrawState 0 :=
  ⟨next, d.mark r false⟩

def returned (d : DrawState 0) (r : DrawRecord 0) : DrawState 0 :=
  { d with issued := d.mark r true }

private theorem delivered (arg : Generated.Arg DrawSite) (ticket : Nat) (x : Option UInt64) (d : DrawState 0)
    (pending : d.issued ⟨ticket⟩ = some (record arg ticket x, false)) :
    DrawAt d (label (.returnSite (record arg ticket x).reply)) (returned d (record arg ticket x)) := by
  cases x <;> exact DrawStep.returned pending

theorem two_draws (arg : Generated.Arg DrawSite) (staticRead : parse.transaction.CHECKPOINTS = .ok arg)
    (count next last : UInt64) (x y : Option UInt64)
    (one : drawCheckpoint count = (x, next)) (two : drawCheckpoint next = (y, last)) :
    let start : DrawState 0 := ⟨count, fun _ => none⟩
    ∃ final : DrawState 0, final.counter = last ∧ BoundaryReplay (code := code arg) api atom [] (state start 0 [])
      (transcript arg x y) (state final 3 []) := by
  intro start
  let r := record arg 1 x
  let u := record arg 2 y
  let d1 := issued start r next
  let d2 := returned d1 r
  let d3 := issued d2 u last
  let d4 := returned d3 u
  refine ⟨d4, rfl, ?_⟩
  unfold transcript
  let parent₀ := parentFrame (arg := arg) (.running .first)
  let wait₁ := parentFrame (arg := arg) (.waiting .first 1)
  let after₁ := parentFrame (arg := arg) (.running (.second (value x)))
  let wait₂ := parentFrame (arg := arg) (.waiting (.second (value x)) 2)
  let done_ := parentFrame (arg := arg) (.running (.done (value x) (value y)))
  refine .cons (edge (d' := start) (gs := [parent₀]) (.enter rfl) ?_ rfl ?_ (by simp) rfl) ?_
  · exact ⟨_, WorkerHeap.createLane_declaring Heap.empty, rfl⟩
  · simp [heapEffect, read_lane, label, owner, Option.bind]
  refine .cons (edge (d' := start) (gs := [leaf ⟨1⟩ none, wait₁])
    (.beginSite rfl rfl (.enter rfl (.stop _))) rfl rfl ?_ (by simp) rfl) ?_
  · simp [heapEffect, read_lane, label, owner, Option.bind]
  refine .cons (edge (d' := d1) (gs := [leaf ⟨1⟩ (some (value x)), wait₁])
    (.draw (drawEntry_consumes arg ⟨1⟩ x)) rfl (.linearize staticRead rfl one) ?_ (by simp) rfl) ?_
  · simp [heapEffect, read_lane, label, owner, Option.bind]
  refine .cons (edge (d' := d2) (gs := [after₁])
    (.returnSite ⟨_, .stop _, rfl⟩ (.leave rfl (.stop _))) rfl (delivered _ _ _ _ ?_) ?_ (by simp) rfl) ?_
  · simp [d1, issued, r, record, DrawState.mark]
  · simp [heapEffect, read_lane, label, owner, Option.bind, record, DrawRecord.reply, DrawSite]
  refine .cons (edge (d' := d2) (gs := [leaf ⟨2⟩ none, wait₂])
    (.beginSite rfl rfl (.enter rfl (.stop _))) rfl rfl ?_ (by simp) rfl) ?_
  · simp [heapEffect, read_lane, label, owner, Option.bind]
  refine .cons (edge (d' := d3) (gs := [leaf ⟨2⟩ (some (value y)), wait₂])
    (.draw (drawEntry_consumes arg ⟨2⟩ y)) rfl (.linearize staticRead ?_ two) ?_ (by simp) rfl) ?_
  · rfl
  · simp [heapEffect, read_lane, label, owner, Option.bind]
  refine .cons (edge (d' := d4) (gs := [done_])
    (.returnSite ⟨_, .stop _, rfl⟩ (.leave rfl (.stop _))) rfl (delivered _ _ _ _ ?_) ?_ (by simp) rfl) ?_
  · simp [d3, issued, u, record, DrawState.mark]
  · simp [heapEffect, read_lane, label, owner, Option.bind, record, DrawRecord.reply, DrawSite]
  refine .cons (edge (d' := d4) (gs := []) (.leave ⟨_, .stop _, rfl⟩) rfl rfl ?_ (by simp) rfl) (.nil _ _)
  · simp [heapEffect, read_lane, label, owner, Option.bind]

theorem successors (arg : Generated.Arg DrawSite) (read : parse.transaction.CHECKPOINTS = .ok arg) :
    ∃ final : DrawState 0, final.counter = 2 ∧ BoundaryReplay (code := code arg) api atom []
      (state (DrawState.initial 0) 0 []) (transcript arg (some 1) (some 2)) (state final 3 []) :=
  two_draws arg read 0 1 2 (some 1) (some 2) (by decide) (by decide)

abbrev lastCounter : UInt64 := UInt64.ofNat (UInt64.size - 1)

theorem exhausted (arg : Generated.Arg DrawSite) (read : parse.transaction.CHECKPOINTS = .ok arg) :
    ∃ final : DrawState 0, final.counter = lastCounter ∧ BoundaryReplay (code := code arg) api atom []
      (state ⟨lastCounter - 1, fun _ => none⟩ 0 []) (transcript arg (some lastCounter) none) (state final 3 []) :=
  two_draws arg read (lastCounter - 1) lastCounter lastCounter (some lastCounter) none (by decide) (by decide)

end DrawControl
