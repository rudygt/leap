module

public import LeapRefinement.Host.BodyPrefix

/-! Replay of the checkpoint, FIFO, mutex, slot, scope, pool and flag components of a
common log. The synchronization edges for a lock acquisition and a receive come
from the actual cell operation at that position. -/

@[expose] public section

namespace Leap.Host.Occurrence

structure CellState (p : Nat) where
  heap : WorkerHeap p
  draws : DrawState p

/-- Only the linearization and its matched return change the checkpoint component. -/
def DrawAt {A p} (s : DrawState p) (l : Label A p) (t : DrawState p) : Prop :=
  match l.drawEvent with
  | none => t = s
  | some e => DrawStep s e t

/-- A fixed label determines the visible atomic action at this position. -/
def Label.action {A p} (l : Label A p) : AtomicAction p :=
  match l.observation with
  | .flagWrite id bit => .write (.allocated id) bit
  | .poll flag _ bit => .read flag bit
  | _ => .other

/-- The queued declaration copies the limits and the flag location of the executing lane. -/
def DeclaringReply {p : Nat} (tls : ThreadLocal p) (reply : Kernel.limits.Limits) : Prop :=
  reply.heartbeats = tls.limits.heartbeats ∧ reply.max_rec_depth = tls.limits.depth ∧
    AtomicExecution.TokenAt tls.limits.cancel reply.cancel

/-- The selected pass token names an existing flag, or the immutable never location. -/
noncomputable def passLocation {p : Nat} (h : WorkerHeap p) : KernelModel.PollToken → Option Unit
  | .never => some ()
  | .atLoc loc _ _ => h.requireFlag (.allocated ⟨loc⟩)

/-- Replay the named heap cells. Invocation brackets and checkpoint events leave
these cells alone; the draw and activation components check them separately. -/
noncomputable def heapEffect {A p} (h : WorkerHeap p) (l : Label A p) (pos : Nat) :
    Option (WorkerHeap p × List Nat) := by
  classical
  exact do
    let lane := l.activation.lane
    let tls ← h.read ⟨.lane, lane, .threadLocal⟩
    match l.observation with
    | .worker op answer =>
      let effect ← op.step lane l.activation.ticket pos h
      guard (effect.reply = answer)
      return (effect.heap, effect.synchronizedFrom)
    | .pushScope heart depth flag guardId =>
      let (id, updated) ← h.scopePush lane heart depth flag
      guard (id = guardId)
      return (updated, [])
    | .popScope guardId =>
      let updated ← h.scopePop lane guardId
      return (updated, [])
    | .bindPool pool =>
      let updated ← h.bindPool lane pool
      return (updated, [])
    | .flagWrite id bit =>
      let updated ← h.replace ⟨.flag, id, .externalFlag⟩ bit
      return (updated, [])
    | .poll (.allocated id) _ _ =>
      let _ ← h.read ⟨.flag, id, .externalFlag⟩
      return (h, [])
    | .returnSite ⟨.declaring_parse_Input_install, _, value, _⟩ =>
      guard (DeclaringReply tls value)
      return (h, [])
    | .returnSite ⟨.pass_check_check_declaration_loop, captured, token, _⟩ =>
      guard (captured.StartsAt token)
      passLocation h token
      return (h, [])
    | .poll .never .. | .dropPublic .. | .enterABI .. | .leaveABI .. | .beginSite ..
      | .returnSite .. | .draw .. => return (h, [])

structure CellStep {A p} (atom : AtomicExecution p) (pos : Nat)
    (s : CellState p) (l : Label A p) (t : CellState p) : Prop where
  draw : DrawAt s.draws l t.draws
  heapAndAtomic : ∃ predecessors, heapEffect s.heap l pos = some (t.heap, predecessors) ∧
    atom.event pos = some ⟨l.activation.lane, predecessors, l.action⟩
  readSource : ∀ loc src bit, l.observation = .poll loc src bit → atom.source pos = src

/-- The allocated, borrowed or updated Arc cell is the one named by the
operation at this process position and activation. -/
theorem heapEffect_arc_iff {A p pos h after predecessors} {owner : Activation p}
    {op : ArcOp p} {reply : op.Reply} :
    heapEffect h (⟨owner, .worker (.arc op) reply⟩ : Label A p) pos = some (after, predecessors) ↔
      (∃ tls, h.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls) ∧
      op.step owner.lane owner.ticket pos h = some (reply, after) ∧ predecessors = [] := by
  classical
  cases lookup : h.read ⟨.lane, owner.lane, .threadLocal⟩ with
  | none => simp [heapEffect, lookup, Option.bind]
  | some tls =>
    cases physical : op.step owner.lane owner.ticket pos h with
    | none => simp [heapEffect, lookup, WorkerOp.step, physical, Option.bind]
    | some result =>
      obtain ⟨r, updated⟩ := result
      simp only [heapEffect, lookup, WorkerOp.step, physical]
      change (guard (r = reply) >>= fun _ : Unit => some (updated, [])) = some (after, predecessors) ↔ _
      by_cases same : r = reply
      · subst r
        simp [guard, eq_comm]
      · simp [guard, same]

theorem heapEffect_capacity_iff {A p pos h after predecessors} {owner : Activation p}
    {op : CapacityOp p} {reply : op.Reply} :
    heapEffect h (⟨owner, .worker (.capacity op) reply⟩ : Label A p) pos = some (after, predecessors) ↔
      (∃ tls, h.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls) ∧
      op.step h = some (reply, after) ∧ predecessors = [] := by
  classical
  cases lookup : h.read ⟨.lane, owner.lane, .threadLocal⟩ with
  | none => simp [heapEffect, lookup, Option.bind]
  | some tls =>
    cases physical : op.step h with
    | none => simp [heapEffect, lookup, WorkerOp.step, physical, Option.bind]
    | some result =>
      obtain ⟨r, updated⟩ := result
      simp only [heapEffect, lookup, WorkerOp.step, physical]
      change (guard (r = reply) >>= fun _ : Unit => some (updated, [])) = some (after, predecessors) ↔ _
      by_cases same : r = reply
      · subst r
        simp [guard, eq_comm]
      · simp [guard, same]

theorem heapEffect_declaring_iff {A p pos h after predecessors} {owner : Activation p} {v ticket} :
    heapEffect h (⟨owner, .returnSite ⟨.declaring_parse_Input_install, (), v, ticket⟩⟩ : Label A p) pos =
        some (after, predecessors) ↔
      ∃ tls, h.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls ∧
        DeclaringReply tls v ∧ h = after ∧ predecessors = [] := by
  classical
  cases lookup : h.read ⟨.lane, owner.lane, .threadLocal⟩ with
  | none => simp [heapEffect, lookup, Option.bind]
  | some tls =>
    by_cases valid : DeclaringReply tls v <;> simp [heapEffect, lookup, Option.bind, guard, valid, eq_comm]

theorem CellStep.declaring_return {A p atom pos s t} {owner : Activation p} {v ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.declaring_parse_Input_install, (), v, ticket⟩⟩ t) :
    ∃ tls, s.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls ∧ DeclaringReply tls v := by
  obtain ⟨_, effect, _⟩ := h.heapAndAtomic
  obtain ⟨tls, present, valid, _, _⟩ := heapEffect_declaring_iff.mp effect
  exact ⟨tls, present, valid⟩

theorem heapEffect_pass_iff {A p pos h after predecessors} {owner : Activation p} {captured token ticket} :
    heapEffect h (⟨owner, .returnSite ⟨.pass_check_check_declaration_loop, captured, token, ticket⟩⟩ :
        Label A p) pos = some (after, predecessors) ↔
      (∃ tls, h.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls) ∧ captured.StartsAt token ∧
        passLocation h token = some () ∧ h = after ∧ predecessors = [] := by
  classical
  cases lookup : h.read ⟨.lane, owner.lane, .threadLocal⟩ with
  | none => simp [heapEffect, lookup, Option.bind]
  | some tls =>
    by_cases valid : captured.StartsAt token <;> cases live : passLocation h token <;>
      simp [heapEffect, lookup, Option.bind, guard, valid, live, eq_comm]

theorem CellStep.pass_return {A p atom pos s t} {owner : Activation p} {captured token ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.pass_check_check_declaration_loop, captured, token, ticket⟩⟩ t) :
    captured.StartsAt token := by
  obtain ⟨_, effect, _⟩ := h.heapAndAtomic
  exact (heapEffect_pass_iff.mp effect).2.1

inductive CellReplay {A p} (atom : AtomicExecution p) :
    Nat → CellState p → List (Label A p) → CellState p → Prop where
  | nil (pos s) : CellReplay atom pos s [] s
  | cons {pos s l t ls u} : CellStep atom pos s l t → CellReplay atom (pos+1) t ls u →
      CellReplay atom pos s (l :: ls) u

theorem CellReplay.drawReplay {A p atom pos s t} {ls : List (Label A p)}
    (h : CellReplay atom pos s ls t) : DrawReplay s.draws (ls.map Label.drawEvent) t.draws := by
  induction h with
  | nil => exact .nil _
  | @cons pos s l t ls u step _ tail =>
    have d := step.draw
    cases e : l.drawEvent with
    | none =>
      have same : t.draws = s.draws := by simpa [DrawAt, e] using d
      simpa only [List.map_cons, e, same] using DrawReplay.skip (same ▸ tail)
    | some event =>
      have one : DrawStep s.draws event t.draws := by simpa [DrawAt, e] using d
      simpa only [List.map_cons, e] using DrawReplay.cons one tail

end Leap.Host.Occurrence
