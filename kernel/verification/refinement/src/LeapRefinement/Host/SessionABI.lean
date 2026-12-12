module

public import LeapRefinement.Host.Boundary
public import LeapRefinement.Host.Occurrence

/-! Entry arguments and returned writebacks for session calls in the common log.
The call tag carries the public handles and operands. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas.Std Kernel

def SessionArgs : Call → Type
  | .newInput _ => Unit
  | .strName _ _ s => Subtype (fun _ : parse.Input => s.toUTF8.size ≤ Usize.max)
  | .whnfUnder _ ps _ _ | .inferUnder _ ps _ _ | .defEqUnder _ ps _ _ _ =>
    Subtype (fun _ : parse.Input => ps.length ≤ Usize.max)
  | .commitCp .. | .rollbackCp .. => parse.Input × parse.transaction.Checkpoint
  | .numName .. | .level .. | .node .. | .declare .. | .flush .. | .checkpoint ..
    | .inspect .. | .viewOp .. | .releaseMem .. | .takeRelease .. => parse.Input

def SessionWriteback (c : Call) (_args : SessionArgs c) (_ret : CallReturn c) : Type :=
  match c with
  | .inspect .. => Unit
  | .checkpoint .. => parse.Input × core.result.Result parse.transaction.Checkpoint KernelError
  | .newInput .. | .strName .. | .numName .. | .level .. | .node .. | .declare ..
    | .flush .. | .commitCp .. | .rollbackCp .. | .whnfUnder .. | .inferUnder ..
    | .defEqUnder .. | .viewOp .. | .releaseMem .. | .takeRelease .. => parse.Input

def sessionArmWitness : (c : Call) → (a : SessionArgs c) → (r : CallReturn c) →
    SessionWriteback c a r → ArmWitness c
  | .newInput _, _, _, x => x
  | .strName .., a, _, x => ⟨(a.val, x), a.property⟩
  | .whnfUnder .., a, _, x => ⟨(a.val, x), a.property⟩
  | .inferUnder .., a, _, x => ⟨(a.val, x), a.property⟩
  | .defEqUnder .., a, _, x => ⟨(a.val, x), a.property⟩
  | .commitCp .., (input, token), _, x => (input, x, token)
  | .rollbackCp .., (input, token), _, x => (input, x, token)
  | .checkpoint .., input, _, (x, raw) => (input, x, raw)
  | .inspect .., input, _, _ => input
  | .numName .., a, _, x | .level .., a, _, x | .node .., a, _, x
    | .declare .., a, _, x | .flush .., a, _, x | .viewOp .., a, _, x
    | .releaseMem .., a, _, x | .takeRelease .., a, _, x => (a, x)

inductive SessionDrop where
  | input (id : InputId)
  | token (id : TokenId)

def sessionABI : Leap.Host.Occurrence.ABI :=
  ⟨HostState, SessionDrop, Call, SessionArgs, CallReturn, SessionWriteback⟩

/-- The factorization retains each original input lookup, returned receiver and raw token verdict. -/
theorem sessionArmWitness_surjective (c : Call) (r : CallReturn c) (w : ArmWitness c) :
    ∃ (a : SessionArgs c) (out : SessionWriteback c a r), sessionArmWitness c a r out = w := by
  cases c <;> first
    | exact ⟨(), w, rfl⟩
    | exact ⟨w, (), rfl⟩
    | exact ⟨⟨w.val.1, w.property⟩, w.val.2, rfl⟩
    | exact ⟨(w.1, w.2.2), w.2.1, rfl⟩
    | exact ⟨w.1, w.2, rfl⟩

/-- Resolve public handles at entry, including borrowed or moved checkpoint arguments. -/
noncomputable def sessionArgsAt (st : HostState) : (c : Call) → Option (SessionArgs c)
  | .newInput _ => some ()
  | .strName i _ s => do
    let x ← st.inputs i
    if h : s.toUTF8.size ≤ Usize.max then some ⟨x, h⟩ else none
  | .whnfUnder i ps _ _ | .inferUnder i ps _ _ | .defEqUnder i ps _ _ _ => do
    let x ← st.inputs i
    if h : ps.length ≤ Usize.max then some ⟨x, h⟩ else none
  | .commitCp i t | .rollbackCp i t => do
    let x ← st.inputs i
    let token ← st.tokens t
    some (x, token)
  | .numName i .. | .level i .. | .node i .. | .declare i .. | .flush i
    | .checkpoint i | .inspect i .. | .viewOp i .. | .releaseMem i | .takeRelease i => st.inputs i

theorem RetainedFrame.sessionArgsAt {ev : CallEvent} (args : SessionArgs ev.call)
    (out : SessionWriteback ev.call args ev.ret)
    (h : RetainedFrame ev (sessionArmWitness ev.call args ev.ret out)) :
    sessionArgsAt ev.pre ev.call = some args := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  cases c <;> dsimp only at args out h ⊢
  all_goals try first | rfl | exact h.1
  all_goals simp only [Leap.EndStatement.sessionArgsAt]
  all_goals rw [h.1]
  case commitCp | rollbackCp => simp only [h.2.1]; rfl
  all_goals
    cases args with
    | mk x hx => simp only [dite_eq_left hx]; rfl

end Leap.EndStatement
