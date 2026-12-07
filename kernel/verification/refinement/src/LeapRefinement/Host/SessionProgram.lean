module

public import LeapRefinement.Host.CheckpointBody
public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.SessionABI

/-! Entry programs for public session calls. The program and its operands are fixed at
entry. The observed return and mutable writeback supply the result checked at exit. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

noncomputable def sessionEntryCode (c : Call) (args : SessionArgs c) :
    EntryCode (Entry.abi (A := sessionABI) c args) := by
  cases c with
  | newInput threads =>
    exact ⟨_, (inputNewBody threads).body, fun p => p.2⟩
  | strName _ pfx s =>
    exact ⟨_, Body.lift (parse.Input.str_name args.val pfx (stringToStr s args.property)),
      fun p => (p.1, p.2)⟩
  | numName _ pfx k => exact ⟨_, Body.lift (parse.Input.num_name args pfx k), fun p => (p.1, p.2)⟩
  | level _ u => exact ⟨_, Body.lift (parse.Input.level args u), fun p => (p.1, p.2)⟩
  | node _ e => exact ⟨_, Body.lift (parse.Input.node args e), fun p => (p.1, p.2)⟩
  | declare _ d => exact ⟨_, (declareProgram args d).body, fun p => (p.1, p.2)⟩
  | flush _ => exact ⟨_, (flushProgram args).body, fun p => (p.1, p.2)⟩
  | checkpoint _ => exact ⟨_, (checkpointProgram args).body, fun p => (p.2.2, p.2.1)⟩
  | commitCp _ _ => exact ⟨_, (commitProgram args.1 args.2).body, fun p => (p.1, p.2)⟩
  | rollbackCp _ _ => exact ⟨_, (rollbackProgram args.1 args.2).body, fun p => (p.1, p.2)⟩
  | whnfUnder _ params e n =>
    exact ⟨_, (whnfProgram args.val (listToVec params args.property) e n).body, fun p => (p.1, p.2)⟩
  | inferUnder _ params e n =>
    exact ⟨_, (inferProgram args.val (listToVec params args.property) e n).body, fun p => (p.1, p.2)⟩
  | defEqUnder _ params a b n =>
    exact ⟨_, (defEqProgram args.val (listToVec params args.property) a b n).body, fun p => (p.1, p.2)⟩
  | inspect _ op => exact ⟨_, Body.lift (op.run args), fun p => p.1⟩
  | viewOp _ op => exact ⟨_, Body.lift (op.run args), fun p => (p.1, p.2)⟩
  | releaseMem _ => exact ⟨_, Body.lift (parse.Input.release_checking_memory args), fun p => (p.1, p.2)⟩
  | takeRelease _ => exact ⟨_, Body.lift (parse.Input.take_large_checking_release args), fun p => (p.1, p.2)⟩

/-- All session entries preserve the original arm equation on every cursor and suffix. -/
theorem sessionEntry_eval_iff (ev : CallEvent) (args : SessionArgs ev.call)
    (out : SessionWriteback ev.call args ev.ret) (q rest : Cursor signature) :
    let entry := sessionEntryCode ev.call args
    let arm := armEquation ev (sessionArmWitness ev.call args ev.ret out)
    entry.body.eval entry.body.entry q = Result.ok (entry.pack ⟨ev.ret, out⟩, rest) ↔
      arm.body.core q = Result.ok (arm.value, rest) := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  cases c with
  | newInput threads => exact (inputNewBody threads).agrees q _ rest
  | strName | numName | level | node | inspect |
    viewOp | releaseMem | takeRelease => exact Body.MatchesCore.lift _ q _ rest
  | declare _ d => exact (declareProgram args d).agrees q _ rest
  | flush _ => exact (flushProgram args).agrees q _ rest
  | checkpoint _ => exact (checkpointProgram args).agrees q _ rest
  | commitCp _ _ => exact (commitProgram args.1 args.2).agrees q _ rest
  | rollbackCp _ _ => exact (rollbackProgram args.1 args.2).agrees q _ rest
  | whnfUnder _ params e n => exact (whnfProgram args.val (listToVec params args.property) e n).agrees q _ rest
  | inferUnder _ params e n => exact (inferProgram args.val (listToVec params args.property) e n).agrees q _ rest
  | defEqUnder _ params a b n => exact (defEqProgram args.val (listToVec params args.property) a b n).agrees q _ rest

/-- Completion of the public activation gives the session graph its consumed cursor. -/
theorem sessionEntry_bodyEq {p : Nat} (owner : Activation p) (ev : CallEvent)
    (args : SessionArgs ev.call) (out : SessionWriteback ev.call args ev.ret)
    (inner : List (Label sessionABI p))
    (done_ : (sessionEntryCode ev.call args).body.finished (bindEvents owner inner)
      ((sessionEntryCode ev.call args).pack ⟨ev.ret, out⟩)) :
    BodyEq ev (sessionArmWitness ev.call args ev.ret out) (cursorFor owner inner) := by
  apply (sessionEntry_eval_iff ev args out _ []).1
  simpa only [bindEvents_replies, List.append_nil] using Body.finished_eval done_ []

/-- The public session body uses the replies between this activation's entry and return. -/
theorem sessionEntry_replay_bodyEq {p : Nat} {code : CodeTable sessionABI}
    {ops : PublicOps sessionABI p} {atom s t prior inner later} {owner : Activation p}
    (ev : CallEvent) (args : SessionArgs ev.call) (out : SessionWriteback ev.call args ev.ret)
    (entry : code (.abi ev.call args) = sessionEntryCode ev.call args)
    (run : BoundaryReplay ops atom [] s (prior ++ ⟨owner, .enterABI ev.call args⟩ ::
      (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later)) t)
    (initial : s.activations = Activations.empty code) :
    BodyEq ev (sessionArmWitness ev.call args ev.ret out) (cursorFor owner inner) := by
  have done_ := run.finished_between initial
  unfold FinishedAt at done_
  rw [entry] at done_
  exact sessionEntry_bodyEq owner ev args out inner done_

end Leap.EndStatement
