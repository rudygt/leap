module

public import LeapRefinement.Host.Atomic
public import LeapRefinement.Host.Generated

/-! The attempt reply and the cancellation cursor of the generated kernel budget. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Leap.Host

def PassTokenAt (q : Cursor Generated.signature) (lim : limits.Limits) (token : limits.CancelToken)
    (rest : Cursor Generated.signature) : Prop :=
  readAt (σ := Generated.signature) .pass_check_check_declaration_loop lim.cancel token q rest ∧
  lim.cancel.StartsAt token

theorem PassTokenAt.budget {q lim token rest} (pass : PassTokenAt q lim token rest) :
    (Generated.passBudget lim).implementation.core q = ok (⟨lim.heartbeats, token, none⟩, rest) := by
  have read := (takeReply_ok_iff ..).2 pass.1
  change bindCore (takeReply (σ := Generated.signature) .pass_check_check_declaration_loop lim.cancel)
    (fun reply => liftCore (limits.Budget.from {lim with cancel := reply})) q = _
  simp only [bindCore, read, bind_ok, liftCore, limits.Budget.from]
  rfl

theorem passTokenAt_of_polls {p : Nat} {ex : AtomicExecution p} (valid : ex.Consistent)
    {lane loc positions bits} {lim : limits.Limits} (captured : AtomicExecution.TokenAt loc lim.cancel)
    (observed : ex.PollsAt lane loc positions bits) (later : Nat → Bool)
    (ticket : Nat) (rest : Cursor Generated.signature) :
    ∃ start finish, PassTokenAt (⟨.pass_check_check_declaration_loop, lim.cancel, start, ticket⟩ :: rest)
      lim start rest ∧ ex.PassReads lane loc start finish positions := by
  obtain ⟨start, finish, belongs, reads⟩ := AtomicExecution.pass_of_polls valid captured observed later
  exact ⟨start, finish, ⟨⟨ticket, rfl⟩, belongs⟩, reads⟩

abbrev BeatResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

theorem beat_after_poll (before : limits.Budget) {bit : Bool} {token : limits.CancelToken}
    (read : KernelModel.PollToken.poll before.cancel = (bit, token)) :
    limits.Budget.beat before =
      (if bit then do
        let e ← limits.exceeded .Cancelled
        ok (.Err e, { before with cancel := token, reached := some .Cancelled })
       else match before.left with
       | 0#uscalar => do
         let e ← limits.exceeded .Heartbeats
         ok (.Err e, { before with cancel := token, reached := some .Heartbeats })
       | 18446744073709551615#uscalar => ok (.Ok (), { before with cancel := token })
       | _ => ok (.Ok (), { before with cancel := token, left := before.left.wrapping_sub 1#u64 })) := by
  simp only [limits.Budget.beat, limits.CancelToken.poll, read, bind_ok, lift]
  cases bit <;> simp
  split <;> simp_all

/-- Every branch stores the token returned by its one poll, including both early errors. -/
theorem beat_poll {before after : limits.Budget} {result : BeatResult}
    (call : limits.Budget.beat before = ok (result, after)) :
    KernelModel.PollToken.poll before.cancel = ((KernelModel.PollToken.poll before.cancel).1, after.cancel) := by
  unfold limits.Budget.beat at call
  obtain ⟨⟨bit, token⟩, polled, call⟩ := bind_eq_ok call
  have read : KernelModel.PollToken.poll before.cancel = (bit, token) := Result.ok_injective polled
  rw [read]
  cases bit
  · split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl
    · cases Result.ok_injective call
      rfl
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl

theorem heartbeat_poll {before after : nbe.Engine} {result}
    (call : nbe.Engine.heartbeat before = ok (result, after)) :
    KernelModel.PollToken.poll before.budget.cancel = ((KernelModel.PollToken.poll before.budget.cancel).1, after.budget.cancel) := by
  unfold nbe.Engine.heartbeat at call
  obtain ⟨⟨r, b⟩, beat, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact beat_poll beat

/-- The guarded head-exposure branch feeds the updated budget to its recursive call or error exit. -/
theorem positive_contractum_poll
    (inds : Slice inductive.Ind) (params levels earlier : Slice U32)
    (c ck : check.Checker) (e contractum : U32) (xs names : alloc.vec.Vec U32)
    (argument : U32 × Usize) (occurs : Bool)
    (tested : inductive.has_occ c.en.t c.en.env e (alloc.vec.Vec.deref names) = ok occurs)
    (continue_ : (if occurs then ok (Sum.inl ()) else do
      let r ← inductive.independent c.en.t e earlier
      let b ← core.result.Result.is_ok r
      if b then ok (Sum.inr (core.result.Result.Ok none, c)) else ok (Sum.inl ())) =
        (ok (Sum.inl ()) : Result (_root_.Sum Unit (core.result.Result
          (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker))))
    (exposed : inductive.expose_head c e = ok (some contractum, ck))
    {b : limits.Budget} {r : BeatResult} (beat : limits.Budget.beat ck.en.budget = ok (r, b)) :
    KernelModel.PollToken.poll ck.en.budget.cancel =
      ((KernelModel.PollToken.poll ck.en.budget.cancel).1, b.cancel) ∧
    inductive.positive_loop inds params levels earlier c e xs argument names =
      (match r with
       | .Ok _ => inductive.positive_loop inds params levels earlier
           { ck with en := { ck.en with budget := b } } contractum xs argument names
       | .Err err => ok (.Err err, { ck with en := { ck.en with budget := b } })) := by
  refine ⟨beat_poll beat, ?_⟩
  rw [inductive.positive_loop.eq_def]
  simp only [tested, bind_ok, continue_, exposed]
  cases r <;> simp [beat, bind_ok]

theorem fixed_budget_never (n : U64) :
    limits.Budget.fixed n = ok ⟨n, KernelModel.PollToken.never, none⟩ := by simp only [limits.Budget.fixed, limits.CancelToken.never, bind_ok]

theorem unlimited_budget_never :
    limits.Budget.unlimited = ok ⟨core.num.U64.MAX, KernelModel.PollToken.never, none⟩ := by simp only [limits.Budget.unlimited, limits.CancelToken.never, bind_ok]

theorem stop_budget_cursor (b : limits.Budget) :
    limits.Budget.stop b = ok {b with left := 0#u64} := rfl

theorem finish_budget_result {T : Type} (b : limits.Budget)
    (r : core.result.Result T (error_ast.Error error.Diagnostic)) :
    limits.Budget.finish b r =
      (match b.reached with
      | none => ok r
      | some limit => do
        let e ← limits.exceeded limit
        ok (.Err e)) := rfl

end Leap.Host
