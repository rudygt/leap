module

public import LeapRefinement.Host.AttemptPolls
public import LeapRefinement.Host.Generated

/-! The engine, pass token and finished budget of each declaration-check iteration. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Generated

namespace Leap.Host.Occurrence

private theorem returningLift {α β} {f : Result α} {g : α → Core Generated.signature β} {q v rest}
    (call : bindCore (liftCore f) g q = ok (v, rest)) :
    ∃ a, f = ok a ∧ g a q = ok (v, rest) := by
  obtain ⟨⟨a, cursor⟩, lifted, tail⟩ := bind_eq_ok call
  obtain ⟨x, returned, packed⟩ := bind_eq_ok lifted
  cases Result.ok_injective packed
  exact ⟨_, returned, tail⟩

noncomputable abbrev declarationCheckRound env ctx d value thm lim t store :=
  declarationRound passBudget (fun ck d value thm => .lift (check.check_typed ck d value thm))
    (fun t env ctx vs n => .lift (native.authorized t env ctx vs n)) env ctx d value thm lim (t, store)

noncomputable def declarationEngine (env : env.Environment) (ctx : synthetic.Context) (d : Kernel.env.Decl)
    (lim : limits.Limits) (t : term.Terms) (store : nbe.Store) : Result nbe.Engine := do
  let frozen ← term.Terms.frozen t
  let nodes ← term.Frozen.impl.nodes frozen
  let metadata ← term.Frozen.impl.meta frozen
  let params ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
  let engine ← nbe.Engine.new t (some nodes) (some metadata) env ctx store params d.unsafe_ d.partial
  let selected ← nbe.Engine.native_on_demand engine
  let depth ← limits.Limits.impl.max_rec_depth lim
  nbe.Engine.limit_recursion selected depth

abbrev DeclarationVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

noncomputable def declarationOutcome (env : env.Environment) (ctx : synthetic.Context)
    (en : nbe.Engine) (finished : DeclarationVerdict) :
    Result (Sum (term.Terms × nbe.Store × DeclarationVerdict) (term.Terms × nbe.Store)) := do
  let wanted ← nbe.Engine.impl.wanted en
  let (t, store) ← nbe.Engine.into_parts en
  match wanted with
  | none => ok (.inl (t, store, finished))
  | some op =>
    let (cache, back) ← nbe.Store.verdicts store
    let (_, resumed, updated) ← native.authorized t env ctx cache op
    ok (.inr (resumed, back updated))

/-- The selected pass, actual checked engine and post-check budget, through the
branch that returns a verdict or starts a retry. -/
def DeclarationRoundAt (env : Kernel.env.Environment) (ctx : synthetic.Context) (d : Kernel.env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (state : term.Terms × nbe.Store)
    (q : Cursor signature) (out : Sum (term.Terms × nbe.Store × DeclarationVerdict) (term.Terms × nbe.Store))
    (rest : Cursor signature) : Prop :=
    ∃ (ticket : Nat) (token : limits.CancelToken) (en : nbe.Engine) (r : DeclarationVerdict)
      (after : nbe.Engine) (result : DeclarationVerdict),
      q = ⟨PassSite, lim.cancel, token, ticket⟩ :: rest ∧
      declarationEngine env ctx d lim state.1 state.2 = ok en ∧
      check.check_typed {en with budget := ⟨lim.heartbeats, token, none⟩} d value thm = ok (r, after) ∧
      limits.Budget.finish after.budget r = ok result ∧ declarationOutcome env ctx after result = ok out

theorem declarationCheckRound_returns {env ctx d value thm lim t store q out rest}
    (call : (declarationCheckRound env ctx d value thm lim t store).implementation.core q = ok (out, rest)) :
    DeclarationRoundAt env ctx d value thm lim (t, store) q out rest := by
  obtain ⟨frozen, prep0, call⟩ := returningLift call
  obtain ⟨nodes, prep1, call⟩ := returningLift call
  obtain ⟨metadata, prep2, call⟩ := returningLift call
  obtain ⟨params, prep3, call⟩ := returningLift call
  obtain ⟨engine, prep4, call⟩ := returningLift call
  obtain ⟨native, prep5, call⟩ := returningLift call
  obtain ⟨depth, prep6, call⟩ := returningLift call
  obtain ⟨en, prep7, call⟩ := returningLift call
  obtain ⟨⟨budget, cursor⟩, budgetCall, call⟩ := bind_eq_ok call
  obtain ⟨⟨token, remaining⟩, read, packed⟩ := bind_eq_ok budgetCall
  obtain ⟨ticket, qEq⟩ := (takeReply_ok_iff ..).mp read
  change liftCore (σ := Generated.signature) (limits.Budget.from {lim with cancel := token}) remaining = ok (budget, cursor) at packed
  simp only [liftCore, limits.Budget.from, bind_ok] at packed
  cases Result.ok_injective packed
  obtain ⟨⟨r, after⟩, checked, call⟩ := returningLift call
  obtain ⟨finished, ended, call⟩ := returningLift call
  obtain ⟨wanted, readWanted, call⟩ := returningLift call
  obtain ⟨⟨t1, store1⟩, parts, call⟩ := returningLift call
  have prepared : declarationEngine env ctx d lim t store = ok en := by
    dsimp only at prep0 prep4
    simp only [declarationEngine, prep0, prep1, prep2, prep3, prep4, prep5, prep6, bind_ok, prep7]
  have both : cursor = rest ∧ declarationOutcome env ctx after finished = ok out := by
    unfold declarationOutcome
    simp only [readWanted, parts, bind_ok, uncurry_apply_pair]
    cases wanted with
    | none =>
      obtain ⟨v, produced, packed⟩ := bind_eq_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective packed)
      exact ⟨rfl, produced⟩
    | some op =>
      obtain ⟨⟨hm, back⟩, readMap, call⟩ := returningLift call
      obtain ⟨⟨answer, resumed, updated⟩, authorized, call⟩ := returningLift call
      obtain ⟨v, produced, packed⟩ := bind_eq_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective packed)
      exact ⟨rfl, by simpa only [readMap, authorized, bind_ok, uncurry_apply_pair] using produced⟩
  obtain ⟨rfl, outcome⟩ := both
  exact ⟨ticket, token, en, r, after, finished, qEq, prepared, checked, ended, outcome⟩
/-- The state and cursor at both ends of each actual attempt, including the native
authorization and store writeback on every retry. -/
inductive DeclarationChecks (env : Kernel.env.Environment) (ctx : synthetic.Context) (d : Kernel.env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) :
    term.Terms × nbe.Store → Cursor signature → term.Terms × nbe.Store × DeclarationVerdict →
      Cursor signature → Prop where
  | done {state q out rest}
      (last : DeclarationRoundAt env ctx d value thm lim state q (.inl out) rest) :
      DeclarationChecks env ctx d value thm lim state q out rest
  | retry {state q next mid out rest}
      (again : DeclarationRoundAt env ctx d value thm lim state q (.inr next) mid)
      (later : DeclarationChecks env ctx d value thm lim next mid out rest) :
      DeclarationChecks env ctx d value thm lim state q out rest

theorem declarationChecks_of_return {env ctx d value thm lim t store q out rest}
    (run : (declarationLoopProgram t env ctx store d value thm lim).implementation.core q = ok (out, rest)) :
    DeclarationChecks env ctx d value thm lim (t, store) q out rest := by
  let step := fun (state : term.Terms × nbe.Store) =>
    (declarationCheckRound env ctx d value thm lim state.1 state.2).implementation.core
  have inv : ∀ st input v remaining, repeatCore step st input = ok (v, remaining) →
      DeclarationChecks env ctx d value thm lim st input v remaining := by
    partial_induct repeatCore
    intro loop ih state input v remaining returned
    obtain ⟨⟨action, mid⟩, took, returned⟩ := bind_eq_ok returned
    have round := declarationCheckRound_returns took
    cases action with
    | inl v =>
      cases Result.ok_injective returned
      exact .done round
    | inr next => exact .retry round (ih next mid v remaining returned)
  exact inv (t, store) q out rest run

/-- The token from the engine which supplies the budget to finish. -/
noncomputable def checkedToken (env : Kernel.env.Environment) (ctx : synthetic.Context) (d : Kernel.env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (state : term.Terms × nbe.Store)
    (token : limits.CancelToken) : Result limits.CancelToken := do
  let en ← declarationEngine env ctx d lim state.1 state.2
  let (_, after) ← check.check_typed {en with budget := ⟨lim.heartbeats, token, none⟩} d value thm
  ok after.budget.cancel

/-- The scan is compared against the engine that returned from the generated
check. Its pass ticket and initial token are the same ones consumed by the round. -/
theorem BoundaryReplay.checked_pass_reads {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom history s t owner ticket token loc span positions bits env ctx d value thm lim state out rest}
    (atCapture : AtomicExecution.TokenAt loc lim.cancel)
    (run : BoundaryReplay (code := code) ops atom history s
      (⟨owner, .returnSite ⟨PassSite, lim.cancel, token, ticket⟩⟩ :: span) t)
    (round : DeclarationRoundAt env ctx d value thm lim state
      (⟨PassSite, lim.cancel, token, ticket⟩ :: rest) out rest)
    (scanned : ∃ finish, AttemptPolls.scan owner loc (history.length + 1) token span =
      some (finish, positions, bits) ∧ checkedToken env ctx d value thm lim state token = ok finish) :
    ∃ (en after : nbe.Engine) (r finished : DeclarationVerdict),
      declarationEngine env ctx d lim state.1 state.2 = ok en ∧
      check.check_typed {en with budget := ⟨lim.heartbeats, token, none⟩} d value thm = ok (r, after) ∧
      atom.PassReads owner.lane loc token after.budget.cancel positions ∧
      limits.Budget.finish after.budget r = ok finished ∧ declarationOutcome env ctx after finished = ok out := by
  obtain ⟨_, _, en, r, after, finished, cursor, prepared, checked, ended, outcome⟩ := round
  cases (List.cons.inj cursor).1
  obtain ⟨finish, pollScan, returned⟩ := scanned
  simp only [checkedToken, prepared, checked, bind_ok, uncurry_apply_pair] at returned
  cases Result.ok_injective returned
  exact ⟨en, after, r, finished, prepared, checked, run.pass_reads atCapture pollScan, ended, outcome⟩

end Leap.Host.Occurrence
