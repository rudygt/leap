import Layered.Stateful.EvalPollSimArbitrary
import Layered.Stateful.EngineKeyFrame
import Layered.Stateful.EngineNamesCore
import Layered.Stateful.EvalPollSim
import Layered.Stateful.Flush
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_1
import LeapRefinement.Host.Twin.Bodies.L017_1
import LeapRefinement.Host.Twin.Bodies.L018_1
import LeapRefinement.Transfer.Twin.NbeViewImpl

/-!
# Step 4 Worker Pre-Verdict Physical Run Theorems (`EvalPollSimWorkerSpecs`)

Public theorem heads and run-bound helper for the eight pre-verdict `nbe.Engine`
calls made by `WorkerTypedP`, `nbe.diagnostic.exception_loop0`, and `Checker.reduce` through
`weak_head`. The M4 worker and query proofs apply these theorems directly.

1. `nbe.Engine.eval` (`engine_eval_worker_phys_runP` — expression bound recovered from the run)
2. `nbe.Engine.infer` (`engine_infer_worker_phys_runP`)
3. `nbe.Engine.conv_types` (`engine_conv_types_worker_phys_runP` — not `defeq`)
4. `nbe.Engine.quote` (`engine_quote_worker_phys_runP` in `WorkerVerdictPhysP` — `TermsPrefix`,
   `scope.strs` preserved, quoted expression bound on `.Ok`)
5. `nbe.Engine.check_telescope` (`engine_check_telescope_worker_phys_runP` in `WorkerPhysWiringP`)
6. `nbe.Engine.check_value` (`engine_check_value_worker_phys_runP` in `WorkerPhysWiringP`)
7. `nbe.Engine.ty_value` (`engine_ty_value_worker_phys_runP` — split `.Value` identity vs `.Term`
   delegating directly to `engine_eval_worker_phys_runP`)
8. `nbe.Engine.whnf` (`engine_whnf_worker_phys_runP` — weak-head reduction for `Checker.reduce`)

Design invariants:
- **Interner-free worker names (`WorkerEngineNamesOK`)**: mirrors `EngineNamesOK`
  except `keys : FlushNameKeysOK en.env` (`Flush.lean:23-34`) in place of `NameKeysOK en.env`,
  because checking snapshots leave `name_intern` empty. Signed `EnginePhysRunPost` is preserved
  unchanged alongside the interner-free implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`.
- **No blanket `nbe.V` slot bound on `.Ok`**: `eval` of `Sort 0` returns `s.prop_val` without a
  `vals` bounds check (`nbe.rs:3152-3154`) and `lookup` returns `node.value` (`nbe.rs:1511`).
  Value/environment handle bounds come from `Inv` + `ReadsVal`/`EnvRep` on the same `WorkerTypedP` subrun.
- **No `ErrorImportP` / `ErrorPhysOK` / `TermStringsUtf8` coupling**: `quote` preserves `scope.strs`,
  and the caller composes `ErrorImportP.error_attach_phys_frameP` across `nbe.diagnostic.verdict`.
- **Unconditional on `.Ok`/`.Err` with no `AllFalsePolls`**: each theorem holds on any returning run
  over a legal cursor `used` (covering both normal and cancelled exits).
- **Direct theorem heads (no `…Spec` hypothesis passing)**: callers apply these
  eight theorems directly so the proof audit tracks the open supplier dependency.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Nbe.Physical
open Layered.Stateful Layered.Stateful.EvalPollSim

namespace Layered.Stateful.EvalPollSim

/-! ### 1. Interner-free worker names invariant and shared postcondition -/

/-- Interner-free physical name-boundedness for a worker checking snapshot (`FlushNameKeysOK`
instead of `NameKeysOK`, since `env.Environment.snapshot_for_checking` leaves `name_intern` empty).
Covers `TermNamesIn` (all nodes and `t.u.levels`), `StoreNamesOK` (including `lvlNames` and
`valNames`), `EnvRows`, `EnvNamesIn`, `FlushNameKeysOK`, `KnownNamesIn`, `ContextNamesIn`,
`params`, and `failureNames`. -/
structure WorkerEngineNamesOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  tNames       : TermNamesIn en.t en.env.names
  storeNames   : StoreNamesOK en.s en.env.names
  envRows      : EnvRows en.env rows
  envNames     : EnvNamesIn rows (arenaLen en.env.names)
  keys         : FlushNameKeysOK en.env
  known        : KnownNamesIn en.known en.env.names
  ctxNames     : ContextNamesIn en.context en.env.names
  params       : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  failureNames : ∀ f, en.failure = some f → FailureNamesOK f en.env.names

/-- Full `EngineNamesOK` immediately implies the interner-free `WorkerEngineNamesOK`. -/
theorem EngineNamesOK.toWorker {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : EngineNamesOK rows en) : WorkerEngineNamesOK rows en where
  tNames       := h.tNames
  storeNames   := h.storeNames
  envRows      := h.envRows
  envNames     := h.envNames
  keys         := Layered.Stateful.NameKeysOK.flush h.keys
  known        := h.known
  ctxNames     := h.ctxNames
  params       := h.params
  failureNames := h.failureNames

/-- Shared both-exit postcondition for the eight pre-verdict worker physical run frames:
keeps signed `EnginePhysRunPost` unchanged and adds the interner-free `WorkerEngineNamesOK`
implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`. -/
def WorkerEnginePhysRunPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  EnginePhysRunPost rows en en' ∧
  (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
  EvalTransferWF en' ∧
  NamesKey.of en' = NamesKey.of en

/-! ### 2. Proved run-form expression bound supplier for `eval` -/

/-- A returning run of `nbe.Engine.eval en env1 e` on a legal cursor reads the packed node for `e`
before polling. The node read gives the expression bound on both success and failure. -/
theorem engine_eval_bound_of_run {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry q = .ok ((res, en'), rest)) :
    e.val < termLen en.t.scope := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body] at hrun
  obtain ⟨calls, _, hstep⟩ := Body.mutual_local_run _ hrun
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member (en, env1, e)).evalWith calls
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member (en, env1, e)).entry q =
    .ok ((res, en'), rest) at hstep
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member at hstep
  obtain ⟨view, hview, hstep⟩ := bind_lift_ok hstep
  obtain ⟨pn, _, hpn, _⟩ := bind_body_ok hstep
  have hv := nbe.Engine.view.phys_kept en.t en view hview hp.terms hp.keeps
  have hsrc := Leap.Host.Transfer.nbe.View.impl.packed_src
    (hv.1 ▸ hp.terms.store.terms.store.packed) hleg hpn
  exact hp.terms.store.terms.store.packed.some_lt (view_packed_cell hsrc hv hp.terms)

/-! ### 3. Pre-verdict worker physical run theorems -/

section WorkerSteps
open Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.L014
open Leap.Host.Twin.Body.Kernel.nbe
open Lean Meta Elab Term

-- Use the generated source frame's input and output predicates on the Twin tuple.
-- The Twin run supplies the execution evidence. A source evaluation equation would
-- exclude arbitrary poll replies, so retain only the obligations following it.
private meta def workerPredicate (owner kind : Name) (x out : Expr) : MetaM Expr := do
  let src := owner.replacePrefix `Leap.Host.Twin.Body.Kernel `Kernel
  let getter := `Proof.Core ++ src.replacePrefix `Kernel.nbe.Engine .anonymous
  let some pred := (← getConstInfo (getter ++ kind)).value? | throwError "expected {kind} for {getter}"
  let fn := mkApp (mkConst getter) (mkConst ``Proof.Core.functions)
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let args ← unpackTuple x arity
  let frame := pred.bindingBody!.instantiate1 (mkConst ``Proof.Core.functions)
  withLocalDeclD frame.bindingName! frame.bindingDomain! fun context => do
    let mut body := frame.bindingBody!.instantiate1 context
    for arg in args.push out do
      unless body.isForall && (← isDefEq body.bindingDomain! (← inferType arg)) do
        throwError "unexpected argument in {getter} {kind}: {arg}"
      body := body.bindingBody!.instantiate1 arg
    unless body.isForall && body.bindingDomain!.isAppOf ``Eq && !body.bindingBody!.hasLooseBVars do
      throwError "expected equation followed by frame for {getter}"
    mkForallFVars #[context] body.bindingBody!

local elab "worker_table " kind:ident : term => do
  let fin := mkApp (mkConst ``Fin) (mkNatLit 147)
  let m ← withLocalDeclD `i fin fun i => do
    mkArrow (mkApp (mkConst ``In) i) (← mkArrow (mkApp (mkConst ``Out) i) (mkSort .zero))
      >>= fun body => mkLambdaFVars #[i] body
  buildFin147 m fun owner => do
    let idx := Lean.mkConst (owner ++ `index)
    withLocalDeclD `x (← whnf (mkApp (mkConst ``In) idx)) fun x => do
    withLocalDeclD `out (← whnf (mkApp (mkConst ``Out) idx)) fun out => do
      mkLambdaFVars #[x, out] (← workerPredicate owner kind.getId x out)

private def workerPhys : (i : Fin 147) → In i → Out i → Prop := worker_table phys_frame
private def workerNames : (i : Fin 147) → In i → Out i → Prop := worker_table names_frame
private def workerKey : (i : Fin 147) → In i → Out i → Prop := worker_table key_frame

open ArbL014 RecL014

-- Prefix consumption and the fixed fields let the next call use the actual suffix.
-- The three implications preserve term handles, name bounds and the name key.
private def workerSpec (own : Option InputId) (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
    (i : Fin 147) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ pre, q = pre ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q → L014InTEUC t e c i x →
      L014OutTEUC t e c i w ∧ workerPhys i x w ∧ workerNames i x w ∧ workerKey i x w)

private theorem worker_step {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {i : Fin 147} {x : In i}
    (teuc : MBodySpec (L014TEUCSpec own t e c) (L014TEUCSpec own t e c i x) (members i x))
    (step : MBodySpec (workerSpec own t e c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → L014InTEUC t e c i x →
        workerPhys i x out ∧ workerNames i x out ∧ workerKey i x out) (members i x)) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c i x) (members i x) := by
  intro calls ih q out rest run
  have post := teuc calls
    (fun j y a w b call => ⟨(ih j y a w b call).1, fun l r => ((ih j y a w b call).2 l r).1⟩)
    q out rest run
  exact ⟨post.1, fun l r => ⟨post.2 l r, step calls ih q out rest run l r⟩⟩

local macro "return_worker " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    have child := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 $legal
    have post := child (by
      repeat' first | exact $ready.1 | exact $ready.1.2.1 | exact $ready.1.2.2.1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · first | exact fun t ht h => post.2.1 t ht h
            | exact fun t ht h _ => post.2.1 t ht h
    · first | exact fun c ht hk h => post.2.2.1 c ht hk h
            | exact fun c ht hk h => post.2.2.1 c ht hk h h.2.1
    · first | exact fun k h => post.2.2.2 k h
            | exact fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)))

local macro "worker_member " fn:ident " (" args:ident,* ") " ih:ident legal:ident ready:ident run:ident
    " => " body:tacticSeq : command => do
  let idx := mkIdent (fn.getId ++ `index)
  let mem := mkIdent (fn.getId ++ `member)
  let step := mkIdent (`Worker ++ fn.getId)
  let frame := mkIdent (`ArbL014.Teuc ++ fn.getId)
  `(private theorem $step (own : Option InputId) (t : term.Terms) (e : env.Environment)
      (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In $idx) :
      MBodySpec (workerSpec own t e c) (workerSpec own t e c $idx x) (members $idx x) := by
    apply worker_step ($frame own t e c hst x)
    intro calls $ih q out rest $run $legal $ready
    rcases x with ⟨$[$args],*⟩
    rw [show members $idx = $mem from member_eq% $idx] at $run:ident
    unfold $mem at $run:ident
    ($body:tacticSeq))

worker_member Engine.eval_let (en, env1, value, body) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.apply_many (en, f, args) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.nat_from_whnf (en, v) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.eval_lam_args (en, env1, args, i, lenv, first, body) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  return_worker ih legal ready run

worker_member Engine.increment_operand (en, root, add, one) ih legal ready run =>
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  return_worker ih legal ready run

worker_member Engine.ty_value (en, ty) ih legal ready run =>
  cases ty with
  | Value _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | Term _ _ => return_worker ih legal ready run

worker_member Engine.pi_domain (en, pi) ih legal ready run =>
  cases pi <;> return_worker ih legal ready run

local macro "quiet_worker " run:ident : tactic =>
  `(tactic| (
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok $run
    cases Result.ok_injective finish
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩))

worker_member Engine.conv_types (en, left, right) ih legal ready run =>
  obtain ⟨equal, _, run⟩ := bind_lift_ok run
  by_cases same : equal = true
  · replace run := (evalWith_dite_pos same).symm.trans run
    quiet_worker run
  · replace run := (evalWith_dite_neg same).symm.trans run
    return_worker ih legal ready run

worker_member Engine.apply_spine (en, v, sp) ih legal ready run =>
  by_cases empty : sp = 0#u32
  · replace run := (evalWith_dite_pos empty).symm.trans run
    quiet_worker run
  · replace run := (evalWith_dite_neg empty).symm.trans run
    iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
    return_worker ih legal ready run

worker_member Engine.eval_under_args (en, env1, args, body) ih legal ready run =>
  obtain ⟨⟨r, next, _, _⟩, mid, step, run⟩ := bind_call_ok run
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective finish
  have p := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => ⟨(p.2.1 t ht h).1, (p.2.1 t ht h).2.1⟩,
    fun c ht hk h => ⟨(p.2.2.1 c ht hk h).1, (p.2.2.1 c ht hk h).2.1⟩,
    fun k h => ⟨(p.2.2.2 k h).1, (p.2.2.2 k h).2.1⟩⟩

worker_member Engine.as_nat (en, v) ih legal ready run =>
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have first := ih _ _ _ _ _ step
  have p := first.2 legal ready
  cases r with
  | Err _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨trivial, (p.2.1 t ht h).2⟩,
      fun c ht hk h => ⟨trivial, (p.2.2.1 c ht hk h).2⟩,
      fun k h => ⟨trivial, (p.2.2.2 k h).2⟩⟩
  | Ok _ =>
    obtain ⟨pre, cut⟩ := first.1
    have second := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    have s := second.2 (allReplies_suffix (cut ▸ legal)) ⟨p.1.2, trivial⟩
    exact ⟨fun t ht h => s.2.1 t ht (p.2.1 t ht h).2,
      fun c ht hk h => s.2.2.1 c ht hk (p.2.2.1 c ht hk h).2,
      fun k h => s.2.2.2 k (p.2.2.2 k h).2⟩

private theorem Worker.Engine.conv (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.conv.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.conv.index x)
      (members Engine.conv.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv own t e c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b⟩
  rw [show members Engine.conv.index = Engine.conv.member from
    member_eq% Engine.conv.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.conv.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨step, mid, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal
    ⟨ready.1, trivial, trivial, trivial, trivial, trivial, trivial, ready.1.2.1, ready.1.2.2.1⟩
  cases step with
  | inr step =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact ⟨post.2.1, fun ctx ht hk h => post.2.2.1 ctx ht hk h h.2.1,
      fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)⟩
  | inl step =>
    obtain ⟨en₁, _, _, visited, verdict⟩ := step
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
    obtain ⟨en₂, update, finish⟩ := bind_eq_ok finish
    rw [← Result.ok_injective finish]
    refine ⟨fun t ht h => ⟨trivial, nbe.Engine.conv_loop1.phys_kept t _ _ _ _ _ update ht
        (post.2.1 t ht h).1⟩, fun ctx ht hk h => ⟨trivial,
        nbe.Engine.conv_loop1.names_kept ctx _ _ _ _ _ update ht hk (post.2.2.1 ctx ht hk h h.2.1).1⟩,
      fun k h => ⟨trivial, nbe.Engine.conv_loop1.key_kept k _ _ _ _ _ update
        (post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1⟩⟩

private theorem Worker.Engine.whnf_walk (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.whnf_walk.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.whnf_walk.index x)
      (members Engine.whnf_walk.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.whnf_walk own t e c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members Engine.whnf_walk.index = Engine.whnf_walk.member from
    member_eq% Engine.whnf_walk.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.whnf_walk.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨step, mid, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal
    ⟨ready.1, trivial, trivial, trivial, ready.1.2.1, ready.1.2.2.1⟩
  cases step with
  | inr step =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact ⟨post.2.1, fun ctx ht hk h => post.2.2.1 ctx ht hk h h.2.1,
      fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)⟩
  | inl step =>
    obtain ⟨en₁, _, visited, _⟩ := step
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨en₂, _⟩, update, finish⟩ := bind_eq_ok finish
    rw [← Result.ok_injective finish]
    refine ⟨fun t ht h => ⟨trivial, (nbe.Engine.whnf_walk_loop1.phys_kept t _ _ _ _ update ht
        (post.2.1 t ht h).1).1⟩, fun ctx ht hk h => ⟨trivial,
        (nbe.Engine.whnf_walk_loop1.names_kept ctx _ _ _ _ update ht hk (post.2.2.1 ctx ht hk h h.2.1).1).1⟩,
      fun k h => ⟨trivial, (nbe.Engine.whnf_walk_loop1.key_kept k _ _ _ _ update
        (post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1).1⟩⟩
private def whnfFrames (en : nbe.Engine) (v : nbe.V) (out : Out Engine.whnf.index) : Prop :=
  workerPhys Engine.whnf.index (en, v) out ∧ workerNames Engine.whnf.index (en, v) out ∧ workerKey Engine.whnf.index (en, v) out

private theorem quietFrames (en : nbe.Engine) (v : nbe.V) (r : nbe.V) :
    whnfFrames en v (.Ok r, en) :=
  ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩

private theorem whnf_walkFrames {en next : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (p : workerPhys Engine.whnf_walk.index ({ en with in_whnf := true }, v) (r, next) ∧
      workerNames Engine.whnf_walk.index ({ en with in_whnf := true }, v) (r, next) ∧
      workerKey Engine.whnf_walk.index ({ en with in_whnf := true }, v) (r, next)) :
    whnfFrames en v (r, { next with in_whnf := false }) :=
  ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem observe_whnfFrames {en next : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    {n : U32} {size : Usize} (p : workerPhys Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next) ∧
      workerNames Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next) ∧
      workerKey Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next)) :
    whnfFrames en v (r, { next with in_whnf := false }) :=
  ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem nestedPost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {out : Out Engine.whnf.index}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.whnf_walk.index (en, v) q out rest) :
    whnfFrames en v out := by
  have p := (post.2 legal ready).2
  exact ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem walkPost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V nbe.Fail} {next : nbe.Engine}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.whnf_walk.index ({ en with in_whnf := true }, v) q (r, next) rest) :
    whnfFrames en v (r, { next with in_whnf := false }) := by
  have p := (post.2 legal ready).2
  exact whnf_walkFrames p

private theorem observePost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V nbe.Fail} {next : nbe.Engine} {n : U32} {size : Usize}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) q (r, next) rest) :
    whnfFrames en v (r, { next with in_whnf := false }) := by
  have p := (post.2 legal ⟨ready.1, trivial, trivial, trivial⟩).2
  exact observe_whnfFrames p

private theorem Worker.Engine.whnf (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.whnf.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.whnf.index x)
      (members Engine.whnf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.whnf own t e c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.whnf.index = Engine.whnf.member from
    member_eq% Engine.whnf.index] at run
  rcases x with ⟨en, v⟩
  change whnfFrames en v out
  unfold Engine.whnf.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨neutral, _, run⟩ := bind_lift_ok run
  cases neutral with
  | false =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact quietFrames _ _ _
  | true =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨slot, _, run⟩ := bind_lift_ok run
    by_cases cached : (slot.whnf_or_domain != nbe.NONE) = true
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans run)
      iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact quietFrames _ _ _
    replace run := (evalWith_dite_neg cached).symm.trans run
    by_cases nested : en.in_whnf = true
    · exact nestedPost legal ready (ih Engine.whnf_walk.index (en, v) q out rest
        (MBody.evalWith_call_ok ((evalWith_dite_pos nested).symm.trans run)))
    replace run := (evalWith_dite_neg nested).symm.trans run
    let active := { en with in_whnf := true }
    let walk : MBody pureSignature (Fin 147) In Out (Out Engine.whnf.index) :=
      (MBody.call Engine.whnf_walk.index (active, v)).bind fun pair =>
        MBody.lift (Result.ok (pair.1, { pair.2 with in_whnf := false }))
    have walked : walk.evalWith calls walk.entry q = .ok (out, rest) →
        whnfFrames en v out := by
      intro h
      unfold walk at h
      obtain ⟨⟨r, next⟩, mid, step, h⟩ := bind_call_ok h
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective finish
      exact walkPost legal ready (ih Engine.whnf_walk.index (active, v) q (r, next) rest step)
    by_cases observe : alloc.vec.Vec.len en.s.vals >= en.admission.observe_at
    case neg => exact walked ((evalWith_dite_neg observe).symm.trans run)
    replace run := (evalWith_dite_pos observe).symm.trans run
    by_cases free : core.option.Option.is_none en.probe = true
    case neg => exact walked ((evalWith_dite_neg free).symm.trans run)
    replace run := (evalWith_dite_pos free).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨value, _, run⟩ := bind_lift_ok run
    cases value with
    | Neutral hd _ =>
      cases hd with
      | Const n _ cls =>
        cases cls with
        | Definition =>
          obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact observePost legal ready (ih Engine.observe_whnf.index (active, v, n, alloc.vec.Vec.len en.s.vals)
            q (r, next) rest step)
        | _ => exact walked run
      | _ => exact walked run
    | _ => exact walked run

-- The full and checking-snapshot key invariants each travel with the unchanged
-- environment. The name induction itself only needs their shared bounds.
private theorem worker_fixed_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (teuc : TEUCFrame.holds en.t en.env en.context en')
    (key : NamesKey.of en' = NamesKey.of en)
    (phys : KeepsPhys.keeps en.t en')
    (names : NamesKeyOK rows en.t (NamesKey.of en) →
      EngineNamesIn ⟨en.t, NamesKey.of en, rows⟩ en →
      EngineNamesIn ⟨en.t, NamesKey.of en, rows⟩ en') :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  have frame := engineStepFrame_of_teuc teuc
  have workers : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en' := by
    intro w
    have bounds : NamesKeyOK rows en.t (NamesKey.of en) :=
      ⟨w.tNames, w.envRows, w.envNames, w.known, w.ctxNames, w.params⟩
    have next := names bounds ⟨rfl, rfl, hp.frozen.1, hp.frozen.2, w.storeNames.toIn, w.failureNames⟩
    have carried : NamesKeyOK rows en'.t (NamesKey.of en') := by rw [teuc.1, key]; exact bounds
    have core : EngineNamesCore (NamesKey.of en') en' := by rw [key]; exact next.core key
    exact ⟨carried.terms, core.2.2.2.2.1, carried.envRows, carried.envNames, frame.1.symm ▸ w.keys,
      carried.known, carried.context, carried.params, core.2.2.2.2.2⟩
  refine ⟨⟨⟨EngineTermsPhysOK.of_keeps hp.terms phys, frame.2.2, frame.1, frame.2.1, ?_⟩,
    workers, evalTransferWF_of_teuc (WF.EvalTransferWF.toStatic wf) teuc, key⟩, teuc.1⟩
  intro full
  have w := workers (EngineNamesOK.toWorker full)
  exact ⟨w.tNames, w.storeNames, w.envRows, w.envNames, frame.1.symm ▸ full.keys,
    w.known, w.ctxNames, w.params, w.failureNames⟩

local macro "forward_capture " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    have p := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 $legal (by
      repeat' first | exact ($ready).2 | exact trivial | constructor)
    refine ⟨?_, ?_, fun k h => p.2.2.2 k h⟩
    · first | exact fun t ht h => p.2.1 t ht h
            | exact fun t ht cap h => p.2.1 t ht h cap
            | exact fun t ht cap h => p.2.1 t ht h cap.2 cap.1
    · first | exact fun c ht hk h => p.2.2.1 c ht hk h
            | exact fun c ht hk cap h => p.2.2.1 c ht hk h cap))

worker_member Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

local macro "worker_array_done " more:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg $more).symm.trans $run)
    first
    | obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨_, _⟩, head, finish⟩ := bind_eq_ok finish
    | obtain ⟨⟨_, _⟩, head, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨trivial, (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ head ht h).2⟩,
      fun c ht hk h hn => ⟨trivial, (nbe.Engine.neutral_apply_head.names_kept c _ _ _ _ head ht hk h hn).2⟩,
      fun k h => ⟨trivial, (nbe.Engine.neutral_apply_head.key_kept k _ _ _ _ head h).2⟩⟩))

local macro "worker_array_tail " ih:ident legal:ident start:ident post:ident run:ident : tactic =>
  `(tactic| (
    have p₀ := $post
    obtain ⟨_, cut⟩ := ($start).1
    obtain ⟨_, _, run⟩ := bind_lift_ok $run
    try obtain ⟨_, _, run⟩ := bind_lift_ok run
    have tail := $ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    have s := tail.2 (allReplies_suffix (cut ▸ $legal))
      (by repeat' first | exact p₀.1.2 | exact trivial | constructor)
    exact ⟨fun t ht h => s.2.1 t ht (p₀.2.1 t ht h).2,
      fun c ht hk h hn => s.2.2.1 c ht hk (p₀.2.2.1 c ht hk h).2 hn,
      fun k h => s.2.2.2 k (p₀.2.2.2 k h).2⟩))

local macro "worker_array " i:ident ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    by_cases more : $i > 0#usize
    · replace run₀ := (evalWith_dite_pos more).symm.trans $run
      obtain ⟨_, _, run⟩ := bind_lift_ok run₀
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
      have first := $ih _ _ _ _ _ step
      have p := first.2 $legal ⟨($ready).1, trivial, trivial⟩
      cases r with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨fun t ht h => p.2.1 t ht h, fun c ht hk h _ => p.2.2.1 c ht hk h,
          fun k h => p.2.2.2 k h⟩
      | Ok _ =>
        worker_array_tail $ih $legal first p run
    · worker_array_done more $run))

worker_member Engine.eval_app_loop2 (en, env1, args, n, levels, cls, i, buf, k) ih legal ready run =>
  worker_array i ih legal ready run

worker_member Engine.eval_app_loop3 (en, env1, args, n, levels, cls, i, buf, k) ih legal ready run =>
  worker_array i ih legal ready run

worker_member Engine.eval_app_loop4 (en, env1, args, n, levels, cls, i, buf) ih legal ready run =>
  worker_array i ih legal ready run

local macro "worker_writeback " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, cap, _, _, back⟩, _, step, finish⟩ := bind_call_ok $run
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have post := ($ih _ _ _ _ _ step).2 $legal (by
      repeat' first | exact ($ready).1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht h
      have p := post.2.1 t ht h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩
    · intro c ht hk h
      have p := post.2.2.1 c ht hk h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩
    · intro k h
      have p := post.2.2.2 k h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩))

worker_member Engine.conv_pis (en, left, right) ih legal ready run =>
  worker_writeback ih legal ready run

worker_member Engine.conv_lambdas (en, left, right) ih legal ready run =>
  worker_writeback ih legal ready run

local macro "worker_capture_back " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, l, u, en⟩, _, step, finish⟩ := bind_call_ok $run
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have post := ($ih _ _ _ _ _ step).2 $legal (by
      repeat' first | exact ($ready).1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht h
      have p := post.2.1 t ht h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩
    · intro c ht hk h
      have p := post.2.2.1 c ht hk h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩
    · intro k h
      have p := post.2.2.2 k h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩))

worker_member Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (cap, unitArg) ih legal ready run =>
  rcases cap with ⟨left, right, en, depth⟩
  cases unitArg
  worker_capture_back ih legal ready run

worker_member Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (cap, unitArg) ih legal ready run =>
  rcases cap with ⟨left, right, en, depth⟩
  cases unitArg
  worker_capture_back ih legal ready run

worker_member Engine.eval (en, env1, expr) ih legal ready run =>
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨packed, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  cases kind <;> dsimp only at run
  case Bound =>
    obtain ⟨_, _, lookup⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => nbe.Engine.lookup.phys_kept t _ _ _ _ lookup ht h,
      fun c ht hk h => nbe.Engine.lookup.names_kept c _ _ _ _ lookup ht hk h,
      fun k h => nbe.Engine.lookup.key_kept k _ _ _ _ lookup h⟩

  all_goals
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 valid
      ⟨ready.1, trivial, trivial, trivial⟩
    refine ⟨?_, ?_, fun k h => post.2.2.2 k h⟩
    · intro t ht h
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      have readAt := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact post.2.1 t ht h (view_packed_fact t readAt hv ht).2
    · intro c ht hk h
      have hv := nbe.Engine.view.names_kept c en view observe ht hk h
      have readAt := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact post.2.2.1 c ht hk h (view_names_packed_cell readAt hv ht)

-- Name the continuation after the view, packed read and kind lookup so each
-- syntax branch can be checked separately against the generated body.
open Lean Meta Elab Term in
local elab "worker_infer_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.infer.member).value? | throwError "missing infer body"
  let rec tail (e : Expr) (n : Nat) : MetaM Expr := do
    if !e.isLambda then throwError "expected infer continuation"
    let n + 1 := n | return e
    let body := e.bindingBody!.consumeMData
    unless body.isAppOf ``MBody.bind do throwError "expected infer bind, got {body.getAppFn}"
    return e.updateLambdaE! e.bindingDomain! (← tail body.appArg! n)
  tail e 3

private noncomputable def workerInferKind :
    In Engine.infer.index → nbe.View → scope_backend.PackedNode → scope_backend.PackedKind →
      MBody pureSignature (Fin 147) In Out (Out Engine.infer.index) := worker_infer_kind_body

private def WorkerKept (en next : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t next) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params) = (en.env, en.known, en.context, en.params)

private theorem WorkerKept.trans {a b d : nbe.Engine} (first : WorkerKept a b)
    (last : WorkerKept b d) : WorkerKept a d :=
  ⟨fun t ht h => last.1 t ht (first.1 t ht h),
    fun c ht hk h => last.2.1 c ht hk (first.2.1 c ht hk h), last.2.2.trans first.2.2⟩

private def WorkerInferArm (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (kind : scope_backend.PackedKind) : Prop :=
  ∀ (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32) (view : nbe.View)
    (packed : scope_backend.PackedNode),
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2)
      (workerInferKind (en, ck, env₁, e) view packed kind)

set_option hygiene false in
local macro "open_worker_infer" : tactic => `(tactic| (
  intro en ck env₁ e view packed calls ih q out rest run legal ready
  unfold workerInferKind at run
))

private theorem worker_infer_free (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerInferArm own t ev c .Free := by
  open_worker_infer
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have call := ih Engine.local.index (en, idx) q (r, next) mid step
  have post := call.2 legal ⟨ready, trivial⟩
  have front : WorkerKept en next :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok val =>
    obtain ⟨_, cut⟩ := call.1
    have tail := (ih Engine.value_type.index (next, val) mid out rest (MBody.evalWith_call_ok run)).2
      (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial⟩
    exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
      fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩

private theorem worker_infer_str (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Str := by
  open_worker_infer
  have src := Ext.string_type_src (evalTransferWF_of_teuc hst ready) legal
    (MBody.evalWith_ofBody_ok run)
  exact ⟨fun t ht h => (nbe.Engine.string_type.phys_kept t _ _ src ht h).2,
    fun ctx ht hk h => (nbe.Engine.string_type.names_kept ctx _ _ src ht hk h).2,
    (nbe.Engine.string_type.key_kept _ _ _ src rfl).2⟩

private theorem worker_infer_nat (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Nat := by
  open_worker_infer
  obtain ⟨⟨r, found⟩, mid, step, run⟩ := bind_body_ok run
  have src := Ext.known_src (evalTransferWF_of_teuc hst ready) legal step
  have front : WorkerKept en found :=
    ⟨fun t ht h => (nbe.Engine.impl.known.phys_kept t _ _ _ _ src ht h (fun _ _ => trivial)).2,
      fun ctx ht hk h => (nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)).1.2,
      (nbe.Engine.impl.known.key_kept _ _ _ _ _ src rfl).2⟩
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok n =>
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    have fixed := (WF.nbe.Engine.impl.known.teuc_wf t ev c _ _ _ _ ready src).2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, named, run⟩ := bind_body_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    have mk := Ext.named_src (evalTransferWF_of_teuc hst fixed) (allReplies_suffix (cut ▸ legal)) named
    refine ⟨fun t ht h => (nbe.Engine.named.phys_kept t _ _ _ _ mk ht (front.1 t ht h)).2,
      ?_, (nbe.Engine.named.key_kept _ _ _ _ _ mk front.2.2).2⟩
    intro ctx ht hk h
    have hn := nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)
    exact (nbe.Engine.named.names_kept ctx _ _ _ _ mk ht hk hn.1.2 hn.2).2

private theorem worker_infer_bound (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerInferArm own t ev c .Bound := by
  open_worker_infer
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, lookup, run⟩ := bind_lift_ok run
  have front : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.lookup.phys_kept t _ _ _ _ lookup ht h).2,
      fun ctx ht hk h => (nbe.Engine.lookup.names_kept ctx _ _ _ _ lookup ht hk h).2,
      (nbe.Engine.lookup.key_kept _ _ _ _ _ lookup rfl).2⟩
  have fixed := (WF.nbe.Engine.lookup.teuc_wf t ev c _ _ _ _ ready lookup).2
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok val =>
    cases ck with
    | false =>
      have tail := (ih Engine.value_type.index (next, val) q out rest (MBody.evalWith_call_ok run)).2
        legal ⟨fixed, trivial⟩
      exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
        fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
    | true =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨value, _, run⟩ := bind_lift_ok run
      have checked (step : calls Engine.checked_type.index (next, val) q = .ok (out, rest)) :
          WorkerKept en out.2 := by
        have tail := (ih Engine.checked_type.index (next, val) q out rest step).2 legal ⟨fixed, trivial⟩
        exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
          fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
      cases value with
      | Neutral hd spine =>
        cases hd with
        | Var _ _ =>
          by_cases empty : spine = 0#u32
          · subst spine
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact front
          have nz : spine.bv ≠ 0#32 := fun h => empty (congrArg UScalar.mk h)
          dsimp only at run
          exact checked (MBody.evalWith_call_ok ((evalWith_dite_neg nz).symm.trans run))
        | _ => exact checked (MBody.evalWith_call_ok run)
      | _ => exact checked (MBody.evalWith_call_ok run)

private theorem worker_infer_sort (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Sort := by
  open_worker_infer
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, imported⟩, _, imp, run⟩ := bind_body_ok run
  have src := Ext.import_level_src (evalTransferWF_of_teuc hst ready) legal imp
  have fixed := (WF.nbe.Engine.import_level.teuc_wf t ev c _ _ _ ready src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ imp
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, sub⟩, _, subRun, run⟩ := bind_body_ok run
  have src' := Ext.subst_level_src (evalTransferWF_of_teuc hst fixed) valid subRun
  have live := (WF.nbe.Engine.subst_level.teuc_wf t ev c _ _ _ _ fixed src').2
  have wf := evalTransferWF_of_teuc hst live
  have first : WorkerKept en imported :=
    ⟨fun t ht h => (nbe.Engine.import_level.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.import_level.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.import_level.key_kept _ _ _ _ src rfl).2⟩
  have second : WorkerKept imported sub :=
    ⟨fun t ht h => (nbe.Engine.subst_level.phys_kept t _ _ _ _ src' ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_level.names_kept ctx _ _ _ _ src' ht hk h).2,
      (nbe.Engine.subst_level.key_kept _ _ _ _ _ src' rfl).2⟩
  apply (first.trans second).trans
  obtain ⟨_, cut⟩ := body_prefix _ _ subRun
  have suffix := allReplies_suffix (cut ▸ valid)
  by_cases check : ck = true
  case' pos =>
    replace run := (evalWith_dite_pos check).symm.trans run
    obtain ⟨allowed, _, allow, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ allow
    have suffix := allReplies_suffix (cut ▸ suffix)
    by_cases valid : allowed = true
    case' pos => replace run := (evalWith_dite_pos valid).symm.trans run
    case neg =>
      replace run := (evalWith_dite_neg valid).symm.trans run
      obtain ⟨_, _, err, run⟩ := bind_body_ok run
      have msg := error.undefined_universe_src wf.namesWF wf.storeLevelsWF suffix err
      obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective ret
      refine ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
      · intro t ht h
        refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
        intro f conv
        cases Result.ok_injective conv
        exact error.undefined_universe.phys_kept t _ _ _ _ _ msg ht
      intro ctx ht hk h
      refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
      intro f conv
      cases Result.ok_injective conv
      exact trivial
  case' neg => replace run := (evalWith_dite_neg check).symm.trans run
  all_goals
    obtain ⟨⟨_, _⟩, _, succ, run⟩ := bind_body_ok run
    have up := Ext.universes_succ_src wf suffix succ
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    refine ⟨fun t ht h => (nbe.Engine.sort.phys_kept t _ _ _ mk ht h).2, ?_,
      (nbe.Engine.sort.key_kept _ _ _ _ mk rfl).2⟩
    intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := h
    have newer := (term.Universes.succ.names_kept ctx _ _ _ up ht hk levels).2
    exact (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk
      ⟨ht', env, packed, extra, ⟨newer, slots⟩, fail⟩).2

private theorem WorkerKept.refl (en : nbe.Engine) : WorkerKept en en :=
  ⟨fun _ _ h => h, fun _ _ _ h => h, rfl⟩

private theorem worker_infer_const (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Const := by
  open_worker_infer
  obtain ⟨n, _, run⟩ := bind_lift_ok run
  obtain ⟨mono, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨store, env₂, _⟩, choose, run⟩ := bind_lift_ok run
  have same : store = en.s := by
    split at choose
    · exact (Prod.mk.inj (Result.ok_injective choose)).1.symm
    iterate 2 obtain ⟨_, _, choose⟩ := bind_eq_ok choose
    exact (Prod.mk.inj (Result.ok_injective choose)).1.symm
  subst store
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit with
  | some entry =>
    by_cases check : ck = true
    · replace run := (evalWith_dite_pos check).symm.trans run
      by_cases stale : (entry.2.2 != en.scope) = true
      · replace run := (evalWith_dite_pos stale).symm.trans run
        obtain ⟨⟨r, checked⟩, _, validate, run⟩ := bind_body_ok run
        have src := Ext.check_constant_src (evalTransferWF_of_teuc hst ready) legal validate
        have post : WorkerKept en checked :=
          ⟨fun t ht h => (nbe.Engine.check_constant.phys_kept t _ _ _ _ src ht h).2,
            fun ctx ht hk h => (nbe.Engine.check_constant.names_kept ctx _ _ _ _ src ht hk h).2,
            (nbe.Engine.check_constant.key_kept _ _ _ _ _ src rfl).2⟩
        have ret := (MBody.evalWith_lift_ok run).1
        cases r with
        | Err _ =>
          cases Result.ok_injective ret
          exact post
        | Ok u =>
          cases u
          obtain ⟨_, _, ret⟩ := bind_eq_ok ret
          cases Result.ok_injective ret
          exact post
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg stale).symm.trans run)).1
      exact .refl en
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)).1
    exact .refl en
  | none =>
    obtain ⟨⟨fresh, ls⟩, mid, levels, run⟩ := MBody.evalWith_bind_ok run
    have load : WorkerKept en fresh ∧ TEUCFrame.holds t ev c fresh ∧
        AllReplies (LegalReply pureClosures own) mid := by
      by_cases empty : mono = true
      · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans levels)
        cases Result.ok_injective finish
        exact ⟨.refl en, ready, legal⟩
      replace levels := (evalWith_dite_neg empty).symm.trans levels
      obtain ⟨⟨_, imported⟩, _, imp, levels⟩ := bind_body_ok levels
      have src := Ext.const_levels_src (evalTransferWF_of_teuc hst ready) legal imp
      have fixed := (WF.nbe.Engine.const_levels.teuc_wf t ev c _ _ _ ready src).2
      obtain ⟨_, cut⟩ := body_prefix _ _ imp
      have valid := allReplies_suffix (cut ▸ legal)
      obtain ⟨⟨_, _⟩, _, sub, levels⟩ := bind_body_ok levels
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok levels
      cases Result.ok_injective finish
      have src' := Ext.subst_list_src (evalTransferWF_of_teuc hst fixed) valid sub
      obtain ⟨_, cut⟩ := body_prefix _ _ sub
      have front : WorkerKept en imported :=
        ⟨fun t ht h => (nbe.Engine.const_levels.phys_kept t _ _ _ src ht h).2,
          fun ctx ht hk h => (nbe.Engine.const_levels.names_kept ctx _ _ _ src ht hk h).2,
          (nbe.Engine.const_levels.key_kept _ _ _ _ src rfl).2⟩
      refine ⟨front.trans ?_, (WF.nbe.Engine.subst_list.teuc_wf t ev c _ _ _ _ fixed src').2,
        allReplies_suffix (cut ▸ valid)⟩
      exact ⟨fun t ht h => (nbe.Engine.subst_list.phys_kept t _ _ _ _ src' ht h).2,
        fun ctx ht hk h => (nbe.Engine.subst_list.names_kept ctx _ _ _ _ src' ht hk h).2,
        (nbe.Engine.subst_list.key_kept _ _ _ _ _ src' rfl).2⟩
    obtain ⟨front, fixed, valid⟩ := load
    obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have checked : AllReplies (LegalReply pureClosures own) after ∧
        (match route with
         | .inl live => WorkerKept fresh live ∧ TEUCFrame.holds t ev c live
         | .inr p => WorkerKept fresh p.2) := by
      by_cases check : ck = true
      · replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
        obtain ⟨⟨r, engine⟩, _, validate, guardRun⟩ := bind_body_ok guardRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok guardRun
        have src := Ext.check_constant_src (evalTransferWF_of_teuc hst fixed) valid validate
        obtain ⟨_, cut⟩ := body_prefix _ _ validate
        have post : WorkerKept fresh engine :=
          ⟨fun t ht h => (nbe.Engine.check_constant.phys_kept t _ _ _ _ src ht h).2,
            fun ctx ht hk h => (nbe.Engine.check_constant.names_kept ctx _ _ _ _ src ht hk h).2,
            (nbe.Engine.check_constant.key_kept _ _ _ _ _ src rfl).2⟩
        refine ⟨allReplies_suffix (cut ▸ valid), ?_⟩
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          exact post
        | Ok u =>
          cases u
          cases Result.ok_injective finish
          exact ⟨post, (WF.nbe.Engine.check_constant.teuc_wf t ev c _ _ _ _ fixed src).2⟩
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
      cases Result.ok_injective finish
      exact ⟨valid, .refl fresh, fixed⟩
    apply front.trans
    cases route with
    | inr _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact checked.2
    | inl live =>
      obtain ⟨⟨r, next⟩, last, step, run⟩ := bind_call_ok run
      have post := (ih Engine.const_type.index (live, n, ls) after (r, next) last step).2
        checked.1 ⟨checked.2.2, trivial, trivial⟩
      have tail : WorkerKept fresh next := checked.2.1.trans
        ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
          (post.2.2.2 _ rfl).2⟩
      have finish := (MBody.evalWith_lift_ok run).1
      cases r with
      | Err _ =>
        cases Result.ok_injective finish
        exact tail
      | Ok _ =>
        iterate 3 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        split at finish
        · split at finish <;> obtain ⟨_, _, finish⟩ := bind_eq_ok finish <;>
            cases Result.ok_injective finish <;> exact tail
        · cases Result.ok_injective finish
          exact tail

private theorem worker_heartbeat_kept {en next : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    {q rest : Cursor pureSignature}
    (run : (Engine.heartbeat en).eval (Engine.heartbeat en).entry q = .ok ((r, next), rest)) :
    WorkerKept en next := by
  rw [Engine.heartbeat.eq_body] at run
  obtain ⟨⟨beat, budget⟩, _, step, run⟩ := body_bind_ok run
  have ret := (body_lift_ok run).1
  cases beat with
  | Ok _ =>
    cases Result.ok_injective ret
    exact .refl en
  | Err err =>
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
    · intro t ht h
      refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
      intro f conv
      cases Result.ok_injective conv
      obtain ⟨flag, tok, ticket, cut, stopped⟩ := budget_beat_poll_split step
      cases flag with
      | true =>
        obtain ⟨_, exceeded, eq, _⟩ := stopped rfl
        cases eq
        exact limits.exceeded.phys_kept t _ _ exceeded ht
      | false =>
        have src := budget_beat_false_poll step (by
          intro used eq
          have same : used = [⟨.cancelPoll, en.budget.cancel, (false, tok), ticket⟩] :=
            List.append_cancel_right (eq.symm.trans cut)
          subst used
          intro reply mem
          cases List.mem_singleton.mp mem
          intro _ _ _ _ hit
          cases hit
          rfl) en.budget.cancel
        exact (limits.Budget.beat.phys_kept t _ _ src ht).1
    intro ctx ht hk h
    refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
    intro f conv
    cases Result.ok_injective conv
    exact trivial

private def WorkerPacked (en : nbe.Engine) (e : U32) (p : scope_backend.PackedNode) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → e.val < termLen t.scope ∧ KeepsPhys.keeps t p) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx p)

private abbrev WorkerInferAnswer := core.result.Result nbe.V nbe.Fail × nbe.Engine
private abbrev WorkerInferBody := MBody pureSignature (Fin 147) In Out WorkerInferAnswer

-- The three inference closures share the depth check and restore depth
-- without changing the result, failure, budget or cancellation flag.
private noncomputable def workerInferGuard (en : nbe.Engine) (child : nbe.Engine → WorkerInferBody) : WorkerInferBody :=
  (MBody.lift (lift (en.depth.wrapping_add 1#u32))).bind fun depth =>
    if _ : depth > en.depth_limit then
      MBody.lift do
        let d ← lift (depth.wrapping_sub 1#u32)
        let (f, self) ← nbe.Engine.fail_depth_limit { en with depth := d }
        Result.ok (core.result.Result.Err f, self)
    else
      (child { en with depth := depth }).bind fun a =>
        MBody.lift (let (r, self) := a
          do
            let d ← lift (self.depth.wrapping_sub 1#u32)
            Result.ok (r, { self with depth := d }))

private theorem worker_guard_kept {en live : nbe.Engine} {child : nbe.Engine → WorkerInferBody}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {out : WorkerInferAnswer}
    (front : WorkerKept en live)
    (post : ∀ depth (result : WorkerInferAnswer) stop,
      let next := { live with depth := depth }
      (child next).evalWith calls (child next).entry q = .ok (result, stop) → WorkerKept en result.2)
    (run : (workerInferGuard live child).evalWith calls (workerInferGuard live child).entry q =
      .ok (out, rest)) : WorkerKept en out.2 := by
  unfold workerInferGuard at run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases limit : depth > live.depth_limit
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos limit).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact front.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
      fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
      (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := MBody.evalWith_bind_ok ((evalWith_dite_neg limit).symm.trans run)
  obtain ⟨_, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective finish
  exact post depth (r, next) mid step

local macro "worker_guard_child " ih:ident valid:ident fixed:ident front:ident facts:ident : tactic =>
  `(tactic| (
    intro depth result stop next step
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok step)).2 $valid
      (by exact ⟨trivial, $fixed⟩)
    exact ⟨fun t ht h => (tail.2.1 t ht ($facts.1 t ht h) ($front.1 t ht h)).2,
      fun ctx ht hk h => (tail.2.2.1 ctx ht hk ($facts.2 ctx ht hk h) ($front.2.1 ctx ht hk h)).2,
      (tail.2.2.2 _ $front.2.2).2⟩))
private noncomputable def workerInferLocal (en : nbe.Engine) (env₁ : nbe.EnvId)
    (e : U32) (packed : scope_backend.PackedNode) (free checked : Bool) (bound : U16) :
    MBody pureSignature (Fin 147) In Out (nbe.Engine ⊕ WorkerInferAnswer) :=
  if _ : (!free) = true then MBody.lift (.ok (.inl en))
  else if _ : checked = true then
    if _ : bound = 0#u16 then
      (MBody.lift en.view).bind fun view =>
      (MBody.lift (view.root_of env₁)).bind fun root =>
      (MBody.lift (table.pack root e)).bind fun key =>
      (MBody.lift (table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
        en.local_infer key)).bind fun hit =>
      Option.casesOn hit
        ((workerInferGuard en fun next =>
            MBody.call Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
              ((root, e, packed), next)).bind fun a =>
          MBody.lift (let (r, next) := a
            match r with
            | core.result.Result.Ok val => do
              let t ← table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
                next.local_infer key val
              Result.ok (.inr (r, { next with local_infer := t }))
            | core.result.Result.Err _ => Result.ok (.inr (r, next))))
        (fun val => MBody.lift (.ok (.inr (.Ok val, en))))
    else MBody.lift (.ok (.inl en))
  else MBody.lift (.ok (.inl en))

private theorem worker_local_kept {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {c : synthetic.Context} {en live : nbe.Engine} {env₁ : nbe.EnvId} {e : U32}
    {packed : scope_backend.PackedNode} {free checked : Bool} {bound : U16}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {out : nbe.Engine ⊕ WorkerInferAnswer}
    (ih : ∀ i y, CoreSpec (workerSpec own t ev c i y) (calls i y))
    (legal : AllReplies (LegalReply pureClosures own) q) (fixed : TEUCFrame.holds t ev c live)
    (front : WorkerKept en live) (facts : WorkerPacked en e packed)
    (run : (workerInferLocal live env₁ e packed free checked bound).evalWith calls
      (workerInferLocal live env₁ e packed free checked bound).entry q = .ok (out, rest)) :
    (out = .inl live ∧ rest = q) ∨ ∃ p, out = .inr p ∧ WorkerKept en p.2 := by
  unfold workerInferLocal at run
  by_cases closed : (!free) = true
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos closed).symm.trans run)
    exact .inl ⟨(Result.ok_injective finish).symm, same⟩
  replace run := (evalWith_dite_neg closed).symm.trans run
  by_cases check : checked = true
  · replace run := (evalWith_dite_pos check).symm.trans run
    by_cases small : bound = 0#u16
    · replace run := (evalWith_dite_pos small).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨root, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨hit, _, run⟩ := bind_lift_ok run
      cases hit with
      | some val =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact .inr ⟨_, rfl, front⟩
      | none =>
        obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
        have post := worker_guard_kept (child := fun engine =>
          MBody.call Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
            ((root, e, packed), engine)) front (by worker_guard_child ih legal fixed front facts) guarded
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          exact .inr ⟨_, rfl, post⟩
        | Ok _ =>
          obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          cases Result.ok_injective finish
          exact .inr ⟨_, rfl, post⟩
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg small).symm.trans run)
      exact .inl ⟨(Result.ok_injective finish).symm, same⟩
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)
    exact .inl ⟨(Result.ok_injective finish).symm, same⟩

private theorem worker_infer_compound (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine) (ck : Bool)
    (env₁ : nbe.EnvId) (e : U32) (view : nbe.View) (packed : scope_backend.PackedNode)
    (facts : WorkerPacked en e packed) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2)
      (workerInferKind (en, ck, env₁, e) view packed .App) := by
  intro calls ih q out rest run legal ready
  unfold workerInferKind at run
  obtain ⟨m, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨beat, live⟩, mid, step, run⟩ := bind_body_ok run
  have front := worker_heartbeat_kept step
  cases beat with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok _ =>
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    have valid := allReplies_suffix (cut ▸ legal)
    obtain ⟨ht, he, hc, hs, _⟩ := Rec.heartbeat_rec_uncond step
    have fixed : TEUCFrame.holds t ev c live :=
      ⟨ht.trans ready.1, he.trans ready.2.1, hc.trans ready.2.2.1,
        hs ▸ ready.2.2.2.1, hs ▸ ready.2.2.2.2⟩
    obtain ⟨free, _, run⟩ := bind_lift_ok run
    obtain ⟨bound, _, run⟩ := bind_lift_ok run
    obtain ⟨s, after, cache, branch⟩ := MBody.evalWith_bind_ok run
    rcases worker_local_kept (env₁ := env₁) (free := free) (checked := ck) (bound := bound)
        ih valid fixed front facts cache with ⟨rfl, same⟩ | ⟨_, rfl, cached⟩
    · subst after
      obtain ⟨scope, _, run⟩ := bind_lift_ok branch
      by_cases closed : (!free) = true
      case neg =>
        replace run := (evalWith_dite_neg closed).symm.trans run
        exact worker_guard_kept (child := fun engine =>
          MBody.call Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
            ((ck, env₁, e, packed), engine)) front (by worker_guard_child ih valid fixed front facts) run
      replace run := (evalWith_dite_pos closed).symm.trans run
      obtain ⟨⟨key, keyed⟩, fork, keyRun, run⟩ := bind_body_ok run
      have src := Ext.fast_key_env_inline_src (evalTransferWF_of_teuc hst fixed) valid keyRun
      have keyedFixed := (WF.nbe.Engine.fast_key_env_inline.teuc_wf t ev c _ _ _ _ _ fixed src).2
      have held : WorkerKept en keyed := front.trans
        ⟨fun t ht h => (nbe.Engine.fast_key_env_inline.phys_kept t _ _ _ _ _ src ht h).2,
          fun ctx ht hk h => (nbe.Engine.fast_key_env_inline.names_kept ctx _ _ _ _ _ src ht hk h).2,
          (nbe.Engine.fast_key_env_inline.key_kept _ _ _ _ _ _ src rfl).2⟩
      obtain ⟨_, keyCut⟩ := body_prefix _ _ keyRun
      have keyLegal := allReplies_suffix (keyCut ▸ valid)
      cases key with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact held
      | Ok keyEnv =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨hit, _, run⟩ := bind_lift_ok run
        obtain ⟨route, routed, run⟩ := bind_lift_ok run
        cases route with
        | inl _ =>
          obtain ⟨⟨r, next⟩, cursor, guarded, run⟩ := MBody.evalWith_bind_ok run
          have child := worker_guard_kept (child := fun engine =>
            MBody.call Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
              ((ck, keyEnv, e, packed), engine)) held
              (by worker_guard_child ih keyLegal keyedFixed held facts) guarded
          have finish := (MBody.evalWith_lift_ok run).1
          cases r with
          | Err _ =>
            cases Result.ok_injective finish
            exact child
          | Ok _ =>
            iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
            exact child
        | inr val =>
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          cases hit with
          | none => cases Result.ok_injective routed
          | some p =>
            rcases p with ⟨ty, saved⟩
            dsimp only at routed
            split at routed
            · change (if saved = scope then Result.ok (Sum.inr (.Ok ty, keyed))
                else Result.ok (Sum.inl ())) = Result.ok (Sum.inr (out : WorkerInferAnswer)) at routed
              split at routed
              · cases Result.ok_injective routed
                exact held
              · cases Result.ok_injective routed
            · cases Result.ok_injective routed
              exact held
    · cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact cached

private theorem worker_infer_cases (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine) (ck : Bool)
    (env₁ : nbe.EnvId) (e : U32) (view : nbe.View) (packed : scope_backend.PackedNode)
    (facts : WorkerPacked en e packed) (kind : scope_backend.PackedKind) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2)
      (workerInferKind (en, ck, env₁, e) view packed kind) := by
  cases kind with
  | Bound => exact worker_infer_bound own t ev c en ck env₁ e view packed
  | Free => exact worker_infer_free own t ev c en ck env₁ e view packed
  | «Sort» => exact worker_infer_sort own t ev c hst en ck env₁ e view packed
  | Const => exact worker_infer_const own t ev c hst en ck env₁ e view packed
  | Nat => exact worker_infer_nat own t ev c hst en ck env₁ e view packed
  | Str => exact worker_infer_str own t ev c hst en ck env₁ e view packed
  | _ => exact worker_infer_compound own t ev c hst en ck env₁ e view packed facts

private theorem Worker.Engine.infer (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.infer.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer.index x)
      (members Engine.infer.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ck, env₁, e⟩
  rw [show members Engine.infer.index = Engine.infer.member from member_eq% Engine.infer.index] at run
  unfold Engine.infer.member at run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨packed, mid, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  have facts : WorkerPacked en e packed := by
    constructor
    · intro t ht h
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      have src := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact view_packed_fact t src hv ht
    · intro ctx ht hk h
      have hv := nbe.Engine.view.names_kept ctx en view observe ht hk h
      have src := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact view_names_packed_cell src hv ht
  have post := worker_infer_cases own t ev c hst en ck env₁ e view packed facts kind
    calls ih mid out rest run (allReplies_suffix (cut ▸ legal)) ready.1
  exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, post.1 t ht h⟩,
    fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, post.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, post.2.2.trans h⟩⟩

open Lean Meta Elab Term in
local elab "worker_compound_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.infer_compound.member).value? | throwError "missing infer_compound body"
  let body := e.bindingBody!.consumeMData
  unless body.isAppOf ``MBody.bind do throwError "expected kind lookup"
  return e.updateLambdaE! e.bindingDomain! body.appArg!

private noncomputable def workerCompoundKind :
    In Engine.infer_compound.index → scope_backend.PackedKind →
      MBody pureSignature (Fin 147) In Out (Out Engine.infer_compound.index) := worker_compound_kind_body

private def WorkerCompoundArm (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (kind : scope_backend.PackedKind) : Prop :=
  ∀ (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode),
    p.kind = kind →
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en →
        workerPhys Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerNames Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerKey Engine.infer_compound.index (en, ck, env₁, e, p) out)
      (workerCompoundKind (en, ck, env₁, e, p) kind)

set_option hygiene false in
local macro "open_worker_compound" : tactic => `(tactic| (
  intro en ck env₁ e p kind calls ih q out rest run legal ready
  unfold workerCompoundKind at run))

set_option hygiene false in
local macro "worker_compound_child" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal (by repeat' first | exact ready | exact trivial | constructor)
  have kept := kept.trans (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ _ => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : TEUCFrame.holds t ev c next := post.1.2))

private theorem worker_compound_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerCompoundArm own t ev c .Proj := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨idx, index, run⟩ := bind_lift_ok run
  obtain ⟨pair, _, extra, run⟩ := bind_body_ok run
  have src := Ext.view_extra_src (evalTransferWF_of_teuc hst ready) observe legal extra
  obtain ⟨_, cut⟩ := body_prefix _ _ extra
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨n, nameRead, run⟩ := bind_lift_ok run
  obtain ⟨i, fieldRead, run⟩ := bind_lift_ok run
  have bound : ∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
      KeepsNames.keeps ctx en → KeepsNames.keeps ctx p → n.val < ctx.count := by
    intro ctx ht hk h hp
    have hv := nbe.Engine.view.names_kept ctx en view observe ht hk h
    have cell := view_names_extra_fact ctx src hv ht
    cases Result.ok_injective index
    exact projection_name_of_extra hk hp kind cell (array_name_get nameRead) (array_name_get fieldRead)
  worker_compound_child
  worker_compound_child
  obtain ⟨⟨r, final⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial, trivial, trivial, trivial⟩
  have phys := fun t ht h => (post.2.1 t ht (kept.1 t ht h)).2
  have names := fun ctx ht hk h hp =>
    (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (bound ctx ht hk h hp)).2
  have key := (post.2.2.2 _ kept.2.2).2
  have ret := (MBody.evalWith_lift_ok run).1
  cases r with
  | Ok _ =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ => ⟨trivial, phys t ht h⟩,
      fun ctx ht hk h hp => ⟨trivial, names ctx ht hk h hp⟩, fun k h => ⟨trivial, key.trans h⟩⟩
  | Err _ =>
    obtain ⟨last, update, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ he => ⟨trivial,
        nbe.diagnostic.Engine.replace_invalid_proj.phys_kept t _ _ _ _ update ht (phys t ht h) he⟩,
      fun ctx ht hk h hp => ⟨trivial,
        nbe.diagnostic.Engine.replace_invalid_proj.names_kept ctx _ _ _ _ update ht hk (names ctx ht hk h hp)⟩,
      fun k h => ⟨trivial, nbe.diagnostic.Engine.replace_invalid_proj.key_kept k _ _ _ _ update (key.trans h)⟩⟩

private def CompoundKept (p : scope_backend.PackedNode) (en next : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p → KeepsPhys.keeps t next) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params) = (en.env, en.known, en.context, en.params)

private theorem CompoundKept.thenKept {p : scope_backend.PackedNode} {a b d : nbe.Engine}
    (first : CompoundKept p a b) (last : WorkerKept b d) : CompoundKept p a d :=
  ⟨fun t ht h hp => last.1 t ht (first.1 t ht h hp),
    fun c ht hk h => last.2.1 c ht hk (first.2.1 c ht hk h), last.2.2.trans first.2.2⟩

set_option hygiene false in
local macro "return_compound " facts:ident : tactic => `(tactic| (
  exact ⟨fun t ht h hp _ => ⟨trivial, $facts.1 t ht h hp⟩,
    fun ctx ht hk h _ => ⟨trivial, $facts.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, $facts.2.2.trans h⟩⟩))

set_option hygiene false in
local macro "compound_sort_call" : tactic => `(tactic| (
  obtain ⟨⟨r, checked⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have checkedPost : CompoundKept p en checked :=
    ⟨fun t ht h hp => (post.2.1 t ht (kept.1 t ht h) (domBound t hp)).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ kept.2.2).2⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c checked := post.1.2))

set_option hygiene false in
local macro "worker_under_enter" : tactic => `(tactic| (
  obtain ⟨⟨res, final⟩, pos, underRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨arg, fresh⟩, make, underRun⟩ := bind_lift_ok underRun
  have freshReady := (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ ready make).2
  have freshKept := front.thenKept (d := fresh)
    ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht h).2,
      fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk h).2,
      (nbe.Engine.fresh.key_kept _ _ _ _ _ make rfl).2⟩
  obtain ⟨_, _, underRun⟩ := bind_lift_ok underRun
  obtain ⟨⟨r, inner⟩, _, call, underRun⟩ := bind_call_ok underRun
  have child := ih _ _ _ _ _ call
  have innerPost := child.2 legal (by repeat' first | exact freshReady | exact trivial | constructor)
  have inside : CompoundKept p en inner :=
    ⟨fun t ht h hp => by
        first
        | exact (innerPost.2.1 t ht ⟨freshKept.1 t ht h hp, trivial⟩).2
        | exact (innerPost.2.1 t ht (by
            repeat' first | exact bodyBound t hp | exact trivial | constructor)
            ⟨freshKept.1 t ht h hp, trivial⟩).2,
      fun ctx ht hk h => (innerPost.2.2.1 ctx ht hk ⟨freshKept.2.1 ctx ht hk h, trivial⟩).2,
      (innerPost.2.2.2 _ ⟨freshKept.2.2, trivial⟩).2⟩
))

set_option hygiene false in
local macro "worker_under_post" : tactic => `(tactic| (
  worker_under_enter
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok underRun
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
  have restored : CompoundKept p en { inner with d := decr } := inside
  have fixed : TEUCFrame.holds t ev c { inner with d := decr } := innerPost.1.2
  have ended : CompoundKept p en final ∧ TEUCFrame.holds t ev c final := by
    by_cases err : failed = true
    · rw [ite_eq_left err] at ret
      obtain ⟨⟨_, _⟩, failure, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact ⟨restored.thenKept
        ⟨fun t ht h => (nbe.diagnostic.Engine.binder_failure.phys_kept t _ _ _ failure ht h).2,
          fun ctx ht hk h => (nbe.diagnostic.Engine.binder_failure.names_kept ctx _ _ _ failure ht hk h).2,
          (nbe.diagnostic.Engine.binder_failure.key_kept _ _ _ _ failure rfl).2⟩,
        (WF.nbe.diagnostic.Engine.binder_failure.teuc_wf t ev c _ _ _ fixed failure).2⟩
    rw [ite_eq_right err] at ret
    cases Result.ok_injective ret
    exact ⟨restored, fixed⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)))

set_option hygiene false in
local macro "worker_domain_eval " input:ident : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok $input
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial⟩
  have front := checkedPost.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c next := post.1.2))

set_option hygiene false in
local macro "worker_source_binder" : tactic => `(tactic| (
    exact ⟨fun t ht h hp he => ⟨trivial,
        (nbe.diagnostic.Engine.source_binder.phys_kept t _ _ _ annotate ht (ended.1.1 t ht h hp) he).2⟩,
      fun ctx ht hk h _ => ⟨trivial,
        (nbe.diagnostic.Engine.source_binder.names_kept ctx _ _ _ annotate ht hk (ended.1.2.1 ctx ht hk h)).2⟩,
      fun k h => ⟨trivial, (nbe.diagnostic.Engine.source_binder.key_kept k _ _ _ annotate (ended.1.2.2.trans h)).2⟩⟩))

private theorem worker_compound_pi (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerCompoundArm own t ev c .Pi := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨⟨dom, body⟩, binary, run⟩ := bind_lift_ok run
  obtain ⟨hd, hb⟩ := packed_binary_fact t binary
  have domBound : ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope :=
    fun t hp => hd ▸ (hp.2.2.2.1 kind).1
  have bodyBound : ∀ t, KeepsPhys.keeps t p → body.val < termLen t.scope :=
    fun t hp => hb ▸ (hp.2.2.2.1 kind).2
  worker_compound_child
  compound_sort_call
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound checkedPost
  worker_domain_eval run
  worker_under_post
  cases res
  case Err =>
    obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    worker_source_binder
  obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
  have up := Ext.universes_imax_src (evalTransferWF_of_teuc hst ended.2) legal imaxRun
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  refine ⟨fun t ht h hp _ => ⟨trivial, (nbe.Engine.sort.phys_kept t _ _ _ mk ht (ended.1.1 t ht h hp)).2⟩, ?_,
    fun k h => ⟨trivial, (nbe.Engine.sort.key_kept k _ _ _ mk (ended.1.2.2.trans h)).2⟩⟩
  intro ctx ht hk h _
  obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := ended.1.2.1 ctx ht hk h
  have newer := (term.Universes.imax.names_kept ctx _ _ _ _ up ht hk levels).2
  exact ⟨trivial, (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk
    ⟨ht', env, packed, extra, ⟨newer, slots⟩, fail⟩).2⟩

set_option hygiene false in
local macro "worker_lam_push " front:ident " from " ret:ident : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, push, finish⟩ := bind_eq_ok $ret
  cases Result.ok_injective finish
  exact ⟨fun t ht h hp _ => ⟨trivial,
      (nbe.Engine.push.phys_kept t _ _ _ push ht ($front.1 t ht h hp) (bodyBound t hp)).2⟩,
    fun ctx ht hk h _ => ⟨trivial,
      (nbe.Engine.push.names_kept ctx _ _ _ push ht hk ($front.2.1 ctx ht hk h) trivial).2⟩,
    fun k h => ⟨trivial, (nbe.Engine.push.key_kept k _ _ _ push ($front.2.2.trans h)).2⟩⟩))

private theorem worker_compound_lam (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerCompoundArm own t ev c .Lam := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨⟨dom, body⟩, binary, run⟩ := bind_lift_ok run
  obtain ⟨hd, hb⟩ := packed_binary_fact t binary
  have domBound : ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope :=
    fun t hp => hd ▸ (hp.2.2.1 kind).1
  have bodyBound : ∀ t, KeepsPhys.keeps t p → body.val < termLen t.scope :=
    fun t hp => hb ▸ (hp.2.2.1 kind).2
  obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
  by_cases check : ck = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
    cases Result.ok_injective ret
    worker_compound_child
    have result : CompoundKept p en next := ⟨fun t ht h _ => kept.1 t ht h, kept.2⟩
    have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)).1
    worker_lam_push result from ret
  replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
  obtain ⟨⟨r, first⟩, _, call, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ _ => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c first := post.1.2
  have tail := run
  replace run := guardRun
  compound_sort_call
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    return_compound checkedPost
  cases Result.ok_injective ret
  worker_domain_eval tail
  replace run := (evalWith_dite_pos check).symm.trans run
  worker_under_post
  obtain ⟨failed, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  by_cases err : failed = true
  · rw [ite_eq_left err] at ret
    obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    worker_source_binder
  rw [ite_eq_right err] at ret
  have done := ended.1
  worker_lam_push done from ret

set_option hygiene false in
local macro "let_guard_child" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, mid, step, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ step
  have post := child.2 legal (by repeat' first | exact ready | exact trivial | constructor)
  have front := front.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : TEUCFrame.holds t ev c next := post.1.2))

-- Select continuations directly from the generated member bodies.
open Lean Meta Elab Term in
local elab "worker_branch_body " phase:ident : term => do
  let rec select (e : Expr) (steps : List (Name × Nat)) : MetaM Expr := do
    lambdaTelescope e fun xs body => do
      let body := body.consumeMData
      let pair :: steps := steps | return (← mkLambdaFVars xs body)
      unless body.isAppOf pair.1 do throwError "expected {pair.1}, got {body.getAppFn}"
      let part ← select (body.getAppArgs[body.getAppNumArgs - 1 - pair.2]!) steps
      mkLambdaFVars (xs.filter fun x => part.containsFVar x.fvarId!) part
  let step := (``MBody.bind, 0)
  let success := (``core.result.Result.casesOn, 1)
  let yes := (``dite, 1)
  if phase.getId == `cold then
    let some e := (← getConstInfo ``Engine.conv_cold.member).value? | throwError "missing cold conversion body"
    return ← select e ([step, success, (``Option.casesOn, 1), step, step, step, step, (``MBody.bind, 1)])
  let some e := (← getConstInfo ``Engine.infer_compound.member).value? | throwError "missing infer_compound body"
  let shared := [step, (``scope_backend.PackedKind.casesOn, 6), step, step, step, step, step, step, step,
    (``dite, 0), (``MBody.bind, 1), yes, yes, step, step, yes, step]
  match phase.getId with
  | `domain => select e shared
  | `argument => select e (shared ++ [step, success, step, success, step, success, step, success])
  | `letTail => select e ([step, (``scope_backend.PackedKind.casesOn, 3), step, step, step, step,
      step, step, step, (``Sum.casesOn, 1)])
  | `spine => select e (shared.take 10 ++ [step, (``Sum.casesOn, 1)])
  | _ => throwError "unknown compound branch"

private noncomputable def workerBeta := worker_branch_body argument
private noncomputable def workerBetaDomain := worker_branch_body domain

private noncomputable def workerLetTail := worker_branch_body letTail
private noncomputable def workerSpineTail := worker_branch_body spine

private theorem worker_let_tail (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (next : nbe.Engine) (value body : U32)
    (front : CompoundKept p en next) (ready : TEUCFrame.holds t ev c next) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        workerPhys Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerNames Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerKey Engine.infer_compound.index (en, ck, env₁, e, p) out)
      (workerLetTail (en, ck, env₁, e, p) (next, value, body)) := by
  intro calls ih q out rest run legal
  unfold workerLetTail at run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial⟩
  have front := front.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨⟨_, extended⟩, extend, run⟩ := bind_lift_ok run
    have fixed := (WF.nbe.Engine.extend.teuc_wf t ev c _ _ _ _ post.1.2 extend).2
    have added := front.thenKept (d := extended)
      ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
        fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
        (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h hp _ => tail.2.1 t ht (added.1 t ht h hp),
      fun ctx ht hk h _ => tail.2.2.1 ctx ht hk (added.2.1 ctx ht hk h),
      fun k h => tail.2.2.2 k (added.2.2.trans h)⟩

private theorem worker_compound_let (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerCompoundArm own t ev c .Let := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨dom, unary, run⟩ := bind_lift_ok run
  have domBound : ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope := by
    cases Result.ok_injective unary
    exact fun _ hp => hp.2.2.2.2.1 kind
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, extra, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ extra
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨value, _, run⟩ := bind_lift_ok run
  obtain ⟨body, _, run⟩ := bind_lift_ok run
  obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have front : CompoundKept p en en := ⟨fun _ _ h _ => h, kept.2⟩
  by_cases check : ck = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
    cases Result.ok_injective ret
    exact worker_let_tail own t ev c en ck env₁ e p _ value body front ready calls ih _ _ _ run legal
  replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
  let_guard_child
  obtain ⟨⟨r, checked⟩, mid, step, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have front : CompoundKept p en checked :=
    ⟨fun t ht h hp => (post.2.1 t ht (front.1 t ht h hp) (domBound t hp)).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (front.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ front.2.2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c checked := post.1.2
  iterate 2 let_guard_child
  obtain ⟨⟨r, last⟩, _, call, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready, trivial, trivial⟩
  have front := front.thenKept (d := last)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok guardRun
  cases r with
  | Err _ =>
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  | Ok b =>
    cases b
    · obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h hp he => ⟨trivial,
          (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht (front.1 t ht h hp) he).2⟩,
        fun ctx ht hk h _ => ⟨trivial,
          (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk (front.2.1 ctx ht hk h) trivial).2⟩,
        fun k h => ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag (front.2.2.trans h)).2⟩⟩
    cases Result.ok_injective ret
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : TEUCFrame.holds t ev c last := post.1.2
    exact worker_let_tail own t ev c en ck env₁ e p _ value body front ready calls ih _ _ _ run legal

private abbrev WorkerPeel :=
  (U32 × scope_backend.PackedNode × Slice U32) × Std.Array U32 16#usize × alloc.vec.Vec U32

private abbrev WorkerSpine :=
  nbe.Engine × U32 × scope_backend.PackedNode × Slice U32 × nbe.EnvId × Usize

private def WorkerAppDone (x : In Engine.infer_compound.index) (out : WorkerInferAnswer) : Prop :=
  workerPhys Engine.infer_compound.index x out ∧ workerNames Engine.infer_compound.index x out ∧
    workerKey Engine.infer_compound.index x out

private theorem worker_app_done {en next : nbe.Engine} {ck : Bool} {env₁ : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {r : core.result.Result nbe.V nbe.Fail}
    (kept : CompoundKept p en next) :
    WorkerAppDone (en, ck, env₁, e, p) (r, next) := by
  cases r <;> return_compound kept

set_option hygiene false in
local macro "worker_beta_extend" : tactic => `(tactic| (
  obtain ⟨⟨_, extended⟩, extend, run⟩ := bind_lift_ok run
  have fixed := (WF.nbe.Engine.extend.teuc_wf t ev c _ _ _ _ ready extend).2
  have added := front.thenKept (d := extended)
    ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
      fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
      (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective ret
  exact worker_app_done (added.thenKept (d := last)
    ⟨fun t ht h => (tail.2.1 t ht h).2, fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2,
      (tail.2.2.2 _ rfl).2⟩)))

private theorem worker_beta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (args : WorkerPeel) (binder : U32 × U32)
    (dom : nbe.V) (start : nbe.Engine) (bt : nbe.V)
    (bodyBound : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      binder.2.val < termLen t.scope)
    (argBounds : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      SliceIn (termLen t.scope) args.1.2.2) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c start → CompoundKept p en start →
        Sum.elim (fun _ => False) (WorkerAppDone (en, ck, env₁, e, p)) route)
      (workerBeta (en, ck, env₁, e, p) args binder dom (.Ok bt, start) bt) := by
  intro calls ih q route rest run legal ready front
  unfold workerBeta at run
  obtain ⟨a, read, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, eager, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ eager
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have front := front.thenKept (d := first)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨⟨second, verdict⟩, after, checkRun, run⟩ := MBody.evalWith_bind_ok run
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok checkRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, _⟩, _, call, checkRun⟩ := bind_call_ok checkRun
  have comparison := ih _ _ _ _ _ call
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok checkRun
  cases Result.ok_injective ret
  have conv := comparison.2 legal ⟨post.1.2, trivial, trivial⟩
  have front := front.thenKept (d := second)
    ⟨fun t ht h => (conv.2.1 t ht h).2, fun ctx ht hk h => (conv.2.2.1 ctx ht hk h).2,
      (conv.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := comparison.1
  have legal := allReplies_suffix (cut ▸ legal)
  cases verdict with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  | Ok matched =>
    by_cases same : matched = true
    · replace run := (evalWith_dite_pos same).symm.trans run
      obtain ⟨⟨closed, tested⟩, test, run⟩ := bind_lift_ok run
      have ready := (WF.nbe.Engine.closed.teuc_wf t ev c { second with eager := start.eager } _ _ conv.1.2 test).2
      have front := front.thenKept (d := tested)
        ⟨fun t ht h => (nbe.Engine.closed.phys_kept t _ _ _ test ht h).2,
          fun ctx ht hk h => (nbe.Engine.closed.names_kept ctx _ _ _ test ht hk h).2,
          (nbe.Engine.closed.key_kept _ _ _ _ test rfl).2⟩
      by_cases done : closed = true
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos done).symm.trans run)).1
        exact worker_app_done front
      replace run := (evalWith_dite_neg done).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, mask, run⟩ := bind_body_ok run
      obtain ⟨_, cut⟩ := body_prefix _ _ mask
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨bit, _, run⟩ := bind_lift_ok run
      by_cases used : (bit != 0#u64) = true
      · replace run := (evalWith_dite_pos used).symm.trans run
        obtain ⟨⟨r, next⟩, _, step, run⟩ := bind_call_ok run
        have child := ih _ _ _ _ _ step
        have post := child.2 legal ⟨ready, trivial, trivial⟩
        have front := front.thenKept (d := next)
          ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
            (post.2.2.2 _ rfl).2⟩
        cases r
        case Err =>
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact worker_app_done front
        obtain ⟨_, cut⟩ := child.1
        have legal := allReplies_suffix (cut ▸ legal)
        have ready := post.1.2
        worker_beta_extend
      replace run := (evalWith_dite_neg used).symm.trans run
      worker_beta_extend
    replace run := (evalWith_dite_neg same).symm.trans run
    obtain ⟨⟨retry, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨conv.1.2, trivial, trivial, trivial⟩
    have front := front.thenKept (d := last)
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases retry
    case Err =>
      cases Result.ok_injective ret
      exact worker_app_done front
    obtain ⟨⟨_, _⟩, push, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, ?_, fun k h => ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag
      (nbe.Engine.push.key_kept k _ _ _ push (front.2.2.trans h)).2).2⟩⟩
    · intro t ht h hp he
      have added := (nbe.Engine.push.phys_kept t _ _ _ push ht (front.1 t ht h hp) (bodyBound t ht h hp)).2
      exact ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht added
        ⟨he, (argBounds t ht h hp).mem (slice_index_mem_fact t read)⟩).2⟩
    · intro ctx ht hk h _
      have added := (nbe.Engine.push.names_kept ctx _ _ _ push ht hk (front.2.1 ctx ht hk h) trivial).2
      exact ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk added trivial).2⟩

private def WorkerPending (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (p : scope_backend.PackedNode) (s : WorkerSpine) : Prop :=
  TEUCFrame.holds t ev c s.1 ∧
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
    KeepsPhys.keeps t s.1 ∧ KeepsPhys.keeps t s.2.2.1 ∧ SliceIn (termLen t.scope) s.2.2.2.1) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx p →
    KeepsNames.keeps ctx s.1 ∧ KeepsNames.keeps ctx s.2.2.1) ∧
  (s.1.env, s.1.known, s.1.context, s.1.params) = (en.env, en.known, en.context, en.params)

private def WorkerAppRoute (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (x : In Engine.infer_compound.index) (route : WorkerSpine ⊕ WorkerInferAnswer) : Prop :=
  Sum.elim (WorkerPending t ev c x.1 x.2.2.2.2) (WorkerAppDone x) route

-- The final application loop uses both the original and the returned engine's
-- packed and extra slices, and the argument bounds returned by the first loop.
set_option hygiene false in
local macro "worker_spine_enter" : tactic => `(tactic| (
  obtain ⟨⟨r, inferred⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have headPost := child.2 legal ⟨pending.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h hp _ => headPost.2.1 t ht (pending.2.1 t ht h hp).1,
      fun ctx ht hk h hp => headPost.2.2.1 ctx ht hk (pending.2.2.1 ctx ht hk h hp).1,
      fun k h => headPost.2.2.2 k (pending.2.2.2.trans h)⟩
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨choice, _, loop, run⟩ := bind_call_ok run
    have tail := (ih _ _ _ _ _ loop).2 legal (by
      repeat' first | exact headPost.1.2 | exact ready.2.1 | exact ready.2.2.1 | exact pending.1.2.1 | exact pending.1.2.2.1 | exact trivial | constructor)))

private theorem worker_spine_tail (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (binary : U32 × U32) (args : WorkerPeel) (spine : WorkerSpine)
    (ready : TEUCFrame.holds t ev c en) (pending : WorkerPending t ev c en p spine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        WorkerAppDone (en, ck, env₁, e, p) out)
      (workerSpineTail (en, ck, env₁, e, p) binary args spine) := by
  intro calls ih q out rest run legal
  unfold workerSpineTail at run
  worker_spine_enter
  have phys := fun t ht h hp he =>
    let a := pending.2.1 t ht h hp
    tail.2.1 t ht (headPost.2.1 t ht a.1).2 hp a.2.1 trivial
      a.1.2.2.2.1 a.1.2.2.2.2.1 he a.2.2
  have names := fun ctx ht hk h hp =>
    let a := pending.2.2.1 ctx ht hk h hp
    tail.2.2.1 ctx ht hk (headPost.2.2.1 ctx ht hk a.1).2 hp a.2
      h.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.1
  have key := fun k (h : (en.env, en.known, en.context, en.params) = k) =>
    let same := pending.2.2.2.trans h
    tail.2.2.2 k (headPost.2.2.2 k same).2 (congrArg Prod.fst h)
      (congrArg (fun x => x.2.2.1) h) (congrArg Prod.fst same) (congrArg (fun x => x.2.2.1) same)
  have ret := (MBody.evalWith_lift_ok run).1
  cases choice <;> cases Result.ok_injective ret <;> exact ⟨phys, names, key⟩

set_option hygiene false in
local macro "worker_first_loop" : tactic => `(tactic| (
  obtain ⟨choice, _, step, guardRun⟩ := bind_call_ok guardRun
  have post := (ih _ _ _ _ _ step).2 legal (by
    repeat' first | exact ready | exact ready.2.1 | exact ready.2.2.1 | exact trivial | constructor)
  have phys := fun t ht h hp =>
    post.2.1 t ht h hp (peeled.2.1 t ht h hp).2.1 (peeled.2.1 t ht h hp).2.2
  have names := fun ctx ht hk h hp =>
    post.2.2.1 ctx ht hk h hp (peeled.2.2.1 ctx ht hk h hp).2 h.2.1
  have key := post.2.2.2 _ rfl rfl rfl
  have ret := (MBody.evalWith_lift_ok guardRun).1
  cases choice with
  | inl _ =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h hp _ => (phys t ht h hp).1, names,
      fun k h => (by cases h; exact key)⟩
  | inr s =>
    cases Result.ok_injective ret
    refine ⟨post.1.1, ?_, ?_, key.1⟩
    · intro t ht h hp
      have a := phys t ht h hp
      exact ⟨a.1.1, a.1.2.2.1, a.2⟩
    · intro ctx ht hk h hp
      have a := names ctx ht hk h hp
      exact ⟨a.1, a.2.2.1⟩))

private theorem worker_beta_domain (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (args : WorkerPeel) (binder : U32 × U32)
    (peeled : WorkerPending t ev c en p
      (en, args.1.1, args.1.2.1, args.1.2.2, env₁, args.1.2.2.len))
    (headBound : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      args.1.1.val < termLen t.scope)
    (lam : args.1.2.1.kind = .Lam) (binary : args.1.2.1.binary = .ok binder) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q →
        WorkerAppRoute t ev c (en, ck, env₁, e, p) route)
      (workerBetaDomain (en, ck, env₁, e, p) args binder) := by
  intro calls ih q route rest run legal
  unfold workerBetaDomain at run
  obtain ⟨hd, hb⟩ := packed_binary_fact t (d := binder.1) (b := binder.2) binary
  have bounds : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      binder.1.val < termLen t.scope ∧ binder.2.val < termLen t.scope := by
    intro t ht h hp
    have both := ((peeled.2.1 t ht h hp).2.1.2.2.1 lam)
    rw [hd, hb] at both
    exact both
  have ready : TEUCFrame.holds t ev c en := peeled.1
  have kept := WorkerKept.refl en
  worker_compound_child
  obtain ⟨⟨r, checked⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have front : CompoundKept p en checked :=
    ⟨fun t ht h hp => (post.2.1 t ht (kept.1 t ht h) (bounds t ht h hp).1).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ kept.2.2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨post.1.2, trivial, trivial⟩
  have front := front.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  rename_i dom
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c next := post.1.2
  worker_under_post
  cases res with
  | Err _ =>
    obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact worker_app_done (p := p) (en := en)
      ⟨fun t ht h hp =>
        (nbe.diagnostic.Engine.source_binder.phys_kept t _ _ _ annotate ht (ended.1.1 t ht h hp)
          (headBound t ht h hp)).2,
        fun ctx ht hk h =>
          (nbe.diagnostic.Engine.source_binder.names_kept ctx _ _ _ annotate ht hk (ended.1.2.1 ctx ht hk h)).2,
        (nbe.diagnostic.Engine.source_binder.key_kept _ _ _ _ annotate ended.1.2.2).2⟩
  | Ok bt =>
    have done := worker_beta own t ev c en ck env₁ e p args binder dom final bt
      (fun t ht h hp => (bounds t ht h hp).2) (fun t ht h hp => (peeled.2.1 t ht h hp).2.2)
      calls ih _ _ _ run legal ended.2 ended.1
    cases route
    · exact False.elim done
    exact done

private theorem worker_lam_kind {k : scope_backend.PackedKind}
    (test : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k .Lam = .ok true) :
    k = .Lam := by
  cases k <;> first | rfl | cases Result.ok_injective test

private theorem worker_compound_app (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerCompoundArm own t ev c .App := by
  open_worker_compound
  obtain ⟨⟨f, a⟩, binary, run⟩ := bind_lift_ok run
  obtain ⟨buf, update, run⟩ := bind_lift_ok run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨args, live, peel, run⟩ := bind_body_ok run
  have src := Ext.view_peel_apps_from_src (evalTransferWF_of_teuc hst ready) observe legal peel
  obtain ⟨_, cut⟩ := body_prefix _ _ peel
  have legal := allReplies_suffix (cut ▸ legal)
  have bounds : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      args.1.1.val < termLen t.scope ∧ SliceIn (termLen t.scope) args.1.2.2 := by
    intro t ht h hp
    have hv := nbe.Engine.view.phys_kept t en view observe ht h
    have ha : a.val < termLen t.scope := (packed_binary_fact t binary).2 ▸ (hp.2.1 kind).2
    exact peel_bounds_fact t src hv ht rfl (by decide) (array_update_bufIn_fact t update ha BufIn.zero)
  have peeled : WorkerPending t ev c en p
      (en, args.1.1, args.1.2.1, args.1.2.2, env₁, args.1.2.2.len) := by
    refine ⟨ready, ?_, ?_, rfl⟩
    · intro t ht h hp
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      exact ⟨h, (nbe.View.peel_apps_from.phys_kept t _ _ _ _ _ _ src ht hv).1.2.1,
        (bounds t ht h hp).2⟩
    · intro ctx ht hk h _
      have hv := nbe.Engine.view.names_kept ctx en view observe ht hk h
      exact ⟨h, (nbe.View.peel_apps_from.names_kept ctx _ _ _ _ _ _ src ht hk hv).1.2.1⟩
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth > en.depth_limit
  · obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans run)
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  replace run := (evalWith_dite_neg over).symm.trans run
  obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have post : WorkerAppRoute t ev c (en, ck, env₁, e, p) route := by
    by_cases check : ck = true
    · replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
      by_cases one : args.1.2.2.len = 1#usize
      · replace guardRun := (evalWith_dite_pos one).symm.trans guardRun
        obtain ⟨k, getKind, guardRun⟩ := bind_lift_ok guardRun
        obtain ⟨lam, test, guardRun⟩ := bind_lift_ok guardRun
        by_cases beta : lam = true
        · replace guardRun := (evalWith_dite_pos beta).symm.trans guardRun
          obtain ⟨binder, binary, guardRun⟩ := bind_lift_ok guardRun
          have lamKind := (packed_kind_fact t getKind).trans
            (worker_lam_kind (test.trans (congrArg Result.ok beta)))
          exact worker_beta_domain own t ev c en ck env₁ e p args binder peeled
            (fun t ht h hp => (bounds t ht h hp).1) lamKind binary calls ih _ _ _ guardRun legal
        cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg beta).symm.trans guardRun)).1
        exact peeled
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans guardRun)).1
      exact peeled
    replace guardRun := (evalWith_dite_neg check).symm.trans guardRun
    worker_first_loop
  cases route with
  | inr _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  | inl spine =>
    have pending : WorkerPending t ev c en p spine := post
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ guardRun
    have legal := allReplies_suffix (cut ▸ legal)
    exact worker_spine_tail own t ev c en ck env₁ e p (f, a) args spine ready pending calls ih _ _ _ run legal

private theorem Worker.Engine.infer_compound (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.infer_compound.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer_compound.index x)
      (members Engine.infer_compound.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer_compound own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ck, env₁, e, p⟩
  rw [show members Engine.infer_compound.index = Engine.infer_compound.member from
    member_eq% Engine.infer_compound.index] at run
  unfold Engine.infer_compound.member at run
  obtain ⟨kind, observe, run⟩ := bind_lift_ok run
  have same := packed_kind_fact t observe
  cases kind
  case App => exact worker_compound_app own t ev c hst en ck env₁ e p same calls ih q out rest run legal ready.1
  case Lam => exact worker_compound_lam own t ev c en ck env₁ e p same calls ih q out rest run legal ready.1
  case Pi => exact worker_compound_pi own t ev c hst en ck env₁ e p same calls ih q out rest run legal ready.1
  case Let => exact worker_compound_let own t ev c en ck env₁ e p same calls ih q out rest run legal ready.1
  case Proj => exact worker_compound_proj own t ev c hst en ck env₁ e p same calls ih q out rest run legal ready.1
  all_goals exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

local macro "return_worker_kept " kept:ident : tactic => `(tactic| (
  exact ⟨fun t ht h => ⟨trivial, $kept.1 t ht h⟩, fun ctx ht hk h => ⟨trivial, $kept.2.1 ctx ht hk h⟩,
    fun k h => ⟨trivial, $kept.2.2.trans h⟩⟩))

set_option hygiene false in
local macro "worker_decl_read " input:term " with " stop:tactic : tactic => `(tactic| (
  obtain ⟨⟨r, first⟩, _, decl, run⟩ := bind_body_ok run
  have src := Ext.decl_src (evalTransferWF_of_teuc hst $input) legal decl
  have found : WorkerKept _ first :=
    ⟨fun t ht h => (nbe.Engine.decl.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.decl.key_kept _ _ _ _ src rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    $stop:tactic
  rename_i d
  obtain ⟨_, cut⟩ := body_prefix _ _ decl
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.decl.teuc_wf t ev c _ _ _ $input src).2))

private theorem Worker.Engine.const_type (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.const_type.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.const_type.index x)
      (members Engine.const_type.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.const_type own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n, ls⟩
  rw [show members Engine.const_type.index = Engine.const_type.member from member_eq% Engine.const_type.index] at run
  unfold Engine.const_type.member at run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some => quiet_worker run
  worker_decl_read ready.1 with (return_worker_kept found)
  have wf := evalTransferWF_of_teuc hst fixed
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨levels, _, run⟩ := bind_lift_ok run
  by_cases mismatch : (d.params.len != levels.len) = true
  · replace run := (evalWith_dite_pos mismatch).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, err, run⟩ := bind_body_ok run
    have msg := Ext.universe_arity_src wf legal err
    obtain ⟨⟨_, last⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    have stopped : WorkerKept first last := by
      refine ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
      · intro t ht h
        refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
        intro f conv
        cases Result.ok_injective conv
        exact error.universe_arity.phys_kept t _ _ _ _ _ msg ht
      intro ctx ht hk h
      refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
      exact fun _ conv => names_from_error conv
    have done := found.trans stopped
    return_worker_kept done
  replace run := (evalWith_dite_neg mismatch).symm.trans run
  obtain ⟨⟨r, next⟩, _, sub, run⟩ := bind_body_ok run
  have root := Ext.subst_root_src wf legal sub
  have front := found.trans (d := next)
    ⟨fun t ht h => (nbe.Engine.subst_root.phys_kept t _ _ _ _ root ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_root.names_kept ctx _ _ _ _ root ht hk h).2,
      (nbe.Engine.subst_root.key_kept _ _ _ _ _ root rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept front
  obtain ⟨_, cut⟩ := body_prefix _ _ sub
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (WF.nbe.Engine.subst_root.teuc_wf t ev c _ _ _ _ fixed root).2
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial⟩
  have done := front.trans (d := last)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept done
  obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  return_worker_kept done

private theorem Worker.Engine.value_type (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.value_type.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.value_type.index x)
      (members Engine.value_type.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.value_type own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members Engine.value_type.index = Engine.value_type.member from member_eq% Engine.value_type.index] at run
  unfold Engine.value_type.member at run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨node, seen, run⟩ := bind_lift_ok run
  suffices post : WorkerKept en out.2 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, post.1 t ht h⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, post.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, post.2.2.trans h⟩⟩
  have fixed := ready.1
  cases node with
  | Neutral h sp =>
    have headNames (ctx : NamesFrameContext) (ht : TermsPhysOK ctx.t)
        (hk : NamesKeyOK ctx.rows ctx.t ctx.key) (keep : KeepsNames.keeps ctx en) :
        KeepsNames.keeps ctx h :=
      view_names_val_fact ctx seen
        (nbe.Engine.view.names_kept ctx en view observe ht hk keep)
    obtain ⟨s, mid, step, branch⟩ := MBody.evalWith_bind_ok run
    have front : (s = Sum.inl h ∧ mid = q) ∨ WorkerKept en out.2 := by
      by_cases empty : sp.bv = 0#32
      · replace step := (evalWith_dite_pos empty).symm.trans step
        obtain ⟨proj, _, step⟩ := bind_lift_ok step
        by_cases isProj : proj = true
        · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos isProj).symm.trans step)
          exact .inl ⟨(Result.ok_injective ret).symm, stop⟩
        replace step := (evalWith_dite_neg isProj).symm.trans step
        obtain ⟨⟨r, last⟩, _, call, step⟩ := bind_call_ok step
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective ret
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
        cases Result.ok_injective ret
        have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
        exact .inr ⟨fun t ht h => (post.2.1 t ht h).2,
          fun ctx ht hk h => (post.2.2.1 ctx ht hk h (headNames ctx ht hk h)).2, (post.2.2.2 _ rfl).2⟩
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg empty).symm.trans step)
      exact .inl ⟨(Result.ok_injective ret).symm, stop⟩
    rcases front with ⟨eq, same⟩ | done
    case inr => exact done
    subst s mid
    obtain ⟨hit, _, run⟩ := bind_lift_ok branch
    cases hit
    case some =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact WorkerKept.refl en
    obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
    have post := worker_guard_kept (child := fun engine => MBody.call
      Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
      ((h, sp), engine)) (WorkerKept.refl en) (by
        intro depth result stop live call
        have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok call)).2 legal ⟨trivial, fixed⟩
        exact ⟨fun t ht h => (post.2.1 t ht h).2,
          fun ctx ht hk h => (post.2.2.1 ctx ht hk (headNames ctx ht hk h) h).2, (post.2.2.2 _ rfl).2⟩) guarded
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact post
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact post
  | Str _ =>
    have src := Ext.string_type_src (evalTransferWF_of_teuc hst fixed) legal
      (MBody.evalWith_ofBody_ok run)
    exact ⟨fun t ht h => (nbe.Engine.string_type.phys_kept t _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.string_type.names_kept ctx _ _ src ht hk h).2,
      (nbe.Engine.string_type.key_kept _ _ _ src rfl).2⟩
  | Nat _ =>
    obtain ⟨⟨r, found⟩, mid, step, run⟩ := bind_body_ok run
    have src := Ext.known_src (evalTransferWF_of_teuc hst fixed) legal step
    have front : WorkerKept en found :=
      ⟨fun t ht h => (nbe.Engine.impl.known.phys_kept t _ _ _ _ src ht h (fun _ _ => trivial)).2,
        fun ctx ht hk h => (nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)).1.2,
        (nbe.Engine.impl.known.key_kept _ _ _ _ _ src rfl).2⟩
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    | Ok n =>
      obtain ⟨_, cut⟩ := body_prefix _ _ step
      have fixed := (WF.nbe.Engine.impl.known.teuc_wf t ev c _ _ _ _ fixed src).2
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, named, run⟩ := bind_body_ok run
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      have mk := Ext.named_src (evalTransferWF_of_teuc hst fixed) (allReplies_suffix (cut ▸ legal)) named
      refine ⟨fun t ht h => (nbe.Engine.named.phys_kept t _ _ _ _ mk ht (front.1 t ht h)).2,
        ?_, (nbe.Engine.named.key_kept _ _ _ _ _ mk front.2.2).2⟩
      intro ctx ht hk h
      have hn := nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)
      exact (nbe.Engine.named.names_kept ctx _ _ _ _ mk ht hk hn.1.2 hn.2).2
  | «Sort» _ =>
    obtain ⟨⟨_, _⟩, _, succ, run⟩ := bind_body_ok run
    have up := Ext.universes_succ_src (evalTransferWF_of_teuc hst fixed) legal succ
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    refine ⟨fun t ht h => (nbe.Engine.sort.phys_kept t _ _ _ mk ht h).2, ?_,
      (nbe.Engine.sort.key_kept _ _ _ _ mk rfl).2⟩
    intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := h
    have newer := (term.Universes.succ.names_kept ctx _ _ _ up ht hk levels).2
    exact (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk
      ⟨ht', env, packed, extra, ⟨newer, slots⟩, fail⟩).2
  | Unused =>
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h => (nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht h).2,
      fun ctx ht hk h => (nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk h).2,
      (nbe.Engine.fail_str.key_kept _ _ _ _ failRun rfl).2⟩
  | _ =>
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
    have front : WorkerKept en next :=
      ⟨fun t ht h => (post.2.1 t ht h).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact front
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    first
    | refine ⟨?_, fun ctx ht hk h =>
        (nbe.Engine.push.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h) trivial).2,
        (nbe.Engine.push.key_kept _ _ _ _ mk front.2.2).2⟩
      intro t ht h
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      have lam := nbe.View.val.phys_kept t _ _ _ seen ht hv
      exact (nbe.Engine.push.phys_kept t _ _ _ mk ht (front.1 t ht h) lam.2).2
    | exact ⟨fun t ht h => (nbe.Engine.sort.phys_kept t _ _ _ mk ht (front.1 t ht h)).2,
        fun ctx ht hk h => (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h)).2,
        (nbe.Engine.sort.key_kept _ _ _ _ mk front.2.2).2⟩

worker_member Engine.type_level (en, ty) ih legal ready run =>
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth > en.depth_limit
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  replace run := (evalWith_dite_neg over).symm.trans run
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨trivial, ready.1⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact ⟨fun t ht h => post.2.1 t ht h,
    fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩

worker_member Engine.lam_domain (en, v) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨slot, _, run⟩ := bind_lift_ok run
  obtain ⟨s, decoded, run⟩ := bind_lift_ok run
  cases s with
  | inr out =>
    cases hval : slot.val with
    | LamType d _ _ =>
      rw [hval] at decoded
      have outEq : (core.result.Result.Ok d, en) = out :=
        Sum.inr.inj (Result.ok_injective decoded)
      subst out
      quiet_worker run
    | _ =>
      rw [hval] at decoded
      simp at decoded
  | inl pair =>
    by_cases cached : (slot.whnf_or_domain != nbe.NONE) = true
    · replace run := (evalWith_dite_pos cached).symm.trans run
      quiet_worker run
    replace run := (evalWith_dite_neg cached).symm.trans run
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial, trivial⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
        fun k h => post.2.2.2 k h⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, update, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, ?_, fun k h => post.2.2.2 k h⟩
    · intro t ht h
      have kept := (post.2.1 t ht h).2
      exact ⟨trivial, kept.1, ⟨vecTermsIn_index_mut_update update kept.2.1 rfl, kept.2.1.2⟩, kept.2.2⟩
    intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := (post.2.2.1 ctx ht hk h).2
    exact ⟨trivial, ht', env, packed, extra, ⟨levels, SlotNamesIn.update slots update rfl⟩, fail⟩

worker_member Engine.head_type (en, head) ih legal ready run =>
  cases head with
  | Var _ _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | Local _ =>
    have ret := (MBody.evalWith_lift_ok run).1
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | Const _ _ _ =>
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial, trivial⟩
    exact ⟨post.2.1, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, post.2.2.2⟩
  | Proj _ _ _ =>
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have step := ih _ _ _ _ _ call
    have post := step.2 legal ⟨ready.1, trivial⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨post.2.1, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, post.2.2.2⟩
    obtain ⟨_, cut⟩ := step.1
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
      ⟨post.1.2, trivial, trivial, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
      fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2 hn,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

local macro "worker_instantiate_tail " ih:ident legal:ident step:ident post:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨_, cut⟩ := $step.1
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 (allReplies_suffix (cut ▸ $legal))
      ⟨$post.1.2, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht ($post.2.1 t ht h.1).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk ($post.2.2.1 ctx ht hk h.1).2,
      fun k h => tail.2.2.2 k ($post.2.2.2 k h.1).2⟩))

local macro "worker_after_instantiate " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok $run
    have step := $ih _ _ _ _ _ call
    have post := step.2 $legal ⟨$ready.2.1, trivial, trivial⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h.1).2⟩,
        fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h.1).2⟩, fun k h => post.2.2.2 k h.1⟩
    worker_instantiate_tail $ih $legal step post run))

worker_member Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_after_instantiate ih legal ready run

worker_member Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_after_instantiate ih legal ready run

worker_member Engine.instantiate (en, p, a) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v with
  | Pi _ _ _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached
    case some => quiet_worker run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial, trivial, trivial⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
        fun k h => post.2.2.2 k h⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  | LamType _ _ _ =>
    obtain ⟨⟨_, _⟩, grow, run⟩ := bind_lift_ok run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ ready.1 grow).2
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => post.2.1 t ht (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h).2,
      fun ctx ht hk h => post.2.2.1 ctx ht hk (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h).2,
      fun k h => post.2.2.2 k (nbe.Engine.extend.key_kept k _ _ _ _ grow h).2⟩
  | _ => exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

worker_member Engine.is_prop_type (en, ty) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial⟩
  have front : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept front
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept front
  obtain ⟨_, cut⟩ := step.1
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨answer, last⟩, _, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have done : WorkerKept en last := by
    obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
    by_cases over : depth > first.depth_limit
    · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)).1
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact front.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
        fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
        (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩
    replace guardRun := (evalWith_dite_neg over).symm.trans guardRun
    obtain ⟨⟨_, _⟩, _, child, guardRun⟩ := bind_call_ok guardRun
    have tail := (ih _ _ _ _ _ child).2 valid ⟨trivial, post.1.2⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective ret
    exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2, fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2,
      (tail.2.2.2 _ rfl).2⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases answer
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept done
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  return_worker_kept done

worker_member Engine.local (en, i) ih legal ready run =>
  obtain ⟨index, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, branch, run⟩ := bind_lift_ok run
  cases s with
  | inr ans =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    split at branch <;> try split at branch
    all_goals cases Result.ok_injective branch
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | inl u =>
    cases u
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
    have front : WorkerKept en next :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      return_worker_kept front
    by_cases grow : alloc.vec.Vec.len next.local_values ≤ index
    case pos =>
      replace ret := (ite_eq_left grow).symm.trans ret
      iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      return_worker_kept front
    replace ret := (ite_eq_right grow).symm.trans ret
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    return_worker_kept front

worker_member Engine.make_local (en, i) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨entry, read, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h => nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht h,
      fun ctx ht hk h => nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_str.key_kept k _ _ _ failRun h⟩
  | some pair =>
    obtain ⟨hit, _, lookup, run⟩ := bind_body_ok run
    cases hit
    case some => quiet_worker run
    obtain ⟨_, cut⟩ := body_prefix _ _ lookup
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨ready.1, trivial, trivial⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
        fun k h => post.2.2.2 k h⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, make, ret⟩ := bind_eq_ok ret
    obtain ⟨_, pushed, ret⟩ := bind_eq_ok ret
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, fun ctx ht hk h => ⟨trivial,
      (nbe.Engine.push.names_kept ctx _ _ _ make ht hk (post.2.2.1 ctx ht hk h).2 trivial).2⟩,
      fun k h => ⟨trivial, (nbe.Engine.push.key_kept k _ _ _ make (post.2.2.2 k h).2).2⟩⟩
    intro t ht h
    have kept := (nbe.Engine.push.phys_kept t _ _ _ make ht (post.2.1 t ht h).2 trivial).2
    have bound := (locals_get_fact t read h.2.2.1).2
    exact ⟨trivial, kept.1, ⟨kept.2.1.1, locals_push_in pushed kept.2.1 bound⟩, kept.2.2⟩

set_option hygiene false in
local macro "worker_memo_guard" : tactic => `(tactic| (
  obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
  by_cases over : depth > en.depth_limit
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  replace guardRun := (evalWith_dite_neg over).symm.trans guardRun
  obtain ⟨⟨_, _⟩, _, child, guardRun⟩ := bind_call_ok guardRun
  have tail := (ih _ _ _ _ _ child).2 legal ⟨trivial, ready.1⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok guardRun).1
  cases Result.ok_injective ret
  exact ⟨fun t ht h hp => tail.2.1 t ht hp h, fun ctx ht hk h hp => tail.2.2.1 ctx ht hk hp h,
    fun k h => tail.2.2.2 k h⟩))

private theorem Worker.Engine.eval_memo (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_memo.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_memo.index x)
      (members Engine.eval_memo.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_memo own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, e, p⟩
  rw [show members Engine.eval_memo.index = Engine.eval_memo.member from member_eq% Engine.eval_memo.index] at run
  unfold Engine.eval_memo.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨free, _, run⟩ := bind_lift_ok run
  by_cases localEnv : free = true
  · replace run := (evalWith_dite_pos localEnv).symm.trans run
    obtain ⟨bound, _, run⟩ := bind_lift_ok run
    by_cases nonzero : (bound != 0#u16) = true
    · have guardRun := (evalWith_dite_pos nonzero).symm.trans run
      worker_memo_guard
    replace run := (evalWith_dite_neg nonzero).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached
    case some =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    obtain ⟨⟨r, next⟩, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have post : workerPhys Engine.eval_memo.index (en, env₁, e, p) (r, next) ∧
        workerNames Engine.eval_memo.index (en, env₁, e, p) (r, next) ∧
        workerKey Engine.eval_memo.index (en, env₁, e, p) (r, next) := by worker_memo_guard
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Ok => obtain ⟨_, _, ret⟩ := bind_eq_ok ret; cases Result.ok_injective ret; exact post
    cases Result.ok_injective ret
    exact post
  replace run := (evalWith_dite_neg localEnv).symm.trans run
  obtain ⟨⟨key, keyed⟩, mid, keyRun, run⟩ := bind_body_ok run
  have src := Ext.fast_key_env_inline_src (evalTransferWF_of_teuc hst ready.1) legal keyRun
  have fixed := (WF.nbe.Engine.fast_key_env_inline.teuc_wf t ev c _ _ _ _ _ ready.1 src).2
  have front : WorkerKept en keyed :=
    ⟨fun t ht h => (nbe.Engine.fast_key_env_inline.phys_kept t _ _ _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.fast_key_env_inline.names_kept ctx _ _ _ _ _ src ht hk h).2,
      (nbe.Engine.fast_key_env_inline.key_kept _ _ _ _ _ _ src rfl).2⟩
  cases key
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ => ⟨trivial, front.1 t ht h⟩, fun ctx ht hk h _ => ⟨trivial, front.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, front.2.2.trans h⟩⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ keyRun
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨fixed, trivial, trivial, trivial⟩
  exact ⟨fun t ht h hp => tail.2.1 t ht (front.1 t ht h) hp,
    fun ctx ht hk h hp => tail.2.2.1 ctx ht hk (front.2.1 ctx ht hk h) hp,
    fun k h => tail.2.2.2 k (front.2.2.trans h)⟩

private theorem worker_binder_bounds {p : scope_backend.PackedNode} {pk : scope_backend.PackedKind}
    {dom body : U32} (read : scope_backend.PackedNode.impl.kind p = .ok pk)
    (classify : (match pk with
      | .Lam => Result.ok true
      | .Pi => Result.ok true
      | _ => Result.ok false) = .ok true)
    (binary : scope_backend.PackedNode.binary p = .ok (dom, body)) :
    ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope ∧ body.val < termLen t.scope := by
  intro t hp
  obtain ⟨hd, hb⟩ := packed_binary_fact t binary
  rw [← hd, ← hb]
  have kind := packed_kind_fact t read
  cases pk <;> cases Result.ok_injective classify
  · exact hp.2.2.1 kind
  · exact hp.2.2.2.1 kind

private def workerBinderProbe (self : nbe.Engine) (key : nbe.EnvId) (p : scope_backend.PackedNode)
    (eval_key : U64) : Result WorkerInferAnswer := do
  let (p1, t) ←
    table.Table.probe nbe.V.Insts.CoreMarkerCopy
      nbe.V.Insts.CoreDefaultDefault self.s.eval eval_key
  match p1 with
  | table.Probe.Found v =>
    Result.ok (.Ok v,
      { self with s := { self.s with eval := t } })
  | table.Probe.Vacant slot =>
    if self.depth >= self.depth_limit
    then
      let (f, self1) ←
        nbe.Engine.fail_depth_limit
          { self with s := { self.s with eval := t } }
      Result.ok (.Err f, self1)
    else
      let (d, b1) ← scope_backend.PackedNode.binary p
      let pk1 ← scope_backend.PackedNode.impl.kind p
      let b2 ←
        scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq pk1
          scope_backend.PackedKind.Lam
      if b2
      then
        let (v, self1) ←
          nbe.Engine.push { self with s := { self.s with eval := t } }
            (nbe.Val.Lam d key b1)
        let t1 ←
          table.Table.insert_at nbe.V.Insts.CoreMarkerCopy
            nbe.V.Insts.CoreDefaultDefault self1.s.eval slot eval_key v
        Result.ok (.Ok v,
          { self1 with s := { self1.s with eval := t1 } })
      else
        let (v, self1) ←
          nbe.Engine.push { self with s := { self.s with eval := t } }
            (nbe.Val.Pi d key b1)
        let t1 ←
          table.Table.insert_at nbe.V.Insts.CoreMarkerCopy
            nbe.V.Insts.CoreDefaultDefault self1.s.eval slot eval_key v
        Result.ok (.Ok v,
          { self1 with s := { self1.s with eval := t1 } })

private theorem worker_binder_probe_kept {en : nbe.Engine} {key : nbe.EnvId} {p : scope_backend.PackedNode}
    {e : U32} {evalKey : U64} {out : WorkerInferAnswer}
    (bounds : ∀ {dom body}, scope_backend.PackedNode.binary p = .ok (dom, body) →
      ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope ∧ body.val < termLen t.scope)
    (probe : workerBinderProbe en key p evalKey = .ok out) :
    workerPhys Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerNames Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerKey Engine.eval_memo_keyed.index (en, key, e, p) out := by
  unfold workerBinderProbe at probe
  obtain ⟨⟨slot, cache⟩, _, probe⟩ := bind_eq_ok probe
  cases slot
  case Found =>
    cases Result.ok_injective probe
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  dsimp only at probe
  split at probe
  · obtain ⟨⟨_, _⟩, failRun, probe⟩ := bind_eq_ok probe
    cases Result.ok_injective probe
    exact ⟨fun t ht h _ => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  obtain ⟨⟨dom, body⟩, binary, probe⟩ := bind_eq_ok probe
  have bounds := bounds binary
  iterate 2 obtain ⟨_, _, probe⟩ := bind_eq_ok probe
  split at probe
  all_goals
    obtain ⟨⟨_, _⟩, push, probe⟩ := bind_eq_ok probe
    obtain ⟨_, _, probe⟩ := bind_eq_ok probe
    cases Result.ok_injective probe
    exact ⟨fun t ht h hp => nbe.Engine.push.phys_kept t _ _ _ push ht h (bounds t hp),
      fun ctx ht hk h _ => nbe.Engine.push.names_kept ctx _ _ _ push ht hk h trivial,
      fun k h => nbe.Engine.push.key_kept k _ _ _ push h⟩

private theorem worker_keyed_guard {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {c : synthetic.Context} {en : nbe.Engine} {key : nbe.EnvId} {p : scope_backend.PackedNode}
    {e : U32} {calls : ∀ i, In i → Core pureSignature (Out i)} {q mid : Cursor pureSignature}
    {out : WorkerInferAnswer}
    (ih : ∀ i y, CoreSpec (workerSpec own t ev c i y) (calls i y))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t ev c Engine.eval_memo_keyed.index (en, key, e, p))
    (guardRun :
      let guard := workerInferGuard en (fun engine =>
        MBody.call Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
          ((key, p), engine))
      guard.evalWith calls guard.entry q = .ok (out, mid)) :
    workerPhys Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerNames Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerKey Engine.eval_memo_keyed.index (en, key, e, p) out := by
  dsimp only [workerInferGuard] at guardRun
  worker_memo_guard

worker_member Engine.eval_memo_keyed (en, key, e, p) ih legal ready run =>
  by_cases trial : key >= en.first_trial_env
  · replace run := (evalWith_dite_pos trial).symm.trans run
    exact ((ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready).2
  replace run := (evalWith_dite_neg trial).symm.trans run
  obtain ⟨evalKey, _, run⟩ := bind_lift_ok run
  obtain ⟨pk, read, run⟩ := bind_lift_ok run
  obtain ⟨binder, classify, run⟩ := bind_lift_ok run
  by_cases direct : binder = true
  · replace run := (evalWith_dite_pos direct).symm.trans run
    have probe := (MBody.evalWith_lift_ok run).1
    exact worker_binder_probe_kept (en := en) (key := key) (p := p) (e := e) (evalKey := evalKey)
      (fun binary => worker_binder_bounds read (direct ▸ classify) binary) probe
  replace run := (evalWith_dite_neg direct).symm.trans run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨r, next⟩, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have post := worker_keyed_guard (en := en) (key := key) (e := e) (p := p) ih legal ready guardRun
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Ok => obtain ⟨_, _, ret⟩ := bind_eq_ok ret; cases Result.ok_injective ret; exact post
  cases Result.ok_injective ret
  exact post

open Lean Meta Elab Term in
local elab "worker_leaf_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.eval_leaf.member).value? | throwError "missing eval_leaf body"
  let body := e.bindingBody!.consumeMData
  unless body.isAppOf ``MBody.bind do throwError "expected kind lookup"
  return e.updateLambdaE! e.bindingDomain! body.appArg!

private noncomputable def workerLeafKind :
    In Engine.eval_leaf.index → scope_backend.PackedKind →
      MBody pureSignature (Fin 147) In Out (Out Engine.eval_leaf.index) := worker_leaf_kind_body

private def WorkerLeafArm (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (kind : scope_backend.PackedKind) : Prop :=
  ∀ (en : nbe.Engine) (env₁ : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode),
    p.kind = kind →
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en →
        workerPhys Engine.eval_leaf.index (en, env₁, e, p) out ∧
        workerNames Engine.eval_leaf.index (en, env₁, e, p) out ∧
        workerKey Engine.eval_leaf.index (en, env₁, e, p) out)
      (workerLeafKind (en, env₁, e, p) kind)

set_option hygiene false in
local macro "open_worker_leaf" : tactic => `(tactic| (
  intro en env₁ e p kind calls ih q out rest run legal ready
  unfold workerLeafKind at run))

private theorem worker_leaf_sort (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerLeafArm own t ev c .Sort := by
  open_worker_leaf
  obtain ⟨level, _, run⟩ := bind_lift_ok run
  by_cases zero : level = 0#u32
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    · cases Result.ok_injective ret
      exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ => nbe.Engine.sort.phys_kept t _ _ _ mk ht h,
      fun ctx ht hk h _ => nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk h,
      fun k h => nbe.Engine.sort.key_kept k _ _ _ mk h⟩
  replace run := (evalWith_dite_neg zero).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨_, imported⟩, _, imp, run⟩ := bind_body_ok run
  have src := Ext.import_level_src (evalTransferWF_of_teuc hst ready) legal imp
  have fixed := (WF.nbe.Engine.import_level.teuc_wf t ev c _ _ _ ready src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ imp
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, sub⟩, _, subRun, run⟩ := bind_body_ok run
  have src' := Ext.subst_level_src (evalTransferWF_of_teuc hst fixed) valid subRun
  have first : WorkerKept en imported :=
    ⟨fun t ht h => (nbe.Engine.import_level.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.import_level.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.import_level.key_kept _ _ _ _ src rfl).2⟩
  have second : WorkerKept imported sub :=
    ⟨fun t ht h => (nbe.Engine.subst_level.phys_kept t _ _ _ _ src' ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_level.names_kept ctx _ _ _ _ src' ht hk h).2,
      (nbe.Engine.subst_level.key_kept _ _ _ _ _ src' rfl).2⟩
  have front := first.trans second
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  split at ret
  · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ => nbe.Engine.sort.phys_kept t _ _ _ mk ht (front.1 t ht h),
      fun ctx ht hk h _ => nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h),
      fun k h => nbe.Engine.sort.key_kept k _ _ _ mk (front.2.2.trans h)⟩
  cases Result.ok_injective ret
  exact ⟨fun t ht h _ => nbe.Engine.sort.phys_kept t _ _ _ mk ht (front.1 t ht h),
    fun ctx ht hk h _ => nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h),
    fun k h => nbe.Engine.sort.key_kept k _ _ _ mk (front.2.2.trans h)⟩

private theorem worker_leaf_const (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerLeafArm own t ev c .Const := by
  open_worker_leaf
  obtain ⟨n, unary, run⟩ := bind_lift_ok run
  cases Result.ok_injective unary
  obtain ⟨empty, _, run⟩ := bind_lift_ok run
  by_cases mono : empty = true
  · replace run := (evalWith_dite_pos mono).symm.trans run
    obtain ⟨⟨_, _⟩, _, mk, run⟩ := bind_body_ok run
    have src := Ext.constant_src (evalTransferWF_of_teuc hst ready) legal mk
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ => nbe.Engine.constant.phys_kept t _ _ _ _ src ht h,
      fun ctx ht hk h hp => nbe.Engine.constant.names_kept ctx _ _ _ _ src ht hk h
        (const_name_of_packed ht hk hp kind),
      fun k h => nbe.Engine.constant.key_kept k _ _ _ _ src h⟩
  replace run := (evalWith_dite_neg mono).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨_, imported⟩, _, imp, run⟩ := bind_body_ok run
  have src := Ext.const_levels_src (evalTransferWF_of_teuc hst ready) legal imp
  have fixed := (WF.nbe.Engine.const_levels.teuc_wf t ev c _ _ _ ready src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ imp
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, sub⟩, _, subRun, run⟩ := bind_body_ok run
  have src' := Ext.subst_list_src (evalTransferWF_of_teuc hst fixed) valid subRun
  have first : WorkerKept en imported :=
    ⟨fun t ht h => (nbe.Engine.const_levels.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.const_levels.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.const_levels.key_kept _ _ _ _ src rfl).2⟩
  have second : WorkerKept imported sub :=
    ⟨fun t ht h => (nbe.Engine.subst_list.phys_kept t _ _ _ _ src' ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_list.names_kept ctx _ _ _ _ src' ht hk h).2,
      (nbe.Engine.subst_list.key_kept _ _ _ _ _ src' rfl).2⟩
  have front := first.trans second
  obtain ⟨_, cut⟩ := body_prefix _ _ subRun
  have live := (WF.nbe.Engine.subst_list.teuc_wf t ev c _ _ _ _ fixed src').2
  obtain ⟨⟨v, last⟩, _, mk, run⟩ := bind_body_ok run
  have made := Ext.constant_src (evalTransferWF_of_teuc hst live) (allReplies_suffix (cut ▸ valid)) mk
  have post : workerPhys Engine.eval_leaf.index (en, env₁, e, p) (.Ok v, last) ∧
      workerNames Engine.eval_leaf.index (en, env₁, e, p) (.Ok v, last) ∧
      workerKey Engine.eval_leaf.index (en, env₁, e, p) (.Ok v, last) :=
    ⟨fun t ht h _ => nbe.Engine.constant.phys_kept t _ _ _ _ made ht (front.1 t ht h),
      fun ctx ht hk h hp => nbe.Engine.constant.names_kept ctx _ _ _ _ made ht hk
        (front.2.1 ctx ht hk h) (const_name_of_packed ht hk hp kind),
      fun k h => nbe.Engine.constant.key_kept k _ _ _ _ made (front.2.2.trans h)⟩
  obtain ⟨i, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  by_cases base : i < len
  · replace run := (evalWith_dite_pos base).symm.trans run
    obtain ⟨_, _, _, run⟩ := bind_body_ok run
    have ret := (MBody.evalWith_lift_ok run).1
    split at ret
    · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact post
    cases Result.ok_injective ret
    exact post
  cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg base).symm.trans run)).1
  exact post

private theorem Worker.Engine.eval_leaf (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_leaf.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_leaf.index x)
      (members Engine.eval_leaf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_leaf own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, e, p⟩
  rw [show members Engine.eval_leaf.index = Engine.eval_leaf.member from
    member_eq% Engine.eval_leaf.index] at run
  unfold Engine.eval_leaf.member at run
  obtain ⟨kind, observe, run⟩ := bind_lift_ok run
  have same := packed_kind_fact t observe
  cases kind
  case «Sort» => exact worker_leaf_sort own t ev c hst en env₁ e p same calls ih q out rest run legal ready.1
  case Const => exact worker_leaf_const own t ev c hst en env₁ e p same calls ih q out rest run legal ready.1
  case Free =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial⟩
    exact ⟨fun t ht h _ => post.2.1 t ht h, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  case Nat | Str =>
    obtain ⟨⟨_, _⟩, _, lit, run⟩ := bind_body_ok run
    have src := Ext.literal_src (evalTransferWF_of_teuc hst ready.1) legal lit
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ => nbe.Engine.literal.phys_kept t _ _ _ src ht h,
      fun ctx ht hk h _ => nbe.Engine.literal.names_kept ctx _ _ _ src ht hk h,
      fun k h => nbe.Engine.literal.key_kept k _ _ _ src h⟩
  all_goals exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

private theorem Worker.Engine.checked_head_type (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.checked_head_type.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.checked_head_type.index x)
      (members Engine.checked_head_type.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.checked_head_type own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, head⟩
  rw [show members Engine.checked_head_type.index = Engine.checked_head_type.member from
    member_eq% Engine.checked_head_type.index] at run
  unfold Engine.checked_head_type.member at run
  cases head with
  | Proj _ _ _ =>
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have step := ih _ _ _ _ _ call
    have post := step.2 legal ⟨ready.1, trivial⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨post.2.1, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, post.2.2.2⟩
    obtain ⟨_, cut⟩ := step.1
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
      ⟨post.1.2, trivial, trivial, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
      fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2 hn,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩
  | Const _ _ _ =>
    obtain ⟨⟨r, checked⟩, _, validate, run⟩ := bind_body_ok run
    have src := Ext.check_constant_src (evalTransferWF_of_teuc hst ready.1) legal validate
    have front : WorkerKept en checked :=
      ⟨fun t ht h => (nbe.Engine.check_constant.phys_kept t _ _ _ _ src ht h).2,
        fun ctx ht hk h => (nbe.Engine.check_constant.names_kept ctx _ _ _ _ src ht hk h).2,
        (nbe.Engine.check_constant.key_kept _ _ _ _ _ src rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨trivial, front.1 t ht h⟩, fun ctx ht hk h _ => ⟨trivial, front.2.1 ctx ht hk h⟩,
        fun k h => ⟨trivial, front.2.2.trans h⟩⟩
    obtain ⟨_, cut⟩ := body_prefix _ _ validate
    have fixed := (WF.nbe.Engine.check_constant.teuc_wf t ev c _ _ _ _ ready.1 src).2
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
      ⟨fixed, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (front.1 t ht h),
      fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (front.2.1 ctx ht hk h) hn,
      fun k h => tail.2.2.2 k (front.2.2.trans h)⟩
  | _ =>
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial⟩
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h hn => post.2.2.1 ctx ht hk h hn,
      fun k h => post.2.2.2 k h⟩

worker_member Engine.spine_type (en, head, sp, checked) ih legal ready run =>
  obtain ⟨s, mid, step, branch⟩ := MBody.evalWith_bind_ok run
  by_cases check : checked = true
  case' pos => replace step := (evalWith_dite_pos check).symm.trans step
  case' neg => replace step := (evalWith_dite_neg check).symm.trans step
  all_goals
    obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok step
    have child := ih _ _ _ _ _ call
    have post := child.2 legal ⟨ready.1, trivial⟩
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases r
    case Err =>
      cases Result.ok_injective ret
      cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h hn => post.2.2.1 ctx ht hk h hn,
        fun k h => post.2.2.2 k h⟩
    cases Result.ok_injective ret
    obtain ⟨_, cut⟩ := child.1
    have valid := allReplies_suffix (cut ▸ legal)
    iterate 4 obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨s, _, loop, branch⟩ := bind_call_ok branch
    have tail := (ih _ _ _ _ _ loop).2 valid
      ⟨trivial, post.1.2, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, post.1.2.2.1, post.1.2.2.2.1, ready.1.2.1, ready.1.2.2.1⟩
    cases s <;> cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · intro t ht h
        have h1 := (post.2.1 t ht h).2
        exact tail.2.1 t ht h1 trivial h1.2.2.2.1 h1.2.2.2.2.1
      · intro ctx ht hk h hn
        have h1 := (post.2.2.1 ctx ht hk h hn).2
        exact tail.2.2.1 ctx ht hk h1 hn h1.2.2.1 h1.2.2.2.1 h1.2.1 h.2.1
      · intro k h
        have h1 := (post.2.2.2 k h).2
        exact tail.2.2.2 k h1 (congrArg Prod.fst h1) (congrArg (fun x => x.2.2.1) h1)
          (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)

worker_member Engine.checked_type (en, v) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
  have post := worker_guard_kept (child := fun engine => MBody.call
    Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index
    (v, engine)) (WorkerKept.refl en) (by
      intro depth result stop live call
      have child := (ih _ _ _ _ _ (MBody.evalWith_call_ok call)).2 legal ⟨trivial, ready.1⟩
      exact ⟨fun t ht h => (child.2.1 t ht h).2,
        fun ctx ht hk h => (child.2.2.1 ctx ht hk h).2, (child.2.2.2 _ rfl).2⟩) guarded
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept post
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  return_worker_kept post

local macro "worker_extend_infer " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨_, _⟩, grow, run⟩ := bind_lift_ok $run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ $ready.2.1 grow).2
    have post := ($ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 $legal ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => post.2.1 t ht (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h.1).2,
      fun ctx ht hk h => post.2.2.1 ctx ht hk (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h.1).2,
      fun k h => post.2.2.2 k (nbe.Engine.extend.key_kept k _ _ _ _ grow h.1).2⟩))

worker_member Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_infer ih legal ready run

worker_member Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_infer ih legal ready run

worker_member Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_infer ih legal ready run

local macro "worker_extend_sort_tail " ih:ident legal:ident step:ident post:ident r:ident
    run:ident front:ident names:ident key:ident : tactic =>
  `(tactic| (
    cases ($r)
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok $run).1
      exact ⟨fun t ht _ h => ⟨trivial, $front t ht h.1⟩, fun ctx ht hk h => ⟨trivial, $names ctx ht hk h.1⟩,
        fun k h => ⟨trivial, $key k h.1⟩⟩
    obtain ⟨_, cut⟩ := $step.1
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 (allReplies_suffix (cut ▸ $legal))
      ⟨$post.1.2, trivial, trivial, trivial⟩
    exact ⟨fun t ht cap h => tail.2.1 t ht ($front t ht h.1) cap,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk ($names ctx ht hk h.1),
      fun k h => tail.2.2.2 k ($key k h.1)⟩))

local macro "worker_extend_sort " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨_, _⟩, grow, run⟩ := bind_lift_ok $run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ $ready.2.1 grow).2
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have step := $ih _ _ _ _ _ call
    have post := step.2 $legal ⟨fixed, trivial, trivial, trivial⟩
    have front := fun t ht h => (post.2.1 t ht (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h).2).2
    have names := fun ctx ht hk h =>
      (post.2.2.1 ctx ht hk (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h).2).2
    have key := fun k h => (post.2.2.2 k (nbe.Engine.extend.key_kept k _ _ _ _ grow h).2).2
    worker_extend_sort_tail $ih $legal step post r run front names key))

worker_member Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_sort ih legal ready run

worker_member Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_sort ih legal ready run

worker_member Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h.1).2⟩,
      fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h.1).2⟩, fun k h => post.2.2.2 k h.1⟩
  obtain ⟨_, cut⟩ := step.1
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, second⟩, _, check, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ check
  have checked := child.2 valid ⟨post.1.2, trivial⟩
  have front : WorkerKept en second :=
    ⟨fun t ht h => (checked.2.1 t ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (checked.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2,
      (checked.2.2.2 _ (post.2.2.2 _ rfl).2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, front.1 t ht h.1⟩, fun ctx ht hk h => ⟨trivial, front.2.1 ctx ht hk h.1⟩,
      fun k h => ⟨trivial, front.2.2.trans h.1⟩⟩
  obtain ⟨_, cut⟩ := child.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ valid))
    ⟨checked.1.2, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (front.1 t ht h.1),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (front.2.1 ctx ht hk h.1),
    fun k h => tail.2.2.2 k (front.2.2.trans h.1)⟩

worker_member Engine.sort_level (en, ty) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  have front : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept front
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  split at ret
  · cases Result.ok_injective ret
    return_worker_kept front
  obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact ⟨fun t ht h => nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht (front.1 t ht h),
    fun ctx ht hk h => nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk (front.2.1 ctx ht hk h),
    fun k h => nbe.Engine.fail_str.key_kept k _ _ _ failRun (front.2.2.trans h)⟩

worker_member Engine.value_sort_level (en, ty, source) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Ok =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨⟨msg, next⟩, take, ret⟩ := bind_eq_ok ret
  have front : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.take_error_if_msg.phys_kept t _ _ _ take ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (nbe.Engine.take_error_if_msg.names_kept ctx _ _ _ take ht hk (post.2.2.1 ctx ht hk h).2).2,
      (nbe.Engine.take_error_if_msg.key_kept _ _ _ _ take (post.2.2.2 _ rfl).2).2⟩
  by_cases found : core.option.Option.is_some msg = true
  case pos =>
    replace ret := (ite_eq_left found).symm.trans ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => nbe.Engine.value_type_expected.phys_kept t _ _ _ failRun ht (front.1 t ht h),
      fun ctx ht hk h => nbe.Engine.value_type_expected.names_kept ctx _ _ _ failRun ht hk (front.2.1 ctx ht hk h),
      fun k h => nbe.Engine.value_type_expected.key_kept k _ _ _ failRun (front.2.2.trans h)⟩
  replace ret := (ite_eq_right found).symm.trans ret
  cases Result.ok_injective ret
  return_worker_kept front

worker_member Engine.source_sort_level (en, ty, env₁, source) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Ok =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨⟨msg, next⟩, take, ret⟩ := bind_eq_ok ret
  have front : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.take_error_if_msg.phys_kept t _ _ _ take ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (nbe.Engine.take_error_if_msg.names_kept ctx _ _ _ take ht hk (post.2.2.1 ctx ht hk h).2).2,
      (nbe.Engine.take_error_if_msg.key_kept _ _ _ _ take (post.2.2.2 _ rfl).2).2⟩
  by_cases found : core.option.Option.is_some msg = true
  case pos =>
    replace ret := (ite_eq_left found).symm.trans ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h bound => nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ failRun ht (front.1 t ht h) bound,
      fun ctx ht hk h => nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ failRun ht hk (front.2.1 ctx ht hk h) trivial,
      fun k h => nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ failRun (front.2.2.trans h)⟩
  replace ret := (ite_eq_right found).symm.trans ret
  cases Result.ok_injective ret
  exact ⟨fun t ht h _ => ⟨trivial, front.1 t ht h⟩, fun ctx ht hk h => ⟨trivial, front.2.1 ctx ht hk h⟩,
    fun k h => ⟨trivial, front.2.2.trans h⟩⟩

local macro "return_pi_frame " kept:ident : tactic => `(tactic| (
  refine ⟨fun t ht h bound => ⟨?_, $kept.1 t ht h⟩,
    fun ctx ht hk h => ⟨trivial, $kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, $kept.2.2.trans h⟩⟩
  first | exact trivial | exact bound | exact bound.2))

worker_member Engine.pi_apply (en, pi, a) ih legal ready run =>
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  cases pi
  case Value =>
    obtain ⟨⟨r, last⟩, _, call, step⟩ := bind_call_ok step
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial, trivial⟩
    obtain ⟨_, mapRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have kept : WorkerKept en last :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    unfold core.result.Result.map at mapRun
    cases r
    case Ok =>
      obtain ⟨_, value, mapRun⟩ := bind_eq_ok mapRun
      cases Result.ok_injective value
      cases Result.ok_injective mapRun
      return_pi_frame kept
    cases Result.ok_injective mapRun
    return_pi_frame kept
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
    obtain ⟨_, _, finish⟩ := bind_lift_ok finish
    obtain ⟨_, _, _, finish⟩ := bind_body_ok finish
    have ret := (MBody.evalWith_lift_ok finish).1
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    have same := WorkerKept.refl en
    split at ret
    · iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      return_pi_frame same
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    case isFalse =>
      obtain ⟨⟨_, last⟩, extend, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      have kept : WorkerKept en last :=
        ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
          fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
          (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
      return_pi_frame kept
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    · cases Result.ok_injective ret
      return_pi_frame same
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨r, last⟩, lookup, ret⟩ := bind_eq_ok ret
    have kept : WorkerKept en last :=
      ⟨fun t ht h => (nbe.Engine.lookup.phys_kept t _ _ _ _ lookup ht h).2,
        fun ctx ht hk h => (nbe.Engine.lookup.names_kept ctx _ _ _ _ lookup ht hk h).2,
        (nbe.Engine.lookup.key_kept _ _ _ _ _ lookup rfl).2⟩
    cases r <;> cases Result.ok_injective ret <;> return_pi_frame kept

set_option hygiene false in
local macro "worker_string_apply" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨fixed, trivial, trivial⟩
  have kept : WorkerKept en next := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept kept
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

worker_member Engine.string_list_loop (en, chars, ofNat, list, cons, i) ih legal ready run =>
  by_cases more : i > 0#usize
  case neg =>
    replace run := (evalWith_dite_neg more).symm.trans run
    quiet_worker run
  replace run := (evalWith_dite_pos more).symm.trans run
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨v, fresh⟩, mk, run⟩ := bind_lift_ok run
  have fixed := (WF.nbe.Engine.nat.teuc_wf _ _ _ _ _ _ ready.1 mk).2
  have kept : WorkerKept en fresh :=
    ⟨fun t ht h => (nbe.Engine.nat.phys_kept t _ _ _ mk ht h).2,
      fun ctx ht hk h => (nbe.Engine.nat.names_kept ctx _ _ _ mk ht hk h).2,
      (nbe.Engine.nat.key_kept _ _ _ _ mk rfl).2⟩
  iterate 3 worker_string_apply
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
    ⟨fixed, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

local macro "worker_result_frame " en:ident out:ident : tactic =>
  `(tactic| (
  suffices kept : WorkerKept $en ($out).2 by
    exact ⟨fun t ht h => ⟨by cases ($out).1 <;> first | exact trivial | exact fun _ _ => trivial, kept.1 t ht h⟩,
      fun ctx ht hk h => ⟨by cases ($out).1 <;> first | exact trivial | exact fun _ _ => trivial, kept.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, kept.2.2.trans h⟩⟩))

private theorem Worker.Engine.nat_from_whnf_loop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.nat_from_whnf_loop.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.nat_from_whnf_loop.index x)
      (members Engine.nat_from_whnf_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.nat_from_whnf_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v, succs⟩
  rw [show members Engine.nat_from_whnf_loop.index = Engine.nat_from_whnf_loop.member from
    member_eq% Engine.nat_from_whnf_loop.index] at run
  unfold Engine.nat_from_whnf_loop.member at run
  worker_result_frame en out
  have same := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact same
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨val, read, run⟩ := bind_lift_ok run
  clear read
  cases val
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      cases cls
      case Constructor =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨route, zero, run⟩ := bind_lift_ok run
        cases route
        case inr =>
          obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective ret
          split at zero
          · split at zero
            · obtain ⟨_, _, zero⟩ := bind_eq_ok zero
              cases Result.ok_injective zero
              exact same
            · cases Result.ok_injective zero
          · cases Result.ok_injective zero
        obtain ⟨isSucc, _, run⟩ := bind_lift_ok run
        by_cases yes : isSucc = true
        case neg =>
          obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)
          cases Result.ok_injective ret
          exact same
        obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_pos yes).symm.trans run)
        obtain ⟨len, _, run⟩ := bind_lift_ok run
        by_cases one : len = 1#u32
        case neg =>
          obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans run)
          cases Result.ok_injective ret
          exact same
        replace run := (evalWith_dite_pos one).symm.trans run
        iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨⟨closed, first⟩, check, run⟩ := bind_lift_ok run
        have fixed := (WF.nbe.Engine.closed.teuc_wf _ _ _ _ _ _ ready.1 check).2
        have kept : WorkerKept en first :=
          ⟨fun t ht h => (nbe.Engine.closed.phys_kept t _ _ _ check ht h).2,
            fun ctx ht hk h => (nbe.Engine.closed.names_kept ctx _ _ _ check ht hk h).2,
            (nbe.Engine.closed.key_kept _ _ _ _ check rfl).2⟩
        by_cases isClosed : closed = true
        case neg =>
          cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isClosed).symm.trans run)).1
          exact kept
        obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos isClosed).symm.trans run)
        have step := ih _ _ _ _ _ call
        have post := step.2 legal ⟨fixed, trivial⟩
        have front : WorkerKept en last := kept.trans
          ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
            (post.2.2.2 _ rfl).2⟩
        cases r
        case Err =>
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact front
        obtain ⟨_, cut⟩ := step.1
        have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
          ⟨post.1.2, trivial, trivial⟩
        exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
          fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
      all_goals cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact same
    all_goals cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact same
  all_goals cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact same

private theorem worker_neutral_slice (en : nbe.Engine) (h : nbe.Head) (sp : U32) (a : nbe.V)
    {view : nbe.View} {f : nbe.V} (observe : en.view = .ok view)
    (read : view.val f = .ok (.Neutral h sp))
    (out : core.result.Result nbe.V nbe.Fail × nbe.Engine)
    (run : (do
      let s ← lift (Array.to_slice (Array.make 1#usize (List.cons a List.nil)))
      let (v, next) ← nbe.Engine.neutral_apply_slice en h sp s
      Result.ok (core.result.Result.Ok v, next)) = Result.ok out) :
    WorkerKept en out.2 := by
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok run
  cases Result.ok_injective done
  exact ⟨fun t ht h => (nbe.Engine.neutral_apply_slice.phys_kept t _ _ _ _ _ step ht h).2,
    fun ctx ht hk h => (nbe.Engine.neutral_apply_slice.names_kept ctx _ _ _ _ _ step ht hk h
      (view_names_val_fact ctx read (nbe.Engine.view.names_kept ctx en view observe ht hk h))).2,
    (nbe.Engine.neutral_apply_slice.key_kept _ _ _ _ _ _ step rfl).2⟩

private theorem Worker.Engine.apply (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.apply.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.apply.index x)
      (members Engine.apply.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.apply own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, f, a⟩
  rw [show members Engine.apply.index = Engine.apply.member from
    member_eq% Engine.apply.index] at run
  unfold Engine.apply.member at run
  worker_result_frame en out
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨v, read, run⟩ := bind_lift_ok run
  cases v with
  | Lam _ _ _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  | Neutral h sp =>
    have ret := (MBody.evalWith_lift_ok run).1
    cases h with
    | Const n ls cls =>
      dsimp only at ret
      split at ret
      · cases cls with
        | Constructor =>
          obtain ⟨isSucc, _, ret⟩ := bind_eq_ok ret
          by_cases succ : isSucc = true
          · rw [ite_eq_left succ] at ret
            obtain ⟨_, _, ret⟩ := bind_eq_ok ret
            obtain ⟨_, _, ret⟩ := bind_eq_ok ret
            split at ret
            · iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
              obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok ret
              cases Result.ok_injective done
              exact ⟨fun t ht h => (nbe.Engine.nat.phys_kept t _ _ _ step ht h).2,
                fun ctx ht hk h => (nbe.Engine.nat.names_kept ctx _ _ _ step ht hk h).2,
                (nbe.Engine.nat.key_kept _ _ _ _ step rfl).2⟩
            · exact worker_neutral_slice en _ _ a observe read out ret
          · rw [ite_eq_right succ] at ret
            exact worker_neutral_slice en _ _ a observe read out ret
        | _ => exact worker_neutral_slice en _ _ a observe read out ret
      · exact worker_neutral_slice en _ _ a observe read out ret
    | _ => exact worker_neutral_slice en _ _ a observe read out ret
  | _ =>
    obtain ⟨_, msg, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht h
        ⟨trivial, error_str_fact t msg⟩).2,
      fun ctx ht hk h => (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk h trivial).2,
      (nbe.diagnostic.Engine.diagnostic'.key_kept _ _ _ _ diag rfl).2⟩

local macro "worker_family_stop " post:ident : tactic =>
  `(tactic| (exact ⟨fun t ht h => ⟨trivial, (($post).2.1 t ht h).2, trivial, trivial⟩,
        fun ctx ht hk h => ⟨trivial, (($post).2.2.1 ctx ht hk h).2, trivial, trivial⟩,
        fun k h => ⟨trivial, (($post).2.2.2 k h).2, trivial, trivial⟩⟩))

local macro "worker_family_tail " ih:ident legal:ident step:ident post:ident yes:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨_, cut⟩ := ($step).1
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos $yes).symm.trans $run))).2
      (allReplies_suffix (cut ▸ $legal)) ⟨trivial, ($post).1.2, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (($post).2.1 t ht h).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (($post).2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (($post).2.2.2 k h).2⟩))

local macro "worker_family_loop " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok $run
    cases item
    case none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ h => h⟩
    iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have step := $ih _ _ _ _ _ call
    have post := step.2 $legal ⟨($ready).2.1, trivial, trivial⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      worker_family_stop post
    rename_i equal
    by_cases yes : equal = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
      worker_family_stop post
    worker_family_tail $ih $legal step post yes run))

worker_member Engine.constructor_of_family_loop (iter, en, left, right) ih legal ready run =>
  worker_family_loop ih legal ready run

worker_member Engine.same_family_instance_loop (iter, en, left, right) ih legal ready run =>
  worker_family_loop ih legal ready run

worker_member Engine.proof_only_structure_loop (iter, en, ty, start) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.2.1, trivial⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    worker_family_stop post
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases yes : pi = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    worker_family_stop post
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos yes).symm.trans run)
  have child := ih _ _ _ _ _ call
  have legal := allReplies_suffix (cut ▸ legal)
  have next := child.2 legal ⟨post.1.2, trivial, trivial⟩
  have kept : WorkerKept en last :=
    ⟨fun t ht h => (next.2.1 t ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (next.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2,
      (next.2.2.2 _ (post.2.2.2 _ rfl).2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h, trivial, trivial⟩,
      fun ctx ht hk h => ⟨trivial, kept.2.1 ctx ht hk h, trivial, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial, trivial⟩⟩
  obtain ⟨_, cut⟩ := child.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, next.1.2, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

private theorem Worker.Engine.proof_only_structure (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.proof_only_structure.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.proof_only_structure.index x)
      (members Engine.proof_only_structure.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.proof_only_structure own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n, ls, sp⟩
  rw [show members Engine.proof_only_structure.index = Engine.proof_only_structure.member from member_eq% Engine.proof_only_structure.index] at run
  unfold Engine.proof_only_structure.member at run
  worker_decl_read ready.1 with (return_worker_kept found)
  dsimp only at run
  cases kind : d.kind <;> rw [kind] at run
  case Inductive =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, second⟩, _, call, run⟩ := bind_call_ok run
    have step := ih _ _ _ _ _ call
    have post := step.2 legal ⟨fixed, trivial, trivial⟩
    have kept : WorkerKept en second := found.trans
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      return_worker_kept kept
    obtain ⟨_, cut⟩ := step.1
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨res, _, loop, run⟩ := bind_call_ok run
    have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
      ⟨trivial, post.1.2, trivial, trivial⟩
    cases res
    case inl =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
        fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
        fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨(tail.2.1 t ht (kept.1 t ht h)).1, (tail.2.1 t ht (kept.1 t ht h)).2.1⟩,
      fun ctx ht hk h => ⟨(tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).1,
        (tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2.1⟩,
      fun k h => ⟨trivial, (tail.2.2.2 k (kept.2.2.trans h)).2.1⟩⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept found

local macro "worker_eta_stop " phys:ident names:ident key:ident : tactic =>
  `(tactic| (exact ⟨fun t ht h => ⟨trivial, ($phys) t ht h, trivial, trivial⟩,
      fun ctx ht hk h hn => ⟨trivial, ($names) ctx ht hk h hn, trivial, trivial⟩,
      fun k h => ⟨trivial, ($key) k h, trivial, trivial⟩⟩))

worker_member Engine.conv_structure_eta_loop (iter, en, x, induct, params, start) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => h, fun _ _ _ h _ => h, fun _ h => h⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h).2, trivial, trivial⟩,
      fun ctx ht hk h hn => ⟨trivial, (post.2.2.1 ctx ht hk h hn).2, trivial, trivial⟩,
      fun k h => ⟨trivial, (post.2.2.2 k h).2, trivial, trivial⟩⟩
  obtain ⟨_, cut⟩ := step.1
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have legal := allReplies_suffix (cut ▸ legal)
  have next := child.2 legal ⟨post.1.2, trivial, trivial⟩
  have phys := fun t ht h => (next.2.1 t ht (post.2.1 t ht h).2).2
  have names := fun ctx ht hk h hn => (next.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h hn).2).2
  have key := fun k h => (next.2.2.2 k (post.2.2.2 k h).2).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    worker_eta_stop phys names key
  rename_i equal
  by_cases yes : equal = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    worker_eta_stop phys names key
  obtain ⟨_, cut⟩ := child.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans run))).2
    (allReplies_suffix (cut ▸ legal)) ⟨trivial, next.1.2, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (phys t ht h),
    fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (names ctx ht hk h hn) hn,
    fun k h => tail.2.2.2 k (key k h)⟩

set_option hygiene false in
local macro "worker_frame_child " stop:tactic : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal (by repeat' first | exact fixed | exact trivial | constructor)
  have kept : WorkerKept en next := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    $stop:tactic
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

worker_member Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once
    (capture, en, arg) ih legal ready run =>
  have fixed := ready.2.1
  have kept := WorkerKept.refl en
  iterate 5 worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h.1⟩, fun ctx ht hk h => ⟨trivial, kept.2.1 ctx ht hk h.1⟩,
      fun k h => ⟨trivial, kept.2.2.trans h.1⟩⟩)
  rename_i equal _
  by_cases yes : equal = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h.1⟩, fun ctx ht hk h => ⟨trivial, kept.2.1 ctx ht hk h.1⟩,
      fun k h => ⟨trivial, kept.2.2.trans h.1⟩⟩
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans run))).2
    legal ⟨fixed, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h.1),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h.1),
    fun k h => tail.2.2.2 k (kept.2.2.trans h.1)⟩

worker_member Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_after_instantiate ih legal ready run

set_option hygiene false in
local macro "worker_binder_restore" : tactic => `(tactic| (
  have restored : WorkerKept en { inner with d := decr } := frames
  by_cases err : failed = true
  · rw [ite_eq_left err] at ret
    obtain ⟨⟨_, last⟩, failure, ret⟩ := bind_eq_ok ret
    have done : WorkerKept en last := restored.trans
      ⟨fun t ht h => (nbe.diagnostic.Engine.binder_failure.phys_kept t _ _ _ failure ht h).2,
        fun ctx ht hk h => (nbe.diagnostic.Engine.binder_failure.names_kept ctx _ _ _ failure ht hk h).2,
        (nbe.diagnostic.Engine.binder_failure.key_kept _ _ _ _ failure rfl).2⟩
    cases Result.ok_injective ret
    exact done
  rw [ite_eq_right err] at ret
  cases Result.ok_injective ret
  exact restored))

set_option hygiene false in
local macro "worker_binder_tail " step:term : tactic => `(tactic| (
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok $step
  have freshReady := (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ fixed make).2
  have front : WorkerKept en fresh := kept.trans
    ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht h).2,
      fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk h).2,
      (nbe.Engine.fresh.key_kept _ _ _ _ _ make rfl).2⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, inner⟩, _, call, run⟩ := bind_call_ok run
  have inside := (ih _ _ _ _ _ call).2 legal ⟨trivial, freshReady, trivial⟩
  have frames : WorkerKept en inner := front.trans
    ⟨fun t ht h => (inside.2.1 t ht ⟨h, trivial⟩).2,
      fun ctx ht hk h => (inside.2.2.1 ctx ht hk ⟨h, trivial⟩).2,
      (inside.2.2.2 _ ⟨rfl, trivial⟩).2⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
  worker_binder_restore))

private theorem Worker.Engine.fields_are_proofs (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.fields_are_proofs.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.fields_are_proofs.index x)
      (members Engine.fields_are_proofs.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.fields_are_proofs own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ty⟩
  rw [show members Engine.fields_are_proofs.index = Engine.fields_are_proofs.member from member_eq% Engine.fields_are_proofs.index] at run
  unfold Engine.fields_are_proofs.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg isPi).symm.trans run)
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    repeat' split at ret
    all_goals
      cases Result.ok_injective ret
      exact kept
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 2 worker_frame_child (exact kept)
  rename_i equal _
  by_cases yes : equal = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    exact kept
  worker_binder_tail ((evalWith_dite_pos yes).symm.trans run)

private theorem Worker.Engine.conv_eta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_eta.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_eta.index x)
      (members Engine.conv_eta.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_eta own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_eta.index = Engine.conv_eta.member from member_eq% Engine.conv_eta.index] at run
  unfold Engine.conv_eta.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isPi).symm.trans run)).1
    exact kept
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 3 worker_frame_child (exact kept)
  rename_i equal _
  by_cases yes : equal = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    exact kept
  worker_binder_tail ((evalWith_dite_pos yes).symm.trans run)

worker_member Engine.body_type (en, lam, arg) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  cases node with
  | Lam _ _ _ =>
    obtain ⟨⟨_, _⟩, grow, run⟩ := bind_lift_ok run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ ready.1 grow).2
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
    refine ⟨?_, fun ctx ht hk h => post.2.2.1 ctx ht hk (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h).2,
      fun k h => post.2.2.2 k (nbe.Engine.extend.key_kept k _ _ _ _ grow h).2⟩
    intro t ht h
    exact post.2.1 t ht (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h).2
  | _ => exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

worker_member Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once
    (capture, en, arg) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h.1).2⟩,
      fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h.1).2⟩, fun k h => post.2.2.2 k h.1⟩
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1.2, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h.1).2,
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h.1).2,
    fun k h => tail.2.2.2 k (post.2.2.2 k h.1).2⟩

private theorem worker_spine_stop (x : In Engine.conv_spines_loop.index)
    (r : core.result.Result Bool nbe.Fail) (next : nbe.Engine) (iter : core.ops.range.Range Usize)
    (kept : WorkerKept x.2.1 next) :
    let out : Out Engine.conv_spines_loop.index := .inr (r, next, iter, fun i => i)
    workerPhys Engine.conv_spines_loop.index x out ∧ workerNames Engine.conv_spines_loop.index x out ∧
      workerKey Engine.conv_spines_loop.index x out := by
  cases r <;>
    exact ⟨fun t ht h _ _ => ⟨trivial, kept.1 t ht h, trivial, trivial⟩,
      fun ctx ht hk h _ _ _ _ => ⟨trivial, kept.2.1 ctx ht hk h, trivial, trivial⟩,
      fun k h _ _ _ _ => ⟨trivial, kept.2.2.trans h, trivial, trivial⟩⟩

private theorem worker_spine_next (x : In Engine.conv_spines_loop.index)
    (next : nbe.Engine) (iter : core.ops.range.Range Usize) (out : Out Engine.conv_spines_loop.index)
    (kept : WorkerKept x.2.1 next)
    (tail : workerPhys Engine.conv_spines_loop.index (iter, next, x.2.2) out ∧
      workerNames Engine.conv_spines_loop.index (iter, next, x.2.2) out ∧
      workerKey Engine.conv_spines_loop.index (iter, next, x.2.2) out) :
    workerPhys Engine.conv_spines_loop.index x out ∧ workerNames Engine.conv_spines_loop.index x out ∧
      workerKey Engine.conv_spines_loop.index x out :=
  ⟨fun t ht h => tail.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2 k (kept.2.2.trans h)⟩

worker_member Engine.conv_spines_loop (iter, en, args) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ _ => h, fun _ _ _ h _ _ _ _ => h, fun _ h _ _ _ _ => h⟩
  obtain ⟨route, skip, run⟩ := bind_lift_ok run
  cases route
  case inr =>
    split at skip
    case isFalse => cases Result.ok_injective skip
    iterate 2 obtain ⟨_, _, skip⟩ := bind_eq_ok skip
    split at skip <;> cases Result.ok_injective skip
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
    exact worker_spine_next (iter, en, args) en _ _ (WorkerKept.refl en) tail.2
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨different, _, run⟩ := bind_lift_ok run
  obtain ⟨branch, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  by_cases ne : different = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg ne).symm.trans step)
    cases Result.ok_injective ret
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 legal ready
    exact worker_spine_next (iter, en, args) en _ _ (WorkerKept.refl en) tail.2
  obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok ((evalWith_dite_pos ne).symm.trans step)
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.2.1, trivial, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
  cases r
  case Err =>
    cases Result.ok_injective ret
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective done
    exact worker_spine_stop (iter, en, args) _ _ _ kept
  rename_i equal
  cases equal
  case false =>
    cases Result.ok_injective ret
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective done
    exact worker_spine_stop (iter, en, args) _ _ _ kept
  cases Result.ok_injective ret
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ call).1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, post.1.2, ready.2.2⟩
  exact worker_spine_next (iter, en, args) first _ _ kept tail.2

worker_member Engine.structure_eta_loop (iter, en, induct, major, args) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨h, trivial⟩, fun _ _ _ h _ => ⟨h, trivial⟩, fun _ h => ⟨h, trivial⟩⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h hn => post.2.2.1 ctx ht hk h hn,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, post.1.2, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
    fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h hn).2 hn,
    fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

worker_member Engine.major_premise (en, n, levels, args) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨res, _, loop, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, trivial, post.1.2, trivial, trivial, trivial⟩
  cases res <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;>
    exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

private theorem Worker.Engine.major_premise_loop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.major_premise_loop.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.major_premise_loop.index x)
      (members Engine.major_premise_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.major_premise_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨args, iter, en, n, ls, ty⟩
  rw [show members Engine.major_premise_loop.index = Engine.major_premise_loop.member from member_eq% Engine.major_premise_loop.index] at run
  unfold Engine.major_premise_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  have kept := WorkerKept.refl en
  have fixed := ready.2.2.1
  cases item
  all_goals
    worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨pi, _, run⟩ := bind_lift_ok run
    by_cases isPi : pi = true
    case neg =>
      replace run := (evalWith_dite_neg isPi).symm.trans run
      try obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, diag, run⟩ := bind_body_ok run
      have src := Ext.major_function_expected_src (evalTransferWF_of_teuc hst fixed) legal diag
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨trivial, (nbe.Engine.major_function_expected.phys_kept t _ _ _ _ _ src ht
          (kept.1 t ht h)).2⟩,
        fun ctx ht hk h hn => ⟨trivial, (nbe.Engine.major_function_expected.names_kept ctx _ _ _ _ _ src ht hk
          (kept.2.1 ctx ht hk h) hn).2⟩,
        fun k h => ⟨trivial, (nbe.Engine.major_function_expected.key_kept k _ _ _ _ _ src (kept.2.2.trans h)).2⟩⟩
    replace run := (evalWith_dite_pos isPi).symm.trans run
  · obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht (kept.1 t ht h),
      fun ctx ht hk h _ => post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
      fun k h => post.2.2.2 k (kept.2.2.trans h)⟩
  · worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
      ⟨trivial, trivial, fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
      fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

worker_member Engine.ty_pi (en, ty) ih legal ready run =>
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have early : route.elim (fun t => t = ty) (fun out =>
      workerPhys Engine.ty_pi.index (en, ty) out ∧ workerNames Engine.ty_pi.index (en, ty) out ∧
      workerKey Engine.ty_pi.index (en, ty) out) := by
    cases ty
    case Value =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      rfl
    obtain ⟨view, observe, step⟩ := bind_lift_ok step
    obtain ⟨p, _, read, step⟩ := bind_body_ok step
    obtain ⟨pk, kind, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
    obtain ⟨pi, test, ret⟩ := bind_eq_ok ret
    by_cases yes : pi = true
    case neg =>
      rw [ite_eq_right yes] at ret
      cases Result.ok_injective ret
      rfl
    rw [ite_eq_left yes] at ret
    obtain ⟨⟨dom, body⟩, binary, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, fun _ _ _ h => ⟨fun _ _ => trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    intro t ht h _
    have hv := nbe.Engine.view.phys_kept t en view observe ht h
    have src := Leap.Host.Transfer.nbe.View.impl.packed_src (hv.1 ▸ ht.store.terms.store.packed) legal read
    have hp := view_packed_fact t src hv ht
    have isPi : pk = .Pi := by
      subst pi
      cases pk <;> first | rfl | cases Result.ok_injective test
    subst pk
    exact ⟨fun _ eq => by cases eq; exact worker_binder_bounds kind rfl binary t hp.2, h⟩
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact early
  change _ = ty at early
  subst ty
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have valid := allReplies_suffix (cut ▸ legal)
  have post := child.2 valid ready
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h hp => post.2.1 t ht h hp, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := child.1
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ valid)) ⟨post.1.2, trivial⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h hp => tail.2.1 t ht (post.2.1 t ht h hp).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩
  obtain ⟨view, observe, ret⟩ := bind_eq_ok ret
  obtain ⟨node, read, ret⟩ := bind_eq_ok ret
  cases node <;> cases Result.ok_injective ret
  all_goals
    refine ⟨?_, fun ctx ht hk h => ⟨fun _ _ => trivial, (tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2⟩,
      fun k h => ⟨trivial, (tail.2.2.2 k (post.2.2.2 k h).2).2⟩⟩
    intro t ht h hp
    have frame := (tail.2.1 t ht (post.2.1 t ht h hp).2).2
    refine ⟨?_, frame⟩
    intro _ eq
    cases eq
  all_goals
    first | exact trivial | exact (nbe.View.val.phys_kept t _ _ _ read ht (nbe.Engine.view.phys_kept t last view observe ht frame)).2

set_option hygiene false in
local macro "worker_congruent_guard" : tactic => `(tactic| (
  obtain ⟨eq, _, run⟩ := bind_lift_ok run
  by_cases same : eq = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)).1
    exact WorkerKept.refl en
  replace run := (evalWith_dite_neg same).symm.trans run
  by_cases zero : budget = 0#u32
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)).1
    exact WorkerKept.refl en
  replace run := (evalWith_dite_neg zero).symm.trans run))

set_option hygiene false in
local macro "worker_same_closure" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.same_closure_src (evalTransferWF_of_teuc hst ready.1) legal step
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.same_closure.phys_kept t _ _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.same_closure.names_kept ctx _ _ _ _ src ht hk h).2,
      (nbe.Engine.same_closure.key_kept _ _ _ _ _ src rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  rename_i equal
  by_cases yes : equal = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)).1
    exact kept
  replace run := (evalWith_dite_neg yes).symm.trans run
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.same_closure.teuc_wf t ev c _ _ _ _ ready.1 src).2))

private theorem Worker.Engine.congruent_body (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.congruent_body.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.congruent_body.index x)
      (members Engine.congruent_body.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.congruent_body own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b, budget⟩
  rw [show members Engine.congruent_body.index = Engine.congruent_body.member from member_eq% Engine.congruent_body.index] at run
  unfold Engine.congruent_body.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial⟩⟩
  worker_congruent_guard
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  worker_same_closure
  have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
    (post.2.2.2 _ rfl).2.1⟩

private theorem worker_record_congruence {en last : nbe.Engine} {s : nbe.Store}
    {eager : Usize} {key : U64} {equal decided : Bool}
    (kept : WorkerKept en last)
    (record : last.s.record_congruence eager key equal decided = .ok s) :
    WorkerKept en { last with s } := by
  unfold nbe.Store.record_congruence at record
  split at record
  · iterate 2 obtain ⟨_, _, record⟩ := bind_eq_ok record
    cases Result.ok_injective record
    exact kept
  split at record
  · iterate 2 obtain ⟨_, _, record⟩ := bind_eq_ok record
    cases Result.ok_injective record
    exact kept
  cases Result.ok_injective record
  exact kept

private theorem Worker.Engine.congruent (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.congruent.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.congruent.index x)
      (members Engine.congruent.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.congruent own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b, budget⟩
  rw [show members Engine.congruent.index = Engine.congruent.member from member_eq% Engine.congruent.index] at run
  unfold Engine.congruent.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial⟩⟩
  worker_congruent_guard
  iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  by_cases cached : core.option.Option.is_some hit = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans run)).1
    exact WorkerKept.refl en
  replace run := (evalWith_dite_neg cached).symm.trans run
  worker_same_closure
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨miss, _, run⟩ := bind_lift_ok run
  by_cases rejected : core.option.Option.is_some miss = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos rejected).symm.trans run)).1
    exact kept
  obtain ⟨⟨r, last, _⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_neg rejected).symm.trans run)
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
  have done : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
      (post.2.2.2 _ rfl).2.1⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact done
  obtain ⟨_, record, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact worker_record_congruence done record

private theorem worker_congruent_next (x : In Engine.congruent_step_loop.index)
    (next : nbe.Engine) (iter : core.ops.range.Range Usize) (budget : U32)
    (out : Out Engine.congruent_step_loop.index)
    (kept : WorkerKept x.2.1 next)
    (tail : workerPhys Engine.congruent_step_loop.index (iter, next, x.2.2.1, x.2.2.2.1, budget, x.2.2.2.2.2) out ∧
      workerNames Engine.congruent_step_loop.index (iter, next, x.2.2.1, x.2.2.2.1, budget, x.2.2.2.2.2) out ∧
      workerKey Engine.congruent_step_loop.index (iter, next, x.2.2.1, x.2.2.2.1, budget, x.2.2.2.2.2) out) :
    workerPhys Engine.congruent_step_loop.index x out ∧ workerNames Engine.congruent_step_loop.index x out ∧
      workerKey Engine.congruent_step_loop.index x out :=
  ⟨fun t ht h => tail.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2 k (kept.2.2.trans h)⟩

worker_member Engine.congruent_step_loop (iter, en, x, y, budget, args) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ _ => ⟨h, trivial⟩, fun _ _ _ h => by intros; exact ⟨h, trivial⟩,
      fun _ h _ _ _ _ => ⟨h, trivial⟩⟩
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next, remaining⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
      (post.2.2.2 _ rfl).2.1⟩
  obtain ⟨s, branch, run⟩ := bind_lift_ok run
  cases r
  case' Ok val =>
    cases val
    case true =>
      cases Result.ok_injective branch
      obtain ⟨_, cut⟩ := step.1
      have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
        ⟨trivial, post.1.2.1, trivial, trivial, trivial, ready.2.2.2.2.2⟩
      exact worker_congruent_next (iter, en, x, y, budget, args) next _ remaining _ kept tail.2
  all_goals
    cases Result.ok_injective branch
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ _ => post.2.1 t ht h, fun ctx ht hk h => by intros; exact post.2.2.1 ctx ht hk h,
      fun k h _ _ _ _ => post.2.2.2 k h⟩

private theorem Worker.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x)
      (members Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨⟨flag, left, right, depth⟩, en, arg⟩
  rw [show members Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index = Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member from member_eq% Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index] at run
  unfold Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h.1, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h.1, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h.1, trivial⟩⟩
  have fixed := ready.2.1
  have kept := WorkerKept.refl en
  obtain ⟨s, _, pair, finish⟩ := MBody.evalWith_bind_ok run
  by_cases kind : flag = true
  case' pos => have run := (evalWith_dite_pos kind).symm.trans pair
  case' neg => have run := (evalWith_dite_neg kind).symm.trans pair
  all_goals
    iterate 2 worker_frame_child (cases Result.ok_injective (MBody.evalWith_lift_ok finish).1; exact kept)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    first
    | replace finish := (evalWith_dite_pos kind).symm.trans finish
    | replace finish := (evalWith_dite_neg kind).symm.trans finish
    obtain ⟨⟨_, last, _⟩, _, call, finish⟩ := bind_call_ok finish
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
      (post.2.2.2 _ rfl).2.1⟩

private theorem Worker.Engine.under01Boolcongruent_stepclosure (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.under01Boolcongruent_stepclosure.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.under01Boolcongruent_stepclosure.index x)
      (members Engine.under01Boolcongruent_stepclosure.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.under01Boolcongruent_stepclosure own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, dom, flag, left, right, depth⟩
  rw [show members Engine.under01Boolcongruent_stepclosure.index = Engine.under01Boolcongruent_stepclosure.member from member_eq% Engine.under01Boolcongruent_stepclosure.index] at run
  unfold Engine.under01Boolcongruent_stepclosure.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial⟩⟩
  have kept := WorkerKept.refl en
  have fixed := ready.1
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok run
  have freshReady := (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ fixed make).2
  have front : WorkerKept en fresh := kept.trans
    ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht h).2,
      fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk h).2,
      (nbe.Engine.fresh.key_kept _ _ _ _ _ make rfl).2⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, inner, cap⟩, _, call, run⟩ := bind_call_ok run
  have inside := (ih _ _ _ _ _ call).2 legal ⟨trivial, freshReady, trivial⟩
  have frames : WorkerKept en inner := front.trans
    ⟨fun t ht h => (inside.2.1 t ht ⟨h, trivial⟩).2.1,
      fun ctx ht hk h => (inside.2.2.1 ctx ht hk ⟨h, trivial⟩).2.1,
      (inside.2.2.2 _ ⟨rfl, trivial⟩).2.1⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
  rcases cap with ⟨_, _, _, _⟩
  worker_binder_restore

private theorem Worker.Engine.observe_whnf (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.observe_whnf.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.observe_whnf.index x)
      (members Engine.observe_whnf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.observe_whnf own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v, n, start⟩
  rw [show members Engine.observe_whnf.index = Engine.observe_whnf.member from member_eq% Engine.observe_whnf.index] at run
  unfold Engine.observe_whnf.member at run
  worker_result_frame en out
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, branch, tail⟩ := MBody.evalWith_bind_ok run
  have walk : s = .inl () → mid = q → WorkerKept en out.2 := by
    rintro rfl eq
    subst mid
    obtain ⟨⟨r, next⟩, cursor, step, tail⟩ := bind_call_ok tail
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
    have post := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial⟩
    have kept : WorkerKept en next :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    split at finish <;> cases Result.ok_injective finish <;> exact kept
  cases same with
  | false =>
    obtain ⟨finish, eq⟩ := MBody.evalWith_lift_ok branch
    exact walk (Result.ok_injective finish).symm eq
  | true =>
    obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨limit, _, branch⟩ := bind_lift_ok branch
    obtain ⟨s₁, after, guardRun, wrap⟩ := MBody.evalWith_bind_ok branch
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok wrap
    by_cases large : start >= limit
    case neg =>
      obtain ⟨h, eq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg large).symm.trans guardRun)
      cases Result.ok_injective h
      exact walk (Result.ok_injective finish).symm eq
    obtain ⟨cap, _, guardRun⟩ := bind_lift_ok ((evalWith_dite_pos large).symm.trans guardRun)
    obtain ⟨s₂, here, check, wrap₂⟩ := MBody.evalWith_bind_ok guardRun
    obtain ⟨finish₂, rfl⟩ := MBody.evalWith_lift_ok wrap₂
    have skip : s₂ = .inl () → mid = q → WorkerKept en out.2 := by
      rintro rfl eq
      cases Result.ok_injective finish₂
      exact walk (Result.ok_injective finish).symm eq
    by_cases below : start < cap
    case neg =>
      obtain ⟨h, eq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg below).symm.trans check)
      exact skip (Result.ok_injective h).symm eq
    obtain ⟨size, _, check⟩ := bind_lift_ok ((evalWith_dite_pos below).symm.trans check)
    obtain ⟨_, _, check⟩ := bind_lift_ok check
    obtain ⟨threshold, _, check⟩ := bind_lift_ok check
    by_cases small : size < threshold
    case neg =>
      obtain ⟨h, eq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg small).symm.trans check)
      exact skip (Result.ok_injective h).symm eq
    obtain ⟨⟨r, next⟩, cursor, step, check⟩ := bind_call_ok ((evalWith_dite_pos small).symm.trans check)
    obtain ⟨h, rfl⟩ := MBody.evalWith_lift_ok check
    cases Result.ok_injective h
    cases Result.ok_injective finish₂
    cases Result.ok_injective finish
    obtain ⟨h, rfl⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective h
    have post := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial⟩
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_trial_commit" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
  obtain ⟨_, loop, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  refine ⟨?_, ?_, kept.2.2⟩
  · intro t ht h
    have old := kept.1 t ht h
    exact ⟨old.1, nbe.reduction.Engine.scoped_whnf_loop.phys_kept t _ _ _ loop ht old.2.1, old.2.2⟩
  · intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, store, fail⟩ := kept.2.1 ctx ht hk h
    exact ⟨ht', env, packed, extra, nbe.reduction.Engine.scoped_whnf_loop.names_kept ctx _ _ _ loop ht hk store, fail⟩))

private theorem Worker.reduction.Engine.scoped_whnf (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In reduction.Engine.scoped_whnf.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c reduction.Engine.scoped_whnf.index x)
      (members reduction.Engine.scoped_whnf.index x) := by
  apply worker_step (ArbL014.Teuc.reduction.Engine.scoped_whnf own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members reduction.Engine.scoped_whnf.index = reduction.Engine.scoped_whnf.member from member_eq% reduction.Engine.scoped_whnf.index] at run
  unfold reduction.Engine.scoped_whnf.member at run
  worker_result_frame en out
  obtain ⟨checkpoint, capture, run⟩ := bind_lift_ok run
  obtain ⟨first, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨trial, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  have post := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial⟩
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, _, finish⟩ := bind_eq_ok finish
  obtain ⟨admission, _, finish⟩ := bind_eq_ok finish
  obtain ⟨s, branch, finish⟩ := bind_eq_ok finish
  cases r with
  | Err _ =>
    cases Result.ok_injective branch
    worker_trial_commit
  | Ok val =>
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨choice, selected, branch⟩ := bind_eq_ok branch
    have keep : choice = .inl next.s → WorkerKept en out.2 := by
      rintro rfl
      cases Result.ok_injective branch
      worker_trial_commit
    split at selected
    · dsimp only at selected
      split at selected
      · obtain ⟨cleared, _, selected⟩ := bind_eq_ok selected
        obtain ⟨restored, restore, selected⟩ := bind_eq_ok selected
        cases Result.ok_injective selected
        cases Result.ok_injective branch
        cases Result.ok_injective finish
        exact ⟨fun t ht h => nbe.reduction.ReductionCheckpoint.restore.phys_kept t _ _ _ _ _ restore ht
            (nbe.reduction.ReductionCheckpoint.new.phys_kept t _ _ capture ht h) (kept.1 t ht h),
          fun ctx ht hk h => nbe.reduction.ReductionCheckpoint.restore.names_kept ctx _ _ _ _ _ restore ht hk
            (nbe.reduction.ReductionCheckpoint.new.names_kept ctx _ _ capture ht hk h) (kept.2.1 ctx ht hk h),
          nbe.reduction.ReductionCheckpoint.restore.key_kept _ _ _ _ _ _ restore kept.2.2⟩
      · exact keep (Result.ok_injective selected).symm
    · exact keep (Result.ok_injective selected).symm

private theorem Worker.reduction.Engine.scoped_eval (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In reduction.Engine.scoped_eval.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c reduction.Engine.scoped_eval.index x)
      (members reduction.Engine.scoped_eval.index x) := by
  apply worker_step (ArbL014.Teuc.reduction.Engine.scoped_eval own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, e, p⟩
  rw [show members reduction.Engine.scoped_eval.index = reduction.Engine.scoped_eval.member from member_eq% reduction.Engine.scoped_eval.index] at run
  unfold reduction.Engine.scoped_eval.member at run
  iterate 6 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s, branch, tail⟩ := bind_lift_ok run
  have miss : s = .inl () → workerPhys reduction.Engine.scoped_eval.index (en, env₁, e, p) out ∧
      workerNames reduction.Engine.scoped_eval.index (en, env₁, e, p) out ∧
      workerKey reduction.Engine.scoped_eval.index (en, env₁, e, p) out := by
    rintro rfl
    obtain ⟨⟨r, next⟩, mid, guardRun, run⟩ := MBody.evalWith_bind_ok tail
    have post : workerPhys reduction.Engine.scoped_eval.index (en, env₁, e, p) (r, next) ∧
        workerNames reduction.Engine.scoped_eval.index (en, env₁, e, p) (r, next) ∧
        workerKey reduction.Engine.scoped_eval.index (en, env₁, e, p) (r, next) := by worker_memo_guard
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Ok => obtain ⟨_, _, ret⟩ := bind_eq_ok ret; cases Result.ok_injective ret; exact post
    cases Result.ok_injective ret
    exact post
  cases same
  case false => exact miss (Result.ok_injective branch).symm
  rw [ite_eq_left rfl] at branch
  split at branch
  · cases Result.ok_injective branch
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  exact miss (Result.ok_injective branch).symm

local macro "worker_walk_stop " kept:ident : tactic => `(tactic| (
  exact ⟨fun t ht h => ⟨$kept.1 t ht h, trivial, trivial, trivial⟩,
    fun ctx ht hk h _ => ⟨$kept.2.1 ctx ht hk h, trivial, trivial, trivial⟩,
    fun k h _ _ => ⟨$kept.2.2.trans h, trivial, trivial, trivial⟩⟩))

worker_member Engine.whnf_walk_loop0 (en, v, cur, trail, ev, ctx) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨slot, _, run⟩ := bind_lift_ok run
  obtain ⟨s, after, walk, tail⟩ := MBody.evalWith_bind_ok run
  by_cases cached : (slot.whnf_or_domain != nbe.NONE) = true
  · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans walk)
    iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective finish
    have kept := WorkerKept.refl en
    worker_walk_stop kept
  obtain ⟨⟨r, next⟩, mid, step, walk⟩ := bind_call_ok ((evalWith_dite_neg cached).symm.trans walk)
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready.1, trivial, trivial⟩
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok walk
  cases r with
  | Err _ =>
    cases Result.ok_injective finish
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩, fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩,
      fun k h _ _ => ⟨trivial, kept.2.2.trans h⟩⟩
  | Ok value =>
    obtain ⟨_, cut⟩ := child.1
    obtain ⟨choice, selected, finish⟩ := bind_eq_ok finish
    cases value with
    | none =>
      obtain ⟨_, _, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective selected
      cases Result.ok_injective finish
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok tail
      cases Result.ok_injective finish
      worker_walk_stop kept
    | some val =>
      iterate 3 obtain ⟨_, _, selected⟩ := bind_eq_ok selected
      split at selected
      · obtain ⟨trail', _, selected⟩ := bind_eq_ok selected
        cases Result.ok_injective selected
        cases Result.ok_injective finish
        have recPost := (ih _ _ _ _ _ (MBody.evalWith_call_ok tail)).2 (allReplies_suffix (cut ▸ legal))
          ⟨post.1.2, ready.2⟩
        exact ⟨fun t ht h => recPost.2.1 t ht (kept.1 t ht h),
          fun ctx ht hk h => recPost.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
          fun k h => recPost.2.2.2 k (kept.2.2.trans h)⟩
      · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        cases Result.ok_injective selected
        cases Result.ok_injective finish
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok tail
        cases Result.ok_injective finish
        worker_walk_stop kept

private theorem worker_probe_kept {en next : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    {q rest : Cursor pureSignature}
    (run : (Engine.charge_probe en).eval (Engine.charge_probe en).entry q = .ok ((r, next), rest)) :
    WorkerKept en next := by
  rw [Engine.charge_probe.eq_body] at run
  obtain ⟨⟨beat, live⟩, _, step, run⟩ := body_bind_ok run
  have kept := worker_heartbeat_kept step
  obtain ⟨ret, _⟩ := body_lift_ok run
  cases beat
  case Err =>
    cases Result.ok_injective ret
    exact kept
  simp only [Aeneas.Std.uncurry_apply_pair] at ret
  cases h : live.probe with
  | none =>
    simp only [h] at ret
    cases Result.ok_injective ret
    exact kept
  | some left =>
    simp only [h] at ret
    split at ret
    · obtain ⟨d, msg, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, last⟩, failRun, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      refine kept.trans ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
      · intro t ht h
        refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
        intro f conv
        cases Result.ok_injective conv
        exact diagnostic_str_fact t msg
      intro ctx ht hk h
      refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
      exact fun _ conv => names_from_error conv
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact kept

private theorem Worker.Engine.step (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.step.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.index x)
      (members Engine.step.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.step own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v, whnf⟩
  rw [show members Engine.step.index = Engine.step.member from member_eq% Engine.step.index] at run
  unfold Engine.step.member at run
  worker_result_frame en out
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨value, read, run⟩ := bind_lift_ok run
  cases value
  case Neutral hd sp =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨slot, _, run⟩ := bind_lift_ok run
    dsimp only at run
    by_cases uncached : slot.red.bv = 4294967295#32
    case neg =>
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg uncached).symm.trans run)
      split at ret
      · simp only [eq_rec_constant] at ret
        cases Result.ok_injective ret
        exact .refl en
      cases Result.ok_injective ret
      exact .refl en
    obtain ⟨⟨charge, live⟩, _, step, run⟩ := bind_body_ok ((evalWith_dite_pos uncached).symm.trans run)
    have front := worker_probe_kept step
    cases charge
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    obtain ⟨ht, he, hc, hs, _⟩ := Rec.charge_probe_run_frame step
    have fixed : TEUCFrame.holds t ev c live :=
      ⟨ht.trans ready.1.1, he.trans ready.1.2.1, hc.trans ready.1.2.2.1,
        hs ▸ ready.1.2.2.2.1, hs ▸ ready.1.2.2.2.2⟩
    obtain ⟨⟨r, next⟩, _, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have kept : WorkerKept en next := by
      obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
      by_cases over : depth > live.depth_limit
      · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)).1
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact front.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
          fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
          (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩
      obtain ⟨⟨_, _⟩, _, call, guardRun⟩ := bind_call_ok ((evalWith_dite_neg over).symm.trans guardRun)
      have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨trivial, fixed⟩
      obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok guardRun).1
      cases Result.ok_injective ret
      exact ⟨fun t ht h => (post.2.1 t ht (front.1 t ht h)).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk
          (view_names_val_fact ctx read (nbe.Engine.view.names_kept ctx en view observe ht hk h))
          (front.2.1 ctx ht hk h)).2, (post.2.2.2 _ front.2.2).2⟩
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact kept
    iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, update, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, ?_, kept.2.2⟩
    · intro t ht h
      have old := kept.1 t ht h
      exact ⟨old.1, ⟨vecTermsIn_index_mut_update update old.2.1 rfl, old.2.1.2⟩, old.2.2⟩
    intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := kept.2.1 ctx ht hk h
    exact ⟨ht', env, packed, extra, ⟨levels, SlotNamesIn.update slots update rfl⟩, fail⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl en

private theorem worker_step_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (n idx : U32) (obj : nbe.V) (sp : U32) (v : nbe.V) (whnf : Bool) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Proj n idx obj, sp, v, whnf), en))
      (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Proj n idx obj, sp, v, whnf), en)) := by
  apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst ((nbe.Head.Proj n idx obj, sp, v, whnf), en))
  intro calls ih q out rest run legal ready
  rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
  unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run

  have fixed := ready.2
  have kept := WorkerKept.refl en
  rcases out with ⟨result, final⟩
  worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
    fun ctx ht hk _ h => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s, branch, tail⟩ := bind_lift_ok run
  have paths : s = .inl next ∨ s = .inr (.Ok none, next) := by
    cases same with
    | false => exact .inl (Result.ok_injective branch).symm
    | true =>
      rw [ite_eq_left rfl] at branch
      iterate 3 obtain ⟨_, _, branch⟩ := bind_eq_ok branch
      split at branch <;> cases Result.ok_injective branch <;> simp
  rcases paths with rfl | rfl
  · obtain ⟨⟨r₂, next₂⟩, last, call, tail⟩ := bind_call_ok tail
    have step := ih _ _ _ _ _ call
    have post := step.2 legal ⟨fixed, trivial, trivial, trivial⟩
    suffices back : WorkerKept next₂ final by
      exact ⟨fun t ht h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial,
          back.1 t ht (post.2.1 t ht (kept.1 t ht h)).2⟩,
        fun ctx ht hk hh h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial,
          back.2.1 ctx ht hk (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) hh).2⟩,
        fun k h => ⟨trivial, back.2.2.trans (post.2.2.2 k (kept.2.2.trans h)).2⟩⟩
    cases r₂
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
      exact .refl _
    obtain ⟨_, cut⟩ := step.1
    obtain ⟨s₂, branch₂, tail₂⟩ := bind_lift_ok tail
    have paths₂ : s₂ = .inl next₂ ∨ s₂ = .inr (.Ok none, next₂) := by
      split at branch₂
      · obtain ⟨_, _, branch₂⟩ := bind_eq_ok branch₂
        split at branch₂ <;> cases Result.ok_injective branch₂ <;> simp
      · exact .inl (Result.ok_injective branch₂).symm
    rcases paths₂ with rfl | rfl
    · obtain ⟨⟨r₃, next₃⟩, stop, applyRun, tail₂⟩ := bind_call_ok tail₂
      have lastPost := (ih _ _ _ _ _ applyRun).2 (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial, trivial⟩
      have back : WorkerKept next₂ next₃ :=
        ⟨fun t ht h => (lastPost.2.1 t ht h).2, fun ctx ht hk h => (lastPost.2.2.1 ctx ht hk h).2,
          (lastPost.2.2.2 _ rfl).2⟩
      have ret := (MBody.evalWith_lift_ok tail₂).1
      cases r₃
      case Ok => iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
                 cases Result.ok_injective ret
                 exact back
      cases Result.ok_injective ret
      exact back
    · cases Result.ok_injective (MBody.evalWith_lift_ok tail₂).1
      exact .refl _
  · cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    exact ⟨fun t ht h => ⟨fun _ _ => trivial, kept.1 t ht h⟩,
      fun ctx ht hk _ h => ⟨fun _ _ => trivial, kept.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, kept.2.2.trans h⟩⟩

private theorem worker_step_const (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (n : U32) (ls : nbe.List) (cls : nbe.Class) (sp : U32) (v : nbe.V) (whnf : Bool) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Const n ls cls, sp, v, whnf), en))
      (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Const n ls cls, sp, v, whnf), en)) := by
  apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst ((nbe.Head.Const n ls cls, sp, v, whnf), en))
  intro calls ih q out rest run legal ready
  rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
  unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run

  have fixed := ready.2
  rcases out with ⟨result, final⟩
  cases cls
  case Definition | Recursor | QuotLift | QuotInd =>
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
        (by repeat' first | exact fixed | exact trivial | constructor)
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk hh h => by
          first | exact post.2.2.1 ctx ht hk h | exact post.2.2.1 ctx ht hk h hh,
        fun k h => post.2.2.2 k h⟩
  all_goals
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun _ _ h => ⟨fun _ _ => trivial, h⟩, fun _ _ _ _ h => ⟨fun _ _ => trivial, h⟩,
        fun _ h => ⟨trivial, h⟩⟩

private theorem Worker.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x)
      (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x) := by
  rcases x with ⟨⟨head, sp, v, whnf⟩, en⟩
  cases head with
  | Proj n idx obj => exact worker_step_proj own t ev c hst n idx obj sp v whnf en
  | Const n ls cls => exact worker_step_const own t ev c hst n ls cls sp v whnf en
  | Var a b =>
    apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst _)
    intro calls ih q out rest run legal ready
    rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
    unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run

    rcases out with ⟨result, final⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨fun _ _ => trivial, h⟩, fun _ _ _ _ h => ⟨fun _ _ => trivial, h⟩,
      fun _ h => ⟨trivial, h⟩⟩
  | Local a =>
    apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst _)
    intro calls ih q out rest run legal ready
    rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
    unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run

    have fixed := ready.2
    have kept := WorkerKept.refl en
    rcases out with ⟨result, final⟩
    suffices frame : WorkerKept en final by
      exact ⟨fun t ht h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial, frame.1 t ht h⟩,
        fun ctx ht hk _ h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial, frame.2.1 ctx ht hk h⟩,
        fun k h => ⟨trivial, frame.2.2.trans h⟩⟩
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨li, _, run⟩ := bind_lift_ok run
    cases h : li.value with
    | none =>
      dsimp only at run
      rw [h] at run
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact kept
    | some expr =>
      dsimp only at run
      rw [h] at run
      worker_frame_child (exact kept)
      obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
      have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
      obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective ret
      exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_app_buffer " input:term " with " children:num " then " writes:num : tactic => `(tactic| (
  let en := $input
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate $children worker_frame_child (exact ⟨fun t ht h => by intros; exact ⟨trivial, kept.1 t ht h⟩,
    fun ctx ht hk h => by intros; exact ⟨trivial, kept.2.1 ctx ht hk h⟩,
    fun k h => by intros; exact ⟨trivial, kept.2.2.trans h⟩⟩)
  iterate $writes obtain ⟨_, _, run⟩ := bind_lift_ok run
  have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, ready.2⟩
  exact ⟨fun t ht h => post.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => post.2.2.2 k (kept.2.2.trans h)⟩))

worker_member Engine.eval_app_loop5_loop0
    (en, env1, firstF, firstA, fp, f2, a2, hd, hp, args, f, i, tail) ih legal ready run =>
  by_cases more : i > 0#usize
  · as_aux_lemma =>
    replace run := (evalWith_dite_pos more).symm.trans run
    worker_app_buffer en with 1 then 1
  as_aux_lemma =>
    have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, head, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ head ht h).2⟩,
      fun c ht hk h _ _ _ _ _ _ _ _ _ _ hn => ⟨trivial, (nbe.Engine.neutral_apply_head.names_kept c _ _ _ _ head ht hk h hn).2⟩,
      fun k h _ _ _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_head.key_kept k _ _ _ _ head h).2⟩⟩

set_option hygiene false in
local macro "worker_buffer_slice " writes:num " reads " reads:num : tactic => `(tactic| (
  by_cases more : i > 0#usize
  · as_aux_lemma =>
    replace run := (evalWith_dite_pos more).symm.trans run
    worker_app_buffer en with 1 then $writes
  as_aux_lemma =>
    have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    iterate $reads obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, head, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_slice.phys_kept t _ _ _ _ _ head ht h).2⟩,
      fun c ht hk h _ _ _ hh _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_slice.names_kept c _ _ _ _ _ head ht hk h hh).2⟩,
      fun k h _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_slice.key_kept k _ _ _ _ _ head h).2⟩⟩))

worker_member Engine.eval_app_loop5_loop1
    (en, env1, firstF, firstA, fp, f2, a2, hd, hp, args, f, i, tail) ih legal ready run =>
  worker_buffer_slice 2 reads 1

worker_member Engine.eval_app_loop5_loop2
    (en, env1, firstF, firstA, fp, f2, a2, hd, hp, args, f, i, tail) ih legal ready run =>
  worker_buffer_slice 2 reads 1

worker_member Engine.eval_app_loop5_loop3
    (en, env1, firstF, firstA, fp, f2, a2, hd, hp, args, f, i, tail) ih legal ready run =>
  worker_buffer_slice 1 reads 0

private theorem Worker.Engine.definition (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.definition.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.definition.index x)
      (members Engine.definition.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.definition own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n, ls⟩
  rw [show members Engine.definition.index = Engine.definition.member from member_eq% Engine.definition.index] at run
  unfold Engine.definition.member at run
  worker_result_frame en out
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl en
  worker_decl_read ready.1 with (exact found)
  have wf := evalTransferWF_of_teuc hst fixed
  dsimp only at run
  cases hk : d.kind <;> rw [hk] at run
  case Definition =>
    by_cases unsafeDecl : d.unsafe_ = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos unsafeDecl).symm.trans run)).1
      exact found
    replace run := (evalWith_dite_neg unsafeDecl).symm.trans run
    by_cases partialDecl : d.partial = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos partialDecl).symm.trans run)).1
      exact found
    replace run := (evalWith_dite_neg partialDecl).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨levels, _, run⟩ := bind_lift_ok run
    by_cases mismatch : (d.params.len != levels.len) = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos mismatch).symm.trans run)).1
      exact found
    replace run := (evalWith_dite_neg mismatch).symm.trans run
    obtain ⟨⟨r, next⟩, _, sub, run⟩ := bind_body_ok run
    have root := Ext.subst_root_src wf legal sub
    have front := found.trans (d := next)
      ⟨fun t ht h => (nbe.Engine.subst_root.phys_kept t _ _ _ _ root ht h).2,
        fun ctx ht hk h => (nbe.Engine.subst_root.names_kept ctx _ _ _ _ root ht hk h).2,
        (nbe.Engine.subst_root.key_kept _ _ _ _ _ root rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    obtain ⟨_, cut⟩ := body_prefix _ _ sub
    have legal := allReplies_suffix (cut ▸ legal)
    have ready := (WF.nbe.Engine.subst_root.teuc_wf t ev c _ _ _ _ fixed root).2
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial⟩
    have done := front.trans (d := last)
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact done
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact done
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact found

worker_member Engine.unfold (en, n, ls, sp, whnf) ih legal ready run =>
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  rename_i val
  cases val
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1.2, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
    fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

worker_member Engine.unfold_body (en, n, ls, sp) ih legal ready run =>
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  rename_i val
  cases val
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨⟨_, _⟩, _, applyRun, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ applyRun).2 (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial, trivial⟩
  obtain ⟨mapped, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact ⟨fun t ht h => ⟨by cases mapped <;> first | exact trivial | exact fun _ _ => trivial, (tail.2.1 t ht (post.2.1 t ht h).2).2⟩,
    fun ctx ht hk h => ⟨by cases mapped <;> first | exact trivial | exact fun _ _ => trivial, (tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2⟩,
    fun k h => ⟨trivial, (tail.2.2.2 k (post.2.2.2 k h).2).2⟩⟩

set_option hygiene false in
local macro "worker_string_parts" : tactic => `(tactic| (
  obtain ⟨⟨r, parts⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.string_parts_src (evalTransferWF_of_teuc hst fixed) legal step
  have names := fun ctx ht hk h => nbe.Engine.string_parts.names_kept ctx _ _ src ht hk (kept.2.1 ctx ht hk h)
  have kept : WorkerKept en parts :=
    ⟨fun t ht h => (nbe.Engine.string_parts.phys_kept t _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (names ctx ht hk h).1.2, (nbe.Engine.string_parts.key_kept _ _ _ src kept.2.2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.string_parts.teuc_wf _ _ _ _ _ fixed src).2))

set_option hygiene false in
local macro "worker_string_named " bound:term : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, next⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.named_src (evalTransferWF_of_teuc hst fixed) legal step
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.named.phys_kept t _ _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.named.names_kept ctx _ _ _ _ src ht hk (kept.2.1 ctx ht hk h)
        (let bounds := (names ctx ht hk h).2; $bound)).2, (nbe.Engine.named.key_kept _ _ _ _ _ src kept.2.2).2⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.named.teuc_wf _ _ _ _ _ _ _ fixed src).2))

private theorem Worker.Engine.string_constructor (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.string_constructor.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.string_constructor.index x)
      (members Engine.string_constructor.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.string_constructor own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, s⟩
  rw [show members Engine.string_constructor.index = Engine.string_constructor.member from member_eq% Engine.string_constructor.index] at run
  unfold Engine.string_constructor.member at run
  worker_result_frame en out
  obtain ⟨⟨supported, first⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.string_expansion_supported_src (evalTransferWF_of_teuc hst ready.1) legal step
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.impl.string_expansion_supported.phys_kept t _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.impl.string_expansion_supported.names_kept ctx _ _ src ht hk h).2,
      (nbe.Engine.impl.string_expansion_supported.key_kept _ _ _ src rfl).2⟩
  by_cases allowed : supported = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg allowed).symm.trans run)).1
    exact kept
  replace run := (evalWith_dite_pos allowed).symm.trans run
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.impl.string_expansion_supported.teuc_wf _ _ _ _ _ ready.1 src).2
  worker_frame_child (exact kept)
  worker_string_parts
  worker_string_named bounds.2.2.2.2
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩

private theorem Worker.Engine.string_list (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.string_list.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.string_list.index x)
      (members Engine.string_list.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.string_list own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, s⟩
  rw [show members Engine.string_list.index = Engine.string_list.member from member_eq% Engine.string_list.index] at run
  unfold Engine.string_list.member at run
  worker_result_frame en out
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v <;> try exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_string_parts
  worker_string_named bounds.1
  worker_string_named bounds.2.1
  worker_string_named bounds.2.2.1
  worker_string_named bounds.2.2.2.1
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨route, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial, trivial, trivial⟩
  rcases route with ⟨_, _⟩ | ⟨_, _⟩ <;>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;>
    exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩

worker_member Engine.eval_let_loop (value, en, env₁, body) ih legal ready run =>
  have fixed := ready.2.1
  have kept := WorkerKept.refl en
  worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
    fun ctx ht hk h => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨isLet, _, run⟩ := bind_lift_ok run
  by_cases nested : isLet = true
  · replace run := (evalWith_dite_pos nested).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, extended⟩, extend, run⟩ := bind_lift_ok run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ fixed extend).2
    have added := kept.trans (d := extended)
      ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
        fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
        (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
      ⟨trivial, fixed, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (added.1 t ht h),
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (added.2.1 ctx ht hk h),
      fun k h => tail.2.2.2 k (added.2.2.trans h)⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg nested).symm.trans run)
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

set_option hygiene false in
local macro "worker_family_exit" : tactic => `(tactic| (
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact kept))

set_option hygiene false in
local macro "worker_family_levels" : tactic => `(tactic| (
  obtain ⟨⟨equal, first⟩, _, levelsRun, run⟩ := bind_body_ok run
  have src := Ext.levels_eq_src (evalTransferWF_of_teuc hst fixed) legal levelsRun
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.levels_eq.phys_kept t _ _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.levels_eq.names_kept ctx _ _ _ _ src ht hk (kept.2.1 ctx ht hk h)).2,
      (nbe.Engine.levels_eq.key_kept _ _ _ _ _ src kept.2.2).2⟩
  have fixed := (WF.nbe.Engine.levels_eq.teuc_wf _ _ _ _ _ _ _ fixed src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ levelsRun
  have legal := allReplies_suffix (cut ▸ legal)
  by_cases sameLevels : equal = true
  case neg =>
    replace run := (evalWith_dite_neg sameLevels).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_pos sameLevels).symm.trans run))

set_option hygiene false in
local macro "worker_family_finish" : tactic => `(tactic| (
  obtain ⟨res, _, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal ⟨trivial, fixed, trivial, trivial⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases res
  · cases Result.ok_injective ret
    exact kept.trans ⟨post.2.1, post.2.2.1, post.2.2.2 _ rfl⟩
  · cases Result.ok_injective ret
    exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2.1,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1, (post.2.2.2 _ rfl).2.1⟩))

private theorem Worker.Engine.constructor_of_family (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.constructor_of_family.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.constructor_of_family.index x)
      (members Engine.constructor_of_family.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.constructor_of_family own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, induct, levels, sp, params, expected⟩
  rw [show members Engine.constructor_of_family.index = Engine.constructor_of_family.member from member_eq% Engine.constructor_of_family.index] at run
  unfold Engine.constructor_of_family.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, read, run⟩ := bind_lift_ok run
  clear read
  cases v
  case Neutral h esp =>
    cases h
    case Const n ls cls =>
      by_cases wrong : (n != induct) = true
      · replace run := (evalWith_dite_pos wrong).symm.trans run
        worker_family_exit
      replace run := (evalWith_dite_neg wrong).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨size, _, run⟩ := bind_lift_ok run
      by_cases small : size < params
      · replace run := (evalWith_dite_pos small).symm.trans run
        worker_family_exit
      replace run := (evalWith_dite_neg small).symm.trans run
      worker_family_levels
      iterate 6 obtain ⟨_, _, run⟩ := bind_lift_ok run
      worker_family_finish
    all_goals worker_family_exit
  all_goals worker_family_exit

private theorem Worker.Engine.same_family_instance (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.same_family_instance.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.same_family_instance.index x)
      (members Engine.same_family_instance.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.same_family_instance own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, actual, expected⟩
  rw [show members Engine.same_family_instance.index = Engine.same_family_instance.member from member_eq% Engine.same_family_instance.index] at run
  unfold Engine.same_family_instance.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, read, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, read', run⟩ := bind_lift_ok run
  clear read read'
  cases left with
  | Neutral h asp =>
    cases right with
    | Neutral h' esp =>
      cases h with
      | Const n ls cls =>
        cases h' with
        | Const n' ls' cls' =>
          by_cases wrong : (n != n') = true
          · replace run := (evalWith_dite_pos wrong).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_neg wrong).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨j, _, run⟩ := bind_lift_ok run
          by_cases mismatch : (i != j) = true
          · replace run := (evalWith_dite_pos mismatch).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_neg mismatch).symm.trans run
          worker_family_levels
          iterate 9 obtain ⟨_, _, run⟩ := bind_lift_ok run
          worker_family_finish
        | _ => worker_family_exit
      | _ => worker_family_exit
    | _ => worker_family_exit
  | _ => worker_family_exit

private theorem Worker.Engine.static_proof (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.static_proof.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.static_proof.index x)
      (members Engine.static_proof.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.static_proof own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members Engine.static_proof.index = Engine.static_proof.member from member_eq% Engine.static_proof.index] at run
  unfold Engine.static_proof.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Var =>
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
      split at ret
      · iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret <;> cases Result.ok_injective ret <;> exact kept
      cases Result.ok_injective ret
      exact kept
    case Const =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨k, _, run⟩ := bind_lift_ok run
      by_cases over : k ≥ 64#u32
      · replace run := (evalWith_dite_pos over).symm.trans run
        worker_family_exit
      obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_neg over).symm.trans run)
      have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
      have kept : WorkerKept en first :=
        ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
          (post.2.2.2 _ rfl).2⟩
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r
      case Err =>
        cases Result.ok_injective ret
        exact kept
      iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact kept
    all_goals worker_family_exit
  all_goals worker_family_exit

private theorem WorkerKept.clearFailure {en first : nbe.Engine} (kept : WorkerKept en first) :
    WorkerKept en { first with failure := none } := by
  refine ⟨?_, ?_, kept.2.2⟩
  · intro t ht h
    obtain ⟨same, store, locals, packed, extra, _⟩ := kept.1 t ht h
    exact ⟨same, store, locals, packed, extra, fun _ h => nomatch h⟩
  intro ctx ht hk h
  obtain ⟨same, env, packed, extra, store, _⟩ := kept.2.1 ctx ht hk h
  exact ⟨same, env, packed, extra, store, fun _ h => nomatch h⟩

private theorem Worker.Engine.signature (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.signature.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.signature.index x)
      (members Engine.signature.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.signature own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n⟩
  rw [show members Engine.signature.index = Engine.signature.member from member_eq% Engine.signature.index] at run
  unfold Engine.signature.member at run
  worker_result_frame en out
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl _
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2
  cases r
  case' Err =>
    by_cases abort : first.aborted = true
    · replace run := (evalWith_dite_pos abort).symm.trans run
      worker_family_exit
    obtain ⟨spent, _, run⟩ := bind_lift_ok ((evalWith_dite_neg abort).symm.trans run)
    by_cases exhausted : spent = true
    · replace run := (evalWith_dite_pos exhausted).symm.trans run
      worker_family_exit
    obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg exhausted).symm.trans run)
    have fixed : TEUCFrame.holds t ev c { first with failure := none } := fixed
    have kept := kept.clearFailure
  all_goals
    obtain ⟨⟨_, last⟩, _, absent, run⟩ := bind_body_ok run
    have src := Ext.absent_arguments_src (evalTransferWF_of_teuc hst fixed) legal absent
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h => (nbe.Engine.absent_arguments.phys_kept t _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.absent_arguments.names_kept ctx _ _ _ src ht hk (kept.2.1 ctx ht hk h)).2,
      (nbe.Engine.absent_arguments.key_kept _ _ _ _ src kept.2.2).2⟩

private theorem Worker.Engine.declared_signature (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.declared_signature.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.declared_signature.index x)
      (members Engine.declared_signature.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.declared_signature own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n⟩
  rw [show members Engine.declared_signature.index = Engine.declared_signature.member from member_eq% Engine.declared_signature.index] at run
  unfold Engine.declared_signature.member at run
  worker_result_frame en out
  worker_decl_read ready.1 with (exact found)
  have wf := evalTransferWF_of_teuc hst fixed
  obtain ⟨⟨levels, u⟩, _, params, run⟩ := bind_body_ok run
  have ps := Ext.universes_param_levels_src wf legal params
  obtain ⟨_, cut⟩ := body_prefix _ _ params
  have legal := allReplies_suffix (cut ▸ legal)
  let seeded := { first with s := { first.s with u } }
  have front : WorkerKept en seeded := by
    refine ⟨found.1, ?_, found.2.2⟩
    intro ctx ht hk h
    obtain ⟨decl, same, env, packed, extra, ⟨old, slots⟩, fail⟩ := nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h
    have hu := term.Universes.param_levels.names_kept ctx _ _ _ ps ht hk old
      (by simpa [SliceIn, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using decl.2.1)
    exact ⟨same, env, packed, extra, ⟨hu.2, slots⟩, fail⟩
  obtain ⟨⟨_, listed⟩, step, run⟩ := bind_lift_ok run
  have kept : WorkerKept en listed :=
    ⟨fun t ht h => (nbe.Engine.list.phys_kept t _ _ _ step ht (front.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.list.names_kept ctx _ _ _ step ht hk (front.2.1 ctx ht hk h)).2,
      (nbe.Engine.list.key_kept _ _ _ _ step front.2.2).2⟩
  have fixed : TEUCFrame.holds t ev c seeded :=
    ⟨fixed.1, fixed.2.1, fixed.2.2.1, Ext.universes_param_levels_wf wf.storeLevelsWF wf.storeLevelMapFlat ps⟩
  have fixed := (WF.nbe.Engine.list.teuc_wf t ev c seeded _ _ fixed step).2
  worker_frame_child (exact kept)
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial⟩
  exact kept.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
    fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_stop_if_true" : tactic => `(tactic| (
  obtain ⟨stop, _, run⟩ := bind_lift_ok run
  by_cases yes : stop = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg yes).symm.trans run))

private theorem Worker.Engine.proof_irrelevant (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.proof_irrelevant.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.proof_irrelevant.index x)
      (members Engine.proof_irrelevant.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.proof_irrelevant own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.proof_irrelevant.index = Engine.proof_irrelevant.member from member_eq% Engine.proof_irrelevant.index] at run
  unfold Engine.proof_irrelevant.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate 2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    worker_stop_if_true
  iterate 2
    worker_frame_child (exact kept)
    worker_stop_if_true
  iterate 2 worker_frame_child (exact kept)
  rename_i isProp _
  by_cases yes : isProp = true
  case neg =>
    replace run := (evalWith_dite_neg yes).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_pos yes).symm.trans run
  worker_frame_child (exact kept)
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_level_eq" : tactic => `(tactic| (
  obtain ⟨⟨zero, first⟩, _, eq, run⟩ := bind_body_ok run
  have src := Ext.level_eq_src (evalTransferWF_of_teuc hst fixed) legal eq
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.level_eq.phys_kept t _ _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.level_eq.names_kept ctx _ _ _ _ src ht hk (kept.2.1 ctx ht hk h)).2,
      (nbe.Engine.level_eq.key_kept _ _ _ _ _ src kept.2.2).2⟩
  have fixed := (WF.nbe.Engine.level_eq.teuc_wf _ _ _ _ _ _ _ fixed src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem Worker.Engine.telescope_signature (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.telescope_signature.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.telescope_signature.index x)
      (members Engine.telescope_signature.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.telescope_signature own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ty, k⟩
  rw [show members Engine.telescope_signature.index = Engine.telescope_signature.member from member_eq% Engine.telescope_signature.index] at run
  unfold Engine.telescope_signature.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  by_cases full : k ≥ 64#u32
  · replace run := (evalWith_dite_pos full).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg full).symm.trans run
  worker_frame_child (exact kept)
  worker_level_eq
  obtain ⟨⟨marked, sig⟩, pos, mark, run⟩ := MBody.evalWith_bind_ok run
  have same : marked = first := by
    by_cases yes : zero = true
    · obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans mark)
      iterate 4 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      rfl
    obtain ⟨_, _, _, mark⟩ := bind_body_ok ((evalWith_dite_neg yes).symm.trans mark)
    obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok mark).1
    cases Result.ok_injective ret
    rfl
  subst marked
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ mark
  have legal := allReplies_suffix (cut ▸ legal)
  worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    replace run := (evalWith_dite_neg isPi).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 2 worker_frame_child (exact kept)
  worker_level_eq
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨res, final⟩, _, under, run⟩ := MBody.evalWith_bind_ok run
  have back : WorkerKept en final := by
    worker_binder_tail under
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases res
  case Err =>
    cases Result.ok_injective ret
    exact back
  iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact back

private theorem Worker.Engine.conv_unit (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_unit.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_unit.index x)
      (members Engine.conv_unit.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_unit own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_unit.index = Engine.conv_unit.member from member_eq% Engine.conv_unit.index] at run
  unfold Engine.conv_unit.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate 2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    worker_stop_if_true
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      cases cls
      case Inductive =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨structureTest, _, test, run⟩ := bind_body_ok run
        obtain ⟨_, cut⟩ := body_prefix _ _ test
        have legal := allReplies_suffix (cut ▸ legal)
        by_cases structureOK : structureTest = true
        case neg =>
          replace run := (evalWith_dite_neg structureOK).symm.trans run
          worker_family_exit
        replace run := (evalWith_dite_pos structureOK).symm.trans run
        worker_decl_read fixed with (exact kept.trans found)
        have kept := kept.trans found
        dsimp only at run
        cases kind : d.kind <;> rw [kind] at run
        case Inductive params indices ctors b b1 ix v result last =>
          iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨size, _, run⟩ := bind_lift_ok run
          by_cases wrong : (size != params) = true
          · replace run := (evalWith_dite_pos wrong).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_neg wrong).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          worker_decl_read fixed with (exact kept.trans found)
          have kept := kept.trans found
          obtain ⟨empty, _, run⟩ := bind_lift_ok run
          by_cases unit : empty = true
          case neg =>
            replace run := (evalWith_dite_neg unit).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_pos unit).symm.trans run
          worker_frame_child (exact kept)
          have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial⟩
          exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
            fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
        all_goals worker_family_exit
      all_goals worker_family_exit
    all_goals worker_family_exit
  all_goals worker_family_exit

private theorem Worker.Engine.conv_structure_eta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_structure_eta.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_structure_eta.index x)
      (members Engine.conv_structure_eta.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_structure_eta own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_structure_eta.index = Engine.conv_structure_eta.member from member_eq% Engine.conv_structure_eta.index] at run
  unfold Engine.conv_structure_eta.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      cases cls
      case Constructor =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        worker_stop_if_true
        worker_decl_read fixed with (exact found)
        have kept := found
        dsimp only at run
        cases kind : d.kind <;> rw [kind] at run
        case Constructor induct params fields =>
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨structureTest, _, test, run⟩ := bind_body_ok run
          obtain ⟨_, cut⟩ := body_prefix _ _ test
          have legal := allReplies_suffix (cut ▸ legal)
          by_cases structureOK : structureTest = true
          case neg =>
            replace run := (evalWith_dite_neg structureOK).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_pos structureOK).symm.trans run
          iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨size, _, run⟩ := bind_lift_ok run
          obtain ⟨arity, _, run⟩ := bind_lift_ok run
          by_cases wrong : (size != arity) = true
          · replace run := (evalWith_dite_pos wrong).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_neg wrong).symm.trans run
          iterate 3 worker_frame_child (exact kept)
          rename_i equal _
          by_cases yes : equal = true
          case neg =>
            replace run := (evalWith_dite_neg yes).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_pos yes).symm.trans run
          iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨res, _, loop, run⟩ := bind_call_ok run
          have post := (ih _ _ _ _ _ loop).2 legal ⟨trivial, fixed, trivial, trivial, trivial, trivial⟩
          have parent := fun ctx ht hk h => by
            have names := (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h).1.2.2
            rw [kind] at names
            exact names
          cases res
          case inl =>
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact ⟨fun t ht h => post.2.1 t ht (kept.1 t ht h),
              fun ctx ht hk h => post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (parent ctx ht hk h),
              post.2.2.2 _ kept.2.2⟩
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact ⟨fun t ht h => (post.2.1 t ht (kept.1 t ht h)).2.1,
            fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (parent ctx ht hk h)).2.1,
            (post.2.2.2 _ kept.2.2).2.1⟩
        all_goals worker_family_exit
      all_goals worker_family_exit
    all_goals worker_family_exit
  all_goals worker_family_exit

local macro "worker_argument_exit " kept:ident : tactic =>
  `(tactic| exact ⟨fun t ht h _ _ _ => ⟨trivial, ($kept).1 t ht h⟩,
      fun ctx ht hk h => ⟨trivial, ($kept).2.1 ctx ht hk h⟩, fun k h => ⟨trivial, ($kept).2.2.trans h⟩⟩)

worker_member Engine.check_argument (en, e, env₁, a, dom, fnTy, remaining) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨⟨live, verdict⟩, _, compareRun, tail⟩ := MBody.evalWith_bind_ok run
  cases r
  case Err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok compareRun).1)
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    worker_argument_exit kept
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, next⟩, _, call, compareRun⟩ := bind_call_ok compareRun
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok compareRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨post.1.2, trivial, trivial⟩
  have kept : WorkerKept en next := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case' Ok =>
    rename_i same _
    cases same
  all_goals try
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    worker_argument_exit kept
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨⟨r, last⟩, _, retry, tail⟩ := bind_call_ok tail
  have post := (ih _ _ _ _ _ retry).2 (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial, trivial, trivial⟩
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok tail
  cases r
  case Err =>
    cases Result.ok_injective finish
    worker_argument_exit kept
  obtain ⟨⟨_, _⟩, diag, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  exact ⟨fun t ht h _ he ha => ⟨trivial,
      (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht (kept.1 t ht h) ⟨he, ha⟩).2⟩,
    fun ctx ht hk h => ⟨trivial,
      (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk (kept.2.1 ctx ht hk h) trivial).2⟩,
    fun k h => ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag (kept.2.2.trans h)).2⟩⟩

set_option hygiene false in
local macro "worker_spine_seed" : tactic => `(tactic| (
  have post : route.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
      (fun p => WorkerKept en p.2) := by
    cases node
    case Neutral =>
      rename_i head _
      cases head
      case Const =>
        obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok step
        have child := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
        have kept : WorkerKept en first :=
          ⟨fun t ht h => (child.2.1 t ht h).2, fun ctx ht hk h => (child.2.2.1 ctx ht hk h).2,
            (child.2.2.2 _ rfl).2⟩
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        cases r
        case Err =>
          cases Result.ok_injective ret
          exact kept
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact ⟨kept, child.1.2⟩
      all_goals
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact ⟨kept, fixed⟩
    all_goals
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact ⟨kept, fixed⟩
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ step
  obtain ⟨kept, fixed⟩ := post
  obtain ⟨res, _, loop, run⟩ := bind_call_ok run))

set_option hygiene false in
local macro "worker_spine_start" : tactic => `(tactic| (
  have fixed := ready.1
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, _, run⟩ := bind_lift_ok run
  by_cases same : left.2 = right.2
  · replace run := (evalWith_dite_pos same).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg same).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len', _, run⟩ := bind_lift_ok run
  by_cases mismatch : (len != len') = true
  · replace run := (evalWith_dite_pos mismatch).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg mismatch).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  worker_spine_seed))

set_option hygiene false in
local macro "worker_spine_frames" : tactic => `(tactic| (
  have phys := fun t ht h =>
    let h1 := kept.1 t ht h
    tail.2.1 t ht h1 h1.2.2.2.1 h1.2.2.2.2.1
  have names := fun ctx ht hk h =>
    let h1 := kept.2.1 ctx ht hk h
    tail.2.2.1 ctx ht hk h1 h.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.1
  have key := tail.2.2.2 _ kept.2.2 rfl rfl (congrArg Prod.fst kept.2.2)
    (congrArg (fun x => x.2.2.1) kept.2.2)))

private theorem Worker.Engine.conv_spines (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_spines.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_spines.index x)
      (members Engine.conv_spines.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_spines own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_spines.index = Engine.conv_spines.member from member_eq% Engine.conv_spines.index] at run
  unfold Engine.conv_spines.member at run
  worker_result_frame en out
  worker_spine_start
  have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, fixed, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ready.1.2.1, ready.1.2.2.1, trivial, trivial, trivial, fixed.2.1, fixed.2.2.1⟩
  worker_spine_frames
  cases res
  case inl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨phys, names, key⟩
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨fun t ht h => (phys t ht h).2.1, fun ctx ht hk h => (names ctx ht hk h).2.1, key.2.1⟩

private theorem Worker.Engine.probe_spines (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.probe_spines.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.probe_spines.index x)
      (members Engine.probe_spines.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.probe_spines own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.probe_spines.index = Engine.probe_spines.member from member_eq% Engine.probe_spines.index] at run
  unfold Engine.probe_spines.member at run
  worker_result_frame en out
  by_cases probing : core.option.Option.is_some en.probe = true
  · replace run := (evalWith_dite_pos probing).symm.trans run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  replace run := (evalWith_dite_neg probing).symm.trans run
  worker_spine_start
  have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, fixed, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, ready.1.2.1, ready.1.2.2.1, trivial, trivial, trivial, fixed.2.1, fixed.2.2.1⟩
  worker_spine_frames
  cases res
  case inl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => (phys t ht h).2, fun ctx ht hk h => (names ctx ht hk h).2, key.2⟩
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  refine ⟨?_, ?_, key⟩
  · intro t ht h
    obtain ⟨_, same, packed, extra, _, _, _, store, _, locals, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, fail, _⟩ := phys t ht h
    exact ⟨same, store, locals, packed, extra, fail⟩
  intro ctx ht hk h
  obtain ⟨_, same, packed, extra, _, env, _, store, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, fail, _⟩ := names ctx ht hk h
  exact ⟨same, env, packed, extra, store, fail⟩

private theorem worker_probe_next {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} (input : In Engine.probe_spines_loop.index)
    {q rest : Cursor pureSignature} {out : Out Engine.probe_spines_loop.index}
    {next : nbe.Engine} {iter : core.ops.range.Range Usize} {bit : Bool}
    (kept : WorkerKept input.2.1 next) (fixed : TEUCFrame.holds t e c next)
    (ready : L014InTEUC t e c Engine.probe_spines_loop.index input)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (step : workerSpec own t e c Engine.probe_spines_loop.index
      (let (_, _, x, y, sx, sy, ax, lenx, ay, leny, ignorable, _, args) := input
       (iter, next, x, y, sx, sy, ax, lenx, ay, leny, ignorable, bit, args)) q out rest) :
    workerPhys Engine.probe_spines_loop.index input out ∧
    workerNames Engine.probe_spines_loop.index input out ∧
    workerKey Engine.probe_spines_loop.index input out := by
  rcases input with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have tail := step.2 legal ⟨trivial, fixed, ready.2.2⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

private theorem worker_probe_stop (x : In Engine.probe_spines_loop.index)
    (first : nbe.Engine) (r : core.result.Result Bool nbe.Fail)
    (iter : core.ops.range.Range Usize) (kept : WorkerKept x.2.1 first) :
    let out : Out Engine.probe_spines_loop.index := .inr
      (r, first.t, first.packed, first.extra, first.decl_meta, first.env, first.context, first.s,
        first.params, first.locals, first.local_binders, first.local_infer, first.local_eval,
        first.local_values, first.scope, first.unsafe_, first.known, first.string_expansion_supported,
        first.eager, first.native, first.wanted, first.d, first.depth, first.depth_limit, first.budget,
        first.admission, first.in_whnf, first.first_trial_env, first.trial_evals, false, first.failure,
        iter, fun r => r)
    workerPhys Engine.probe_spines_loop.index x out ∧ workerNames Engine.probe_spines_loop.index x out ∧
      workerKey Engine.probe_spines_loop.index x out := by
  dsimp only
  exact ⟨fun t ht h _ _ => by
      obtain ⟨same, store, locals, packed, extra, fail⟩ := kept.1 t ht h
      exact ⟨by cases r <;> exact trivial, same, packed, extra, trivial, trivial, trivial, store,
        trivial, locals, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, fun _ _ => trivial, trivial, trivial, fun _ _ => trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, fail, trivial,
        trivial⟩,
    fun ctx ht hk h _ _ _ _ => by
      obtain ⟨same, env, packed, extra, store, fail⟩ := kept.2.1 ctx ht hk h
      exact ⟨by cases r <;> exact trivial, same, packed, extra, trivial, env, trivial, store,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, fun _ _ => trivial, trivial, trivial, fun _ _ => trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, fail, trivial,
        trivial⟩,
    fun _ h _ _ _ _ => kept.2.2.trans h⟩

private theorem Worker.Engine.probe_spines_loop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.probe_spines_loop.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.probe_spines_loop.index x)
      (members Engine.probe_spines_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.probe_spines_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.probe_spines_loop.index = Engine.probe_spines_loop.member from member_eq% Engine.probe_spines_loop.index] at run
  unfold Engine.probe_spines_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ _ => ⟨trivial, h⟩, fun _ _ _ h _ _ _ _ => ⟨trivial, h⟩,
      fun _ h _ _ _ _ => ⟨trivial, h⟩⟩
  obtain ⟨route, skip, run⟩ := bind_lift_ok run
  obtain ⟨path, mid, step, run⟩ := MBody.evalWith_bind_ok run
  cases route
  case inr =>
    split at skip
    case isFalse => cases Result.ok_injective skip
    iterate 2 obtain ⟨_, _, skip⟩ := bind_eq_ok skip
    split at skip <;> cases Result.ok_injective skip
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    exact ((ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready).2
  iterate 4 obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨same, _, step⟩ := bind_lift_ok step
  by_cases equal : same = true
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos equal).symm.trans step)
    cases Result.ok_injective ret
    exact ((ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready).2
  obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok ((evalWith_dite_neg equal).symm.trans step)
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready.2.1, trivial, trivial⟩
  have kept : WorkerKept x.2.1 first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok step
  simp only [core.mem.take, core.default.DefaultBool.default, bind_ok, Aeneas.Std.uncurry_apply_pair] at finish
  by_cases exhausted : first.aborted = true
  · erw [ite_eq_left exhausted] at finish
    cases Result.ok_injective finish
    have kept := kept.clearFailure
    exact worker_probe_next (next := { first with probe := none, aborted := false, failure := none })
      x kept post.1.2 ready legal (ih _ _ _ _ _ (MBody.evalWith_call_ok run))
  erw [ite_eq_right exhausted] at finish
  cases r
  case' Ok =>
    dsimp only at finish
    split at finish
    · cases Result.ok_injective finish
      exact worker_probe_next (next := { first with probe := none, aborted := false })
        x kept post.1.2 ready legal (ih _ _ _ _ _ (MBody.evalWith_call_ok run))
  all_goals
    cases Result.ok_injective finish
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_probe_stop x first _ _ kept

private theorem Worker.Engine.eval_app_loop0 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_app_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_app_loop0.index x)
      (members Engine.eval_app_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_app_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.eval_app_loop0.index = Engine.eval_app_loop0.member from member_eq% Engine.eval_app_loop0.index] at run
  unfold Engine.eval_app_loop0.member at run
  by_cases more : x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 > 0#usize
  · as_aux_lemma =>
      replace run := (evalWith_dite_pos more).symm.trans run
      worker_app_buffer x.1 with 1 then 1
  as_aux_lemma =>
    have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, head, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ head ht h).2⟩,
      fun c ht hk h _ _ _ _ _ _ _ _ _ hn => ⟨trivial, (nbe.Engine.neutral_apply_head.names_kept c _ _ _ _ head ht hk h hn).2⟩,
      fun k h _ _ _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_head.key_kept k _ _ _ _ head h).2⟩⟩

private theorem Worker.Engine.eval_app_loop1 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_app_loop1.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_app_loop1.index x)
      (members Engine.eval_app_loop1.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_app_loop1 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.eval_app_loop1.index = Engine.eval_app_loop1.member from member_eq% Engine.eval_app_loop1.index] at run
  unfold Engine.eval_app_loop1.member at run
  by_cases more : x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 > 0#usize
  · as_aux_lemma =>
      replace run := (evalWith_dite_pos more).symm.trans run
      worker_app_buffer x.1 with 2 then 0
  as_aux_lemma =>
    have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    cases Result.ok_injective ret
    exact ⟨fun _ _ h _ _ _ _ _ _ => ⟨trivial, h⟩, fun _ _ _ h _ _ _ _ _ _ _ _ _ => ⟨trivial, h⟩,
      fun _ h _ _ _ _ _ _ => ⟨trivial, h⟩⟩

set_option hygiene false in
local macro "worker_cold_continue" : tactic => `(tactic| (
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨kept, fixed⟩))

set_option hygiene false in
local macro "worker_cold_map" : tactic => `(tactic| (
  obtain ⟨⟨_, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact kept))

set_option hygiene false in
local macro "worker_cold_nat" : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, mk, run⟩ := bind_body_ok run
  have src := Ext.nat_constructor_src (evalTransferWF_of_teuc hst fixed) legal mk
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (nbe.Engine.nat_constructor.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.nat_constructor.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.nat_constructor.key_kept _ _ _ _ src rfl).2⟩
  cases r <;> worker_family_exit))

set_option hygiene false in
local macro "worker_cold_string" : tactic => `(tactic| (
  worker_frame_child (exact kept)
  rename_i expanded _
  cases expanded
  case none => worker_cold_continue
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r <;> worker_family_exit))

private noncomputable def workerColdRoute := worker_branch_body cold

private theorem worker_cold_route (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_cold.index)
    (a : core.result.Result (Option Bool) nbe.Fail × nbe.Engine) (left right : nbe.Val) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c a.2 →
        WorkerKept x.1 a.2 →
        route.elim (fun p => WorkerKept x.1 p ∧ TEUCFrame.holds t ev c p)
          (fun p => WorkerKept x.1 p.2))
      (workerColdRoute x a left right) := by
  intro calls ih q route pos run legal fixed kept
  unfold workerColdRoute at run
  let en := x.1
  cases left
  case Neutral =>
    cases right
    case Lam => worker_cold_map
    case Nat => worker_cold_nat
    case Str => worker_cold_string
    all_goals worker_cold_continue
  case Lam =>
    cases right
    case Neutral | Lam => worker_cold_map
    all_goals worker_cold_continue
  case Nat =>
    cases right
    case Neutral => worker_cold_nat
    all_goals worker_cold_continue
  case Str =>
    cases right
    case Neutral => worker_cold_string
    all_goals worker_cold_continue
  all_goals worker_cold_continue

private theorem Worker.Engine.conv_cold (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_cold.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_cold.index x)
      (members Engine.conv_cold.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_cold own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_cold.index = Engine.conv_cold.member from member_eq% Engine.conv_cold.index] at run
  unfold Engine.conv_cold.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_frame_child (exact kept)
  rename_i decision _
  cases decision
  case some => worker_family_exit
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, read, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, read', run⟩ := bind_lift_ok run
  clear read read'
  obtain ⟨route, pos, branch, finish⟩ := MBody.evalWith_bind_ok run
  have post := worker_cold_route own t ev c hst (en, x, y) (.Ok none, next) left right
    calls ih _ route pos branch legal fixed kept
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ branch
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kept, fixed⟩ := post
  have run := finish
  iterate 2
    worker_frame_child (exact kept)
    rename_i equal _
    by_cases yes : equal = true
    · replace run := (evalWith_dite_pos yes).symm.trans run
      worker_family_exit
    replace run := (evalWith_dite_neg yes).symm.trans run
  worker_cold_map

private theorem Worker.Engine.eval_lam_args_loop0 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_lam_args_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_lam_args_loop0.index x)
      (members Engine.eval_lam_args_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_lam_args_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁⟩
  rw [show members Engine.eval_lam_args_loop0.index = Engine.eval_lam_args_loop0.member from member_eq% Engine.eval_lam_args_loop0.index] at run
  unfold Engine.eval_lam_args_loop0.member at run
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  have stop (same : route = .inl ()) (legal : AllReplies (LegalReply pureClosures own) mid) :
      workerPhys Engine.eval_lam_args_loop0.index (args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁) out ∧
      workerNames Engine.eval_lam_args_loop0.index (args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁) out ∧
      workerKey Engine.eval_lam_args_loop0.index (args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁) out := by
    subst route
    obtain ⟨_, _, finish⟩ := bind_lift_ok finish
    obtain ⟨⟨r, _⟩, _, call, finish⟩ := bind_call_ok finish
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases r <;> cases Result.ok_injective ret
    all_goals
      exact ⟨fun t ht h => ⟨by first | exact trivial | exact ⟨trivial, trivial⟩, (post.2.1 t ht h).2⟩,
        fun ctx ht hk h _ => ⟨by first | exact trivial | exact ⟨trivial, trivial⟩, (post.2.2.1 ctx ht hk h).2⟩,
        fun k h _ _ => ⟨trivial, (post.2.2.2 k h).2⟩⟩
  by_cases more : i > 0#usize
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans step)
    exact stop (Result.ok_injective ret).symm legal
  obtain ⟨_, _, step⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans step)
  obtain ⟨_, _, packed, step⟩ := bind_body_ok step
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨done, _, step⟩ := bind_lift_ok step
  by_cases doneHere : done = true
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos doneHere).symm.trans step)
    exact stop (Result.ok_injective ret).symm legal
  replace step := (evalWith_dite_neg doneHere).symm.trans step
  iterate 3 obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨⟨r, next⟩, _, call, step⟩ := bind_call_ok step
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready.2.1, trivial, trivial⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
  cases r
  case Err =>
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact ⟨fun t ht h => post.2.1 t ht h,
      fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, fun k h _ _ => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := child.1
  obtain ⟨⟨last, inner, count⟩, roll, ret⟩ := bind_eq_ok ret
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  have recur := (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 (allReplies_suffix (cut ▸ legal))
  have envOK := ready.2.2.2.2.2.2.2.2.2.2.1
  have ctxOK := ready.2.2.2.2.2.2.2.2.2.2.2
  split at roll
  rotate_left
  · cases Result.ok_injective roll
    have tail := recur ⟨trivial, post.1.2, ready.2.2⟩
    exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩
  obtain ⟨_, _, roll⟩ := bind_eq_ok roll
  obtain ⟨⟨_, _⟩, scan, roll⟩ := bind_eq_ok roll
  cases Result.ok_injective roll
  have fixed := (WF.nbe.Engine.eval_lam_args_loop0_loop0.teuc_wf t ev c
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post.1.2 envOK ctxOK
    ready.2.1.2.1 ready.2.1.2.2.1 scan).1
  have tail := recur ⟨trivial, fixed, ready.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht h
    exact tail.2.1 t ht (nbe.Engine.eval_lam_args_loop0_loop0.phys_kept t
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scan ht
      (post.2.1 t ht h).2 h.2.2.2.1 h.2.2.2.2.1).1
  · intro ctx ht hk h he
    exact tail.2.2.1 ctx ht hk (nbe.Engine.eval_lam_args_loop0_loop0.names_kept ctx
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scan ht hk
      (post.2.2.1 ctx ht hk h).2 he h.2.2.1 h.2.2.2.1 h.2.1).1 he
  intro k h he hc
  exact tail.2.2.2 k (nbe.Engine.eval_lam_args_loop0_loop0.key_kept k
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scan
    (post.2.2.2 k h).2 he hc (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1 he hc

private theorem worker_member_steps (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (i : Fin 147) (x : In i) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c i x) (members i x) := by
  by_cases member : i = Engine.const_type.index
  · subst i
    exact Worker.Engine.const_type own t e c hst x
  by_cases member : i = Engine.value_type.index
  · subst i
    exact Worker.Engine.value_type own t e c hst x
  by_cases member : i = Engine.type_level.index
  · subst i
    exact Worker.Engine.type_level own t e c hst x
  by_cases member : i = Engine.lam_domain.index
  · subst i
    exact Worker.Engine.lam_domain own t e c hst x
  by_cases member : i = Engine.head_type.index
  · subst i
    exact Worker.Engine.head_type own t e c hst x
  by_cases member : i = Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index
  · subst i
    exact Worker.Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once own t e c hst x
  by_cases member : i = Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
  · subst i
    exact Worker.Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once own t e c hst x
  by_cases member : i = Engine.instantiate.index
  · subst i
    exact Worker.Engine.instantiate own t e c hst x
  by_cases member : i = Engine.is_prop_type.index
  · subst i
    exact Worker.Engine.is_prop_type own t e c hst x
  by_cases member : i = Engine.local.index
  · subst i
    exact Worker.Engine.local own t e c hst x
  by_cases member : i = Engine.make_local.index
  · subst i
    exact Worker.Engine.make_local own t e c hst x
  by_cases member : i = Engine.eval_memo.index
  · subst i
    exact Worker.Engine.eval_memo own t e c hst x
  by_cases member : i = Engine.eval_memo_keyed.index
  · subst i
    exact Worker.Engine.eval_memo_keyed own t e c hst x
  by_cases member : i = Engine.eval_leaf.index
  · subst i
    exact Worker.Engine.eval_leaf own t e c hst x
  by_cases member : i = Engine.checked_head_type.index
  · subst i
    exact Worker.Engine.checked_head_type own t e c hst x
  by_cases member : i = Engine.spine_type.index
  · subst i
    exact Worker.Engine.spine_type own t e c hst x
  by_cases member : i = Engine.checked_type.index
  · subst i
    exact Worker.Engine.checked_type own t e c hst x
  by_cases member : i = Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
  · subst i
    exact Worker.Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index
  · subst i
    exact Worker.Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once own t e c hst x
  by_cases member : i = Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index
  · subst i
    exact Worker.Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once own t e c hst x
  by_cases member : i = Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index
  · subst i
    exact Worker.Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once own t e c hst x
  by_cases member : i = Engine.sort_level.index
  · subst i
    exact Worker.Engine.sort_level own t e c hst x
  by_cases member : i = Engine.value_sort_level.index
  · subst i
    exact Worker.Engine.value_sort_level own t e c hst x
  by_cases member : i = Engine.source_sort_level.index
  · subst i
    exact Worker.Engine.source_sort_level own t e c hst x
  by_cases member : i = Engine.pi_apply.index
  · subst i
    exact Worker.Engine.pi_apply own t e c hst x
  by_cases member : i = Engine.string_list_loop.index
  · subst i
    exact Worker.Engine.string_list_loop own t e c hst x
  by_cases member : i = Engine.nat_from_whnf_loop.index
  · subst i
    exact Worker.Engine.nat_from_whnf_loop own t e c hst x
  by_cases member : i = Engine.apply.index
  · subst i
    exact Worker.Engine.apply own t e c hst x
  by_cases member : i = Engine.constructor_of_family_loop.index
  · subst i
    exact Worker.Engine.constructor_of_family_loop own t e c hst x
  by_cases member : i = Engine.same_family_instance_loop.index
  · subst i
    exact Worker.Engine.same_family_instance_loop own t e c hst x
  by_cases member : i = Engine.proof_only_structure_loop.index
  · subst i
    exact Worker.Engine.proof_only_structure_loop own t e c hst x
  by_cases member : i = Engine.proof_only_structure.index
  · subst i
    exact Worker.Engine.proof_only_structure own t e c hst x
  by_cases member : i = Engine.conv_structure_eta_loop.index
  · subst i
    exact Worker.Engine.conv_structure_eta_loop own t e c hst x
  by_cases member : i = Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index
  · subst i
    exact Worker.Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once own t e c hst x
  by_cases member : i = Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
  · subst i
    exact Worker.Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once own t e c hst x
  by_cases member : i = Engine.fields_are_proofs.index
  · subst i
    exact Worker.Engine.fields_are_proofs own t e c hst x
  by_cases member : i = Engine.conv_eta.index
  · subst i
    exact Worker.Engine.conv_eta own t e c hst x
  by_cases member : i = Engine.body_type.index
  · subst i
    exact Worker.Engine.body_type own t e c hst x
  by_cases member : i = Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index
  · subst i
    exact Worker.Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once own t e c hst x
  by_cases member : i = Engine.conv_spines_loop.index
  · subst i
    exact Worker.Engine.conv_spines_loop own t e c hst x
  by_cases member : i = Engine.structure_eta_loop.index
  · subst i
    exact Worker.Engine.structure_eta_loop own t e c hst x
  by_cases member : i = Engine.major_premise.index
  · subst i
    exact Worker.Engine.major_premise own t e c hst x
  by_cases member : i = Engine.major_premise_loop.index
  · subst i
    exact Worker.Engine.major_premise_loop own t e c hst x
  by_cases member : i = Engine.ty_pi.index
  · subst i
    exact Worker.Engine.ty_pi own t e c hst x
  by_cases member : i = Engine.congruent_body.index
  · subst i
    exact Worker.Engine.congruent_body own t e c hst x
  by_cases member : i = Engine.congruent.index
  · subst i
    exact Worker.Engine.congruent own t e c hst x
  by_cases member : i = Engine.congruent_step_loop.index
  · subst i
    exact Worker.Engine.congruent_step_loop own t e c hst x
  by_cases member : i = Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index
  · subst i
    exact Worker.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once own t e c hst x
  by_cases member : i = Engine.under01Boolcongruent_stepclosure.index
  · subst i
    exact Worker.Engine.under01Boolcongruent_stepclosure own t e c hst x
  by_cases member : i = Engine.observe_whnf.index
  · subst i
    exact Worker.Engine.observe_whnf own t e c hst x
  by_cases member : i = reduction.Engine.scoped_whnf.index
  · subst i
    exact Worker.reduction.Engine.scoped_whnf own t e c hst x
  by_cases member : i = reduction.Engine.scoped_eval.index
  · subst i
    exact Worker.reduction.Engine.scoped_eval own t e c hst x
  by_cases member : i = Engine.whnf_walk_loop0.index
  · subst i
    exact Worker.Engine.whnf_walk_loop0 own t e c hst x
  by_cases member : i = Engine.step.index
  · subst i
    exact Worker.Engine.step own t e c hst x
  by_cases member : i = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index
  · subst i
    exact Worker.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t e c hst x
  by_cases member : i = Engine.eval_app_loop5_loop0.index
  · subst i
    exact Worker.Engine.eval_app_loop5_loop0 own t e c hst x
  by_cases member : i = Engine.eval_app_loop5_loop1.index
  · subst i
    exact Worker.Engine.eval_app_loop5_loop1 own t e c hst x
  by_cases member : i = Engine.eval_app_loop5_loop2.index
  · subst i
    exact Worker.Engine.eval_app_loop5_loop2 own t e c hst x
  by_cases member : i = Engine.eval_app_loop5_loop3.index
  · subst i
    exact Worker.Engine.eval_app_loop5_loop3 own t e c hst x
  by_cases member : i = Engine.definition.index
  · subst i
    exact Worker.Engine.definition own t e c hst x
  by_cases member : i = Engine.unfold.index
  · subst i
    exact Worker.Engine.unfold own t e c hst x
  by_cases member : i = Engine.unfold_body.index
  · subst i
    exact Worker.Engine.unfold_body own t e c hst x
  by_cases member : i = Engine.string_constructor.index
  · subst i
    exact Worker.Engine.string_constructor own t e c hst x
  by_cases member : i = Engine.string_list.index
  · subst i
    exact Worker.Engine.string_list own t e c hst x
  by_cases member : i = Engine.eval_let_loop.index
  · subst i
    exact Worker.Engine.eval_let_loop own t e c hst x
  by_cases member : i = Engine.constructor_of_family.index
  · subst i
    exact Worker.Engine.constructor_of_family own t e c hst x
  by_cases member : i = Engine.same_family_instance.index
  · subst i
    exact Worker.Engine.same_family_instance own t e c hst x
  by_cases member : i = Engine.static_proof.index
  · subst i
    exact Worker.Engine.static_proof own t e c hst x
  by_cases member : i = Engine.signature.index
  · subst i
    exact Worker.Engine.signature own t e c hst x
  by_cases member : i = Engine.declared_signature.index
  · subst i
    exact Worker.Engine.declared_signature own t e c hst x
  by_cases member : i = Engine.proof_irrelevant.index
  · subst i
    exact Worker.Engine.proof_irrelevant own t e c hst x
  by_cases member : i = Engine.telescope_signature.index
  · subst i
    exact Worker.Engine.telescope_signature own t e c hst x
  by_cases member : i = Engine.conv_unit.index
  · subst i
    exact Worker.Engine.conv_unit own t e c hst x
  by_cases member : i = Engine.conv_structure_eta.index
  · subst i
    exact Worker.Engine.conv_structure_eta own t e c hst x
  by_cases member : i = Engine.check_argument.index
  · subst i
    exact Worker.Engine.check_argument own t e c hst x
  by_cases member : i = Engine.conv_spines.index
  · subst i
    exact Worker.Engine.conv_spines own t e c hst x
  by_cases member : i = Engine.probe_spines.index
  · subst i
    exact Worker.Engine.probe_spines own t e c hst x
  by_cases member : i = Engine.probe_spines_loop.index
  · subst i
    exact Worker.Engine.probe_spines_loop own t e c hst x
  by_cases member : i = Engine.eval_app_loop0.index
  · subst i
    exact Worker.Engine.eval_app_loop0 own t e c hst x
  by_cases member : i = Engine.eval_app_loop1.index
  · subst i
    exact Worker.Engine.eval_app_loop1 own t e c hst x
  by_cases member : i = Engine.conv_cold.index
  · subst i
    exact Worker.Engine.conv_cold own t e c hst x
  by_cases member : i = Engine.eval_lam_args_loop0.index
  · subst i
    exact Worker.Engine.eval_lam_args_loop0 own t e c hst x
  by_cases member : i = Engine.infer_compound.index
  · subst i
    exact Worker.Engine.infer_compound own t e c hst x
  by_cases member : i = Engine.infer.index
  · subst i
    exact Worker.Engine.infer own t e c hst x
  by_cases member : i = Engine.eval.index
  · subst i
    exact Worker.Engine.eval own t e c hst x
  by_cases member : i = Engine.eval_let.index
  · subst i
    exact Worker.Engine.eval_let own t e c hst x
  by_cases member : i = Engine.apply_many.index
  · subst i
    exact Worker.Engine.apply_many own t e c hst x
  by_cases member : i = Engine.nat_from_whnf.index
  · subst i
    exact Worker.Engine.nat_from_whnf own t e c hst x
  by_cases member : i = Engine.eval_lam_args.index
  · subst i
    exact Worker.Engine.eval_lam_args own t e c hst x
  by_cases member : i = Engine.increment_operand.index
  · subst i
    exact Worker.Engine.increment_operand own t e c hst x
  by_cases member : i = Engine.ty_value.index
  · subst i
    exact Worker.Engine.ty_value own t e c hst x
  by_cases member : i = Engine.pi_domain.index
  · subst i
    exact Worker.Engine.pi_domain own t e c hst x
  by_cases member : i = Engine.conv_types.index
  · subst i
    exact Worker.Engine.conv_types own t e c hst x
  by_cases member : i = Engine.apply_spine.index
  · subst i
    exact Worker.Engine.apply_spine own t e c hst x
  by_cases member : i = Engine.eval_under_args.index
  · subst i
    exact Worker.Engine.eval_under_args own t e c hst x
  by_cases member : i = Engine.as_nat.index
  · subst i
    exact Worker.Engine.as_nat own t e c hst x
  by_cases member : i = Engine.conv.index
  · subst i
    exact Worker.Engine.conv own t e c hst x
  by_cases member : i = Engine.whnf_walk.index
  · subst i
    exact Worker.Engine.whnf_walk own t e c hst x
  by_cases member : i = Engine.whnf.index
  · subst i
    exact Worker.Engine.whnf own t e c hst x
  by_cases member : i = Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index
  · subst i
    exact Worker.Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once own t e c hst x
  by_cases member : i = reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
  · subst i
    exact Worker.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.eval_app_loop2.index
  · subst i
    exact Worker.Engine.eval_app_loop2 own t e c hst x
  by_cases member : i = Engine.eval_app_loop3.index
  · subst i
    exact Worker.Engine.eval_app_loop3 own t e c hst x
  by_cases member : i = Engine.eval_app_loop4.index
  · subst i
    exact Worker.Engine.eval_app_loop4 own t e c hst x
  by_cases member : i = Engine.conv_pis.index
  · subst i
    exact Worker.Engine.conv_pis own t e c hst x
  by_cases member : i = Engine.conv_lambdas.index
  · subst i
    exact Worker.Engine.conv_lambdas own t e c hst x
  by_cases member : i = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
  · subst i
    exact Worker.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut own t e c hst x
  by_cases member : i = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
  · subst i
    exact Worker.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut own t e c hst x
  sorry

private theorem worker_run (own : Option InputId) (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
    (hst : StaticTransferWF t e)
    (i : Fin 147) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    workerSpec own t e c i x q w rest :=
  Body.mutual_spec (spec := workerSpec own t e c) members
    (worker_member_steps own t e c hst) i x q w rest run

end WorkerSteps

private theorem same_names_key {en en' : nbe.Engine}
    (eq : (en'.env, en'.known, en'.context, en'.params) =
      (en.env, en.known, en.context, en.params)) : NamesKey.of en' = NamesKey.of en :=
  congrArg (fun t : env.Environment × nbe.Known × synthetic.Context × alloc.vec.Vec U32 =>
    NamesKey.mk t.1 t.2.1 t.2.2.1 t.2.2.2) eq

open Leap.Host.Twin.Body.Kernel.nbe
open Layered.Stateful.EvalPollSim.WF

/-- Worker pre-verdict physical run frame for `nbe.Engine.eval en env1 e` (`stateful-layer-plan.md` §4 row 4–5).
A returning run reads the packed node for `e` before polling. The output preserves `en.t`. -/
theorem engine_eval_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.eval.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.eval.index (en, env1, e) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.infer en check1 env1 e` (`stateful-layer-plan.md` §4 row 4–5).
Leaves `en.t` unchanged; makes no
blanket `nbe.V` slot claim. -/
theorem engine_infer_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId}
    {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.infer.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.infer.index (en, check1, env1, e) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.conv_types en x y` (`stateful-layer-plan.md` §4 row 4–5).
Leaves `en.t` unchanged. -/
theorem engine_conv_types_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.conv_types.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.conv_types.index (en, x, y) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.lam_domain en v` on an arbitrary returning legal
run. Leaves `en.t` unchanged. -/
theorem engine_lam_domain_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.lam_domain.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.lam_domain.index (en, v) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.apply en f a` on an arbitrary returning legal run.
Leaves `en.t` unchanged. -/
theorem engine_apply_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {f a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.apply.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.apply.index (en, f, a) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.instantiate en p a` on an arbitrary returning legal
run. Leaves `en.t` unchanged. -/
theorem engine_instantiate_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {p0 a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.instantiate.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.instantiate.index (en, p0, a) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.ty_value en ty` (`stateful-layer-plan.md` §4 row 4–5,
called by `nbe.diagnostic.exception_loop0`).
Splits `.Value` (identity) vs `.Term`, delegating `.Term` directly to
`engine_eval_worker_phys_runP` with no caller expression-bound premise and no change to `TyAt`.
Leaves `en.t` unchanged; makes no blanket `nbe.V` slot claim. -/
theorem engine_ty_value_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {ty : nbe.Ty}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en ty).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en ty).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t ∧
      (∀ v, ty = .Value v → res = .Ok v ∧ en' = en) := by
  cases ty with
  | Value v =>
    rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at hrun
    obtain ⟨calls, _, hstep⟩ := Body.mutual_local_run _ hrun
    change (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Value v)).evalWith calls
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Value v)).entry used =
      .ok ((res, en'), []) at hstep
    unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member at hstep
    dsimp only at hstep
    obtain ⟨heq, _⟩ := MBody.evalWith_lift_ok hstep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective heq)
    exact ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl,
      fun _ hv => ⟨congrArg core.result.Result.Ok (nbe.Ty.Value.inj hv), rfl⟩⟩
  | Term env1 e =>
    rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at hrun
    obtain ⟨calls, hcalls, hstep⟩ := Body.mutual_local_run _ hrun
    change (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).evalWith calls
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).entry used =
      .ok ((res, en'), []) at hstep
    unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member at hstep
    dsimp only at hstep
    have hcall := hcalls Twin.Body.Kernel.nbe.Engine.eval.index (en, env1, e) _ _ _
      (MBody.evalWith_call_ok hstep)
    obtain ⟨hpost, ht⟩ := engine_eval_worker_phys_runP (rows := rows) hwf hp hleg
      (by rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body]; exact hcall)
    exact ⟨hpost, ht, fun _ hv => by cases hv⟩

/-- Worker pre-verdict physical run frame for `nbe.Engine.whnf en v` (`stateful-layer-plan.md` §4 row 4–5,
called by `Checker.reduce` → `weak_head` in `query_loop_simP`).
Leaves `en.t` unchanged; makes no blanket `nbe.V` slot claim. -/
theorem engine_whnf_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.whnf.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.whnf.index (en, v) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

end Layered.Stateful.EvalPollSim
