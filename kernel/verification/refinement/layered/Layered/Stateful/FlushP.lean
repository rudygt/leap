import Layered.Stateful.Flush
import Layered.Stateful.Query
import Layered.Stateful.Marks
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Transfer.Initialization

/-!
# Milestone 4 over pure runs: the flush, its workers and the queries

`stateful-layer-rep.md` §4, `stateful-layer-frame.md` §4 and `stateful-layer-plan.md` §4 row 5. The flush's stages
restated over the generated body's runs. A stage whose body reaches only the cancellation poll, page reads, the borrow,
memory sites and range claims takes its run on a legal cursor (`bodyAt`, `AllReplies (LegalReply …)`). A stage that
reaches the pool, a catch site or a draw takes the connected derivation of the replies it consumes (`SimpleReplies`,
`BodyRun`). All replies are the generated program's (`pureSessionProgram.closures`).

In place of the worker contracts (`FlushWorkerContracts`): a dispatched handle is recorded in the reply state with its
work, and every legal run of that work delivers a checked outcome (`WorkRunsOK`, from `work_run_soundP`); a successful
wait returns the outcome of that run (`ReplyOK.waitOk`), and a successful catch the run of the generated closure
(`ReplyOK.catchOk`). A checked job is checked on a run of the generated `check_job` (`JobCheckedOKP`).

The (A) rows use the lemmas here in place of the source stage lemmas of `Layered.Stateful.Flush` over
`FlushWorkerContracts`; the stages that reach no site (`covered_indices_sound`, `settle_worker_outcome_sound`)
and the functions that reach only page reads and the borrow (through their transfer lemmas) keep their source lemmas.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical Layered.Stateful.HostBridge
open Leap.Statement Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body)

/-- A run of the pure body `b` that consumes the replies `used` and leaves `rest` unread, returning `a`. At a public
entry `rest = []`; a nested run threads the reply state over `used`. -/
def BodyRun {α : Type} (b : Body pureSignature α) (used rest : Cursor pureSignature) (a : α) : Prop :=
  b.eval b.entry (used ++ rest) = Result.ok (a, rest)

/-- A reply derivation over a concatenated cursor splits at the boundary. -/
theorem SimpleReplies.split {c : PureClosures} {o : Option InputId} {σ σ'' : ReplyState}
    {q₁ q₂ : Cursor pureSignature} (h : SimpleReplies c o σ (q₁ ++ q₂) σ'') :
    ∃ σ', SimpleReplies c o σ q₁ σ' ∧ SimpleReplies c o σ' q₂ σ'' := by
  induction q₁ generalizing σ with
  | nil => exact ⟨σ, .nil, h⟩
  | cons r q ih =>
    cases h with
    | cons hr hrest =>
      obtain ⟨σ', h1, h2⟩ := ih hrest
      exact ⟨σ', .cons hr h1, h2⟩

/-- A run of a sequence of bodies splits its consumed replies between the first body and the continuation. -/
theorem BodyRun.bind {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {used rest : Cursor pureSignature} {a : β}
    (h : BodyRun (b.bind g) used rest a) :
    ∃ x u₁ u₂, used = u₁ ++ u₂ ∧ BodyRun b u₁ (u₂ ++ rest) x ∧ BodyRun (g x) u₂ rest a := by
  unfold BodyRun at h
  obtain ⟨x, mid, h1, h2⟩ := body_bind_ok h
  obtain ⟨u₂, hu₂⟩ := body_prefix _ _ h2
  obtain ⟨u₁, hu₁⟩ := body_prefix _ _ h1
  subst hu₂
  have hused : used = u₁ ++ u₂ := by
    have := hu₁
    rw [← List.append_assoc] at this
    exact List.append_cancel_right this
  subst hused
  refine ⟨x, u₁, u₂, rfl, ?_, ?_⟩
  · unfold BodyRun; rw [List.append_assoc] at h1; exact h1
  · unfold BodyRun; exact h2

/-- `body_lift_ok` for a lifted step whose entry frame has been reduced to `()`. -/
theorem body_lift_ok' {α : Type} {v : Result α} {q rest : Cursor pureSignature} {a : α}
    (h : (Body.lift (σ := pureSignature) v).eval () q = Result.ok (a, rest)) : v = Result.ok a ∧ rest = q :=
  Leap.Host.PureRun.body_lift_ok h

/-- A body run that leaves `rest` unread runs the same on the consumed replies alone. -/
theorem BodyRun.bodyAt {α : Type} {b : Body pureSignature α} {used rest : Cursor pureSignature} {a : α}
    (h : BodyRun b used rest a) : bodyAt b used = Result.ok a :=
  Leap.Host.PureRun.bodyAt_truncate h

/-- A run of a lifted step followed by a body: the lifted value feeds the body, which consumes all the replies. -/
theorem BodyRun.lift_bind {α β : Type} {v : Result α} {g : α → Body pureSignature β}
    {used rest : Cursor pureSignature} {a : β}
    (h : BodyRun ((Body.lift v).bind g) used rest a) :
    ∃ x, v = Result.ok x ∧ BodyRun (g x) used rest a :=
  Leap.Host.PureRun.body_bind_lift_ok h

/-- A run of a lifted step consumes no replies. -/
theorem BodyRun.lift {α : Type} {v : Result α} {used rest : Cursor pureSignature} {a : α}
    (h : BodyRun (Body.lift v) used rest a) : v = Result.ok a ∧ used = [] := by
  obtain ⟨hv, hr⟩ := Leap.Host.PureRun.body_lift_ok h
  exact ⟨hv, by simpa using hr⟩

/-- A body run that leaves `rest` unread runs on the consumed replies alone and leaves none. -/
theorem BodyRun.truncate {α : Type} {b : Body pureSignature α} {used rest : Cursor pureSignature} {a : α}
    (h : BodyRun b used rest a) : b.eval b.entry used = Result.ok (a, []) :=
  Leap.Host.PureRun.body_truncate b h

/-- A run of a body followed by a lifted step: the body consumes all the replies, and the lifted step maps its value. -/
theorem BodyRun.bind_lift {α β : Type} {b : Body pureSignature α} {f : α → Result β}
    {used rest : Cursor pureSignature} {a : β}
    (h : BodyRun (b.bind fun x => Body.lift (f x)) used rest a) :
    ∃ x, BodyRun b used rest x ∧ f x = Result.ok a := by
  unfold BodyRun at h ⊢
  obtain ⟨x, mid, h1, h2⟩ := body_bind_ok h
  obtain ⟨hv, hmid⟩ := body_lift_ok h2
  subst hmid
  exact ⟨x, h1, hv⟩

/-! ### Raw arena equality across the batch -/

/-- Two term stores hold the same decoded cells and level values (`TermsCellsEq`) and the same raw values in the six
node arenas (`TermArenasEq`): what a fork (`terms_fork_leased_phys_frame`), a freeze and a rewind to a checkpoint
(`terms_rewind_phys_frame`) keep. -/
def TermsForkEq (t₁ t₂ : term.Terms) : Prop :=
  TermsCellsEq t₁ t₂ ∧ TermArenasEq t₁.scope t₂.scope

/-- `BatchActive` with the leased input's node arenas raw-equal to the pre-dispatch input's, as the freeze in
`dispatch_batch` leaves them; settlement needs it for the two-way `ArenasExtend`. -/
def BatchActiveP (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (batch : parse.Batch) (s : parse.Input) (nTermLeases : Nat) : Prop :=
  BatchActive s₀ k g ctr batch s nTermLeases ∧ TermArenasEq s.t.scope s₀.t.scope

/-! ### Checked jobs and worker outcomes over pure runs -/

/-- `JobCheckedOK` with the job checked on a run of the generated `check_job` on a legal cursor. -/
def JobCheckedOKP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (job : parse.Job) : Prop :=
  ∃ (t t' : term.Terms) (st st' : nbe.Store) (q : Cursor pureSignature),
    TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsForkEq t s₀.t ∧
    StorePhysOK st t.scope ev.names ∧ StorePoolEntryOK s₀ rows st ∧
    AllReplies (LegalReply pureSessionProgram.closures o) q ∧
    bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', .Ok ())

/-- `CoveredJobsChecked` over `JobCheckedOKP`. -/
def CoveredJobsCheckedP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (jobs : List parse.Job)
    (order : List Usize) (covered : List (Usize × Usize)) : Prop :=
  ∀ seg ∈ covered, ∀ (pos : Nat), seg.1.val ≤ pos → pos < seg.2.val →
    ∃ (origIdx : Usize) (job : parse.Job),
      order[pos]? = some origIdx ∧
      jobs[origIdx.val]? = some job ∧
      JobCheckedOKP o s₀ rows ev job

/-- `WorkerOutcomeOK` over `CoveredJobsCheckedP`. -/
def WorkerOutcomeOKP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl) (batch : parse.Batch)
    (outcome : WorkerOutcome) : Prop :=
  let (r, st, _, _, cov) := outcome
  StorePhysOK st s₀.t.scope batch.env.names ∧
  StorePoolEntryOK s₀ rows st ∧
  CoveredJobsCheckedP o s₀ rows batch.env batch.jobs.val batch.order.val cov.val ∧
  ∀ idx err, r = .Err (idx, err) → ErrorPhysOK err batch.env.names

/-- Every run of the generated `Work.run` closure on `work`, on replies that obey the simple host's rules from a state
without handles (as a successful wait carries it), delivers a checked outcome. -/
def WorkRunsOK (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl) (batch : parse.Batch)
    (work : parse.Work) : Prop :=
  ∀ (σw σw' : ReplyState) (qw : Cursor pureSignature) (outcome : WorkOutcome) (b : Bool),
    σw.handles = [] → SimpleReplies pureSessionProgram.closures o σw qw σw' →
    pureSessionProgram.closures.workRun work qw = .ok ((outcome, b), []) →
    WorkerOutcomeOKP o s₀ rows batch outcome

/-- The work `dispatch_batch` hands to a worker for `batch`: the batch's jobs, order and environment snapshot, a term
fork of `s₀`'s terms and a pooled store, with the premises of the worker's run. -/
def WorkReady (s₀ : parse.Input) (g : RepGhost) (batch : parse.Batch) (work : parse.Work) : Prop :=
  work.jobs = batch.jobs ∧ work.order = batch.order ∧ work.env = batch.env ∧
  (∀ j ∈ work.jobs.val, j ∈ s₀.jobs.val) ∧
  TermsPhysOK work.terms ∧ TermNamesIn work.terms work.env.names ∧ TermsForkEq work.terms s₀.t ∧
  EnvRows work.env g.rows ∧ EnvNamesIn g.rows (arenaLen work.env.names) ∧
  FlushNameKeysOK work.env ∧ EnvSnapshotOf work.env s₀.env ∧
  StorePhysOK work.store work.terms.scope work.env.names ∧ StorePoolEntryOK s₀ g.rows work.store ∧
  ∀ j ∈ work.jobs.val, ContextNamesIn j.context work.env.names ∧
    DeclNamesIn (arenaLen work.env.names) j.decl ∧
    j.decl.ty.val < termLen work.terms.scope ∧
    ∀ v, j.value = some v → v.val < termLen work.terms.scope

/-! ### Job checking on a legal cursor -/

/-- frame §4, plan §4 row 5: `check_typed_sound` for the checker's body run on a legal cursor. -/
theorem check_typed_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {en en' : nbe.Engine}
    {G : Ghost}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (ht : TermsPhysOK en.t)
    (htn : TermNamesIn en.t en.env.names)
    (henT : TermsPrefix s.t en.t)
    (henE : EnvRows en.env g.rows ∧ EnvSnapshotOf en.env s.env ∧ FlushNameKeysOK en.env)
    (henCtx : en.context = job.context)
    (henKnown : en.known = job.context.known ∧ KnownOK en.env en.context en.known)
    (henEnvOK : EnvOK en.t en.env en.context g.rows)
    (henInv : Inv (staticWorld en.t en.env en.context en.known) G
      { depth := 0
        context := en.s.context.val
        params := job.decl.params.val
        scope := en.scope.val
        unsafe_ := job.decl.unsafe_
        partial_ := job.decl.«partial»
        locals := fun _ => none } en)
    (hlocEmpty : en.locals.val = [])
    (hhold : HolderOK en.t en.env en.s.verdict_known en.s.native)
    (hwanted : nbe.Engine.impl.wanted en' = .ok none)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.check.check_typed en job.decl job.value job.theorem) q = .ok (.Ok (), en')) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry
/-- frame §4, plan §4 row 5: `check_declaration_sound` for the body run on a legal cursor. -/
theorem check_declaration_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsForkEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hgen : st.generation = none ∨ st.generation = some job.context.generation)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.check.check_declaration t ev job.context st job.decl job.value job.theorem job.limits) q = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry
/-- rep §4, plan §4 row 5: `check_job_sound` for the job check's body run on a legal cursor. -/
theorem check_job_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsForkEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry
/-- frame §4, plan §4 row 5: `check_job_phys_frame` for the body run on a legal cursor. -/
theorem check_job_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl ∧ job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', r)) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' t'.scope ev.names ∧ CheckedStoreOK t' ev job.context st' ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry
/-- frame §4, plan §4 row 5: `check_one_phys_frame` for the body run on a legal cursor; a checked job is checked on such a run (`JobCheckedOKP`). -/
theorem check_one_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {job : parse.Job}
    {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl ∧ job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_one t ev st job base budget) q = .ok ((t', st', r), budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    (r = .Ok () → TermsForkEq t' t ∧ term.Terms.checkpoint t' = .ok base ∧
      JobCheckedOKP o s₀ g.rows ev job) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry
/-- frame §4, plan §4 row 5: `check_positions_phys_sound` for the body run on a legal cursor. -/
theorem check_positions_phys_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {jobs : Slice parse.Job}
    {order : Slice Usize}
    {seg : Usize × Usize}
    {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobs : ∀ j ∈ jobs.val, ContextNamesIn j.context ev.names ∧
      DeclNamesIn (arenaLen ev.names) j.decl ∧
      j.decl.ty.val < termLen t.scope ∧
      ∀ v, j.value = some v → v.val < termLen t.scope)
    (hcov : CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val covered.val)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_positions t ev st jobs order seg covered base budget) q = .ok ((t', st', r), covered', budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val covered'.val ∧
    (r = .Ok () → TermsForkEq t' t ∧ term.Terms.checkpoint t' = .ok base) ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names) := by
  sorry
/-- rep §4, plan §4 row 5: `check_job_sound_of_checkedOK` for a job checked on a pure run. -/
theorem check_job_sound_of_checkedOKP {o : Option InputId} {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ev : env.Environment} {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hchk : JobCheckedOKP o s g.rows ev job) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  obtain ⟨t, t', st, st', q, ht, hn, hteq, hst, hpool, hq, hrun⟩ := hchk
  exact check_job_soundP hrep hinv hj hidx he ⟨ht, hn, hteq⟩ hsnapE ⟨hpool, hst⟩ hq hrun

/-! ### The workers -/

/-- frame §4, plan §4 row 5: `worker_run_phys_sound` for the generated `catch_worker` closure of the cursor worker (`catchRun .workerCursor`), run on a legal cursor. A caught worker run is this run (`catchOk`). -/
theorem worker_catch_cursor_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {state : parse.WorkerState parse.Cursor}
    {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hrows : EnvRows state.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env)
    (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : pureSessionProgram.closures.catchRun .workerCursor (state, prog, ()) q =
      .ok (((r, st', covered), prog'), [])) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) := by
  sorry

/-- frame §4, plan §4 row 5: `worker_run_phys_sound` for the generated `catch_worker` closure of the shared worker (`catchRun .workerShared`), run on a legal cursor. A caught worker run is this run (`catchOk`). -/
theorem worker_catch_shared_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {state : parse.WorkerState parse.Shared}
    {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hrows : EnvRows state.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env)
    (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : pureSessionProgram.closures.catchRun .workerShared (state, prog, ()) q =
      .ok (((r, st', covered), prog'), [])) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) := by
  sorry

/-- rep §4, frame §4, plan §4 row 5: the work `dispatch_batch` hands out runs to a checked outcome on every legal run
(the generated `Work.run` enters `worker_entry`, whose caught run is the worker closure's, `worker_catch_*_soundP`). -/
theorem work_run_soundP {o : Option InputId} {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch} {work : parse.Work}
    (hrep : Rep s₀ k g ctr) (hready : WorkReady s₀ g batch work) :
    WorkRunsOK o s₀ g.rows batch work := by
  sorry

/-! ### Dispatch, settlement and recheck -/

/-- frame §4: a run of a generated catch closure (the two workers' and `recheck_run`'s) records and consumes no
handle: those closures reach no dispatch or wait. A settlement step uses it across a `catchOk` reply. -/
theorem catchRun_handles {o : Option InputId} {k : CatchKind} {a : k.Arg} {q : Cursor pureSignature}
    {σ σ' : ReplyState} {res : k.OkVal} {out' : parse.Progress}
    (hq : SimpleReplies pureSessionProgram.closures o σ q σ')
    (hrun : pureSessionProgram.closures.catchRun k a q = .ok ((res, out'), [])) :
    σ'.handles = σ.handles := by
  sorry

/-- frame §4, plan §4 row 5: `recheck_run_phys_frame` for the body run on a legal cursor. -/
theorem recheck_run_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {state : parse.RecheckState}
    {prog prog' : parse.Progress}
    {oerr : Option (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.batch.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.batch.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hrows : EnvRows state.batch.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.batch.env.names))
    (hkeys : FlushNameKeysOK state.batch.env)
    (hsnap : EnvSnapshotOf state.batch.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.batch.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.batch.jobs.val, ContextNamesIn j.context state.batch.env.names ∧
      DeclNamesIn (arenaLen state.batch.env.names) j.decl ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.recheck_run state prog) q = .ok ((oerr, st'), prog')) :
    StorePhysOK st' s₀.t.scope state.batch.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    (∀ idx err, oerr = some (idx, err) → ErrorPhysOK err state.batch.env.names) := by
  sorry
/-- frame §4, plan §4 row 5: `recheck_phys_frame` for the body run on replies that obey the simple host's rules; a caught run is the generated `recheck_run` closure's run (`catchOk`). -/
theorem recheck_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {batch : parse.Batch}
    {seen : Slice Bool}
    {before : Usize}
    {oerr : Option (error_ast.Error error.Diagnostic)}
    (hact : BatchActiveP s₀ k g ctr batch s 0)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.recheck s batch seen before) used rest (oerr, s')) :
    BatchActiveP s₀ k g ctr batch s' 0 ∧
    (∀ err, oerr = some err → ErrorPhysOK err batch.env.names) := by
  sorry
/-- rep §4, frame §4, plan §4 row 5: `dispatch_batch_phys_frame` for the body run on replies that obey the simple host's rules. Each dispatched handle is recorded in the final reply state, and every work recorded with it delivers a checked outcome on every legal run (`WorkRunsOK`); this replaces the worker contracts. -/
theorem dispatch_batch_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {storeBudget : Usize × Usize}
    {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_batch { s₀ with transaction_failed := true } storeBudget useNsLex) used rest (r, s')) :
    ArenasExtend s₀ s' ∧ ArenasExtend s' s₀ ∧
    s'.transaction_failed = true ∧
    (∀ dispatched batch, r = .Ok (dispatched, batch) →
      BatchActiveP s₀ k g ctr batch s' dispatched.val.length ∧
      ∀ d ∈ dispatched.val, (∃ work, (d.handle, work) ∈ σ'.handles) ∧
        ∀ work, (d.handle, work) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch work) ∧
    (∀ err, r = .Err err →
      IndFailCore s₀ k g ctr { s' with transaction_failed := false }) := by
  sorry
/-- frame §4, plan §4 row 5: `join_abandoned_frame` for the body run on replies that obey the simple host's rules; every work recorded with a handle it waits on delivers a checked outcome (`hreg`). -/
theorem join_abandoned_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {batch : parse.Batch}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned s dispatched) used rest s') :
    BatchActiveP s₀ k g ctr batch s' 0 := by
  sorry
/-- rep §4, frame §4, plan §4 row 5: `settle_batch_loop_phys_and_coverage` for the body run on replies that obey the simple host's rules; a successful wait returns the outcome of the recorded work's run (`waitOk`). -/
theorem settle_batch_loop_phys_and_coverageP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {iter : alloc.vec.into_iter.IntoIter parse.Dispatched}
    {batch : parse.Batch}
    {seen seen' : alloc.vec.Vec Bool}
    {covCount covCount' : Usize}
    {covOk covOk' : Bool}
    {earliest earliest' panic1 panic1' : Option (Usize × error_ast.Error error.Diagnostic)}
    (hact : BatchActiveP s₀ k g ctr batch s iter.val.length)
    (hseenLen : seen.val.length = batch.jobs.val.length)
    (hseen : ∀ (j : Nat) (job : parse.Job),
      seen.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job)
    (hfailErr : (∀ idx err, earliest = some (idx, err) → ErrorPhysOK err batch.env.names) ∧
      (∀ idx err, panic1 = some (idx, err) → ErrorPhysOK err batch.env.names))
    (hreg : ∀ d ∈ iter.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop iter s batch seen covCount covOk earliest panic1) used rest (s', seen', covCount', covOk', earliest', panic1')) :
    BatchActiveP s₀ k g ctr batch s' 0 ∧
    seen'.val.length = batch.jobs.val.length ∧
    (∀ (j : Nat) (job : parse.Job),
      seen'.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job) ∧
    (∀ idx err, earliest' = some (idx, err) → ErrorPhysOK err batch.env.names) ∧
    (∀ idx err, panic1' = some (idx, err) → ErrorPhysOK err batch.env.names) := by
  sorry
/-- frame §4, plan §4 row 5: `settle_batch_phys_frame` for the body run on replies that obey the simple host's rules. -/
theorem settle_batch_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (r, s')) :
    ArenasExtend s₀ s' ∧
    s'.transaction_failed = true ∧
    IndFailCore s₀ k g ctr { s' with transaction_failed := false } := by
  sorry
/-- rep §4, plan §4 row 5: `settle_batch_coverage_ok` for the body run on replies that obey the simple host's rules. -/
theorem settle_batch_coverage_okP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch}
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (.Ok (), s')) :
    ∀ (j : Nat) (job : parse.Job), batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job := by
  sorry
/-- rep §4, plan §4 row 5: `settle_batch_sound` for the body run on replies that obey the simple host's rules. -/
theorem settle_batch_soundP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch}
    (hinv : Model.Inv k)
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (.Ok (), s')) :
    k.FlushOK ∧ ArenasExtend s₀ s' ∧ ArenasExtend s' s₀ ∧
    s'.jobs.val = [] ∧
    Rep { s' with transaction_failed := false } k.flushed g ctr := by
  sorry
/-! ### The flush -/

/-- rep §4, frame §4, plan §4 row 5: `check_queued_with_order_sim` for the body run on replies that obey the simple host's rules from a state without handles. -/
theorem check_queued_with_order_simP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {store_budget : Usize × Usize}
    {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.check_queued_with_order s store_budget use_ns_lex) used rest (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () → k.FlushOK ∧ ArenasExtend s' s ∧ Rep s' k.flushed g ctr ∧ s'.jobs.val = []) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry
/-- rep §4, plan §4 row 5: `flush_with_order_sim` for the body run on replies that obey the simple host's rules from a state without handles. -/
theorem flush_with_order_simP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order s use_ns_lex) used rest (r, s')) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ g'.marks = g.marks ∧ RepFailed s' k' g' ctr) := by
  sorry

/-! ### Checkpoint and rollback -/

/-- rep §2, plan §4 row 5: `rep_checkpoint_ok` for the body run of `checkpoint_after_flush` on a legal cursor (it reaches capacity sites, so it has no source equation). -/
theorem rep_checkpoint_okP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {owner : Option U64}
    {cp : parse.transaction.Checkpoint}
    {tid : TokenId}
    (hrep : Rep s k g ctr)
    (hquiesc : s.jobs.val = [])
    (hown : ctr < cp.owner.val)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q = .ok (.Ok cp, s')) :
    ∃ (e0 : env.Environment),
      let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
      let k' : Model.K := { k with marks := k.entries.length :: k.marks }
      let g' : RepGhost := { g with marks := m :: g.marks }
      owner = some cp.owner ∧ Rep s' k' g' cp.owner.val ∧ ArenasExtend s s' ∧ ArenasExtend s' s := by
  sorry

/-- rep §2, plan §4 row 5: a refused `checkpoint_after_flush` on a represented, quiescent input, run on a legal cursor.
The identities may be exhausted (an early refusal) or `env.begin_transaction` may refuse after `t.freeze`; either way
the input stays represented with the same model state and ghost. -/
theorem rep_checkpoint_after_flush_errP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {owner : Option U64} {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr)
    (hquiesc : s.jobs.val = [])
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q =
      .ok (.Err err, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' := by
  sorry

/-- rep §2, plan §4 row 5: `rep_rollback_owned` for the rollback body run on a legal cursor (it reaches capacity sites). -/
theorem rep_rollback_ownedP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {m : SavedMark}
    {rest : List SavedMark}
    {rows : U32 → Option env.Decl}
    {ctr : Nat}
    {cut : Nat}
    {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hc : RepCachesFailed s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp) q = .ok (.Ok (), s')) :
    Rep s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, rest⟩ ctr ∧
    ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  sorry

/-- rep §2, plan §4 row 5: `rep_rollback_wrong_owner` for the rollback body run on a legal cursor. -/
theorem rep_rollback_wrong_ownerP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {err : error_ast.Error error.Diagnostic}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback s cp) q = .ok (.Err err, s')) :
    s' = s := by
  sorry

section ReleaseMemory

open Leap.Host.Occurrence (MBody)

private theorem release_values_src {o : Option InputId} {q rest : Cursor pureSignature}
    {st out : nbe.Store}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : (Twin.Body.Kernel.nbe.Store.release_values st).eval
      (Twin.Body.Kernel.nbe.Store.release_values st).entry q = .ok (out, rest)) :
    nbe.Store.release_values st = .ok out := by
  unfold Twin.Body.Kernel.nbe.Store.release_values at hrun
  obtain ⟨⟨native, _⟩, hn, afterNative⟩ := body_bind_lift_ok hrun
  obtain ⟨⟨signatures, _⟩, hs, afterSigs⟩ := body_bind_lift_ok afterNative
  obtain ⟨clean, mid, cleanRun, tailRun⟩ := body_bind_ok afterSigs
  unfold Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default at cleanRun
  obtain ⟨freshU, mid', universeRun, afterUniverses⟩ := body_bind_ok cleanRun
  have universeSource := Leap.Host.Transfer.universes_default_src hq universeRun
  obtain ⟨cleanTail, _⟩ := Leap.Host.PureRun.body_lift_ok afterUniverses
  obtain ⟨endEq, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
  have cleanSource : nbe.Store.Insts.CoreDefaultDefault.default = .ok clean := by
    unfold nbe.Store.Insts.CoreDefaultDefault.default
    rwa [universeSource, bind_ok]
  unfold nbe.Store.release_values
  simp only [hn, hs, cleanSource, bind_ok]
  exact endEq

private theorem release_loop_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s out : parse.Input} {i : Usize}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : (Twin.Body.Kernel.parse.Input.release_checking_memory_loop s i).eval
      (Twin.Body.Kernel.parse.Input.release_checking_memory_loop s i).entry q = .ok (out, rest)) :
    parse.Input.release_checking_memory_loop s i = .ok out := by
  unfold Twin.Body.Kernel.parse.Input.release_checking_memory_loop at hrun
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : parse.Input × Usize) qc result _ =>
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
        parse.Input.release_checking_memory_loop args.1 args.2 = .ok result)
    _ ?_ () (s, i) q out rest hrun hq
  intro _ args calls ih start result tail run legal
  obtain ⟨inp, j⟩ := args
  dsimp only at run ⊢
  rw [parse.Input.release_checking_memory_loop]
  dsimp only
  by_cases inside : j < inp.stores.len
  · replace run := (evalWith_dite_pos inside).symm.trans run
    obtain ⟨⟨st, back⟩, hget, afterGet⟩ := bind_lift_ok run
    obtain ⟨released, mid, releaseRun, afterRelease⟩ := bind_body_ok afterGet
    have hr := release_values_src legal releaseRun
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨front, rfl⟩ := body_prefix _ _ releaseRun
      exact allReplies_suffix legal
    obtain ⟨next, hnext, afterStep⟩ := bind_lift_ok afterRelease
    have htail := ih _ _ _ _ _ (MBody.evalWith_call_ok afterStep) legalMid
    simp only [inside, ↓reduceIte, hget, bind_ok]
    change (do
      let fresh ← nbe.Store.release_values st
      let index ← lift (j.wrapping_add 1#usize)
      parse.Input.release_checking_memory_loop { inp with stores := back fresh } index) = .ok result
    simp only [hr, bind_tc_ok, hnext]
    exact htail
  · replace run := (evalWith_dite_neg inside).symm.trans run
    obtain ⟨outEq, _⟩ := MBody.evalWith_lift_ok run
    simpa only [inside, ↓reduceIte] using outEq

private noncomputable abbrev evalReleaseBody {α : Type} (b : Body pureSignature α) := b.eval b.entry

private theorem legalArcMut {o : Option InputId} {k : PureArcKind} {a : alloc.sync.Arc k.Val}
    {r : Option k.Val × (Option k.Val → alloc.sync.Arc k.Val)} {q rest : Cursor pureSignature}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Body.read (σ := pureSignature) (PureSite.arcGetMut k) a) q = .ok (r, rest)) :
    Leap.Host.Transfer.ArcReplyOK a r := by
  obtain ⟨ticket, cursor⟩ := Leap.Host.PureRun.body_read_ok h
  obtain ⟨_, _, allowed⟩ := hq _ (cursor.symm ▸ List.mem_cons_self ..)
  cases allowed with
  | arcGetMut hSome hNone => exact ⟨hSome, hNone⟩

private abbrev PagesMutResult (E C : Type) :=
  Option (storage.page_cache.Pages E) × (Option (storage.page_cache.Pages E) → C)


private theorem unpackedArcPagesMut {o : Option InputId} {k : PureArcKind}
    {E : Type} {a : alloc.sync.Arc k.Val} {q rest : Cursor pureSignature}
    {result : PagesMutResult E (alloc.sync.Arc k.Val)}
    {tail : (Option k.Val × (Option k.Val → alloc.sync.Arc k.Val)) →
      Body pureSignature (PagesMutResult E (alloc.sync.Arc k.Val))}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hnone : ∀ back, tail (none, back) = Body.lift (.ok (none, fun _ => back none)))
    (hsome : ∀ {back mid finish outcome}, evalReleaseBody (tail (some a, back)) mid =
      .ok (outcome, finish) → outcome.1 = none ∧ outcome.2 none = back (some a))
    (h : evalReleaseBody ((Body.read (σ := pureSignature) (PureSite.arcGetMut k) a).bind tail) q =
      .ok (result, rest)) :
    result.1 = none ∧ result.2 none = a := by
  obtain ⟨⟨value, back⟩, mid, readRun, tailRun⟩ := body_bind_ok h
  have allowed := legalArcMut hq readRun
  cases value with
  | none =>
    rw [hnone] at tailRun
    obtain ⟨ret, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
    cases Result.ok_injective ret
    exact ⟨rfl, allowed.2 rfl⟩
  | some current =>
    obtain ⟨he, hw⟩ := allowed.1 current rfl
    subst current
    obtain ⟨hp, hb⟩ := hsome tailRun
    exact ⟨hp, hb.trans (hw a)⟩

private theorem unpackedLiftPagesMut {E A : Type} {cache : A} {q rest : Cursor pureSignature}
    {r : PagesMutResult E A}
    (h : evalReleaseBody (Body.lift (.ok (none, fun _ => cache))) q = .ok (r, rest)) :
    r.1 = none ∧ r.2 none = cache := by
  obtain ⟨hr, _⟩ := Leap.Host.PureRun.body_lift_ok h
  cases Result.ok_injective hr
  exact ⟨rfl, rfl⟩

private theorem unpackedCachePagesMut {E A C : Type} {q rest : Cursor pureSignature}
    {result : PagesMutResult E C} {cache : A} {wrap : A → C}
    {pagesMut : Body pureSignature (PagesMutResult E A)}
    (hunpacked : ∀ {outcome tail}, evalReleaseBody pagesMut q = .ok (outcome, tail) →
      outcome.1 = none ∧ outcome.2 none = cache)
    (h : evalReleaseBody (pagesMut.bind fun p => Body.lift
      (let (pages, put) := p
       Result.ok (pages, fun next => wrap (put next)))) q = .ok (result, rest)) :
    result.1 = none ∧ result.2 none = wrap cache := by
  obtain ⟨⟨pages, put⟩, mid, hfirst, htail⟩ := body_bind_ok h
  obtain ⟨hp, hw⟩ := hunpacked hfirst
  obtain ⟨ret, _⟩ := Leap.Host.PureRun.body_lift_ok htail
  cases Result.ok_injective ret
  exact ⟨hp, congrArg wrap hw⟩

private theorem unpackedVisit {E C : Type} {q rest : Cursor pureSignature} {out : parse.pages.Budget × C}
    {cache : C} {budget : parse.pages.Budget}
    {pagesMut : Body pureSignature (PagesMutResult E C)}
    {pagesOf : C → Body pureSignature (Option (storage.page_cache.Pages E))}
    {withPage : PagesMutResult E C → storage.page_cache.Pages E → Body pureSignature (Sum C (parse.pages.Budget × C))}
    {withBytes : C → storage.page_cache.Pages E → Body pureSignature (parse.pages.Budget × C)}
    (hunpacked : ∀ {p tail}, evalReleaseBody pagesMut q = .ok (p, tail) → p.1 = none ∧ p.2 none = cache)
    (hpages : pagesOf cache = Body.lift (.ok none))
    (h : evalReleaseBody (pagesMut.bind fun p =>
      (Option.casesOn (motive := fun _ => Body pureSignature (Sum C (parse.pages.Budget × C)))
        p.1 (Body.lift (.ok (.inl (p.2 none)))) (withPage p)).bind fun v =>
        Sum.casesOn v (fun c =>
          if _ : core.option.Option.is_none budget.keep = true then
            (pagesOf c).bind fun options =>
              Option.casesOn options (Body.lift (.ok (budget, c))) (withBytes c)
          else Body.lift (.ok (budget, c)))
          (fun res => Body.lift (.ok res))) q = .ok (out, rest)) :
    out = (budget, cache) := by
  obtain ⟨⟨pages, put⟩, mid, hfirst, tailRun⟩ := body_bind_ok h
  obtain ⟨hp, hw⟩ := hunpacked hfirst
  change put none = cache at hw
  change pages = none at hp
  subst pages
  dsimp only at tailRun
  obtain ⟨choice, hc, afterChoice⟩ := body_bind_lift_ok tailRun
  cases Result.ok_injective hc
  dsimp only at afterChoice
  by_cases hk : core.option.Option.is_none budget.keep = true
  · replace afterChoice := (body_dite_pos hk).symm.trans afterChoice
    rw [hw, hpages] at afterChoice
    obtain ⟨maybe, hv, afterView⟩ := body_bind_lift_ok afterChoice
    cases Result.ok_injective hv
    obtain ⟨he, _⟩ := Leap.Host.PureRun.body_lift_ok afterView
    simpa only [hw] using (Result.ok_injective he).symm
  · replace afterChoice := (body_dite_neg hk).symm.trans afterChoice
    obtain ⟨he, _⟩ := Leap.Host.PureRun.body_lift_ok afterChoice
    simpa only [hw] using (Result.ok_injective he).symm



open Twin.Body.Kernel.parse.pages.Budget.visit
open Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut
open Twin.Body.Kernel.verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut
open Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut
open Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut

private theorem releaseCursorSuffix {o : Option InputId} {q rest : Cursor pureSignature}
    {α : Type} {b : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalReleaseBody b q = .ok (out, rest)) :
    AllReplies (LegalReply pureSessionProgram.closures o) rest := by
  obtain ⟨front, rfl⟩ := body_prefix _ _ run
  exact allReplies_suffix legal

local macro "unpacked_arena_visit " visit:ident wrapper:ident arc:ident
    " at " run:ident " with " cache:term ", " legal:term ", " flat:term : tactic =>
  `(tactic|
    (unfold $visit at $run:ident
     refine unpackedVisit ?_ ?_ $run
     · intro p tail hmut
       unfold $wrapper at hmut
       refine unpackedCachePagesMut (wrap := fun base => { $cache with base := base }) ?_ hmut
       intro result remain harc
       unfold $arc at harc
       refine unpackedArcPagesMut $legal (fun _ => rfl) ?_ harc
       intro back mid finish outcome hr
       obtain ⟨ret, _⟩ := Leap.Host.PureRun.body_lift_ok hr
       change (do
         let (pages, put) ← storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut ($cache).base
         Result.ok (pages, fun next => back (some (put next)))) = Result.ok outcome at ret
       unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut at ret
       rw [($flat), bind_ok] at ret
       cases Result.ok_injective ret
       exact ⟨rfl, rfl⟩
     · simp only [verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages,
         alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages, storage.Base.Insts.Leap_kernelStoragePageCache.pages,
         alloc.sync.Arc.deref, lift, bind_ok, ($flat), core.option.Option.as_ref]))

local macro "unpacked_arc_map " arc:ident mapBody:ident " at " run:ident
    " with " legal:term ", " flat:term : tactic =>
  `(tactic|
    (unfold $arc at $run:ident
     refine unpackedArcPagesMut $legal (fun _ => rfl) ?_ $run
     intro back mid finish outcome hr
     dsimp only at hr
     refine unpackedCachePagesMut (wrap := fun x => back (some x)) ?_ hr
     intro result remain hmap
     unfold $mapBody at hmap
     rw [($flat)] at hmap
     exact unpackedLiftPagesMut hmap))

private theorem unpackedVisitLevelInterner {o : Option InputId} {q rest : Cursor pureSignature}
    {cache : verified_interner.Interner level_ast.Univ U32} {budget : parse.pages.Budget} {out}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q) (hf : cache.base.flat = none)
    (h : evalReleaseBody (i2808477289.LeapRefinement.Host.Twin.Bodies.L001_4
      budget cache) q = .ok (out, rest)) : out = (budget, cache) := by
  unfold i2808477289.LeapRefinement.Host.Twin.Bodies.L001_4 at h
  refine unpackedVisit ?_ ?_ h
  · intro p tail hmut
    unfold i3170974163.LeapRefinement.Host.Twin.Bodies.L001_4 at hmut
    refine unpackedCachePagesMut (wrap := fun base => { cache with base := base }) ?_ hmut
    intro result remain harc
    unpacked_arc_map i1516972294.LeapRefinement.Host.Twin.Bodies.L001_4
      i3513541095.LeapRefinement.Host.Twin.Bodies.L001_4 at harc with hq, hf
  · simp only [
      Twin.Body.Kernel.verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages.i3267826927.LeapRefinement.Host.Twin.Bodies.L001_4,
      alloc.sync.Arc.deref, lift, bind_ok, storage.Map.Insts.Leap_kernelStoragePageCachePair.pages,
      hf, core.option.Option.as_ref]

private theorem unpackedScopeTrimPass {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {budget : parse.pages.Budget} {out} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.scope_backend.Storage.trim_pass s.t.scope budget)
      q = .ok (out, rest)) : out = (s.t.scope, budget) := by
  obtain ⟨hp, he, ha, hw, hn, hs, hb, _⟩ := hu
  unfold Twin.Body.Kernel.scope_backend.Storage.trim_pass at h
  obtain ⟨a, q₁, run, h⟩ := body_bind_ok h
  have legal₁ := releaseCursorSuffix hq run
  have eq : a = (budget, s.t.scope.packed) := by
    unpacked_arena_visit i4227463359.LeapRefinement.Host.Twin.Bodies.L000_10
      i3134639538.LeapRefinement.Host.Twin.Bodies.L000_10
      i4120713175.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.packed, hq, hp
  subst a
  obtain ⟨a, q₂, run, h⟩ := body_bind_ok h
  have legal₂ := releaseCursorSuffix legal₁ run
  have eq : a = (budget, s.t.scope.extra) := by
    unpacked_arena_visit i2163598328.LeapRefinement.Host.Twin.Bodies.L000_10
      i734584529.LeapRefinement.Host.Twin.Bodies.L000_10
      i1458559391.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.extra, legal₁, he
  subst a
  obtain ⟨a, q₃, run, h⟩ := body_bind_ok h
  have legal₃ := releaseCursorSuffix legal₂ run
  have eq : a = (budget, s.t.scope.level_args) := by
    unpacked_arena_visit i1273455923.LeapRefinement.Host.Twin.Bodies.L000_10
      i1585774436.LeapRefinement.Host.Twin.Bodies.L000_10
      i1685856456.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.level_args, legal₂, ha
  subst a
  obtain ⟨a, q₄, run, h⟩ := body_bind_ok h
  have legal₄ := releaseCursorSuffix legal₃ run
  have eq : a = (budget, s.t.scope.wide_masks) := by
    unpacked_arena_visit i3390629112.LeapRefinement.Host.Twin.Bodies.L000_10
      i4002152244.LeapRefinement.Host.Twin.Bodies.L000_10
      i1788638063.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.wide_masks, legal₃, hw
  subst a
  obtain ⟨a, q₅, run, h⟩ := body_bind_ok h
  have legal₅ := releaseCursorSuffix legal₄ run
  have eq : a = (budget, s.t.scope.nats) := by
    unpacked_arena_visit i2867786309.LeapRefinement.Host.Twin.Bodies.L000_10
      i3656721854.LeapRefinement.Host.Twin.Bodies.L000_10
      i1688405007.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.nats, legal₄, hn
  subst a
  obtain ⟨a, q₆, run, h⟩ := body_bind_ok h
  have legal₆ := releaseCursorSuffix legal₅ run
  have eq : a = (budget, s.t.scope.strs) := by
    unpacked_arena_visit i4170767556.LeapRefinement.Host.Twin.Bodies.L000_10
      i3759648656.LeapRefinement.Host.Twin.Bodies.L000_10
      i2189042690.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.strs, legal₅, hs
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have eq : a = (budget, s.t.scope.free_bounds) := by
    unpacked_arena_visit i2163598328.LeapRefinement.Host.Twin.Bodies.L000_10
      i734584529.LeapRefinement.Host.Twin.Bodies.L000_10
      i1458559391.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.free_bounds, legal₆, hb
  subst a
  exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

private theorem unpackedEnvTrimPass {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {budget : parse.pages.Budget} {out} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.env.Environment.trim_pass s.env budget) q = .ok (out, rest)) :
    out = (s.env, budget) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hn, hk, hm, hi, hd⟩ := hu
  unfold Twin.Body.Kernel.env.Environment.trim_pass at h
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₁ := releaseCursorSuffix hq run
  have eq : a = (budget, s.env.names) := by
    unpacked_arena_visit i2295365121.LeapRefinement.Host.Twin.Bodies.L000_1
      i2066494994.LeapRefinement.Host.Twin.Bodies.L000_1
      i1762170487.LeapRefinement.Host.Twin.Bodies.L000_1 at run with s.env.names, hq, hn
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₂ := releaseCursorSuffix legal₁ run
  have eq : a = (budget, s.env.name_keys) := by
    unpacked_arena_visit i2545694986.LeapRefinement.Host.Twin.Bodies.L000_1
      i242107515.LeapRefinement.Host.Twin.Bodies.L000_1
      i2267234824.LeapRefinement.Host.Twin.Bodies.L000_1 at run with s.env.name_keys, legal₁, hk
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₃ := releaseCursorSuffix legal₂ run
  have eq : a = (budget, s.env.name_map) := by
    unfold i3755350970.LeapRefinement.Host.Twin.Bodies.L000_1 at run
    refine unpackedVisit ?_ ?_ run
    · intro p tail hmut
      unpacked_arc_map i603743869.LeapRefinement.Host.Twin.Bodies.L000_1
        i2354800799.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut with legal₂, hm
    · simp only [alloc.sync.Arc.deref, lift, bind_ok, storage.Map.Insts.Leap_kernelStoragePageCachePair.pages,
        hm, core.option.Option.as_ref]
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₄ := releaseCursorSuffix legal₃ run
  have eq : a = (budget, s.env.name_intern) := by
    unfold i3393209163.LeapRefinement.Host.Twin.Bodies.L000_1 at run
    refine unpackedVisit ?_ ?_ run
    · intro p tail hmut
      unfold i3559808082.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut
      rw [hi] at hmut
      exact unpackedLiftPagesMut hmut
    · simp only [storage.Map.Insts.Leap_kernelStoragePageCachePair.pages, hi, core.option.Option.as_ref, bind_ok]
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have eq : a = (budget, s.env.decls) := by
    unfold i2972715038.LeapRefinement.Host.Twin.Bodies.L000_1 at run
    refine unpackedVisit ?_ ?_ run
    · intro p tail hmut
      unpacked_arc_map i238749431.LeapRefinement.Host.Twin.Bodies.L000_1
        i3055102063.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut with legal₄, hd
    · simp only [alloc.sync.Arc.deref, lift, bind_ok, storage.Map.Insts.Leap_kernelStoragePageCachePair.pages,
        hd, core.option.Option.as_ref]
  subst a
  exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

private theorem unpackedVisitInput {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {budget : parse.pages.Budget} {out} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.parse.pages.Budget.visit_input budget s) q = .ok (out, rest)) :
    out = (budget, s) := by
  have huFields := hu
  obtain ⟨_, _, _, _, _, _, _, hlevels, hmap, _⟩ := huFields
  unfold Twin.Body.Kernel.parse.pages.Budget.visit_input at h
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₁ := releaseCursorSuffix hq run
  have eq := unpackedScopeTrimPass hu hq run
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₂ := releaseCursorSuffix legal₁ run
  have eq : a = (budget, s.t.u.levels) := by
    unpacked_arena_visit i1226498283.LeapRefinement.Host.Twin.Bodies.L001_4
      i3409193514.LeapRefinement.Host.Twin.Bodies.L001_4
      i3310733411.LeapRefinement.Host.Twin.Bodies.L001_4 at run with s.t.u.levels, legal₁, hlevels
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₃ := releaseCursorSuffix legal₂ run
  have eq := unpackedVisitLevelInterner legal₂ hmap run
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have eq := unpackedEnvTrimPass hu legal₃ run
  subst a
  exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

/-- On an unpacked input each page visitor has no pages to trim or count. The exclusive borrow
still consumes a reply, and legality ensures that writing it back leaves its cache unchanged. -/
private theorem trim_decoded_pages_unpackedP {o : Option InputId} {q rest : Cursor pureSignature}
    {s out : parse.Input} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.parse.pages.trim_decoded_pages s) q = .ok (out, rest)) :
    out = s := by
  unfold Twin.Body.Kernel.parse.pages.trim_decoded_pages at h
  obtain ⟨limit, _, h⟩ := body_bind_lift_ok h
  unfold Twin.Body.Kernel.parse.pages.trim at h
  obtain ⟨budget, _, h⟩ := body_bind_lift_ok h
  obtain ⟨a, _, hv, h⟩ := body_bind_ok h
  have legal := releaseCursorSuffix hq hv
  have eq := unpackedVisitInput hu hq hv
  subst a
  obtain ⟨available, _, h⟩ := body_bind_lift_ok h
  by_cases trim : budget.reclaimable > available
  · replace h := (body_dite_pos trim).symm.trans h
    obtain ⟨a, _, hv, h⟩ := body_bind_ok h
    have eq := unpackedVisitInput hu legal hv
    subst a
    exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm
  · replace h := (body_dite_neg trim).symm.trans h
    exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

private theorem rep_release_loop {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) (hloop : parse.Input.release_checking_memory_loop s 0#usize = .ok out) :
    Rep out k g ctr := by
  have hframe := Layered.Session.release_loop_frame s 0#usize out hloop
  have hshape : out = { s with stores := out.stores } := by rw [← hframe]
  have hFpa : FingerprintsAgree s { s with stores := out.stores } := by
    exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact hd⟩
  have hrel := release_loop_pool hloop
  obtain ⟨hfailed, hkfailed, hp, hrows, hmarks, hc, hjobs⟩ := hrep
  obtain ⟨cached, pkg, base, pool, _, entry, lit, fps, cst⟩ := hc
  refine ⟨hshape.symm ▸ hfailed, hkfailed, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hshape]; reframe_rep hp with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep hrows with [ArenasExtend.refl s]
  · rw [hshape]; reframe_rep hmarks with [ArenasExtend.refl s]
  · rw [hshape]; reframe_rep cached with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep pkg with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep base with [ArenasExtend.refl s, hFpa]
  · intro st hst
    -- Both the untagged and tagged entries preserve the native receipts and their key.
    have hentry := PoolReleased.entries hrel pool st hst
    rw [hshape]
    reframe_rep hentry with [ArenasExtend.refl s, hFpa]
  · intro st hst
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
    obtain ⟨old, _, run⟩ := hrel.2 i _ (List.getElem?_eq_getElem hi)
    have ht := congrArg parse.Input.t hshape
    change out.t = s.t at ht
    have he := congrArg parse.Input.env hshape
    change out.env = s.env at he
    rw [ht, he]
    exact storePhysOK_release_values run
  · rw [hshape]; reframe_rep entry with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep lit with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep fps with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep cst with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep hjobs with [ArenasExtend.refl s]

/-- rep §2, rep §4, end §1.3 (A): `release_checking_memory` on a represented or failed input, run on a legal cursor
(it reaches page reads and the page-cache trim, so it has no source equation). A refusal returns the input; a
successful run releases the pooled stores' values and trims decoded pages, keeping the model state, the ghost and the
arenas both ways. -/
theorem rep_release_checking_memoryP {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepFailed s k g ctr else Rep s k g ctr)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.Input.release_checking_memory s) q = .ok (r, s')) :
    (if k.failed then RepFailed s' k g ctr else Rep s' k g ctr) ∧
      ArenasExtend s s' ∧ ArenasExtend s' s := by
  obtain ⟨rest, hrun⟩ := of_bodyAt hrun
  unfold Twin.Body.Kernel.parse.Input.release_checking_memory at hrun
  obtain ⟨ready, hready, hrun⟩ := body_bind_lift_ok hrun
  cases ready with
  | Err err =>
    obtain ⟨h, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
    have eq := (Prod.mk.inj (Result.ok_injective h)).2
    subst s'
    exact ⟨hrep, ArenasExtend.refl s, ArenasExtend.refl s⟩
  | Ok u =>
    obtain ⟨empty, _, hrun⟩ := body_bind_lift_ok hrun
    by_cases hempty : empty = true
    · replace hrun := (body_dite_pos hempty).symm.trans hrun
      obtain ⟨released, _, loopRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨trimmed, _, trimRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨h, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
      have eq := (Prod.mk.inj (Result.ok_injective h)).2
      subst s'
      have htf : s.transaction_failed = false := by
        unfold parse.transaction.Input.transaction_ready at hready
        cases hflag : s.transaction_failed with
        | false => rfl
        | true =>
          rw [hflag] at hready
          simp only [↓reduceIte] at hready
          obtain ⟨_, _, hc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hready
          cases Result.ok_injective hc
      cases hfailed : k.failed with
      | true =>
        simp only [hfailed, ↓reduceIte] at hrep
        rw [hrep.1] at htf
        cases htf
      | false =>
        simp only [hfailed, Bool.false_eq_true, ↓reduceIte] at hrep ⊢
        have hloop := release_loop_src hq loopRun
        have hframe := Layered.Session.release_loop_frame s 0#usize released hloop
        have hshape : released = {s with stores := released.stores} := by rw [← hframe]
        have hu : InputUnpacked released := by rw [hshape]; exact hrep.2.2.1.core.unpacked
        have htrim := trim_decoded_pages_unpackedP hu (releaseCursorSuffix hq loopRun) trimRun
        subst trimmed
        exact ⟨rep_release_loop hrep hloop, by rw [hshape]; exact ArenasExtend.refl s,
          by rw [hshape]; exact ArenasExtend.refl s⟩
    · replace hrun := (body_dite_neg hempty).symm.trans hrun
      obtain ⟨h, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
      obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      have eq := (Prod.mk.inj (Result.ok_injective h)).2
      subst s'
      exact ⟨hrep, ArenasExtend.refl s, ArenasExtend.refl s⟩

end ReleaseMemory

/-! ### The queries -/

/-- m1a §6.5, plan §4 row 5: `query_loop_sim` for the query loop's body run on a legal cursor. -/
theorem query_loop_simP
    {o : Option InputId} {qc : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {params : alloc.vec.Vec U32}
    {q : parse.query.Query}
    {n : Usize}
    {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps)
    (hnd : ps.Nodup)
    (hst : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    {kn : nbe.Known}
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions s.env synthetic.Context.LIVE kn)
    (hstate : QueryState g.rows s.env kn s.t st)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen s.t.scope
      | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) qc)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.query.Input.query_loop0_loop0 s params q n st) qc = .ok (r, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen s'.t.scope) ∧
    (∀ ans, r = .Ok ans → ∀ (mq : Model.Query) (mans : Model.QueryAnswer),
      (match q, mq with
        | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .DefEq a b, .defEq ps' ta tb m =>
            ps' = ps ∧ DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
        | _, _ => False) →
      (match ans, mans with
        | .Term e, .term tm => DenotesTerm s' e tm
        | .DefEq b, .flag b' => b = b'
        | _, _ => False) →
      Model.Answers k.entries mq mans) := by
  sorry

/-- m1a §6.5: what a `query` run from `s` to `s'` with result `r` establishes: on an answer, the parameters and the
query's operands denote a model query whose answer the result denotes, and the model steps to it; on a refusal, the
model refuses, poisoned or not. The saved marks are unchanged. -/
def QuerySimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32)
    (qry : parse.query.Query) (n : Usize)
    (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ ans, r = .Ok ans →
      ∃ (ps : List Model.Name) (mq : Model.Query) (mans : Model.QueryAnswer),
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        (match qry, mq with
          | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s' e tm ∧ m = n.val
          | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s' e tm ∧ m = n.val
          | .DefEq a b, .defEq ps' ta tb m =>
              ps' = ps ∧ DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧ m = n.val
          | _, _ => False) ∧
        (match ans, mans with
          | .Term e, .term tm => DenotesTerm s' e tm
          | .DefEq b, .flag b' => b = b'
          | _, _ => False) ∧
        Model.Step k (.query mq) (.answer mans) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- m1a §6.5, rep §4, plan §4 row 5: a query on a represented input, run on replies that obey the simple host's rules
from a state without handles. The body validates the parameters and operands, flushes (`flush_with_order_simP`
through the nested run), checks the parameters for duplicates and runs the query loop (`query_loop_simP`). -/
theorem query_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {qry : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.query s params qry n) used rest (r, s')) :
    QuerySimPost s k g ctr params qry n r s' := by
  sorry

end Layered.Stateful
