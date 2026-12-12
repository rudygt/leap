import Layered.Stateful.Declare

/-!
# Milestone 4 flush and worker-batch decomposition (`parse.rs`, `stateful-layer-plan.md` §3.4)

Decomposes the S1 flush path (`parse.Input.flush` → `flush_with_order` → `check_queued_with_order`
→ `dispatch_batch` / `settle_batch` / `release_batch` → `clique_complete`) and its callers
(`checkpoint`, `commit_checkpoint`) into routine per-component lemmas over `Rep`, `RepFailed`,
`IndFailCore`, `BatchActive`, `FlushNameKeysOK`, `StorePhysOK`, `StorePoolEntryOK`, `ErrorPhysOK`,
and `Model.K.FlushOK`:
- Pure extracted worker-side lemmas (no host axioms): `check_job_phys_frame`, `check_typed_sound`,
  `check_declaration_sound`, `check_job_sound`, `check_job_sound_of_checkedOK`,
  `checking_budget_decide_ok`, `check_one_phys_frame`, `check_positions_phys_sound`,
  `worker_run_phys_sound`, `covered_indices_sound`, `settle_worker_outcome_sound`,
  `pooled_store_ok`, `release_batch_frame`, `recheck_run_phys_frame`, `clique_complete_sound`,
  and `flushOK_of_deferred_checks`;
- Mid-batch leased invariant (`FlushNameKeysOK`, `TermsCellsEq`, `NamesCellsEq`, `TermsLeasesEq`,
  `EnvSnapshotLeased`, `BatchActive`) tracking active `TermsLease` and `SnapshotLease` counts
  while `guarded` holds `transaction_failed = true` and `snapshot_for_checking` leaves
  `batch.env.name_intern` empty;
- Per-call worker-delivery contracts (`WorkerOutcomeOK`, `FlushWorkerContracts`) parameterizing
  the `catch_worker` (`worker_run` and `recheck_run`) / `checkers.run` / `Handle.wait` sites
  without global std/host axioms (discharged on `σ.replay` by `StepSim` Seam C over the derived
  worker cores' recoveries and the `catch_unwind` law of the pinned `catch_worker`): `worker_entry_phys_sound`, `join_abandoned_frame`,
  `recheck_phys_frame`, `dispatch_batch_phys_frame`, `settle_batch_loop_phys_and_coverage`,
  `settle_batch_phys_frame`, `settle_batch_coverage_ok`, `settle_batch_sound`;
- Top-level M4 simulation theorems: `check_queued_with_order_sim`, `flush_with_order_sim`,
  `flush_sim`, `checkpoint_sim`, `commit_checkpoint_owned_sim`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical

namespace Layered.Stateful

/-! ### Exact cell equality, flush-snapshot name keys, and mid-batch leased invariants -/

/-- Name-key invariant for a read-only checking snapshot (`env.Environment.snapshot_for_checking`,
`env.rs:446`, which leaves `name_intern = Map::default()`): identical to `NameKeysOK` except using
`FlushNameTablesOK` (`InternName.lean:99-105`), which omits the unused `name_intern` table. -/
structure FlushNameKeysOK (ev : env.Environment) : Prop where
  tables : FlushNameTablesOK ev
  strParent : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → p.val < i
  numParent : ∀ i p k, arenaCell ev.name_keys i = some (.Num p k) → p.val < i
  utf8 : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → ∃ str, strToUTF8? s = some str
  spelling : ∀ sp ∈ fixedSpellings, ∀ (n : U32) q, NameKeyDenotes (arenaCell ev.name_keys) n sp →
    arenaCell ev.names n.val = some q → nameGet ev q = Result.ok (some n)

theorem NameKeysOK.flush {ev : env.Environment} (h : NameKeysOK ev) : FlushNameKeysOK ev :=
  ⟨h.tables.flush, h.strParent, h.numParent, h.utf8, h.spelling⟩

/-- Exact storage/level cell equality between two `term.Terms` values (used for worker forks,
`Terms.freeze`, and post-`Terms.rewind` restoration). -/
def TermsCellsEq (t₁ t₂ : term.Terms) : Prop :=
  TermCellsExtend t₁.scope t₂.scope ∧ TermCellsExtend t₂.scope t₁.scope ∧
  termLen t₁.scope = termLen t₂.scope ∧
  arenaVals t₁.u.levels = arenaVals t₂.u.levels

/-- Exact name/key arena cell equality between two `env.Environment` values (preserved across
`snapshot_for_checking`'s `Arena.freeze` / `fork_leased` even when `local` entries merge into
`base`). -/
def NamesCellsEq (ev₁ ev₂ : env.Environment) : Prop :=
  arenaVals ev₁.names = arenaVals ev₂.names ∧
  arenaVals ev₁.name_keys = arenaVals ev₂.name_keys

/-- Relation between a read-only checking snapshot `ev` (`env.Environment.snapshot_for_checking`,
`env.rs:433-462`) and its source environment `ev₀`: identical `decls` and `name_map` maps
(equating declaration, `nameGet`, and `synthetic.resolve` lookups despite `ev`'s fresh
`checking_cache` and empty `name_intern`) and identical `names` / `name_keys` arena cells. -/
def EnvSnapshotOf (ev ev₀ : env.Environment) : Prop :=
  ev.decls = ev₀.decls ∧
  ev.name_map = ev₀.name_map ∧
  NamesCellsEq ev ev₀

/-- Every lease counter on `t : term.Terms` (the 7 packed storage arenas, 2 hint interners,
level arena, and level interner; `Types.lean:3668-3686`) equals `n`. -/
def TermsLeasesEq (t : term.Terms) (n : Nat) : Prop :=
  t.scope.packed.leases.val = n ∧
  t.scope.extra.leases.val = n ∧
  t.scope.level_args.leases.val = n ∧
  t.scope.wide_masks.leases.val = n ∧
  t.scope.nats.leases.val = n ∧
  t.scope.strs.leases.val = n ∧
  t.scope.free_bounds.leases.val = n ∧
  t.scope.hints.heads.leases.val = n ∧
  t.scope.hints.previous.leases.val = n ∧
  t.u.levels.leases.val = n ∧
  t.u.map.leases.val = n

/-- Environment lease state while a single checking `snapshot : env.SnapshotLease` is active
(`env.Environment.snapshot_for_checking`, `Funs.lean:103417-103445`). -/
def EnvSnapshotLeased (ev : env.Environment) (snap : env.SnapshotLease) : Prop :=
  ev.names.leases = 1#usize ∧
  ev.name_keys.leases = 1#usize ∧
  ev.decls_ledger.holders.val = [(snap.decls, 1#usize)] ∧
  ev.names_ledger.holders.val = [(snap.name_map, 1#usize)] ∧
  ev.saved_decls_undo = 0#usize

/-- Mid-batch invariant between `dispatch_batch` and `release_batch` inside `guarded`:
`s₀` is the pre-dispatch unpoisoned input (`Rep s₀ k g ctr`), `s` is the currently leased input
(`s.transaction_failed = true`, `nTermLeases` live worker `TermsLease`s, and `batch.snapshot` live
on `s.env`), and `batch` holds the frozen snapshot of `s₀.jobs` and `s₀.env` (with
`FlushNameKeysOK batch.env`, since `snapshot_for_checking` leaves `batch.env.name_intern` empty). -/
structure BatchActive (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (batch : parse.Batch) (s : parse.Input) (nTermLeases : Nat) : Prop where
  preRep : Rep s₀ k g ctr
  guarded : s.transaction_failed = true
  termsPhys : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  termsEq : TermsCellsEq s.t s₀.t
  envRows : EnvRows s.env g.rows
  keys : NameKeysOK s.env
  namesEq : NamesCellsEq s.env s₀.env
  envAgrees : EnvAgrees s.env s₀.env
  envNames : EnvNamesIn g.rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t g.rows
  quotValid : QuotKindValid g.rows
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  unpacked : InputUnpacked s
  termLeases : TermsLeasesEq s.t nTermLeases
  envLeased : EnvSnapshotLeased s.env batch.snapshot
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  freeTailEmpty : s.t.scope.free_tail.val = []
  pool : ∀ st ∈ s.stores.val, StorePoolEntryOK s₀ g.rows st ∧ StorePhysOK st s₀.t.scope s₀.env.names
  baseHolder : HolderOK s₀.t s₀.env s.base_verdicts.1 s.base_verdicts.2
  baseSame : s.base_verdicts = s₀.base_verdicts
  jobsEmpty : s.jobs.val = []
  batchJobs : batch.jobs.val = s₀.jobs.val
  batchEnvRows : EnvRows batch.env g.rows
  batchEnvKeys : FlushNameKeysOK batch.env
  batchEnvSnap : EnvSnapshotOf batch.env s₀.env
  untouched :
    s.count = s₀.count ∧ s.views = s₀.views ∧ s.transaction = s₀.transaction ∧
    s.names = s₀.names ∧ s.levels = s₀.levels ∧ s.exprs = s₀.exprs ∧
    s.context = s₀.context ∧ s.generations = s₀.generations ∧
    s.dependencies = s₀.dependencies ∧ s.dependency_undo = s₀.dependency_undo ∧
    s.level_param_ids = s₀.level_param_ids ∧ s.level_masks = s₀.level_masks ∧
    s.param_mask_table = s₀.param_mask_table ∧ s.param_mask_ids = s₀.param_mask_ids ∧
    s.expr_param_ok = s₀.expr_param_ok ∧
    s.string_package = s₀.string_package ∧ s.fingerprints = s₀.fingerprints ∧
    s.package_verdicts = s₀.package_verdicts ∧ s.clique = s₀.clique ∧
    s.root = s₀.root ∧ s.root_view = s₀.root_view ∧ s.threads = s₀.threads ∧
    s.recording_deps = s₀.recording_deps ∧
    s.env.written = s₀.env.written ∧ s.env.checking_cache = s₀.env.checking_cache ∧
    s.env.name_intern = s₀.env.name_intern ∧ s.env.compact_name_intern = none

/-! ### Verified-job and worker-outcome predicates -/

/-- A single queued `job` has been checked by `parse.check_job` returning `.Ok ()` on a well-formed
term fork `t` (matching `s₀.t`), environment snapshot `ev`, and pooled store `st` satisfying
`StorePhysOK` and `StorePoolEntryOK`. -/
def JobCheckedOK (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (job : parse.Job) : Prop :=
  ∃ (t t' : term.Terms) (st st' : nbe.Store),
    TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsCellsEq t s₀.t ∧
    StorePhysOK st t.scope ev.names ∧ StorePoolEntryOK s₀ rows st ∧
    parse.check_job t ev st job = .ok (t', st', .Ok ())

/-- Every schedule position covered by `covered` maps under `order` to an in-range job index whose
job satisfies `JobCheckedOK s₀ rows ev job`. -/
def CoveredJobsChecked (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (jobs : List parse.Job)
    (order : List Usize) (covered : List (Usize × Usize)) : Prop :=
  ∀ seg ∈ covered, ∀ (pos : Nat), seg.1.val ≤ pos → pos < seg.2.val →
    ∃ (origIdx : Usize) (job : parse.Job),
      order[pos]? = some origIdx ∧
      jobs[origIdx.val]? = some job ∧
      JobCheckedOK s₀ rows ev job

/-- Return payload of a single checking worker (`parse.Work.run` / `parse.checkers.Handle.wait`). -/
abbrev WorkerOutcome :=
  (core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
    nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)

/-- Post-`check_job` store invariant at the worker fork's actual (possibly grown) terms `t'` and
environment snapshot `ev`, before `check_one` decides whether to keep, clear, or release `st'`
and rewind `t'`: `st'` is tagged at `ctx.generation`, its positive native verdicts are keyed
receipts at `(t', ev)` naming cells of `ev.names`, and its cached values satisfy `StoreInv` at
`(t', ev, ctx)` with no ambient locals. -/
def CheckedStoreOK (t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (st' : nbe.Store) : Prop :=
  st'.generation = some ctx.generation ∧
  HolderOK t' ev st'.verdict_known st'.native ∧
  (∀ n, (n, true) ∈ st'.native.contents.entries → n.val < arenaLen ev.names) ∧
  ∃ G, StoreInv (staticWorld t' ev ctx ctx.known) G st' ev ∧
    (∀ lid, G.locals st'.context.val lid = none)

/-- What every worker outcome delivered by `Handle.wait` satisfies (established by
`worker_entry_phys_sound` on `σ.replay` via `StepSim` Seam C over the derived worker cores' recoveries). -/
def WorkerOutcomeOK (s₀ : parse.Input) (rows : U32 → Option env.Decl) (batch : parse.Batch)
    (outcome : WorkerOutcome) : Prop :=
  let (r, st, _, _, cov) := outcome
  StorePhysOK st s₀.t.scope batch.env.names ∧
  StorePoolEntryOK s₀ rows st ∧
  CoveredJobsChecked s₀ rows batch.env batch.jobs.val batch.order.val cov.val ∧
  ∀ idx err, r = .Err (idx, err) → ErrorPhysOK err batch.env.names

/-- Per-call worker-delivery contracts for `dispatch_batch` / `settle_batch` / `worker_entry` /
`recheck` on a single flush of `(s₀, k, g)` (no global axioms on `checkers.run`, `Handle.wait`, or
`catch_worker`; discharged on `σ.replay` by `StepSim` Seam C over the derived worker cores' recoveries and the
catch sites, which evaluate their callbacks on the actual cursor):
1. Every handle `Checkers::run` produces during `dispatch_batch` for `batch` delivers only
   `WorkerOutcomeOK s₀ g.rows batch` outcomes when `Handle.wait` returns `.Ok`.
2. Every `.Ok res` returned by `catch_worker` on `parse.worker_run` inside `parse.worker_entry`
   comes from an actual `parse.worker_run` execution.
3. Every `.Ok (found, st)` returned by `catch_worker` during `recheck` on `(state, prog)` comes
   from an actual `parse.recheck_run state prog` execution. -/
structure FlushWorkerContracts (s₀ : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  dispatchedWait : ∀ (work : parse.Work) (h : parse.checkers.Handle WorkerOutcome)
      (outcome : WorkerOutcome),
      parse.checkers.Checkers.run s₀.checkers work = .ok (.Ok h) →
      work.jobs.val = s₀.jobs.val →
      parse.checkers.Handle.wait h = .ok (.Ok outcome) →
      ∃ clean, parse.Work.run work = .ok (outcome, clean)
  workerCatchCursor : ∀ (ws : parse.WorkerState parse.Cursor) (p p' : parse.Progress) res,
      ws.jobs.val = s₀.jobs.val → p.«at» = 0#usize →
      parse.catch_worker
        (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
          parse.Cursor.Insts.Leap_kernelParseRanges)
        ws p () = .ok (.Ok res, p') →
      parse.worker_run parse.Cursor.Insts.Leap_kernelParseRanges ws p = .ok (res, p')
  workerCatchShared : ∀ (ws : parse.WorkerState parse.Shared) (p p' : parse.Progress) res,
      ws.jobs.val = s₀.jobs.val → p.«at» = 0#usize →
      parse.catch_worker
        (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
          parse.Shared.Insts.Leap_kernelParseRanges)
        ws p () = .ok (.Ok res, p') →
      parse.worker_run parse.Shared.Insts.Leap_kernelParseRanges ws p = .ok (res, p')
  recheckCatch : ∀ (state : parse.RecheckState) (prog prog' : parse.Progress)
      (found : Option (Usize × error_ast.Error error.Diagnostic)) (st : nbe.Store),
      state.batch.jobs.val = s₀.jobs.val → prog.«at» = 0#usize →
      parse.catch_worker
        parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore
        state prog () = .ok (.Ok (found, st), prog') →
      parse.recheck_run state prog = .ok ((found, st), prog')

/-! ### Worker job checking (`parse.check_job`, `check_one`, `check_positions`, `worker_run`, `worker_entry`) -/

/-- `parse.check_job` physical & semantic frame on a worker fork `t` and environment snapshot `ev`
for a queued job `job ∈ s₀.jobs.val` of an unpoisoned input `s₀`: preserves `TermsPhysOK`,
`TermNamesIn`, `TermsPrefix`, `StorePhysOK` at the fork's actual (possibly grown) terms `t'`,
establishes `CheckedStoreOK t' ev job.context st'` (before `check_one` decides whether to keep,
clear, or release `st'` and rewind `t'`), and establishes `ErrorPhysOK err ev.names` on `Err`. -/
theorem check_job_phys_frame {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store} {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (htEq : TermsCellsEq t s₀.t)
    (hrows : EnvRows ev g.rows) (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev) (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names) (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl ∧ job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hcall : parse.check_job t ev st job = .ok (t', st', r)) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' t'.scope ev.names ∧ CheckedStoreOK t' ev job.context st' ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry

/-- Single-pass soundness of `check.check_typed` on `.Ok ()` when `wanted = none`: given the
initial `Engine::new` invariant `Inv` (`InitEngine.lean:1282-1295`), `en.locals.val = []`,
`EnvOK`, `KnownOK`, `HolderOK`, and `EnvSnapshotOf en.env s.env` (which transfers `JobOK`'s
`KnownResolutions` into `GenKnownMatch` and couples every resolved spelling into `e.spelled`
via `RepJobsModel`), bridges from the flush-time environment `en.env` to any host `P` denoting
`logical (k.entries.take idx)` and derives `Model.Checks` via `Check.check_typed_metalean_sound`
and `HostBridge.constCheckEv_of_derives`. -/
theorem check_typed_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {en en' : nbe.Engine} {G : Ghost} {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (ht : TermsPhysOK en.t) (htn : TermNamesIn en.t en.env.names) (henT : TermsPrefix s.t en.t)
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
    (hcall : check.check_typed en job.decl job.value job.theorem = .ok (.Ok (), en'))
    (hwanted : nbe.Engine.impl.wanted en' = .ok none) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- Loop soundness of `check.check_declaration`: given a pooled store whose generation is either
fresh (`none`) or already aligned with `job.context.generation` (as established by
`Store::for_context` in `parse.check_job`), iterates `check_typed` with on-demand
`native::authorized` (preserving `HolderOK` and exact term/level cells via
`native_authorized_phys_frame`) until `wanted = none`, discharging `Model.Checks` via
`check_typed_sound`. -/
theorem check_declaration_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsCellsEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hgen : st.generation = none ∨ st.generation = some job.context.generation)
    (hcall : check.check_declaration t ev job.context st job.decl job.value job.theorem job.limits =
      .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- `parse.check_job` soundness on `.Ok ()`: applies `Store::for_context` (`storePhysOK_for_context`,
aligning `store1.generation` to `job.context.generation`) and `check_declaration_sound`. -/
theorem check_job_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsCellsEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hcall : parse.check_job t ev st job = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- Direct bridge from `JobCheckedOK` to `Model.Checks`. -/
theorem check_job_sound_of_checkedOK {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ev : env.Environment} {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hchk : JobCheckedOK s g.rows ev job) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  obtain ⟨t, t', st, st', ht, hn, hteq, hst, hpool, hcall⟩ := hchk
  exact check_job_sound hrep hinv hj hidx he ⟨ht, hn, hteq⟩ hsnapE ⟨hpool, hst⟩ hcall

/-- `parse.CheckingBudget.decide` selects one of the three `StoreAction` branches (`Keep`, `Clear`,
`Release`) purely from budget sizes without mutating any terms, environment, or store. -/
theorem checking_budget_decide_ok {budget budget' : parse.CheckingBudget}
    {liveBefore liveSize capSize : Usize} {action : parse.StoreAction}
    (hcall : parse.CheckingBudget.decide budget liveBefore liveSize capSize = .ok (action, budget')) :
    action = .Keep ∨ action = .Clear ∨ action = .Release := by
  cases action <;> simp

/-- `parse.check_one` (`parse.rs:3612-3646`): runs `check_job` on a queued `job ∈ s₀.jobs.val`,
dispatches on `CheckingBudget.decide` (`Keep` / `Clear` / `Release`):
- on `.Ok ()`, keeps `st'` when `tc == base` (transporting `CheckedStoreOK` back to `s₀.t` and
  `s₀.env` via `EnvSnapshotOf`) or clears/releases `st'` and rewinds `t'` back to `base`, restoring
  `TermsCellsEq t' t`, `term.Terms.checkpoint t' = .ok base`, `StorePhysOK st' s₀.t.scope ev.names`,
  `StorePoolEntryOK s₀ g.rows st'`, and `JobCheckedOK s₀ g.rows ev job`;
- on `.Err err`, returns `(t', Store::default(), Err(err.context(...)))` WITHOUT rewinding `t'`,
  preserving `TermsPrefix t t'`, `StorePhysOK st' s₀.t.scope ev.names`,
  `StorePoolEntryOK s₀ g.rows st'` (via `Store::default()`), and `ErrorPhysOK err ev.names`. -/
theorem check_one_phys_frame {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store} {job : parse.Job}
    {base : term.TermsCheckpoint} {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (htEq : TermsCellsEq t s₀.t)
    (hrows : EnvRows ev g.rows) (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev) (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names) (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl ∧ job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hcall : parse.check_one t ev st job base budget = .ok ((t', st', r), budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    (r = .Ok () → TermsCellsEq t' t ∧ term.Terms.checkpoint t' = .ok base ∧
      JobCheckedOK s₀ g.rows ev job) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry

/-- `parse.check_positions` (`parse.rs:3544-3566`): iterates `check_one` over `order[start..end]`
for jobs drawn from `s₀.jobs.val`, preserving `TermsPhysOK`, `TermNamesIn`, `TermsPrefix`,
`StorePhysOK` (at `s₀.t.scope`), `StorePoolEntryOK`, restoring `TermsCellsEq t' t` and
`term.Terms.checkpoint t' = .ok base` on `.Ok ()`, and extending `CoveredJobsChecked` on every
completed position (including the partial prefix before an early `Err`). -/
theorem check_positions_phys_sound {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize}
    {seg : Usize × Usize} {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {base : term.TermsCheckpoint} {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (htEq : TermsCellsEq t s₀.t)
    (hrows : EnvRows ev g.rows) (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev) (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names) (hpool : StorePoolEntryOK s₀ g.rows st)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobs : ∀ j ∈ jobs.val, ContextNamesIn j.context ev.names ∧
      DeclNamesIn (arenaLen ev.names) j.decl ∧
      j.decl.ty.val < termLen t.scope ∧
      ∀ v, j.value = some v → v.val < termLen t.scope)
    (hcov : CoveredJobsChecked s₀ g.rows ev jobs.val order.val covered.val)
    (hcall : parse.check_positions t ev st jobs order seg covered base budget =
      .ok ((t', st', r), covered', budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsChecked s₀ g.rows ev jobs.val order.val covered'.val ∧
    (r = .Ok () → TermsCellsEq t' t ∧ term.Terms.checkpoint t' = .ok base) ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names) := by
  sorry

/-- Pure extracted `parse.worker_run` (`Funs.lean:102843-102854`, zero `catch_worker` axiom and
independent of `Ranges` / `claim_range`): iterates `check_positions` over whatever ranges
`RangesInst.next_range` returns, establishing `StorePhysOK` (at `s₀.t.scope`), `StorePoolEntryOK`,
`CoveredJobsChecked`, and `ErrorPhysOK` on `Err`. -/
theorem worker_run_phys_sound {R : Type} {inst : parse.Ranges R}
    {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {state : parse.WorkerState R} {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store} {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms) (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsCellsEq state.terms s₀.t)
    (hrows : EnvRows state.env g.rows) (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env) (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hcall : parse.worker_run inst state prog = .ok ((r, st', covered), prog')) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsChecked s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) := by
  sorry

/-- `parse.worker_entry` (`parse.rs:3562-3581`): wraps `worker_run_phys_sound` in `catch_worker`
under the localized per-invocation `hcatch` hypothesis for this exact worker state and progress
(a caught panic returns `Store::default()`, empty `covered`, and a storage-free error). -/
theorem worker_entry_phys_sound {R : Type} {inst : parse.Ranges R}
    {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges : R}
    {storeBudget : Usize × Usize}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {largeRel panicked clean : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (htEq : TermsCellsEq t s₀.t)
    (hrows : EnvRows ev g.rows) (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev) (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names) (hpool : StorePoolEntryOK s₀ g.rows st)
    (hjobs : ∀ j ∈ jobs.val, ContextNamesIn j.context ev.names ∧
      DeclNamesIn (arenaLen ev.names) j.decl ∧
      j.decl.ty.val < termLen t.scope ∧
      ∀ v, j.value = some v → v.val < termLen t.scope)
    (hcatch : ∀ (base : term.TermsCheckpoint) (cb : parse.CheckingBudget) (p' : parse.Progress) res,
      term.Terms.checkpoint t = .ok base →
      parse.CheckingBudget.new storeBudget.1 storeBudget.2 = .ok cb →
      parse.catch_worker
        (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize inst)
        { terms := t, store := st, ranges, env := ev, jobs, order, base }
        { «at» := 0#usize, budget := cb } () = .ok (.Ok res, p') →
      parse.worker_run inst
        { terms := t, store := st, ranges, env := ev, jobs, order, base }
        { «at» := 0#usize, budget := cb } = .ok (res, p'))
    (hcall : parse.worker_entry inst t ev st jobs order ranges storeBudget =
      .ok ((r, st', largeRel, panicked, covered), clean)) :
    StorePhysOK st' s₀.t.scope ev.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsChecked s₀ g.rows ev jobs.val order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names) := by
  sorry

/-! ### Coverage accounting and worker outcome settlement -/

/-- `parse.covered_indices`: sound accounting of verified original job indices for both `some _`
and `none` returns (since `settle_batch_loop` retains the mutated `seen'` even when
`covered_indices` returns `none`). Every index marked `true` in `seen'` was either already `true`
in `seen` or equals `order[pos]` for some `pos` inside an interval of `covered`. -/
theorem covered_indices_sound {order : Slice Usize}
    {covered : Slice (Usize × Usize)} {seen seen' : Slice Bool} {o : Option Usize}
    (hcall : parse.covered_indices order covered seen = .ok (o, seen')) :
    seen'.val.length = seen.val.length ∧
    ∀ (idx : Nat), seen'.val[idx]? = some true →
      seen.val[idx]? = some true ∨
      ∃ seg ∈ covered.val, ∃ (pos : Nat) (u : Usize),
        seg.1.val ≤ pos ∧ pos < seg.2.val ∧ order.val[pos]? = some u ∧ u.val = idx := by
  sorry

/-- `parse.settle_worker_outcome`: preserves `StorePhysOK`, `StorePoolEntryOK`,
`CoveredJobsChecked`, and `ErrorPhysOK` across both normal worker outcomes (`some _`) and
disconnected-worker outcomes (`none`, which produces a storage-free `"worker panic"` error,
`none` store, and empty `covered`). -/
theorem settle_worker_outcome_sound {s₀ : parse.Input} {rows : U32 → Option env.Decl}
    {batch : parse.Batch}
    {received : Option ((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize))}
    {failure : Option (Usize × error_ast.Error error.Diagnostic)}
    {mstore : Option nbe.Store} {largeRel lost : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrec : ∀ outcome, received = some outcome → WorkerOutcomeOK s₀ rows batch outcome)
    (hcall : parse.settle_worker_outcome received =
      .ok (failure, mstore, largeRel, lost, covered)) :
    (∀ st, mstore = some st → StorePhysOK st s₀.t.scope batch.env.names ∧
      StorePoolEntryOK s₀ rows st) ∧
    CoveredJobsChecked s₀ rows batch.env batch.jobs.val batch.order.val covered.val ∧
    (∀ idx err, failure = some (idx, err) → ErrorPhysOK err batch.env.names) := by
  sorry

/-! ### Store pool, batch release, cold `recheck`, `dispatch_batch`, and `settle_batch` -/

/-- `parse.Input.pooled_store` (`parse.rs:2641-2646`, works under both `Rep` and `BatchActive`):
pops a pooled store or constructs `Store::with_verdicts` from `base_verdicts`, producing
`StorePhysOK ∧ StorePoolEntryOK` while modifying only `s.stores`. -/
theorem pooled_store_ok {s₀ s s' : parse.Input} {rows : U32 → Option env.Decl}
    {st : nbe.Store}
    (ht : TermsPhysOK s₀.t) (htn : TermNamesIn s₀.t s₀.env.names)
    (hpool : ∀ st0 ∈ s.stores.val,
      StorePoolEntryOK s₀ rows st0 ∧ StorePhysOK st0 s₀.t.scope s₀.env.names)
    (hbase : HolderOK s₀.t s₀.env s.base_verdicts.1 s.base_verdicts.2)
    (hbaseSame : s.base_verdicts = s₀.base_verdicts)
    (hcall : parse.Input.pooled_store s = .ok (st, s')) :
    (∃ stores', s' = { s with stores := stores' } ∧
      ∀ st0 ∈ stores'.val,
        StorePoolEntryOK s₀ rows st0 ∧ StorePhysOK st0 s₀.t.scope s₀.env.names) ∧
    StorePhysOK st s₀.t.scope s₀.env.names ∧ StorePoolEntryOK s₀ rows st := by
  sorry

/-- `parse.Input.release_batch` (`parse.rs:2853-2857`): drops `batch.env` and calls
`env.retire_snapshot`, retiring `batch.snapshot`'s leases (`Unleased` restored when term leases are
already `0`) while preserving `s.t`, `NamesCellsEq`, `EnvAgrees`, `EnvRows`, `NameKeysOK`,
`EnvJournaled`, `InputUnpacked`, and every untouched field of `s` and `s.env` needed to
reconstruct `Rep` / `RepPhysFailed`. -/
theorem release_batch_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch}
    (hact : BatchActive s₀ k g ctr batch s 0)
    (hcall : parse.Input.release_batch s batch = .ok s') :
    s'.t = s.t ∧
    NamesCellsEq s'.env s.env ∧
    EnvAgrees s'.env s.env ∧
    EnvRows s'.env g.rows ∧
    NameKeysOK s'.env ∧
    EnvJournaled s'.env (g.marks.reverse.map (·.e0)) ∧
    InputUnpacked s' ∧
    Unleased s' ∧
    s'.env.decls_ledger.holders.val = [] ∧
    s'.env.names_ledger.holders.val = [] ∧
    s'.env.saved_decls_undo = 0#usize ∧
    s'.env.written = s.env.written ∧
    s'.env.checking_cache = s.env.checking_cache ∧
    s'.env.name_intern = s.env.name_intern ∧
    s'.env.compact_name_intern = none ∧
    s'.t.scope.hints.packed = none ∧ s'.t.scope.base_len = 0#usize ∧
    s'.transaction_failed = s.transaction_failed ∧
    s'.stores = s.stores ∧ s'.jobs = s.jobs ∧
    s'.count = s.count ∧ s'.views = s.views ∧ s'.transaction = s.transaction ∧
    s'.names = s.names ∧ s'.levels = s.levels ∧ s'.exprs = s.exprs ∧
    s'.context = s.context ∧ s'.generations = s.generations ∧
    s'.dependencies = s.dependencies ∧ s'.dependency_undo = s.dependency_undo ∧
    s'.level_param_ids = s.level_param_ids ∧ s'.level_masks = s.level_masks ∧
    s'.param_mask_table = s.param_mask_table ∧ s'.param_mask_ids = s.param_mask_ids ∧
    s'.expr_param_ok = s.expr_param_ok ∧
    s'.string_package = s.string_package ∧ s'.fingerprints = s.fingerprints ∧
    s'.package_verdicts = s.package_verdicts ∧ s'.base_verdicts = s.base_verdicts ∧
    s'.clique = s.clique ∧ s'.root = s.root ∧ s'.root_view = s.root_view ∧
    s'.threads = s.threads ∧ s'.recording_deps = s.recording_deps := by
  sorry

/-- `parse.Input.join_abandoned` (`parse.rs:2889-2899`): joins already-dispatched workers after a
partial dispatch error, retiring all `dispatched.val.length` worker term leases (bringing active
term leases to `0`) and returning valid pooled stores into `s'.stores`. -/
theorem join_abandoned_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch} {dispatched : alloc.vec.Vec parse.Dispatched}
    (hact : BatchActive s₀ k g ctr batch s dispatched.val.length)
    (hwait : ∀ d ∈ dispatched.val, ∀ out,
      parse.checkers.Handle.wait d.handle = .ok (.Ok out) →
      WorkerOutcomeOK s₀ g.rows batch out)
    (hcall : parse.Input.join_abandoned s dispatched = .ok s') :
    BatchActive s₀ k g ctr batch s' 0 := by
  sorry

/-- `parse.recheck_run`: sequentially runs `check_one` over uncovered jobs `< before` (drawn from
`s₀.jobs.val`), preserving `StorePhysOK` (at `s₀.t.scope`) & `StorePoolEntryOK` and returning an
`ErrorPhysOK` error if any job fails. -/
theorem recheck_run_phys_frame {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {state : parse.RecheckState} {prog prog' : parse.Progress}
    {oerr : Option (Usize × error_ast.Error error.Diagnostic)} {st' : nbe.Store}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.batch.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms) (hn : TermNamesIn state.terms state.batch.env.names)
    (htEq : TermsCellsEq state.terms s₀.t)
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
    (hcall : parse.recheck_run state prog = .ok ((oerr, st'), prog')) :
    StorePhysOK st' s₀.t.scope state.batch.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    (∀ idx err, oerr = some (idx, err) → ErrorPhysOK err state.batch.env.names) := by
  sorry

/-- Cold `parse.Input.recheck` (`parse.rs:2598-2620`, run inside `settle_batch` after all worker
leases have retired): forks `s.t` (1 lease), runs `recheck_run` in `catch_worker` under the
localized per-invocation `hcatch` hypothesis, pushes the store back, retires that lease
(returning to `BatchActive ... 0`), and returns an `ErrorPhysOK` error if any. -/
theorem recheck_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch} {seen : Slice Bool} {before : Usize}
    {oerr : Option (error_ast.Error error.Diagnostic)}
    (hact : BatchActive s₀ k g ctr batch s 0)
    (hcatch : ∀ (state : parse.RecheckState) (prog prog' : parse.Progress)
      (found : Option (Usize × error_ast.Error error.Diagnostic)) (st : nbe.Store),
      state.batch = batch → state.seen = seen → state.before = before → prog.«at» = 0#usize →
      parse.catch_worker
        parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore
        state prog () = .ok (.Ok (found, st), prog') →
      parse.recheck_run state prog = .ok ((found, st), prog'))
    (hcall : parse.Input.recheck s batch seen before = .ok (oerr, s')) :
    BatchActive s₀ k g ctr batch s' 0 ∧
    (∀ err, oerr = some err → ErrorPhysOK err batch.env.names) := by
  sorry

/-- `parse.Input.dispatch_batch` (`parse.rs:2749-2845`, entered inside `guarded` with
`transaction_failed = true`): freezes `s₀.t`, takes `s₀.jobs` into a stack-local `parse.Batch`,
snapshots `s₀.env`, and dispatches worker threads:
- on `.Ok (dispatched, batch)`, establishes `BatchActive s₀ k g ctr batch s' dispatched.val.length`
  and `WorkerOutcomeOK` on every dispatched handle under `hworkers` (`workerCatch` +
  `dispatchedWait`);
- on `.Err err`, joins abandoned threads and calls `release_batch`, restoring `Unleased` and
  `IndFailCore s₀ k g ctr { s' with transaction_failed := false }`. -/
theorem dispatch_batch_phys_frame {s₀ s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {storeBudget : Usize × Usize} {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hworkers : FlushWorkerContracts s₀ k g)
    (hcall : parse.Input.dispatch_batch { s₀ with transaction_failed := true }
      storeBudget useNsLex = .ok (r, s')) :
    ArenasExtend s₀ s' ∧ ArenasExtend s' s₀ ∧
    s'.transaction_failed = true ∧
    (∀ dispatched batch, r = .Ok (dispatched, batch) →
      BatchActive s₀ k g ctr batch s' dispatched.val.length ∧
      ∀ d ∈ dispatched.val, ∀ out,
        parse.checkers.Handle.wait d.handle = .ok (.Ok out) →
        WorkerOutcomeOK s₀ g.rows batch out) ∧
    (∀ err, r = .Err err →
      IndFailCore s₀ k g ctr { s' with transaction_failed := false }) := by
  sorry

/-- Loop invariant for `parse.Input.settle_batch_loop` (`parse.rs:2555-2571`): joins each
dispatched worker handle in `iter`, retires its term lease (decrementing active term leases down to
`0`), pushes valid returned stores into `self.stores`, and accumulates `seen` via
`covered_indices_sound` (on both `some` and `none` returns) so every `true` entry in `seen'`
satisfies `JobCheckedOK s₀ g.rows batch.env job`. -/
theorem settle_batch_loop_phys_and_coverage {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {iter : alloc.vec.into_iter.IntoIter parse.Dispatched} {batch : parse.Batch}
    {seen seen' : alloc.vec.Vec Bool} {covCount covCount' : Usize} {covOk covOk' : Bool}
    {earliest earliest' panic1 panic1' : Option (Usize × error_ast.Error error.Diagnostic)}
    (hact : BatchActive s₀ k g ctr batch s iter.val.length)
    (hwait : ∀ d ∈ iter.val, ∀ out,
      parse.checkers.Handle.wait d.handle = .ok (.Ok out) →
      WorkerOutcomeOK s₀ g.rows batch out)
    (hseenLen : seen.val.length = batch.jobs.val.length)
    (hseen : ∀ (j : Nat) (job : parse.Job),
      seen.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOK s₀ g.rows batch.env job)
    (hfailErr : (∀ idx err, earliest = some (idx, err) → ErrorPhysOK err batch.env.names) ∧
      (∀ idx err, panic1 = some (idx, err) → ErrorPhysOK err batch.env.names))
    (hcall : parse.Input.settle_batch_loop iter s batch seen covCount covOk earliest panic1 =
      .ok (s', seen', covCount', covOk', earliest', panic1')) :
    BatchActive s₀ k g ctr batch s' 0 ∧
    seen'.val.length = batch.jobs.val.length ∧
    (∀ (j : Nat) (job : parse.Job),
      seen'.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOK s₀ g.rows batch.env job) ∧
    (∀ idx err, earliest' = some (idx, err) → ErrorPhysOK err batch.env.names) ∧
    (∀ idx err, panic1' = some (idx, err) → ErrorPhysOK err batch.env.names) := by
  sorry

/-- `parse.Input.settle_batch` physical frame (`parse.rs:2547-2595`): joins all workers, runs cold
`recheck` if needed under the localized `hrecheckCatch`, retires all term and snapshot leases
(`release_batch_frame`), imports any worker error via `error_import_phys_frame`, and restores
`Unleased` + `IndFailCore` (once `guarded` restores `transaction_failed := false`). -/
theorem settle_batch_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hact : BatchActive s₀ k g ctr batch s dispatched.val.length)
    (hwait : ∀ d ∈ dispatched.val, ∀ out,
      parse.checkers.Handle.wait d.handle = .ok (.Ok out) →
      WorkerOutcomeOK s₀ g.rows batch out)
    (hrecheckCatch : ∀ (state : parse.RecheckState) (prog prog' : parse.Progress)
      (found : Option (Usize × error_ast.Error error.Diagnostic)) (st : nbe.Store),
      state.batch = batch → prog.«at» = 0#usize →
      parse.catch_worker
        parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore
        state prog () = .ok (.Ok (found, st), prog') →
      parse.recheck_run state prog = .ok ((found, st), prog'))
    (hcall : parse.Input.settle_batch s dispatched batch = .ok (r, s')) :
    ArenasExtend s₀ s' ∧
    s'.transaction_failed = true ∧
    IndFailCore s₀ k g ctr { s' with transaction_failed := false } := by
  sorry

/-- Coverage extraction for `settle_batch`: when `settle_batch` returns `.Ok ()`,
`settle_batch_loop` verified every `true` slot of `seen1` via `settle_batch_loop_phys_and_coverage`,
and `seen1.all` holds over all `batch.jobs.val.length` entries, so every queued job `j` satisfies
`JobCheckedOK s₀ g.rows batch.env job`. -/
theorem settle_batch_coverage_ok {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    (hact : BatchActive s₀ k g ctr batch s dispatched.val.length)
    (hwait : ∀ d ∈ dispatched.val, ∀ out,
      parse.checkers.Handle.wait d.handle = .ok (.Ok out) →
      WorkerOutcomeOK s₀ g.rows batch out)
    (hcall : parse.Input.settle_batch s dispatched batch = .ok (.Ok (), s')) :
    ∀ (j : Nat) (job : parse.Job), batch.jobs.val[j]? = some job →
      JobCheckedOK s₀ g.rows batch.env job := by
  sorry

/-- `parse.Input.settle_batch` soundness on `.Ok ()`: combines `settle_batch_coverage_ok`,
`check_job_sound_of_checkedOK`, `release_batch_frame`, and `flushOK_of_deferred_checks` to
establish `k.FlushOK`, exact arena preservation, and `Rep` at `k.flushed` once `guarded` restores
`transaction_failed := false`. -/
theorem settle_batch_sound {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    (hinv : Model.Inv k)
    (hact : BatchActive s₀ k g ctr batch s dispatched.val.length)
    (hwait : ∀ d ∈ dispatched.val, ∀ out,
      parse.checkers.Handle.wait d.handle = .ok (.Ok out) →
      WorkerOutcomeOK s₀ g.rows batch out)
    (hcall : parse.Input.settle_batch s dispatched batch = .ok (.Ok (), s')) :
    k.FlushOK ∧ ArenasExtend s₀ s' ∧ ArenasExtend s' s₀ ∧
    s'.jobs.val = [] ∧
    Rep { s' with transaction_failed := false } k.flushed g ctr := by
  sorry

/-- `parse.Input.clique_complete` succeeds (`.Ok ()`) iff `s.clique = none` (no open partial
mutual-definition clique). -/
theorem clique_complete_sound {s : parse.Input}
    (hcall : parse.Input.clique_complete s = .ok (.Ok ())) :
    s.clique = none := by
  unfold parse.Input.clique_complete at hcall
  cases hc : s.clique with
  | none => rfl
  | some clique =>
    exfalso
    simp only [hc] at hcall
    unwind hcall
    all_goals cases Result.ok_injective hcall

/-- Assembling `Model.K.FlushOK` from per-deferred-entry `Model.Checks`: if every unchecked entry
indexed by `deferredIndices k.entries` satisfies `Model.Checks`, then `k.FlushOK` holds. -/
theorem flushOK_of_deferred_checks {k : Model.K}
    (h : ∀ (j idx : Nat) (e : Model.Entry),
      (deferredIndices k.entries)[j]? = some idx →
      k.entries[idx]? = some e →
      Model.Checks e.spelled (k.entries.take idx) e.decl e.rows) :
    k.FlushOK := by
  intro idx e hget hchk
  have hlt : idx < k.entries.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
  have hmem : idx ∈ deferredIndices k.entries := by
    unfold deferredIndices
    rw [List.mem_filterMap]
    refine ⟨⟨idx, hlt⟩, List.mem_finRange _, ?_⟩
    have heq : k.entries[idx]'hlt = e := by
      rw [List.getElem?_eq_getElem hlt] at hget
      exact Option.some.inj hget
    simp [heq, hchk]
  obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hmem
  exact h j idx e (by rw [List.getElem?_eq_getElem hj, hjEq]) hget

/-! ### Top-level flush, checkpoint, and commit simulation theorems (`stateful-layer-plan.md` §3.4) -/

/-- Milestone 4 queued-batch checking contract (`parse.Input.check_queued_with_order`):
runs `dispatch_batch` + `settle_batch` inside `guarded` on a stack-local `parse.Batch`, returns
pooled stores satisfying `StorePoolEntryOK ∧ StorePhysOK`, and on `.Ok ()` proves `k.FlushOK`,
restores `Rep` at `k.flushed`, and empties `s'.jobs`; on `.Err _` (including cold `recheck`),
preserves `IndFailCore`. -/
theorem check_queued_with_order_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {store_budget : Usize × Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hworkers : FlushWorkerContracts s k g)
    (hcall : parse.Input.check_queued_with_order s store_budget use_ns_lex = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () → k.FlushOK ∧ ArenasExtend s' s ∧ Rep s' k.flushed g ctr ∧ s'.jobs.val = []) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- Uniform 3.4 simulation theorem for `parse.Input.flush_with_order`: runs
`transaction_ready`, `check_queued_with_order`, `clique_complete`, and `transaction_result`:
- on `.Ok ()`, establishes `k.FlushOK` (`Model.Step.flush`) and restores `Rep s' k.flushed g ctr`
  with the SAME ghost `g` (preserving `g.rows` and `g.marks` for `checkpoint` and `commit_checkpoint`)
  and `s'.jobs.val = []`;
- on `.Err _`, poisons (`k' = { k with failed := true }`, `Model.Step.flushRefused`) and
  establishes `RepFailed s' k' g' ctr`. -/
theorem flush_with_order_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {use_ns_lex : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hworkers : FlushWorkerContracts s k g)
    (hcall : parse.Input.flush_with_order s use_ns_lex = .ok (r, s')) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-- Uniform 3.4 simulation theorem for `parse.Input.flush` (direct corollary of
`flush_with_order_sim` at `use_ns_lex := false`). -/
theorem flush_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hworkers : FlushWorkerContracts s k g)
    (hcall : parse.Input.flush s = .ok (r, s')) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) :=
  flush_with_order_sim hrep hinv hworkers (by simpa [parse.Input.flush] using hcall)

/-- An unpoisoned, quiescent, clique-complete input flushes successfully to itself with zero
worker dispatch (given that the budget constants `STORE_BASE_BYTES` and `STORE_BYTES` evaluate,
which any prior returning flush witnesses). -/
private theorem flush_quiescent_self {s : parse.Input} {i i1 : Usize}
    (htf : s.transaction_failed = false) (hjobs : s.jobs.val = []) (hcl : s.clique = none)
    (hbase : parse.STORE_BASE_BYTES = .ok i) (hmax : parse.STORE_BYTES = .ok i1) :
    parse.Input.flush s = .ok (.Ok (), s) := by
  unfold parse.Input.flush parse.Input.flush_with_order
  simp only [parse.transaction.Input.transaction_ready, htf, Bool.false_eq_true, ↓reduceIte,
    bind_ok, hbase, hmax]
  simp only [parse.Input.check_queued_with_order, alloc.vec.Vec.is_empty, hjobs,
    List.isEmpty_nil, ↓reduceIte, bind_ok]
  simp [core.result.Result.and_then,
    parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once,
    parse.Input.clique_complete, hcl,
    parse.transaction.Input.transaction_result, core.result.Result.is_err]

/-- Full `checkpoint` simulation (`flush` + `checkpoint_after_flush`) on an unpoisoned input:
- on `.Ok cp`, flushes `k` (`Model.Step.checkpoint`), pushes `m` onto `g.marks`, preserves exact
  arena contents (`ArenasExtend s s' ∧ ArenasExtend s' s`), and advances `ctr` to `cp.owner.val`;
- on `.Err err`, either `flush` poisoned (`RepFailed`) or `checkpoint_after_flush` refused after
  `flush` without poisoning (`Rep` at `k.flushed`). -/
theorem checkpoint_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {tid : TokenId}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hworkers : FlushWorkerContracts s k g)
    (hown : ∀ cp, r = .Ok cp → ctr < cp.owner.val)
    (hcall : parse.transaction.Input.checkpoint s = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ cp, r = .Ok cp →
        ∃ e0,
          let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
          k' = { k.flushed with marks := k.entries.length :: k.marks } ∧
          g' = { g with marks := m :: g.marks } ∧
          Model.Step k .checkpoint .ok k' ∧
          ArenasExtend s' s ∧
          Rep s' k' g' cp.owner.val) ∧
      (∀ err, r = .Err err →
        Model.Step k .checkpoint .err k' ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-- Full `commit_checkpoint` simulation on an owned innermost checkpoint `m` of an unpoisoned
input: combines `owns_checkpoint_iff`, `flush_sim`, `flush_quiescent_self`, and
`rep_commit_checkpoint_ok`. -/
theorem commit_checkpoint_owned_sim {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hinv : Model.Inv { k with marks := cut :: krest })
    (hworkers : FlushWorkerContracts s { k with marks := cut :: krest } ⟨rows, m :: rest⟩)
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        k' = { k.flushed with marks := krest } ∧
        g' = ⟨rows, rest⟩ ∧
        Model.Step { k with marks := cut :: krest } .commit .ok k' ∧
        Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.Step { k with marks := cut :: krest } .commit .err k' ∧
        k'.failed = true ∧ RepFailed s' k' g' ctr) := by
  have hm := hrep.2.2.2.2.1
  have hcur : s.views.current = none := hm.views.current
  have hcall0 := hcall
  unfold parse.transaction.Input.commit_checkpoint at hcall
  obtain ⟨rOwn, hOwn, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨hiff, -⟩ := owns_checkpoint_iff hm hOwn
  have hrOwn : rOwn = .Ok () := hiff.mpr ⟨m, rest, rfl, rfl⟩
  subst hrOwn
  dsimp only at hcall
  have hclMod : (if core.option.Option.is_none m.cp.views.current = true then parse.views.Input.in_module s else Result.ok false) = Result.ok false := by
    split
    · simp [parse.views.Input.in_module, hcur]
    · rfl
  rw [hclMod, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hcall
  obtain ⟨⟨r1, s1⟩, hfl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  dsimp at hcall
  obtain ⟨kFl, gFl, hstepFl, hExt1, hFlOk, hFlErr⟩ := flush_sim hrep hinv hworkers hfl
  cases r1 with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨hkFl, hrf⟩ := hFlErr err rfl
    exact ⟨kFl, gFl, hExt1, (fun h => by cases h), fun _ _ =>
      ⟨by rw [hkFl]; exact .refusedInFlush .commit (Or.inr (Or.inr rfl)),
        by rw [hkFl], hrf⟩⟩
  | Ok u =>
    cases u
    obtain ⟨hkFl, hgFl, _, hjobs1, hrep1⟩ := hFlOk rfl
    have hFlOK : ({ k with marks := cut :: krest } : Model.K).FlushOK := by
      cases hstepFl with
      | flush _ hok => exact hok
    have hfl0 := hfl
    unfold parse.Input.flush parse.Input.flush_with_order at hfl0
    obtain ⟨rTr, hTr, hfl0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hfl0
    have hrTr : rTr = .Ok () := by
      simp only [parse.transaction.Input.transaction_ready, hrep.1, Bool.false_eq_true, ↓reduceIte] at hTr
      exact (Result.ok_injective hTr).symm
    subst hrTr
    dsimp only at hfl0
    obtain ⟨iBase, hBase, hfl0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hfl0
    obtain ⟨iMax, hMax, _⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hfl0
    have hfl1 : parse.Input.flush s1 = .ok (.Ok (), s1) :=
      flush_quiescent_self hrep1.1 hjobs1 hrep1.2.2.2.2.2.1.entry.2 hBase hMax
    have hown1 : parse.transaction.Input.owns_checkpoint s1 m.cp = .ok (.Ok ()) := by
      have hm1 := hrep1.2.2.2.2.1
      unfold parse.transaction.Input.owns_checkpoint at hOwn ⊢
      rw [hm1.transaction, ← hm.transaction]
      exact hOwn
    have hcur1 : s1.views.current = none := hrep1.2.2.2.2.1.views.current
    have hclMod1 : (if core.option.Option.is_none m.cp.views.current = true then parse.views.Input.in_module s1 else Result.ok false) = Result.ok false := by
      split
      · simp [parse.views.Input.in_module, hcur1]
      · rfl
    have hcom1 : parse.transaction.Input.commit_checkpoint s1 m.cp = .ok (r, s') := by
      unfold parse.transaction.Input.commit_checkpoint
      rw [hown1, bind_ok]
      dsimp only
      rw [hclMod1, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hfl1]
      exact hcall
    have hrOk : r = .Ok () := by
      obtain ⟨_, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨_, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨_, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨_, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨_, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases hpar : m.cp.parent.isNone
      · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hcall
        exact (Prod.mk.inj (Result.ok_injective hcall)).1.symm
      · simp only [hpar, ↓reduceIte] at hcall
        obtain ⟨_, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        exact (Prod.mk.inj (Result.ok_injective hcall)).1.symm
    subst hrOk
    have hrep1' : Rep s1 { k.flushed with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr := by
      simpa [hkFl, Model.K.flushed] using hrep1
    obtain ⟨hrep', hExt2⟩ := rep_commit_checkpoint_ok hrep1' hjobs1 hcom1
    exact ⟨{ k.flushed with marks := krest }, ⟨rows, rest⟩, hExt1.trans hExt2,
      fun _ => ⟨rfl, rfl,
        by
          have hst := Model.Step.commit (k := { k with marks := cut :: krest }) hrep.2.1 hFlOK rfl
          simpa [Model.K.flushed] using hst,
        hrep'⟩,
      fun _ h => by cases h⟩

/-! ### Top-level query entry points (`whnf_under`, `infer_under`, `is_def_eq_under`) -/

/-- Uniform 3.4 simulation theorem for `whnf_under`, under the worker contracts of its internal
`flush`: `flush` failure poisons (`RepFailed`);
post-flush refusal leaves `Rep` intact (`k.flushed`); `.Ok res` denotes a term satisfying
`Model.Answers k.flushed.entries (.whnf ps tm n.val) (.term resTm)`. -/
theorem whnf_under_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hworkers : FlushWorkerContracts s k g)
    (hcall : parse.query.Input.whnf_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.Step k (.query (.whnf ps tm n.val)) (.answer (.term resTm)) k' ∧
          Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.Step k (.query q) .err k') ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-- Uniform 3.4 simulation theorem for `infer_under`. -/
theorem infer_under_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hworkers : FlushWorkerContracts s k g)
    (hcall : parse.query.Input.infer_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.Step k (.query (.infer ps tm n.val)) (.answer (.term resTm)) k' ∧
          Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.Step k (.query q) .err k') ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-- Uniform 3.4 simulation theorem for `is_def_eq_under`. -/
theorem is_def_eq_under_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hworkers : FlushWorkerContracts s k g)
    (hcall : parse.query.Input.is_def_eq_under s params a b n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ eq, r = .Ok eq →
        ∃ ps ta tb,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
          Model.Step k (.query (.defEq ps ta tb n.val)) (.answer (.flag eq)) k' ∧
          Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.Step k (.query q) .err k') ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

end Layered.Stateful
