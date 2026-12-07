import Layered.Check.VerifierFrameTheorem
import Layered.Check.WorkerAttempts
import Layered.Check.WorkerEpilogue
import LeapRefinement.Host.DiagnosticMapErr
import Layered.Check.FlushOwner
import Layered.Check.FlushIdle
import Layered.Check.FlushFields
import Layered.Check.PoolReaders
import Layered.Check.JobValidated

/-! Checks accepted by every dispatched worker and the store pool after the batch settles. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
namespace Layered.Check

private theorem worker_checkpoint_eq {a b : term.Terms}
    (nb : b.scope.nodes.base = a.scope.nodes.base) (lb : b.u.levels.base = a.u.levels.base)
    (nt : b.scope.nodes.tail.val = a.scope.nodes.tail.val) (ltail : b.u.levels.tail.val = a.u.levels.tail.val) :
    term.Terms.checkpoint b = term.Terms.checkpoint a := by
  have nt' := alloc.vec.Vec.ext _ _ nt
  have lt' := alloc.vec.Vec.ext _ _ ltail
  simp only [term.Terms.checkpoint, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok,
    verified_arena.Arena.len, nb, lb, nt', lt']

private theorem worker_finish_success {t nextTerms outTerms s saved out pb job rows base}
    (vf : VerifierFrame) (member : job ∈ pb.jobs.val) (entry : SavedStore t pb s)
    (res : KnownResolutions pb.env job.context job.context.known)
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (privateFork : t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true)
    (tails : t.scope.nodes.tail.val = [] ∧ t.scope.«meta».tail.val = [] ∧ t.u.levels.tail.val = [])
    (env : EnvOK t pb.env job.context rows) (closed : DeclsClosed t pb.env)
    (nat : ∀ n, (staticWorld t pb.env job.context job.context.known).authorized n →
      NatReservedOK (staticWorld t pb.env job.context job.context.known))
    (safe : job.decl.unsafe_ = false) (dead : job.context.live = false)
    (bounds : job.decl.ty.val < arenaLen t.scope.nodes ∧ ∀ v, job.value = some v → v.val < arenaLen t.scope.nodes)
    (start : term.Terms.checkpoint t = Result.ok base)
    (jobRun : parse.check_job t pb.env s job = Result.ok (nextTerms, saved, .Ok ()))
    (finish : (outTerms = nextTerms ∧ out = saved ∧ term.Terms.checkpoint nextTerms = Result.ok base) ∨
      (term.Terms.rewind nextTerms base = Result.ok outTerms ∧
        (nbe.Store.release_values saved = Result.ok out ∨ nbe.Store.clear saved = Result.ok out))) :
    StoreOK outTerms.u.levels outTerms.scope ∧ LevelArenaWF outTerms.u.levels ∧ InstOK outTerms ∧
    outTerms.scope.nodes.private = true ∧ outTerms.scope.«meta».private = true ∧ outTerms.u.levels.private = true ∧
    outTerms.scope.nodes.tail.val = [] ∧ outTerms.scope.«meta».tail.val = [] ∧ outTerms.u.levels.tail.val = [] ∧
    term.Terms.checkpoint outTerms = Result.ok base ∧
    (∀ k, arenaCell outTerms.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell outTerms.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell outTerms.u.levels k = arenaCell t.u.levels k) ∧
    out.generation = some job.context.generation ∧ out.verdict_known = job.context.known ∧
    HolderOK t pb.env out.verdict_known out.native ∧
    (∃ G, StoreInv (staticWorld t pb.env job.context job.context.known) G out pb.env ∧
      ∀ lid, G.locals out.context.val lid = none) ∧
    DeclDerivesCert (staticWorld t pb.env job.context job.context.known) job.decl job.value job.theorem := by
  obtain ⟨growth, _, gs, key, hold, ⟨G, inv, empty⟩, cert⟩ := worker_job_success vf member entry res hs hl hi
    privateFork tails env closed nat safe bounds jobRun
  have checkpoint := worker_checkpoint_frame hs hl privateFork tails start growth
    (finish.imp (fun ⟨eq, _, ck⟩ => ⟨eq, ck⟩) And.left)
  obtain ⟨so, lo, io, nb, _, lb, np, mp, lp, nt, mt, lt_, nc, mc, lc⟩ := checkpoint
  have mark := worker_checkpoint_eq nb lb (nt.trans tails.1.symm) (lt_.trans tails.2.2.symm)
  obtain ⟨g, k, receipt, values⟩ := worker_store_at_base hs hl env dead growth.2.1 growth.nodesExt growth.levelsExt
    gs key res hold inv empty (finish.imp (fun ⟨eq, storeEq, _⟩ => ⟨storeEq, eq ▸ nc, eq ▸ lc⟩) And.right)
  exact ⟨so, lo, io, np, mp, lp, nt, mt, lt_, mark.trans start, nc, mc, lc, g, k, receipt, values, cert⟩

private def WorkerStoreAt (t : term.Terms) (pb : parse.PendingBatch) (initial s : nbe.Store) : Prop :=
  s = initial ∨ ∃ job ∈ pb.jobs.val, s.generation = some job.context.generation ∧ s.verdict_known = job.context.known ∧
    HolderOK t pb.env s.verdict_known s.native ∧ ∃ G, StoreInv (staticWorld t pb.env job.context job.context.known) G s pb.env ∧
      ∀ lid, G.locals s.context.val lid = none

private theorem worker_entry_returns {R : Type} (ri : parse.Ranges R)
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F) (a : A),
      parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    {fork initial pb rows ranges res returned lr pan covered flag}
    (vf : VerifierFrame) (saved : SavedStore fork pb initial)
    (hs : StoreOK fork.u.levels fork.scope) (hl : LevelArenaWF fork.u.levels) (hi : InstOK fork)
    (priv : fork.scope.nodes.private = true ∧ fork.scope.«meta».private = true ∧ fork.u.levels.private = true)
    (tails : fork.scope.nodes.tail.val = [] ∧ fork.scope.«meta».tail.val = [] ∧ fork.u.levels.tail.val = [])
    (closed : DeclsClosed fork pb.env)
    (jobFacts : ∀ j ∈ pb.jobs.val, EnvOK fork pb.env j.context rows ∧ KnownResolutions pb.env j.context j.context.known ∧
      j.decl.unsafe_ = false ∧ j.context.live = false ∧
      (∀ n, (staticWorld fork pb.env j.context j.context.known).authorized n → NatReservedOK (staticWorld fork pb.env j.context j.context.known)) ∧
      j.decl.ty.val < arenaLen fork.scope.nodes ∧ ∀ v, j.value = some v → v.val < arenaLen fork.scope.nodes)
    (unique : ∀ j ∈ pb.jobs.val, ∀ k ∈ pb.jobs.val, j.context.generation = k.context.generation → j.context = k.context)
    (run : parse.worker_entry ri fork pb.env initial pb.jobs.slice pb.order.slice ranges pb.store_budget =
      Result.ok ((res, returned, lr, pan, covered), flag)) :
    WorkerStorePost (WorkerStoreAt fork pb initial returned) returned res ∧
      ∀ r ∈ covered.val, ∀ p : Nat, r.1.val ≤ p → p < r.2.val →
        ∃ idx job, pb.order.val[p]? = some idx ∧ pb.jobs.val[idx.val]? = some job ∧
          DeclDerivesCert (staticWorld fork pb.env job.context job.context.known) job.decl job.value job.theorem ∧
          ∃ t₀ t₁, builtins.validate t₀ pb.env job.context job.decl = Result.ok (.Ok (), t₁) := by
  let I := fun (t : term.Terms) (s : nbe.Store) =>
    StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
    (t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true) ∧
    (t.scope.nodes.tail.val = [] ∧ t.scope.«meta».tail.val = [] ∧ t.u.levels.tail.val = []) ∧
    term.Terms.checkpoint t = term.Terms.checkpoint fork ∧
    (∀ k, arenaCell t.scope.nodes k = arenaCell fork.scope.nodes k) ∧
    (∀ k, arenaCell t.scope.«meta» k = arenaCell fork.scope.«meta» k) ∧
    (∀ k, arenaCell t.u.levels k = arenaCell fork.u.levels k) ∧
    SavedStore t pb s ∧ WorkerStoreAt fork pb initial s
  have start : I fork initial := ⟨hs, hl, hi, priv, tails, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, saved, .inl rfl⟩
  have step {t t' s s' job base b b'} (init : I t s) (member : job ∈ pb.jobs.val)
      (ck : term.Terms.checkpoint fork = Result.ok base)
      (one : parse.check_one t pb.env s job base b = Result.ok ((t', s', .Ok ()), b')) :
      I t' s' ∧ DeclDerivesCert (staticWorld fork pb.env job.context job.context.known) job.decl job.value job.theorem ∧
        ∃ t₀ t₁, builtins.validate t₀ pb.env job.context job.decl = Result.ok (.Ok (), t₁) := by
    obtain ⟨st, lv, it, private_, tail, mark, nc, mc, lc, entry, _⟩ := init
    obtain ⟨env, res, safe, dead, nat, ty, value⟩ := jobFacts job member
    have envT := env.grow (arenaExtends_of_cells nc) hl.mem lv.mem (arenaExtends_of_cells lc)
    have world := staticWorld_congr_env_cells (kn := job.context.known) dead env envT nc lc (fun _ => rfl) (fun _ => rfl)
    have length := arenaLen_le_of_extends hs.terms.nodesWF st.terms.nodesWF (arenaExtends_of_cells nc)
    obtain ⟨next, keep, jobRun, finish⟩ := check_one_checkpoint one
    obtain ⟨st', lv', it', np, mp, lp, nt, mt, lt_, ck', nc', mc', lc', gen, key, hold, ⟨G, inv, empty⟩, cert⟩ :=
      worker_finish_success vf member entry res st lv it private_ tail envT (closed.of_cells (funext nc)) (world ▸ nat)
        safe dead ⟨lt_of_lt_of_le ty length, fun v h => lt_of_lt_of_le (value v h) length⟩ (mark.trans ck) jobRun finish
    have nh := arenaExtends_of_cells nc'
    have uh := arenaExtends_of_cells lc'
    have world' := staticWorld_congr_env_cells (kn := job.context.known) dead envT (envT.grow nh lv.mem lv'.mem uh)
      nc' lc' (fun _ => rfl) (fun _ => rfl)
    have holder' := hold.grow nh uh (.refl _) (.refl _) (show RowsKept pb.env pb.env from fun _ d hd => ⟨d,hd,RowKept.refl d⟩)
    have ret := saved_store_of_tag gen (fun k hk eq => unique k hk job member eq) holder' (world' ▸ inv) empty
    have old := hold.grow (arenaExtends_of_cells (fun k => (nc k).symm)) (arenaExtends_of_cells (fun k => (lc k).symm))
      (.refl _) (.refl _) (show RowsKept pb.env pb.env from fun _ d hd => ⟨d,hd,RowKept.refl d⟩)
    exact ⟨⟨st', lv', it', ⟨np,mp,lp⟩, ⟨nt,mt,lt_⟩, ck'.trans ck.symm,
      fun k => (nc' k).trans (nc k), fun k => (mc' k).trans (mc k), fun k => (lc' k).trans (lc k),
      ret, .inr ⟨job,member,gen,key,old,G,world ▸ inv,empty⟩⟩, world ▸ cert, _, check_job_validated jobRun⟩
  obtain ⟨post, cov⟩ := worker_entry_ok ri catchWorker I start (fun _ ck _ _ _ _ _ _ _ init mem one => (step init mem ck one).1) run
  refine ⟨?_, ?_⟩
  · cases res with
    | Err _ => exact post
    | Ok u =>
      cases u
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, last⟩ := post
      exact last
  · intro r hr p lo hi'
    obtain ⟨base, idx, job, _, _, _, _, _, _, init, ck, atPos, inJobs, call⟩ := cov r p hr lo hi'
    exact ⟨idx, job, atPos, inJobs, (step init (List.mem_of_getElem? inJobs) ck call).2⟩


private theorem DeclsClosed.snapshot {a b : term.Terms} {owner reader : env.Environment}
    (h : DeclsClosed a owner) (nodes : ∀ i, arenaCell b.scope.nodes i = arenaCell a.scope.nodes i)
    (decls : reader.decls = owner.decls) (map : reader.name_map = owner.name_map)
    (keys : ∀ i, arenaCell reader.name_keys i = arenaCell owner.name_keys i) : DeclsClosed b reader := by
  obtain ⟨shape, consts, blockMeta, nat, str⟩ := h.of_cells (funext nodes)
  have spells {nm} : Spelled owner nm → Spelled reader nm := by
    simpa only [Spelled, nameGet, decls, map, funext keys] using (id : Spelled owner nm → Spelled owner nm)
  exact ⟨by simpa only [PartialShape, decls] using shape,
    by simpa only [decls] using consts, by simpa only [decls] using blockMeta,
    fun m d hit root mem i k below read nm hm => spells (nat m d (decls ▸ hit) root mem i k below read nm hm),
    fun m d hit root mem i k below read nm hm => spells (str m d (decls ▸ hit) root mem i k below read nm hm)⟩

private theorem settle_map_err {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {t t'}
    (h : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t')) : r = .Ok () ∧ t' = t := by
  cases r with
  | Ok u =>
    rw [Leap.Host.mapErrDiag_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | Err e =>
    rw [Leap.Host.mapErrDiag_err] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h

set_option maxHeartbeats 1500000 in
-- Elaborating the dependent submit frame tuple needs the larger heartbeat budget.
/-- A successful dispatch of the queued jobs fixes what each worker returns when its handle is joined successfully:
the store it was handed, eligible at the dispatching input, or a store a job of the batch left, with keyed receipts and
the values of that job's static world over the dispatched input; and a certificate over the dispatched input for every
job the worker covered. -/
theorem submit_jobs_results
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F) (a : A),
      parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    (arc : ArcBaseGetMutLaw)
    {a b : parse.Input} {rows} {budget : Usize} (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels)
    (hi : InstOK a.t) (tables : FlushNameTablesOK a.env) (entries : ∀ s ∈ a.stores.val, StorePoolEntryOK a rows s)
    (base : HolderOK a.t a.env a.base_verdicts.1 a.base_verdicts.2) (closed : DeclsClosed a.t a.env)
    (jobFacts : ∀ j ∈ a.jobs.val, EnvOK a.t a.env j.context rows ∧ KnownResolutions a.env j.context j.context.known ∧
      j.decl.unsafe_ = false ∧ j.context.live = false ∧ j.context.generation.val ≤ a.generations.val ∧
      (j.context.generation = a.context.generation → j.context = a.context) ∧
      (∀ n, (staticWorld a.t a.env j.context j.context.known).authorized n → NatReservedOK (staticWorld a.t a.env j.context j.context.known)) ∧
      TermClosed a.t j.decl.ty ∧ ∀ v ∈ j.value.toList, TermClosed a.t v)
    (unique : ∀ j ∈ a.jobs.val, ∀ k ∈ a.jobs.val, j.context.generation = k.context.generation → j.context = k.context)
    (submit : a.submit_jobs budget = Result.ok (.Ok (), b)) :
    ∃ pb, b.pending_batch = some pb ∧ pb.jobs.val = a.jobs.val ∧
      ∀ d ∈ b.pending.val, ∀ s lr pan cov, d.handle.wait = Result.ok (.Ok (.Ok (), s, lr, pan, cov)) →
        (StorePoolEntryOK a rows s ∨ ∃ job ∈ pb.jobs.val, s.generation = some job.context.generation ∧
          s.verdict_known = job.context.known ∧ HolderOK b.t pb.env s.verdict_known s.native ∧
          ∃ G, StoreInv (staticWorld b.t pb.env job.context job.context.known) G s pb.env ∧
            ∀ lid, G.locals s.context.val lid = none) ∧
        ∀ r ∈ cov.val, ∀ p : Nat, r.1.val ≤ p → p < r.2.val →
          ∃ idx job, pb.order.val[p]? = some idx ∧ pb.jobs.val[idx.val]? = some job ∧
            DeclDerivesCert (staticWorld b.t b.env job.context job.context.known) job.decl job.value job.theorem ∧
            ∃ t₀ t₁, builtins.validate t₀ pb.env job.context job.decl = Result.ok (.Ok (), t₁) := by
  obtain ⟨pb, tBase, installed, _, sameJobs, pbD, pbM, pbN, pbK, pbEnv, _, _, _, _, bN, bK, _,
    secondEnv, _, _, _, _, _, _, _, _, _, _, _, _, baseN, _, baseL, _, _, bl, _, bnC, _, blC, _, worker⟩ :=
    submit_jobs_ok pool arc (StorePoolEntryOK a rows)
      (fun _ _ clone seed => .inl (seed_pool_with_holder base clone seed)) entries hs hl hi tables submit
  refine ⟨pb, installed, sameJobs, fun d hd s lr pan cov wait => ?_⟩
  obtain ⟨R, ri, fork, initial, ranges, flag, entry, sf, lf, if_, pn, pm, pl, tn, tm, tl, _, _, _,
    cellsN, _, cellsL, call⟩ := worker d hd _ wait
  have nc := fun k => (cellsN k).trans (baseN k)
  have lc := fun k => (cellsL k).trans (baseL k)
  have hn := arenaExtends_of_cells nc
  have hu := arenaExtends_of_cells lc
  have saved := saved_store_of_dispatch entry sameJobs pbD pbN pbK (pbEnv a.t) hl lf nc lc
  have reader {job : parse.Job} (mem : job ∈ pb.jobs.val) :
      EnvOK fork pb.env job.context rows ∧
      staticWorld fork pb.env job.context job.context.known = staticWorld a.t a.env job.context job.context.known := by
    obtain ⟨start, _, _, dead, _⟩ := jobFacts job (sameJobs ▸ mem)
    have end_ := (pbEnv a.t _ _ start).grow hn hl.mem lf.mem hu
    exact ⟨end_, staticWorld_congr_env_cells dead start end_ nc lc pbN pbK⟩
  have dispatched {job : parse.Job} (mem : job ∈ pb.jobs.val) :
      staticWorld b.t b.env job.context job.context.known = staticWorld a.t a.env job.context job.context.known := by
    obtain ⟨start, _, _, dead, _⟩ := jobFacts job (sameJobs ▸ mem)
    exact staticWorld_congr_env_cells dead start (secondEnv _ _ start) bnC blC bN bK
  have bounded {e} (closedTerm : TermClosed a.t e) : e.val < arenaLen fork.scope.nodes := by
    obtain ⟨_, denotes, _⟩ := closedTerm
    obtain ⟨_, cell, _⟩ := rawDenotes_children denotes
    exact arenaCell_some_lt sf.terms.nodesWF (hn _ _ cell)
  obtain ⟨post, coverage⟩ := worker_entry_returns ri catchWorker (verifierFrame_of_base arc) saved sf lf if_ ⟨pn,pm,pl⟩ ⟨tn,tm,tl⟩
    (closed.snapshot nc pbD pbM pbK) (fun j mem => by
      obtain ⟨_, kj, safe, dead, _, _, nat, ty, val⟩ := jobFacts j (sameJobs ▸ mem)
      refine ⟨(reader mem).1, fun i text o ht hv => (resolve_dead _ _ _ _ dead).trans (kj i text o ht hv), safe, dead,
        (reader mem).2 ▸ nat, bounded ty, fun v hv => bounded (val v (by simp [hv]))⟩)
    (fun j hj k hk => unique j (sameJobs ▸ hj) k (sameJobs ▸ hk)) call
  have fb : ∀ k, arenaCell b.t.scope.nodes k = arenaCell fork.scope.nodes k :=
    fun k => (bnC k).trans ((baseN k).symm.trans (cellsN k).symm)
  have fbl : ∀ k, arenaCell b.t.u.levels k = arenaCell fork.u.levels k :=
    fun k => (blC k).trans ((baseL k).symm.trans (cellsL k).symm)
  refine ⟨?_, fun r hr p lo high => ?_⟩
  · rcases post with rfl | ⟨j, mem, gen, vk, holder, G, inv, empty⟩
    · exact .inl entry
    obtain ⟨ea, _, _, dead, _⟩ := jobFacts j (sameJobs ▸ mem)
    have eb : EnvOK b.t pb.env j.context rows :=
      pbEnv b.t _ _ (ea.grow (arenaExtends_of_cells bnC) hl.mem bl.mem (arenaExtends_of_cells blC))
    have world : staticWorld b.t pb.env j.context j.context.known = staticWorld fork pb.env j.context j.context.known :=
      staticWorld_congr_env_cells dead (reader mem).1 eb fb fbl (fun _ => rfl) (fun _ => rfl)
    have holder' := holder.grow (arenaExtends_of_cells fb) (arenaExtends_of_cells fbl) (.refl _) (.refl _)
      (show RowsKept pb.env pb.env from fun _ d hd => ⟨d, hd, RowKept.refl d⟩)
    exact .inr ⟨j, mem, gen, vk, holder', G, world ▸ inv, empty⟩
  · obtain ⟨idx, job, pos, jobAt, cert, valid⟩ := coverage r hr p lo high
    have mem := List.mem_of_getElem? jobAt
    exact ⟨idx, job, pos, jobAt, ((dispatched mem).trans (reader mem).2.symm) ▸ cert, valid⟩

/-- Settling a batch in flight keeps every pooled store or puts back what a joined worker returned, and every job of the
batch was covered by a worker that returned successfully. -/
theorem finish_settles
    (mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {x y : parse.Input} {rows ownerCtx} {pb : parse.PendingBatch} {P : nbe.Store → Prop} {Cert : parse.Job → Prop}
    (hs : StoreOK x.t.u.levels x.t.scope) (hl : LevelArenaWF x.t.u.levels) (hi : InstOK x.t)
    (tables : FlushNameTablesOK x.env) (env : EnvOK x.t x.env ownerCtx rows) (installed : x.pending_batch = some pb)
    (results : ∀ d ∈ x.pending.val, ∀ s lr pan cov, d.handle.wait = Result.ok (.Ok (.Ok (), s, lr, pan, cov)) →
      P s ∧ ∀ r ∈ cov.val, ∀ p : Nat, r.1.val ≤ p → p < r.2.val →
        ∃ idx job, pb.order.val[p]? = some idx ∧ pb.jobs.val[idx.val]? = some job ∧ Cert job)
    (run : x.finish = Result.ok (.Ok (), y)) :
    (∀ s ∈ y.stores.val, s ∈ x.stores.val ∨ P s) ∧ ∀ job ∈ pb.jobs.val, Cert job := by
  refine ⟨?_, fun j mem => ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_, stores⟩ :=
      finish_framing (inp := x) mapErr hs hl hi tables env run
    intro s mem
    rcases stores s mem with remain | ⟨d, hd, _, _, _, join_⟩
    · exact .inl remain
    · exact .inr (results d hd _ _ _ _ join_).1
  · obtain ⟨i, atJob⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨d, hd, _, _, _, _, wait, r, hr, _, _, p, lo, high, idx, atPos, eq⟩ :=
      (finish_ok (inp := x) (fun _ _ _ h => (mapErr _ _ _ h).1) installed run).2.1 i (List.getElem?_eq_some_iff.mp atJob).1
    obtain ⟨idx', j', atPos', atJob', cert⟩ := (results d hd _ _ _ _ wait).2 r hr p lo high
    cases Option.some.inj (atPos'.symm.trans atPos)
    rw [eq, atJob] at atJob'
    cases atJob'
    exact cert

set_option maxHeartbeats 1500000 in
-- Elaborating the dependent submit and settle frame tuples needs the larger heartbeat budget.
/-- A successful flush drains the original jobs with certificates at the final owner and preserves every returned store's invariant, also when a batch is in flight whose workers return stores eligible at the input: its settle adds them to the pool. -/
theorem flush_workers_settling
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F) (a : A),
      parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    (arc : ArcBaseGetMutLaw)
    {a b : parse.Input} {rows ownerCtx} (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (tables : FlushNameTablesOK a.env) (env : EnvOK a.t a.env ownerCtx rows) (returned : ∀ pb, a.pending_batch = some pb → ∀ d ∈ a.pending.val, ∀ s lr pan cov,
      d.handle.wait = Result.ok (.Ok (.Ok (), s, lr, pan, cov)) → StorePoolEntryOK a rows s ∧
        ∀ r ∈ cov.val, ∀ p : Nat, r.1.val ≤ p → p < r.2.val →
          ∃ idx job, pb.order.val[p]? = some idx ∧ pb.jobs.val[idx.val]? = some job)
    (entries : ∀ s ∈ a.stores.val, StorePoolEntryOK a rows s)
    (base : HolderOK a.t a.env a.base_verdicts.1 a.base_verdicts.2) (closed : DeclsClosed a.t a.env)
    (jobFacts : ∀ j ∈ a.jobs.val, EnvOK a.t a.env j.context rows ∧ KnownResolutions a.env j.context j.context.known ∧
      j.decl.unsafe_ = false ∧ j.context.live = false ∧ j.context.generation.val ≤ a.generations.val ∧
      (j.context.generation = a.context.generation → j.context = a.context) ∧
      (∀ n, (staticWorld a.t a.env j.context j.context.known).authorized n → NatReservedOK (staticWorld a.t a.env j.context j.context.known)) ∧
      TermClosed a.t j.decl.ty ∧ ∀ v ∈ j.value.toList, TermClosed a.t v)
    (unique : ∀ j ∈ a.jobs.val, ∀ k ∈ a.jobs.val, j.context.generation = k.context.generation → j.context = k.context)
    (run : a.flush = Result.ok (.Ok (), b)) :
    (∀ s ∈ b.stores.val, StorePoolEntryOK b rows s) ∧
      ∀ job ∈ a.jobs.val, DeclDerivesCert (staticWorld b.t b.env job.context job.context.known) job.decl job.value job.theorem := by
  have mapErr := fun r t out h => @settle_map_err r t out h
  obtain ⟨_, _, emptyJobs, _, noBatch, frameAB⟩ := flush_owner_frame pool arc mapErr hs hl hi tables env run
  have resetB := (flush_verdict_fields mapErr run).1
  obtain ⟨_, _, _, _, _, _, _, _, a1, second, before, mid, after⟩ := flush_ok (fun _ _ _ h => (mapErr _ _ _ h).1) run
  -- The first settle: the returned stores join the pool, which stays valid at the settled input.
  have f1 := finish_owner_frame mapErr hs hl hi tables env before
  have fields := finish_success_fields mapErr before
  have reset1 : a1.context_reset = a.context_reset := by rw [fields]
  have jobs1 : a1.jobs = a.jobs := by rw [fields]
  have bv1 : a1.base_verdicts = a.base_verdicts := by rw [fields]
  have batch1 : a1.pending_batch = none := (finish_framing mapErr hs hl hi tables env before).2.1
  have frame : FlushOwnerFrame a1 b rows ownerCtx := frameAB.cancel f1
  have reset : b.context_reset = a1.context_reset := resetB.trans reset1.symm
  have hl1 := f1.levelsWF
  have entries1 : ∀ s ∈ a1.stores.val, StorePoolEntryOK a1 rows s := by
    intro s mem
    refine f1.pool_entry_keep hl reset1 jobs1 batch1 ?_
    cases hpb : a.pending_batch with
    | none =>
      obtain ⟨-, rfl⟩ := finish_without_batch_eq mapErr hpb before
      exact entries s mem
    | some pb =>
      obtain ⟨stores, -⟩ := finish_settles mapErr (P := StorePoolEntryOK a rows) (Cert := fun _ => True)
        hs hl hi tables env hpb (fun d hd s lr pan cov w => by
          obtain ⟨entry, cover⟩ := returned pb hpb d hd s lr pan cov w
          refine ⟨entry, fun r hr p lo up => ?_⟩
          obtain ⟨idx, job, o, j⟩ := cover r hr p lo up
          exact ⟨idx, job, o, j, trivial⟩) before
      exact (stores s mem).elim (entries s) id
  have rk1 : RowsKept a.env a1.env := fun _ d hd => ⟨d, by rw [f1.decls]; exact hd, RowKept.refl d⟩
  have base1 : HolderOK a1.t a1.env a1.base_verdicts.1 a1.base_verdicts.2 := by
    rw [bv1]
    exact base.grow (arenaExtends_of_cells f1.nodes) (arenaExtends_of_cells f1.levels)
      (IndexExtends.of_extends (arenaExtends_of_cells f1.keys)) (IndexExtends.of_extends (arenaExtends_of_cells f1.names)) rk1
  have closed1 : DeclsClosed a1.t a1.env := closed.snapshot f1.nodes f1.decls f1.nameMap f1.keys
  have cellsN : arenaCell a1.t.scope.nodes = arenaCell a.t.scope.nodes := funext f1.nodes
  have jobFacts1 : ∀ j ∈ a1.jobs.val, EnvOK a1.t a1.env j.context rows ∧ KnownResolutions a1.env j.context j.context.known ∧
      j.decl.unsafe_ = false ∧ j.context.live = false ∧ j.context.generation.val ≤ a1.generations.val ∧
      (j.context.generation = a1.context.generation → j.context = a1.context) ∧
      (∀ n, (staticWorld a1.t a1.env j.context j.context.known).authorized n → NatReservedOK (staticWorld a1.t a1.env j.context j.context.known)) ∧
      TermClosed a1.t j.decl.ty ∧ ∀ v ∈ j.value.toList, TermClosed a1.t v := by
    intro j mem
    rw [jobs1] at mem
    obtain ⟨ej, known, safe, dead, bound, agrees, reserved, ty, vals⟩ := jobFacts j mem
    have ej1 := f1.reader ej hl
    have world := staticWorld_congr_env_cells (kn := j.context.known) dead ej ej1 f1.nodes f1.levels f1.names f1.keys
    refine ⟨ej1, fun i text o ht ho => (resolve_dead a.env a1.env j.context text dead).trans (known i text o ht ho), safe,
      dead, f1.generations ▸ bound, fun eq => ?_, ?_, ?_, fun v hv => ?_⟩
    · rw [f1.context] at eq ⊢
      exact agrees eq
    · rw [world]
      exact reserved
    · unfold TermClosed
      rw [cellsN]
      exact ty
    · unfold TermClosed
      rw [cellsN]
      exact vals v hv
  have unique1 : ∀ j ∈ a1.jobs.val, ∀ k ∈ a1.jobs.val, j.context.generation = k.context.generation → j.context = k.context := by
    rw [jobs1]
    exact unique
  rcases mid with ⟨empty, rfl⟩ | ⟨_, budget, _, submit⟩
  · have endEq := (finish_without_batch_eq mapErr batch1 after).2
    subst b
    exact ⟨entries1, fun job member => by rw [← jobs1, empty] at member; cases member⟩
  obtain ⟨pb, _, installed, _, sameJobs, pbD, _, pbN, pbK, pbEnv, _, _, _, _, bN, bK, secondTables,
    secondEnv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, secondStore, secondLevels, secondInst,
    snC, _, slC, remaining, _⟩ := submit_jobs_ok (inp := {a1 with transaction_failed := true})
      (inp' := {second with transaction_failed := true}) pool arc (StorePoolEntryOK a1 rows)
      (fun _ _ clone seed => .inl (seed_pool_with_holder base1 clone seed)) entries1 f1.store hl1 f1.inst f1.tables submit
  obtain ⟨pb', installed', -, results⟩ := submit_jobs_results pool catchWorker arc
    (a := {a1 with transaction_failed := true}) (b := {second with transaction_failed := true}) f1.store hl1 f1.inst f1.tables
    (fun s mem => (entries1 s mem).reframe rfl rfl rfl rfl id rfl rfl) base1 closed1 jobFacts1 unique1 submit
  cases Option.some.inj (installed'.symm.trans installed)
  have kept (s) (entry : StorePoolEntryOK a1 rows s) := frame.pool_entry hl1 reset emptyJobs noBatch entry
  have toFinal {s : nbe.Store} (ret : StorePoolEntryOK {a1 with transaction_failed := true} rows s ∨
      ∃ job ∈ pb.jobs.val, s.generation = some job.context.generation ∧ s.verdict_known = job.context.known ∧
        HolderOK second.t pb.env s.verdict_known s.native ∧
        ∃ G, StoreInv (staticWorld second.t pb.env job.context job.context.known) G s pb.env ∧
          ∀ lid, G.locals s.context.val lid = none) : StorePoolEntryOK b rows s := by
    rcases ret with entry | ⟨j, mem, gen, _, holder, G, inv, empty⟩
    · exact kept _ (entry.reframe rfl rfl rfl rfl id rfl rfl)
    obtain ⟨ej, known, _, dead, bound, agrees, _⟩ := jobFacts1 j (sameJobs ▸ mem)
    have toB {α : Type} {x y z : verified_arena.Arena α}
        (xz : ∀ k, arenaCell x k = arenaCell z k) (yz : ∀ k, arenaCell y k = arenaCell z k) : ArenaExtends y x :=
      arenaExtends_of_cells (fun k => (xz k).trans (yz k).symm)
    have holder' := holder.grow (toB frame.nodes snC) (toB frame.levels slC)
      (IndexExtends.of_extends (toB frame.keys pbK)) (IndexExtends.of_extends (toB frame.names pbN))
      (show RowsKept pb.env b.env from fun _ d hd => ⟨d, by rw [frame.decls, ← pbD]; exact hd, RowKept.refl d⟩)
    have ef := frame.reader ej hl1
    have es : EnvOK second.t pb.env j.context rows :=
      pbEnv second.t _ _ (ej.grow (arenaExtends_of_cells snC) hl1.mem secondLevels.mem (arenaExtends_of_cells slC))
    have world : staticWorld b.t b.env j.context j.context.known = staticWorld second.t pb.env j.context j.context.known :=
      (staticWorld_congr_env_cells dead ej ef frame.nodes frame.levels frame.names frame.keys).trans
        (staticWorld_congr_env_cells dead ej es snC slC pbN pbK).symm
    exact .of_finished_job gen dead (frame.generations ▸ bound)
      (fun _ eq => (agrees (eq.trans (congrArg synthetic.Context.generation frame.context))).trans frame.context.symm)
      emptyJobs noBatch holder' (fun slot text hm => (resolve_dead _ _ _ _ dead).trans (known.knownOK slot text hm))
      ef (world ▸ storeInv_of_rows_extend inv es ef (fun _ _ h => h)) empty
  obtain ⟨stores, certs⟩ := finish_settles mapErr (x := second) secondStore secondLevels secondInst secondTables
    (secondEnv _ _ f1.envOK) installed results after
  refine ⟨fun s mem => (stores s mem).elim (fun remain => kept s (remaining s remain)) toFinal, fun j mem => ?_⟩
  rw [← jobs1] at mem
  have inBatch : j ∈ pb.jobs.val := sameJobs ▸ mem
  obtain ⟨ej, _, _, dead, _⟩ := jobFacts1 j mem
  have world : staticWorld b.t b.env j.context j.context.known = staticWorld second.t second.env j.context j.context.known :=
    (staticWorld_congr_env_cells dead ej (frame.reader ej hl1) frame.nodes frame.levels frame.names frame.keys).trans
      (staticWorld_congr_env_cells dead ej (secondEnv _ _ ej) snC slC bN bK).symm
  exact world ▸ (certs j inBatch).1

/-- A flush of an input with no batch in flight leaves a valid pool and certifies the queued jobs. -/
theorem flush_workers
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F) (a : A),
      parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    (arc : ArcBaseGetMutLaw)
    {a b : parse.Input} {rows ownerCtx} (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (tables : FlushNameTablesOK a.env) (env : EnvOK a.t a.env ownerCtx rows) (batch : a.pending_batch = none)
    (entries : ∀ s ∈ a.stores.val, StorePoolEntryOK a rows s)
    (base : HolderOK a.t a.env a.base_verdicts.1 a.base_verdicts.2) (closed : DeclsClosed a.t a.env)
    (jobFacts : ∀ j ∈ a.jobs.val, EnvOK a.t a.env j.context rows ∧ KnownResolutions a.env j.context j.context.known ∧
      j.decl.unsafe_ = false ∧ j.context.live = false ∧ j.context.generation.val ≤ a.generations.val ∧
      (j.context.generation = a.context.generation → j.context = a.context) ∧
      (∀ n, (staticWorld a.t a.env j.context j.context.known).authorized n → NatReservedOK (staticWorld a.t a.env j.context j.context.known)) ∧
      TermClosed a.t j.decl.ty ∧ ∀ v ∈ j.value.toList, TermClosed a.t v)
    (unique : ∀ j ∈ a.jobs.val, ∀ k ∈ a.jobs.val, j.context.generation = k.context.generation → j.context = k.context)
    (run : a.flush = Result.ok (.Ok (), b)) :
    (∀ s ∈ b.stores.val, StorePoolEntryOK b rows s) ∧
      ∀ job ∈ a.jobs.val, DeclDerivesCert (staticWorld b.t b.env job.context job.context.known) job.decl job.value job.theorem :=
  flush_workers_settling pool catchWorker arc hs hl hi tables env (fun _ h => by rw [batch] at h; cases h) entries base
    closed jobFacts unique run

end Layered.Check
