import Layered.Session.Reach
import Layered.Check.DispatchReturned
import Layered.Session.JobReady
import Layered.Session.ReachFlush

/-! A successful dispatch from a settled input establishes the pending batch's reach. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

set_option maxHeartbeats 1000000 in
-- Destructuring the dispatch frame tuple needs the larger heartbeat budget.
/-- A successful dispatch of an input's queued jobs, with no batch in flight, records the batch: the dispatch call
itself, its snapshot's closure and name tables, the jobs in queue order, the dispatching input's core, slots and pool,
what each worker returns (`submit_jobs_results`), and every store's receipts at the dispatch terms and snapshot. -/
theorem BatchReach.ofDispatch
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F)
      (a : A), parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    (arc : ArcGetMutLaw)
    {H : HistoryCut} {Q : List SubmittedRecord} {a b : parse.Input} {budget : Usize}
    {rows₀ : U32 → Option env.Decl} {k₀ : Nat} {mid : List JobSlot}
    (core : InputCore a rows₀ k₀) (jobOf : ∀ s ∈ mid, JobOf H Q a rows₀ s) (waiting : a.jobs.val = mid.map (·.job))
    (cut : CutReach H Q a) (cat : PhysicalCatalogueEq a (cutInstalledEntries (H.appendSubmitted Q)))
    (entries : ∀ st ∈ a.stores.val, StorePoolEntryOK a rows₀ st)
    (base : HolderOK a.t a.env a.base_verdicts.1 a.base_verdicts.2) (closed : DeclsClosed a.t a.env)
    (jobFacts : ∀ j ∈ a.jobs.val, EnvOK a.t a.env j.context rows₀ ∧ KnownResolutions a.env j.context j.context.known ∧
      j.decl.unsafe_ = false ∧ j.context.live = false ∧ j.context.generation.val ≤ a.generations.val ∧
      (j.context.generation = a.context.generation → j.context = a.context) ∧
      (∀ n, (staticWorld a.t a.env j.context j.context.known).authorized n → NatReservedOK (staticWorld a.t a.env j.context j.context.known)) ∧
      TermClosed a.t j.decl.ty ∧ ∀ v ∈ j.value.toList, TermClosed a.t v)
    (unique : ∀ j ∈ a.jobs.val, ∀ k ∈ a.jobs.val, j.context.generation = k.context.generation → j.context = k.context)
    (run : a.submit_jobs budget = Result.ok (.Ok (), b)) :
    ∃ pb, b.pending_batch = some pb ∧ BatchReach H Q b ⟨a, b, budget, pb⟩ mid := by
  obtain ⟨pb', installed', -, results⟩ := submit_jobs_results pool catchWorker arc.base core.store core.levels
    core.inst core.keys.tables.flush entries base closed jobFacts unique run
  obtain ⟨pb, -, installed, -, sameJobs, pbD, pbM, pbN, pbK, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bnC, -, blC, remaining, -⟩ :=
    submit_jobs_ok pool arc.base (StorePoolEntryOK a rows₀)
      (fun _ _ clone seed => .inl (seed_pool_with_holder base clone seed)) entries core.store core.levels core.inst
      core.keys.tables.flush run
  obtain rfl : pb' = pb := Option.some.inj (installed'.symm.trans installed)
  have rk : RowsKept a.env pb'.env := fun _ d hd => ⟨d, by rw [lookupDeclInMap, pbD]; exact hd, RowKept.refl d⟩
  have toBatch : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK a.t a.env k vs → HolderOK b.t pb'.env k vs :=
    fun h => h.grow (arenaExtends_of_cells bnC) (arenaExtends_of_cells blC)
      (IndexExtends.of_extends (arenaExtends_of_cells pbK)) (IndexExtends.of_extends (arenaExtends_of_cells pbN)) rk
  refine ⟨pb', installed,
    { call := run
      origin := closed.snapshot bnC pbD pbM pbK
      display := submit_jobs_batch_tables core.keys.tables.1 core.keys.tables.2.1 arc.base core.keys.tables.flush run
        installed
      batch := ⟨installed, installed, rfl⟩
      jobs := by rw [sameJobs, waiting]
      entry := ⟨rows₀, k₀, core, jobOf, ⟨Q, List.prefix_refl Q,
        fun s hs => (List.getElem?_eq_some_iff.mp (jobOf s hs).slot).1, cut, cat⟩, entries, remaining,
        fun d hd s lr pan cov wait =>
        (results d hd s lr pan cov wait).2⟩
      terms := ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
      names := ⟨List.prefix_refl _, List.prefix_refl _⟩
      kept := fun _ _ h => h
      verdicts := fun s hs => toBatch (entries s hs).holder
      poolAtBatch := fun s hs => toBatch (remaining s hs).holder }⟩

set_option maxHeartbeats 1000000 in
-- Destructuring the dispatch frame tuple needs the larger heartbeat budget.
/-- A slot of a batch whose worker returned a certificate and a validation is a joined job in the worker's world: the
dispatch's terms and snapshot. Its readiness is `JobOf.ready` at the dispatching input, whose static world and capture
are the worker's (`submit_jobs_ok`); its name is not a reserved constant's (`constNameOK_of_validate`). -/
theorem BatchReach.joined
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (arc : ArcGetMutLaw) {H : HistoryCut} {Q : List SubmittedRecord} {inp : parse.Input} {b : DispatchGhost}
    {mid : List JobSlot} (hb : BatchReach H Q inp b mid) {s : JobSlot} (hs : s ∈ mid)
    (cert : DeclDerivesCert (staticWorld b.post.t b.post.env s.job.context s.job.context.known) s.job.decl s.job.value
      s.job.theorem)
    (valid : ∃ t₀ t₁, builtins.validate t₀ b.pb.env s.job.context s.job.decl = Result.ok (.Ok (), t₁)) :
    JoinedOK H Q
      { toJobSlot := s, t := b.post.t, ev := b.pb.env,
        Wp := staticWorld b.post.t b.pb.env s.job.context s.job.context.known,
        g := cutGen (v (H.appendSubmitted (Q.take s.idx))) (captureCheck b.post.t b.pb.env),
        capture := captureCheck b.post.t b.pb.env } := by
  obtain ⟨rows₀, k₀, core, jobOf, ⟨Q₀, hpre, hlt, cut, cat⟩, -, -, -⟩ := hb.entry
  have hj₀ := (jobOf s hs).prefix hpre (hlt s hs)
  obtain ⟨pb, -, installed, -, -, pbD, pbM, pbN, pbK, pbEnv, -, -, -, -, bN, bK, -, envStep, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    sOK, lOK, iOK, bnC, -, blC, -, -⟩ :=
    submit_jobs_ok pool arc.base (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => trivial) core.store core.levels
      core.inst core.keys.tables.flush hb.call
  obtain rfl : pb = b.pb := Option.some.inj (installed.symm.trans hb.batch.1)
  have dead := hj₀.dead.1
  have envPb : EnvOK b.post.t b.pb.env s.job.context rows₀ :=
    pbEnv _ _ _ (hj₀.env.grow (arenaExtends_of_cells bnC) core.levels.mem lOK.mem (arenaExtends_of_cells blC))
  have envPost := envStep _ _ hj₀.env
  have worldPre : staticWorld b.post.t b.pb.env s.job.context s.job.context.known =
      staticWorld b.pre.t b.pre.env s.job.context s.job.context.known :=
    staticWorld_congr_env_cells dead hj₀.env envPb bnC blC pbN pbK
  have worldPost : staticWorld b.post.t b.pb.env s.job.context s.job.context.known =
      staticWorld b.post.t b.post.env s.job.context s.job.context.known :=
    staticWorld_congr_env_cells dead envPost envPb (fun _ => rfl) (fun _ => rfl)
      (fun k => (pbN k).trans (bN k).symm) (fun k => (pbK k).trans (bK k).symm)
  have len : ∀ {α : Type} {x y : verified_arena.Arena α}, InMemoryArenaWF x → InMemoryArenaWF y →
      (∀ k, arenaCell y k = arenaCell x k) → arenaLen y = arenaLen x := fun wx wy cells =>
    Nat.le_antisymm (arenaLen_le_of_extends wy wx (arenaExtends_of_cells fun k => (cells k).symm))
      (arenaLen_le_of_extends wx wy (arenaExtends_of_cells cells))
  have capture : captureCheck b.post.t b.pb.env = captureArenas b.pre := by
    unfold captureCheck captureArenas
    rw [len core.keys.tables.2.1 hb.display.2.1 pbK, len core.levels.mem lOK.mem blC,
      len core.store.terms.nodesWF sOK.terms.nodesWF bnC, funext pbK, funext blC, funext bnC]
  have htake : Q₀.take s.idx = Q.take s.idx := by
    obtain ⟨tail, rfl⟩ := hpre
    exact (List.take_append_of_le_length (Nat.le_of_lt (hlt s hs))).symm
  have ready := JobOf.ready cut cat core.keys hj₀
  rw [htake, ← capture, ← worldPre] at ready
  obtain ⟨t₀, t₁, hv⟩ := valid
  refine
    { world := rfl
      captured := rfl
      wf := ⟨sOK, lOK, iOK⟩
      env := ⟨rows₀, envPb⟩
      display := hb.display
      known := fun i text o ht ho => (resolve_dead b.pre.env b.pb.env _ text dead).trans (hj₀.known i text o ht ho)
      validated := ⟨t₀, t₁, hv⟩
      «name» := constNameOK_of_validate core.keys.tables hb.display.1 pbN (hj₀.kind cut) hv
        fun k nm hd => keyDenotes_of_decode (decodeName_mono index (hj₀.preCells cut) ((decodeName_eq_some index).mpr hd))
      cert := by rw [worldPost]; exact cert
      ready := ready }

/-- The joined job a slot of a settled batch becomes: the worker's terms and snapshot, the predecessor cut's
generation context. -/
noncomputable def joinedOf (H : HistoryCut) (Q : List SubmittedRecord) (b : DispatchGhost) (s : JobSlot) : JoinedJob :=
  { toJobSlot := s, t := b.post.t, ev := b.pb.env,
    Wp := staticWorld b.post.t b.pb.env s.job.context s.job.context.known,
    g := cutGen (v (H.appendSubmitted (Q.take s.idx))) (captureCheck b.post.t b.pb.env),
    capture := captureCheck b.post.t b.pb.env }

/-- Settling a batch in flight joins every slot of it: each was covered by a worker that returned a certificate and a
validation (`DispatchResults`, `finish_settles`). -/
theorem InputReady.settleJoined
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (arc : ArcGetMutLaw) {fullInd : Bool} {ij : InputJournal} {inp first : parse.Input} {d : ReachData}
    {b : DispatchGhost} (hr : InputReady fullInd ij inp d) (hcore : InputCore inp d.rows d.frames.length)
    (hb : d.batch = some b) (fin : inp.finish = Result.ok (.Ok (), first)) :
    ∀ s ∈ d.mid, JoinedOK ij.H ij.Q (joinedOf ij.H ij.Q b s) := by
  have bb := hr.batch
  rw [hb] at bb
  obtain ⟨rows₀, k₀, -, -, -, -, -, results⟩ := bb.entry
  have mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t := fun _ _ _ e => flush_map_err e
  obtain ⟨-, certs⟩ := finish_settles mapErr (P := fun _ => True)
    (Cert := fun job => DeclDerivesCert (staticWorld b.post.t b.post.env job.context job.context.known) job.decl
      job.value job.theorem ∧ ∃ t₀ t₁, builtins.validate t₀ b.pb.env job.context job.decl = Result.ok (.Ok (), t₁))
    hcore.store hcore.levels hcore.inst hcore.keys.tables.flush hr.live bb.batch.2.1
    (fun dd hd s lr pan cov wait => ⟨trivial, fun r hr' q lo up => by
      obtain ⟨idx, job, o, j, cert, valid⟩ := results dd (bb.batch.2.2 ▸ hd) s lr pan cov wait r hr' q lo up
      exact ⟨idx, job, o, j, cert, valid⟩⟩) fin
  intro s hs
  have mem : s.job ∈ b.pb.jobs.val := by rw [bb.jobs]; exact List.mem_map_of_mem hs
  obtain ⟨cert, valid⟩ := certs s.job mem
  exact bb.joined pool arc hs cert valid

end Layered.Session
