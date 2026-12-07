import Layered.Check.FlushFrames

/-! # The input fields a successful flush writes -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- Settlement writes only the joined terms, retired environment, queues, pool and release bit. -/
theorem finish_success_fields
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} (h : inp.finish = Result.ok (.Ok (), inp')) :
    inp' = { inp with
      t := inp'.t, env := inp'.env, pending := inp'.pending,
      pending_batch := inp'.pending_batch, stores := inp'.stores,
      large_checking_release := inp'.large_checking_release } := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, self1⟩, hset, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨o1, _, hset⟩ := bind_eq_ok hset
  obtain ⟨iLen, _, hset⟩ := bind_eq_ok hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  obtain ⟨iter, hiter, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
    | some batch2 =>
      obtain ⟨self3, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        cases inp.pending_batch with
        | none =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, hit1, hmatch⟩ := bind_eq_ok hmatch
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    have hmInj := Result.ok_injective hmatch
    simp only [Prod.mk.injEq] at hmInj
    obtain ⟨rfl, rfl, -⟩ := hmInj
    cases hpb : inp.pending_batch with
    | none =>
      rw [hpb] at hset
      obtain ⟨⟨_, _⟩, -, hset⟩ := bind_eq_ok hset
      cases (Prod.mk.inj (Result.ok_injective hset)).2
      rfl
    | some batch =>
      rw [hpb] at hset
      obtain ⟨released, release, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨_, _⟩, -, hset⟩ := bind_eq_ok hset
      cases (Prod.mk.inj (Result.ok_injective hset)).2
      unfold parse.Input.release_batch at release
      simp only [core.mem.drop, bind_ok] at release
      obtain ⟨_, -, release⟩ := bind_eq_ok release
      cases Result.ok_injective release
      rfl

/-- Retiring a snapshot keeps the synthetic install counter. -/
theorem retire_snapshot_installs {ev ev' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot ev lease = Result.ok ev') :
    ev'.synthetic_installs = ev.synthetic_installs := by
  unfold env.Environment.retire_snapshot at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

/-- Taking a checking snapshot keeps the synthetic install counter. -/
theorem snapshot_for_checking_installs {ev : env.Environment} {p}
    (h : env.Environment.snapshot_for_checking ev = Result.ok p) : p.2.synthetic_installs = ev.synthetic_installs := by
  unfold env.Environment.snapshot_for_checking at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

/-- Settlement keeps the synthetic install counter. -/
theorem finish_installs
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} (h : inp.finish = Result.ok (.Ok (), inp')) :
    inp'.env.synthetic_installs = inp.env.synthetic_installs := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, self1⟩, hset, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨o1, _, hset⟩ := bind_eq_ok hset
  obtain ⟨iLen, _, hset⟩ := bind_eq_ok hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  obtain ⟨iter, hiter, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
    | some batch2 =>
      obtain ⟨self3, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        cases inp.pending_batch with
        | none =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, hit1, hmatch⟩ := bind_eq_ok hmatch
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    have hmInj := Result.ok_injective hmatch
    simp only [Prod.mk.injEq] at hmInj
    obtain ⟨rfl, rfl, -⟩ := hmInj
    cases hpb : inp.pending_batch with
    | none =>
      rw [hpb] at hset
      obtain ⟨⟨_, _⟩, -, hset⟩ := bind_eq_ok hset
      cases (Prod.mk.inj (Result.ok_injective hset)).2
      rfl
    | some batch =>
      rw [hpb] at hset
      obtain ⟨released, release, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨_, _⟩, -, hset⟩ := bind_eq_ok hset
      cases (Prod.mk.inj (Result.ok_injective hset)).2
      unfold parse.Input.release_batch at release
      simp only [core.mem.drop, bind_ok] at release
      obtain ⟨e', hret, release⟩ := bind_eq_ok release
      cases Result.ok_injective release
      exact retire_snapshot_installs hret


private theorem dispatch_success_fields {W Work : Type}
    (once : core.ops.function.FnOnce W Unit (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (make : core.ops.function.FnMut Work (Usize × term.Terms × nbe.Store) W) :
    ∀ iter (a b : parse.Input) work pending done_,
      parse.Input.dispatch_loop once make iter a work pending = Result.ok (.Ok done_, b) →
      b = { a with t := b.t, stores := b.stores } := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter a b work pending done_ run
  beta_reduce at run
  obtain ⟨⟨o, iter'⟩, -, run⟩ := bind_eq_ok run
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective run)).2; rfl
  | some wid =>
    obtain ⟨⟨⟨_, _⟩, t'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, rest⟩, pop, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, work'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨handle, -, run⟩ := bind_eq_ok run
    cases handle with
    | Err _ =>
      iterate 3 obtain ⟨_, -, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok _ =>
      obtain ⟨pending', -, run⟩ := bind_eq_ok run
      rw [(pooled_store_frame pop).1] at run
      exact ih iter' { a with t := t', stores := rest.stores } b work' pending' done_ run

private def flushReaderFields (inp : parse.Input) :=
  (inp.context_reset, inp.base_verdicts, inp.recording_deps, inp.dependencies, inp.string_package,
    inp.context_source,
    (inp.dependency_undo, inp.defer_submit, inp.names, inp.levels, inp.exprs, inp.root, inp.clique))

private theorem submit_jobs_reader_fields {a b : parse.Input} {budget}
    (run : a.submit_jobs budget = Result.ok (.Ok (), b)) :
    flushReaderFields b = flushReaderFields a := by
  unfold parse.Input.submit_jobs at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at run
  iterate 5 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨owner, dispatched⟩, dispatch, run⟩ := bind_eq_ok run
  cases dispatched with
  | Err _ =>
    iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    split at dispatch
    · obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      have fields := dispatch_success_fields _ _ _ _ _ _ _ _ launch
      have projected := congrArg flushReaderFields fields
      exact projected
    · iterate 2 obtain ⟨_, -, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      have fields := dispatch_success_fields _ _ _ _ _ _ _ _ launch
      have projected := congrArg flushReaderFields fields
      exact projected

/-- A dispatch keeps whether a context reset is pending. -/
theorem submit_jobs_context_reset {a b : parse.Input} {budget}
    (run : a.submit_jobs budget = Result.ok (.Ok (), b)) : b.context_reset = a.context_reset :=
  congrArg Prod.fst (submit_jobs_reader_fields run)

private theorem submit_jobs_installs {a b : parse.Input} {budget}
    (run : a.submit_jobs budget = Result.ok (.Ok (), b)) :
    b.env.synthetic_installs = a.env.synthetic_installs := by
  unfold parse.Input.submit_jobs at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨p, hsnap, run⟩ := bind_eq_ok run
  have hs := snapshot_for_checking_installs hsnap
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨owner, dispatched⟩, dispatch, run⟩ := bind_eq_ok run
  cases dispatched with
  | Err _ =>
    iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    split at dispatch
    · obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      have fields := dispatch_success_fields _ _ _ _ _ _ _ _ launch
      rw [fields]
      exact hs
    · iterate 2 obtain ⟨_, -, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      have fields := dispatch_success_fields _ _ _ _ _ _ _ _ launch
      rw [fields]
      exact hs

private theorem flush_reader_fields
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    flushReaderFields b = flushReaderFields a := by
  obtain ⟨-, -, -, -, -, -, -, -, first, second, before, mid, after⟩ :=
    flush_ok (fun r t t' h => (mapErr r t t' h).1) run
  have f := finish_success_fields mapErr before
  have g := finish_success_fields mapErr after
  have kept : flushReaderFields second = flushReaderFields first := by
    rcases mid with ⟨-, rfl⟩ | ⟨-, _, -, submit⟩
    · rfl
    · exact submit_jobs_reader_fields (a := { first with transaction_failed := true })
        (b := { second with transaction_failed := true }) submit
  have left := congrArg flushReaderFields f
  have right := congrArg flushReaderFields g
  exact right.trans (kept.trans left)

/-- Successful dispatch and settlement keep the outstanding context reset and the base verdict map. -/
theorem flush_verdict_fields
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    b.context_reset = a.context_reset ∧ b.base_verdicts = a.base_verdicts := by
  have eq := flush_reader_fields mapErr run
  exact ⟨congrArg Prod.fst eq, congrArg (fun x => x.2.1) eq⟩

/-- Flush preserves the recording mode, the plain dependency marks and the checked string-package flag. -/
theorem flush_literal_fields
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    b.recording_deps = a.recording_deps ∧ b.dependencies = a.dependencies ∧ b.string_package = a.string_package := by
  have eq := flush_reader_fields mapErr run
  exact ⟨congrArg (fun x => x.2.2.1) eq, congrArg (fun x => x.2.2.2.1) eq, congrArg (fun x => x.2.2.2.2.1) eq⟩

/-- A successful submission keeps the checked string-package flag. -/
theorem submit_literal_flag
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} {budget : Usize} (run : a.submit budget = Result.ok (.Ok (), b)) :
    b.string_package = a.string_package := by
  obtain ⟨inp1, before, -, -, -, rest⟩ := submit_ok (fun r t t' h => (mapErr r t t' h).1) run
  have f0 := congrArg parse.Input.string_package (finish_success_fields mapErr before)
  have f : inp1.string_package = a.string_package := f0
  rcases rest with ⟨-, rfl⟩ | ⟨-, sub, -⟩
  · exact f
  · exact (congrArg (fun x => x.2.2.2.2.1) (submit_jobs_reader_fields sub)).trans f


/-- Successful dispatch and settlement keep the cached context's source and the synthetic install counter. -/
theorem flush_cache_fields
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    b.context_source = a.context_source ∧ b.env.synthetic_installs = a.env.synthetic_installs := by
  refine ⟨congrArg (fun x => x.2.2.2.2.2.1) (flush_reader_fields mapErr run), ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, first, second, before, mid, after⟩ :=
    flush_ok (fun r t t' h => (mapErr r t t' h).1) run
  have f := finish_installs mapErr before
  have g := finish_installs mapErr after
  have kept : second.env.synthetic_installs = first.env.synthetic_installs := by
    rcases mid with ⟨-, rfl⟩ | ⟨-, _, -, submit⟩
    · rfl
    · exact submit_jobs_installs (a := { first with transaction_failed := true })
        (b := { second with transaction_failed := true }) submit
  exact g.trans (kept.trans f)

/-- Flush keeps the dependency undo log, the submission mode, the ingest index maps, the root flag and the open mutual
block. -/
theorem flush_kept_fields
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    b.dependency_undo = a.dependency_undo ∧ b.defer_submit = a.defer_submit ∧
      b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs ∧ b.root = a.root ∧ b.clique = a.clique := by
  have eq := congrArg (fun x => x.2.2.2.2.2.2) (flush_reader_fields mapErr run)
  simp only [flushReaderFields, Prod.mk.injEq] at eq
  exact eq

/-- A successful submission keeps the context's source, its reset flag and the synthetic install counter. -/
theorem submit_cache_fields
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} {sb : Usize} (run : a.submit sb = Result.ok (.Ok (), b)) :
    b.context_source = a.context_source ∧ b.context_reset = a.context_reset ∧
      b.env.synthetic_installs = a.env.synthetic_installs := by
  unfold parse.Input.submit at run
  obtain ⟨⟨r, first⟩, before, run⟩ := bind_eq_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok u =>
    cases u
    have fields := finish_success_fields mapErr before
    have inst1 := finish_installs mapErr before
    have src1 : first.context_source = a.context_source := by rw [fields]
    have reset1 : first.context_reset = a.context_reset := by rw [fields]
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨src1, reset1, inst1⟩
    · simp only [core.mem.replace] at run
      obtain ⟨⟨r1, second⟩, submit, run⟩ := bind_eq_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have rf := submit_jobs_reader_fields submit
      exact ⟨(congrArg (fun x => x.2.2.2.2.2.1) rf).trans src1, (congrArg (fun x => x.1) rf).trans reset1,
        (submit_jobs_installs submit).trans inst1⟩

end Layered.Check
