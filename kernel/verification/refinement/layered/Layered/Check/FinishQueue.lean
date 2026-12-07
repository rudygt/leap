import Layered.Check.FlushFrames

/-! A returned settlement leaves no batch in flight, on either verdict. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (arenaCell)
open Leap.Refinement.Terms

namespace Layered.Check

/-- A recheck of a reordered batch keeps the input's queue of handles and its batch. -/
theorem recheck_queue {a b : parse.Input} {batch : parse.PendingBatch} {seen : Slice Bool} {before : Usize}
    {o : Option (error_ast.Error error.Diagnostic)} (h : parse.Input.recheck a batch seen before = Result.ok (o, b)) :
    b.pending = a.pending ∧ b.pending_batch = a.pending_batch := by
  unfold parse.Input.recheck at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨_, lease⟩, t1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, self1⟩, hps, h⟩ := bind_eq_ok h
  obtain ⟨hrest, -, -⟩ := pooled_store_frame hps
  have hp : self1.pending = a.pending := by rw [hrest]
  have hb : self1.pending_batch = a.pending_batch := by rw [hrest]
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_eq_ok h
  cases r with
  | Ok p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨hp, hb⟩
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨hp, hb⟩

/-- A returned settlement took the batch and the handles, on either verdict. -/
theorem settle_batch_queue {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.settle_batch a = Result.ok (r, out)) : out.pending_batch = none ∧ out.pending.val = [] := by
  unfold parse.Input.settle_batch at h
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨v, v1⟩, take, h⟩ := bind_eq_ok h
  unfold core.mem.take at take
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at take
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, batch1, verdict⟩, hmatch, h⟩ := bind_eq_ok h
  have hS1 : self1.pending_batch = none ∧ self1.pending.val = [] := by
    rcases panic1 with _ | ⟨pi, pe⟩
    · rcases earliest with _ | ⟨ei, er⟩
      · simp only at hmatch
        obtain ⟨_, _, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
        cases ball with
        | false => simp [massert] at hmatch
        | true =>
          simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
          obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
          exact ⟨rfl, rfl⟩
      · simp only at hmatch
        obtain ⟨⟨self2, batch2, e⟩, hinner, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
        split at hinner
        · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
          exact ⟨rfl, rfl⟩
        · split at hinner
          · split at hinner
            · obtain ⟨⟨o2, self3⟩, hrc, hinner⟩ := bind_eq_ok hinner
              obtain ⟨_, _, hinner⟩ := bind_eq_ok hinner
              obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              obtain ⟨hp, hb⟩ := recheck_queue hrc
              exact ⟨hb, by rw [hp]; rfl⟩
            · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              exact ⟨rfl, rfl⟩
          · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
            exact ⟨rfl, rfl⟩
    · simp only at hmatch
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
      exact ⟨rfl, rfl⟩
  cases batch1 with
  | none =>
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hS1
  | some _ =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold parse.Input.release_batch at hrel
    simp only [core.mem.drop, bind_ok] at hrel
    obtain ⟨_, _, hrel⟩ := bind_eq_ok hrel
    cases Result.ok_injective hrel
    exact hS1

/-- A returned `finish` took the batch and the handles, on either verdict. -/
theorem finish_queue {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish a = Result.ok (r, out)) : out.pending_batch = none ∧ out.pending.val = [] := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, self1⟩, hset, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have queue := settle_batch_queue hset
  exact queue

/-- Joining abandoned workers keeps the input's queue of handles and its batch. -/
theorem join_abandoned_queue : ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (a b : parse.Input),
    parse.Input.join_abandoned_loop iter a = Result.ok b → b.pending = a.pending ∧ b.pending_batch = a.pending_batch := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter a b h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, -⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  · iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, store, _, _, _⟩, _, h⟩ := bind_eq_ok h
    cases store with
    | none =>
      have queue := ih iter1 _ b h
      exact queue
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have queue := ih iter1 _ b h
      exact queue

/-- Starting workers, on either outcome, keeps the input's queue of handles and its batch: the started handles are
returned, not stored, and a failed start joins them. -/
theorem dispatch_loop_queue {W Work : Type}
    (once : core.ops.function.FnOnce W Unit (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (make : core.ops.function.FnMut Work (Usize × term.Terms × nbe.Store) W) :
    ∀ iter (a b : parse.Input) work pending res,
      parse.Input.dispatch_loop once make iter a work pending = Result.ok (res, b) →
      b.pending = a.pending ∧ b.pending_batch = a.pending_batch := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter a b work pending res run
  beta_reduce at run
  obtain ⟨⟨o, iter'⟩, -, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    exact ⟨rfl, rfl⟩
  | some wid =>
    obtain ⟨⟨⟨_, _⟩, t'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, rest⟩, pop, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, work'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨handle, -, run⟩ := bind_eq_ok run
    have hrest := (pooled_store_frame pop).1
    have hp : rest.pending = a.pending := by rw [hrest]
    have hb : rest.pending_batch = a.pending_batch := by rw [hrest]
    cases handle with
    | Err _ =>
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨self2, join, run⟩ := bind_eq_ok run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).2
      unfold parse.Input.join_abandoned at join
      obtain ⟨_, -, join⟩ := bind_eq_ok join
      obtain ⟨jp, jb⟩ := join_abandoned_queue _ _ _ join
      exact ⟨jp.trans hp, jb.trans hb⟩
    | Ok _ =>
      obtain ⟨pending', -, run⟩ := bind_eq_ok run
      obtain ⟨ip, ib⟩ := ih iter' rest b work' pending' res run
      exact ⟨ip.trans hp, ib.trans hb⟩

/-- A dispatch that fails keeps the input's queue of handles and its batch: the workers it started are joined and
the batch it built is released. -/
theorem submit_jobs_queue_err {a b : parse.Input} {budget : Usize} {e : error_ast.Error error.Diagnostic}
    (run : a.submit_jobs budget = Result.ok (.Err e, b)) : b.pending = a.pending ∧ b.pending_batch = a.pending_batch := by
  unfold parse.Input.submit_jobs at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at run
  iterate 5 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨owner, dispatched⟩, dispatch, run⟩ := bind_eq_ok run
  have hq : owner.pending = a.pending ∧ owner.pending_batch = a.pending_batch := by
    split at dispatch
    · obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      unfold parse.Input.dispatch at launch
      dsimp only at launch
      have queue := dispatch_loop_queue _ _ _ _ _ _ _ _ launch
      exact queue
    · iterate 2 obtain ⟨_, -, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      unfold parse.Input.dispatch at launch
      dsimp only at launch
      have queue := dispatch_loop_queue _ _ _ _ _ _ _ _ launch
      exact queue
  cases dispatched with
  | Ok _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Err _ =>
    obtain ⟨self2, rel, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).2
    unfold parse.Input.release_batch at rel
    simp only [core.mem.drop, bind_ok] at rel
    obtain ⟨_, _, rel⟩ := bind_eq_ok rel
    cases Result.ok_injective rel
    exact hq

/-- A submission that fails leaves no batch in flight and no handles: either its settle failed, or its dispatch did,
which keeps the settled queue. -/
theorem submit_queue_err {a b : parse.Input} {sb : Usize} {e : error_ast.Error error.Diagnostic}
    (h : parse.Input.submit a sb = Result.ok (.Err e, b)) : b.pending_batch = none ∧ b.pending.val = [] := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r, self1⟩, hfin, h⟩ := bind_eq_ok h
  have q1 := finish_queue hfin
  cases r with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact q1
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).1
    · simp only [core.mem.replace] at h
      obtain ⟨⟨r1, self2⟩, hsj, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨qp, qb⟩ := submit_jobs_queue_err hsj
      exact ⟨qb.trans q1.1, by rw [qp]; exact q1.2⟩

/-- A returned flush either refused at once, returning its input, or settled every batch it dispatched. -/
theorem flush_queue {inp out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush inp = Result.ok (r, out)) :
    out = inp ∨ (out.pending_batch = none ∧ out.pending.val = []) := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, -, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ => exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm
  | Ok _ =>
    refine .inr ?_
    obtain ⟨sb, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, c⟩, hand1, h⟩ := bind_eq_ok h
    obtain ⟨res, -, h⟩ := bind_eq_ok h
    have qc : c.pending_batch = none ∧ c.pending.val = [] := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand1
      cases r1 with
      | Err e =>
        simp only [bind_ok, ↓reduceIte] at hand1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hand1)
        exact submit_queue_err hsub
      | Ok u =>
        obtain ⟨⟨r3, b3, i3⟩, hcall, hand1⟩ := bind_eq_ok hand1
        obtain ⟨⟨r4, i4⟩, hcal2, hcall⟩ := bind_eq_ok hcall
        have hinjC := Result.ok_injective hcall
        simp only [Prod.mk.injEq] at hinjC
        obtain ⟨rfl, rfl, rfl⟩ := hinjC
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcal2
        obtain ⟨⟨r5, i5⟩, hfin5, hcal2⟩ := bind_eq_ok hcal2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcal2)
        simp at hand1
        rw [hand1.2] at hfin5
        exact finish_queue hfin5
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact qc
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact qc

/-- `e'` has `e`'s declaration map, name maps, checking cache and name cells. -/
def EnvKept (e' e : env.Environment) : Prop :=
  e'.decls = e.decls ∧ e'.name_map = e.name_map ∧ e'.name_intern = e.name_intern ∧
    e'.checking_cache = e.checking_cache ∧ (∀ k, arenaCell e'.names k = arenaCell e.names k) ∧
    ∀ k, arenaCell e'.name_keys k = arenaCell e.name_keys k

theorem EnvKept.refl (e : env.Environment) : EnvKept e e := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem EnvKept.trans {a b c : env.Environment} (h : EnvKept a b) (j : EnvKept b c) : EnvKept a c :=
  ⟨h.1.trans j.1, h.2.1.trans j.2.1, h.2.2.1.trans j.2.2.1, h.2.2.2.1.trans j.2.2.2.1,
    fun k => (h.2.2.2.2.1 k).trans (j.2.2.2.2.1 k), fun k => (h.2.2.2.2.2 k).trans (j.2.2.2.2.2 k)⟩

theorem EnvKept.retire {ev ev' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot ev lease = Result.ok ev') : EnvKept ev' ev := by
  obtain ⟨d, m, i, c, -, -, -, -, n, k⟩ := retire_snapshot_framing h
  exact ⟨d, m, i, c, n, k⟩

/-- A recheck writes only the terms, the release bit and the pool. -/
theorem recheck_fields {a b : parse.Input} {batch : parse.PendingBatch} {seen : Slice Bool} {before : Usize}
    {o : Option (error_ast.Error error.Diagnostic)} (h : parse.Input.recheck a batch seen before = Result.ok (o, b)) :
    b = { a with t := b.t, large_checking_release := b.large_checking_release, stores := b.stores } := by
  unfold parse.Input.recheck at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨_, lease⟩, t1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, self1⟩, hps, h⟩ := bind_eq_ok h
  obtain ⟨hrest, -, -⟩ := pooled_store_frame hps
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_eq_ok h
  cases r with
  | Ok p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    rw [hrest]
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    rw [hrest]

/-- A returned settlement, on either verdict, writes only the joined terms, the retired environment, the queues, the
pool and the release bit; the retired environment keeps the maps, the cache and the name cells. -/
theorem finish_fields {a b : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish a = Result.ok (r, b)) :
    b = { a with
      t := b.t, env := b.env, pending := b.pending, pending_batch := b.pending_batch, stores := b.stores,
      large_checking_release := b.large_checking_release } ∧ EnvKept b.env a.env := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, self1⟩, hset, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨_, _, hset⟩ := bind_eq_ok hset
  obtain ⟨_, _, hset⟩ := bind_eq_ok hset
  obtain ⟨_, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, _, hset⟩ := bind_eq_ok hset
  obtain ⟨_, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, -, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hS : ∃ t lr st pend pb, self2 = { a with
      transaction_failed := true, t := t, large_checking_release := lr, stores := st, pending := pend,
      pending_batch := pb } := by
    rcases panic1 with _ | ⟨pi, pe⟩
    · rcases earliest with _ | ⟨ei, er⟩
      · simp only at hmatch
        obtain ⟨_, _, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
        cases ball with
        | false => simp [massert] at hmatch
        | true =>
          simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
          obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
          exact ⟨_, _, _, _, _, rfl⟩
      · simp only at hmatch
        obtain ⟨⟨self3, batch2, e⟩, hinner, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
        split at hinner
        · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
          exact ⟨_, _, _, _, _, rfl⟩
        · split at hinner
          · split at hinner
            · obtain ⟨⟨o2, self4⟩, hrc, hinner⟩ := bind_eq_ok hinner
              obtain ⟨_, _, hinner⟩ := bind_eq_ok hinner
              obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              rw [recheck_fields hrc]
              exact ⟨_, _, _, _, _, rfl⟩
            · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              exact ⟨_, _, _, _, _, rfl⟩
          · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
            exact ⟨_, _, _, _, _, rfl⟩
    · simp only at hmatch
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
      exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨t', lr', st', pend', pb', rfl⟩ := hS
  cases batch1 with
  | none =>
    obtain ⟨⟨_, _⟩, _, hset⟩ := bind_eq_ok hset
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
    exact ⟨rfl, EnvKept.refl _⟩
  | some _ =>
    obtain ⟨self3, hrel, hset⟩ := bind_eq_ok hset
    obtain ⟨⟨_, _⟩, _, hset⟩ := bind_eq_ok hset
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
    unfold parse.Input.release_batch at hrel
    simp only [core.mem.drop, bind_ok] at hrel
    obtain ⟨e, he, hrel⟩ := bind_eq_ok hrel
    cases Result.ok_injective hrel
    exact ⟨rfl, EnvKept.retire he⟩

/-- Joining abandoned workers writes only the terms, the pool and the release bit. -/
theorem join_abandoned_fields : ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (a b : parse.Input),
    parse.Input.join_abandoned_loop iter a = Result.ok b →
    ∃ t st lr, b = { a with t := t, stores := st, large_checking_release := lr } := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter a b h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, -⟩
  · cases Result.ok_injective h
    exact ⟨_, _, _, rfl⟩
  · iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, store, _, _, _⟩, _, h⟩ := bind_eq_ok h
    cases store with
    | none =>
      have fields := ih iter1 _ b h
      obtain ⟨_, _, _, rfl⟩ := fields
      exact ⟨_, _, _, rfl⟩
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have fields := ih iter1 _ b h
      obtain ⟨_, _, _, rfl⟩ := fields
      exact ⟨_, _, _, rfl⟩

/-- Starting workers, on either outcome, writes only the terms, the pool and the release bit. -/
theorem dispatch_loop_fields {W Work : Type}
    (once : core.ops.function.FnOnce W Unit (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (make : core.ops.function.FnMut Work (Usize × term.Terms × nbe.Store) W) :
    ∀ iter (a b : parse.Input) work pending res,
      parse.Input.dispatch_loop once make iter a work pending = Result.ok (res, b) →
      ∃ t st lr, b = { a with t := t, stores := st, large_checking_release := lr } := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter a b work pending res run
  beta_reduce at run
  obtain ⟨⟨o, iter'⟩, -, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    exact ⟨_, _, _, rfl⟩
  | some wid =>
    obtain ⟨⟨⟨_, _⟩, t'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, rest⟩, pop, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, work'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨handle, -, run⟩ := bind_eq_ok run
    have hrest := (pooled_store_frame pop).1
    cases handle with
    | Err _ =>
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨self2, join, run⟩ := bind_eq_ok run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).2
      unfold parse.Input.join_abandoned at join
      obtain ⟨_, -, join⟩ := bind_eq_ok join
      obtain ⟨_, _, _, rfl⟩ := join_abandoned_fields _ _ _ join
      rw [hrest]
      exact ⟨_, _, _, rfl⟩
    | Ok _ =>
      obtain ⟨pending', -, run⟩ := bind_eq_ok run
      have fields := ih iter' rest b work' pending' res run
      obtain ⟨_, _, _, rfl⟩ := fields
      rw [hrest]
      exact ⟨_, _, _, rfl⟩

/-- A returned dispatch of the queued jobs, on either verdict, writes only the terms, the environment, the job queue,
the dependency graph, the pool, the release bit and the queues of handles. -/
theorem submit_jobs_fields {a b : parse.Input} {budget : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : a.submit_jobs budget = Result.ok (r, b)) :
    ∃ t ev jobs dg st lr pend pb, b = { a with
      t := t, env := ev, jobs := jobs, dep_graph := dg, stores := st, large_checking_release := lr,
      pending := pend, pending_batch := pb } := by
  unfold parse.Input.submit_jobs at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at run
  iterate 5 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨owner, dispatched⟩, dispatch, run⟩ := bind_eq_ok run
  have hq : ∃ t ev jobs dg st lr, owner = { a with
      t := t, env := ev, jobs := jobs, dep_graph := dg, stores := st, large_checking_release := lr } := by
    split at dispatch
    · obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      unfold parse.Input.dispatch at launch
      dsimp only at launch
      have fields := dispatch_loop_fields _ _ _ _ _ _ _ _ launch
      obtain ⟨_, _, _, rfl⟩ := fields
      exact ⟨_, _, _, _, _, _, rfl⟩
    · iterate 2 obtain ⟨_, -, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      unfold parse.Input.dispatch at launch
      dsimp only at launch
      have fields := dispatch_loop_fields _ _ _ _ _ _ _ _ launch
      obtain ⟨_, _, _, rfl⟩ := fields
      exact ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
  cases dispatched with
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | Err _ =>
    obtain ⟨self2, rel, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).2
    unfold parse.Input.release_batch at rel
    simp only [core.mem.drop, bind_ok] at rel
    obtain ⟨_, _, rel⟩ := bind_eq_ok rel
    cases Result.ok_injective rel
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- A returned submission, on either verdict, writes only what its settlement and its dispatch write. -/
theorem submit_fields {a b : parse.Input} {sb : Usize} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.submit a sb = Result.ok (r, b)) :
    ∃ t ev jobs dg st lr pend pb, b = { a with
      t := t, env := ev, jobs := jobs, dep_graph := dg, stores := st, large_checking_release := lr,
      pending := pend, pending_batch := pb } := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, self1⟩, hfin, h⟩ := bind_eq_ok h
  have f1 := (finish_fields hfin).1
  cases r0 with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [f1]
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [f1]
      exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    · simp only [core.mem.replace] at h
      obtain ⟨⟨r1, self2⟩, hsj, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := submit_jobs_fields hsj
      rw [f1]
      exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- A returned flush, on either verdict, writes only what its submission and settlement write, and the poison bit. -/
theorem flush_fields {inp out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush inp = Result.ok (r, out)) :
    ∃ t ev jobs dg st lr pend pb tf, out = { inp with
      t := t, env := ev, jobs := jobs, dep_graph := dg, stores := st, large_checking_release := lr,
      pending := pend, pending_batch := pb, transaction_failed := tf } := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, -, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  | Ok _ =>
    obtain ⟨sb, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, c⟩, hand1, h⟩ := bind_eq_ok h
    obtain ⟨res, -, h⟩ := bind_eq_ok h
    have hc : ∃ t ev jobs dg st lr pend pb, c = { inp with
        t := t, env := ev, jobs := jobs, dep_graph := dg, stores := st, large_checking_release := lr,
        pending := pend, pending_batch := pb } := by
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := submit_fields hsub
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand1
      cases r1 with
      | Err e =>
        simp only [bind_ok, ↓reduceIte] at hand1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hand1)
        exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      | Ok u =>
        obtain ⟨⟨r3, b3, i3⟩, hcall, hand1⟩ := bind_eq_ok hand1
        obtain ⟨⟨r4, i4⟩, hcal2, hcall⟩ := bind_eq_ok hcall
        have hinjC := Result.ok_injective hcall
        simp only [Prod.mk.injEq] at hinjC
        obtain ⟨rfl, rfl, rfl⟩ := hinjC
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcal2
        obtain ⟨⟨r5, i5⟩, hfin5, hcal2⟩ := bind_eq_ok hcal2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcal2)
        simp at hand1
        rw [hand1.2] at hfin5
        rw [(finish_fields hfin5).1]
        exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hc
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

/-- A returned dispatch, on either verdict, keeps the maps, the cache and the name cells of the environment: it checks
against a snapshot, and a failed dispatch retires it. -/
theorem submit_jobs_env {a b : parse.Input} {budget : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hNWF : InMemoryArenaWF a.env.names) (hKWF : InMemoryArenaWF a.env.name_keys)
    (arc : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (run : a.submit_jobs budget = Result.ok (r, b)) : EnvKept b.env a.env := by
  unfold parse.Input.submit_jobs at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨⟨env1, snap⟩, eSnap⟩, hSnap, run⟩ := bind_eq_ok run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨owner, dispatched⟩, dispatch, run⟩ := bind_eq_ok run
  have k1 : EnvKept eSnap a.env := by
    obtain ⟨d, m, i, c, -, -, -, -, n, k, -⟩ := snapshot_for_checking_framing hNWF hKWF arc hSnap
    exact ⟨d, m, i, c, n, k⟩
  have hq : owner.env = eSnap := by
    split at dispatch
    · obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      unfold parse.Input.dispatch at launch
      dsimp only at launch
      have fields := dispatch_loop_fields _ _ _ _ _ _ _ _ launch
      obtain ⟨_, _, _, rfl⟩ := fields
      rfl
    · iterate 2 obtain ⟨_, -, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      unfold parse.Input.dispatch at launch
      dsimp only at launch
      have fields := dispatch_loop_fields _ _ _ _ _ _ _ _ launch
      obtain ⟨_, _, _, rfl⟩ := fields
      rfl
  cases dispatched with
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    change EnvKept owner.env a.env
    rw [hq]
    exact k1
  | Err _ =>
    obtain ⟨self2, rel, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).2
    unfold parse.Input.release_batch at rel
    simp only [core.mem.drop, bind_ok] at rel
    obtain ⟨e, he, rel⟩ := bind_eq_ok rel
    cases Result.ok_injective rel
    exact (EnvKept.retire he).trans (hq ▸ k1)

/-- A flush that returns an error leaves its input poisoned: it was poisoned already, or the error poisons it. -/
theorem flush_err_poisoned {inp out : parse.Input} {e : error_ast.Error error.Diagnostic}
    (h : parse.Input.flush inp = Result.ok (.Err e, out)) : out.transaction_failed = true := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold parse.transaction.Input.transaction_ready at hrdy
    split at hrdy
    · assumption
    · cases Result.ok_injective hrdy
  | Ok _ =>
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨be, hbe, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rfl
    · rename_i hne
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold core.result.Result.is_err at hbe
      cases Result.ok_injective hbe
      exact absurd rfl hne

end Layered.Check
