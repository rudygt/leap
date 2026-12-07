import Layered.Check.FlushWorkers
import Layered.Check.FlushFields
import Layered.Check.KnownResolutions

/-! What a worker of a successful dispatch hands back is a valid pool entry of the input after the dispatch. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

set_option maxHeartbeats 1000000 in
-- Destructuring the dispatch frame tuple needs the larger heartbeat budget.
/-- A store a worker of a successful dispatch returns when its handle is joined successfully is eligible at the input
after the dispatch. The store the worker was handed was eligible at the dispatching input; its readers afterwards are
the cached context, unchanged, and the dispatched jobs, now read at the batch's environment. A store a job left is read
by that job's context, which the batch's jobs of its generation share, and which the cached context is when it has that
generation. The dispatching input, the input after it and the batch agree on the term cells, the declaration map and
the name cells, so every such reader sees one static world. -/
theorem submit_jobs_returned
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
    (∀ st ∈ b.stores.val, StorePoolEntryOK b rows st) ∧
      ∀ d ∈ b.pending.val, ∀ s lr pan cov, d.handle.wait = Result.ok (.Ok (.Ok (), s, lr, pan, cov)) →
        StorePoolEntryOK b rows s := by
  obtain ⟨pb', installed', -, results⟩ :=
    submit_jobs_results pool catchWorker arc hs hl hi tables entries base closed jobFacts unique submit
  obtain ⟨pb, -, installed, bJobs, sameJobs, pbD, -, pbN, pbK, pbEnv, bD, -, -, -, bN, bK, tablesB, envStep, -, -, -,
    ctxEq, gensEq, -, -, -, -, -, -, -, -, -, -, -, -, bl, -, bnC, -, blC, remaining, -⟩ :=
    submit_jobs_ok pool arc (StorePoolEntryOK a rows)
      (fun _ _ clone seed => .inl (seed_pool_with_holder base clone seed)) entries hs hl hi tables submit
  obtain rfl : pb' = pb := Option.some.inj (installed'.symm.trans installed)
  have reset : b.context_reset = a.context_reset := submit_jobs_context_reset submit
  have hlw : InMemoryArenaWF a.t.u.levels := hl.mem
  have hlw' : InMemoryArenaWF b.t.u.levels := bl.mem
  have xN : ArenaExtends a.t.scope.nodes b.t.scope.nodes := fun k v h => (bnC k).trans h
  have xL : ArenaExtends a.t.u.levels b.t.u.levels := fun k v h => (blC k).trans h
  have rkAB : RowsKept a.env b.env := fun _ d hd => ⟨d, by rw [lookupDeclInMap, bD]; exact hd, RowKept.refl d⟩
  have rkPbB : RowsKept pb'.env b.env := fun _ d hd =>
    ⟨d, by rw [lookupDeclInMap, bD]; rw [lookupDeclInMap, pbD] at hd; exact hd, RowKept.refl d⟩
  have holdAB : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK a.t a.env k vs → HolderOK b.t b.env k vs :=
    fun h => h.grow xN xL (IndexExtends.of_extends fun k v h => (bK k).trans h)
      (IndexExtends.of_extends fun k v h => (bN k).trans h) rkAB
  have holdPbB : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK b.t pb'.env k vs → HolderOK b.t b.env k vs :=
    fun h => h.grow (ArenaExtends.refl _) (ArenaExtends.refl _)
      (IndexExtends.of_extends fun k v h => (bK k).trans ((pbK k).symm.trans h))
      (IndexExtends.of_extends fun k v h => (bN k).trans ((pbN k).symm.trans h)) rkPbB
  have knownTo : ∀ {ev ev' : env.Environment} {ctx : synthetic.Context}, ctx.live = false →
      KnownOK ev ctx ctx.known → KnownOK ev' ctx ctx.known :=
    fun {ev ev' ctx} dead known slot text hm => (resolve_dead ev ev' ctx text dead).trans (known slot text hm)
  -- A store eligible at the dispatching input is eligible after the dispatch: its readers there are the cached
  -- context and the dispatched jobs, now read at the batch's environment.
  have arm1 : ∀ s, StorePoolEntryOK a rows s → StorePoolEntryOK b rows s := by
    intro s entry
    rcases entry with ⟨gen, h, vals⟩ | ⟨tag, gen, dead, bound, h, named, readers⟩
    · exact .inl ⟨gen, holdAB h, vals⟩
    refine .inr ⟨tag, gen, dead, gensEq ▸ bound, holdAB h, fun n hn => Nat.lt_of_lt_of_le (named n hn)
      (arenaLen_le_of_extends tables.1 tablesB.1 fun k v h => (bN k).trans h), ?_⟩
    intro reader ctx elig same
    cases elig with
    | captured hr =>
      rw [ctxEq] at same ⊢
      obtain ⟨tagEq, jr, G, hrows, known, env, inv, empty⟩ := readers _ _ (.captured (reset ▸ hr)) same
      obtain rfl := hrows rfl
      have dead' : a.context.live = false := tagEq ▸ dead
      have env' := envStep _ _ env
      have w := staticWorld_congr_env_cells (kn := a.context.known) dead' env env' bnC blC bN bK
      refine ⟨tagEq, jr, G, fun _ => rfl, knownTo dead' known, env', ?_, empty⟩
      rw [w]
      exact storeInv_of_rows_extend inv env env' fun _ _ h => h
    | queued m => rw [bJobs] at m; cases m
    | @batch pb₂ job' hpb hj =>
      obtain rfl := Option.some.inj (hpb.symm.trans installed)
      rw [sameJobs] at hj
      obtain ⟨tagEq, jr, G, hrows, known, env, inv, empty⟩ := readers _ _ (.queued hj) same
      obtain rfl := hrows rfl
      have dead' : job'.context.live = false := tagEq ▸ dead
      have env' := pbEnv _ _ _ (env.grow xN hlw hlw' xL)
      have w := staticWorld_congr_env_cells (kn := job'.context.known) dead' env env' bnC blC pbN pbK
      refine ⟨tagEq, jr, G, fun _ => rfl, knownTo dead' known, env', ?_, empty⟩
      rw [w]
      exact storeInv_of_rows_extend inv env env' fun _ _ h => h
  refine ⟨fun st hst => arm1 st (remaining st hst), fun d hd s lr pan cov wait => ?_⟩
  rcases (results d hd s lr pan cov wait).1 with entry | ⟨job, hjob, gen, -, hold, G, inv, empty⟩
  · exact arm1 s entry
  · have hjobA : job ∈ a.jobs.val := sameJobs ▸ hjob
    obtain ⟨envJ, knownJ, -, deadJ, boundJ, cachedJ, -⟩ := jobFacts job hjobA
    have envB := envStep _ _ envJ
    have envPb := pbEnv _ _ _ (envJ.grow xN hlw hlw' xL)
    have knownJ' : ∀ ev, KnownOK ev job.context job.context.known := fun ev => KnownResolutions.knownOK fun i text o ht ho => (resolve_dead a.env ev job.context text deadJ).trans (knownJ i text o ht ho)
    have holdB := holdPbB hold
    refine .inr ⟨job.context, gen, deadJ, gensEq ▸ boundJ, holdB, fun n hn => ?_, ?_⟩
    · obtain ⟨dd, row⟩ := holdB.has_decl hn
      exact envB.rowsNamed n dd (Result.ok_injective ((envB.table.map n).symm.trans row))
    intro reader ctx elig same
    cases elig with
    | captured _ =>
      rw [ctxEq] at same ⊢
      rw [← cachedJ same]
      have w := staticWorld_congr_env_cells (kn := job.context.known) deadJ envPb envB (fun _ => rfl) (fun _ => rfl)
        (fun k => (bN k).trans (pbN k).symm) (fun k => (bK k).trans (pbK k).symm)
      refine ⟨rfl, rows, G, fun _ => rfl, knownJ' _, envB, ?_, empty⟩
      rw [w]
      exact storeInv_of_rows_extend inv envPb envB fun _ _ h => h
    | queued m => rw [bJobs] at m; cases m
    | batch hpb hj =>
      obtain rfl := Option.some.inj (hpb.symm.trans installed)
      rw [sameJobs] at hj
      rw [← unique job hjobA _ hj same]
      exact ⟨rfl, rows, G, fun _ => rfl, knownJ' _, envPb, inv, empty⟩

/-- The environment a successful dispatch hands its workers keeps the input's name tables: it is the checking snapshot,
with the input's name map and name cells. -/
theorem submit_jobs_batch_tables {a b : parse.Input} {budget : Usize} {pb : parse.PendingBatch}
    (hNWF : InMemoryArenaWF a.env.names) (hKWF : InMemoryArenaWF a.env.name_keys)
    (arc : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (tables : FlushNameTablesOK a.env) (run : a.submit_jobs budget = Result.ok (.Ok (), b))
    (installed : b.pending_batch = some pb) : FlushNameTablesOK pb.env := by
  unfold parse.Input.submit_jobs at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨⟨env1, snap⟩, eSnap⟩, hSnap, run⟩ := bind_eq_ok run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨owner, dispatched⟩, -, run⟩ := bind_eq_ok run
  cases dispatched with
  | Err _ =>
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    cases Option.some.inj installed
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, m1, wn1, wk1, ln1, lk1, cn1, ck1, -⟩ :=
      snapshot_for_checking_framing hNWF hKWF arc hSnap
    exact flushNameTablesOK_of_cells_eq tables m1 wn1 wk1 ln1 lk1 cn1 ck1

end Layered.Check
