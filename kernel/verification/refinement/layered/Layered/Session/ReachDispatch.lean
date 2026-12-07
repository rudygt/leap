import Layered.Session.Reach
import Layered.Check.DispatchReturned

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

end Layered.Session
