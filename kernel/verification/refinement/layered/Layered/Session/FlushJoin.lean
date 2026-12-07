import Layered.Session.FlushReady
import Layered.Check.FlushWorkers

/-!
# A flush of a ready input without a pending batch

A ready input coupled to its journal supplies every premise of the flush workers' theorem: its core, its live-context
environment invariant as the owner's reader, its pool, base verdicts and closed declarations, and the flush premises of
its waiting jobs. A returning flush then leaves a pool of eligible stores and a typing certificate for each job it
waited on.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

/-- A successful flush of an unpoisoned input leaves a valid pool and certifies the waiting jobs. A batch in flight
settles first: its workers hand back stores eligible at the input (`InputReady.returned`), covering positions of the
batch (`DispatchResults`). -/
theorem InputReach.flushWorkers
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F)
      (a : A), parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    (arc : ArcBaseGetMutLaw)
    {fullInd : Bool} {p : RustPrefix} {owners : List Nat} {ij : InputJournal} {inp out : parse.Input}
    {d : ReachData} (hR : InputReach fullInd p ij inp d) (hc : InputCoupled p owners ij inp)
    (hok : inp.transaction_failed = false) (run : inp.flush = Result.ok (.Ok (), out)) :
    (∀ s ∈ out.stores.val, StorePoolEntryOK out d.rows s) ∧
      ∀ job ∈ inp.jobs.val,
        DeclDerivesCert (staticWorld out.t out.env job.context job.context.known) job.decl job.value job.theorem := by
  have hr := hR.ready hok
  have returned : ∀ pb, inp.pending_batch = some pb → ∀ dd ∈ inp.pending.val, ∀ s lr pan cov,
      dd.handle.wait = Result.ok (.Ok (.Ok (), s, lr, pan, cov)) → StorePoolEntryOK inp d.rows s ∧
        ∀ r ∈ cov.val, ∀ p : Nat, r.1.val ≤ p → p < r.2.val →
          ∃ idx job, pb.order.val[p]? = some idx ∧ pb.jobs.val[idx.val]? = some job := by
    intro pb hpb dd hd s lr pan cov wait
    refine ⟨hr.returned dd hd s lr pan cov wait, ?_⟩
    have hb := hr.batch
    revert hb
    cases d.batch with
    | none => intro hb; rw [hb.1] at hpb; cases hpb
    | some b =>
      intro hb
      obtain ⟨-, installed, pending⟩ := hb.batch
      obtain rfl := Option.some.inj (installed.symm.trans hpb)
      obtain ⟨-, -, -, -, -, -, -, results⟩ := hb.entry
      intro r hr' q lo up
      obtain ⟨idx, job, o, j, -⟩ := results dd (pending ▸ hd) s lr pan cov wait r hr' q lo up
      exact ⟨idx, job, o, j⟩
  obtain ⟨jobFacts, unique⟩ := hR.waitingJobs hc hok
  exact flush_workers_settling pool catchWorker arc hR.core.store hR.core.levels
    hR.core.inst hR.core.keys.tables.flush hr.live returned hr.pool hr.baseHolder (hR.declsClosed hc hok) jobFacts
    unique run

end Layered.Session
