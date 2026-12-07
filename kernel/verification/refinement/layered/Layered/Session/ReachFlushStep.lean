import Layered.Session.ReachFlush
import Layered.Session.ReachLocal
import Layered.Check.CachedSteps
import Layered.Session.FlushErr

/-! The session's flush step. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

/-- A successful flush ran on an unpoisoned input, drains it and keeps its declaration map. -/
theorem flush_settledPost {inp out : parse.Input} (run : inp.flush = Result.ok (.Ok (), out)) :
    SettledPost inp out := by
  obtain ⟨tf, tf', jobs, pending, -, decls, -⟩ := flush_ok (fun _ _ _ e => (flush_map_err e).1) run
  exact ⟨tf, ⟨tf', by simp [jobs], by simp [pending]⟩, fun k => by unfold lookupDeclInMap; rw [decls]⟩

/-- A successful flush keeps the session invariant: its input's journal entry settles. -/
theorem SessionReach.flushOk (arc : ArcGetMutLaw)
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F)
      (a : A), parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    {fullInd : Bool} {p : RustPrefix} {iid : InputId} {pre post : HostState} {obs : HostObs (.flush iid)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.flush iid, pre, .Ok (), post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.flush iid, pre, .Ok (), post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  have hs := flush_settledPost hcall
  have hr := hd.ready hs.1
  have cached := cached_flush pool arc.base (fun _ _ _ e => flush_map_err e) hr.cached hd.core.store hd.core.levels
    hd.core.inst hd.core.keys.tables hr.live hcall
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.flush iid, pre, .Ok (), post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.settle _ hs)), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU
    ((hd.flushOk arc pool catchWorker hc hs.1 hcall cached).append [⟨.flush iid, pre, .Ok (), post, obs⟩])
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

/-- A flush that returns an error keeps the session invariant: its input's journal entry is poisoned. -/
theorem SessionReach.flushErr (arc : ArcGetMutLaw) {fullInd : Bool} {p : RustPrefix} {iid : InputId}
    {pre post : HostState} {e : error_ast.Error error.Diagnostic} {obs : HostObs (.flush iid)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.flush iid, pre, .Err e, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.flush iid, pre, .Err e, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  have kept := InputCore.flushEnv arc (fun x t => Leap.Host.mapErrDiag_ok x t)
    (fun e t => Leap.Host.mapErrDiag_err (T := Unit) e t) hd.core hcall
  have hp : PoisonedPost inp inp' := ⟨flush_err_poisoned hcall, fun k dd hk => by rw [kept.1]; exact hk⟩
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.flush iid, pre, .Err e, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.poison _ hp)), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU
    ((hd.flushErr arc hcall).append [⟨.flush iid, pre, .Err e, post, obs⟩])
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Layered.Session
