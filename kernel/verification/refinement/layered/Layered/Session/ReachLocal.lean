import Layered.Session.ReachStep
import LeapRefinement.Session.Queries
import LeapRefinement.Session.Declare
import Layered.Session.Core
import Layered.Check.PoolReaders
import Layered.Check.M4Framing

/-!
# Calls that return their input

An inspection returns its input unchanged, and taking the large-checking release flag updates only that flag, which
nothing a reachable input carries reads. Releasing checking memory either refuses with its input unchanged or replaces
the pooled stores by their released copies, which keep their verdicts and stay eligible. Both keep `SessionReach`: the skeleton's invariant by the call's own frame,
and the input's `InputReach` by extending the prefix.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Session

theorem SessionReach.inspect {fullInd : Bool} {p : RustPrefix} {iid : InputId} {op : InspectOp}
    {pre post : HostState} {ret : op.Ret} {obs : HostObs (.inspect iid op)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.inspect iid op, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.inspect iid op, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, hpre, -, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.inspect iid op, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ rfl (MapSame.refl _))), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU
    ((hd.append [⟨.inspect iid op, pre, ret, post, obs⟩]).setJournal inp.transaction_failed (captureArenas inp))
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

section Release

open Layered.Check

variable {inp : parse.Input} {b : Bool}

theorem InputReady.release {fullInd : Bool} {ij : InputJournal} {d : ReachData} (h : InputReady fullInd ij inp d) :
    InputReady fullInd ij { inp with large_checking_release := b } d where
  cut := { wf := h.cut.wf, closed := h.cut.closed, cells := h.cut.cells }
  live := h.live
  phys := h.phys
  literals := { cached := h.literals.cached, memo := h.literals.memo }
  defer := h.defer
  cached := h.cached
  slots := h.slots
  jobOf := fun s hs => { h.jobOf s hs with }
  joined := h.joined
  waiting := h.waiting
  batch := by
    have hb := h.batch
    revert hb
    cases d.batch with
    | none => exact id
    | some g => exact fun hb => { hb with }
  gens := h.gens
  gensCached := h.gensCached
  quot := h.quot
  block := h.block
  pool := fun s hs => (h.pool s hs).reframe rfl rfl rfl rfl id rfl rfl
  returned := fun dd hd s lr pan cov hw => (h.returned dd hd s lr pan cov hw).reframe rfl rfl rfl rfl id rfl rfl
  checks := h.checks
  baseHolder := h.baseHolder

theorem InputReach.release {fullInd : Bool} {p : RustPrefix} {ij : InputJournal} {d : ReachData}
    (h : InputReach fullInd p ij inp d) : InputReach fullInd p ij { inp with large_checking_release := b } d where
  core := h.core.congr rfl rfl rfl rfl rfl
  finish := by
    rcases h.finish with hf | ⟨H₀, Q₀, mid₀, g, hg⟩
    · exact .inl hf
    · exact .inr ⟨H₀, Q₀, mid₀, g, { hg with }⟩
  frames := h.frames
  frame := h.frame
  transaction := h.transaction
  parents := h.parents
  journaled := h.journaled
  chain := h.chain
  depUndo := h.depUndo
  ready := fun hok => (h.ready hok).release
  failed := h.failed

theorem SessionReach.takeRelease {fullInd : Bool} {p : RustPrefix} {iid : InputId}
    {pre post : HostState} {ret : Bool} {obs : HostObs (.takeRelease iid)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.takeRelease iid, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.takeRelease iid, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  have hinp' : inp' = { inp with large_checking_release := inp'.large_checking_release } := by
    unfold parse.Input.take_large_checking_release at hcall
    obtain ⟨⟨r, b1⟩, -, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    rfl
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hf : inp'.transaction_failed = inp.transaction_failed := by rw [hinp']
  have hsame : MapSame inp inp' := fun k => by rw [hinp']
  have hadv := advance_eq (journal p) ⟨.takeRelease iid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)), ?_⟩
  have hd' : InputReach fullInd (p ++ [⟨.takeRelease iid, pre, ret, post, obs⟩])
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' d := by
    have reach := ((hd.release (b := inp'.large_checking_release)).append
      [⟨.takeRelease iid, pre, ret, post, obs⟩]).setJournal inp'.transaction_failed (captureArenas inp')
    rw [← hinp'] at reach
    exact reach
  have hall := ReachAll.frameUpdate hRpre hU hd'
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Release

section Stores

open Layered.Check

variable {inp : parse.Input} {v : alloc.vec.Vec nbe.Store}

theorem PoolReleased.mem (h : PoolReleased inp.stores v) {s : nbe.Store} (hs : s ∈ v.val) :
    ∃ old ∈ inp.stores.val, nbe.Store.release_values old = Result.ok s := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨old, hold, hrel⟩ := h.2 k _ (List.getElem?_eq_getElem hk)
  exact ⟨old, List.mem_of_getElem? hold, hrel⟩

theorem BatchReach.releaseStores {H : HistoryCut} {Q : List SubmittedRecord} {g : DispatchGhost}
    {mid : List JobSlot} (h : BatchReach H Q inp g mid) (rel : PoolReleased inp.stores v) :
    BatchReach H Q { inp with stores := v } g mid where
  call := h.call
  origin := h.origin
  display := h.display
  batch := h.batch
  jobs := h.jobs
  entry := by
    obtain ⟨rows₀, k₀, core, jobs, cut, pre, cur, results⟩ := h.entry
    refine ⟨rows₀, k₀, core, jobs, cut, pre, fun st hst => ?_, results⟩
    obtain ⟨old, hold, hrel⟩ := PoolReleased.mem rel hst
    exact (cur old hold).release hrel
  terms := h.terms
  names := h.names
  kept := h.kept
  verdicts := h.verdicts
  poolAtBatch := fun st hst => by
    obtain ⟨old, hold, hrel⟩ := PoolReleased.mem rel hst
    obtain ⟨nat, -, vk⟩ := release_values_fields hrel
    rw [nat, vk]
    exact h.poolAtBatch old hold

theorem InputReady.releaseStores {fullInd : Bool} {ij : InputJournal} {d : ReachData}
    (h : InputReady fullInd ij inp d) (rel : PoolReleased inp.stores v) :
    InputReady fullInd ij { inp with stores := v } d where
  cut := { wf := h.cut.wf, closed := h.cut.closed, cells := h.cut.cells }
  live := h.live
  phys := h.phys
  literals := { cached := h.literals.cached, memo := h.literals.memo }
  defer := h.defer
  cached := h.cached
  slots := h.slots
  jobOf := fun s hs => { h.jobOf s hs with }
  joined := h.joined
  waiting := h.waiting
  batch := by
    have hb := h.batch
    revert hb
    cases d.batch with
    | none => exact id
    | some g => exact fun hb => hb.releaseStores rel
  gens := h.gens
  gensCached := h.gensCached
  quot := h.quot
  block := h.block
  pool := fun s hs => by
    obtain ⟨old, hold, hrel⟩ := PoolReleased.mem rel hs
    exact ((h.pool old hold).release hrel).reframe rfl rfl rfl rfl id rfl rfl
  returned := fun dd hd s lr pan cov hw => (h.returned dd hd s lr pan cov hw).reframe rfl rfl rfl rfl id rfl rfl
  checks := h.checks
  baseHolder := h.baseHolder

theorem InputReach.releaseStores {fullInd : Bool} {p : RustPrefix} {ij : InputJournal} {d : ReachData}
    (h : InputReach fullInd p ij inp d) (rel : PoolReleased inp.stores v) :
    InputReach fullInd p ij { inp with stores := v } d where
  core := h.core.congr rfl rfl rfl rfl rfl
  finish := by
    rcases h.finish with hf | ⟨H₀, Q₀, mid₀, g, hg⟩
    · exact .inl hf
    · exact .inr ⟨H₀, Q₀, mid₀, g, hg.releaseStores rel⟩
  frames := h.frames
  frame := h.frame
  transaction := h.transaction
  parents := h.parents
  journaled := h.journaled
  chain := h.chain
  depUndo := h.depUndo
  ready := fun hok => (h.ready hok).releaseStores rel
  failed := h.failed

theorem SessionReach.releaseMem (hArc : ArcGetMutLaw) {fullInd : Bool} {p : RustPrefix} {iid : InputId}
    {pre post : HostState} {ret : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {obs : HostObs (.releaseMem iid)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.releaseMem iid, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.releaseMem iid, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  have frame := release_checking_memory_coupled (T := M4Target.init fun _ => True) hArc hd.core.unpacked hcall
  have shape : inp' = { inp with stores := inp'.stores } ∧ PoolReleased inp.stores inp'.stores ∨ inp' = inp := by
    cases ret with
    | Ok u =>
      obtain ⟨-, -, -, heq, rel, -⟩ := frame.2 rfl
      exact .inl ⟨heq, rel⟩
    | Err e => exact .inr (frame.1 e rfl)
  have hf : inp'.transaction_failed = inp.transaction_failed := by
    rcases shape with ⟨heq, -⟩ | heq <;> rw [heq]
  have hsame : MapSame inp inp' := fun k => by rcases shape with ⟨heq, -⟩ | heq <;> rw [heq]
  have hadv := advance_eq (journal p) ⟨.releaseMem iid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)), ?_⟩
  have hd' : InputReach fullInd (p ++ [⟨.releaseMem iid, pre, ret, post, obs⟩])
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' d := by
    rcases shape with ⟨heq, rel⟩ | heq
    · have reach := ((hd.releaseStores rel).append [⟨.releaseMem iid, pre, ret, post, obs⟩]).setJournal
        inp'.transaction_failed (captureArenas inp')
      rw [← heq] at reach
      exact reach
    · subst heq
      exact (hd.append _).setJournal _ _
  have hall := ReachAll.frameUpdate hRpre hU hd'
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Stores

section Naming

open Layered.Check

/-- On an input with idle module views, both naming calls return their input. -/
theorem ViewCallOp.run_idle {inp inp' : parse.Input} {k : Nat} (hv : ViewsIdle inp k) {op : ViewCallOp} {r : U32}
    (h : op.run inp = Result.ok (r, inp')) : inp' = inp := by
  cases op with
  | declarationName n =>
    unfold ViewCallOp.run parse.views.Input.declaration_name parse.views.Input.view_declaration_name at h
    simp only [hv.current, core.option.Option.is_none] at h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  | displayName n =>
    unfold ViewCallOp.run parse.views.Input.display_name at h
    have hc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        inp.views.copy_of = Result.ok 0#usize := hv.copyOf.1
    have hm : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        inp.views.minted = Result.ok 0#usize := hv.minted.1
    simp only [hc, hm, bind_ok, ↓reduceIte] at h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm

theorem SessionReach.viewOp {fullInd : Bool} {p : RustPrefix} {iid : InputId} {op : ViewCallOp}
    {pre post : HostState} {ret : U32} {obs : HostObs (.viewOp iid op)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.viewOp iid op, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.viewOp iid op, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  obtain rfl := ViewCallOp.run_idle hd.core.views hcall
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.viewOp iid op, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ rfl (MapSame.refl _))), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU
    ((hd.append [⟨.viewOp iid op, pre, ret, post, obs⟩]).setJournal inp'.transaction_failed (captureArenas inp'))
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Naming

end Layered.Session
