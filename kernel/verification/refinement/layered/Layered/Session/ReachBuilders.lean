import Layered.Session.ReachGrow
import Layered.Session.TermBuilders
import LeapRefinement.Session.Declare
import Layered.Check.CallDecls

/-!
# The builder calls keep the reachable-prefix invariant

`Input::level` and `Input::node` grow only the input's terms, so they keep `SessionReach`: the skeleton's invariant
by the call's own frame, and the returned input's `InputReach` by the terms-growth transport. A node's handles are
live by the event's argument liveness.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms Leap.Refinement.Terms Leap.Refinement.Levels

namespace Layered.Session

theorem SessionReach.level (hArc : ArcGetMutLaw) {fullInd : Bool} {p : RustPrefix} {iid : InputId}
    {u : level_ast.Univ} {pre post : HostState} {ret : U32} {obs : HostObs (.level iid u)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.level iid u, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.level iid u, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hl, hinp'⟩ := input_level_call hcall
  have hf : inp'.transaction_failed = inp.transaction_failed := by rw [hinp']
  have hsame : MapSame inp inp' := fun k => by rw [hinp']
  have hadv := advance_eq (journal p) ⟨.level iid u, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  have core' : InputCore inp' d.rows d.frames.length := InputCore.level hArc hd.core hcall
  have hd' : InputReach fullInd (p ++ [⟨.level iid u, pre, ret, post, obs⟩])
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' d := by
    have reach := (hd.ofGrowth (t' := inp'.t) (hinp' ▸ core') (term_level_arena_growth hl)
      fun hok => hinp' ▸ (level_declsClosed hd.core.store hd.core.levels hd.core.inst (hd.ready hok).live
        (hd.declsClosed hc hok) (hd.ready hok).phys.1.2.2.2 (hd.ready hok).literals hcall).2.2).append [⟨.level iid u, pre, ret, post, obs⟩]
    rw [← hinp'] at reach
    exact reach.setJournal _ _
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU hd'
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

theorem SessionReach.node {fullInd : Bool} {p : RustPrefix} {iid : InputId} {e : expr_ast.Node}
    {pre post : HostState} {ret : U32} {obs : HostObs (.node iid e)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.node iid e, pre, ret, post, obs⟩)
    (hlive : LiveEvent ⟨.node iid e, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.node iid e, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hn, hinp'⟩ := input_node_call hcall
  have hf : inp'.transaction_failed = inp.transaction_failed := by rw [hinp']
  have hsame : MapSame inp inp' := fun k => by rw [hinp']
  have hadv := advance_eq (journal p) ⟨.node iid e, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  have handles : NodeHandlesLive (arenaLen inp.env.name_keys) (arenaLen inp.t.u.levels)
      (arenaLen inp.t.scope.nodes) e := by
    obtain ⟨inp0, h0, hl⟩ := hlive
    rw [hpre] at h0
    cases h0
    exact hl
  have core' : InputCore inp' d.rows d.frames.length := InputCore.node hd.core handles hcall
  have hd' : InputReach fullInd (p ++ [⟨.node iid e, pre, ret, post, obs⟩])
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' d := by
    have reach := (hd.ofGrowth (t' := inp'.t) (hinp' ▸ core') (term_node_arena_growth hn)
      fun hok => hinp' ▸ (node_declsClosed hd.core.store (hd.ready hok).live (hd.declsClosed hc hok)
        (hd.ready hok).phys.1.2.2.2 (hd.ready hok).literals hcall).2.2).append [⟨.node iid e, pre, ret, post, obs⟩]
    rw [← hinp'] at reach
    exact reach.setJournal _ _
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU hd'
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Layered.Session
