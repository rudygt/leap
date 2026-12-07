import Layered.Session.ReachStep
import Layered.Session.Alloc
import Layered.Check.EntryPhysNew
import Layered.Check.NameBuilderVerdicts
import Layered.Check.Transaction
import LeapRefinement.Session.Queries
import Layered.Check.CallFacts

/-!
# A fresh input

`Input::new` (`parse.rs:378-430`) returns a drained input with an empty declaration map, which carries `InputReach`
for its fresh journal entry: its cut is empty, nothing is queued, dispatched or pooled, its checker store is the
default one, and its dependency memo marks nothing. So the `newInput` call keeps `SessionReach`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

variable {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner} {inp : parse.Input}

/-- The returned input is drained and declares nothing. -/
theorem input_new_drained (hnew : parse.Input.new threads = Result.ok inp) :
    drained inp ∧ ∀ k, lookupDeclInMap inp.env.decls k = Result.ok none := by
  have hrows := (env_new_invariants (t := inp.t) (input_new_env hnew)).1.table
  refine ⟨?_, fun k => hrows.map k⟩
  unfold parse.Input.new at hnew
  iterate 18 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  exact ⟨rfl, rfl, rfl⟩

/-- The returned input carries what a reachable input carries for its fresh journal entry. -/
theorem input_new_reach (hArc : ArcGetMutLaw) (hnew : parse.Input.new threads = Result.ok inp)
    (cached : CachedContextOK inp) (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    {fullInd : Bool} {p : RustPrefix} (iid : InputId) :
    InputReach fullInd p
      { iid := iid, H := .fresh iid, Q := [], frames := [], failed := inp.transaction_failed,
        arenas := captureArenas inp, installedKeys := [] } inp
      ⟨fun _ => none, [], [], [], [], none⟩ := by
  have core := input_new_core hArc hnew
  have phys := input_new_entryPhys hnew
  have live := (env_new_invariants (t := inp.t) (input_new_env hnew)).1
  have holders := (input_new_holders hnew).1
  unfold parse.Input.new at hnew
  obtain ⟨t, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨dg, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s, hs, hnew⟩ := bind_eq_ok hnew
  simp only [node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
  iterate 8 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  have empty : ∀ {α : Type} (x : α), x ∈ ([] : List α) → False := fun _ h => by cases h
  refine
    { core := core
      finish := .inl ⟨rfl, rfl⟩
      frames := rfl
      frame := fun i s h => by cases i <;> cases h
      transaction := rfl
      parents := fun i s h => by cases i <;> cases h
      journaled := env_new_journaled he
      chain := List.pairwise_singleton _ _
      depUndo := fun s h => (empty s h).elim
      ready := fun _ =>
        { cut :=
            { wf := .fresh _
              closed := fun pre tail h => by
                obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp h.symm
                intro r hr
                cases hr
              cells := fun r hr => by cases hr }
          live := live
          phys := phys
          literals := ⟨fun h => (by cases h), fun root nm hm _ => (by
            simp [DepMarked, MarkedB, memoFlag, alloc.vec.Vec.new] at hm)⟩
          defer := rfl
          cached := cached
          slots := rfl
          jobOf := fun s hs => (empty s hs).elim
          joined := fun j hj => (empty j hj).elim
          waiting := rfl
          batch := ⟨rfl, rfl, rfl⟩
          gens := fun s hs => (empty s hs).elim
          gensCached := fun s hs => (empty s hs).elim
          quot := fun pre q tail _ _ h => by cases pre <;> cases h
          block := fun pre q tail _ _ h => by cases pre <;> cases h
          pool := fun s hs => (empty s hs).elim
          returned := fun dd hd => by simp at hd
          checks := ⟨fun _ _ _ => (store_default_inv hs).1, holders⟩
          baseHolder := base }
      failed := fun h => by cases h }

theorem SessionReach.newInput (hArc : ArcGetMutLaw) {fullInd : Bool} {p : RustPrefix}
    {pre post : HostState} {ret : InputId} {obs : HostObs (.newInput threads)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.newInput threads, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.newInput threads, pre, ret, post, obs⟩]) := by
  have hI' := (step_newInput_of hstep hR.inv fun _ hnew => input_new_drained hnew).1
  refine ⟨hI', ?_⟩
  obtain ⟨hF, inp', hnew, hret, hin, -, -, -, -, -, -⟩ := hstep
  subst hret
  have hpost : post.inputs pre.nextInputId = some inp' := by rw [hin]; simp
  have hadv := advance_eq (journal p) ⟨.newInput threads, pre, pre.nextInputId, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  have hd := input_new_reach (fullInd := fullInd) (p := p ++ [⟨.newInput threads, pre, pre.nextInputId, post, obs⟩])
    hArc hnew (input_new_facts hnew).1 (input_new_facts hnew).baseHolder pre.nextInputId
  have hall := ReachAll.update hRpre hin hd
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Layered.Session
