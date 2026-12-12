module

public import LeapRefinement.EndStatement.ModuleJournal

/-!
# The module journal on session calls

On a prefix of session calls only, the module journal's observations outside the module-only kinds are M1's
observations of the projected prefix, each as `ofSession`.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel

/-- A frame on an input's stack after M1's `advance` was on its stack before, or is the frame a successful
`checkpoint` of that input pushed, with the returned token. -/
theorem advance_frames {s : Journal} {ev : CallEvent} {i : InputId} {ij' : InputJournal} {fr : FrameState}
    (h : (advance s ev).1.inputs i = some ij') (hfr : fr ∈ ij'.frames) :
    (∃ ij, s.inputs i = some ij ∧ fr ∈ ij.frames) ∨
      (match ev with
        | ⟨.checkpoint j, _, .Ok tid, post, _⟩ => j = i ∧ fr.tokenId = tid ∧ (post.inputs i).isSome
        | _ => False) := by
  rcases ev with ⟨call, pre, ret, post, obs⟩
  unfold advance advanceAt at h
  cases call <;> simp only at h <;> (repeat' split at h) <;>
    simp_all [Journal.setInput, eraseDropped] <;> (repeat' split at h) <;> simp_all [Journal.setInput, eraseDropped]
  all_goals (try subst h)
  all_goals (try simp_all)
  all_goals (rcases hfr with rfl | hfr <;> simp_all)

/-- M1's `advance` emits no saved-frame observation; those come from `current`. -/
theorem advance_no_savedFrame {s : Journal} {ev : CallEvent} {o : Obs} (h : o ∈ (advance s ev).2)
    (idx : Nat) (iid : InputId) (fr : FrameState) : o ≠ .savedFrame idx iid fr := by
  rcases ev with ⟨call, pre, ret, post, obs⟩
  unfold advance advanceAt at h
  cases call <;> simp only at h <;> (repeat' split at h) <;> (try simp_all)
  all_goals (rcases h with rfl | rfl <;> simp)

/-- The bookkeeping after a session call leaves the M1 journal alone. -/
theorem afterSession_session {LaterOp : Type → Type} (J : ModuleJournal) (pre : Journal) (idx : Nat) (call : Call)
    (ret : CallReturn call) (post : EndHostState) :
    ((J.afterSession (LaterOp := LaterOp) pre idx call ret post).1).session = J.session := by
  unfold ModuleJournal.afterSession
  repeat' split
  all_goals rfl

/-- With no segments before, there are none after. -/
theorem afterSession_segments {LaterOp : Type → Type} {J : ModuleJournal} {pre : Journal} {idx : Nat} {call : Call}
    {ret : CallReturn call} {post : EndHostState} (h : ∀ i, J.segments i = []) (i : InputId) :
    ((J.afterSession (LaterOp := LaterOp) pre idx call ret post).1).segments i = [] := by
  unfold ModuleJournal.afterSession
  repeat' split
  all_goals simp [h]

/-- No recorded mark is erased. -/
theorem afterSession_saved {LaterOp : Type → Type} {J : ModuleJournal} {pre : Journal} {idx : Nat} {call : Call}
    {ret : CallReturn call} {post : EndHostState} {t : TokenId} (h : (J.saved t).isSome) :
    (((J.afterSession (LaterOp := LaterOp) pre idx call ret post).1).saved t).isSome := by
  unfold ModuleJournal.afterSession
  repeat' split
  all_goals (try simp only)
  all_goals (try split) <;> simp_all

/-- The observations with no M1 counterpart. -/
def ModuleObs.moduleOnly {LaterOp : Type → Type} : ModuleObs LaterOp → Bool
  | .moduleBoundary .. => true
  | .viewState .. => true
  | .savedViews .. => true
  | .productObs .. => true
  | _ => false

theorem ModuleObs.ofSession_not_moduleOnly {LaterOp : Type → Type} (o : Obs) :
    (ModuleObs.ofSession (LaterOp := LaterOp) o).moduleOnly = false := by
  cases o <;> rfl

theorem filter_map_ofSession {LaterOp : Type → Type} (xs : List Obs) :
    (xs.map (ModuleObs.ofSession (LaterOp := LaterOp))).filter (fun o => !o.moduleOnly) =
      xs.map ModuleObs.ofSession := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ModuleObs.ofSession_not_moduleOnly, ih]

theorem viewStates_filter {LaterOp : Type → Type} (J : ModuleJournal) (idx : Nat) :
    (J.viewStates (LaterOp := LaterOp) idx).filter (fun o => !o.moduleOnly) = [] := by
  rw [List.filter_eq_nil_iff]
  intro o ho
  simp only [ModuleJournal.viewStates, List.mem_flatMap, List.mem_append, List.mem_filterMap,
    Option.mem_toList, Option.map_eq_some_iff] at ho
  obtain ⟨_, _, ho | ho⟩ := ho
  · obtain ⟨_, _, rfl⟩ := ho; simp [ModuleObs.moduleOnly]
  · obtain ⟨_, _, _, _, rfl⟩ := ho; simp [ModuleObs.moduleOnly]

/-- The journal invariant on a run of session calls: no input has a segment, and every frame on a stack has a
recorded mark. -/
structure SessionJournalInv (J : ModuleJournal) : Prop where
  segments : ∀ i, J.segments i = []
  marks : ∀ i ij fr, J.session.inputs i = some ij → fr ∈ ij.frames → (J.saved fr.tokenId).isSome

theorem SessionJournalInv.empty : SessionJournalInv ModuleJournal.empty :=
  ⟨fun _ => rfl, fun _ _ _ h => by simp [ModuleJournal.empty, Journal.empty] at h⟩

/-- A saved-frame observation of `current` is a frame on a live input's stack. -/
theorem mem_current_savedFrame {s : Journal} {idx eidx : Nat} {iid : InputId} {fr : FrameState}
    (h : Obs.savedFrame eidx iid fr ∈ current idx s) : ∃ ij, s.inputs iid = some ij ∧ fr ∈ ij.frames := by
  unfold current at h
  generalize s.liveIds = l at h
  induction l with
  | nil => simp at h
  | cons j js ih =>
    simp only [List.foldr_cons] at h
    split at h
    · exact ih h
    · rename_i ij hj
      simp only [List.mem_cons, reduceCtorEq, List.mem_append, List.mem_map, Obs.savedFrame.injEq,
        false_or] at h
      rcases h with ⟨fr', hfr', -, rfl, rfl⟩ | h
      · exact ⟨ij, hj, hfr'⟩
      · exact ih h

theorem current_lift {LaterOp : Type → Type} {J : ModuleJournal} (hinv : SessionJournalInv J) (idx : Nat) :
    (current idx J.session).map (J.lift (LaterOp := LaterOp)) = (current idx J.session).map ModuleObs.ofSession := by
  apply List.map_congr_left
  intro o ho
  apply ModuleJournal.lift_eq_ofSession J o hinv.segments
  rintro eidx iid fr rfl
  obtain ⟨ij, hij, hfr⟩ := mem_current_savedFrame ho
  exact hinv.marks iid ij fr hij hfr

/-- Under the invariant, the bookkeeping after a session call emits nothing: a successful rollback of the top frame
finds its mark recorded. -/
theorem afterSession_more {LaterOp : Type → Type} {J : ModuleJournal} {pre : Journal} {idx : Nat} {call : Call}
    {ret : CallReturn call} {post : EndHostState}
    (hmarks : ∀ i ij fr, pre.inputs i = some ij → fr ∈ ij.frames → (J.saved fr.tokenId).isSome) :
    (J.afterSession (LaterOp := LaterOp) pre idx call ret post).2 = [] := by
  unfold ModuleJournal.afterSession
  repeat' split
  all_goals (try rfl)
  rename_i top hbind htok _ hsaved
  obtain ⟨ij, hij, hhead⟩ := Option.bind_eq_some_iff.mp hbind
  have hmem : top ∈ ij.frames := List.mem_of_mem_head? hhead
  have := hmarks _ ij top hij hmem
  simp_all

/-- The bookkeeping records a mark at a successful checkpoint whose input is in the post-state. -/
theorem afterSession_checkpoint {LaterOp : Type → Type} {J : ModuleJournal} {pre : Journal} {idx : Nat}
    {i : InputId} {tid : TokenId} {post : EndHostState} (hpost : (post.inputs i).isSome) :
    (((J.afterSession (LaterOp := LaterOp) pre idx (.checkpoint i) (.Ok tid) post).1).saved tid).isSome := by
  obtain ⟨inp, hinp⟩ := Option.isSome_iff_exists.mp hpost
  simp [ModuleJournal.afterSession, hinp]

/-- One session event of a run of session calls: the M1 journal advances by M1's `advance`, the invariant holds
after it, and its observations are M1's as `ofSession`. -/
theorem advance_session_step {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    {J : ModuleJournal} (hinv : SessionJournalInv J) (index : Nat) (call : Call) (pre : EndHostState)
    (ret : CallReturn call) (post : EndHostState) (obs : EndHostObs) :
    let cev := sessionEventAt index call ret pre post obs
    let r := J.advance (LaterOp := LaterOp) I ⟨index, .session call, pre, ret, post, obs⟩
    r.1.session = (advance J.session cev).1 ∧ SessionJournalInv r.1 ∧
      r.2 = (advance J.session cev).2.map ModuleObs.ofSession := by
  intro cev r
  let K : ModuleJournal := { J with session := (advance J.session cev).1 }
  let q := K.afterSession (LaterOp := LaterOp) J.session J.session.nextEvent call ret post
  have hr : r = (q.1, (advance J.session cev).2.map q.1.lift ++ q.2) := rfl
  have hsession : q.1.session = (advance J.session cev).1 := afterSession_session K _ _ _ _ _
  have hseg : ∀ i, q.1.segments i = [] := afterSession_segments (fun i => hinv.segments i)
  have hmore : q.2 = [] := afterSession_more (fun i ij fr hij hfr => hinv.marks i ij fr hij hfr)
  refine ⟨by rw [hr]; exact hsession, ⟨by rw [hr]; exact hseg, ?_⟩, ?_⟩
  · rw [hr]
    intro i ij fr hij hfr
    rw [hsession] at hij
    rcases advance_frames hij hfr with ⟨ij0, hij0, hfr0⟩ | hnew
    · exact afterSession_saved (hinv.marks i ij0 fr hij0 hfr0)
    · cases call <;> simp only [cev, sessionEventAt] at hnew
      rename_i j
      cases ret with
      | Err _ => exact hnew.elim
      | Ok tid =>
        obtain ⟨rfl, htok, hpost⟩ := hnew
        rw [htok]
        exact afterSession_checkpoint (by simpa [EndHostState.session] using hpost)
  · rw [hr, hmore, List.append_nil]
    apply List.map_congr_left
    intro o ho
    apply ModuleJournal.lift_eq_ofSession q.1 o hseg
    rintro eidx iid fr rfl
    exact absurd rfl (advance_no_savedFrame ho eidx iid fr)

/-- A prefix of session calls only. -/
def SessionOnly {LaterOp : Type → Type} (p : EndPrefix LaterOp) : Prop :=
  ∀ ev ∈ p, ∃ call, ev.call = .session call

/-- The session projection of a module prefix: each session event as the M1 event it projects to. -/
def sessionPrefix {LaterOp : Type → Type} : EndPrefix LaterOp → RustPrefix
  | [] => []
  | ⟨index, .session call, pre, ret, post, obs⟩ :: rest =>
    sessionEventAt index call ret pre post obs :: sessionPrefix rest
  | _ :: rest => sessionPrefix rest

theorem moduleScanAux_session {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b) :
    ∀ (p : EndPrefix LaterOp) (J : ModuleJournal) (os : List (ModuleObs LaterOp)) (os' : List Obs),
      SessionOnly p → SessionJournalInv J → os.filter (fun o => !o.moduleOnly) = os'.map ModuleObs.ofSession →
      (moduleScanAux I J os p).2.filter (fun o => !o.moduleOnly) =
        (scanAux J.session os' (sessionPrefix p)).2.map ModuleObs.ofSession
  | [], _, _, _, _, _, h => by simpa [moduleScanAux, scanAux, sessionPrefix] using h
  | ev :: rest, J, os, os', hp, hinv, h => by
    obtain ⟨call, hcall⟩ := hp ev List.mem_cons_self
    rcases ev with ⟨index, evcall, pre, ret, post, obs⟩
    simp only at hcall
    subst hcall
    obtain ⟨hs, hinv', hobs⟩ := advance_session_step (LaterOp := LaterOp) I hinv index call pre ret post obs
    simp only [moduleScanAux, sessionPrefix, scanAux]
    rw [← hs]
    apply moduleScanAux_session I rest _ _ _ (fun ev hev => hp ev (List.mem_cons_of_mem _ hev)) hinv'
    simp only [List.filter_append, h, hobs, filter_map_ofSession, current_lift hinv', viewStates_filter,
      List.append_nil, List.map_append, List.map_cons, List.map_nil, boundaryObs, ModuleObs.ofSession]
    rfl

/-- On a prefix of session calls only, the module observations other than the module-only kinds are M1's
observations of the session projection, each as `ofSession`. -/
theorem moduleObservations_session {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    (p : EndPrefix LaterOp) (hp : SessionOnly p) :
    (moduleObservations I p).filter (fun o => !o.moduleOnly) =
      (observations (sessionPrefix p)).map ModuleObs.ofSession :=
  moduleScanAux_session I p ModuleJournal.empty [] [] hp SessionJournalInv.empty rfl

end Leap.EndStatement
