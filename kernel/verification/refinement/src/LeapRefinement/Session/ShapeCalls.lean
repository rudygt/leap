module

public import LeapRefinement.Session.Shape

/-!
# The shape of every call's journal transition
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

theorem obs_disc {s : Journal} {idx : Nat} {ev : CallEvent} (r : String) :
    ∀ o ∈ [Obs.discrepancy idx r], ObsMove s idx ev o := by
  intro o ho
  simp only [List.mem_singleton] at ho
  exact .inl ⟨r, ho⟩

theorem obs_nil {s : Journal} {idx : Nat} {ev : CallEvent} : ∀ o ∈ ([] : List Obs), ObsMove s idx ev o := by
  simp

theorem obs_one {s : Journal} {idx : Nat} {ev : CallEvent} {o₀ : Obs} (h : ObsMove s idx ev o₀) :
    ∀ o ∈ [o₀], ObsMove s idx ev o := by
  intro o ho
  simp only [List.mem_singleton] at ho
  exact ho ▸ h

theorem shape_newInput (s : Journal) (idx : Nat) (threads : NonZeroUsize) (pre : HostState)
    (ret : InputId) (post : HostState) (obs : HostObs (.newInput threads)) :
    ShapeAt s idx ⟨.newInput threads, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hq : post.inputs ret with
  | none => simp only [advanceAt, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some inp => simp only [advanceAt, hq]; exact ⟨entriesMove_fresh rfl rfl, obs_nil⟩

/-- A builder only records the poison bit and arenas of its input. -/
theorem shape_builder {s : Journal} {idx : Nat} {ev : CallEvent} {iid : InputId} {post : HostState}
    (r : String)
    (h : advanceAt s idx ev =
      match s.inputs iid, post.inputs iid with
      | some ij, some inp =>
        (s.setInput iid { ij with failed := inp.transaction_failed, arenas := captureArenas inp }, [])
      | _, _ => (s, [.discrepancy idx r])) : ShapeAt s idx ev := by
  rw [ShapeAt, h]
  cases hs : s.inputs iid with
  | none => exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
    cases hq : post.inputs iid with
    | none => exact ⟨entriesMove_self _ _, obs_disc _⟩
    | some inp => exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩), obs_nil⟩

theorem shape_strName (s : Journal) (idx : Nat) (iid : InputId) (pfx : U32) (str : String)
    (pre : HostState) (ret : U32) (post : HostState) (obs : HostObs (.strName iid pfx str)) :
    ShapeAt s idx ⟨.strName iid pfx str, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shape_numName (s : Journal) (idx : Nat) (iid : InputId) (pfx : U32) (k : BigUint)
    (pre : HostState) (ret : U32) (post : HostState) (obs : HostObs (.numName iid pfx k)) :
    ShapeAt s idx ⟨.numName iid pfx k, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shape_level (s : Journal) (idx : Nat) (iid : InputId) (u : Kernel.level_ast.Univ)
    (pre : HostState) (ret : U32) (post : HostState) (obs : HostObs (.level iid u)) :
    ShapeAt s idx ⟨.level iid u, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shape_node (s : Journal) (idx : Nat) (iid : InputId) (e : Kernel.expr_ast.Node)
    (pre : HostState) (ret : U32) (post : HostState) (obs : HostObs (.node iid e)) :
    ShapeAt s idx ⟨.node iid e, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shape_declare (s : Journal) (idx : Nat) (iid : InputId) (d : Kernel.declaration.Declaration)
    (pre : HostState) (ret : core.result.Result Unit KernelError) (post : HostState)
    (obs : HostObs (.declare iid d)) :
    ShapeAt s idx ⟨.declare iid d, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hp : pre.inputs iid with
  | none => simp only [advanceAt, hs, hp]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some preInp =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hp, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok u =>
    cases u
    simp only [advanceAt, hs, hp, hq]
    split
    · exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩),
        obs_one (.inr ⟨iid, ij, hs, .inl ⟨_, _, rfl⟩⟩)⟩
    · exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩),
        obs_one (.inr ⟨iid, ij, hs, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩)⟩
  | Err e =>
    simp only [advanceAt, hs, hp, hq]
    exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩), obs_one (obsMove_retained hs)⟩

/-- The settle-or-retain branch of a refused call with an opening flush. -/
theorem shape_settleOrRetain {s : Journal} {idx : Nat} {ev : CallEvent} {iid : InputId}
    {ij : InputJournal} {postInp : Kernel.parse.Input} (hs : s.inputs iid = some ij)
    (hq : drainedBool postInp = true → SettlesQueue iid ev) :
    EntriesMove s ev
        (if drainedBool postInp = true then
          (s.setInput iid
            { ij with
              H := ij.H.appendSubmitted ij.Q
              Q := []
              failed := postInp.transaction_failed
              arenas := captureArenas postInp
              installedKeys := settleInstalledKeys ij.installedKeys },
            [Obs.settledState idx iid (ij.H.appendSubmitted ij.Q) (captureArenas postInp)])
        else
          (s.setInput iid
            { ij with failed := postInp.transaction_failed, arenas := captureArenas postInp },
            [Obs.retainedPrefix idx iid ij.H (captureArenas postInp)])).1 ∧
      ∀ o ∈ (if drainedBool postInp = true then
          (s.setInput iid
            { ij with
              H := ij.H.appendSubmitted ij.Q
              Q := []
              failed := postInp.transaction_failed
              arenas := captureArenas postInp
              installedKeys := settleInstalledKeys ij.installedKeys },
            [Obs.settledState idx iid (ij.H.appendSubmitted ij.Q) (captureArenas postInp)])
        else
          (s.setInput iid
            { ij with failed := postInp.transaction_failed, arenas := captureArenas postInp },
            [Obs.retainedPrefix idx iid ij.H (captureArenas postInp)])).2, ObsMove s idx ev o := by
  split
  · rename_i hd
    exact ⟨entriesMove_setInput hs (.inr (.inl ⟨hq hd, rfl, fun f hf => .inl hf⟩)),
      obs_one (obsMove_settled hs (hq hd))⟩
  · exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩), obs_one (obsMove_retained hs)⟩

theorem shape_flush (s : Journal) (idx : Nat) (iid : InputId) (pre : HostState)
    (ret : core.result.Result Unit KernelError) (post : HostState) (obs : HostObs (.flush iid)) :
    ShapeAt s idx ⟨.flush iid, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok u =>
    cases u
    simp only [advanceAt, hs, hq]
    have hsq : SettlesQueue iid ⟨.flush iid, pre, .Ok (), post, obs⟩ := ⟨rfl, trivial⟩
    exact ⟨entriesMove_setInput hs (.inr (.inl ⟨hsq, rfl, fun f hf => .inl hf⟩)),
      obs_one (obsMove_settled hs hsq)⟩
  | Err e =>
    simp only [advanceAt, hs, hq]
    exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩), obs_one (obsMove_retained hs)⟩

theorem shape_checkpoint (s : Journal) (idx : Nat) (iid : InputId) (pre : HostState)
    (ret : core.result.Result TokenId KernelError) (post : HostState)
    (obs : HostObs (.checkpoint iid)) :
    ShapeAt s idx ⟨.checkpoint iid, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok tid =>
    have hsq : SettlesQueue iid ⟨.checkpoint iid, pre, .Ok tid, post, obs⟩ := ⟨rfl, trivial⟩
    cases ho : post.tokenOwnerIds tid with
    | none => simp only [advanceAt, hs, hq, ho]; exact ⟨entriesMove_self _ _, obs_disc _⟩
    | some oid =>
      simp only [advanceAt, hs, hq, ho]
      refine ⟨entriesMove_setInput hs (.inr (.inl ⟨hsq, rfl, ?_⟩)), obs_one (obsMove_settled hs hsq)⟩
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact .inr rfl
      · exact .inl hf
  | Err e =>
    simp only [advanceAt, hs, hq]
    exact shape_settleOrRetain hs (fun hd => ⟨rfl, postInp, hq, (drainedBool_iff _).mp hd⟩)

theorem shape_commit (s : Journal) (idx : Nat) (iid : InputId) (tid : TokenId) (pre : HostState)
    (ret : core.result.Result Unit KernelError) (post : HostState)
    (obs : HostObs (.commitCp iid tid)) :
    ShapeAt s idx ⟨.commitCp iid tid, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok u =>
    cases u
    have hsq : SettlesQueue iid ⟨.commitCp iid tid, pre, .Ok (), post, obs⟩ := ⟨rfl, trivial⟩
    cases hf : ij.frames with
    | nil => simp only [advanceAt, hs, hq, hf]; exact ⟨entriesMove_self _ _, obs_disc _⟩
    | cons fr rest =>
      simp only [advanceAt, hs, hq, hf]
      split
      · exact ⟨entriesMove_setInput hs (.inr (.inl ⟨hsq, rfl,
          fun f h => .inl (by rw [hf]; exact List.mem_cons_of_mem _ h)⟩)), obs_one (obsMove_settled hs hsq)⟩
      · exact ⟨entriesMove_self _ _, obs_disc _⟩
  | Err e =>
    simp only [advanceAt, hs, hq]
    exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩), obs_one (obsMove_retained hs)⟩

theorem shape_rollback (s : Journal) (idx : Nat) (iid : InputId) (tid : TokenId) (pre : HostState)
    (ret : core.result.Result Unit KernelError) (post : HostState)
    (obs : HostObs (.rollbackCp iid tid)) :
    ShapeAt s idx ⟨.rollbackCp iid tid, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok u =>
    cases u
    cases hf : ij.frames with
    | nil => simp only [advanceAt, hs, hq, hf]; exact ⟨entriesMove_self _ _, obs_disc _⟩
    | cons fr rest =>
      have hmem : fr ∈ ij.frames := by rw [hf]; exact List.mem_cons_self
      simp only [advanceAt, hs, hq, hf]
      split
      · exact ⟨entriesMove_setInput hs (.inr (.inr ⟨fr, hmem, rfl,
          fun f h => by rw [hf]; exact List.mem_cons_of_mem _ h⟩)),
          obs_one (.inr ⟨iid, ij, hs, .inr (.inr (.inr (.inr (.inl ⟨fr, hmem, _, rfl⟩))))⟩)⟩
      · exact ⟨entriesMove_self _ _, obs_disc _⟩
  | Err e =>
    simp only [advanceAt, hs, hq]
    exact ⟨entriesMove_setInput hs (.inl ⟨rfl, rfl⟩), obs_one (obsMove_retained hs)⟩

/-- The settled entry and the two observations of a successful query. -/
theorem shape_queryOk {s : Journal} {idx : Nat} {ev : CallEvent} {iid : InputId} {ij : InputJournal}
    {postInp : Kernel.parse.Input} {o : Obs} (hs : s.inputs iid = some ij) (hsq : SettlesQueue iid ev)
    (ho : ∃ k ps a1 a2 n res pa qa,
      o = .queryObs idx iid (ij.H.appendSubmitted ij.Q) k ps a1 a2 n res pa qa) :
    EntriesMove s ev (s.setInput iid
          { ij with
            H := ij.H.appendSubmitted ij.Q
            Q := []
            failed := postInp.transaction_failed
            arenas := captureArenas postInp
            installedKeys := settleInstalledKeys ij.installedKeys }) ∧
      ∀ o' ∈ [Obs.settledState idx iid (ij.H.appendSubmitted ij.Q) (captureArenas postInp), o],
        ObsMove s idx ev o' := by
  refine ⟨entriesMove_setInput hs (.inr (.inl ⟨hsq, rfl, fun f hf => .inl hf⟩)), ?_⟩
  intro o' ho'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
  rcases ho' with rfl | rfl
  · exact obsMove_settled hs hsq
  · obtain ⟨k, ps, a1, a2, n, res, pa, qa, rfl⟩ := ho
    exact .inr ⟨iid, ij, hs, .inr (.inr (.inr (.inr (.inr ⟨k, ps, a1, a2, n, res, pa, qa, hsq, rfl⟩))))⟩

theorem shape_whnf (s : Journal) (idx : Nat) (iid : InputId) (params : List U32) (e : U32)
    (n : Usize) (pre : HostState) (ret : core.result.Result U32 KernelError) (post : HostState)
    (obs : HostObs (.whnfUnder iid params e n)) :
    ShapeAt s idx ⟨.whnfUnder iid params e n, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hp : pre.inputs iid with
  | none => simp only [advanceAt, hs, hp]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some preInp =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hp, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok res =>
    simp only [advanceAt, hs, hp, hq]
    exact shape_queryOk hs ⟨rfl, trivial⟩ ⟨_, _, _, _, _, _, _, _, rfl⟩
  | Err err =>
    simp only [advanceAt, hs, hp, hq]
    exact shape_settleOrRetain hs (fun hd => ⟨rfl, postInp, hq, (drainedBool_iff _).mp hd⟩)

theorem shape_infer (s : Journal) (idx : Nat) (iid : InputId) (params : List U32) (e : U32)
    (n : Usize) (pre : HostState) (ret : core.result.Result U32 KernelError) (post : HostState)
    (obs : HostObs (.inferUnder iid params e n)) :
    ShapeAt s idx ⟨.inferUnder iid params e n, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hp : pre.inputs iid with
  | none => simp only [advanceAt, hs, hp]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some preInp =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hp, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok res =>
    simp only [advanceAt, hs, hp, hq]
    exact shape_queryOk hs ⟨rfl, trivial⟩ ⟨_, _, _, _, _, _, _, _, rfl⟩
  | Err err =>
    simp only [advanceAt, hs, hp, hq]
    exact shape_settleOrRetain hs (fun hd => ⟨rfl, postInp, hq, (drainedBool_iff _).mp hd⟩)

theorem shape_defEq (s : Journal) (idx : Nat) (iid : InputId) (params : List U32) (a b : U32)
    (n : Usize) (pre : HostState) (ret : core.result.Result Bool KernelError) (post : HostState)
    (obs : HostObs (.defEqUnder iid params a b n)) :
    ShapeAt s idx ⟨.defEqUnder iid params a b n, pre, ret, post, obs⟩ := by
  rw [ShapeAt]
  cases hs : s.inputs iid with
  | none => simp only [advanceAt, hs]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some ij =>
  cases hp : pre.inputs iid with
  | none => simp only [advanceAt, hs, hp]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some preInp =>
  cases hq : post.inputs iid with
  | none => simp only [advanceAt, hs, hp, hq]; exact ⟨entriesMove_self _ _, obs_disc _⟩
  | some postInp =>
  cases ret with
  | Ok res =>
    simp only [advanceAt, hs, hp, hq]
    exact shape_queryOk hs ⟨rfl, trivial⟩ ⟨_, _, _, _, _, _, _, _, rfl⟩
  | Err err =>
    simp only [advanceAt, hs, hp, hq]
    exact shape_settleOrRetain hs (fun hd => ⟨rfl, postInp, hq, (drainedBool_iff _).mp hd⟩)

theorem shape_inspect (s : Journal) (idx : Nat) (iid : InputId) (op : InspectOp)
    (pre : HostState) (ret : op.Ret) (post : HostState) (obs : HostObs (.inspect iid op)) :
    ShapeAt s idx ⟨.inspect iid op, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shape_viewOp (s : Journal) (idx : Nat) (iid : InputId) (op : ViewCallOp)
    (pre : HostState) (ret : U32) (post : HostState) (obs : HostObs (.viewOp iid op)) :
    ShapeAt s idx ⟨.viewOp iid op, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shape_releaseMem (s : Journal) (idx : Nat) (iid : InputId) (pre : HostState)
    (ret : core.result.Result Unit KernelError) (post : HostState) (obs : HostObs (.releaseMem iid)) :
    ShapeAt s idx ⟨.releaseMem iid, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shape_takeRelease (s : Journal) (idx : Nat) (iid : InputId) (pre : HostState)
    (ret : Bool) (post : HostState) (obs : HostObs (.takeRelease iid)) :
    ShapeAt s idx ⟨.takeRelease iid, pre, ret, post, obs⟩ :=
  shape_builder (iid := iid) (post := post) "builder, inspection, naming or memory call on missing InputId" rfl

theorem shapeAt (s : Journal) (idx : Nat) (ev : CallEvent) : ShapeAt s idx ev := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | newInput => exact shape_newInput ..
  | strName => exact shape_strName ..
  | numName => exact shape_numName ..
  | level => exact shape_level ..
  | node => exact shape_node ..
  | declare => exact shape_declare ..
  | flush => exact shape_flush ..
  | checkpoint => exact shape_checkpoint ..
  | commitCp => exact shape_commit ..
  | rollbackCp => exact shape_rollback ..
  | whnfUnder => exact shape_whnf ..
  | inferUnder => exact shape_infer ..
  | defEqUnder => exact shape_defEq ..
  | inspect => exact shape_inspect ..
  | viewOp => exact shape_viewOp ..
  | releaseMem => exact shape_releaseMem ..
  | takeRelease => exact shape_takeRelease ..

end Leap.EndStatement
