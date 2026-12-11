import Layered.Stateful.DagTypes
import Layered.Stateful.DagHost
import Layered.Stateful.Module
import Layered.Stateful.ModuleImport
import Layered.Stateful.StepSim
import LeapRefinement.Statement.Runs
import LeapRefinement.Statement.Soundness
import LeapRefinement.EndStatement.Statement
import LeapRefinement.Statement.ConsistencyBridge
import LeapRefinement.Statement.AnswerSim
import LeapRefinement.Host.Concurrent

/-!
# Milestone 6d multi-process DAG simulation outline (`Layered.Stateful.DagSim`)

Outlines M6d (`stateful-layer-m6.md` §§4.1–4.2) against the rank-based site order
`InvImage (· < ·) W.rank` over `Model.Module.Dag` (`DagTransition`, `dag_model_sound`):
1. The serial step graph (`StepSessionM6`, `StepGraphM6`, `ExecPinnedM6`, `held_owners_distinct`), `RunsM6`
   over the concurrent host `ExecToConcurrentM6` (`Layered.Stateful.DagHost`), `thaw_in_run`, `CallM6.entry`,
   `InventoryModeledM6`. The call surface is in `Layered.Stateful.DagTypes`.
2. Open-checkpoint tracking (`OpenCp`, `cpStep`, `cpStackAt`, `OwnsModule`, `IsRollbackAtM6`,
   `RollsBackToM6`), rank-based causal wiring `DagWiring F`, `HasBlake3CollisionM6`, `ReadableM6`,
   `ReadableDag`, rank-terminating settled-declaration pass (`AcceptedStateM6`, `stepOwn`,
   `moduleDecls`, `freezeSite`, `acceptedDagState`, `acceptedDag`, `acceptedDagState_saved`),
   `DepClosedM6`, `QuotEqNameM6`, and `AnswerHoldsM6`.
3. Certified product registry (`CertSection`, `CertSnapshot`, `CertFrozen`, `CertReg`) and
   process-wide M6 host simulation invariant (`HostSimM6`).
4. Single-site DAG simulation lemmas (`dag_step_local`, `dag_step_import`,
   `dag_step_loadBootstrap`, `dag_step_thaw`) connecting `Layered.Stateful.Module` to
   `Model.DagTransition` and `Model.dag_transition_preserves`.
5. Well-founded strong induction along `W.wf` (`dag_trace_sim`), proved per-part consistency
   (`m6_depClosed_consistent`), and top-level assembly (`kernel_sound_dag`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

attribute [local instance] Classical.propDecidable


/-- The 14 non-checkpoint session calls lifted to `HostStateM6` (`stateful-layer-m6.md` §4.1),
preserving `tokens`, `nextTokenEvent`, `modTokens`, `nextModToken`, `frozens`, `nextFrozenId`,
and `nextOwner`. -/
def StepSessionNonCpM6 (c : Call) (pre : HostStateM6) (ret : CallReturn c) (post : HostStateM6) :
    Prop :=
  match c, ret with
  | .newInput threads, retId =>
      ∃ inp', parse.Input.new threads = .ok inp' ∧ retId = pre.nextInputId ∧
        post = pre.allocInput inp'
  | .strName iid pfx s, h =>
      ∃ (inp : parse.Input) (inp' : parse.Input) (hs : s.toUTF8.size ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.Input.str_name inp pfx (stringToStr s hs) = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .numName iid pfx k, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.num_name inp pfx k = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .level iid u, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.level inp u = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .node iid e, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.node inp e = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .declare iid d, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        declaration.Input.declare inp d = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .flush iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.flush inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .whnfUnder iid ps e n, r =>
      ∃ (inp : _) (inp' : _) (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.whnf_under inp (listToVec ps hp) e n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .inferUnder iid ps e n, r =>
      ∃ (inp : _) (inp' : _) (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.infer_under inp (listToVec ps hp) e n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .defEqUnder iid ps a b n, r =>
      ∃ (inp : _) (inp' : _) (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.is_def_eq_under inp (listToVec ps hp) a b n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .inspect iid op, r =>
      ∃ inp, pre.inputs iid = some inp ∧ op.run inp = .ok r ∧ post = pre
  | .viewOp iid op, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧ op.run inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .releaseMem iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.release_checking_memory inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .takeRelease iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.take_large_checking_release inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | _, _ => False

/-- All 17 session calls on `HostStateM6` (`stateful-layer-m6.md` §4.1): checkpoint ownership is
read directly from `Input.transaction` and `Checkpoint.owner`, with `checkpoint` draw-explicit. -/
def StepSessionM6 (c : Call) (pre : HostStateM6) (ret : CallReturn c) (post : HostStateM6) : Prop :=
  match c, ret with
  | .checkpoint iid, ret =>
      ∃ inp inp1 flushRet,
        pre.inputs iid = some inp ∧
        parse.Input.flush inp = .ok (flushRet, inp1) ∧
        match flushRet with
        | .Err e =>
            ret = .Err e ∧ post = pre.updateInput iid inp1
        | .Ok () =>
            ∃ drawAns nextOwner' inp' rawRet,
              DrawOwner pre.nextOwner drawAns nextOwner' ∧
              parse.transaction.Input.checkpoint_after_flush inp1 drawAns = .ok (rawRet, inp') ∧
              match rawRet with
              | .Ok cp =>
                  ret = .Ok (pre.nextTokenEvent, 0) ∧
                  post = { (pre.updateInput iid inp').allocToken cp with nextOwner := nextOwner' }
              | .Err e =>
                  ret = .Err e ∧
                  post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | .commitCp iid tid, ret =>
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        parse.transaction.Input.commit_checkpoint inp cp = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | .rollbackCp iid tid, ret =>
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        parse.transaction.Input.rollback inp cp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropToken tid
  | c, ret => StepSessionNonCpM6 c pre ret post

/-- One normally returning M6 step (`stateful-layer-m6.md` §4.1). -/
def StepGraphM6 (st : HostStateM6) (ev : CallEventM6) : Prop :=
  ev.pre = ev.hostObs.apply st ∧
  match ev with
  | ⟨.session c, pre, ret, post, _⟩ =>
      StepSessionM6 c pre ret post
  | ⟨.newRoot threads, pre, ret, post, _⟩ =>
      ∃ inp',
        parse.Input.new_root threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'
  | ⟨.nameNativeModule iid idx nm, pre, ret, post, _⟩ =>
      ∃ (inp : parse.Input) (inp' : parse.Input) (hn : nm.toUTF8.size ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.views.Input.name_native_module inp idx (stringToStr nm hn) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.enterRootView iid idx nm imports mask, pre, ret, post, _⟩ =>
      ∃ (inp : parse.Input) (inp' : parse.Input) (hn : nm.toUTF8.size ≤ Usize.max)
        (hi : imports.length ≤ Usize.max) (hm : mask.length ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.views.Input.enter_root_view inp idx (stringToStr nm hn)
          (abiSlice imports hi) (abiSlice mask hm) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.beginModuleArtifact iid arg, pre, ret, post, _⟩ =>
      ∃ inp inp' rawArg draw₁ draw₂ midOwner nextOwner' rawRet,
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        DrawOwner pre.nextOwner draw₁ midOwner ∧
        DrawOwner midOwner draw₂ nextOwner' ∧
        beginModuleArtifactDraw draw₁ draw₂ inp rawArg = .ok (rawRet, inp') ∧
        match rawRet with
        | .Ok rawCp =>
            ret = .Ok pre.nextModToken ∧
            post = { (pre.updateInput iid inp').allocModToken rawCp with nextOwner := nextOwner' }
        | .Err e =>
            ret = .Err e ∧
            post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | ⟨.commitModuleArtifact iid cp arg prov, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp rawArg rawRet,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        arg.AtABI rawArg ∧
        parse.artifact.io.Input.commit_module_artifact
          inp rawCp rawArg (abiProvenance prov) = .ok (rawRet, inp') ∧
        post = (pre.updateInput iid inp').dropModToken cp ∧
        match rawRet with
        | .Ok sec => ret = .Ok (bytesOfU8List sec.bytes.val, digestOfArray sec.hash)
        | .Err e => ret = .Err e
  | ⟨.rollbackModuleArtifact iid cp, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        parse.artifact.Input.rollback_module_artifact inp rawCp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropModToken cp
  | ⟨.importModuleArtifact iid arg bytes hash, pre, ret, post, _⟩ =>
      ∃ (inp : _) (inp' : _) (rawArg : _) (hb : bytes.length ≤ Usize.max) (draw₁ : _) (draw₂ : _) (midOwner : _) (nextOwner' : _) (rawRet : _),
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        DrawOwner pre.nextOwner draw₁ midOwner ∧
        DrawOwner midOwner draw₂ nextOwner' ∧
        importModuleArtifactDraw draw₁ draw₂
          inp rawArg (abiBytes bytes hb) (abiDigest hash) = .ok (rawRet, inp') ∧
        post = { pre.updateInput iid inp' with nextOwner := nextOwner' } ∧
        match rawRet with
        | .Ok p => ret = .Ok (provenanceOfRaw p)
        | .Err e => ret = .Err e
  | ⟨.writeBootstrap iid _path secs tc, pre, ret, post, _⟩ =>
      ∃ inp,
        pre.inputs iid = some inp ∧
        post = pre ∧
        match ret with
        | .Ok bytes => WriteBootstrapBytes inp secs tc bytes
        | .Err _ => True
  | ⟨.loadBootstrapMapped bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ (backing : Backing) (rawRet : _),
        BackingBytes backing bytes ∧
        LoadBootstrapStep false backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e => ret = .Err e ∧ post = pre
  | ⟨.loadBootstrapMappedRoot bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ (backing : Backing) (rawRet : _),
        BackingBytes backing bytes ∧
        LoadBootstrapStep true backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e => ret = .Err e ∧ post = pre
  | ⟨.freeze iid, pre, ret, post, _⟩ =>
      ∃ inp rawRet,
        pre.inputs iid = some inp ∧
        snapshot.thaw.freeze inp = .ok rawRet ∧
        match rawRet with
        | .Ok arcFr =>
            ret = .Ok pre.nextFrozenId ∧
            post = (pre.dropInput iid).allocFrozen arcFr
        | .Err (e, inp') =>
            ret = .Err e ∧
            post = pre.updateInput iid inp'
  | ⟨.thaw fid threads, pre, ret, post, _⟩ =>
      ∃ arcFr inp',
        pre.frozens fid = some arcFr ∧
        snapshot.thaw.thaw arcFr threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'

/-- Serial step-graph prefix pinned to build `b` (`stateful-layer-m6.md` §4.1). -/
inductive ExecPinnedM6 (b : BuildIdentity) : List CallEventM6 → Prop where
  | nil : b.kernel = extractedImage → ExecPinnedM6 b ([] : List _)
  | snoc {p : List CallEventM6} {ev : CallEventM6} :
      ExecPinnedM6 b p → StepGraphM6 (endStateM6 p) ev → ExecPinnedM6 b (p ++ [ev])

/-- The transcripts of one process's runs of build `b`: the returns of a concurrent host run. -/
def RunsM6 (b : BuildIdentity) (tr : TranscriptM6) : Prop :=
  ∃ pref, (∃ σ, ExecToConcurrentM6 b pref σ) ∧ tr = pref.map fun ev => ⟨ev.call, ev.ret⟩

/-- The owners of checkpoints the caller currently holds in `st`. -/
def heldOwners (st : HostStateM6) (o : U64) : Prop :=
  (∃ tid cp, st.tokens tid = some cp ∧ cp.owner = o) ∨
  (∃ m mcp, st.modTokens m = some mcp ∧ (mcp.publication.owner = o ∨ mcp.module.owner = o))

/-- Distinctness and `nextOwner` bound of all held checkpoint owners along `ExecPinnedM6`
(`stateful-layer-m6.md` §4.1). -/
theorem held_owners_distinct {b p} (hrun : ExecPinnedM6 b p) :
    let st := endStateM6 p
    (∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ → c₁.owner = c₂.owner → t₁ = t₂) ∧
    (∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
       (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
        c₁.publication.owner = c₂.module.owner) → m₁ = m₂) ∧
    (∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner) ∧
    (∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
       c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner) ∧
    (∀ o, heldOwners st o → o.val ≤ st.nextOwner.val) ∧
    (∀ iid inp o, st.inputs iid = some inp → inp.transaction = some o → o.val ≤ st.nextOwner.val) := by
  sorry

/-- Every `thaw` in a run cites a unique earlier `Ok` `freeze` in the same run. -/
theorem thaw_in_run {b tr i fid threads iid'} (hrun : RunsM6 b tr)
    (hi : tr[i]? = some (⟨.thaw fid threads, iid'⟩ : EventM6)) :
    ∃ (j : Nat) (iidF : InputId), j < i ∧ tr[j]? = some (⟨.freeze iidF, .Ok fid⟩ : EventM6) ∧
      ∀ (j' : Nat) (iidF' : InputId), tr[j']? = some (⟨.freeze iidF', .Ok fid⟩ : EventM6) → j' = j ∧ iidF' = iidF := by
  sorry

/-- The ABI entry a `CallM6` invokes (`stateful-layer-m6.md` §4.1). -/
def CallM6.entry : CallM6 → AbiEntry
  | .session c => c.entry
  | .newRoot _ => .inputNewRoot
  | .nameNativeModule .. => .nameNativeModule
  | .enterRootView .. => .enterRootView
  | .beginModuleArtifact .. => .beginModuleArtifact
  | .commitModuleArtifact .. => .commitModuleArtifact
  | .rollbackModuleArtifact .. => .rollbackModuleArtifact
  | .importModuleArtifact .. => .importModuleArtifact
  | .writeBootstrap .. => .snapshotWriteBootstrap
  | .loadBootstrapMapped .. => .snapshotLoadBootstrapMapped
  | .loadBootstrapMappedRoot .. => .snapshotLoadBootstrapMappedRoot
  | .freeze _ => .snapshotFreeze
  | .thaw .. => .snapshotThaw

/-- Every `leap-kernel` entry point invoked by either consumer of build `b` is modeled by `CallM6`,
except the stateless ABI-fingerprint helper `snapshot::path`. -/
def InventoryModeledM6 (b : BuildIdentity) : Prop :=
  ∀ e, e ∈ b.elaborator.inventory ∨ e ∈ b.cli.inventory →
    e = .snapshotPath ∨ ∃ c : CallM6, c.entry = e

def CallM6.targetInput : CallM6 → Option InputId
  | .session c => Leap.Statement.Call.targetInput c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw .. => none
  | .nameNativeModule iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .writeBootstrap iid .. | .freeze iid => some iid

def EventM6.input? (ev : EventM6) : Option InputId :=
  match ev.call, ev.ret with
  | .session (.newInput _), iid => some iid
  | .newRoot _, iid => some iid
  | .thaw _ _, iid => some iid
  | .loadBootstrapMapped .., .Ok iid => some iid
  | .loadBootstrapMappedRoot .., .Ok iid => some iid
  | c, _ => c.targetInput

/-! ### 2. Open checkpoints, rollbacks, rank-based `DagWiring`, `ReadableDag`, and `acceptedDag` -/

/-- Open checkpoints tracked from a single run's transcript (`stateful-layer-m6.md` §4.1). -/
inductive OpenCp where
  | session (tid : TokenId)
  | modOuter (cp : ModuleTokenId)
  | modInner (cp : ModuleTokenId)
  deriving DecidableEq

/-- Effect of one event on the open checkpoint stack of `iid`, innermost first. -/
def cpStep (iid : InputId) (ev : EventM6) (s : List OpenCp) : List OpenCp :=
  if ev.input? ≠ some iid then s else
  match ev.call, ev.ret with
  | .session (.checkpoint _), .Ok tid => .session tid :: s
  | .session (.commitCp _ tid), .Ok () | .session (.rollbackCp _ tid), .Ok () =>
      match s with
      | .session t :: rest => if t = tid then rest else s
      | _ => s
  | .beginModuleArtifact _ _, .Ok cp => .modInner cp :: .modOuter cp :: s
  | .commitModuleArtifact _ cp _ _, _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match s with
      | .modInner a :: .modOuter b :: rest => if a = cp ∧ b = cp then rest else s
      | _ => s
  | .thaw _ _, _ | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ => []
  | _, _ => s

def cpStackAt (tr : TranscriptM6) (i : Nat) (iid : InputId) : List OpenCp :=
  (tr.take i).foldl (fun s ev => cpStep iid ev s) ([] : List _)

/-- Before event `i`, `cp` is the innermost open checkpoint of `iid`. -/
def OwnsModule (tr : TranscriptM6) (i : Nat) (iid : InputId) (cp : ModuleTokenId) : Prop :=
  ∃ rest, cpStackAt tr i iid = .modInner cp :: .modOuter cp :: rest

/-- All section byte vectors emitted by `Ok` `commitModuleArtifact` events across `F`. -/
def emittedSectionsM6 (F : List TranscriptM6) : List (List UInt8) :=
  F.flatMap fun tr => tr.filterMap fun ev =>
    match ev.call, ev.ret with
    | .commitModuleArtifact .., .Ok (bytes, _) => some bytes
    | _, _ => none

/-- Explicit BLAKE3 collision between two distinct module sections written by runs in `F`. -/
def HasBlake3CollisionM6 (F : List TranscriptM6) : Prop :=
  ∃ s₁ ∈ emittedSectionsM6 F, ∃ s₂ ∈ emittedSectionsM6 F,
    s₁ ≠ s₂ ∧ blake3M6 s₁ = blake3M6 s₂

theorem hasBlake3CollisionM6_iff_not_noHashCollision (F : List TranscriptM6) :
    HasBlake3CollisionM6 F ↔ ¬ Model.NoHashCollision blake3M6 (emittedSectionsM6 F) := by
  unfold HasBlake3CollisionM6 Model.NoHashCollision
  constructor
  · rintro ⟨s₁, h₁, s₂, h₂, hne, hEq⟩ hnc
    exact hne (hnc s₁ h₁ s₂ h₂ hEq)
  · intro h
    push Not at h
    obtain ⟨s₁, h₁, s₂, h₂, hEq, hne⟩ := h
    exact ⟨s₁, h₁, s₂, h₂, hne, hEq⟩

/-- Rank-based causal wiring of a finite acyclic family `F` (`stateful-layer-m6.md` §4.1):
`rank` increases strictly along every step of every run and along every import or snapshot edge,
covering concurrent processes sharing a cache or artifact store. -/
structure DagWiring (F : List TranscriptM6) where
  rank : Model.DagSite → Nat
  rankStep : ∀ r s, rank ⟨r, s⟩ < rank ⟨r, s + 1⟩
  importSrc : Model.DagSite → Option Model.DagSite
  snapshotSrc : Model.DagSite → Option Model.DagSite
  acyclic : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) → rank t < rank s
  importMatch : ∀ (k i : Nat) (trK : TranscriptM6) (iid : InputId)
      (arg : AbiModuleArg) (bytes : List UInt8) (hash : Model.Digest) (prov : Model.Provenance),
      F[k]? = some trK →
      trK[i]? = some (⟨.importModuleArtifact iid arg bytes hash, .Ok prov⟩ : EventM6) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (cpJ : ModuleTokenId)
        (argJ : AbiModuleArg) (provJ : Model.Provenance),
        importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, hash)⟩ : EventM6)
  snapshotMatch : ∀ (k i : Nat) (trK : TranscriptM6) (ev : EventM6)
      (bytes : List UInt8) (secsL : List (U32 × Model.Digest))
      (tcL : Model.Digest) (threads : NonZeroUsize) (iid' : InputId),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String)
        (secsW : List (U32 × Model.Digest)) (tcW : Model.Digest),
        snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : EventM6)

/-- Whether event `i` of `tr` rolls back its input: an `Ok` session rollback, an `Ok` module
rollback, or a refused commit of the innermost open module (`OwnsModule tr i iid cp`). -/
def IsRollbackAtM6 (tr : TranscriptM6) (i : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCp iid tid), .Ok ()⟩) ∨
     (∃ iid cp, ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩) ∨
     (∃ iid cp M prov e, ev = ⟨.commitModuleArtifact iid cp M prov, .Err e⟩ ∧
        OwnsModule tr i iid cp))

/-- Event `i` returns its input to the state before event `j`, which opened the checkpoint. -/
def RollsBackToM6 (tr : TranscriptM6) (i j : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCp iid tid), .Ok ()⟩ ∧
        tr[j]? = some (⟨.session (.checkpoint iid), .Ok tid⟩ : EventM6)) ∨
     (∃ iid cp M,
        (ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩ ∨
         ∃ M' prov e, ev = ⟨.commitModuleArtifact iid cp M' prov, .Err e⟩ ∧
            OwnsModule tr i iid cp) ∧
        tr[j]? = some (⟨.beginModuleArtifact iid M, .Ok cp⟩ : EventM6)))

def NoRollbackBetweenM6 (tr : TranscriptM6) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ (k : Nat) (ev : EventM6), i₀ ≤ k → k < i →
    tr[k]? = some ev → ev.input? = some iid → ¬ IsRollbackAtM6 tr k

def SinceLastRollbackM6 (tr : TranscriptM6) (iid : InputId) (j i : Nat) : Prop :=
  NoRollbackBetweenM6 tr iid (j + 1) i

/-- The name-handle operand of a `ViewCallOp`. -/
def viewCallOpOperand : ViewCallOp → U32
  | .declarationName n => n
  | .displayName n => n

/-- Single-run `ReadableM6` (`stateful-layer-m6.md` §4.1). -/
structure ReadableM6 (tr : TranscriptM6) (ms : Nat → InputId → Meaning) : Prop where
  base : ∀ i iid, (ms i iid).name 0#u32 = some .anonymous ∧ (ms i iid).level 0#u32 = some .zero
  built : ∀ (i : Nat) (c : Call) (r : CallReturn c),
    tr[i]? = some (⟨.session c, r⟩ : EventM6) → BuilderAgrees (ms i) ⟨c, r⟩ (ms (i + 1))
  inspected : ∀ (i : Nat) (c : Call) (r : CallReturn c),
    tr[i]? = some (⟨.session c, r⟩ : EventM6) → InspectionAgrees (ms (i + 1)) ⟨c, r⟩
  named : ∀ (i : Nat) (iid : InputId) (op : ViewCallOp) (n : U32),
    tr[i]? = some (⟨.session (.viewOp iid op), n⟩ : EventM6) →
    ((ms i iid).name (viewCallOpOperand op)).isSome →
    ((ms (i + 1) iid).name n).isSome
  kept : ∀ (i : Nat) (ev : EventM6) (iid : InputId), tr[i]? = some ev →
    (ev.input? ≠ some iid ∨ ¬ IsRollbackAtM6 tr i) → ms i iid ≤ ms (i + 1) iid
  otherInput : ∀ (i : Nat) (ev : EventM6) (iid : InputId), tr[i]? = some ev →
    ev.input? ≠ some iid → ms (i + 1) iid = ms i iid
  restored : ∀ (i j : Nat) (ev : EventM6) (iid : InputId), tr[i]? = some ev →
    ev.input? = some iid → RollsBackToM6 tr i j → ms (i + 1) iid = ms j iid
  declared : ∀ (i : Nat) (iid : InputId) (raw : declaration.Declaration),
    tr[i]? = some (⟨.session (.declare iid raw), .Ok ()⟩ : EventM6) →
    ((ms i iid).readDecl raw).isSome

/-- Whether an M6 event is a successful bootstrap load (either normal or root). -/
def EventM6.IsOkLoad : EventM6 → Prop
  | ⟨.loadBootstrapMapped .., .Ok _⟩ => True
  | ⟨.loadBootstrapMappedRoot .., .Ok _⟩ => True
  | _ => False

/-- Site `⟨k, i⟩` is targeted as the snapshot source of some successful bootstrap load in `F`. -/
def ReliedWrite {F : List TranscriptM6} (W : DagWiring F) (k i : Nat) : Prop :=
  ∃ (s : Model.DagSite) (trS : TranscriptM6) (ev : EventM6),
    W.snapshotSrc s = some ⟨k, i⟩ ∧ F[s.run]? = some trS ∧ trS[s.step]? = some ev ∧ ev.IsOkLoad

/-- Strict site order induced by a rank-based `DagWiring`. -/
def DagWiring.lt {F : List TranscriptM6} (W : DagWiring F) : Model.DagSite → Model.DagSite → Prop :=
  InvImage (· < ·) W.rank

theorem DagWiring.wf {F : List TranscriptM6} (W : DagWiring F) : WellFounded W.lt :=
  InvImage.wf W.rank Nat.lt_wfRel.wf

theorem DagWiring.runMono {F : List TranscriptM6} (W : DagWiring F) (r s₁ s₂ : Nat)
    (h : s₁ < s₂) : W.lt ⟨r, s₁⟩ ⟨r, s₂⟩ := by
  induction s₂ with
  | zero => exact False.elim (Nat.not_lt_zero s₁ h)
  | succ s₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (W.rankStep r s₂)
    · exact W.rankStep r s₁

/-- Family-wide `ReadableDag`: `ReadableM6` per run, plus exact handle-meaning inheritance across
`thaw` and `loadBootstrapMapped{,Root}`. -/
structure ReadableDag (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) : Prop where
  perRun : ∀ (k : Nat) (tr : TranscriptM6), F[k]? = some tr → ReadableM6 tr (ms k)
  thawInherits : ∀ (k i j : Nat) (tr : TranscriptM6) (fid : FrozenId)
      (threads : NonZeroUsize) (iidF iid' : InputId),
      F[k]? = some tr → j < i →
      tr[j]? = some (⟨.freeze iidF, .Ok fid⟩ : EventM6) →
      tr[i]? = some (⟨.thaw fid threads, iid'⟩ : EventM6) →
      ms k (i + 1) iid' = ms k j iidF
  loadInherits : ∀ (k i : Nat) (trK : TranscriptM6) (ev : EventM6)
      (bytes : List UInt8) (secsL secsW : List (U32 × Model.Digest))
      (tcL tcW : Model.Digest) (threads : NonZeroUsize) (iid' : InputId)
      (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
      W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : EventM6) →
      ms k (i + 1) iid' = ms t.run t.step iidJ

/-- State of the transcript pass for one input (`stateful-layer-m6.md` §4.1). -/
structure AcceptedStateM6 where
  decls : List (Model.Decl × Bool)
  saved : List (OpenCp × List (Model.Decl × Bool))

def AcceptedStateM6.settle (st : AcceptedStateM6) : AcceptedStateM6 :=
  { st with decls := st.decls.map fun (d, _) => (d, true) }

def AcceptedStateM6.inherit (st : AcceptedStateM6) : AcceptedStateM6 :=
  { st.settle with saved := [] }

/-- Effect on `st` of an event of its own input needing nothing of the family. -/
def stepOwn (m : Meaning) (ev : EventM6) (st : AcceptedStateM6) : AcceptedStateM6 :=
  match ev.call, ev.ret with
  | .session (.declare _ raw), .Ok () =>
      match m.readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => Leap.Statement.Decl.primaryNames d'
          if (Leap.Statement.Decl.primaryNames d).all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .session (.flush _), .Ok ()
  | .session (.whnfUnder _ _ _ _), .Ok _
  | .session (.inferUnder _ _ _ _), .Ok _
  | .session (.defEqUnder _ _ _ _ _), .Ok _
  | .writeBootstrap _ _ _ _, .Ok _ => st.settle
  | .session (.checkpoint _), .Ok tid =>
      let s := st.settle
      { s with saved := (.session tid, s.decls) :: s.saved }
  | .session (.commitCp _ tid), .Ok () =>
      match st.saved with
      | (.session t, _) :: rest => if t = tid then { st.settle with saved := rest } else st
      | _ => st
  | .session (.rollbackCp _ tid), .Ok () =>
      match st.saved with
      | (.session t, snap) :: rest => if t = tid then ⟨snap, rest⟩ else st
      | _ => st
  | .beginModuleArtifact _ _, .Ok cp =>
      let s := st.settle
      { s with saved := (.modInner cp, s.decls) :: (.modOuter cp, s.decls) :: s.saved }
  | .commitModuleArtifact _ cp _ _, .Ok _ =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, _) :: rest =>
          if a = cp ∧ b = cp then { st.settle with saved := rest } else st
      | _ => st
  | .commitModuleArtifact _ cp _ _, .Err _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, snap) :: rest =>
          if a = cp ∧ b = cp then ⟨snap, rest⟩ else st
      | _ => st
  | _, _ => st

/-- Declarations a module commit publishes from its input's state before the commit event. -/
def moduleDecls (stBefore : AcceptedStateM6) (cp : ModuleTokenId) : List Model.Decl :=
  match stBefore.saved with
  | (.modInner a, _) :: (.modOuter b, snap) :: _ =>
      if a = cp ∧ b = cp then (stBefore.decls.drop snap.length).map (·.1) else ([] : List _)
  | _ => []

/-- The `freeze` of `tr` before event `i` that returned `fid`: its index `< i` and its input. -/
def freezeSite (tr : TranscriptM6) (i : Nat) (fid : FrozenId) : Option (Nat × InputId) :=
  (List.range i).findSome? fun j =>
    match (tr[j]? : Option EventM6) with
    | some ⟨.freeze iidF, .Ok f⟩ => if f = fid then some (j, iidF) else none
    | _ => none

theorem freezeSite_lt {tr : TranscriptM6} {i : Nat} {fid : FrozenId} {j : Nat} {iidF : InputId}
    (h : freezeSite tr i fid = some (j, iidF)) : j < i := by
  unfold freezeSite at h
  obtain ⟨j', hj', hval⟩ := List.exists_of_findSome?_eq_some h
  have hjlt : j' < i := List.mem_range.mp hj'
  cases hget : tr[j']? with
  | none => simp [hget] at hval
  | some ev =>
    rcases ev with ⟨c, r⟩
    cases c <;> simp [hget] at hval
    case freeze iid0 =>
      cases r <;> simp at hval
      case Ok f =>
        obtain ⟨_, rfl, _⟩ := hval
        exact hjlt

/-- Settled-declaration state of input `iid` of run `k` after the first `i` events of that run,
defined by well-founded recursion on `W.rank ⟨k, i⟩` (`stateful-layer-m6.md` §4.1). -/
def acceptedDagState (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (k i : Nat) (iid : InputId) : AcceptedStateM6 :=
  match i with
  | 0 => ⟨[], []⟩
  | i + 1 =>
    let st := acceptedDagState F W ms importRen k i iid
    match (F[k]?).bind (·[i]?) with
    | none => st
    | some ev =>
      if ev.input? ≠ some iid then st else
      match ev.call, ev.ret with
      | .thaw fid _, _ =>
          match hfr : (F[k]?).bind (freezeSite · i fid) with
          | some (j, iidF) =>
              have hlt : j < i := by
                cases hfk : F[k]? with
                | none => simp [hfk] at hfr
                | some tr => simp [hfk] at hfr; exact freezeSite_lt hfr
              (acceptedDagState F W ms importRen k j iidF).inherit
          | none => ⟨[], []⟩
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
          match hsrc : W.snapshotSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.step]?) with
              | some ⟨.writeBootstrap iidW _ _ _, .Ok _⟩ =>
                  (acceptedDagState F W ms importRen t.run t.step iidW).inherit
              | _ => ⟨[], []⟩
          | none => ⟨[], []⟩
      | .importModuleArtifact _ _ _ _, .Ok _ =>
          match hsrc : W.importSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.step]?) with
              | some ⟨.commitModuleArtifact iidW cp _ _, .Ok _⟩ =>
                  let src := acceptedDagState F W ms importRen t.run t.step iidW
                  let new := (moduleDecls src cp).map fun d => (d.rename (importRen ⟨k, i⟩), true)
                  { st.settle with decls := st.settle.decls ++ new }
              | _ => st
          | none => st
      | _, _ => stepOwn (ms k i iid) ev st
termination_by W.rank ⟨k, i⟩
decreasing_by
  all_goals first
    | exact W.rankStep k i
    | exact Nat.lt_trans (W.runMono k _ i hlt) (W.rankStep k i)
    | exact Nat.lt_trans (W.acyclic ⟨k, i⟩ t (Or.inr hsrc)) (W.rankStep k i)
    | exact Nat.lt_trans (W.acyclic ⟨k, i⟩ t (Or.inl hsrc)) (W.rankStep k i)

/-- Settled-declaration pass over an acyclic M6 family `F` wired under `W : DagWiring F`. -/
def acceptedDag (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (k i : Nat) (iid : InputId) : List Model.Decl :=
  ((acceptedDagState F W ms importRen k i iid).decls.filter (·.2)).map (·.1)

private theorem cpStackAt_succ (tr : TranscriptM6) (i : Nat) (iid : InputId) :
    cpStackAt tr (i + 1) iid =
      match tr[i]? with
      | none => cpStackAt tr i iid
      | some ev => cpStep iid ev (cpStackAt tr i iid) := by
  unfold cpStackAt
  cases hget : tr[i]? with
  | none =>
    have hle : tr.length ≤ i := by
      by_contra hlt
      have h' : tr[i]? = some tr[i] := List.getElem?_eq_getElem (Nat.lt_of_not_le hlt)
      rw [hget] at h'; cases h'
    rw [List.take_of_length_le (by omega), List.take_of_length_le hle]
  | some ev =>
    rw [List.take_succ, hget, Option.toList_some, List.foldl_append]
    rfl

private theorem stepOwn_saved_map (m : Meaning) (iid : InputId) (ev : EventM6) (st : AcceptedStateM6)
    (hinp : ev.input? = some iid)
    (hother : (∀ fid th r, ev ≠ ⟨.thaw fid th, r⟩) ∧
      (∀ bs secs tc th j, ev ≠ ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩) ∧
      (∀ bs secs tc th j, ev ≠ ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩)) :
    (stepOwn m ev st).saved.map Prod.fst = cpStep iid ev (st.saved.map Prod.fst) := by
  unfold cpStep
  rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
  rcases st with ⟨decls, saved⟩
  rcases ev with ⟨c, ret⟩
  match c, ret with
  | .session (.declare _ raw), .Ok () =>
    dsimp only [stepOwn]
    cases m.readDecl raw with
    | none => rfl
    | some d =>
      dsimp only
      split <;> rfl
  | .session (.flush _), .Ok ()
  | .session (.whnfUnder ..), .Ok _ | .session (.inferUnder ..), .Ok _ | .session (.defEqUnder ..), .Ok _
  | .writeBootstrap .., .Ok _ =>
    rfl
  | .session (.checkpoint _), .Ok tid =>
    rfl
  | .session (.commitCp _ tid), .Ok () =>
    dsimp only [stepOwn]
    cases saved with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨oc, snap⟩
      cases oc with
      | session t =>
        simp only [List.map_cons]
        by_cases ht : t = tid <;> simp [ht, AcceptedStateM6.settle]
      | modOuter _ | modInner _ => rfl
  | .session (.rollbackCp _ tid), .Ok () =>
    dsimp only [stepOwn]
    cases saved with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨oc, snap⟩
      cases oc with
      | session t =>
        simp only [List.map_cons]
        by_cases ht : t = tid <;> simp [ht]
      | modOuter _ | modInner _ => rfl
  | .beginModuleArtifact _ _, .Ok cp =>
    rfl
  | .commitModuleArtifact _ cp _ _, .Ok _ =>
    dsimp only [stepOwn]
    cases saved with
    | nil => rfl
    | cons p₁ r₁ =>
      rcases p₁ with ⟨o₁, _⟩
      cases r₁ with
      | nil => cases o₁ <;> rfl
      | cons p₂ rest =>
        rcases p₂ with ⟨o₂, _⟩
        cases o₁ <;> cases o₂ <;> simp only [List.map_cons]
        case modInner.modOuter a b =>
          by_cases h : a = cp ∧ b = cp <;> simp [h, AcceptedStateM6.settle]
  | .commitModuleArtifact _ cp _ _, .Err _ | .rollbackModuleArtifact _ cp, .Ok () =>
    dsimp only [stepOwn]
    cases saved with
    | nil => rfl
    | cons p₁ r₁ =>
      rcases p₁ with ⟨o₁, _⟩
      cases r₁ with
      | nil => cases o₁ <;> rfl
      | cons p₂ rest =>
        rcases p₂ with ⟨o₂, _⟩
        cases o₁ <;> cases o₂ <;> simp only [List.map_cons]
        case modInner.modOuter a b =>
          by_cases h : a = cp ∧ b = cp <;> simp [h]
  | .thaw fid th, r => exact absurd rfl (hother.1 fid th r)
  | .loadBootstrapMapped bs secs tc th, .Ok j => exact absurd rfl (hother.2.1 bs secs tc th j)
  | .loadBootstrapMappedRoot bs secs tc th, .Ok j => exact absurd rfl (hother.2.2 bs secs tc th j)
  | .session (.newInput _), _ | .session (.strName ..), _ | .session (.numName ..), _
  | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), .Err _
  | .session (.flush _), .Err _ | .session (.checkpoint _), .Err _
  | .session (.commitCp ..), .Err _ | .session (.rollbackCp ..), .Err _
  | .session (.whnfUnder ..), .Err _ | .session (.inferUnder ..), .Err _ | .session (.defEqUnder ..), .Err _
  | .session (.inspect ..), _ | .session (.viewOp ..), _
  | .session (.releaseMem _), _ | .session (.takeRelease _), _
  | .newRoot _, _ | .nameNativeModule .., _ | .enterRootView .., _
  | .beginModuleArtifact .., .Err _ | .rollbackModuleArtifact .., .Err _
  | .importModuleArtifact .., _ | .writeBootstrap .., .Err _
  | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _
  | .freeze _, _ => rfl

/-- The saved checkpoints of `acceptedDagState` agree with `cpStackAt` on every transcript. -/
theorem acceptedDagState_saved (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (k i : Nat) (iid : InputId) (tr : TranscriptM6) (h : F[k]? = some tr) :
    (acceptedDagState F W ms importRen k i iid).saved.map (·.1) = cpStackAt tr i iid := by
  induction i with
  | zero =>
    rw [acceptedDagState]; rfl
  | succ i ih =>
    rw [cpStackAt_succ]
    conv_lhs => rw [acceptedDagState]
    have hbind : (F[k]?).bind (·[i]?) = tr[i]? := by rw [h]; rfl
    rw [hbind]
    cases hget : tr[i]? with
    | none => exact ih
    | some ev =>
      dsimp only
      by_cases hinp : ev.input? ≠ some iid
      · rw [ite_eq_left_iff.mpr (fun h => absurd hinp h)]
        unfold cpStep; rw [ite_eq_left_iff.mpr (fun h => absurd hinp h)]
        exact ih
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hinp)]
        push Not at hinp
        rcases ev with ⟨c, ret⟩
        match c, ret with
        | .thaw fid th, r =>
          dsimp only
          unfold cpStep; rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
          dsimp only
          split <;> rfl
        | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
          dsimp only
          unfold cpStep; rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
          dsimp only
          split
          · split <;> rfl
          · rfl
        | .importModuleArtifact .., .Ok _ =>
          dsimp only
          unfold cpStep; rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
          dsimp only
          split
          · split <;> exact ih
          · exact ih
        | .session (.newInput _), _ | .session (.strName ..), _ | .session (.numName ..), _
        | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), _
        | .session (.flush _), _ | .session (.checkpoint _), _ | .session (.commitCp ..), _
        | .session (.rollbackCp ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
        | .session (.defEqUnder ..), _ | .session (.inspect ..), _ | .session (.viewOp ..), _
        | .session (.releaseMem _), _ | .session (.takeRelease _), _
        | .newRoot _, _ | .nameNativeModule .., _ | .enterRootView .., _
        | .beginModuleArtifact .., _ | .commitModuleArtifact .., _
        | .rollbackModuleArtifact .., _ | .importModuleArtifact .., .Err _
        | .writeBootstrap .., _ | .loadBootstrapMapped .., .Err _
        | .loadBootstrapMappedRoot .., .Err _ | .freeze _, _ =>
          dsimp only
          rw [stepOwn_saved_map _ _ _ _ hinp ⟨(fun _ _ _ h => by cases h),
            (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩, ih]

/-- `DepClosed` lifted to M6: a quotient type brings every inductive declaration of `Eq` or a copy
of `Eq` into `ds'` (`stateful-layer-m6.md` §4.1). -/
def DepClosedM6 (ds ds' : List Model.Decl) : Prop :=
  DepClosed ds ds' ∧
  ((∃ s, Model.Decl.quotient s .type ∈ ds') →
    ∀ d₀ ∈ ds, (∃ ps types t, d₀ = .inductive ps types ∧ t ∈ types ∧ IsEqName t.sig.name) →
      d₀ ∈ ds')

/-- M6 inspection answer specification: session inspections (`getDecl`) agree with the accepted
environment at every later prefix since the last rollback. -/
def InspectAnswerHoldsM6 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (ρ : Roles E)
    (ds : List Model.Decl) (m : Meaning) (ev : EventM6) : Prop :=
  match ev.call, ev.ret with
  | .session c, r => InspectAnswerHolds E ρ ds m ⟨c, r⟩
  | _, _ => True

/-- M6 query and artifact-commit answer specification: session queries hold at their own
post-state `j + 1`, and a committed module artifact's returned digest matches its bytes. -/
def QueryAnswerHoldsM6 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (ρ : Roles E)
    (m : Meaning) (ev : EventM6) : Prop :=
  match ev.call, ev.ret with
  | .commitModuleArtifact .., .Ok (bytes, hash) => hash = blake3M6 bytes
  | .session c, r => QueryAnswerHolds E ρ m ⟨c, r⟩
  | _, _ => True

/-- Whether `ev` allocates a fresh input handle (`newInput`, `newRoot`, `thaw`, or an `Ok`
bootstrap load). -/
def IsAllocEventM6 (ev : EventM6) : Prop :=
  match ev.call, ev.ret with
  | .session (.newInput _), _ => True
  | .newRoot _, _ => True
  | .thaw _ _, _ => True
  | .loadBootstrapMapped .., .Ok _ => True
  | .loadBootstrapMappedRoot .., .Ok _ => True
  | _, _ => False

/-! ### 3. Lockstep (`AcceptedSyncM6`, `ModelEventSimM6`), site-linked `CertReg`, and `HostSimM6` -/

/-- Lockstep invariant between `k : Model.KM` and `st : AcceptedStateM6` (M6 analogue of
`TraceSim.AcceptedSync`, matching `acceptedDag` to `Model.checkedPrefix k.toK.entries`). -/
structure AcceptedSyncM6 (k : Model.KM) (st : AcceptedStateM6) : Prop where
  declsEq : st.decls.map Prod.fst = k.toK.entries.map (·.decl)
  settledPrefix : ∀ (j : Nat) (p : Model.Decl × Bool), st.decls[j]? = some p →
    (p.2 = true ↔ j < settledCount st.decls)
  settledLeChecked : settledCount st.decls ≤ (Model.checkedPrefix k.toK.entries).length
  savedLen : st.saved.length = k.marks.length
  savedAt : ∀ (r : Nat) (hr : r < k.marks.length),
    let mk := k.marks[r]'hr
    let sv := st.saved[r]'(savedLen ▸ hr)
    (match mk.kind, sv.1 with
      | .session, .session _ => True
      | .modOuter, .modOuter _ => True
      | .modInner, .modInner _ => True
      | _, _ => False) ∧
    sv.2.map Prod.fst = (k.toK.entries.take mk.len).map (·.decl) ∧
    (∀ p ∈ sv.2, p.2 = true) ∧
    mk.len ≤ (Model.checkedPrefix k.toK.entries).length

/-- Per-event simulation agreement for `EventM6` at site `⟨runIdx, i⟩` on input `iid`
(extending `TraceSim.ModelEventSim` to M6 module, bootstrap, and freeze/thaw events, keeping
existing rows and sticky failure across every non-rollback, non-allocating step). -/
def ModelEventSimM6 (tr : TranscriptM6) (ms : Nat → Nat → InputId → Meaning)
    (importRen : Model.DagSite → Model.Renaming)
    (runIdx i : Nat) (iid : InputId) (ev : EventM6)
    (k k' : Model.KM) : Prop :=
  if ev.input? ≠ some iid then
    k' = k
  else match ev.call, ev.ret with
  | .session (.declare _ _), .Err _ =>
      k' = k ∨ k' = { k with failed := true }
  | .session (.inspect _ (.getDecl rawName)), .Ok rawRow =>
      k' = k ∧
      ∃ nm row,
        (ms runIdx (i + 1) iid).name rawName = some nm ∧
        (ms runIdx (i + 1) iid).readRow rawRow = some row ∧
        row.name = nm ∧
        (∀ r ∈ k.effectiveRows, r.name = nm → row = eraseQuotMetaRow r) ∧
        (k.failed = false → ∃ r ∈ k.effectiveRows, r.name = nm)
  | .session c, r =>
      ∃ tids tids',
        ModelEventSim (ms runIdx) iid i ⟨c, r⟩ k.toK k'.toK tids tids'
  | .newRoot _, _ =>
      k' = Model.KM.init true
  | .thaw _ _, _ | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
      True
  | .nameNativeModule .., _ | .enterRootView .., _ =>
      k'.toK.entries = k.toK.entries ∧ (k.failed = true → k'.failed = true)
  | .beginModuleArtifact .., .Ok _ =>
      k.failed = false ∧ k'.failed = false ∧ k'.toK.entries = k.flushed.toK.entries
  | .beginModuleArtifact .., .Err _ =>
      (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
      (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .commitModuleArtifact .., .Ok (bytes, hash) =>
      hash = blake3M6 bytes ∧ k.failed = false ∧ k'.failed = false ∧
      k'.toK.entries = k.flushed.toK.entries
  | .commitModuleArtifact _ cp _ _, .Err _ =>
      if OwnsModule tr i iid cp then True
      else
        (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
        (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .rollbackModuleArtifact .., .Ok () =>
      True
  | .rollbackModuleArtifact .., .Err _ =>
      k'.toK.entries = k.toK.entries ∧ (k.failed = true → k'.failed = true)
  | .importModuleArtifact .., .Ok _ =>
      k.failed = false ∧ k'.failed = false ∧
      ∃ new, k'.toK.entries = k.flushed.toK.entries ++ new
  | .importModuleArtifact .., .Err _ =>
      (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
      (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .writeBootstrap .., .Ok _ =>
      k.failed = false ∧ k'.failed = false ∧ k'.toK.entries = k.flushed.toK.entries
  | .writeBootstrap .., .Err _ =>
      k' = k
  | .freeze _, .Ok _ =>
      k' = k
  | .freeze _, .Err _ =>
      (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
      (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _ =>
      k' = k

/-- Certified artifact section emitted by producer site `t`'s `kW` and `acceptedDagState` `stW`. -/
structure CertSection (emitted : List (List UInt8)) (kW : Model.KM) (stW : AcceptedStateM6)
    (cpW : ModuleTokenId) (bytes : List UInt8) (h : Model.Digest) : Prop where
  mem : bytes ∈ emitted
  hashEq : blake3M6 bytes = h
  flushOK : kW.toK.FlushOK
  invW : Model.KM.Inv kW
  notRootW : kW.isRoot = false
  quotW : QuotEqNameM6 kW
  certW : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kW
  witness : ∃ (MW : Model.ModuleArg) (σ : Model.ASection),
    (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) ∧
    Model.SectionOf kW.flushed MW σ ∧
    Model.Encodes σ bytes ∧
    (kW.flushed.entries.filter (·.owner == some MW.index)).map (·.decl) = moduleDecls stW cpW

/-- Certified quiescent bootstrap snapshot emitted by producer site `t`'s `(kW, mW, stW)`. -/
structure CertSnapshot (emitted : List (List UInt8)) (kW : Model.KM) (mW : Meaning)
    (stW : AcceptedStateM6)
    (bytes : List UInt8) (secs : List (U32 × Model.Digest)) (tc : Model.Digest) : Prop where
  quiescent : kW.Quiescent
  noUnowned : Model.NoUnowned kW
  secsMatch : Model.SectionsMatch kW (secs.map fun p => (UInt32.ofNat p.1.val, p.2)) tc
  invW : Model.KM.Inv kW
  quotW : QuotEqNameM6 kW
  certW : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kW
  syncW : AcceptedSyncM6 kW stW
  witness : ∃ (sW : parse.Input) (gW : RepGhost) (ctrW : Nat),
    RepM sW kW gW ctrW ∧
    meaningOfInput sW = mW ∧
    WriteBootstrapBytes sW secs tc bytes

/-- Certified frozen state created by an earlier `freeze` site `(kF, mF)` in the same run. -/
structure CertFrozen (emitted : List (List UInt8)) (kF : Model.FrozenK) (mF : Meaning)
    (fr : snapshot.thaw.Frozen) : Prop where
  quiescent : kF.Quiescent
  invF : Model.KM.Inv kF
  quotF : QuotEqNameM6 kF
  certF : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kF
  witness : ∃ (sF : parse.Input) (gF : RepGhost) (ctrF : Nat),
    RepM sF kF gF ctrF ∧ meaningOfInput sF = mF ∧ RepFrozen fr kF sF

/-- Site-linked product registry certified at every site `t` strictly below `cur` in `W.lt`,
binding each producer's `CertSection` / `CertSnapshot` directly to `kAt`, `ms`, and
`acceptedDagState` at `t`. -/
structure CertReg (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (kAt : Nat → Nat → InputId → Model.KM) (cur : Model.DagSite) : Prop where
  sections : ∀ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (cpJ : ModuleTokenId)
      (argJ : AbiModuleArg) (provJ : Model.Provenance) (bytes : List UInt8) (h : Model.Digest),
      W.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ : EventM6) →
      CertSection (emittedSectionsM6 F) (kAt t.run t.step iidJ)
        (acceptedDagState F W ms importRen t.run t.step iidJ) cpJ bytes h
  snapshots : ∀ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (bytes : List UInt8),
      W.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ : EventM6) →
      ReliedWrite W t.run t.step →
      CertSnapshot (emittedSectionsM6 F) (kAt t.run t.step iidJ) (ms t.run t.step iidJ)
        (acceptedDagState F W ms importRen t.run t.step iidJ) bytes secs tc

/-- Cross-input M6 checkpoint and module-token ownership invariant tying `HostStateM6`'s
`tokens`, `modTokens`, `nextTokenEvent`, `nextModToken`, and `nextOwner` to each live input's
`RepGhost.marks`, `ctr`, and `cpStack`. -/
structure HostTokensM6OK (st : HostStateM6) (g : InputId → RepGhost)
    (cpStack : InputId → List OpenCp) (ctr : InputId → Nat) : Prop where
  tokenOwnerInj : ∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ →
    c₁.owner = c₂.owner → t₁ = t₂
  modOwnerInj : ∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
    (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
     c₁.publication.owner = c₂.module.owner) → m₁ = m₂
  modDistinct : ∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner
  disjointOwners : ∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
    c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner
  heldLeNext : ∀ o, heldOwners st o → o.val ≤ st.nextOwner.val
  ctrLeNext : ∀ iid, ctr iid ≤ st.nextOwner.val
  tokensLt : ∀ tid cp, st.tokens tid = some cp → ∃ oid, oid < st.nextTokenEvent ∧ tid = (oid, 0)
  modTokensLt : ∀ m mcp, st.modTokens m = some mcp → m < st.nextModToken
  inputMarks : ∀ iid inp, st.inputs iid = some inp →
    (cpStack iid).length = (g iid).marks.length ∧
    (∀ (pos : Nat) tid m, (cpStack iid)[pos]? = some (.session tid) → (g iid).marks[pos]? = some m →
      m.tokenId = tid ∧ ∀ cp, st.tokens tid = some cp → cp = m.cp) ∧
    (∀ (pos : Nat) cp mIn mOut,
      (cpStack iid)[pos]? = some (.modInner cp) →
      (cpStack iid)[pos + 1]? = some (.modOuter cp) →
      (g iid).marks[pos]? = some mIn →
      (g iid).marks[pos + 1]? = some mOut →
      ∀ mcp, st.modTokens cp = some mcp → mcp.module = mIn.cp ∧ mcp.publication = mOut.cp)
  openMarkSessionDisjoint : ∀ iid inp (pos : Nat) m tid cp,
    st.inputs iid = some inp → (g iid).marks[pos]? = some m →
    (cpStack iid)[pos]? ≠ some (.session tid) → st.tokens tid = some cp →
    cp.owner ≠ m.cp.owner
  openMarkModDisjoint : ∀ iid inp (pos : Nat) m mId mcp,
    st.inputs iid = some inp → (g iid).marks[pos]? = some m →
    st.modTokens mId = some mcp →
    ((cpStack iid)[pos]? ≠ some (.modInner mId) → mcp.module.owner ≠ m.cp.owner) ∧
    ((cpStack iid)[pos]? ≠ some (.modOuter mId) → mcp.publication.owner ≠ m.cp.owner)

/-- Process-wide M6 host simulation invariant (`RepM` / `RepMFailed` + `KM.Inv` + `QuotEqNameM6` +
`ArtifactsCertified` + `HostTokensM6OK` + site-linked certified `frozens`). -/
structure HostSimM6 (emitted : List (List UInt8)) (st : HostStateM6)
    (k : InputId → Model.KM) (g : InputId → RepGhost)
    (cpStack : InputId → List OpenCp) (ctr : InputId → Nat)
    (frozenModel : FrozenId → Model.FrozenK) (frozenMeaning : FrozenId → Meaning) : Prop where
  freshInputs : ∀ iid, st.nextInputId ≤ iid →
    st.inputs iid = none ∧ k iid = Model.KM.init false ∧
    (g iid).marks = [] ∧ cpStack iid = [] ∧ ctr iid = 0
  liveInv : ∀ iid inp, st.inputs iid = some inp →
    if (k iid).failed then RepMFailed inp (k iid) (g iid) (ctr iid)
    else RepM inp (k iid) (g iid) (ctr iid)
  allModelInv : ∀ iid,
    Model.KM.Inv (k iid) ∧
    QuotEqNameM6 (k iid) ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) (k iid)
  frozenCert : ∀ fid fr, st.frozens fid = some fr →
    fid < st.nextFrozenId ∧ CertFrozen emitted (frozenModel fid) (frozenMeaning fid) fr
  tokens : HostTokensM6OK st g cpStack ctr

/-! ### 4. Single-site DAG simulation lemmas (connecting `Module.lean` and `Model.DagTransition`) -/

/-- Certified module import step (`import_realizes` + `CertReg.sections` + `Model.Module.ImportSound`):
from producer site `src = W.importSrc cur` (`W.lt src cur`) with `stateAt src = kAt src.run src.step iidJ`,
produces `φ : Model.Renaming`, steps `Model.DagTransition.importFrom` with the exact renamed
writer entries, and preserves `KM.Inv`, `QuotEqNameM6`, `ArtifactsCertified`, and `RepM`. -/
theorem dag_step_import {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {importRen : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {cur src : Model.DagSite} {trJ : TranscriptM6} {iidJ : InputId} {cpJ : ModuleTokenId}
    {argJ : AbiModuleArg} {provJ : Model.Provenance}
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {prov : parse.artifact.manifest.Provenance}
    {stateAt : Model.DagSite → Model.KM}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hreg : CertReg F W ms importRen kAt cur)
    (hlt : W.lt src cur)
    (hsrc : W.importSrc cur = some src)
    (hFsrc : F[src.run]? = some trJ)
    (hevSrc : trJ[src.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ,
      .Ok (bytesOfU8List rawBytes.val, digestOfArray rawHash)⟩ : EventM6))
    (hstateSrc : stateAt src = kAt src.run src.step iidJ)
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcert : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) k)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash =
      .ok (.Ok prov, s')) :
    ∃ (φ : Model.Renaming) (MW : Model.ModuleArg) (σ : Model.ASection)
      (k' : Model.KM) (g' : RepGhost),
      let kW := kAt src.run src.step iidJ
      let new := (kW.flushed.entries.filter (·.owner == some MW.index)).map
        (Model.MEntry.renameForImport φ M.index)
      k' = { k.flushed with
        entries := k.flushed.entries ++ new
        artifacts := (M.index, k.flushed.entries.length + new.length,
          ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
            M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts } ∧
      new.map (·.decl) = (moduleDecls (acceptedDagState F W ms importRen src.run src.step iidJ) cpJ).map
        (·.rename φ) ∧
      Model.DagTransition blake3M6 (emittedSectionsM6 F) W.lt stateAt cur k k' ∧
      Model.KM.Inv k' ∧
      QuotEqNameM6 k' ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) k' ∧
      ArenasExtend s s' ∧
      RepM s' k' g' ctr := by
  sorry

/-- Certified bootstrap load step (`CertReg.snapshots` + `Module.load_bootstrap_mapped_sim` +
`Model.DagTransition.loadBootstrapFrom`): from producer site `src = W.snapshotSrc cur`
(`W.lt src cur`) with `stateAt src = kAt src.run src.step iidJ`, verifies `load_bootstrap_mapped{,_root}`
derives `secsL = secsW ∧ tcL = tcW` from `decode_bootstrap_registry` (`snapshot.rs:118-132`) and
produces a fresh input at `(kAt src.run src.step iidJ).loadBootstrap isRoot` with
`meaningOfInput s' = ms src.run src.step iidJ` (for `ReadableDag.loadInherits`). -/
theorem dag_step_loadBootstrap {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {importRen : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {cur src : Model.DagSite} {trJ : TranscriptM6} {iidJ : InputId} {pathJ : String}
    {backing : Backing} {bytes : List UInt8}
    {secsW secsL : List (U32 × Model.Digest)} {tcW tcL : Model.Digest}
    {threads : NonZeroUsize} {s' : parse.Input}
    (isRoot : Bool) {stateAt : Model.DagSite → Model.KM}
    (hreg : CertReg F W ms importRen kAt cur)
    (hlt : W.lt src cur)
    (hsrc : W.snapshotSrc cur = some src)
    (hFsrc : F[src.run]? = some trJ)
    (hevSrc : trJ[src.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : EventM6))
    (hrel : ReliedWrite W src.run src.step)
    (hstateSrc : stateAt src = kAt src.run src.step iidJ)
    (hback : BackingBytes backing bytes)
    (hload : LoadBootstrapStep isRoot backing secsL tcL threads (.Ok s')) :
    let kW := kAt src.run src.step iidJ
    secsL = secsW ∧ tcL = tcW ∧
    ∃ (g' : RepGhost),
      kW.Quiescent ∧
      meaningOfInput s' = ms src.run src.step iidJ ∧
      Model.DagTransition blake3M6 (emittedSectionsM6 F) W.lt stateAt cur
        (Model.KM.init isRoot) (kW.loadBootstrap isRoot) ∧
      Model.KM.Inv (kW.loadBootstrap isRoot) ∧
      QuotEqNameM6 (kW.loadBootstrap isRoot) ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F))
        (kW.loadBootstrap isRoot) ∧
      RepM s' (kW.loadBootstrap isRoot) g' 0 := by
  sorry

/-- Certified in-run `thaw` step (`thaw_sim` + `W.runMono` + `Model.DagTransition.thawFrom`):
from an earlier `freeze` at `j < i` in the same run (`W.lt ⟨runIdx, j⟩ ⟨runIdx, i⟩` via `W.runMono`)
with `stateAt ⟨runIdx, j⟩ = kF`, produces a fresh input at `kF.thaw` with `meaningOfInput s' = mF`
(for `ReadableDag.thawInherits`). -/
theorem dag_step_thaw {F : List TranscriptM6} (W : DagWiring F) {runIdx j i : Nat}
    {kF : Model.FrozenK} {mF : Meaning}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen} {threads : NonZeroUsize} {s' : parse.Input}
    {stateAt : Model.DagSite → Model.KM}
    (hj : j < i)
    (hstateSrc : stateAt ⟨runIdx, j⟩ = kF)
    (hcertF : CertFrozen (emittedSectionsM6 F) kF mF fr)
    (hcall : snapshot.thaw.thaw fr threads = .ok s') :
    W.lt ⟨runIdx, j⟩ ⟨runIdx, i⟩ ∧
    ∃ (g' : RepGhost),
      kF.Quiescent ∧
      meaningOfInput s' = mF ∧
      Model.DagTransition blake3M6 (emittedSectionsM6 F) W.lt stateAt ⟨runIdx, i⟩
        (Model.KM.init false) kF.thaw ∧
      Model.KM.Inv kF.thaw ∧
      QuotEqNameM6 kF.thaw ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) kF.thaw ∧
      RepM s' kF.thaw g' 0 := by
  sorry

/-! ### 5. Well-founded DAG trace simulation (`dag_trace_sim`) -/

/-- The model trajectory `kAt k` simulates transcript `tr` of process `k`: every input starts
at `KM.init false`, no input handle is used before the event that allocates it, at every prefix
and on every input the model is invariant, names its quotient equalities, has its artifacts
certified and is synchronised with what the process accepted, each event is a model step, and
between rollbacks the settled prefix only grows. -/
def DagTraceSimAt (F : List TranscriptM6) (W : DagWiring F) (ms : Nat → Nat → InputId → Meaning)
    (importRen : Model.DagSite → Model.Renaming) (kAt : Nat → Nat → InputId → Model.KM) (k : Nat)
    (tr : TranscriptM6) : Prop :=
  (∀ iid, kAt k 0 iid = Model.KM.init false) ∧
  (∀ (iid : InputId) (j₁ j₂ : Nat) (ev₁ ev₂ : EventM6), j₁ < j₂ → tr[j₁]? = some ev₁ → tr[j₂]? = some ev₂ →
    ev₁.input? = some iid → ev₂.input? = some iid → ¬ IsAllocEventM6 ev₂) ∧
  ∀ (i : Nat) (iid : InputId), i ≤ tr.length →
    Model.KM.Inv (kAt k i iid) ∧
    QuotEqNameM6 (kAt k i iid) ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) (kAt k i iid) ∧
    AcceptedSyncM6 (kAt k i iid) (acceptedDagState F W ms importRen k i iid) ∧
    (∀ ev, tr[i]? = some ev →
      ModelEventSimM6 tr ms importRen k i iid ev (kAt k i iid) (kAt k (i + 1) iid)) ∧
    (∀ i₀, i₀ ≤ i → NoRollbackBetweenM6 tr iid i₀ i →
      let sc := settledCount (acceptedDagState F W ms importRen k i₀ iid).decls
      sc ≤ settledCount (acceptedDagState F W ms importRen k i iid).decls ∧
      (kAt k i₀ iid).toK.entries.take sc = (kAt k i iid).toK.entries.take sc)

/-- Freeze-on-drop handle meaning along a sequence of M6 host states (M6 analogue of
`Layered.Stateful.meaningAt`). -/
noncomputable def meaningAtM6 (st : Nat → HostStateM6) : Nat → InputId → Meaning
  | 0, _ => defaultMeaning
  | i + 1, iid =>
      match (st (i + 1)).inputs iid with
      | some inp => meaningOfInput inp
      | none => meaningAtM6 st i iid

/-- Meaning map `m` matches `st`: live inputs denote their arenas, unallocated IDs are
`defaultMeaning`, and every ID maps `0 ↦ .anonymous` / `.zero`. -/
def MeaningMatchesStateM6 (st : HostStateM6) (m : InputId → Meaning) : Prop :=
  (∀ iid inp, st.inputs iid = some inp → m iid = meaningOfInput inp) ∧
  (∀ iid, st.nextInputId ≤ iid → m iid = defaultMeaning) ∧
  (∀ iid, (m iid).name 0#u32 = some .anonymous ∧ (m iid).level 0#u32 = some .zero)

/-- Single-step clauses of `ReadableDag` at event `i` of run `k`. -/
structure StepReadableM6 (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (k i : Nat) (tr : TranscriptM6) (ev : EventM6) : Prop where
  built : ∀ (c : Call) (r : CallReturn c), ev = ⟨.session c, r⟩ →
    BuilderAgrees (ms k i) ⟨c, r⟩ (ms k (i + 1))
  inspected : ∀ (c : Call) (r : CallReturn c), ev = ⟨.session c, r⟩ →
    InspectionAgrees (ms k (i + 1)) ⟨c, r⟩
  named : ∀ (iid : InputId) (op : ViewCallOp) (n : U32), ev = ⟨.session (.viewOp iid op), n⟩ →
    ((ms k i iid).name (viewCallOpOperand op)).isSome →
    ((ms k (i + 1) iid).name n).isSome
  kept : ∀ iid, (ev.input? ≠ some iid ∨ ¬ IsRollbackAtM6 tr i) → ms k i iid ≤ ms k (i + 1) iid
  otherInput : ∀ iid, ev.input? ≠ some iid → ms k (i + 1) iid = ms k i iid
  restored : ∀ j iid, ev.input? = some iid → RollsBackToM6 tr i j →
    ms k (i + 1) iid = ms k j iid
  declared : ∀ iid raw, ev = ⟨.session (.declare iid raw), .Ok ()⟩ →
    ((ms k i iid).readDecl raw).isSome
  thawInherits : ∀ j fid threads iidF iid', ev = ⟨.thaw fid threads, iid'⟩ → j < i →
    tr[j]? = some ⟨.freeze iidF, .Ok fid⟩ → ms k (i + 1) iid' = ms k j iidF
  loadInherits : ∀ bytes secsL secsW tcL tcW threads iid' t trJ iidJ pathJ,
    (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
     ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
    W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some trJ →
    trJ[t.step]? = some ⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ →
    ms k (i + 1) iid' = ms t.run t.step iidJ

/-- Links every open `SavedMark` in `(g iid).marks` at prefix `i` back to the earlier `checkpoint`
or `beginModuleArtifact` event `j < i` in `tr` that created it, with `meaningOfInput m.inpC = ms j iid`. -/
def MarksMatchTranscriptM6 (tr : TranscriptM6) (ms : Nat → InputId → Meaning)
    (g : InputId → RepGhost) (cpStack : InputId → List OpenCp) (i : Nat) : Prop :=
  ∀ iid (pos : Nat) m, (g iid).marks[pos]? = some m →
    ∃ j < i, meaningOfInput m.inpC = ms j iid ∧
      match (cpStack iid)[pos]? with
      | some (.session tid) => tr[j]? = some ⟨.session (.checkpoint iid), .Ok tid⟩
      | some (.modOuter cp) | some (.modInner cp) =>
          ∃ M, tr[j]? = some ⟨.beginModuleArtifact iid M, .Ok cp⟩
      | none => False

/-- Links every live frozen handle in `st.frozens` back to the earlier `Ok` `freeze` event `j < i`
in `tr` that created it, with `fms fid = ms k j iidF` and `AcceptedSyncM6 (fm fid)` against the
producing prefix's `acceptedDagState` at `⟨k, j⟩`. -/
def FrozensMatchTranscriptM6 (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (ren : Model.DagSite → Model.Renaming)
    (k : Nat) (tr : TranscriptM6) (st : HostStateM6)
    (fm : FrozenId → Model.FrozenK) (fms : FrozenId → Meaning) (i : Nat) : Prop :=
  ∀ fid fr, st.frozens fid = some fr →
    ∃ j < i, ∃ iidF,
      tr[j]? = some ⟨.freeze iidF, .Ok fid⟩ ∧
      fms fid = ms k j iidF ∧
      AcceptedSyncM6 (fm fid) (acceptedDagState F W ms ren k j iidF)

/-- Full single-step simulation postcondition at site `⟨k, i⟩` of process `k`'s `ExecToConcurrentM6`
run, producing the site's renaming `renAt`, post-state `(kPost, gPost, cpStackPost, ctrPost, fmPost,
fmsPost)`, lockstep `AcceptedSyncM6`, `ModelEventSimM6`, `StepReadableM6`, mark/frozen history,
settled-prefix preservation, and producer `CertSection` / `CertSnapshot` certifications. -/
def DagStepPost (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (ren : Model.DagSite → Model.Renaming)
    (k i : Nat) (tr : TranscriptM6) (ev : CallEventM6)
    (kPre : InputId → Model.KM) (cpStackPre : InputId → List OpenCp) : Prop :=
  ∃ (renAt : Model.Renaming)
    (kPost : InputId → Model.KM) (gPost : InputId → RepGhost)
    (cpStackPost : InputId → List OpenCp) (ctrPost : InputId → Nat)
    (fmPost : FrozenId → Model.FrozenK) (fmsPost : FrozenId → Meaning),
    let ren' : Model.DagSite → Model.Renaming := fun s => if s = ⟨k, i⟩ then renAt else ren s
    HostSimM6 (emittedSectionsM6 F) ev.post kPost gPost cpStackPost ctrPost fmPost fmsPost ∧
    (∀ iid, cpStackPost iid = cpStep iid ⟨ev.call, ev.ret⟩ (cpStackPre iid)) ∧
    (∀ iid, AcceptedSyncM6 (kPost iid) (acceptedDagState F W ms ren' k (i + 1) iid)) ∧
    (∀ iid, ModelEventSimM6 tr ms ren' k i iid ⟨ev.call, ev.ret⟩ (kPre iid) (kPost iid)) ∧
    StepReadableM6 F W ms k i tr ⟨ev.call, ev.ret⟩ ∧
    MarksMatchTranscriptM6 tr (ms k) gPost cpStackPost (i + 1) ∧
    FrozensMatchTranscriptM6 F W ms ren' k tr ev.post fmPost fmsPost (i + 1) ∧
    (∀ iid, ((⟨ev.call, ev.ret⟩ : EventM6).input? ≠ some iid ∨ ¬ IsRollbackAtM6 tr i) →
      let sc := settledCount (acceptedDagState F W ms ren k i iid).decls
      sc ≤ settledCount (acceptedDagState F W ms ren' k (i + 1) iid).decls ∧
      (kPre iid).toK.entries.take sc = (kPost iid).toK.entries.take sc) ∧
    (∀ iidJ cpJ argJ provJ bytes h,
      (⟨ev.call, ev.ret⟩ : EventM6) = ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ →
      CertSection (emittedSectionsM6 F) (kPre iidJ)
        (acceptedDagState F W ms ren k i iidJ) cpJ bytes h) ∧
    (∀ iidJ pathJ secs tc bytes,
      (⟨ev.call, ev.ret⟩ : EventM6) = ⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ →
      ReliedWrite W k i →
      CertSnapshot (emittedSectionsM6 F) (kPre iidJ) (ms k i iidJ)
        (acceptedDagState F W ms ren k i iidJ) bytes secs tc)

/-- Concurrent single-step leaf for local (non-import, non-bootstrap-load, non-thaw) M6 calls
directly over `ExecToConcurrentM6` (no universal `FlushWorkerContracts` or `StepGraphM6`). -/
theorem dag_step_local_concurrent {b : BuildIdentity} {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : TranscriptM6} {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hFk : F[k]? = some tr) (htr : tr = pref.map fun ev => ⟨ev.call, ev.ret⟩)
    (hi : i < pref.length) (hconc : ExecToConcurrentM6 b pref σ)
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List OpenCp} {ctrPre : InputId → Nat}
    {fmPre : FrozenId → Model.FrozenK} {fmsPre : FrozenId → Meaning}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hsim : HostSimM6 (emittedSectionsM6 F) (endStateM6 (pref.take i))
      kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 (endStateM6 (pref.take i)) (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match (pref[i]'hi).post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (acceptedDagState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr (endStateM6 (pref.take i)) fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    (hlocal :
      (∀ j arg bs h p, (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) ≠
        ⟨.importModuleArtifact j arg bs h, .Ok p⟩) ∧
      (∀ bs secs tc th j, (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) ≠
        ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩) ∧
      (∀ bs secs tc th j, (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) ≠
        ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩) ∧
      (∀ fid th j, (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) ≠ ⟨.thaw fid th, j⟩)) :
    DagStepPost F W ms ren k i tr (pref[i]'hi) kPre cpStackPre := by
  sorry

/-- Concurrent single-step leaf for an `Ok` `importModuleArtifact` event (wrapping `dag_step_import`
and `W.importMatch` on `ExecToConcurrentM6`). -/
theorem dag_step_import_concurrent {b : BuildIdentity} {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : TranscriptM6} {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hFk : F[k]? = some tr) (htr : tr = pref.map fun ev => ⟨ev.call, ev.ret⟩)
    (hi : i < pref.length) (hconc : ExecToConcurrentM6 b pref σ)
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List OpenCp} {ctrPre : InputId → Nat}
    {fmPre : FrozenId → Model.FrozenK} {fmsPre : FrozenId → Meaning}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hsim : HostSimM6 (emittedSectionsM6 F) (endStateM6 (pref.take i))
      kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 (endStateM6 (pref.take i)) (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match (pref[i]'hi).post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (acceptedDagState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr (endStateM6 (pref.take i)) fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    {j : InputId} {arg : AbiModuleArg} {bs : List UInt8} {h : Model.Digest} {p : Model.Provenance}
    (hev : (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) = ⟨.importModuleArtifact j arg bs h, .Ok p⟩) :
    DagStepPost F W ms ren k i tr (pref[i]'hi) kPre cpStackPre := by
  sorry

/-- Concurrent single-step leaf for an `Ok` `loadBootstrapMapped{,Root}` event (wrapping
`dag_step_loadBootstrap` and `W.snapshotMatch` on `ExecToConcurrentM6`). -/
theorem dag_step_loadBootstrap_concurrent {b : BuildIdentity} {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : TranscriptM6} {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hFk : F[k]? = some tr) (htr : tr = pref.map fun ev => ⟨ev.call, ev.ret⟩)
    (hi : i < pref.length) (hconc : ExecToConcurrentM6 b pref σ)
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List OpenCp} {ctrPre : InputId → Nat}
    {fmPre : FrozenId → Model.FrozenK} {fmsPre : FrozenId → Meaning}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hsim : HostSimM6 (emittedSectionsM6 F) (endStateM6 (pref.take i))
      kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 (endStateM6 (pref.take i)) (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match (pref[i]'hi).post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (acceptedDagState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr (endStateM6 (pref.take i)) fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    {bs : List UInt8} {secs : List (U32 × Model.Digest)} {tc : Model.Digest}
    {th : NonZeroUsize} {j : InputId}
    (hev : (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) = ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩ ∨
      (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) = ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩) :
    DagStepPost F W ms ren k i tr (pref[i]'hi) kPre cpStackPre := by
  sorry

/-- Concurrent single-step leaf for a `thaw` event (wrapping `dag_step_thaw` and
`FrozensMatchTranscriptM6` on `ExecToConcurrentM6`). -/
theorem dag_step_thaw_concurrent {b : BuildIdentity} {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : TranscriptM6} {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hFk : F[k]? = some tr) (htr : tr = pref.map fun ev => ⟨ev.call, ev.ret⟩)
    (hi : i < pref.length) (hconc : ExecToConcurrentM6 b pref σ)
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List OpenCp} {ctrPre : InputId → Nat}
    {fmPre : FrozenId → Model.FrozenK} {fmsPre : FrozenId → Meaning}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hsim : HostSimM6 (emittedSectionsM6 F) (endStateM6 (pref.take i))
      kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 (endStateM6 (pref.take i)) (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match (pref[i]'hi).post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (acceptedDagState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr (endStateM6 (pref.take i)) fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    {fid : FrozenId} {th : NonZeroUsize} {j : InputId}
    (hev : (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) = ⟨.thaw fid th, j⟩) :
    DagStepPost F W ms ren k i tr (pref[i]'hi) kPre cpStackPre := by
  sorry

/-- Exhaustive single-step concurrent M6 dispatcher: splits any step `⟨k, i⟩` into the four
concurrent leaves (`dag_step_{import,loadBootstrap,thaw,local}_concurrent`). -/
theorem dag_step_concurrent {b : BuildIdentity} {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : TranscriptM6} {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hFk : F[k]? = some tr) (htr : tr = pref.map fun ev => ⟨ev.call, ev.ret⟩)
    (hi : i < pref.length) (hconc : ExecToConcurrentM6 b pref σ)
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List OpenCp} {ctrPre : InputId → Nat}
    {fmPre : FrozenId → Model.FrozenK} {fmsPre : FrozenId → Meaning}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hsim : HostSimM6 (emittedSectionsM6 F) (endStateM6 (pref.take i))
      kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 (endStateM6 (pref.take i)) (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match (pref[i]'hi).post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (acceptedDagState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr (endStateM6 (pref.take i)) fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩) :
    DagStepPost F W ms ren k i tr (pref[i]'hi) kPre cpStackPre := by
  by_cases himp : ∃ j arg bs h p, (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) =
      ⟨.importModuleArtifact j arg bs h, .Ok p⟩
  · obtain ⟨j, arg, bs, h, p, hev⟩ := himp
    exact dag_step_import_concurrent hFk htr hi hconc hnc hsim hmsPre hmsPost hsync hcp hmarks hfrozens hreg hev
  by_cases hlb : ∃ bs secs tc th j,
      (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) = ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩ ∨
      (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) = ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩
  · obtain ⟨bs, secs, tc, th, j, hev⟩ := hlb
    exact dag_step_loadBootstrap_concurrent hFk htr hi hconc hnc hsim hmsPre hmsPost hsync hcp hmarks hfrozens hreg hev
  by_cases hth : ∃ fid th j, (⟨(pref[i]'hi).call, (pref[i]'hi).ret⟩ : EventM6) = ⟨.thaw fid th, j⟩
  · obtain ⟨fid, th, j, hev⟩ := hth
    exact dag_step_thaw_concurrent hFk htr hi hconc hnc hsim hmsPre hmsPost hsync hcp hmarks hfrozens hreg hev
  exact dag_step_local_concurrent hFk htr hi hconc hnc hsim hmsPre hmsPost hsync hcp hmarks hfrozens hreg
    ⟨fun j arg bs h p hev => himp ⟨j, arg, bs, h, p, hev⟩,
     fun bs secs tc th j hev => hlb ⟨bs, secs, tc, th, j, .inl hev⟩,
     fun bs secs tc th j hev => hlb ⟨bs, secs, tc, th, j, .inr hev⟩,
     fun fid th j hev => hth ⟨fid, th, j, hev⟩⟩

private theorem endStateM6_take_succ {pref : List CallEventM6} {i : Nat} (hi : i < pref.length) :
    endStateM6 (pref.take (i + 1)) = (pref[i]'hi).post := by
  simp only [endStateM6, List.take_succ, List.getElem?_eq_getElem hi, Option.toList_some,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

private theorem acceptedDagState_succ_of_lt {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren₁ ren₂ : Model.DagSite → Model.Renaming}
    {k i : Nat} {iid : InputId}
    (hcur : ren₁ ⟨k, i⟩ = ren₂ ⟨k, i⟩)
    (hrec : ∀ t : Model.DagSite, W.lt t ⟨k, i + 1⟩ →
      ∀ iid', acceptedDagState F W ms ren₁ t.run t.step iid' =
        acceptedDagState F W ms ren₂ t.run t.step iid') :
    acceptedDagState F W ms ren₁ k (i + 1) iid =
      acceptedDagState F W ms ren₂ k (i + 1) iid := by
  have hltStep : W.lt ⟨k, i⟩ ⟨k, i + 1⟩ := W.rankStep k i
  have ihStep := hrec ⟨k, i⟩ hltStep iid
  rw [acceptedDagState, acceptedDagState]
  cases hget : (F[k]?).bind (·[i]?) with
  | none => exact ihStep
  | some ev =>
    dsimp only
    by_cases hinp : ev.input? ≠ some iid
    · rw [ite_eq_left_iff.mpr (fun h => absurd hinp h),
          ite_eq_left_iff.mpr (fun h => absurd hinp h)]
      exact ihStep
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hinp),
          ite_eq_right_iff.mpr (fun h => absurd h hinp)]
      rcases ev with ⟨c, ret⟩
      match c, ret with
      | .thaw fid th, r =>
        dsimp only
        split
        · rename_i j iidF hfr
          have hltJ : j < i := by
            cases hfk : F[k]? with
            | none => simp [hfk] at hfr
            | some tr => simp [hfk] at hfr; exact freezeSite_lt hfr
          have ihJ := hrec ⟨k, j⟩ (Nat.lt_trans (W.runMono k j i hltJ) hltStep) iidF
          rw [ihJ]
        · rfl
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW _ _ _ _ _
            have ihT := hrec t (Nat.lt_trans (W.acyclic ⟨k, i⟩ t (.inr hsrc)) hltStep) iidW
            rw [ihT]
          · rfl
        · rfl
      | .importModuleArtifact .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW cp _ _ _ _
            have ihT := hrec t (Nat.lt_trans (W.acyclic ⟨k, i⟩ t (.inl hsrc)) hltStep) iidW
            rw [ihStep, ihT, hcur]
          · exact ihStep
        · exact ihStep
      | .session (.newInput _), _ | .session (.strName ..), _ | .session (.numName ..), _
      | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), _
      | .session (.flush _), _ | .session (.checkpoint _), _ | .session (.commitCp ..), _
      | .session (.rollbackCp ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
      | .session (.defEqUnder ..), _ | .session (.inspect ..), _ | .session (.viewOp ..), _
      | .session (.releaseMem _), _ | .session (.takeRelease _), _
      | .newRoot _, _ | .nameNativeModule .., _ | .enterRootView .., _
      | .beginModuleArtifact .., _ | .commitModuleArtifact .., _
      | .rollbackModuleArtifact .., _ | .importModuleArtifact .., .Err _
      | .writeBootstrap .., _ | .loadBootstrapMapped .., .Err _
      | .loadBootstrapMappedRoot .., .Err _ | .freeze _, _ =>
        dsimp only; rw [ihStep]

private theorem acceptedDagState_congr_lt {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren₁ ren₂ : Model.DagSite → Model.Renaming} :
    ∀ (s : Model.DagSite) (iid : InputId),
      (∀ t, W.lt t s → ren₁ t = ren₂ t) →
      acceptedDagState F W ms ren₁ s.run s.step iid =
        acceptedDagState F W ms ren₂ s.run s.step iid := by
  intro s
  refine WellFounded.induction
    (C := fun s => ∀ iid, (∀ t, W.lt t s → ren₁ t = ren₂ t) →
      acceptedDagState F W ms ren₁ s.run s.step iid =
        acceptedDagState F W ms ren₂ s.run s.step iid)
    W.wf s ?_
  intro ⟨k, i⟩ ih iid hren
  cases i with
  | zero => rw [acceptedDagState, acceptedDagState]
  | succ i =>
    exact acceptedDagState_succ_of_lt (hren ⟨k, i⟩ (W.rankStep k i))
      fun t ht iid' => ih t ht iid' fun u hu => hren u (Nat.lt_trans hu ht)

private theorem acceptedDagState_succ_congr {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {ren₁ ren₂ : Model.DagSite → Model.Renaming}
    {k i : Nat} {iid : InputId}
    (hcur : ren₁ ⟨k, i⟩ = ren₂ ⟨k, i⟩)
    (hlt : ∀ t, W.lt t ⟨k, i⟩ → ren₁ t = ren₂ t) :
    acceptedDagState F W ms ren₁ k (i + 1) iid =
      acceptedDagState F W ms ren₂ k (i + 1) iid := by
  have ihStep : acceptedDagState F W ms ren₁ k i iid = acceptedDagState F W ms ren₂ k i iid :=
    acceptedDagState_congr_lt ⟨k, i⟩ iid hlt
  rw [acceptedDagState, acceptedDagState]
  cases hget : (F[k]?).bind (·[i]?) with
  | none => exact ihStep
  | some ev =>
    dsimp only
    by_cases hinp : ev.input? ≠ some iid
    · rw [ite_eq_left_iff.mpr (fun h => absurd hinp h),
          ite_eq_left_iff.mpr (fun h => absurd hinp h)]
      exact ihStep
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hinp),
          ite_eq_right_iff.mpr (fun h => absurd h hinp)]
      rcases ev with ⟨c, ret⟩
      match c, ret with
      | .thaw fid th, r =>
        dsimp only
        split
        · rename_i j iidF hfr
          have hltJ : j < i := by
            cases hfk : F[k]? with
            | none => simp [hfk] at hfr
            | some tr => simp [hfk] at hfr; exact freezeSite_lt hfr
          have ihJ := acceptedDagState_congr_lt ⟨k, j⟩ iidF (F := F) (W := W) (ms := ms)
            fun t ht => hlt t (Nat.lt_trans ht (W.runMono k j i hltJ))
          rw [ihJ]
        · rfl
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW _ _ _ _ _
            have ihT := acceptedDagState_congr_lt t iidW (F := F) (W := W) (ms := ms)
              fun t' ht' => hlt t' (Nat.lt_trans ht' (W.acyclic ⟨k, i⟩ t (.inr hsrc)))
            rw [ihT]
          · rfl
        · rfl
      | .importModuleArtifact .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW cp _ _ _ _
            have ihT := acceptedDagState_congr_lt t iidW (F := F) (W := W) (ms := ms)
              fun t' ht' => hlt t' (Nat.lt_trans ht' (W.acyclic ⟨k, i⟩ t (.inl hsrc)))
            rw [ihStep, ihT, hcur]
          · exact ihStep
        · exact ihStep
      | .session (.newInput _), _ | .session (.strName ..), _ | .session (.numName ..), _
      | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), _
      | .session (.flush _), _ | .session (.checkpoint _), _ | .session (.commitCp ..), _
      | .session (.rollbackCp ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
      | .session (.defEqUnder ..), _ | .session (.inspect ..), _ | .session (.viewOp ..), _
      | .session (.releaseMem _), _ | .session (.takeRelease _), _
      | .newRoot _, _ | .nameNativeModule .., _ | .enterRootView .., _
      | .beginModuleArtifact .., _ | .commitModuleArtifact .., _
      | .rollbackModuleArtifact .., _ | .importModuleArtifact .., .Err _
      | .writeBootstrap .., _ | .loadBootstrapMapped .., .Err _
      | .loadBootstrapMappedRoot .., .Err _ | .freeze _, _ =>
        dsimp only; rw [ihStep]

private theorem modelEventSimM6_congr_ren {tr : TranscriptM6} {ms : Nat → Nat → InputId → Meaning}
    {ren₁ ren₂ : Model.DagSite → Model.Renaming} {runIdx i : Nat} {iid : InputId}
    {ev : EventM6} {k k' : Model.KM}
    (h : ModelEventSimM6 tr ms ren₁ runIdx i iid ev k k') :
    ModelEventSimM6 tr ms ren₂ runIdx i iid ev k k' := h

private theorem maxRankOf (F : List TranscriptM6) (W : DagWiring F) :
    ∃ R : Nat, ∀ k tr, F[k]? = some tr → ∀ i < tr.length, W.rank ⟨k, i⟩ < R := by
  have hrun : ∀ (k n : Nat), ∃ R : Nat, ∀ i < n, W.rank ⟨k, i⟩ < R := by
    intro k n
    induction n with
    | zero => exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨max R (W.rank ⟨k, n⟩ + 1), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact Nat.lt_of_lt_of_le (hR i hlt) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have hfam : ∀ m : Nat, ∃ R : Nat, ∀ k < m, ∀ tr, F[k]? = some tr →
      ∀ i < tr.length, W.rank ⟨k, i⟩ < R := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨R₁, hR₁⟩ := ih
      cases hFm : F[m]? with
      | none =>
        refine ⟨R₁, fun k hk tr hFk i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hR₁ k hlt tr hFk i hi
        · rw [hFm] at hFk; cases hFk
      | some trM =>
        obtain ⟨R₂, hR₂⟩ := hrun m trM.length
        refine ⟨max R₁ R₂, fun k hk tr hFk i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact Nat.lt_of_lt_of_le (hR₁ k hlt tr hFk i hi) (Nat.le_max_left _ _)
        · rw [hFm] at hFk; cases hFk
          exact Nat.lt_of_lt_of_le (hR₂ i hi) (Nat.le_max_right _ _)
  obtain ⟨R, hR⟩ := hfam F.length
  exact ⟨R, fun k tr hFk => hR k (List.getElem?_eq_some_iff.mp hFk).1 tr hFk⟩

private theorem hostSimM6_empty (emitted : List (List UInt8)) :
    HostSimM6 emitted HostStateM6.empty (fun _ => Model.KM.init false)
      (fun _ => ⟨fun _ => none, []⟩) (fun _ => []) (fun _ => 0)
      (fun _ => Model.KM.init false) (fun _ => defaultMeaning) where
  freshInputs := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  liveInv := fun _ _ h => by simp [HostStateM6.empty] at h
  allModelInv := fun _ =>
    ⟨Model.KM.inv_init false, QuotEqNameM6.init false,
     Model.ArtifactsCertified.of_init (Model.secOfHashFrom blake3M6 emitted) false⟩
  frozenCert := fun _ _ h => by simp [HostStateM6.empty] at h
  tokens :=
    { tokenOwnerInj := fun _ _ _ _ h => by simp [HostStateM6.empty] at h
      modOwnerInj := fun _ _ _ _ h => by simp [HostStateM6.empty] at h
      modDistinct := fun _ _ h => by simp [HostStateM6.empty] at h
      disjointOwners := fun _ _ _ _ h => by simp [HostStateM6.empty] at h
      heldLeNext := fun _ h => by rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [HostStateM6.empty] at h
      ctrLeNext := fun _ => Nat.zero_le _
      tokensLt := fun _ _ h => by simp [HostStateM6.empty] at h
      modTokensLt := fun _ _ h => by simp [HostStateM6.empty] at h
      inputMarks := fun _ _ h => by simp [HostStateM6.empty] at h
      openMarkSessionDisjoint := fun _ _ _ _ _ _ h => by simp [HostStateM6.empty] at h
      openMarkModDisjoint := fun _ _ _ _ _ _ h => by simp [HostStateM6.empty] at h }

private theorem acceptedSyncM6_init :
    AcceptedSyncM6 (Model.KM.init false) ⟨[], []⟩ where
  declsEq := rfl
  settledPrefix := fun _ _ h => by simp at h
  settledLeChecked := Nat.zero_le _
  savedLen := rfl
  savedAt := fun _ hr => absurd hr (Nat.not_lt_zero _)

private theorem retainedFrameM6_nextInputId_le {ev : CallEventM6} {args : ArgsM6 ev.call}
    {out : WritebackM6 ev.call args ev.ret} (h : RetainedFrameM6 ev args out) :
    ev.pre.nextInputId ≤ ev.post.nextInputId := by
  have hleave := h.2
  rcases ev with ⟨c, pre, ret, post, obs⟩
  change pre.nextInputId ≤ post.nextInputId
  cases c with
  | session sc =>
    cases sc with
    | newInput _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
      rw [← hleave]; exact Nat.le_succ _
    | checkpoint _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      rcases out with ⟨inp', raw⟩
      cases ret <;> cases raw <;> simp at hleave
      · rw [← hleave.2]; exact le_rfl
      · rw [← hleave.2]; exact le_rfl
    | _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      rw [← Option.some.inj hleave]; try exact le_rfl
  | newRoot _ =>
    simp only [m6LeaveState] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact Nat.le_succ _
  | thaw _ _ =>
    simp only [m6LeaveState] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact Nat.le_succ _
  | nameNativeModule _ _ _ =>
    simp only [m6LeaveState] at hleave; rw [← Option.some.inj hleave]; exact le_rfl
  | enterRootView _ _ _ _ _ =>
    simp only [m6LeaveState] at hleave; rw [← Option.some.inj hleave]; exact le_rfl
  | rollbackModuleArtifact _ _ =>
    simp only [m6LeaveState] at hleave; rw [← Option.some.inj hleave]; exact le_rfl
  | beginModuleArtifact _ _ =>
    simp only [m6LeaveState] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl
  | commitModuleArtifact _ _ _ _ =>
    simp only [m6LeaveState] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl
  | importModuleArtifact _ _ _ _ =>
    simp only [m6LeaveState] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl
  | writeBootstrap _ _ _ _ =>
    simp only [m6LeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave]
    · rw [← hleave.2]
  | loadBootstrapMapped _ _ _ _ =>
    simp only [m6LeaveState, loadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact Nat.le_succ _
    · rw [← hleave.2]
  | loadBootstrapMappedRoot _ _ _ _ =>
    simp only [m6LeaveState, loadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact Nat.le_succ _
    · rw [← hleave.2]
  | freeze _ =>
    simp only [m6LeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl

private theorem retainedFrameM6_alloc_nextInputId {ev : CallEventM6} {args : ArgsM6 ev.call}
    {out : WritebackM6 ev.call args ev.ret} (h : RetainedFrameM6 ev args out)
    (ha : IsAllocEventM6 ⟨ev.call, ev.ret⟩) :
    (⟨ev.call, ev.ret⟩ : EventM6).input? = some ev.pre.nextInputId ∧
    ev.post.nextInputId = ev.pre.nextInputId + 1 := by
  have hleave := h.2
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | session sc =>
    cases sc with
    | newInput _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
      rw [← hleave]; exact ⟨by simp [EventM6.input?, hr], rfl⟩
    | _ => simp [IsAllocEventM6] at ha
  | newRoot _ =>
    simp only [m6LeaveState] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact ⟨by simp [EventM6.input?, hr], rfl⟩
  | thaw _ _ =>
    simp only [m6LeaveState] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact ⟨by simp [EventM6.input?, hr], rfl⟩
  | loadBootstrapMapped _ _ _ _ =>
    cases ret with
    | Err _ => simp [IsAllocEventM6] at ha
    | Ok j =>
      simp only [m6LeaveState, loadLeaveState] at hleave
      cases out with
      | Err _ => cases hleave
      | Ok inp' =>
        by_cases hr : j = pre.nextInputId <;> simp [hr] at hleave
        rw [← hleave]; exact ⟨by simp [EventM6.input?, hr], rfl⟩
  | loadBootstrapMappedRoot _ _ _ _ =>
    cases ret with
    | Err _ => simp [IsAllocEventM6] at ha
    | Ok j =>
      simp only [m6LeaveState, loadLeaveState] at hleave
      cases out with
      | Err _ => cases hleave
      | Ok inp' =>
        by_cases hr : j = pre.nextInputId <;> simp [hr] at hleave
        rw [← hleave]; exact ⟨by simp [EventM6.input?, hr], rfl⟩
  | _ => simp [IsAllocEventM6] at ha

private theorem retainedFrameM6_input_lt_post {ev : CallEventM6} {args : ArgsM6 ev.call}
    {out : WritebackM6 ev.call args ev.ret} (h : RetainedFrameM6 ev args out)
    (hpreLt : ∀ j inp, ev.pre.inputs j = some inp → j < ev.pre.nextInputId)
    {iid : InputId} (hinp : (⟨ev.call, ev.ret⟩ : EventM6).input? = some iid) :
    iid < ev.post.nextInputId := by
  by_cases ha : IsAllocEventM6 ⟨ev.call, ev.ret⟩
  · obtain ⟨h1, h2⟩ := retainedFrameM6_alloc_nextInputId h ha
    have hEq : iid = ev.pre.nextInputId := Option.some.inj (hinp.symm.trans h1)
    rw [hEq, h2]; exact Nat.lt_succ_self _
  · have hle := retainedFrameM6_nextInputId_le h
    have hargs := h.1
    rcases ev with ⟨c, pre, ret, post, obs⟩
    have hlive : ∃ inp, pre.inputs iid = some inp := by
      cases c with
      | session sc =>
        cases sc with
        | newInput _ => exact absurd trivial ha
        | strName i _ s =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; simp only [m6ArgsAt, sessionArgsAtM6] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | whnfUnder i ps _ _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; simp only [m6ArgsAt, sessionArgsAtM6] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | inferUnder i ps _ _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; simp only [m6ArgsAt, sessionArgsAtM6] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | defEqUnder i ps _ _ _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; simp only [m6ArgsAt, sessionArgsAtM6] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | commitCp i t =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; simp only [m6ArgsAt, sessionArgsAtM6] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | rollbackCp i t =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; simp only [m6ArgsAt, sessionArgsAtM6] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | numName i _ _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | level i _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | node i _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | declare i _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | flush i =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | checkpoint i =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | inspect i _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | viewOp i _ =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | releaseMem i =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
        | takeRelease i =>
          have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
      | newRoot _ => exact absurd trivial ha
      | thaw _ _ => exact absurd trivial ha
      | loadBootstrapMapped _ _ _ _ =>
        cases ret with | Ok _ => exact absurd trivial ha | Err _ => simp [EventM6.input?, CallM6.targetInput] at hinp
      | loadBootstrapMappedRoot _ _ _ _ =>
        cases ret with | Ok _ => exact absurd trivial ha | Err _ => simp [EventM6.input?, CallM6.targetInput] at hinp
      | nameNativeModule i _ _ =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs⟩
      | enterRootView i _ _ _ _ =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs⟩
      | beginModuleArtifact i _ =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs⟩
      | importModuleArtifact i _ _ _ =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs⟩
      | writeBootstrap i _ _ _ =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs⟩
      | freeze i =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs⟩
      | commitModuleArtifact i _ _ _ =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs.1⟩
      | rollbackModuleArtifact i _ =>
        have hi : i = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
        subst hi; exact ⟨_, hargs.1⟩
    obtain ⟨inp, hpi⟩ := hlive
    exact Nat.lt_of_lt_of_le (hpreLt iid inp hpi) hle

private theorem retainedFrameM6_inputs_lt_post {ev : CallEventM6} {args : ArgsM6 ev.call}
    {out : WritebackM6 ev.call args ev.ret} (h : RetainedFrameM6 ev args out)
    (hpreLt : ∀ j inp, ev.pre.inputs j = some inp → j < ev.pre.nextInputId) :
    ∀ j inp, ev.post.inputs j = some inp → j < ev.post.nextInputId := by
  have hleave := h.2
  have hle := retainedFrameM6_nextInputId_le h
  intro j inp hj
  have hupdLive : ∀ (i : InputId) (x : parse.Input) (old : parse.Input),
      ev.pre.inputs i = some old →
      ev.post.inputs j = setFnM6 ev.pre.inputs i (some x) j →
      j < ev.post.nextInputId := by
    intro i x old hold hset
    rw [hset] at hj
    unfold setFnM6 at hj
    by_cases hij : j = i
    · subst hij; exact Nat.lt_of_lt_of_le (hpreLt j old hold) hle
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)] at hj
      exact Nat.lt_of_lt_of_le (hpreLt j inp hj) hle
  have halloc : ∀ (x : parse.Input), ev.post = ev.pre.allocInput x → j < ev.post.nextInputId := by
    intro x hpost
    rw [hpost] at hj ⊢
    simp only [HostStateM6.allocInput, setFnM6] at hj ⊢
    by_cases hij : j = ev.pre.nextInputId
    · rw [hij]; exact Nat.lt_succ_self _
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)] at hj
      exact Nat.lt_of_lt_of_le (hpreLt j inp hj) (Nat.le_succ _)
  have hargs := h.1
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | session sc =>
    cases sc with
    | newInput _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
      exact halloc out hleave.symm
    | inspect _ _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      rw [hpost] at hj ⊢; exact hpreLt j inp hj
    | checkpoint i =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      rcases out with ⟨inp', raw⟩
      cases ret <;> cases raw <;> simp at hleave
      · exact hupdLive i inp' args.down hargs (by rw [← hleave.2]; rfl)
      · exact hupdLive i inp' args.down hargs (by rw [← hleave.2]; rfl)
    | strName i _ _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      simp only [m6ArgsAt, sessionArgsAtM6] at hargs
      cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some old => exact hupdLive i out old hpi (by rw [hpost]; rfl)
    | whnfUnder i _ _ _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      simp only [m6ArgsAt, sessionArgsAtM6] at hargs
      cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some old => exact hupdLive i out old hpi (by rw [hpost]; rfl)
    | inferUnder i _ _ _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      simp only [m6ArgsAt, sessionArgsAtM6] at hargs
      cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some old => exact hupdLive i out old hpi (by rw [hpost]; rfl)
    | defEqUnder i _ _ _ _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      simp only [m6ArgsAt, sessionArgsAtM6] at hargs
      cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some old => exact hupdLive i out old hpi (by rw [hpost]; rfl)
    | commitCp i _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      simp only [m6ArgsAt, sessionArgsAtM6] at hargs
      cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some old => exact hupdLive i out old hpi (by rw [hpost]; rfl)
    | rollbackCp i _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      simp only [m6ArgsAt, sessionArgsAtM6] at hargs
      cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some old => exact hupdLive i out old hpi (by rw [hpost]; rfl)
    | numName i _ _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
    | level i _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
    | node i _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
    | declare i _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
    | flush i =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
    | viewOp i _ =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
    | releaseMem i =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
    | takeRelease i =>
      simp only [m6LeaveState, m6SessionLeaveState] at hleave
      have hpost := (Option.some.inj hleave).symm
      exact hupdLive i out args.down hargs (by rw [hpost]; rfl)
  | newRoot _ =>
    simp only [m6LeaveState] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    exact halloc out hleave.symm
  | thaw _ _ =>
    simp only [m6LeaveState] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    exact halloc out hleave.symm
  | nameNativeModule i _ _ =>
    simp only [m6LeaveState] at hleave
    have hpost := (Option.some.inj hleave).symm
    exact hupdLive i out args.down.val hargs (by rw [hpost]; rfl)
  | enterRootView i _ _ _ _ =>
    simp only [m6LeaveState] at hleave
    have hpost := (Option.some.inj hleave).symm
    exact hupdLive i out args.down.val hargs (by rw [hpost]; rfl)
  | beginModuleArtifact i _ =>
    simp only [m6LeaveState] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
  | commitModuleArtifact i _ _ _ =>
    simp only [m6LeaveState] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · exact hupdLive i inp' args.down.1 hargs.1 (by rw [← hleave.2.2]; rfl)
    · exact hupdLive i inp' args.down.1 hargs.1 (by rw [← hleave.2]; rfl)
  | rollbackModuleArtifact i _ =>
    simp only [m6LeaveState] at hleave
    have hpost := (Option.some.inj hleave).symm
    exact hupdLive i out args.down.1 hargs.1 (by rw [hpost]; rfl)
  | importModuleArtifact i _ _ _ =>
    simp only [m6LeaveState] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
  | writeBootstrap _ _ _ _ =>
    simp only [m6LeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave] at hj ⊢; exact hpreLt j inp hj
    · rw [← hleave.2] at hj ⊢; exact hpreLt j inp hj
  | loadBootstrapMapped _ _ _ _ =>
    simp only [m6LeaveState, loadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · exact halloc _ hleave.2.symm
    · rw [← hleave.2] at hj ⊢; exact hpreLt j inp hj
  | loadBootstrapMappedRoot _ _ _ _ =>
    simp only [m6LeaveState, loadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · exact halloc _ hleave.2.symm
    · rw [← hleave.2] at hj ⊢; exact hpreLt j inp hj
  | freeze i =>
    simp only [m6LeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2] at hj ⊢
      simp only [HostStateM6.allocFrozen, HostStateM6.dropInput, setFnM6] at hj ⊢
      by_cases hij : j = i
      · simp [hij] at hj
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)] at hj; exact hpreLt j inp hj
    · exact hupdLive i _ args.down hargs (by rw [← hleave.2]; rfl)

private theorem execToConcurrentM6_nextInputId_mono {b : BuildIdentity} {pref : List CallEventM6}
    {σ : ConcurrentRuntimeM6} (hconc : ExecToConcurrentM6 b pref σ) {a c : Nat}
    (hac : a ≤ c) (hc : c ≤ pref.length) :
    (endStateM6 (pref.take a)).nextInputId ≤ (endStateM6 (pref.take c)).nextInputId := by
  induction c, hac using Nat.le_induction with
  | base => exact le_rfl
  | succ c hac ih =>
    have hk : c < pref.length := by omega
    obtain ⟨hpre, _, _, _, _, _, _, _, _, hret, _⟩ := hconc.2.2 c hk
    rw [endStateM6_take_succ hk]
    have hstep := retainedFrameM6_nextInputId_le hret
    have hpreN : (pref[c]'hk).pre.nextInputId = (endStateM6 (pref.take c)).nextInputId := by
      rw [hpre]; rfl
    exact (ih (by omega)).trans (hpreN ▸ hstep)

private theorem execToConcurrentM6_inputs_lt {b : BuildIdentity} {pref : List CallEventM6}
    {σ : ConcurrentRuntimeM6} (hconc : ExecToConcurrentM6 b pref σ) (n : Nat) (hn : n ≤ pref.length) :
    ∀ j inp, (endStateM6 (pref.take n)).inputs j = some inp →
      j < (endStateM6 (pref.take n)).nextInputId := by
  induction n with
  | zero => intro j inp h; simp [endStateM6, HostStateM6.empty] at h
  | succ n ih =>
    have hn' : n < pref.length := by omega
    obtain ⟨hpre, _, _, _, _, _, _, _, _, hret, _⟩ := hconc.2.2 n hn'
    rw [endStateM6_take_succ hn']
    refine retainedFrameM6_inputs_lt_post hret fun j inp hj => ?_
    rw [hpre] at hj ⊢
    simp only [HostObsM6.apply] at hj ⊢
    split at hj
    · cases hj
    · exact ih (by omega) j inp hj

private theorem execToConcurrentM6_no_alloc_after_use {b : BuildIdentity} {pref : List CallEventM6}
    {σ : ConcurrentRuntimeM6} (hconc : ExecToConcurrentM6 b pref σ) :
    let tr : TranscriptM6 := pref.map fun ev => ⟨ev.call, ev.ret⟩
    ∀ (iid : InputId) (j₁ j₂ : Nat) (ev₁ ev₂ : EventM6), j₁ < j₂ →
      tr[j₁]? = some ev₁ → tr[j₂]? = some ev₂ →
      ev₁.input? = some iid → ev₂.input? = some iid → ¬ IsAllocEventM6 ev₂ := by
  intro tr iid j₁ j₂ ev₁ ev₂ hlt h₁ h₂ hinp₁ hinp₂ halloc
  simp only [tr, List.getElem?_map, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨ce₁, hce₁, rfl⟩ := h₁
  obtain ⟨ce₂, hce₂, rfl⟩ := h₂
  obtain ⟨hj₁, rfl⟩ := List.getElem?_eq_some_iff.mp hce₁
  obtain ⟨hj₂, rfl⟩ := List.getElem?_eq_some_iff.mp hce₂
  obtain ⟨hpre₁, _, _, _, _, _, _, _, _, hret₁, _⟩ := hconc.2.2 j₁ hj₁
  obtain ⟨hpre₂, _, _, _, _, _, _, _, _, hret₂, _⟩ := hconc.2.2 j₂ hj₂
  have hlt1 : iid < (pref[j₁]'hj₁).post.nextInputId :=
    retainedFrameM6_input_lt_post hret₁ (fun j inp hj => by
      rw [hpre₁] at hj ⊢; simp only [HostObsM6.apply] at hj ⊢
      split at hj
      · cases hj
      · exact execToConcurrentM6_inputs_lt hconc j₁ (by omega) j inp hj) hinp₁
  have hmono := execToConcurrentM6_nextInputId_mono hconc (a := j₁ + 1) (c := j₂) hlt (by omega)
  rw [endStateM6_take_succ hj₁] at hmono
  have hpre2N : (pref[j₂]'hj₂).pre.nextInputId = (endStateM6 (pref.take j₂)).nextInputId := by
    rw [hpre₂]; rfl
  obtain ⟨hallocInp, _⟩ := retainedFrameM6_alloc_nextInputId hret₂ halloc
  have hEq : iid = (pref[j₂]'hj₂).pre.nextInputId := Option.some.inj (hinp₂.symm.trans hallocInp)
  exact Nat.lt_irrefl _ (hEq ▸ Nat.lt_of_lt_of_le hlt1 (hpre2N ▸ hmono))

private theorem meaningOfInput_base_packed {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) :
    (meaningOfInput s).name 0#u32 = some .anonymous ∧
    (meaningOfInput s).level 0#u32 = some .zero := by
  have hdn : DenotesName s 0#u32 .anonymous := NameKeyDenotes.root hp.keys.rootKey
  have hdl : DenotesLevel s 0#u32 .zero := DenotesLevel.zero hp.terms.levelZero
  refine ⟨?_, ?_⟩
  · simp only [meaningOfInput]
    split
    · rename_i hex
      exact congrArg some (DenotesName.functional hex.choose_spec hdn)
    · rename_i hne
      exact absurd ⟨.anonymous, hdn⟩ hne
  · simp only [meaningOfInput]
    split
    · rename_i hex
      exact congrArg some (DenotesLevel.functional hex.choose_spec hdl)
    · rename_i hne
      exact absurd ⟨.zero, hdl⟩ hne

private theorem meaningMatchesStateM6_step {emitted : List (List UInt8)}
    {st post : HostStateM6} {mPre : InputId → Meaning}
    {k' : InputId → Model.KM} {g' : InputId → RepGhost}
    {cpStack' : InputId → List OpenCp} {ctr' : InputId → Nat}
    {fm' : FrozenId → Model.FrozenK} {fms' : FrozenId → Meaning}
    (hms : MeaningMatchesStateM6 st mPre)
    (hnext : st.nextInputId ≤ post.nextInputId)
    (hsim : HostSimM6 emitted post k' g' cpStack' ctr' fm' fms') :
    MeaningMatchesStateM6 post (fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => mPre iid) := by
  refine ⟨fun iid inp hinp => by simp [hinp],
    fun iid hle => by
      have hnone := (hsim.freshInputs iid hle).1
      simp only [hnone]
      exact hms.2.1 iid (hnext.trans hle),
    fun iid => ?_⟩
  cases hinp : post.inputs iid with
  | none =>
    simp only [hinp]; exact hms.2.2 iid
  | some inp =>
    simp only [hinp]
    have hlive := hsim.liveInv iid inp hinp
    cases hf : (k' iid).failed with
    | true =>
      simp only [hf, ↓reduceIte] at hlive
      exact meaningOfInput_base_packed hlive.packed
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hlive
      exact meaningOfInput_base_packed hlive.packed

private structure DagStepWitness where
  renAt : Model.Renaming
  kP : InputId → Model.KM
  gP : InputId → RepGhost
  cpP : InputId → List OpenCp
  ctrP : InputId → Nat
  fmP : FrozenId → Model.FrozenK
  fmsP : FrozenId → Meaning

private def DagStepWitness.default : DagStepWitness where
  renAt := Model.Renaming.id
  kP := fun _ => Model.KM.init false
  gP := fun _ => ⟨fun _ => none, []⟩
  cpP := fun _ => []
  ctrP := fun _ => 0
  fmP := fun _ => Model.KM.init false
  fmsP := fun _ => defaultMeaning

private def kAtOf (kPost : Model.DagSite → InputId → Model.KM) (r j : Nat) (iid : InputId) :
    Model.KM :=
  match j with
  | 0 => Model.KM.init false
  | j' + 1 => kPost ⟨r, j'⟩ iid

/-- Per-site simulation invariant up to rank `R` used inside `dag_trace_sim`. -/
private def DagSiteOK (F : List TranscriptM6) (W : DagWiring F)
    (prefOf : Nat → List CallEventM6) (ms : Nat → Nat → InputId → Meaning)
    (ren : Model.DagSite → Model.Renaming)
    (kPost : Model.DagSite → InputId → Model.KM)
    (gPost : Model.DagSite → InputId → RepGhost)
    (cpStackPost : Model.DagSite → InputId → List OpenCp)
    (ctrPost : Model.DagSite → InputId → Nat)
    (fmPost : Model.DagSite → FrozenId → Model.FrozenK)
    (fmsPost : Model.DagSite → FrozenId → Meaning)
    (k i : Nat) (tr : TranscriptM6) (hi : i < (prefOf k).length) : Prop :=
  let ev := (prefOf k)[i]'hi
  let kPre := kAtOf kPost k i
  HostSimM6 (emittedSectionsM6 F) ev.post (kPost ⟨k, i⟩) (gPost ⟨k, i⟩)
    (cpStackPost ⟨k, i⟩) (ctrPost ⟨k, i⟩) (fmPost ⟨k, i⟩) (fmsPost ⟨k, i⟩) ∧
  (∀ iid, cpStackPost ⟨k, i⟩ iid = cpStackAt tr (i + 1) iid) ∧
  (∀ iid, AcceptedSyncM6 (kPost ⟨k, i⟩ iid) (acceptedDagState F W ms ren k (i + 1) iid)) ∧
  (∀ iid, ModelEventSimM6 tr ms ren k i iid ⟨ev.call, ev.ret⟩ (kPre iid) (kPost ⟨k, i⟩ iid)) ∧
  StepReadableM6 F W ms k i tr ⟨ev.call, ev.ret⟩ ∧
  MarksMatchTranscriptM6 tr (ms k) (gPost ⟨k, i⟩) (cpStackPost ⟨k, i⟩) (i + 1) ∧
  FrozensMatchTranscriptM6 F W ms ren k tr ev.post (fmPost ⟨k, i⟩) (fmsPost ⟨k, i⟩) (i + 1) ∧
  (∀ iid, ((⟨ev.call, ev.ret⟩ : EventM6).input? ≠ some iid ∨ ¬ IsRollbackAtM6 tr i) →
    let sc := settledCount (acceptedDagState F W ms ren k i iid).decls
    sc ≤ settledCount (acceptedDagState F W ms ren k (i + 1) iid).decls ∧
    (kPre iid).toK.entries.take sc = (kPost ⟨k, i⟩ iid).toK.entries.take sc) ∧
  (∀ iidJ cpJ argJ provJ bytes h,
    (⟨ev.call, ev.ret⟩ : EventM6) = ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ →
    CertSection (emittedSectionsM6 F) (kPre iidJ)
      (acceptedDagState F W ms ren k i iidJ) cpJ bytes h) ∧
  (∀ iidJ pathJ secs tc bytes,
    (⟨ev.call, ev.ret⟩ : EventM6) = ⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ →
    ReliedWrite W k i →
    CertSnapshot (emittedSectionsM6 F) (kPre iidJ) (ms k i iidJ)
      (acceptedDagState F W ms ren k i iidJ) bytes secs tc) ∧
  MeaningMatchesStateM6 ev.post (ms k (i + 1))

private theorem dagSiteOK_congr {F : List TranscriptM6} {W : DagWiring F}
    {prefOf : Nat → List CallEventM6} {ms : Nat → Nat → InputId → Meaning}
    {ren₁ ren₂ : Model.DagSite → Model.Renaming}
    {kPost₁ kPost₂ : Model.DagSite → InputId → Model.KM}
    {gPost₁ gPost₂ : Model.DagSite → InputId → RepGhost}
    {cpStackPost₁ cpStackPost₂ : Model.DagSite → InputId → List OpenCp}
    {ctrPost₁ ctrPost₂ : Model.DagSite → InputId → Nat}
    {fmPost₁ fmPost₂ : Model.DagSite → FrozenId → Model.FrozenK}
    {fmsPost₁ fmsPost₂ : Model.DagSite → FrozenId → Meaning}
    {k i : Nat} {tr : TranscriptM6} {hi : i < (prefOf k).length}
    (hrenCur : ren₁ ⟨k, i⟩ = ren₂ ⟨k, i⟩)
    (hrenLt : ∀ t, W.lt t ⟨k, i⟩ → ren₁ t = ren₂ t)
    (hkPre : kAtOf kPost₁ k i = kAtOf kPost₂ k i)
    (hkPost : kPost₁ ⟨k, i⟩ = kPost₂ ⟨k, i⟩)
    (hgPost : gPost₁ ⟨k, i⟩ = gPost₂ ⟨k, i⟩)
    (hcpPost : cpStackPost₁ ⟨k, i⟩ = cpStackPost₂ ⟨k, i⟩)
    (hctrPost : ctrPost₁ ⟨k, i⟩ = ctrPost₂ ⟨k, i⟩)
    (hfmPost : fmPost₁ ⟨k, i⟩ = fmPost₂ ⟨k, i⟩)
    (hfmsPost : fmsPost₁ ⟨k, i⟩ = fmsPost₂ ⟨k, i⟩)
    (h : DagSiteOK F W prefOf ms ren₁ kPost₁ gPost₁ cpStackPost₁ ctrPost₁ fmPost₁ fmsPost₁ k i tr hi) :
    DagSiteOK F W prefOf ms ren₂ kPost₂ gPost₂ cpStackPost₂ ctrPost₂ fmPost₂ fmsPost₂ k i tr hi := by
  have haccI : ∀ iid, acceptedDagState F W ms ren₁ k i iid = acceptedDagState F W ms ren₂ k i iid :=
    fun iid => acceptedDagState_congr_lt ⟨k, i⟩ iid hrenLt
  have haccS : ∀ iid, acceptedDagState F W ms ren₁ k (i + 1) iid = acceptedDagState F W ms ren₂ k (i + 1) iid :=
    fun iid => acceptedDagState_succ_congr hrenCur hrenLt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5, ?_, ?_, ?_, ?_, ?_, h11⟩
  · rwa [← hkPost, ← hgPost, ← hcpPost, ← hctrPost, ← hfmPost, ← hfmsPost]
  · intro iid; rw [← hcpPost]; exact h2 iid
  · intro iid; rw [← hkPost, ← haccS iid]; exact h3 iid
  · intro iid; rw [← hkPre, ← hkPost]; exact modelEventSimM6_congr_ren (h4 iid)
  · rwa [← hgPost, ← hcpPost]
  · intro fid fr hfr
    obtain ⟨j, hj, iidF, htrJ, hfmsJ, hsyncJ⟩ := h7 fid fr hfr
    have haccJ : acceptedDagState F W ms ren₁ k j iidF = acceptedDagState F W ms ren₂ k j iidF := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hltJ | rfl
      · exact acceptedDagState_congr_lt ⟨k, j⟩ iidF fun t ht =>
          hrenLt t (Nat.lt_trans ht (W.runMono k j i hltJ))
      · exact haccI iidF
    refine ⟨j, hj, iidF, htrJ, ?_, ?_⟩
    · rw [← hfmsPost]; exact hfmsJ
    · rw [← hfmPost, ← haccJ]; exact hsyncJ
  · intro iid hcond; rw [← hkPre, ← hkPost, ← haccI iid, ← haccS iid]; exact h8 iid hcond
  · intro iidJ cpJ argJ provJ bytes hh heq; rw [← hkPre, ← haccI iidJ]; exact h9 iidJ cpJ argJ provJ bytes hh heq
  · intro iidJ pathJ secs tc bytes heq hrel; rw [← hkPre, ← haccI iidJ]; exact h10 iidJ pathJ secs tc bytes heq hrel

/-- Strong-induction DAG trace simulation along `W.rank` (up to `maxRankOf F W`): either `F`
exhibits an explicit BLAKE3 collision, or there exist handle meanings `ms`, import renamings
`importRen`, and per-site `KM` states satisfying `ReadableDag` and `DagTraceSimAt` on every
process in `F`. -/
theorem dag_trace_sim {b : BuildIdentity}
    {F : List TranscriptM6} (W : DagWiring F)
    (hruns : ∀ (k : Nat) tr, F[k]? = some tr → RunsM6 b tr) :
    HasBlake3CollisionM6 F ∨
    ∃ (ms : Nat → Nat → InputId → Meaning)
      (importRen : Model.DagSite → Model.Renaming)
      (kAt : Nat → Nat → InputId → Model.KM),
      ReadableDag F W ms ∧
      ∀ (k : Nat) (tr : TranscriptM6), F[k]? = some tr → DagTraceSimAt F W ms importRen kAt k tr := by
  by_cases hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F)
  · right
    have hrunOpt : ∀ k : Nat, ∃ o : Option (List CallEventM6 × ConcurrentRuntimeM6),
        ∀ tr, F[k]? = some tr → ∃ pref σ, o = some (pref, σ) ∧
          ExecToConcurrentM6 b pref σ ∧ tr = pref.map fun ev => ⟨ev.call, ev.ret⟩ := by
      intro k
      cases hFk : F[k]? with
      | none => exact ⟨none, fun _ h => by cases h⟩
      | some tr =>
        obtain ⟨pref, ⟨σ, hconc⟩, htr⟩ := hruns k tr hFk
        exact ⟨some (pref, σ), fun tr' h' => by
          obtain rfl : tr = tr' := Option.some.inj h'
          exact ⟨pref, σ, rfl, hconc, htr⟩⟩
    let chosenRun : Nat → Option (List CallEventM6 × ConcurrentRuntimeM6) :=
      fun k => Classical.choose (hrunOpt k)
    let prefOf : Nat → List CallEventM6 := fun k =>
      match chosenRun k with
      | some (pref, _) => pref
      | none => []
    have hrunSpec : ∀ k tr, F[k]? = some tr →
        ∃ σ, ExecToConcurrentM6 b (prefOf k) σ ∧
          tr = (prefOf k).map fun ev => ⟨ev.call, ev.ret⟩ := by
      intro k tr hFk
      obtain ⟨pref, σ, hEq, hconc, htr⟩ := Classical.choose_spec (hrunOpt k) tr hFk
      have hpeq : prefOf k = pref := by simp [prefOf, chosenRun, hEq]
      rw [hpeq]
      exact ⟨σ, hconc, htr⟩
    let ms : Nat → Nat → InputId → Meaning :=
      fun k i iid => meaningAtM6 (fun t => endStateM6 ((prefOf k).take t)) i iid
    have hms0 : ∀ k, MeaningMatchesStateM6 HostStateM6.empty (ms k 0) := fun k =>
      ⟨fun _ _ h => by simp [HostStateM6.empty] at h, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    have hmsStepEq : ∀ k i (hi : i < (prefOf k).length),
        ms k (i + 1) = fun iid => match ((prefOf k)[i]'hi).post.inputs iid with
          | some inp => meaningOfInput inp | none => ms k i iid := by
      intro k i hi
      funext iid
      simp only [ms, meaningAtM6, endStateM6_take_succ hi]
    -- Rank induction up to `R`: construct step witnesses for every site with `W.rank ⟨k, i⟩ < R`.
    have hrankInd : ∀ R : Nat,
        ∃ (ren : Model.DagSite → Model.Renaming)
          (kPost : Model.DagSite → InputId → Model.KM)
          (gPost : Model.DagSite → InputId → RepGhost)
          (cpStackPost : Model.DagSite → InputId → List OpenCp)
          (ctrPost : Model.DagSite → InputId → Nat)
          (fmPost : Model.DagSite → FrozenId → Model.FrozenK)
          (fmsPost : Model.DagSite → FrozenId → Meaning),
          ∀ k tr, F[k]? = some tr → ∀ i (hi : i < (prefOf k).length),
            W.rank ⟨k, i⟩ < R →
            DagSiteOK F W prefOf ms ren kPost gPost cpStackPost ctrPost fmPost fmsPost k i tr hi := by
      intro R
      induction R with
      | zero =>
        exact ⟨fun _ => Model.Renaming.id, fun _ _ => Model.KM.init false,
          fun _ _ => ⟨fun _ => none, []⟩, fun _ _ => [], fun _ _ => 0,
          fun _ _ => Model.KM.init false, fun _ _ => defaultMeaning,
          fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
      | succ R ih =>
        obtain ⟨ren, kPost, gPost, cpStackPost, ctrPost, fmPost, fmsPost, hOK⟩ := ih
        have hstepAt : ∀ s : Model.DagSite,
            ∃ w : DagStepWitness,
              ∀ tr (hFk : F[s.run]? = some tr) (hi : s.step < (prefOf s.run).length),
                W.rank s = R →
                let renS := fun x => if x = s then w.renAt else ren x
                let kPostS := fun x => if x = s then w.kP else kPost x
                let gPostS := fun x => if x = s then w.gP else gPost x
                let cpPostS := fun x => if x = s then w.cpP else cpStackPost x
                let ctrPostS := fun x => if x = s then w.ctrP else ctrPost x
                let fmPostS := fun x => if x = s then w.fmP else fmPost x
                let fmsPostS := fun x => if x = s then w.fmsP else fmsPost x
                DagSiteOK F W prefOf ms renS kPostS gPostS cpPostS ctrPostS fmPostS fmsPostS
                  s.run s.step tr hi := by
          intro s
          by_cases hR : W.rank s = R
          · cases hFk : F[s.run]? with
            | none =>
              exact ⟨DagStepWitness.default, fun _ h => by cases h⟩
            | some tr =>
              by_cases hi : s.step < (prefOf s.run).length
              · obtain ⟨σ, hconc, htr⟩ := hrunSpec s.run tr hFk
                -- Assemble `CertReg` at `s` from `hOK` on all strictly lower-ranked sites.
                have hreg : CertReg F W ms ren (kAtOf kPost) s := by
                  refine ⟨?_, ?_⟩
                  · intro t trJ iidJ cpJ argJ provJ bytes hh hlt hFt hevT
                    obtain ⟨_, _, htrJ⟩ := hrunSpec t.run trJ hFt
                    have hltR : W.rank t < R := by rw [← hR]; exact hlt
                    have htLen : t.step < (prefOf t.run).length := by
                      have h1 := (List.getElem?_eq_some_iff.mp hevT).1
                      rw [htrJ, List.length_map] at h1; exact h1
                    have hT := hOK t.run trJ hFt t.step htLen hltR
                    have hevEq : (⟨((prefOf t.run)[t.step]'htLen).call, ((prefOf t.run)[t.step]'htLen).ret⟩ : EventM6) =
                        ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, hh)⟩ := by
                      rw [htrJ, List.getElem?_map, List.getElem?_eq_getElem htLen] at hevT
                      exact Option.some.inj hevT
                    exact hT.2.2.2.2.2.2.2.2.1 iidJ cpJ argJ provJ bytes hh hevEq
                  · intro t trJ iidJ pathJ secs tc bytes hlt hFt hevT hrel
                    obtain ⟨_, _, htrJ⟩ := hrunSpec t.run trJ hFt
                    have hltR : W.rank t < R := by rw [← hR]; exact hlt
                    have htLen : t.step < (prefOf t.run).length := by
                      have h1 := (List.getElem?_eq_some_iff.mp hevT).1
                      rw [htrJ, List.length_map] at h1; exact h1
                    have hT := hOK t.run trJ hFt t.step htLen hltR
                    have hevEq : (⟨((prefOf t.run)[t.step]'htLen).call, ((prefOf t.run)[t.step]'htLen).ret⟩ : EventM6) =
                        ⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ := by
                      rw [htrJ, List.getElem?_map, List.getElem?_eq_getElem htLen] at hevT
                      exact Option.some.inj hevT
                    exact hT.2.2.2.2.2.2.2.2.2.1 iidJ pathJ secs tc bytes hevEq hrel
                -- Assemble pre-state invariants at `(s.run, s.step)` (either `0` or from `s.step - 1`).
                have hpre : ∃ (gPre : InputId → RepGhost) (cpPre : InputId → List OpenCp)
                    (ctrPre : InputId → Nat) (fmPre : FrozenId → Model.FrozenK)
                    (fmsPre : FrozenId → Meaning),
                    HostSimM6 (emittedSectionsM6 F) (endStateM6 ((prefOf s.run).take s.step))
                      (kAtOf kPost s.run s.step) gPre cpPre ctrPre fmPre fmsPre ∧
                    MeaningMatchesStateM6 (endStateM6 ((prefOf s.run).take s.step)) (ms s.run s.step) ∧
                    (∀ iid, AcceptedSyncM6 (kAtOf kPost s.run s.step iid)
                      (acceptedDagState F W ms ren s.run s.step iid)) ∧
                    (∀ iid, cpPre iid = cpStackAt tr s.step iid) ∧
                    MarksMatchTranscriptM6 tr (ms s.run) gPre cpPre s.step ∧
                    FrozensMatchTranscriptM6 F W ms ren s.run tr
                      (endStateM6 ((prefOf s.run).take s.step)) fmPre fmsPre s.step := by
                  rcases s with ⟨k, i⟩
                  cases i with
                  | zero =>
                    refine ⟨fun _ => ⟨fun _ => none, []⟩, fun _ => [], fun _ => 0,
                      fun _ => Model.KM.init false, fun _ => defaultMeaning,
                      hostSimM6_empty _, hms0 k, fun _ => ?_,
                      fun _ => rfl, fun _ _ _ hm => by simp at hm,
                      fun _ _ hf => by simp [endStateM6, HostStateM6.empty] at hf⟩
                    rw [acceptedDagState]; exact acceptedSyncM6_init
                  | succ i' =>
                    have hltPrev : W.rank ⟨k, i'⟩ < R := by
                      rw [← hR]; exact W.rankStep k i'
                    have hprev := hOK k tr hFk i' (Nat.lt_of_succ_lt hi) hltPrev
                    rw [endStateM6_take_succ (Nat.lt_of_succ_lt hi)]
                    exact ⟨gPost ⟨k, i'⟩, cpStackPost ⟨k, i'⟩, ctrPost ⟨k, i'⟩,
                      fmPost ⟨k, i'⟩, fmsPost ⟨k, i'⟩,
                      hprev.1, hprev.2.2.2.2.2.2.2.2.2.2, hprev.2.2.1, hprev.2.1,
                      hprev.2.2.2.2.2.1, hprev.2.2.2.2.2.2.1⟩
                obtain ⟨gPre, cpPre, ctrPre, fmPre, fmsPre, hsimPre, hmsPre, hsyncPre, hcpPre, hmkPre, hfrPre⟩ := hpre
                obtain ⟨renAt, kP, gP, cpP, ctrP, fmP, fmsP,
                    hsimP, hcpP, hsyncP, hmesP, hreadP, hmkP, hfrP, hsettleP, hsecP, hsnapP⟩ :=
                  dag_step_concurrent hFk htr hi hconc hnc hsimPre hmsPre (hmsStepEq s.run s.step hi)
                    hsyncPre hcpPre hmkPre hfrPre hreg
                have hnextLe : (endStateM6 ((prefOf s.run).take s.step)).nextInputId ≤
                    ((prefOf s.run)[s.step]'hi).post.nextInputId := by
                  obtain ⟨hpreEq, _, _, _, _, _, _, _, _, hret, _⟩ := hconc.2.2 s.step hi
                  have h1 := retainedFrameM6_nextInputId_le hret
                  have h2 : ((prefOf s.run)[s.step]'hi).pre.nextInputId =
                      (endStateM6 ((prefOf s.run).take s.step)).nextInputId := by rw [hpreEq]; rfl
                  exact h2 ▸ h1
                have hmsP : MeaningMatchesStateM6 ((prefOf s.run)[s.step]'hi).post (ms s.run (s.step + 1)) := by
                  rw [hmsStepEq s.run s.step hi]
                  exact meaningMatchesStateM6_step hmsPre hnextLe hsimP
                have hcpStackS : ∀ iid, cpP iid = cpStackAt tr (s.step + 1) iid := by
                  intro iid
                  rw [hcpP iid, hcpPre iid, cpStackAt_succ]
                  have hevGet : tr[s.step]? = some ⟨((prefOf s.run)[s.step]'hi).call,
                      ((prefOf s.run)[s.step]'hi).ret⟩ := by
                    rw [htr, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
                  rw [hevGet]
                refine ⟨⟨renAt, kP, gP, cpP, ctrP, fmP, fmsP⟩, fun tr' hFk' hi' _ => ?_⟩
                obtain rfl : tr = tr' := Option.some.inj hFk'
                have hkPreEq : kAtOf (fun x => if x = s then kP else kPost x) s.run s.step =
                    kAtOf kPost s.run s.step := by
                  rcases s with ⟨k, i⟩
                  cases i with
                  | zero => rfl
                  | succ i' =>
                    have hne : (⟨k, i'⟩ : Model.DagSite) ≠ ⟨k, i' + 1⟩ := by
                      intro h; have := congrArg Model.DagSite.step h; exact Nat.ne_of_lt (Nat.lt_succ_self i') this
                    funext iid
                    simp [kAtOf, hne]
                have haccIEq : ∀ iid,
                    acceptedDagState F W ms (fun x => if x = s then renAt else ren x) s.run s.step iid =
                    acceptedDagState F W ms ren s.run s.step iid := by
                  intro iid
                  refine acceptedDagState_congr_lt s iid fun t hlt => ?_
                  have hne : t ≠ s := fun h => by subst h; exact Nat.lt_irrefl _ hlt
                  simp [hne]
                have hrenEqS : (fun x => if x = s then renAt else ren x) =
                    (fun x => if x = ⟨s.run, s.step⟩ then renAt else ren x) := by
                  cases s; rfl
                refine ⟨by simpa using hsimP, by simpa using hcpStackS, by simpa [hrenEqS] using hsyncP,
                  ?_, hreadP, by simpa using hmkP, by simpa [hrenEqS] using hfrP, ?_, ?_, ?_, hmsP⟩
                · intro iid; simp only [ite_true, hkPreEq]; exact modelEventSimM6_congr_ren (hmesP iid)
                · intro iid hcond
                  simp only [ite_true, hkPreEq, haccIEq iid, hrenEqS]
                  exact hsettleP iid hcond
                · intro iidJ cpJ argJ provJ bytes hh heq
                  rw [hkPreEq, haccIEq iidJ]; exact hsecP iidJ cpJ argJ provJ bytes hh heq
                · intro iidJ pathJ secs tc bytes heq hrel
                  rw [hkPreEq, haccIEq iidJ]; exact hsnapP iidJ pathJ secs tc bytes heq hrel
              · exact ⟨DagStepWitness.default, fun _ _ hi' _ => absurd hi' hi⟩
          · exact ⟨DagStepWitness.default, fun _ _ _ hR' => absurd hR' hR⟩
        -- Stitch the new rank-`R` layer on top of the `< R` functions using a single `pick`.
        let pick : Model.DagSite → DagStepWitness := fun s => Classical.choose (hstepAt s)
        let ren' : Model.DagSite → Model.Renaming := fun s =>
          if W.rank s < R then ren s else if W.rank s = R then (pick s).renAt else Model.Renaming.id
        let kPost' : Model.DagSite → InputId → Model.KM := fun s =>
          if W.rank s < R then kPost s else if W.rank s = R then (pick s).kP else fun _ => Model.KM.init false
        let gPost' : Model.DagSite → InputId → RepGhost := fun s =>
          if W.rank s < R then gPost s else if W.rank s = R then (pick s).gP else fun _ => ⟨fun _ => none, []⟩
        let cpPost' : Model.DagSite → InputId → List OpenCp := fun s =>
          if W.rank s < R then cpStackPost s else if W.rank s = R then (pick s).cpP else fun _ => []
        let ctrPost' : Model.DagSite → InputId → Nat := fun s =>
          if W.rank s < R then ctrPost s else if W.rank s = R then (pick s).ctrP else fun _ => 0
        let fmPost' : Model.DagSite → FrozenId → Model.FrozenK := fun s =>
          if W.rank s < R then fmPost s else if W.rank s = R then (pick s).fmP else fun _ => Model.KM.init false
        let fmsPost' : Model.DagSite → FrozenId → Meaning := fun s =>
          if W.rank s < R then fmsPost s else if W.rank s = R then (pick s).fmsP else fun _ => defaultMeaning
        refine ⟨ren', kPost', gPost', cpPost', ctrPost', fmPost', fmsPost', ?_⟩
        intro k tr hFk i hi hltSucc
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hltSucc) with hlt | hEq
        · refine dagSiteOK_congr
            (by simp only [ren', hlt, ↓reduceIte])
            (fun t ht => by simp only [ren', Nat.lt_trans ht hlt, ↓reduceIte])
            ?_
            (by simp only [kPost', hlt, ↓reduceIte]) (by simp only [gPost', hlt, ↓reduceIte])
            (by simp only [cpPost', hlt, ↓reduceIte]) (by simp only [ctrPost', hlt, ↓reduceIte])
            (by simp only [fmPost', hlt, ↓reduceIte]) (by simp only [fmsPost', hlt, ↓reduceIte])
            (hOK k tr hFk i hi hlt)
          cases i with
          | zero => rfl
          | succ i' =>
            have hlt' : W.rank ⟨k, i'⟩ < R := Nat.lt_trans (W.rankStep k i') hlt
            funext iid; simp only [kAtOf, kPost', hlt', ↓reduceIte]
        · have hspec := Classical.choose_spec (hstepAt ⟨k, i⟩) tr hFk hi hEq
          refine dagSiteOK_congr
            (by simp only [ren', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (fun t ht => by
              have htR : W.rank t < R := hEq ▸ ht
              have hne : t ≠ ⟨k, i⟩ := fun h => by subst h; exact Nat.lt_irrefl _ ht
              simp only [ren', htR, hne, ↓reduceIte])
            ?_
            (by simp only [kPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [gPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [cpPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [ctrPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [fmPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [fmsPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            hspec
          cases i with
          | zero => rfl
          | succ i' =>
            have hlt' : W.rank ⟨k, i'⟩ < R := hEq ▸ W.rankStep k i'
            have hne : (⟨k, i'⟩ : Model.DagSite) ≠ ⟨k, i' + 1⟩ := by
              intro h; have := congrArg Model.DagSite.step h; exact Nat.ne_of_lt (Nat.lt_succ_self i') this
            funext iid; simp only [kAtOf, kPost', hlt', hne, ↓reduceIte]
    obtain ⟨Rmax, hRmax⟩ := maxRankOf F W
    obtain ⟨ren, kPost, gPost, cpStackPost, ctrPost, fmPost, fmsPost, hOK⟩ := hrankInd Rmax
    have hSiteAll : ∀ k tr, F[k]? = some tr → ∀ i (hi : i < (prefOf k).length),
        DagSiteOK F W prefOf ms ren kPost gPost cpStackPost ctrPost fmPost fmsPost k i tr hi := by
      intro k tr hFk i hi
      obtain ⟨_, _, htr⟩ := hrunSpec k tr hFk
      have hiTr : i < tr.length := by rw [htr, List.length_map]; exact hi
      exact hOK k tr hFk i hi (hRmax k tr hFk i hiTr)
    refine ⟨ms, ren, kAtOf kPost, ?_, ?_⟩
    · -- `ReadableDag F W ms`
      refine ⟨?_, ?_, ?_⟩
      · intro k tr hFk
        obtain ⟨σ, hconc, htr⟩ := hrunSpec k tr hFk
        have hlenEq : tr.length = (prefOf k).length := by rw [htr, List.length_map]
        have hmsLe : ∀ i ≤ (prefOf k).length,
            MeaningMatchesStateM6 (endStateM6 ((prefOf k).take i)) (ms k i) := by
          intro i hi
          cases i with
          | zero => exact hms0 k
          | succ i' =>
            rw [endStateM6_take_succ (Nat.lt_of_succ_le hi)]
            exact (hSiteAll k tr hFk i' (Nat.lt_of_succ_le hi)).2.2.2.2.2.2.2.2.2.2
        have hbase : ∀ i iid, (ms k i iid).name 0#u32 = some .anonymous ∧
            (ms k i iid).level 0#u32 = some .zero := by
          intro i iid
          by_cases hi : i ≤ (prefOf k).length
          · exact (hmsLe i hi).2.2 iid
          · have hgt : (prefOf k).length ≤ i := by omega
            clear hi
            induction i, hgt using Nat.le_induction with
            | base => exact (hmsLe (prefOf k).length le_rfl).2.2 iid
            | succ m hm ih =>
              have htk : (prefOf k).take (m + 1) = (prefOf k).take (prefOf k).length := by
                rw [List.take_of_length_le (by omega), List.take_length]
              cases hinp : (endStateM6 ((prefOf k).take (prefOf k).length)).inputs iid with
              | none =>
                simp only [ms, meaningAtM6, htk, hinp]; exact ih
              | some inp =>
                simp only [ms, meaningAtM6, htk, hinp]
                rw [← (hmsLe (prefOf k).length le_rfl).1 iid inp hinp]
                exact (hmsLe (prefOf k).length le_rfl).2.2 iid
        have hstepAtI : ∀ i ev, tr[i]? = some ev →
            ∃ hi : i < (prefOf k).length,
              ev = ⟨((prefOf k)[i]'hi).call, ((prefOf k)[i]'hi).ret⟩ ∧
              StepReadableM6 F W ms k i tr ev := by
          intro i ev hev
          have hi : i < (prefOf k).length := by
            have := (List.getElem?_eq_some_iff.mp hev).1; omega
          have heq : ev = ⟨((prefOf k)[i]'hi).call, ((prefOf k)[i]'hi).ret⟩ := by
            rw [htr, List.getElem?_map, List.getElem?_eq_getElem hi] at hev
            exact (Option.some.inj hev).symm
          exact ⟨hi, heq, heq ▸ (hSiteAll k tr hFk i hi).2.2.2.2.1⟩
        exact ⟨hbase,
          fun i c r hev => (hstepAtI i _ hev).2.2.built c r rfl,
          fun i c r hev => (hstepAtI i _ hev).2.2.inspected c r rfl,
          fun i iid op n hev hop => (hstepAtI i _ hev).2.2.named iid op n rfl hop,
          fun i ev iid hev hno => (hstepAtI i ev hev).2.2.kept iid hno,
          fun i ev iid hev hne => (hstepAtI i ev hev).2.2.otherInput iid hne,
          fun i j ev iid hev hinp hroll => (hstepAtI i ev hev).2.2.restored j iid hinp hroll,
          fun i iid raw hev => (hstepAtI i _ hev).2.2.declared iid raw rfl⟩
      · intro k i j tr fid threads iidF iid' hFk hj hfr hth
        obtain ⟨_, _, htr⟩ := hrunSpec k tr hFk
        have hi : i < (prefOf k).length := by
          have := (List.getElem?_eq_some_iff.mp hth).1; rw [htr, List.length_map] at this; exact this
        have heq : (⟨((prefOf k)[i]'hi).call, ((prefOf k)[i]'hi).ret⟩ : EventM6) =
            ⟨.thaw fid threads, iid'⟩ := by
          rw [htr, List.getElem?_map, List.getElem?_eq_getElem hi] at hth
          exact Option.some.inj hth
        exact (hSiteAll k tr hFk i hi).2.2.2.2.1.thawInherits j fid threads iidF iid' heq hj hfr
      · intro k i trK ev bytes secsL secsW tcL tcW threads iid' t trJ iidJ pathJ
          hFk hev hlb hsrc hFt hwb
        obtain ⟨_, _, htr⟩ := hrunSpec k trK hFk
        have hi : i < (prefOf k).length := by
          have := (List.getElem?_eq_some_iff.mp hev).1; rw [htr, List.length_map] at this; exact this
        have heq : (⟨((prefOf k)[i]'hi).call, ((prefOf k)[i]'hi).ret⟩ : EventM6) = ev := by
          rw [htr, List.getElem?_map, List.getElem?_eq_getElem hi] at hev
          exact Option.some.inj hev
        exact (hSiteAll k trK hFk i hi).2.2.2.2.1.loadInherits bytes secsL secsW tcL tcW threads iid'
          t trJ iidJ pathJ (heq ▸ hlb) hsrc hFt hwb
    · -- `DagTraceSimAt F W ms ren (kAtOf kPost) k tr`
      intro k tr hFk
      obtain ⟨σ, hconc, htr⟩ := hrunSpec k tr hFk
      have hlenEq : tr.length = (prefOf k).length := by rw [htr, List.length_map]
      refine ⟨fun _ => rfl, htr ▸ execToConcurrentM6_no_alloc_after_use hconc, ?_⟩
      intro i iid hi
      have hModelAndSync : Model.KM.Inv (kAtOf kPost k i iid) ∧
          QuotEqNameM6 (kAtOf kPost k i iid) ∧
          Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) (kAtOf kPost k i iid) ∧
          AcceptedSyncM6 (kAtOf kPost k i iid) (acceptedDagState F W ms ren k i iid) := by
        cases i with
        | zero =>
          refine ⟨Model.KM.inv_init false, QuotEqNameM6.init false,
            Model.ArtifactsCertified.of_init _ false, ?_⟩
          rw [acceptedDagState]; exact acceptedSyncM6_init
        | succ i' =>
          have hS := hSiteAll k tr hFk i' (by omega)
          obtain ⟨hI, hQ, hC⟩ := hS.1.allModelInv iid
          exact ⟨hI, hQ, hC, hS.2.2.1 iid⟩
      refine ⟨hModelAndSync.1, hModelAndSync.2.1, hModelAndSync.2.2.1, hModelAndSync.2.2.2, ?_, ?_⟩
      · intro ev hev
        have hi' : i < (prefOf k).length := by
          have := (List.getElem?_eq_some_iff.mp hev).1; omega
        have heq : ev = ⟨((prefOf k)[i]'hi').call, ((prefOf k)[i]'hi').ret⟩ := by
          rw [htr, List.getElem?_map, List.getElem?_eq_getElem hi'] at hev
          exact (Option.some.inj hev).symm
        rw [heq]
        exact (hSiteAll k tr hFk i hi').2.2.2.1 iid
      · intro i₀ hle hnr
        clear hModelAndSync
        induction i, hle using Nat.le_induction with
        | base => exact ⟨le_rfl, rfl⟩
        | succ t hlt ih =>
          have htLen : t < (prefOf k).length := by omega
          obtain ⟨hscale, htakeEq⟩ := ih (by omega)
            (fun kk ev hk1 hk2 => hnr kk ev hk1 (by omega))
          have hevT : tr[t]? = some ⟨((prefOf k)[t]'htLen).call, ((prefOf k)[t]'htLen).ret⟩ := by
            rw [htr, List.getElem?_map, List.getElem?_eq_getElem htLen]; rfl
          have hcond : (⟨((prefOf k)[t]'htLen).call, ((prefOf k)[t]'htLen).ret⟩ : EventM6).input? ≠ some iid ∨
              ¬ IsRollbackAtM6 tr t := by
            by_cases hinp : (⟨((prefOf k)[t]'htLen).call, ((prefOf k)[t]'htLen).ret⟩ : EventM6).input? = some iid
            · exact .inr (hnr t _ hlt (Nat.lt_succ_self t) hevT hinp)
            · exact .inl hinp
          obtain ⟨hstepSc, hstepTake⟩ := (hSiteAll k tr hFk t htLen).2.2.2.2.2.2.2.1 iid hcond
          refine ⟨hscale.trans hstepSc, ?_⟩
          have hTakeComp := congrArg (List.take (settledCount (acceptedDagState F W ms ren k i₀ iid).decls)) hstepTake
          simp only [List.take_take, Nat.min_eq_left hscale] at hTakeComp
          exact htakeEq.trans hTakeComp
  · exact .inl ((hasBlake3CollisionM6_iff_not_noHashCollision F).mpr hnc)

/-! ### 6. M6d per-part consistency & top-level `kernel_sound_dag` -/

private theorem canonicalQuotTypeAt_fam_mem {qk : Model.QuotKind} {fam mkName eqName : Model.Name}
    {ps : List Model.Name} (hne : qk ≠ .type) (hlen : ps.length = Model.quotArity qk) :
    fam ∈ (Model.canonicalQuotTypeAt qk fam mkName eqName ps).mentions := by
  cases qk with
  | type => exact absurd rfl hne
  | ctor =>
    match ps, hlen with
    | [u], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | lift =>
    match ps, hlen with
    | [u, v], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | ind =>
    match ps, hlen with
    | [u], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]

private theorem decl_is_quot_type_of_row {before : List Model.Entry} {d : Model.Decl}
    {rs : List Model.Row} {r : Model.Row} {fam eqName : Model.Name}
    (hrows : Model.RowsOf before d rs) (hr : r ∈ rs)
    (hk : r.kind = .quotient .type fam eqName) :
    ∃ s, d = .quotient s .type := by
  cases d with
  | quotient s qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
    simp only [Model.Kind.quotient.injEq] at hk
    exact ⟨s, by rw [hk.1]⟩
  | «inductive» np types =>
    dsimp only [Model.RowsOf] at hrows
    exact absurd hk (Model.BlockRows.not_quotient hrows r hr .type fam eqName)
  | «axiom» s u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | definition s v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | «theorem» s v =>
    obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | «opaque» s v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    cases hk

private theorem decl_is_ind_type_of_former {es : List Model.Entry}
    (h : Model.Inv ⟨es, List.nil, false⟩)
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {k : Nat} (hk_lt : k < es.length) {r : Model.Row}
    (hrE : r ∈ (es[k]).rows) (hrL : r ∈ Model.logical es)
    {np ni nst : Nat} {ctors all : List Model.Name} {rec refl : Bool} {res idx : Model.ULevel}
    (hkind : r.kind = .former np ni ctors rec refl nst all res idx) :
    ∃ ps types t, (es[k]).decl = .inductive ps types ∧ t ∈ types ∧ t.sig.name = r.name := by
  have hrows := h.rows k _ (List.getElem?_eq_getElem hk_lt)
  have hsafe_r : r.unsafeFlag = false ∧ r.partialFlag = false := by
    have hf := (List.mem_filter.mp hrL).2
    revert hf; cases r.unsafeFlag <;> cases r.partialFlag <;> simp
  have hsafe_e : Decl.safe (es[k]).decl = true :=
    Leap.Statement.entry_safe_of_safe_row hrows hrE hsafe_r
  have hmem_d : (es[k]).decl ∈ es.map (·.decl) := List.mem_map_of_mem (List.getElem_mem hk_lt)
  have hkindOK := hR.kinds _ hmem_d hsafe_e
  generalize hd : (es[k]).decl = d at hrows hsafe_e hkindOK
  cases d with
  | «inductive» ps types =>
    dsimp only [Model.RowsOf] at hrows
    have hnonrec : ∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T := by
      intro _ _ _ _ _ _ _ heq; rw [hkind] at heq; cases heq
    obtain ⟨t, ht, hname⟩ := Model.BlockRows.nonRec_primary hrows r hrE hnonrec
    rcases hname with hname | ⟨c, hc, hname⟩
    · exact ⟨ps, types, t, rfl, ht, hname.symm⟩
    · exfalso
      obtain ⟨ι, η, hs, _, _, htypes, _⟩ := hkindOK
      obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨_, _, _, hclen, hctors⟩ := htypes ⟨ti, hti⟩
      obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
      have hcoord := (hctors ⟨ci, hci⟩).1
      change P.ρ.coord (types[ti].ctors[ci]).sig.name = some (.ctor η _ _) at hcoord
      rw [← hname] at hcoord
      obtain ⟨_, _, _, hctor⟩ := P.denotes.ctorKind r (hP ▸ hrL) η _ _ hcoord
      rw [hkind] at hctor; cases hctor
  | «axiom» s u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | definition s v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | «theorem» s v =>
    obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | «opaque» s v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | quotient s qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hrE
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrE
    cases hkind

private theorem owner_mem_of_nonInd_ref_m6 {es : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    (hdep : DepClosedM6 (es.map (·.decl)) ds')
    (hsubm : ∀ d ∈ ds', d ∈ es.map (·.decl))
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {j k : Nat} (hj : j < es.length) (hk : k < es.length)
    (hds₀ : (es[j]).decl ∈ ds') (hsafe₀ : Decl.safe (es[j]).decl = true)
    (hnotInd : ∀ np types, (es[j]).decl ≠ .inductive np types)
    {x row : Model.Row} (hxE : x ∈ (es[j]).rows) (hrowE : row ∈ (es[k]).rows)
    (hrowL : row ∈ Model.logical es) (hn : row.name ∈ x.refs) :
    (es[k]).decl ∈ ds' := by
  have hrows := h.rows j _ (List.getElem?_eq_getElem hj)
  have hment : row.name ∈ (es[j]).decl.mentions → (es[k]).decl ∈ ds' :=
    fun hm => Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds₀ hsafe₀ hk hrowE hm
  have hkind_eq : ∀ qk fam eqName, x.kind = .quotient qk fam eqName → IsEqName eqName :=
    fun qk fam eqName hqk => hquotEq _ (List.getElem_mem hj) x hxE qk fam eqName hqk
  generalize hd : (es[j]).decl = d at hrows hsafe₀ hnotInd hds₀ hment
  simp only [Model.Row.refs, List.mem_append] at hn
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      exact hment (by simpa [Model.Decl.mentions, Model.Kind.refs] using hn)
    · simp [Decl.safe] at hsafe₀
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      exact hment (by simpa [Model.Decl.mentions, Model.Kind.refs] using hn)
    · simp [Decl.safe] at hsafe₀
    · simp [Decl.safe] at hsafe₀
  | «theorem» sig v =>
    obtain ⟨_, _, _, hrs⟩ := hrows
    rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
    simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
    exact hment (by simp [Model.Decl.mentions, hn])
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
      exact hment (by simp [Model.Decl.mentions, hn])
    · simp [Decl.safe] at hsafe₀
  | quotient sig qk =>
    obtain ⟨fam, mkName, eqName, hlen, _, _, _, hcanEq, _, htypeFam, hnonType, _, hsigTy, hrs⟩ := hrows
    rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
    rcases hn with hty | href
    · exact hment (by simpa [Model.Decl.mentions] using hty)
    · simp only [Model.Kind.refs, List.mem_cons, List.not_mem_nil, or_false] at href
      rcases href with hfam | heqName
      · by_cases hqt : qk = .type
        · have hfameq : fam = sig.name := htypeFam hqt
          have heqkj : k = j := Leap.Statement.entry_eq_of_shared_name h hk hj
            (List.mem_map_of_mem hrowE)
            (List.mem_map.mpr ⟨_, by rw [hrs]; exact List.mem_singleton_self _, by simp [hfam, hfameq]⟩)
          subst heqkj; rw [hd]; exact hds₀
        · have hfamMem : fam ∈ sig.type.mentions := by
            rw [hsigTy]; exact canonicalQuotTypeAt_fam_mem hqt hlen
          exact hment (by simpa [Model.Decl.mentions, hfam] using hfamMem)
      · have hexQT : ∃ s, Model.Decl.quotient s .type ∈ ds' := by
          by_cases hqt : qk = .type
          · subst hqt; exact ⟨sig, hds₀⟩
          · obtain ⟨⟨rQ, hrQ, hrQn, hrQk⟩, _⟩ := hnonType hqt
            obtain ⟨hrQa, _⟩ := List.mem_filter.mp hrQ
            obtain ⟨EQ, hEQ, hrQE⟩ := List.mem_flatMap.mp hrQa
            obtain ⟨kQ, hkQ, rfl⟩ := List.getElem_of_mem hEQ
            have hkQ' : kQ < j ∧ kQ < es.length := by simp only [List.length_take] at hkQ; omega
            rw [List.getElem_take] at hrQE
            have hfamMem : fam ∈ sig.type.mentions := by
              rw [hsigTy]; exact canonicalQuotTypeAt_fam_mem hqt hlen
            have hdsQ : (es[kQ]).decl ∈ ds' :=
              Leap.Statement.owner_mem_of_mention h hdep.1 hsubm (hd ▸ hds₀) (hd ▸ hsafe₀) hkQ'.2 hrQE
                (by rw [hd, hrQn]; simpa [Model.Decl.mentions] using hfamMem)
            obtain ⟨sQ, hsQ⟩ := decl_is_quot_type_of_row (h.rows kQ _ (List.getElem?_eq_getElem hkQ'.2)) hrQE hrQk
            exact ⟨sQ, hsQ ▸ hdsQ⟩
        obtain ⟨rEq, rRefl, hrEqL, _, hrEqName, _, ⟨rec_, refl_, res_, idx_, hrEqKind⟩, _, _, _, _⟩ := hcanEq
        have hrEqAll : rEq ∈ Model.allRows es := by
          obtain ⟨ha, _⟩ := List.mem_filter.mp hrEqL
          obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp ha
          exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
        have hrowAll : row ∈ Model.allRows es :=
          List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, hrowE⟩
        have hrowEq : rEq = row :=
          List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrEqAll hrowAll
            (hrEqName.trans heqName.symm)
        subst hrowEq
        obtain ⟨ps, types, t, hind_k, ht_mem, ht_name⟩ :=
          decl_is_ind_type_of_former h hP hR hk hrowE hrowL hrEqKind
        have hisEq : IsEqName t.sig.name := by
          rw [ht_name, hrEqName]
          exact hkind_eq qk fam eqName rfl
        exact hdep.2 hexQT (es[k]).decl (List.mem_map_of_mem (List.getElem_mem hk))
          ⟨ps, types, t, hind_k, ht_mem, hisEq⟩
  | «inductive» np types => exact absurd rfl (hnotInd np types)
  | mutualDefs defs sf => simp [Decl.safe] at hsafe₀

private theorem coneStep_closed_in_safe_m6 {es esSafe : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    (hdep : DepClosedM6 (es.map (·.decl)) ds') (hsub : ds'.Sublist (es.map (·.decl)))
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    (idx : Fin esSafe.length → Fin es.length) (hmono : StrictMono idx)
    (heq : ∀ r : Fin esSafe.length, esSafe[r] = es[idx r])
    (hmap : esSafe.map (·.decl) = ds'.filter Decl.safe)
    (r : Fin esSafe.length)
    (hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
      let e₀ := esSafe[r₀]
      ∀ row ∈ Model.cone e₀.spelled (es.take (idx r₀).val) e₀.decl e₀.rows,
        row ∈ Model.logical (esSafe.take r₀.val))
    {cur : List Model.Name}
    (hcur : ∀ row ∈ Model.logical (es.take (idx r).val),
      row.name ∈ cur → row ∈ Model.logical (esSafe.take r.val)) :
    ∀ row ∈ Model.logical (es.take (idx r).val),
      row.name ∈ Model.coneStep (es.take (idx r).val) (Model.logical (es.take (idx r).val)) cur →
      row ∈ Model.logical (esSafe.take r.val) := by
  intro row hrow hstep
  have hsubm : ∀ d ∈ ds', d ∈ es.map (·.decl) := fun d hd => hsub.subset hd
  obtain ⟨hra, hrs⟩ := List.mem_filter.mp hrow
  obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
  have hk' : k < (idx r).val ∧ k < es.length := by simp only [List.length_take] at hk; omega
  rw [List.getElem_take] at hrowE
  have hrsafe : row.unsafeFlag = false ∧ row.partialFlag = false := by
    revert hrs; cases row.unsafeFlag <;> cases row.partialFlag <;> simp
  have hrowL : row ∈ Model.logical es :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem hk'.2, hrowE⟩, hrs⟩
  have finish : (es[k]).decl ∈ ds' → row ∈ Model.logical (esSafe.take r.val) :=
    Leap.Statement.mem_logical_safe_of_owner h idx hmono heq hmap hk'.2 hk'.1 hrowE hrsafe
  simp only [Model.coneStep, List.mem_append, List.mem_flatMap] at hstep
  rcases hstep with hc | ⟨x, hx, hxn⟩
  · exact hcur row hrow hc
  split at hxn
  swap
  · cases hxn
  rename_i hxc
  have hxS := hcur x hx (List.contains_iff_mem.mp hxc)
  obtain ⟨hxa, _⟩ := List.mem_filter.mp hxS
  obtain ⟨E₀, hE₀, hxE₀⟩ := List.mem_flatMap.mp hxa
  obtain ⟨r₀, hr₀, rfl⟩ := List.getElem_of_mem hE₀
  have hr₀' : r₀ < r.val ∧ r₀ < esSafe.length := by simp only [List.length_take] at hr₀; omega
  rw [List.getElem_take] at hxE₀
  let R₀ : Fin esSafe.length := ⟨r₀, hr₀'.2⟩
  have hR₀ : R₀ < r := hr₀'.1
  have he₀ : esSafe[r₀] = es[(idx R₀).val] := heq R₀
  have hi₀ : (idx R₀).val < es.length := (idx R₀).isLt
  have hxE : x ∈ (es[(idx R₀).val]).rows := he₀ ▸ hxE₀
  have hdecl₀ : (es[(idx R₀).val]).decl ∈ ds'.filter Decl.safe := by
    rw [← hmap, ← he₀]; exact List.mem_map_of_mem (List.getElem_mem _)
  have hds₀ := (List.mem_filter.mp hdecl₀).1
  have hsafe₀ := (List.mem_filter.mp hdecl₀).2
  have hown_of_shared : row.name ∈ (es[(idx R₀).val]).rows.map (·.name) → (es[k]).decl ∈ ds' := by
    intro hsh
    have := Leap.Statement.entry_eq_of_shared_name h hk'.2 hi₀ (List.mem_map_of_mem hrowE) hsh
    subst this; exact hds₀
  rcases List.mem_append.mp hxn with hn | hn
  · by_cases hind : ∃ np types, (es[(idx R₀).val]).decl = .inductive np types
    · obtain ⟨np, types, hd⟩ := hind
      rcases Leap.Statement.blockRows_refs_closed (b := ⟨np, types⟩) h (List.getElem?_eq_getElem hi₀) hd hsafe₀
          x hxE row.name hn with h1 | h2 | h3 | ⟨row', hrow', hrn'⟩
      · exact finish (hown_of_shared h1)
      · exact finish (Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds₀ hsafe₀ hk'.2 hrowE h2)
      · exact finish (Leap.Statement.owner_mem_of_spelled h hdep.1 hk'.2 hrowE
          (h.spelled _ _ (List.getElem?_eq_getElem hi₀) h3))
      · have hcone := hprev R₀ hR₀ row' (by rw [heq R₀]; exact Leap.Statement.cone_nil_subset row' hrow')
        have hrow'a : row' ∈ Model.allRows es := by
          have := (Model.cone_sublist _ _ _ _).subset hrow'
          obtain ⟨hh, -⟩ := List.mem_filter.mp this
          obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
          exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
        have hrowa : row ∈ Model.allRows es := List.mem_flatMap.mpr ⟨_, List.getElem_mem hk'.2, hrowE⟩
        have := List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrow'a hrowa hrn'
        subst this
        obtain ⟨hh, hsafe'⟩ := List.mem_filter.mp hcone
        obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
        exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨E', List.take_subset_take_left _ (by omega) hE', hx'⟩, hsafe'⟩
    · have hnot : ∀ np types, (es[(idx R₀).val]).decl ≠ .inductive np types :=
        fun np types hd => hind ⟨np, types, hd⟩
      exact finish (owner_mem_of_nonInd_ref_m6 h hquotEq hdep hsubm hP hR hi₀ hk'.2 hds₀ hsafe₀ hnot hxE hrowE hrowL hn)
  · simp only [Model.indBlockSiblings, List.mem_flatMap] at hn
    obtain ⟨E', hE', hnE'⟩ := hn
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hE'
    have hp' : p < es.length := by simp only [List.length_take] at hp; omega
    rw [List.getElem_take] at hnE'
    split at hnE'
    · split at hnE'
      · rename_i hany
        obtain ⟨y, hy, hyn⟩ := List.any_eq_true.mp hany
        have hpx : p = (idx R₀).val := Leap.Statement.entry_eq_of_shared_name h hp' hi₀
          (List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp hyn⟩) (List.mem_map_of_mem hxE)
        subst hpx
        exact finish (hown_of_shared hnE')
      · cases hnE'
    · cases hnE'

private theorem depClosedSublist_of_depClosed_m6 {es : List Model.Entry}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {ds' : List Model.Decl} (hsub : ds'.Sublist (es.map (·.decl)))
    (hdep : DepClosedM6 (es.map (·.decl)) ds') :
    ∃ (esSafe : List Model.Entry),
      Nonempty (Model.DepClosedSublist es esSafe) ∧
      esSafe.map (·.decl) = ds'.filter Decl.safe ∧
      ((∀ e ∈ es, e.checked = true) → ∀ e' ∈ esSafe, e'.checked = true) := by
  have hsub0 := hsub
  obtain ⟨es', hsub', rfl⟩ := List.sublist_map_iff.mp hsub
  have hsubm : ∀ d ∈ es'.map (·.decl), d ∈ es.map (·.decl) := fun d hd => hsub0.subset hd
  let esSafe := es'.filter (fun e => Decl.safe e.decl)
  have hsubS : esSafe.Sublist es := (List.filter_sublist).trans hsub'
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsubS
  have heq : ∀ r : Fin esSafe.length, esSafe[r] = es[f r] := fun r => by simpa using hf r
  have hmap : esSafe.map (·.decl) = (es'.map (·.decl)).filter Decl.safe := by
    simp [esSafe, List.filter_map, Function.comp_def]
  have hmono : StrictMono f := f.strictMono
  have main : ∀ n (hn : n < esSafe.length), ∀ row ∈ Model.cone (esSafe[n]).spelled
      (es.take (f ⟨n, hn⟩).val) (esSafe[n]).decl (esSafe[n]).rows,
      row ∈ Model.logical (esSafe.take n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      let r : Fin esSafe.length := ⟨n, hn⟩
      let e := esSafe[n]
      let before := es.take (f r).val
      have hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
          let e₀ := esSafe[r₀]
          ∀ row ∈ Model.cone e₀.spelled (es.take (f r₀).val) e₀.decl e₀.rows,
            row ∈ Model.logical (esSafe.take r₀.val) :=
        fun r₀ hr₀ => ih r₀.val hr₀ r₀.isLt
      have iter : ∀ m (cur : List Model.Name), (∀ row ∈ Model.logical before, row.name ∈ cur →
          row ∈ Model.logical (esSafe.take n)) → ∀ row ∈ Model.logical before,
          row.name ∈ Model.coneIter before (Model.logical before) m cur → row ∈ Model.logical (esSafe.take n) := by
        intro m
        induction m with
        | zero => intro cur hcur; exact hcur
        | succ m ihm =>
          intro cur hcur
          exact ihm _ (coneStep_closed_in_safe_m6 h hquotEq hdep hsub0 hP hR f hmono heq hmap r hprev hcur)
      have he : e = es[(f r).val] := heq r
      have hfi : (f r).val < es.length := (f r).isLt
      have hdeclE : e.decl ∈ (es'.map (·.decl)).filter Decl.safe := by
        rw [← hmap]; exact List.mem_map_of_mem (List.getElem_mem hn)
      have hds : e.decl ∈ es'.map (·.decl) := (List.mem_filter.mp hdeclE).1
      have hsafeE : Decl.safe e.decl = true := (List.mem_filter.mp hdeclE).2
      have ownerOK : ∀ row ∈ Model.logical before,
          (∀ k (hk : k < es.length), row ∈ (es[k]).rows → k < (f r).val → (es[k]).decl ∈ es'.map (·.decl)) →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hown
        obtain ⟨hra, hrs⟩ := List.mem_filter.mp hrow
        obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
        have hk' : k < (f r).val ∧ k < es.length := by simp only [before, List.length_take] at hk; omega
        rw [List.getElem_take] at hrowE
        have hrsafe : row.unsafeFlag = false ∧ row.partialFlag = false := by
          revert hrs; cases row.unsafeFlag <;> cases row.partialFlag <;> simp
        exact Leap.Statement.mem_logical_safe_of_owner h f hmono heq hmap hk'.2 hk'.1 hrowE hrsafe
          (hown k hk'.2 hrowE hk'.1)
      have seed0 : ∀ row ∈ Model.logical before, row.name ∈ e.decl.mentions ++ e.spelled →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hn'
        refine ownerOK row hrow fun k hk hrowE _ => ?_
        rcases List.mem_append.mp hn' with h1 | h2
        · exact Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds hsafeE hk hrowE h1
        · exact Leap.Statement.owner_mem_of_spelled h hdep.1 hk hrowE
            (h.spelled _ _ (List.getElem?_eq_getElem hfi) (by rw [← he]; exact h2))
      have hcone0 : ∀ row' ∈ Model.cone e.spelled before e.decl List.nil,
          row' ∈ Model.logical (esSafe.take n) := by
        intro row' h'
        obtain ⟨hL, hC⟩ := Model.mem_cone_iff.mp h'
        rw [← Model.coneIter_eq] at hC
        exact iter _ _ (fun row hrow hn' => seed0 row hrow (by simpa using hn')) row' hL hC
      have seed : ∀ row ∈ Model.logical before,
          row.name ∈ e.decl.mentions ++ e.spelled ++ e.rows.flatMap Model.Row.refs →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hn'
        rcases List.mem_append.mp hn' with h1 | h2
        · exact seed0 row hrow h1
        obtain ⟨x, hx, hxn⟩ := List.mem_flatMap.mp h2
        have hxE : x ∈ (es[(f r).val]).rows := he ▸ hx
        have hdE : Decl.safe (es[(f r).val]).decl = true := he ▸ hsafeE
        by_cases hind : ∃ np types, (es[(f r).val]).decl = .inductive np types
        · obtain ⟨np, types, hd⟩ := hind
          rcases Leap.Statement.blockRows_refs_closed (b := ⟨np, types⟩) h (List.getElem?_eq_getElem hfi) hd hdE
              x hxE row.name hxn with h1 | h2 | h3 | ⟨row', hrow', hrn'⟩
          · exfalso
            obtain ⟨hra, -⟩ := List.mem_filter.mp hrow
            obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
            have hk' : k < (f r).val ∧ k < es.length := by simp only [before, List.length_take] at hk; omega
            rw [List.getElem_take] at hrowE
            have := Leap.Statement.entry_eq_of_shared_name h hk'.2 hfi (List.mem_map_of_mem hrowE) h1
            omega
          · exact seed0 row hrow (List.mem_append_left _ (by rw [he]; exact h2))
          · exact seed0 row hrow (List.mem_append_right _ (by rw [he]; exact h3))
          · have h0 := hcone0 row' (by rw [he]; exact hrow')
            have hrow'a : row' ∈ Model.allRows es := by
              have := (Model.cone_sublist _ _ _ _).subset hrow'
              obtain ⟨hh, -⟩ := List.mem_filter.mp this
              obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
              exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
            have hrowa : row ∈ Model.allRows es := by
              obtain ⟨hh, -⟩ := List.mem_filter.mp hrow
              obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
              exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
            have := List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrow'a hrowa hrn'
            subst this
            exact h0
        · have hnot : ∀ np types, (es[(f r).val]).decl ≠ .inductive np types :=
            fun np types hd => hind ⟨np, types, hd⟩
          have hrowL : row ∈ Model.logical es := by
            obtain ⟨hh, hrs⟩ := List.mem_filter.mp hrow
            obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
            exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩, hrs⟩
          refine ownerOK row hrow fun k hk hrowE _ => ?_
          exact owner_mem_of_nonInd_ref_m6 h hquotEq hdep hsubm hP hR hfi hk (he ▸ hds) hdE hnot hxE hrowE hrowL hxn
      intro row hrow
      obtain ⟨hL, hC⟩ := Model.mem_cone_iff.mp hrow
      rw [← Model.coneIter_eq] at hC
      exact iter _ _ seed row hL hC
  refine ⟨esSafe, ⟨⟨f, hmono, heq, fun r => main r.val r.isLt⟩⟩, hmap,
    fun hck e he => hck e (hsubS.subset he)⟩

/-- Clause 4 lifted to `DepClosedM6` for any prefix `k.toK.entries.take n` within
`Model.checkedPrefix k.toK.entries`: any `DepClosedM6` sublist `ds'` with `StandardAxioms ds'`
admits a consistent well-formed `Metalean.Env` realizing `ds'`. -/
theorem m6_depClosed_consistent_take {k : Model.KM} (hinv : Model.KM.Inv k)
    (hquotEq : QuotEqNameM6 k) {n : Nat}
    (hn : n ≤ (Model.checkedPrefix k.toK.entries).length)
    {ds' : List Model.Decl}
    (hsub : ds'.Sublist ((k.toK.entries.take n).map (·.decl)))
    (hdep : DepClosedM6 ((k.toK.entries.take n).map (·.decl)) ds')
    (hstd : StandardAxioms ds') :
    ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
      Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  let es := k.toK.entries.take n
  have hinv_full : Model.Inv ⟨k.toK.entries, List.nil, false⟩ :=
    ⟨hinv.base.rows, hinv.base.checks, hinv.base.spelled, hinv.base.refsInCone,
      ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  have h : Model.Inv ⟨es, List.nil, false⟩ := Leap.Statement.inv_take hinv_full n
  have hes_sub_cp : ∀ e ∈ es, e ∈ Model.checkedPrefix k.toK.entries := by
    intro e he
    have hpre : es = (Model.checkedPrefix k.toK.entries).take n := by
      have hcp := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (·.checked) (l := k.toK.entries))
      change Model.checkedPrefix k.toK.entries =
        k.toK.entries.take (Model.checkedPrefix k.toK.entries).length at hcp
      rw [hcp, List.take_take, Nat.min_eq_left hn]
    rw [hpre] at he
    exact List.mem_of_mem_take he
  have hck : ∀ e ∈ es, e.checked = true :=
    fun e he => Leap.Statement.pred_of_mem_takeWhile (hes_sub_cp e he)
  have hquotEs : QuotEqName es :=
    fun e he => hquotEq.toQuotEqName e (hes_sub_cp e he)
  have hsubAll : Model.DepClosedSublist es es :=
    { idx := id
      strictMono := strictMono_id
      entryEq := fun _ => rfl
      coneIn := fun _ _ hr => (Model.cone_sublist _ _ _ _).subset hr }
  obtain ⟨P_all, hP_all, hR_all⟩ := Leap.Statement.realizes_fold_depClosedSublist h hsubAll hck
  obtain ⟨esSafe, ⟨hsub'⟩, hmap, hck'⟩ := depClosedSublist_of_depClosed_m6 h hquotEs hP_all hR_all hsub hdep
  obtain ⟨P, hP, hR⟩ := Leap.Statement.realizes_fold_depClosedSublist h hsub' (hck' hck)
  have hinv' := Model.inv_of_depClosedSublist h hsub'
  refine ⟨P.ζ, P.E, Roles.ofModel P.ρ, P.wf, ?_, ?_⟩
  · rw [hmap] at hR
    refine Realizes.of_filter_safe hR fun d hd hflag s hs => ?_
    cases hc : P.ρ.coord s.name with
    | none => exact hc
    | some rc =>
      have hmem := (P.denotes.dom s.name).mp ⟨rc, hc⟩
      rw [hP] at hmem
      obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hmem
      obtain ⟨hra, hrs⟩ := List.mem_filter.mp hr
      obtain ⟨E, hE, hrE⟩ := List.mem_flatMap.mp hra
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
      have hrE' : r ∈ (es[(hsub'.idx ⟨j, hj⟩).val]).rows := by
        have h0 : esSafe[j] = es[(hsub'.idx ⟨j, hj⟩).val] := hsub'.entryEq ⟨j, hj⟩
        rw [← h0]; exact hrE
      have hr' : r ∈ Model.logical es :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hrE'⟩, hrs⟩
      exact absurd hrn (Leap.Statement.flagged_disjoint_logical h (hsub.subset hd) hflag s hs r hr')
  · have hcp : Model.checkedPrefix esSafe = esSafe := by
      unfold Model.checkedPrefix
      exact Leap.Statement.takeWhile_eq_self_of_all fun e he => hck' hck e he
    have hstd' : Model.StandardAxioms P := by
      refine Leap.Statement.standardAxioms_to_pred hinv' hP fun s hs => hstd s ?_
      rw [hmap] at hs
      exact (List.mem_filter.mp hs).1
    exact Model.K_consistent hinv' P (by rw [hcp]; exact hP) hstd'

/-- Clause 4 lifted to `DepClosedM6` for the full `Model.checkedPrefix k.toK.entries`. -/
theorem m6_depClosed_consistent {k : Model.KM} (hinv : Model.KM.Inv k)
    (hquotEq : QuotEqNameM6 k)
    {ds' : List Model.Decl}
    (hsub : ds'.Sublist ((Model.checkedPrefix k.toK.entries).map (·.decl)))
    (hdep : DepClosedM6 ((Model.checkedPrefix k.toK.entries).map (·.decl)) ds')
    (hstd : StandardAxioms ds') :
    ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
      Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  have htake : Model.checkedPrefix k.toK.entries =
      k.toK.entries.take (Model.checkedPrefix k.toK.entries).length := by
    have hcp := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (·.checked) (l := k.toK.entries))
    exact hcp
  rw [htake] at hsub hdep
  exact m6_depClosed_consistent_take hinv hquotEq (Nat.le_refl _) hsub hdep hstd

/-! ### Canonical `Pred` chain as a function of the settled entries prefix -/

private noncomputable def canonChain : (n : Nat) → (es : List Model.Entry) →
    es.length = n → Model.Inv ⟨es, List.nil, false⟩ → (∀ e ∈ es, e.checked = true) →
    { ch : List Model.Pred // Leap.Statement.ChainOK es ch ∧ ch.length = n + 1 }
  | 0, [], _, _, _ =>
      ⟨[Model.Pred.seed], Leap.Statement.predChain_init.chainOK, rfl⟩
  | 0, _ :: _, hlen, _, _ => absurd hlen (by simp)
  | n + 1, es, hlen, hinv, hck =>
      let init := es.take n
      have hinit_len : init.length = n := by simp [init, hlen]
      have hinit_inv : Model.Inv ⟨init, List.nil, false⟩ := Leap.Statement.inv_take hinv n
      have hinit_ck : ∀ e ∈ init, e.checked = true := fun e he => hck e (List.mem_of_mem_take he)
      let prev := canonChain n init hinit_len hinit_inv hinit_ck
      have hprev_es : Leap.Statement.ChainOK es prev.1 := prev.2.1.congr fun r hr => by
        have hrle : r ≤ n := by have := prev.2.2; omega
        simp [init, List.take_take, Nat.min_eq_left hrle]
      have hnlt : n < es.length := by omega
      have hex : ∃ P', Leap.Statement.ChainOK es (prev.1 ++ [P']) :=
        hprev_es.extend prev.2.2 hnlt hinv
          (hinv.checks n _ (List.getElem?_eq_getElem hnlt) (hck _ (List.getElem_mem hnlt)))
      ⟨prev.1 ++ [Classical.choose hex], Classical.choose_spec hex, by simp [prev.2.2]⟩

private theorem canonChain_congr {n₁ n₂ : Nat} {es₁ es₂ : List Model.Entry}
    (hn : n₁ = n₂) (hes : es₁ = es₂)
    (hl₁ : es₁.length = n₁) (hl₂ : es₂.length = n₂)
    (hi₁ : Model.Inv ⟨es₁, List.nil, false⟩) (hi₂ : Model.Inv ⟨es₂, List.nil, false⟩)
    (hc₁ : ∀ e ∈ es₁, e.checked = true) (hc₂ : ∀ e ∈ es₂, e.checked = true) :
    (canonChain n₁ es₁ hl₁ hi₁ hc₁).1 = (canonChain n₂ es₂ hl₂ hi₂ hc₂).1 := by
  subst hn; subst hes; rfl

private theorem canonChain_take :
    ∀ {n : Nat} {es : List Model.Entry} (hlen : es.length = n)
      (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true)
      {m : Nat} (hm : m ≤ n),
      (canonChain n es hlen hinv hck).1.take (m + 1) =
        (canonChain m (es.take m) (by simp [hlen, hm]) (Leap.Statement.inv_take hinv m)
          (fun e he => hck e (List.mem_of_mem_take he))).1 := by
  intro n
  induction n with
  | zero =>
    intro es hlen hinv hck m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    cases es with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro es hlen hinv hck m hm
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      change ((canonChain n (es.take n) _ _ _).1 ++ [_]).take (m + 1) = _
      have hlenPrev : (canonChain n (es.take n) (by simp [hlen]) (Leap.Statement.inv_take hinv n)
          (fun e he => hck e (List.mem_of_mem_take he))).1.length = n + 1 :=
        (canonChain n _ _ _ _).2.2
      rw [List.take_append_of_le_length (by omega)]
      have hih := ih (es := es.take n) (by simp [hlen]) (Leap.Statement.inv_take hinv n)
        (fun e he => hck e (List.mem_of_mem_take he)) hmn
      have htk : (es.take n).take m = es.take m := by rw [List.take_take, Nat.min_eq_left hmn]
      exact hih.trans (canonChain_congr rfl htk _ _ _ _ _ _)
    · have htake_self : es.take (n + 1) = es := List.take_of_length_le (by omega)
      have hch_len := (canonChain (n + 1) es hlen hinv hck).2.2
      rw [List.take_of_length_le (by omega)]
      exact canonChain_congr rfl htake_self.symm _ _ _ _ _ _

private theorem chainOK_extends_le {es : List Model.Entry} {ch : List Model.Pred}
    (hc : Leap.Statement.ChainOK es ch) {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (hr₂ : r₂ < ch.length) :
    EnvExtends (ch[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).E
      (Roles.ofModel (ch[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).ρ)
      (ch[r₂]'hr₂).E (Roles.ofModel (ch[r₂]'hr₂).ρ) := by
  induction r₂, hle using Nat.le_induction with
  | base => exact EnvExtends.refl _ _
  | succ r₂ hle ih =>
    exact EnvExtends.trans (ih (Nat.lt_of_succ_lt hr₂)) (hc.extendsStep r₂ hr₂)

private noncomputable def canonPred (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) : Model.Pred :=
  (canonChain es.length es rfl hinv hck).1[es.length]'(by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)

private theorem canonPred_rows (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) :
    (canonPred es hinv hck).rows = Model.logical es := by
  have h := (canonChain es.length es rfl hinv hck).2.1.rowsAt es.length
    (by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)
  simpa [canonPred, List.take_length] using h

private theorem canonPred_provenance (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) :
    (canonPred es hinv hck).Provenance :=
  (canonChain es.length es rfl hinv hck).2.1.provenanceAt es.length
    (by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)

private theorem canonPred_realizes (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) :
    Realizes (canonPred es hinv hck).E (Roles.ofModel (canonPred es hinv hck).ρ)
      (es.map (·.decl)) := by
  have h := (canonChain es.length es rfl hinv hck).2.1.realizesAt es.length
    (by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)
  simpa [canonPred, List.take_length] using h

private theorem canonPred_extends_take {es : List Model.Entry}
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true)
    {m : Nat} (hm : m ≤ es.length) :
    EnvExtends
      (canonPred (es.take m) (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he))).E
      (Roles.ofModel (canonPred (es.take m) (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he))).ρ)
      (canonPred es hinv hck).E (Roles.ofModel (canonPred es hinv hck).ρ) := by
  let ch := (canonChain es.length es rfl hinv hck).1
  have hch_len : ch.length = es.length + 1 := (canonChain es.length es rfl hinv hck).2.2
  have hlt : es.length < ch.length := by omega
  have hmlt : m < ch.length := by omega
  have htake_ch := canonChain_take rfl hinv hck hm
  have hlen_tk : (es.take m).length = m := by simp [hm]
  have hpred_eq :
      canonPred (es.take m) (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he)) = ch[m]'hmlt := by
    have hchm : (canonChain (es.take m).length (es.take m) rfl (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he))).1 = ch.take (m + 1) := by
      exact (canonChain_congr hlen_tk rfl _ _ _ _ _ _).trans htake_ch.symm
    have hidx : (ch.take (m + 1))[m]'(by simp [hch_len]; omega) = ch[m]'hmlt :=
      List.getElem_take
    unfold canonPred
    have h1 :
        (canonChain (es.take m).length (es.take m) rfl (Leap.Statement.inv_take hinv m)
          (fun e he => hck e (List.mem_of_mem_take he))).1[(es.take m).length]'(by
            rw [(canonChain _ _ _ _ _).2.2]; omega) =
        (ch.take (m + 1))[m]'(by simp [hch_len]; omega) := by
      have hget : ∀ (l₁ l₂ : List Model.Pred) (a b : Nat) (ha : a < l₁.length) (hb : b < l₂.length),
          l₁ = l₂ → a = b → l₁[a]'ha = l₂[b]'hb := by
        intro _ _ _ _ _ _ rfl rfl; rfl
      exact hget _ _ _ _ _ _ hchm hlen_tk
    exact h1.trans hidx
  rw [hpred_eq]
  exact chainOK_extends_le (canonChain es.length es rfl hinv hck).2.1 hm hlt

private theorem canonPred_congr {es₁ es₂ : List Model.Entry} (heq : es₁ = es₂)
    (hinv₁ : Model.Inv ⟨es₁, List.nil, false⟩) (hck₁ : ∀ e ∈ es₁, e.checked = true)
    (hinv₂ : Model.Inv ⟨es₂, List.nil, false⟩) (hck₂ : ∀ e ∈ es₂, e.checked = true) :
    canonPred es₁ hinv₁ hck₁ = canonPred es₂ hinv₂ hck₂ := by
  subst heq
  rfl

private theorem filter_snd_eq_take_of_prefix {α : Type} :
    ∀ (l : List (α × Bool)) (n : Nat),
      (∀ (j : Nat) (p : α × Bool), l[j]? = some p → (p.2 = true ↔ j < n)) →
      l.filter (·.2) = l.take n
  | [], _, _ => by simp
  | a :: t, 0, h => by
    have ha : a.2 = false := by
      cases hb : a.2 with
      | false => rfl
      | true => exact absurd ((h 0 a rfl).mp hb) (Nat.not_lt_zero _)
    have ht : t.filter (·.2) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have hget : (a :: t)[j + 1]? = some t[j] := by simp [hj]
      intro ht2
      exact absurd ((h (j + 1) _ hget).mp ht2) (Nat.not_lt_zero _)
    simp [ha, ht]
  | a :: t, n + 1, h => by
    have ha : a.2 = true := (h 0 a rfl).mpr (Nat.zero_lt_succ n)
    have ht := filter_snd_eq_take_of_prefix t n fun j p hj =>
      (h (j + 1) p (by simpa using hj)).trans ⟨Nat.lt_of_succ_lt_succ, Nat.succ_lt_succ⟩
    simp [ha, ht]

private theorem AcceptedSyncM6.accepted_eq {k : Model.KM} {st : AcceptedStateM6}
    (hs : AcceptedSyncM6 k st) :
    (st.decls.filter (·.2)).map Prod.fst =
      (k.toK.entries.take (settledCount st.decls)).map (·.decl) := by
  rw [filter_snd_eq_take_of_prefix st.decls (settledCount st.decls) hs.settledPrefix,
    List.map_take, hs.declsEq, ← List.map_take]

private theorem settledCount_eq_length_of_all {l : List (Model.Decl × Bool)}
    (h : ∀ p ∈ l, p.2 = true) : settledCount l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a.2 = true := h a (List.mem_cons_self ..)
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [settledCount, List.takeWhile_cons, ha, ↓reduceIte, List.length_cons] at ht ⊢
    omega

private theorem allRows_flushed (k : Model.KM) :
    Model.allRows k.flushed.toK.entries = Model.allRows k.toK.entries := by
  simp only [Model.allRows, Model.KM.flushed, Model.KM.toK, List.flatMap_map]

private theorem modelEventSimM6_allRows {tr : TranscriptM6} {ms : Nat → Nat → InputId → Meaning}
    {importRen : Model.DagSite → Model.Renaming} {runIdx i : Nat} {iid : InputId}
    {ev : EventM6} {k k' : Model.KM}
    (hsim : ModelEventSimM6 tr ms importRen runIdx i iid ev k k')
    (hnr : ¬ IsRollbackAtM6 tr i) (hna : ¬ IsAllocEventM6 ev)
    (hev : tr[i]? = some ev) :
    ∀ r ∈ Model.allRows k.toK.entries, r ∈ Model.allRows k'.toK.entries := by
  unfold ModelEventSimM6 at hsim
  by_cases hinp : ev.input? ≠ some iid
  · rw [if_pos hinp] at hsim; subst hsim; exact fun _ h => h
  · rw [if_neg hinp] at hsim
    push Not at hinp
    rcases ev with ⟨c, ret⟩
    match c, ret with
    | .session (.declare iid' d), .Err e =>
      rcases hsim with rfl | rfl <;> exact fun _ h => h
    | .session (.declare iid' d), .Ok u =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_allRows hs (fun ⟨_, h⟩ => by cases h)
    | .session (.newInput _), _ =>
      exact absurd trivial hna
    | .session (.rollbackCp iid' tid), .Err _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_allRows hs (fun ⟨_, h⟩ => by cases h)
    | .session (.rollbackCp iid' tid), .Ok () =>
      exact absurd ⟨_, hev, .inl ⟨iid', tid, rfl⟩⟩ hnr
    | .session (.inspect _ (.getDecl _)), .Ok _ =>
      rw [hsim.1]; exact fun _ h => h
    | .session (.strName ..), _ | .session (.numName ..), _ | .session (.level ..), _
    | .session (.node ..), _ | .session (.flush _), _ | .session (.checkpoint _), _
    | .session (.commitCp ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
    | .session (.defEqUnder ..), _ | .session (.inspect _ (.getDecl _)), .Err _
    | .session (.inspect _ (.nameKey _)), _ | .session (.inspect _ (.nameText _)), _
    | .session (.inspect _ .nameCount), _ | .session (.inspect _ (.getLevel _)), _
    | .session (.inspect _ (.getNode _)), _ | .session (.inspect _ .termCounts), _
    | .session (.inspect _ (.visibleConstant _)), _ | .session (.inspect _ (.declared _)), _
    | .session (.inspect _ (.repeated _)), _ | .session (.inspect _ .viewGeneration), _
    | .session (.viewOp ..), _
    | .session (.releaseMem _), _ | .session (.takeRelease _), _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_allRows hs (fun ⟨_, h⟩ => by cases h)
    | .newRoot _, _ | .thaw _ _, _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _ =>
      subst hsim; exact fun _ h => h
    | .nameNativeModule .., _ | .enterRootView .., _ =>
      rw [hsim.1]; exact fun _ h => h
    | .beginModuleArtifact .., .Ok _ =>
      rw [hsim.2.2, allRows_flushed]; exact fun _ h => h
    | .beginModuleArtifact .., .Err _ =>
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, allRows_flushed]; exact fun _ h => h
    | .commitModuleArtifact iid' cp M prov, .Ok (bytes, hash) =>
      rw [hsim.2.2.2, allRows_flushed]; exact fun _ h => h
    | .commitModuleArtifact iid' cp M prov, .Err e =>
      have hiid : iid' = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
      subst hiid
      have hnoOwn : ¬ OwnsModule tr i iid' cp :=
        fun ho => hnr ⟨_, hev, .inr (.inr ⟨iid', cp, M, prov, e, rfl, ho⟩)⟩
      dsimp only at hsim
      rw [if_neg hnoOwn] at hsim
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, allRows_flushed]; exact fun _ h => h
    | .rollbackModuleArtifact iid' cp, .Ok () =>
      exact absurd ⟨_, hev, .inr (.inl ⟨iid', cp, rfl⟩)⟩ hnr
    | .rollbackModuleArtifact iid' cp, .Err _ =>
      rw [hsim.1]; exact fun _ h => h
    | .importModuleArtifact .., .Ok _ =>
      obtain ⟨_, _, new, hnew⟩ := hsim
      intro r hr
      rw [hnew, Model.allRows, List.flatMap_append]
      exact List.mem_append_left _ (by rw [← Model.allRows, allRows_flushed]; exact hr)
    | .importModuleArtifact .., .Err _ =>
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, allRows_flushed]; exact fun _ h => h
    | .writeBootstrap .., .Ok _ =>
      rw [hsim.2.2, allRows_flushed]; exact fun _ h => h
    | .writeBootstrap .., .Err _ =>
      subst hsim; exact fun _ h => h
    | .freeze _, .Ok _ =>
      subst hsim; exact fun _ h => h
    | .freeze _, .Err _ =>
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, allRows_flushed]; exact fun _ h => h

private theorem modelEventSimM6_failed_frozen {tr : TranscriptM6} {ms : Nat → Nat → InputId → Meaning}
    {importRen : Model.DagSite → Model.Renaming} {runIdx i : Nat} {iid : InputId}
    {ev : EventM6} {k k' : Model.KM}
    (hsim : ModelEventSimM6 tr ms importRen runIdx i iid ev k k')
    (hnr : ¬ IsRollbackAtM6 tr i) (hna : ¬ IsAllocEventM6 ev)
    (hev : tr[i]? = some ev) (hf : k.failed = true) :
    k'.failed = true ∧ k'.toK.entries = k.toK.entries := by
  unfold ModelEventSimM6 at hsim
  by_cases hinp : ev.input? ≠ some iid
  · rw [if_pos hinp] at hsim; subst hsim; exact ⟨hf, rfl⟩
  · rw [if_neg hinp] at hsim
    push Not at hinp
    rcases ev with ⟨c, ret⟩
    match c, ret with
    | .session (.declare iid' d), .Err _ =>
      rcases hsim with rfl | rfl <;> exact ⟨by simp [hf], rfl⟩
    | .session (.declare iid' d), .Ok _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_failed_frozen hs (fun ⟨_, h⟩ => by cases h) hf
    | .session (.newInput _), _ =>
      exact absurd trivial hna
    | .session (.rollbackCp iid' tid), .Err _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_failed_frozen hs (fun ⟨_, h⟩ => by cases h) hf
    | .session (.rollbackCp iid' tid), .Ok () =>
      exact absurd ⟨_, hev, .inl ⟨iid', tid, rfl⟩⟩ hnr
    | .session (.inspect _ (.getDecl _)), .Ok _ =>
      rw [hsim.1]; exact ⟨hf, rfl⟩
    | .session (.strName ..), _ | .session (.numName ..), _ | .session (.level ..), _
    | .session (.node ..), _ | .session (.flush _), _ | .session (.checkpoint _), _
    | .session (.commitCp ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
    | .session (.defEqUnder ..), _ | .session (.inspect _ (.getDecl _)), .Err _
    | .session (.inspect _ (.nameKey _)), _ | .session (.inspect _ (.nameText _)), _
    | .session (.inspect _ .nameCount), _ | .session (.inspect _ (.getLevel _)), _
    | .session (.inspect _ (.getNode _)), _ | .session (.inspect _ .termCounts), _
    | .session (.inspect _ (.visibleConstant _)), _ | .session (.inspect _ (.declared _)), _
    | .session (.inspect _ (.repeated _)), _ | .session (.inspect _ .viewGeneration), _
    | .session (.viewOp ..), _
    | .session (.releaseMem _), _ | .session (.takeRelease _), _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_failed_frozen hs (fun ⟨_, h⟩ => by cases h) hf
    | .newRoot _, _ | .thaw _ _, _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _ =>
      subst hsim; exact ⟨hf, rfl⟩
    | .nameNativeModule .., _ | .enterRootView .., _ =>
      exact ⟨hsim.2 hf, hsim.1⟩
    | .beginModuleArtifact .., .Ok _ =>
      rw [hf] at hsim; cases hsim.1
    | .beginModuleArtifact .., .Err _ =>
      exact hsim.2 hf
    | .commitModuleArtifact iid' cp M prov, .Ok (bytes, hash) =>
      rw [hf] at hsim; cases hsim.2.1
    | .commitModuleArtifact iid' cp M prov, .Err e =>
      have hiid : iid' = iid := by simpa [EventM6.input?, CallM6.targetInput] using hinp
      subst hiid
      have hnoOwn : ¬ OwnsModule tr i iid' cp :=
        fun ho => hnr ⟨_, hev, .inr (.inr ⟨iid', cp, M, prov, e, rfl, ho⟩)⟩
      dsimp only at hsim
      rw [if_neg hnoOwn] at hsim
      exact hsim.2 hf
    | .rollbackModuleArtifact iid' cp, .Ok () =>
      exact absurd ⟨_, hev, .inr (.inl ⟨iid', cp, rfl⟩)⟩ hnr
    | .rollbackModuleArtifact iid' cp, .Err _ =>
      exact ⟨hsim.2 hf, hsim.1⟩
    | .importModuleArtifact .., .Ok _ =>
      rw [hf] at hsim; cases hsim.1
    | .importModuleArtifact .., .Err _ =>
      exact hsim.2 hf
    | .writeBootstrap .., .Ok _ =>
      rw [hf] at hsim; cases hsim.1
    | .writeBootstrap .., .Err _ =>
      subst hsim; exact ⟨hf, rfl⟩
    | .freeze _, .Ok _ =>
      subst hsim; exact ⟨hf, rfl⟩
    | .freeze _, .Err _ =>
      exact hsim.2 hf

private theorem allRows_subset_of_noRollback_m6 {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {importRen : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM} {k : Nat} {tr : TranscriptM6}
    (hsim : DagTraceSimAt F W ms importRen kAt k tr)
    {j i : Nat} {iid : InputId} (hji : j + 1 ≤ i) (hi : i ≤ tr.length)
    {evJ : EventM6} (hevJ : tr[j]? = some evJ) (hinpJ : evJ.input? = some iid)
    (hno : NoRollbackBetweenM6 tr iid (j + 1) i) :
    ∀ r ∈ Model.allRows (kAt k (j + 1) iid).toK.entries,
      r ∈ Model.allRows (kAt k i iid).toK.entries := by
  induction i, hji using Nat.le_induction with
  | base => exact fun _ h => h
  | succ t hjt ih =>
    intro r hr
    have ht : t < tr.length := by omega
    have ih' := ih (by omega) (fun kk ev hk1 hk2 => hno kk ev hk1 (by omega)) r hr
    have hevt : tr[t]? = some tr[t] := List.getElem?_eq_getElem ht
    have hstep := (hsim.2.2 t iid (by omega)).2.2.2.2.1 tr[t] hevt
    by_cases hinpt : tr[t].input? = some iid
    · have hnr : ¬ IsRollbackAtM6 tr t := hno t tr[t] hjt (by omega) hevt hinpt
      have hna : ¬ IsAllocEventM6 tr[t] := hsim.2.1 iid j t evJ tr[t] (by omega) hevJ hevt hinpJ hinpt
      exact modelEventSimM6_allRows hstep hnr hna hevt r ih'
    · unfold ModelEventSimM6 at hstep
      rw [if_pos hinpt] at hstep
      rw [hstep]
      exact ih'

private theorem entries_frozen_of_noRollback_m6 {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {importRen : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM} {k : Nat} {tr : TranscriptM6}
    (hsim : DagTraceSimAt F W ms importRen kAt k tr)
    {j i : Nat} {iid : InputId} (hji : j + 1 ≤ i) (hi : i ≤ tr.length)
    {evJ : EventM6} (hevJ : tr[j]? = some evJ) (hinpJ : evJ.input? = some iid)
    (hno : NoRollbackBetweenM6 tr iid (j + 1) i) (hf : (kAt k (j + 1) iid).failed = true) :
    (kAt k i iid).failed = true ∧ (kAt k i iid).toK.entries = (kAt k (j + 1) iid).toK.entries := by
  induction i, hji using Nat.le_induction with
  | base => exact ⟨hf, rfl⟩
  | succ t hjt ih =>
    have ht : t < tr.length := by omega
    obtain ⟨hf', he'⟩ := ih (by omega) (fun kk ev hk1 hk2 => hno kk ev hk1 (by omega))
    have hevt : tr[t]? = some tr[t] := List.getElem?_eq_getElem ht
    have hstep := (hsim.2.2 t iid (by omega)).2.2.2.2.1 tr[t] hevt
    by_cases hinpt : tr[t].input? = some iid
    · have hnr : ¬ IsRollbackAtM6 tr t := hno t tr[t] hjt (by omega) hevt hinpt
      have hna : ¬ IsAllocEventM6 tr[t] := hsim.2.1 iid j t evJ tr[t] (by omega) hevJ hevt hinpJ hinpt
      obtain ⟨hf'', he''⟩ := modelEventSimM6_failed_frozen hstep hnr hna hevt hf'
      exact ⟨hf'', he''.trans he'⟩
    · unfold ModelEventSimM6 at hstep
      rw [if_pos hinpt] at hstep
      rw [hstep]
      exact ⟨hf', he'⟩

/-- What process `k` accepted on each input of its transcript `tr` is realized by a well-formed
environment that answers every inspection since the last rollback and every query at its own
post-state as the transcript says (with committed artifact digests matching their bytes), extends
between rollbacks, and realizes every dependency-closed part using only the standard axioms in a
well-formed consistent environment. -/
def SoundDagTranscript (F : List TranscriptM6) (W : DagWiring F) (ms : Nat → Nat → InputId → Meaning)
    (importRen : Model.DagSite → Model.Renaming) (k : Nat) (tr : TranscriptM6) : Prop :=
  ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId →
      Σ ζ : Metalean.Sigs, Σ E : Metalean.Env ζ, Roles E),
    (∀ i (hi : i ≤ tr.length) iid,
      let E := (envAt i hi iid).2.1
      let ρ := (envAt i hi iid).2.2
      Metalean.EnvWF E ∧
      Realizes E ρ (acceptedDag F W ms importRen k i iid) ∧
      (∀ j ev, j < i → tr[j]? = some ev → ev.input? = some iid →
        SinceLastRollbackM6 tr iid j i →
        InspectAnswerHoldsM6 E ρ (acceptedDag F W ms importRen k i iid)
          (ms k (j + 1) iid) ev) ∧
      (∀ ds', ds'.Sublist (acceptedDag F W ms importRen k i iid) →
        DepClosedM6 (acceptedDag F W ms importRen k i iid) ds' →
        StandardAxioms ds' →
        ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
          Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
    (∀ j (hj : j < tr.length) ev iid, tr[j]? = some ev → ev.input? = some iid →
      QueryAnswerHoldsM6 (envAt (j + 1) hj iid).2.1 (envAt (j + 1) hj iid).2.2
        (ms k (j + 1) iid) ev) ∧
    (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
      i₀ ≤ i → NoRollbackBetweenM6 tr iid i₀ i →
      EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
        (envAt i hi iid).2.1 (envAt i hi iid).2.2)

/-- Conclusion of the unconditional multi-process DAG soundness theorem over rank-based
`DagWiring` (`stateful-layer-m6.md` §4.1). -/
def KernelSoundDagConclusion (b : BuildIdentity) : Prop :=
  NonVacuous (Runs b) ∧
  ∀ (F : List TranscriptM6) (W : DagWiring F),
    (∀ (k : Nat) tr, F[k]? = some tr → RunsM6 b tr) →
    HasBlake3CollisionM6 F ∨
    ∃ (ms : Nat → Nat → InputId → Meaning)
      (importRen : Model.DagSite → Model.Renaming),
      ReadableDag F W ms ∧
      ∀ (k : Nat) (tr : TranscriptM6), F[k]? = some tr → SoundDagTranscript F W ms importRen k tr

/-- A model trajectory that simulates process `k`'s transcript gives its soundness. -/
theorem soundDagTranscript_of_traceSim {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {importRen : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM} {k : Nat} {tr : TranscriptM6}
    (hk : F[k]? = some tr)
    (hsim : DagTraceSimAt F W ms importRen kAt k tr) : SoundDagTranscript F W ms importRen k tr := by
  let scAt : Nat → InputId → Nat := fun i iid =>
    settledCount (acceptedDagState F W ms importRen k i iid).decls
  let esAt : Nat → InputId → List Model.Entry := fun i iid =>
    (kAt k i iid).toK.entries.take (scAt i iid)
  have hinvFull : ∀ i, i ≤ tr.length → ∀ iid,
      Model.Inv ⟨(kAt k i iid).toK.entries, List.nil, false⟩ := fun i hi iid =>
    let hI := (hsim.2.2 i iid hi).1
    ⟨hI.base.rows, hI.base.checks, hI.base.spelled, hI.base.refsInCone,
      ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  have hinvAt : ∀ i, i ≤ tr.length → ∀ iid, Model.Inv ⟨esAt i iid, List.nil, false⟩ :=
    fun i hi iid => Leap.Statement.inv_take (hinvFull i hi iid) (scAt i iid)
  have hckAt : ∀ i, i ≤ tr.length → ∀ iid, ∀ e ∈ esAt i iid, e.checked = true := by
    intro i hi iid e he
    have hle := (hsim.2.2 i iid hi).2.2.2.1.settledLeChecked
    dsimp only [esAt] at he
    rw [← Leap.Statement.checkedPrefix_take hle] at he
    exact Leap.Statement.pred_of_mem_takeWhile he
  let P : (i : Nat) → i ≤ tr.length → InputId → Model.Pred := fun i hi iid =>
    canonPred (esAt i iid) (hinvAt i hi iid) (hckAt i hi iid)
  refine ⟨fun i hi iid => ⟨(P i hi iid).ζ, (P i hi iid).E, Roles.ofModel (P i hi iid).ρ⟩,
    ?_, ?_, ?_⟩
  · intro i hi iid
    obtain ⟨hI, hQ, -, hSync, -, -⟩ := hsim.2.2 i iid hi
    have hacc : acceptedDag F W ms importRen k i iid = (esAt i iid).map (·.decl) :=
      hSync.accepted_eq
    refine ⟨(P i hi iid).wf, ?_, ?_, ?_⟩
    · change Realizes (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
        (acceptedDag F W ms importRen k i iid)
      rw [hacc]
      exact canonPred_realizes (esAt i iid) (hinvAt i hi iid) (hckAt i hi iid)
    · intro j ev hji hev hinp hsince
      change InspectAnswerHoldsM6 (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
        (acceptedDag F W ms importRen k i iid) (ms k (j + 1) iid) ev
      rcases ev with ⟨c, ret⟩
      cases c with
      | session sc =>
        cases sc with
        | inspect iid' op =>
          cases op with
          | getDecl rawName =>
            cases ret with
            | Err _ => exact trivial
            | Ok rawRow =>
              have hiid : iid' = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
              subst hiid
              have hstepJ := (hsim.2.2 j iid' (by omega)).2.2.2.2.1 _ hev
              have hinvJ := (hsim.2.2 j iid' (by omega)).1
              simp only [ModelEventSimM6, EventM6.input?, CallM6.targetInput, Call.targetInput, ne_eq,
                not_true_eq_false, ↓reduceIte] at hstepJ
              obtain ⟨hkeq, nm, row, hnm, hread, hname, hin, hex⟩ := hstepJ
              have hmaskName : ∀ (masked : List Model.MaskedDef) (r : Model.Row),
                  (Model.maskRow masked r).name = r.name := by
                intro masked r; unfold Model.maskRow; split <;> rfl
              have hstableMask : ∀ r ∈ Model.allRows (kAt k i iid').toK.entries,
                  r.name = nm → row = eraseQuotMetaRow (Model.maskRow (kAt k j iid').masked r) := by
                cases hf : (kAt k j iid').failed
                · obtain ⟨r_eff, hr_eff, hn_eff⟩ := hex hf
                  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr_eff
                  have hn₀ : r₀.name = nm := by rw [← hmaskName _ r₀]; exact hn_eff
                  have hr₀i : r₀ ∈ Model.allRows (kAt k i iid').toK.entries :=
                    allRows_subset_of_noRollback_m6 hsim hji hi hev hinp hsince r₀
                      (by rw [hkeq]; exact hr₀)
                  intro r hr hn
                  obtain rfl : r = r₀ :=
                    List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup (hinvFull i hi iid'))
                      hr hr₀i (hn.trans hn₀.symm)
                  exact hin (Model.maskRow (kAt k j iid').masked r)
                    (List.mem_map_of_mem hr₀) hn_eff
                · have hf1 : (kAt k (j + 1) iid').failed = true := by
                    rw [hkeq]; exact hf
                  have hfr := (entries_frozen_of_noRollback_m6 hsim hji hi hev hinp hsince hf1).2
                  intro r hr hn
                  rw [hfr, hkeq] at hr
                  exact hin (Model.maskRow (kAt k j iid').masked r)
                    (List.mem_map_of_mem hr) (by rw [hmaskName]; exact hn)
              have hmaskedPart : ∀ r ∈ Model.allRows (kAt k i iid').toK.entries,
                  ∀ m ∈ (kAt k j iid').masked, m.actualName = r.name → r.partialFlag = true := by
                intro r hr m hm hmn
                have hvo := hinvJ.viewOK
                cases hv : (kAt k j iid').view with
                | none => rw [hv] at hvo; simp [Model.ViewOK] at hvo; rw [hvo] at hm; cases hm
                | some v =>
                  rw [hv] at hvo
                  obtain ⟨r₁, hfind, -, hpart, -⟩ := hvo.2.2.2.2 m hm
                  simp only [Model.findRow, List.take_length] at hfind
                  have hr₁j : r₁ ∈ Model.allRows (kAt k j iid').toK.entries :=
                    List.mem_of_find?_eq_some hfind
                  have hr₁n : r₁.name = m.actualName := by
                    simpa using List.find?_some hfind
                  have hr₁i : r₁ ∈ Model.allRows (kAt k i iid').toK.entries :=
                    allRows_subset_of_noRollback_m6 hsim hji hi hev hinp hsince r₁
                      (by rw [hkeq]; exact hr₁j)
                  obtain rfl : r = r₁ :=
                    List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup (hinvFull i hi iid'))
                      hr hr₁i (hmn.symm.trans hr₁n.symm)
                  exact hpart
              change InspectAnswerHolds (P i hi iid').E (Roles.ofModel (P i hi iid').ρ)
                (acceptedDag F W ms importRen k i iid') (ms k (j + 1) iid')
                ⟨.inspect iid' (.getDecl rawName), .Ok rawRow⟩
              rw [hacc]
              refine ⟨nm, row, hnm, hread, hname, fun rc hrc => ?_, ?_⟩
              · obtain ⟨row', hrow', rfl⟩ :=
                  List.mem_map.mp (((P i hi iid').denotes.dom nm).mp ⟨rc, hrc⟩)
                have hP := canonPred_rows (esAt i iid') (hinvAt i hi iid') (hckAt i hi iid')
                have hrow'F := hrow'
                rw [hP] at hrow'F
                simp only [Model.logical, List.mem_filter, List.mem_flatMap] at hrow'F
                obtain ⟨⟨e, he, hre⟩, hsafe⟩ := hrow'F
                have hall : row' ∈ Model.allRows (kAt k i iid').toK.entries :=
                  List.mem_flatMap.mpr ⟨e, List.mem_of_mem_take he, hre⟩
                have hrowEq : row = eraseQuotMetaRow row' := by
                  rw [hstableMask row' hall rfl, Model.maskRow_eq_of_safe (hmaskedPart row' hall) hsafe]
                rw [hrowEq]
                exact Leap.Statement.rowMatchesE_eraseQuotMetaRow
                  (Leap.Statement.rowMatchesE_of_pred (Leap.Statement.inv_take (hinvFull i hi iid') (scAt i iid'))
                    hP (canonPred_provenance (esAt i iid') (hinvAt i hi iid') (hckAt i hi iid'))
                    (canonPred_realizes (esAt i iid') (hinvAt i hi iid') (hckAt i hi iid'))
                    hrow' hrc)
              · rintro ⟨d, hd, hflag, hnmd⟩
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
                have he' : e ∈ (kAt k i iid').toK.entries := List.mem_of_mem_take he
                obtain ⟨idxE, hidxE, hei⟩ := List.getElem_of_mem he'
                have hrowsE : Model.RowsOf ((kAt k i iid').toK.entries.take idxE) e.decl e.rows :=
                  (hinvFull i hi iid').rows idxE _ (hei ▸ List.getElem?_eq_getElem hidxE)
                obtain ⟨row', hrow', hname'⟩ :=
                  List.mem_map.mp (Leap.Statement.primaryNames_subset_rowsOf hrowsE nm hnmd)
                have hall : row' ∈ Model.allRows (kAt k i iid').toK.entries :=
                  List.mem_flatMap.mpr ⟨e, he', hrow'⟩
                have hfl : row'.unsafeFlag = true ∨ row'.partialFlag = true :=
                  Leap.Statement.flagged_row_of_rowsOf hrowsE hflag row' hrow'
                rw [hstableMask row' hall hname']
                unfold Model.maskRow
                split
                · left; rfl
                · exact hfl
          | _ => exact trivial
        | _ => exact trivial
      | _ => exact trivial
    · intro ds' hsub hdep hax
      rw [hacc] at hsub hdep
      exact m6_depClosed_consistent_take hI hQ hSync.settledLeChecked hsub hdep hax
  · intro j hj ev iid hev hinp
    change QueryAnswerHoldsM6 (P (j + 1) hj iid).E (Roles.ofModel (P (j + 1) hj iid).ρ)
      (ms k (j + 1) iid) ev
    have hstepJ := (hsim.2.2 j iid (by omega)).2.2.2.2.1 ev hev
    have hSync1 := (hsim.2.2 (j + 1) iid hj).2.2.2.1
    have hProws1 : (P (j + 1) hj iid).rows = Model.logical (esAt (j + 1) iid) :=
      canonPred_rows (esAt (j + 1) iid) (hinvAt (j + 1) hj iid) (hckAt (j + 1) hj iid)
    have hrows_full : (∀ p ∈ (acceptedDagState F W ms importRen k (j + 1) iid).decls, p.2 = true) →
        (P (j + 1) hj iid).rows = Model.logical (kAt k (j + 1) iid).toK.entries := by
      intro hall
      have hsc_len : scAt (j + 1) iid = (kAt k (j + 1) iid).toK.entries.length := by
        dsimp only [scAt]
        rw [settledCount_eq_length_of_all hall]
        have hlen := congrArg List.length hSync1.declsEq
        simpa using hlen
      rw [hProws1]
      dsimp only [esAt]
      rw [hsc_len, List.take_length]
    rcases ev with ⟨c, ret⟩
    cases c with
    | commitModuleArtifact iid' cp arg prov =>
      cases ret with
      | Err _ => exact trivial
      | Ok p =>
        rcases p with ⟨bytes, hash⟩
        simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
        exact hstepJ.1
    | session sc =>
      cases sc with
      | whnfUnder iid' rawPs e n =>
        cases ret with
        | Err _ => exact trivial
        | Ok res =>
          have hiid : iid' = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hiid
          simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
          obtain ⟨tids, tids', hsJ⟩ := hstepJ
          simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsJ
          obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hst, -⟩ := hsJ
          generalize hk1 : (kAt k j iid').toK = k1 at hst
          generalize hk2 : (kAt k (j + 1) iid').toK = k2 at hst
          cases hst with
          | query _ _ hAns =>
            have hall : ∀ p ∈ (acceptedDagState F W ms importRen k (j + 1) iid').decls, p.2 = true := by
              rw [acceptedDagState]
              simp only [hk, Option.bind_some, hev, hinp, ne_eq, not_true_eq_false, ↓reduceIte,
                stepOwn, AcceptedStateM6.settle, List.mem_map]
              rintro _ ⟨⟨_, _⟩, -, rfl⟩; rfl
            have hrows' := hrows_full hall
            rw [hk2] at hrows'
            exact Leap.Statement.queryAnswerHolds_whnf_of_model (iid := iid') hrows' hps h₁ h₂ hAns
      | inferUnder iid' rawPs e n =>
        cases ret with
        | Err _ => exact trivial
        | Ok res =>
          have hiid : iid' = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
          subst hiid
          simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
          obtain ⟨tids, tids', hsJ⟩ := hstepJ
          simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsJ
          obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hst, -⟩ := hsJ
          generalize hk1 : (kAt k j iid').toK = k1 at hst
          generalize hk2 : (kAt k (j + 1) iid').toK = k2 at hst
          cases hst with
          | query _ _ hAns =>
            have hall : ∀ p ∈ (acceptedDagState F W ms importRen k (j + 1) iid').decls, p.2 = true := by
              rw [acceptedDagState]
              simp only [hk, Option.bind_some, hev, hinp, ne_eq, not_true_eq_false, ↓reduceIte,
                stepOwn, AcceptedStateM6.settle, List.mem_map]
              rintro _ ⟨⟨_, _⟩, -, rfl⟩; rfl
            have hrows' := hrows_full hall
            rw [hk2] at hrows'
            exact Leap.Statement.queryAnswerHolds_infer_of_model (iid := iid') hrows' hps h₁ h₂ hAns
      | defEqUnder iid' rawPs a b n =>
        cases ret with
        | Err _ => exact trivial
        | Ok flag =>
          cases flag with
          | false => exact trivial
          | true =>
            have hiid : iid' = iid := by simpa [EventM6.input?, CallM6.targetInput, Call.targetInput] using hinp
            subst hiid
            simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
            obtain ⟨tids, tids', hsJ⟩ := hstepJ
            simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsJ
            obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hst, -⟩ := hsJ
            generalize hk1 : (kAt k j iid').toK = k1 at hst
            generalize hk2 : (kAt k (j + 1) iid').toK = k2 at hst
            cases hst with
            | query _ _ hAns =>
              have hall : ∀ p ∈ (acceptedDagState F W ms importRen k (j + 1) iid').decls, p.2 = true := by
                rw [acceptedDagState]
                simp only [hk, Option.bind_some, hev, hinp, ne_eq, not_true_eq_false, ↓reduceIte,
                  stepOwn, AcceptedStateM6.settle, List.mem_map]
                rintro _ ⟨⟨_, _⟩, -, rfl⟩; rfl
              have hrows' := hrows_full hall
              rw [hk2] at hrows'
              exact Leap.Statement.queryAnswerHolds_defEq_of_model (iid := iid') hrows' hps h₁ h₂ hAns
      | _ => exact trivial
    | _ => exact trivial
  · intro i₀ i hi₀ hi iid hle hnr
    obtain ⟨hscale, htakeEq⟩ := (hsim.2.2 i iid hi).2.2.2.2.2 i₀ hle hnr
    have hSyncI := (hsim.2.2 i iid hi).2.2.2.1
    have hscI_le : scAt i iid ≤ (kAt k i iid).toK.entries.length :=
      hSyncI.settledLeChecked.trans (Leap.Statement.checkedPrefix_length_le _)
    have hsc0_le : scAt i₀ iid ≤ (esAt i iid).length := by
      dsimp only [esAt]; rw [List.length_take, Nat.min_eq_left hscI_le]; exact hscale
    have hprefix : (esAt i iid).take (scAt i₀ iid) = esAt i₀ iid := by
      dsimp only [esAt]
      rw [List.take_take, Nat.min_eq_left hscale]
      exact htakeEq.symm
    have hcongr :
        canonPred ((esAt i iid).take (scAt i₀ iid)) (Leap.Statement.inv_take (hinvAt i hi iid) (scAt i₀ iid))
          (fun e he => hckAt i hi iid e (List.mem_of_mem_take he)) =
        P i₀ hi₀ iid :=
      canonPred_congr hprefix _ _ _ _
    have hext := canonPred_extends_take (hinvAt i hi iid) (hckAt i hi iid) hsc0_le
    change EnvExtends (P i₀ hi₀ iid).E (Roles.ofModel (P i₀ hi₀ iid).ρ)
      (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
    rw [← hcongr]
    exact hext

/-- Unconditional multi-process DAG soundness theorem (`stateful-layer-m6.md` §4.1) over rank-based
`DagWiring`. -/
theorem kernel_sound_dag (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    KernelSoundDagConclusion b := by
  refine ⟨non_vacuous_of_host host, fun F W hruns => ?_⟩
  rcases dag_trace_sim W hruns with hcoll | ⟨ms, importRen, kAt, hread, hsim⟩
  · exact .inl hcoll
  · exact .inr ⟨ms, importRen, hread, fun k tr hk => soundDagTranscript_of_traceSim hk (hsim k tr hk)⟩

end Layered.Stateful
