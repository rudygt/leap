import Layered.Stateful.DagTypes
import LeapRefinement.Host.ProcessStart
import LeapRefinement.Host.SessionProgram
import LeapRefinement.Host.Concurrent

/-!
# The concurrent host for the multi-process call surface (`Layered.Stateful.DagHost`)

The M6 calls as an ABI of the common process log: their entry arguments, returned writebacks and entry code, the
public handle-table operations, Rust's aliasing discipline at the public boundary, the concurrent runtime of one
process, and the execution predicate `ExecToConcurrentM6` that ties a list of call events to its log.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Occurrence

attribute [local instance] Classical.propDecidable

/-! ### Paths and mapped bytes -/

/-- The path a `String` names: its UTF-8 bytes. -/
def pathOfString (s : String) : std.path.Path := ⟨s.toUTF8.data.toList.map u8OfUInt8⟩

/-- The bytes the kernel reads from a mapped `backing` are `bytes`. -/
def MappedBytes (backing : Backing) (bytes : List UInt8) : Prop :=
  ∃ s, Kernel.flat.mapped_bytes (⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ : _root_.flat.mapped.Mapped) = .ok s ∧ bytesOfU8List s.val = bytes

/-! ### The ABI -/

/-- A handle the caller drops between calls. -/
inductive DropM6 where
  | input (id : InputId)
  | token (id : TokenId)
  | modToken (id : ModuleTokenId)
  | frozen (id : FrozenId)

/-- The operands an M6 call resolves at entry, beyond those in its call tag. -/
def ArgsM6 : CallM6 → Type 1
  | .session c => ULift (SessionArgs c)
  | .newRoot _ => PUnit
  | .nameNativeModule _ _ nm => ULift (Subtype (fun _ : parse.Input => nm.toUTF8.size ≤ Usize.max))
  | .enterRootView _ _ nm imports mask => ULift (Subtype (fun _ : parse.Input =>
      nm.toUTF8.size ≤ Usize.max ∧ imports.length ≤ Usize.max ∧ mask.length ≤ Usize.max))
  | .beginModuleArtifact _ arg => ULift (parse.Input × Subtype arg.AtABI)
  | .commitModuleArtifact _ _ arg _ => ULift (parse.Input × parse.artifact.ModuleCheckpoint × Subtype arg.AtABI)
  | .rollbackModuleArtifact .. => ULift (parse.Input × parse.artifact.ModuleCheckpoint)
  | .importModuleArtifact _ arg bytes _ =>
      ULift (parse.Input × Subtype arg.AtABI × PLift (bytes.length ≤ Usize.max))
  | .writeBootstrap _ _ secs _ => ULift (parse.Input × PLift (secs.length ≤ Usize.max))
  | .loadBootstrapMapped bytes secs .. | .loadBootstrapMappedRoot bytes secs .. =>
      Subtype (fun backing : Backing => MappedBytes backing bytes) × PLift (secs.length ≤ Usize.max)
  | .freeze _ => ULift parse.Input
  | .thaw .. => ULift (alloc.sync.Arc snapshot.thaw.Frozen)

/-- What an M6 call hands back besides its return: the receiver it mutated and the kernel's raw result where the
return is derived from it. -/
def WritebackM6 : (c : CallM6) → ArgsM6 c → CallReturnM6 c → Type
  | .session c, args, ret => SessionWriteback c args.down ret
  | .beginModuleArtifact .., _, _ => parse.Input × core.result.Result parse.artifact.ModuleCheckpoint KernelError
  | .commitModuleArtifact .., _, _ => parse.Input × core.result.Result parse.artifact.Section KernelError
  | .importModuleArtifact .., _, _ =>
      parse.Input × core.result.Result parse.artifact.manifest.Provenance KernelError
  | .writeBootstrap .., _, _ => core.result.Result Unit IoError
  | .loadBootstrapMapped .., _, _ | .loadBootstrapMappedRoot .., _, _ => core.result.Result parse.Input IoError
  | .freeze _, _, _ => core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen) (IoError × parse.Input)
  | .newRoot _, _, _ | .nameNativeModule .., _, _ | .enterRootView .., _, _ | .rollbackModuleArtifact .., _, _
  | .thaw .., _, _ => parse.Input

def m6ABI : ABI := ⟨HostStateM6, DropM6, CallM6, ArgsM6, CallReturnM6, WritebackM6⟩

/-! ### Entry code -/

/-- The code each M6 entry runs: the derived core of the kernel's entry function. -/
noncomputable def m6EntryCode (c : CallM6) (args : ArgsM6 c) : EntryCode (Entry.abi (A := m6ABI) c args) := by
  cases c with
  | session c => exact ⟨(sessionEntryCode c args.down).Output, (sessionEntryCode c args.down).body, (sessionEntryCode c args.down).pack⟩
  | newRoot threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.new_root threads) (Leap.Host.Generated.Body.Kernel.parse.Input.new_root.recovers threads)).body, fun p => p.2⟩
  | nameNativeModule _ idx nm => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.name_native_module args.down.val idx (stringToStr nm args.down.property)) (Leap.Host.Generated.Body.Kernel.parse.views.Input.name_native_module.recovers args.down.val idx (stringToStr nm args.down.property))).body, fun p => (p.1, p.2)⟩
  | enterRootView _ idx nm imports mask => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.enter_root_view args.down.val idx (stringToStr nm args.down.property.1) (abiSlice imports args.down.property.2.1) (abiSlice mask args.down.property.2.2)) (Leap.Host.Generated.Body.Kernel.parse.views.Input.enter_root_view.recovers args.down.val idx (stringToStr nm args.down.property.1) (abiSlice imports args.down.property.2.1) (abiSlice mask args.down.property.2.2))).body, fun p => (p.1, p.2)⟩
  | beginModuleArtifact _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.begin_module_artifact args.down.1 args.down.2.val) (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.begin_module_artifact.recovers args.down.1 args.down.2.val)).body, fun p => (p.2.2, p.2.1)⟩
  | commitModuleArtifact _ _ _ prov => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.commit_module_artifact args.down.1 args.down.2.1 args.down.2.2.val (abiProvenance prov)) (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.commit_module_artifact.recovers args.down.1 args.down.2.1 args.down.2.2.val (abiProvenance prov))).body, fun p => (p.2.2, p.2.1)⟩
  | rollbackModuleArtifact _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.rollback_module_artifact args.down.1 args.down.2) (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.rollback_module_artifact.recovers args.down.1 args.down.2)).body, fun p => (p.1, p.2)⟩
  | importModuleArtifact _ _ bytes hash => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.import_module_artifact args.down.1 args.down.2.1.val (abiBytes bytes args.down.2.2.down) (abiDigest hash)) (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.import_module_artifact.recovers args.down.1 args.down.2.1.val (abiBytes bytes args.down.2.2.down) (abiDigest hash))).body, fun p => (p.2.2, p.2.1)⟩
  | writeBootstrap _ path secs tc => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap args.down.1 (pathOfString path) (abiSections secs args.down.2.down) (abiDigest tc)) (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap.recovers args.down.1 (pathOfString path) (abiSections secs args.down.2.down) (abiDigest tc))).body, fun p => p.2⟩
  | loadBootstrapMapped _ secs tc threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped args.1.val (abiSections secs args.2.down) (abiDigest tc) threads) (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped.recovers args.1.val (abiSections secs args.2.down) (abiDigest tc) threads)).body, fun p => p.2⟩
  | loadBootstrapMappedRoot _ secs tc threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped_root args.1.val (abiSections secs args.2.down) (abiDigest tc) threads) (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped_root.recovers args.1.val (abiSections secs args.2.down) (abiDigest tc) threads)).body, fun p => p.2⟩
  | freeze _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.thaw.freeze args.down) (Leap.Host.Generated.Body.Kernel.snapshot.thaw.freeze.recovers args.down)).body, fun p => p.2⟩
  | thaw _ threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.thaw.thaw args.down threads) (Leap.Host.Generated.Body.Kernel.snapshot.thaw.thaw.recovers args.down threads)).body, fun p => p.2⟩

/-! ### Public handle-table operations -/

/-- Resolve a session call's public handles at entry. -/
noncomputable def sessionArgsAtM6 (st : HostStateM6) : (c : Call) → Option (SessionArgs c)
  | .newInput _ => some ()
  | .strName i _ s => do
    let x ← st.inputs i
    if h : s.toUTF8.size ≤ Usize.max then some ⟨x, h⟩ else none
  | .whnfUnder i ps _ _ | .inferUnder i ps _ _ | .defEqUnder i ps _ _ _ => do
    let x ← st.inputs i
    if h : ps.length ≤ Usize.max then some ⟨x, h⟩ else none
  | .commitCp i t | .rollbackCp i t => do
    let x ← st.inputs i
    let token ← st.tokens t
    some (x, token)
  | .numName i .. | .level i .. | .node i .. | .declare i .. | .flush i
    | .checkpoint i | .inspect i .. | .viewOp i .. | .releaseMem i | .takeRelease i => st.inputs i

/-- `args` are the operands the handles of `c` name in `st`. -/
def m6ArgsAt (st : HostStateM6) : (c : CallM6) → ArgsM6 c → Prop
  | .session c, args => sessionArgsAtM6 st c = some args.down
  | .newRoot _, _ => True
  | .nameNativeModule i .., args => st.inputs i = some args.down.val
  | .enterRootView i .., args => st.inputs i = some args.down.val
  | .beginModuleArtifact i _, args => st.inputs i = some args.down.1
  | .importModuleArtifact i .., args => st.inputs i = some args.down.1
  | .writeBootstrap i .., args => st.inputs i = some args.down.1
  | .commitModuleArtifact i cp .., args => st.inputs i = some args.down.1 ∧ st.modTokens cp = some args.down.2.1
  | .rollbackModuleArtifact i cp, args => st.inputs i = some args.down.1 ∧ st.modTokens cp = some args.down.2
  | .loadBootstrapMapped .., _ => True
  | .loadBootstrapMappedRoot .., _ => True
  | .freeze i, args => st.inputs i = some args.down
  | .thaw fid _, args => st.frozens fid = some args.down

/-- The session part of the leave state: the post state of a returning session call. -/
noncomputable def m6SessionLeaveState (st : HostStateM6) (c : Call) (args : SessionArgs c) (ret : CallReturn c)
    (out : SessionWriteback c args ret) : Option HostStateM6 :=
  match c, args, ret, out with
  | .newInput _, _, retId, inp' => if retId = st.nextInputId then some (st.allocInput inp') else none
  | .inspect _ _, _, _, _ => some st
  | .checkpoint iid, _, .Ok tid, (inp', .Ok cp) =>
      if tid = (st.nextTokenEvent, 0) then some ((st.updateInput iid inp').allocToken cp) else none
  | .checkpoint iid, _, .Err e₁, (inp', .Err e₂) => if e₁ = e₂ then some (st.updateInput iid inp') else none
  | .checkpoint _, _, _, _ => none
  | .commitCp iid _, _, _, inp' => some (st.updateInput iid inp')
  | .rollbackCp iid tid, _, _, inp' => some ((st.updateInput iid inp').dropToken tid)
  | .strName iid _ _, _, _, inp' | .numName iid _ _, _, _, inp' | .level iid _, _, _, inp'
  | .node iid _, _, _, inp' | .declare iid _, _, _, inp' | .flush iid, _, _, inp'
  | .whnfUnder iid _ _ _, _, _, inp' | .inferUnder iid _ _ _, _, _, inp' | .defEqUnder iid _ _ _ _, _, _, inp'
  | .viewOp iid _, _, _, inp' | .releaseMem iid, _, _, inp' | .takeRelease iid, _, _, inp' =>
      some (st.updateInput iid inp')

/-- The session part of the retained frame: the session handles resolve to `args`, and `post` is the leave state. -/
def RetainedSessionM6 (c : Call) (pre : HostStateM6) (ret : CallReturn c) (post : HostStateM6)
    (args : SessionArgs c) (out : SessionWriteback c args ret) : Prop :=
  sessionArgsAtM6 pre c = some args ∧ m6SessionLeaveState pre c args ret out = some post

/-- The post state of a returning bootstrap load. -/
noncomputable def loadLeaveState (st : HostStateM6) (ret : core.result.Result InputId IoError)
    (raw : core.result.Result parse.Input IoError) : Option HostStateM6 :=
  match ret, raw with
  | .Ok j, .Ok inp' => if j = st.nextInputId then some (st.allocInput inp') else none
  | .Err e, .Err e' => if e = e' then some st else none
  | _, _ => none

/-- The post state of a returning M6 call, or `none` when its return disagrees with the kernel's raw result. -/
noncomputable def m6LeaveState (st : HostStateM6) (c : CallM6) (args : ArgsM6 c) (ret : CallReturnM6 c)
    (out : WritebackM6 c args ret) : Option HostStateM6 :=
  match c, args, ret, out with
  | .session c, args, ret, out => m6SessionLeaveState st c args.down ret out
  | .newRoot _, _, ret, inp' => if ret = st.nextInputId then some (st.allocInput inp') else none
  | .thaw .., _, ret, inp' => if ret = st.nextInputId then some (st.allocInput inp') else none
  | .nameNativeModule iid .., _, _, inp' => some (st.updateInput iid inp')
  | .enterRootView iid .., _, _, inp' => some (st.updateInput iid inp')
  | .beginModuleArtifact iid _, _, ret, (inp', raw) =>
      match ret, raw with
      | .Ok m, .Ok cp => if m = st.nextModToken then some ((st.updateInput iid inp').allocModToken cp) else none
      | .Err e, .Err e' => if e = e' then some (st.updateInput iid inp') else none
      | _, _ => none
  | .commitModuleArtifact iid cp .., _, ret, (inp', raw) =>
      let post := (st.updateInput iid inp').dropModToken cp
      match ret, raw with
      | .Ok (bs, h), .Ok sec =>
          if bs = bytesOfU8List sec.bytes.val ∧ h = digestOfArray sec.hash then some post else none
      | .Err e, .Err e' => if e = e' then some post else none
      | _, _ => none
  | .rollbackModuleArtifact iid cp, _, _, inp' => some ((st.updateInput iid inp').dropModToken cp)
  | .importModuleArtifact iid .., _, ret, (inp', raw) =>
      match ret, raw with
      | .Ok p, .Ok rp => if p = provenanceOfRaw rp then some (st.updateInput iid inp') else none
      | .Err e, .Err e' => if e = e' then some (st.updateInput iid inp') else none
      | _, _ => none
  | .writeBootstrap .., _, ret, raw =>
      match ret, raw with
      | .Ok _, .Ok () => some st
      | .Err e, .Err e' => if e = e' then some st else none
      | _, _ => none
  | .loadBootstrapMapped .., _, ret, raw => loadLeaveState st ret raw
  | .loadBootstrapMappedRoot .., _, ret, raw => loadLeaveState st ret raw
  | .freeze iid, _, ret, raw =>
      match ret, raw with
      | .Ok fid, .Ok fr => if fid = st.nextFrozenId then some ((st.dropInput iid).allocFrozen fr) else none
      | .Err e, .Err (e', inp') => if e = e' then some (st.updateInput iid inp') else none
      | _, _ => none

/-- The handle table after the caller drops a handle. -/
def m6DropState (st : HostStateM6) : DropM6 → HostStateM6
  | .input iid => st.dropInput iid
  | .token tid => st.dropToken tid
  | .modToken m => st.dropModToken m
  | .frozen fid => { st with frozens := setFnM6 st.frozens fid none }

/-- `PublicOps` for the M6 ABI. -/
noncomputable def m6PublicOps (p : Nat) : PublicOps m6ABI p where
  enter _ _ _ c args st := if m6ArgsAt st c args then some st else none
  leave _ _ c args ret out st := m6LeaveState st c args ret out
  drop _ _ d st := some (m6DropState st d)

/-- A returning M6 call's frame: its handles resolve to `args` in `pre`, and `post` is its leave state. -/
def RetainedFrameM6 (ev : CallEventM6) (args : ArgsM6 ev.call) (out : WritebackM6 ev.call args ev.ret) : Prop :=
  m6ArgsAt ev.pre ev.call args ∧ m6LeaveState ev.pre ev.call args ev.ret out = some ev.post

/-- The handles an M6 call resolves at entry depend only on its receiver's input, plus the non-input handles. -/
theorem receiverAccessM6_argsAt (st : HostStateM6) (c : CallM6) (args : ArgsM6 c) :
    m6ArgsAt st c args ↔
      m6ArgsAt { st with inputs := fun j =>
        match receiverAccessM6 c with
        | .none => none
        | .shared i | .exclusive i => if j = i then st.inputs i else none } c args := by
  cases c with
  | session sc => cases sc <;> simp [m6ArgsAt, sessionArgsAtM6, receiverAccessM6, receiverAccess]
  | _ => simp [m6ArgsAt, receiverAccessM6]

/-! ### Aliasing discipline at the public boundary -/

/-- Update the open public activations on one log label. -/
def openPublicStepM6 {p : Nat} (openActs : List (Activation p × ReceiverAccess)) (l : Label m6ABI p) :
    List (Activation p × ReceiverAccess) :=
  match l.observation with
  | .enterABI c _ => (l.activation, receiverAccessM6 c) :: openActs
  | .leaveABI _ _ _ _ => openActs.filter fun x => decide (x.1 ≠ l.activation)
  | _ => openActs

/-- The public activations entered in `log` and not yet left, with the receiver each borrows. -/
def OpenPublicM6 {p : Nat} (log : List (Label m6ABI p)) : List (Activation p × ReceiverAccess) :=
  log.foldl openPublicStepM6 ([] : List _)

/-- Rust's aliasing discipline: at most one live public activation per lane; on each input either one exclusive
borrow or any number of shared ones; no caller drop of a borrowed input. -/
def DisjointLivePublicM6 {p : Nat} (log : List (Label m6ABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .enterABI c args →
      (∀ t' a', (⟨l.activation.lane, t'⟩, a') ∉ OpenPublicM6 pre) ∧
      match receiverAccessM6 c with
      | .none => True
      | .shared id => ∀ act', (act', .exclusive id) ∉ OpenPublicM6 pre
      | .exclusive id =>
          ∀ act', (act', .exclusive id) ∉ OpenPublicM6 pre ∧ (act', .shared id) ∉ OpenPublicM6 pre) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ id, l.observation = .dropPublic (.input id) →
      ∀ act', (act', .exclusive id) ∉ OpenPublicM6 pre ∧ (act', .shared id) ∉ OpenPublicM6 pre)

/-- Each return closes its own activation's entry on the same lane, with no public label of that activation
between them. -/
def PublicWellBracketedM6 {p : Nat} (log : List (Label m6ABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args ret out, l.observation = .leaveABI c args ret out →
      (l.activation, receiverAccessM6 c) ∈ OpenPublicM6 pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false) ∧
  (∀ pre l, pre ++ [l] <+: log → l.isABI = true →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.activation.ticket = l.activation.ticket →
      l'.activation.lane = l.activation.lane)

/-! ### The runtime and the execution predicate -/

/-- One process's replayed log over the M6 ABI, from a process start, running the extracted code. -/
structure ConcurrentRuntimeM6 where
  p : Nat
  code : CodeTable m6ABI
  atom : AtomicExecution p
  base : Resources code p
  now : Resources code p
  log : List (Label m6ABI p)
  replay : BoundaryReplay (m6PublicOps p) atom ([] : List _) base log now
  start : ProcessStart base HostStateM6.empty
  pinned : CodePinned code m6EntryCode
  disjoint : DisjointLivePublicM6 log
  bracketed : PublicWellBracketedM6 log

/-- The `(call, return)` pairs of `log`'s returns, in order. -/
def projectLeaveReturnsM6 {p : Nat} (log : List (Label m6ABI p)) : List ((c : CallM6) × CallReturnM6 c) :=
  log.filterMap fun l =>
    match l.observation with
    | .leaveABI c _ ret _ => some ⟨c, ret⟩
    | _ => none

/-- `bytes` is the content of the inode that `owner`'s last `fsRename` in `inner` bound to `dest`, read in the
files at that rename's return; `front` is the log before `inner`. -/
def RenamedContentM6 (σ : ConcurrentRuntimeM6) (owner : Activation σ.p) (front inner : List (Label m6ABI σ.p))
    (dest : std.path.Path) (bytes : List UInt8) : Prop :=
  ∃ (before after : List (Label m6ABI σ.p)) (src : std.path.PathBuf) (ticket : Nat) (r : Resources σ.code σ.p)
    (i : Nat) (content : List U8),
    inner = before ++ ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩ :: after ∧
    (∀ l ∈ after, l.activation = owner → ∀ reply, l.observation = .returnSite reply → reply.site ≠ .fsRename) ∧
    BoundaryReplay (m6PublicOps σ.p) σ.atom ([] : List _) σ.base
      (front ++ before ++ [⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩]) r ∧
    r.cells.files.paths dest.bytes = some i ∧ r.cells.files.inodes i = some content ∧
    bytes = bytesOfU8List content

/-- The call events `pref` are the returns of `σ.log` in order: each one's pre state is the previous post state
after the caller's drops, its entry and return are a bracketed pair of one activation in the log, its frame is
retained, and an `Ok` `writeBootstrap` returns the content its own rename bound to the destination. -/
def ExecToConcurrentM6 (b : BuildIdentity) (pref : List CallEventM6) (σ : ConcurrentRuntimeM6) : Prop :=
  b.kernel = extractedImage ∧
  pref.map (fun ev => (⟨ev.call, ev.ret⟩ : (c : CallM6) × CallReturnM6 c)) = projectLeaveReturnsM6 σ.log ∧
  ∀ (k : Nat) (hk : k < pref.length),
    let ev := pref[k]'hk
    ev.pre = ev.hostObs.apply (endStateM6 (pref.take k)) ∧
    ∃ (owner : Activation σ.p) (prior inner later : List (Label m6ABI σ.p))
      (args : ArgsM6 ev.call) (out : WritebackM6 ev.call args ev.ret),
      σ.log = prior ++ ⟨owner, .enterABI ev.call args⟩ ::
        (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later) ∧
      (projectLeaveReturnsM6 (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner)).length = k ∧
      RetainedFrameM6 ev args out ∧
      ∀ iid path secs tc bytes, (⟨ev.call, ev.ret⟩ : EventM6) = ⟨.writeBootstrap iid path secs tc, .Ok bytes⟩ →
        RenamedContentM6 σ owner (prior ++ [⟨owner, .enterABI ev.call args⟩]) inner (pathOfString path) bytes

end Layered.Stateful
