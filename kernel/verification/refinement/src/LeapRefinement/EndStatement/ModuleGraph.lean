module

public import LeapRefinement.EndStatement.ModuleCalls
import LeapRefinement.Fixpoint

/-! # Returned calls in the module restriction of the end alphabet -/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel
open ModuleWire (Digest Provenance WireBytes)

inductive EndCall (LaterOp : Type → Type) where
  | session (call : Call)
  | moduleOp {α : Type} (op : ModuleOp α)
  | later {α : Type} (op : LaterOp α)

abbrev EndCall.Return {LaterOp : Type → Type} : EndCall LaterOp → Type
  | .session call => CallReturn call
  | .moduleOp (α := α) _ | .later (α := α) _ => α

def ModuleCall {LaterOp : Type → Type} : EndCall LaterOp → Prop
  | .session _ | .moduleOp _ => True
  | .later _ => False

def EndCall.entry {LaterOp : Type → Type} : EndCall LaterOp → Option AbiEntry
  | .session call => some call.entry
  | .moduleOp op => some op.entry
  | .later _ => none

def abiByte (byte : UInt8) : U8 :=
  UScalar.ofNatCore byte.toNat byte.toBitVec.isLt

def abiSlice {α : Type} (xs : List α) (size : xs.length ≤ Usize.max) : Slice α :=
  Slice.from xs size

def abiBytes (bytes : WireBytes) (size : bytes.length ≤ Usize.max) : Slice U8 :=
  abiSlice (bytes.map abiByte) (by simpa only [List.length_map] using size)

def abiDigest (hash : Digest) : Array U8 32#usize :=
  Array.from (hash.toArray.toList.map abiByte) (by simp)

def digestAtReturn (hash : Array U8 32#usize) : Digest :=
  ⟨(hash.val.map (fun b => UInt8.ofNat b.val)).toArray, by simp⟩

def bytesAtReturn (bytes : alloc.vec.Vec U8) : WireBytes :=
  bytes.val.map (fun b => UInt8.ofNat b.val)

def abiProvenance : Provenance → parse.artifact.manifest.Provenance
  | .source => .Source
  | .standIn => .StandIn
  | .stockBootstrap => .StockBootstrap

def provenanceAtReturn : parse.artifact.manifest.Provenance → Provenance
  | .Source => .source
  | .StandIn => .standIn
  | .StockBootstrap => .stockBootstrap

def ModuleArg.abi (arg : ModuleArg) (nameFits : arg.name.toUTF8.size ≤ Usize.max)
    (importsFit : arg.imports.length ≤ Usize.max) (maskFits : arg.partialAxioms.length ≤ Usize.max) :
    parse.artifact.Module where
  index := arg.index
  «name» := stringToStr arg.name nameFits
  toolchain := abiDigest arg.toolchain
  imports := abiSlice (arg.imports.map (fun (i, hash) => ⟨i, abiDigest hash⟩))
    (by simpa only [List.length_map] using importsFit)
  partial_axioms := abiSlice arg.partialAxioms maskFits

def ModuleArg.AtABI (arg : ModuleArg) (raw : parse.artifact.Module) : Prop :=
  ∃ nameFits importsFit maskFits, raw = arg.abi nameFits importsFit maskFits

/-- An active mark has an allocation event and a slot in that event, as well
as the owner value used by the extracted checkpoint operations. -/
structure ActiveMark where
  id : TokenId
  owner : U64

/-- Select the existing suffix whose top is the returned transaction. The
physical stack is stored with its innermost mark first. -/
def survivingMarks (marks : List ActiveMark) : Option U64 → List ActiveMark
  | none => []
  | some owner => marks.dropWhile (fun mark => mark.owner != owner)

structure ProductReturn where
  input : InputId
  pair : TokenId
  arg : ModuleArg
  tag : Provenance
  bytes : WireBytes
  digest : Digest

structure AcquisitionReturn where
  input : InputId
  arg : ModuleArg
  bytes : WireBytes
  expected : Digest
  tag : Provenance

structure EndHostState where
  inputs : InputId → Option parse.Input
  tokens : TokenId → Option parse.transaction.Checkpoint
  pairs : TokenId → Option parse.artifact.ModuleCheckpoint
  marks : InputId → List ActiveMark
  products : Nat → Option ProductReturn
  limits : ThreadLimits

def EndHostState.empty : EndHostState where
  inputs := fun _ => none
  tokens := fun _ => none
  pairs := fun _ => none
  marks := fun _ => []
  products := fun _ => none
  limits := HostState.empty.limits

structure EndHostObs where
  droppedInputs : List InputId
  droppedTokens : List TokenId
  droppedPairs : List TokenId
  limitsBefore : ThreadLimits
  installedDelta : List (U32 × env.Decl)
  removedKeys : List U32

structure EndEvent (LaterOp : Type → Type) where
  index : Nat
  call : EndCall LaterOp
  pre : EndHostState
  ret : call.Return
  post : EndHostState
  hostObs : EndHostObs

def setHostEntry {α : Type} [DecidableEq α] {β : Type}
    (f : α → β) (key : α) (value : β) : α → β :=
  fun k => if k = key then value else f k

def EndHostObs.applyDrops (obs : EndHostObs) (st : EndHostState) : EndHostState :=
  { st with
    inputs := fun i => if i ∈ obs.droppedInputs then none else st.inputs i
    marks := fun i => if i ∈ obs.droppedInputs then [] else st.marks i
    tokens := fun t => if t ∈ obs.droppedTokens then none else st.tokens t
    pairs := fun t => if t ∈ obs.droppedPairs then none else st.pairs t
    limits := obs.limitsBefore }

def EndHostObs.session {call : Call} (obs : EndHostObs) : HostObs call where
  droppedInputs := obs.droppedInputs
  droppedTokens := obs.droppedTokens
  limitsBefore := obs.limitsBefore
  installedDelta := obs.installedDelta
  removedKeys := obs.removedKeys

def EndHostState.session (st : EndHostState) (inputAllocation tokenAllocation : Nat) : HostState where
  inputs := st.inputs
  nextInputId := inputAllocation
  tokens := st.tokens
  nextTokenEvent := tokenAllocation
  activeOwnerIds := fun i => (st.marks i).map (fun mark => mark.id.1)
  tokenOwnerIds := fun t => (st.tokens t).map (fun _ => t.1)
  limits := st.limits

def inputAllocationAfter (index : Nat) (call : Call) : Nat :=
  match call with
  | .newInput _ => index + 1
  | _ => index

def tokenAllocationAfter (index : Nat) (call : Call) : CallReturn call → Nat :=
  match call with
  | .checkpoint _ => fun
    | .Ok _ => index + 1
    | .Err _ => index
  | _ => fun _ => index

def sessionMarks (pre post : EndHostState) (call : Call) (ret : CallReturn call) : Prop :=
  match call, ret with
  | .checkpoint i, .Ok id =>
    ∃ cp, post.tokens id = some cp ∧
      post.marks = setHostEntry pre.marks i (⟨id, cp.owner⟩ :: pre.marks i)
  | .commitCp i _, .Ok () | .rollbackCp i _, .Ok () =>
    post.marks = setHostEntry pre.marks i (pre.marks i).tail
  | _, _ => post.marks = pre.marks

def sessionEventAt (index : Nat) (call : Call) (ret : CallReturn call)
    (pre post : EndHostState) (obs : EndHostObs) : CallEvent :=
  ⟨call, pre.session index index, ret,
    post.session (inputAllocationAfter index call) (tokenAllocationAfter index call ret),
    obs.session⟩

def sessionGraphAt (b : BuildIdentity) (st : EndHostState) (index : Nat)
    (call : Call) (ret : CallReturn call) (pre post : EndHostState) (obs : EndHostObs) : Prop :=
  StepPinned b (st.session index index) (sessionEventAt index call ret pre post obs) ∧
  sessionMarks pre post call ret ∧ post.pairs = pre.pairs ∧ post.products = pre.products

def EndHostState.setInput (pre : EndHostState) (i : InputId) (input : parse.Input)
    (marks : List ActiveMark) : EndHostState :=
  { pre with inputs := setHostEntry pre.inputs i (some input), marks := setHostEntry pre.marks i marks }

def ModuleDelta (obs : EndHostObs) (input after : parse.Input) : Prop :=
  MapDeltaMatches input.env.decls after.env.decls obs.installedDelta obs.removedKeys

def mutateAt {α : Type} (pre post : EndHostState) (i : InputId) (ret : α)
    (obs : EndHostObs) (run : parse.Input → Result (α × parse.Input)) : Prop :=
  ∃ input after, pre.inputs i = some input ∧ run input = .ok (ret, after) ∧
    ModuleDelta obs input after ∧ post = pre.setInput i after (survivingMarks (pre.marks i) after.transaction)

def beginAt (pre post : EndHostState) (index : Nat) (i : InputId)
    (arg : parse.artifact.Module) (ret : core.result.Result TokenId KernelError)
    (obs : EndHostObs) : Prop :=
  ∃ input after raw, pre.inputs i = some input ∧
    parse.artifact.Input.begin_module_artifact input arg = .ok (raw, after) ∧
    ModuleDelta obs input after ∧
    match raw with
    | .Err error =>
      ret = .Err error ∧
      post = pre.setInput i after (survivingMarks (pre.marks i) after.transaction)
    | .Ok pair =>
      let id := (index, 0)
      let marks := ⟨(index, 1), pair.module.owner⟩ :: ⟨id, pair.publication.owner⟩ :: pre.marks i
      ret = .Ok id ∧ post = { pre.setInput i after marks with pairs := setHostEntry pre.pairs id (some pair) }

def movePair {α β : Type} (pre post : EndHostState) (i : InputId) (id : TokenId)
    (ret : core.result.Result β KernelError) (obs : EndHostObs)
    (run : parse.Input → parse.artifact.ModuleCheckpoint → Result (core.result.Result α KernelError × parse.Input))
    (abi : α → β) (publish : α → (Nat → Option ProductReturn)) : Prop :=
  ∃ input pair raw after, pre.inputs i = some input ∧ pre.pairs id = some pair ∧
    run input pair = .ok (raw, after) ∧ ModuleDelta obs input after ∧
    let received := { pre.setInput i after (survivingMarks (pre.marks i) after.transaction) with
      pairs := setHostEntry pre.pairs id none }
    match raw with
    | .Err error => ret = .Err error ∧ post = received
    | .Ok value => ret = .Ok (abi value) ∧ post = { received with products := publish value }

def moduleGraphWith {LaterOp : Type → Type} (b : BuildIdentity)
    (commit : ArtifactCommit) (importSection : ArtifactImport)
    (st : EndHostState) (ev : EndEvent LaterOp) : Prop :=
  ev.pre = ev.hostObs.applyDrops st ∧
  match ev.call, ev.ret with
  | .session call, ret => sessionGraphAt b st ev.index call ret ev.pre ev.post ev.hostObs
  | .moduleOp (.newRoot threads), ret =>
    ∃ input, parse.Input.new_root threads = .ok input ∧ ret = ev.index ∧
      ev.post = ev.pre.setInput ev.index input []
  | .moduleOp (.nameNative i m text), ret =>
    ∃ fits, mutateAt ev.pre ev.post i ret ev.hostObs
      (fun input => parse.views.Input.name_native_module input m (stringToStr text fits))
  | .moduleOp (.enterRootView i m text parents mask), ret =>
    ∃ nameFits parentsFit maskFits, mutateAt ev.pre ev.post i ret ev.hostObs
      (fun input => parse.views.Input.enter_root_view input m (stringToStr text nameFits)
        (abiSlice parents parentsFit) (abiSlice mask maskFits))
  | .moduleOp (.beginArtifact i arg), ret =>
    ∃ raw, arg.AtABI raw ∧ beginAt ev.pre ev.post ev.index i raw ret ev.hostObs
  | .moduleOp (.commitArtifact i id arg tag), ret =>
    ∃ raw, arg.AtABI raw ∧
      movePair ev.pre ev.post i id ret ev.hostObs
        (fun input pair => commit input pair raw (abiProvenance tag))
        (fun sec => (bytesAtReturn sec.bytes, digestAtReturn sec.hash))
        (fun sec => setHostEntry ev.pre.products ev.index
          (some ⟨i, id, arg, tag, bytesAtReturn sec.bytes, digestAtReturn sec.hash⟩))
  | .moduleOp (.rollbackArtifact i id), ret =>
    movePair ev.pre ev.post i id ret ev.hostObs parse.artifact.Input.rollback_module_artifact (fun value => value)
      (fun _ => ev.pre.products)
  | .moduleOp (.importArtifact i arg bytes hash), ret =>
    ∃ raw fits, arg.AtABI raw ∧ mutateAt ev.pre ev.post i ret ev.hostObs (fun input => do
      let (verdict, after) ← importSection input raw (abiBytes bytes fits) (abiDigest hash)
      match verdict with
      | .Err error => .ok (.Err error, after)
      | .Ok tag => .ok (.Ok (provenanceAtReturn tag), after))
  | .later _, _ => False

def moduleGraph {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    (st : EndHostState) (ev : EndEvent LaterOp) : Prop :=
  moduleGraphWith b I.commit I.importSection st ev

theorem movePair.consumes {α β : Type} {pre post : EndHostState} {i : InputId} {id : TokenId}
    {ret : core.result.Result β KernelError} {obs : EndHostObs}
    {run : parse.Input → parse.artifact.ModuleCheckpoint → Result (core.result.Result α KernelError × parse.Input)}
    {abi : α → β} {publish : α → Nat → Option ProductReturn}
    (event : movePair pre post i id ret obs run abi publish) :
    post.pairs id = none ∧ ∀ other ≠ id, post.pairs other = pre.pairs other := by
  obtain ⟨_, _, raw, _, _, _, _, _, result⟩ := event
  cases raw <;> obtain ⟨_, rfl⟩ := result <;> refine ⟨by simp [setHostEntry], ?_⟩ <;>
    intro other unequal <;> simp [setHostEntry, unequal]

theorem moduleGraph_consumes_pair {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {st : EndHostState} {ev : EndEvent LaterOp} {α : Type}
    {op : ModuleOp α} {id : TokenId} (step : moduleGraph I st ev)
    (call : ev.call = .moduleOp op) (owned : op.consumedPair = some id) :
    ev.post.pairs id = none ∧ ∀ other ≠ id, ev.post.pairs other = ev.pre.pairs other := by
  rcases ev with ⟨_, event, _, _, _, _⟩
  change event = .moduleOp op at call
  cases call
  cases op <;> try cases owned
  case refl.commitArtifact.refl =>
    obtain ⟨_, _, _, run⟩ := step
    exact movePair.consumes run
  case refl.rollbackArtifact.refl =>
    exact movePair.consumes step.2

theorem moduleGraph_iff_public {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {rust : PublicArtifactOps b}
    (binding : ArtifactWrapperBinding rust I) (st : EndHostState) (ev : EndEvent LaterOp) :
    moduleGraph I st ev ↔ moduleGraphWith b rust.commitModuleArtifact rust.importModuleArtifact st ev := by
  rw [binding.1, binding.2.1]
  rfl

abbrev EndPrefix (LaterOp : Type → Type) := List (EndEvent LaterOp)

def EndPrefix.endState {LaterOp : Type → Type} (p : EndPrefix LaterOp) : EndHostState :=
  p.getLast?.elim EndHostState.empty EndEvent.post

def ModuleStep {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    (st : EndHostState) (ev : EndEvent LaterOp) : Prop :=
  b.kernel = extractedImage ∧ moduleGraph I st ev

inductive ModuleExec {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) : EndPrefix LaterOp → Prop where
  | nil : ModuleExec I []
  | snoc {p ev} : ModuleExec I p → ev.index = p.length →
      ModuleStep I p.endState ev → ModuleExec I (p ++ [ev])

def EndLiveEvent {LaterOp : Type → Type} (ev : EndEvent LaterOp) : Prop :=
  match ev.call, ev.ret with
  | .session call, ret =>
    LiveEvent (sessionEventAt ev.index call ret ev.pre ev.post ev.hostObs)
  | .moduleOp op, _ =>
    (∀ i, op.receiver = some i → (ev.pre.inputs i).isSome) ∧
      ∀ id, op.consumedPair = some id → (ev.pre.pairs id).isSome
  | .later _, _ => False

def EndLive {LaterOp : Type → Type} (p : EndPrefix LaterOp) : Prop :=
  ∀ ev ∈ p, EndLiveEvent ev

def EndEvent.product {LaterOp : Type → Type} (ev : EndEvent LaterOp) : Option ProductReturn :=
  match ev.call, ev.ret with
  | .moduleOp (.commitArtifact i id arg tag), .Ok (bytes, hash) => some ⟨i, id, arg, tag, bytes, hash⟩
  | _, _ => none

def EndEvent.acquisition {LaterOp : Type → Type} (ev : EndEvent LaterOp) : Option AcquisitionReturn :=
  match ev.call, ev.ret with
  | .moduleOp (.importArtifact i arg bytes hash), .Ok tag => some ⟨i, arg, bytes, hash, tag⟩
  | _, _ => none

theorem moduleGraph.products {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {st : EndHostState} {ev : EndEvent LaterOp} (step : moduleGraph I st ev) :
    ev.post.products = match ev.product with
      | none => st.products
      | some value => setHostEntry st.products ev.index (some value) := by
  obtain ⟨index, call, pre, ret, post, obs⟩ := ev
  obtain ⟨drop, run⟩ := step
  have preserved := congrArg EndHostState.products drop
  change pre.products = st.products at preserved
  cases call with
  | session call => exact run.2.2.2.trans preserved
  | later _ => exact False.elim run
  | moduleOp op =>
    cases op <;> dsimp only [moduleGraphWith, mutateAt, beginAt, movePair] at run
    case newRoot =>
      obtain ⟨_, _, _, updated⟩ := run
      exact (congrArg EndHostState.products updated).trans preserved
    case nameNative =>
      obtain ⟨_, _, _, _, _, _, updated⟩ := run
      exact (congrArg EndHostState.products updated).trans preserved
    case enterRootView =>
      obtain ⟨_, _, _, _, _, _, _, _, updated⟩ := run
      exact (congrArg EndHostState.products updated).trans preserved
    case importArtifact =>
      obtain ⟨_, _, _, _, _, _, _, _, updated⟩ := run
      exact (congrArg EndHostState.products updated).trans preserved
    case beginArtifact =>
      obtain ⟨_, _, _, _, raw, _, _, _, result⟩ := run
      cases raw <;> exact (congrArg EndHostState.products result.2).trans preserved
    case rollbackArtifact =>
      obtain ⟨_, _, raw, _, _, _, _, _, result⟩ := run
      cases raw <;> exact (congrArg EndHostState.products result.2).trans preserved
    case commitArtifact =>
      obtain ⟨_, _, _, _, raw, _, _, _, _, _, result⟩ := run
      cases raw with
      | Err _ =>
        rw [result.1]
        exact (congrArg EndHostState.products result.2).trans preserved
      | Ok _ =>
        rw [result.1]
        simp only [EndEvent.product]
        exact (congrArg EndHostState.products result.2).trans (by rw [preserved])

/-- The product table is exactly the successful commits at their creation
indices, including products whose producing input has since been dropped. -/
theorem ModuleExec.products_eq {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {p : EndPrefix LaterOp} (run : ModuleExec I p) (index : Nat) :
    p.endState.products index = p[index]?.bind EndEvent.product := by
  induction run with
  | nil => rfl
  | @snoc p ev _ atIndex step ih =>
    have endAt : (p ++ [ev]).endState = ev.post := by simp [EndPrefix.endState]
    rw [endAt, moduleGraph.products step.2]
    by_cases earlier : index < p.length
    · rw [List.getElem?_append_left earlier]
      have different : index ≠ ev.index := by omega
      cases ev.product <;> simp [setHostEntry, different, ih]
    · have outside := Nat.le_of_not_gt earlier
      rw [List.getElem?_append_right outside, List.getElem?_singleton]
      have missing : p[index]? = none := List.getElem?_eq_none_iff.mpr outside
      have empty : p.endState.products index = none := by simp [ih, missing]
      by_cases last : index = p.length
      · subst index
        cases found : ev.product <;> simp [setHostEntry, atIndex, empty, found]
      · have different : index ≠ ev.index := by omega
        have beyond : index - p.length ≠ 0 := by omega
        cases ev.product <;> simp [setHostEntry, different, beyond, empty]

structure Product {LaterOp : Type → Type} (p : EndPrefix LaterOp) where
  event : Fin p.length
  value : ProductReturn
  returned : p[event].product = some value

structure Acq {LaterOp : Type → Type} (p : EndPrefix LaterOp) where
  event : Fin p.length
  value : AcquisitionReturn
  returned : p[event].acquisition = some value

theorem Product.retained {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p) :
    p.endState.products w.event = some w.value := by
  rw [run.products_eq, List.getElem?_eq_getElem w.event.isLt, Option.bind_some]
  exact w.returned

def Product.before {LaterOp : Type → Type} {p : EndPrefix LaterOp} (w : Product p) :
    Option parse.Input :=
  p[w.event].pre.inputs w.value.input

def Product.after {LaterOp : Type → Type} {p : EndPrefix LaterOp} (w : Product p) :
    Option parse.Input :=
  p[w.event].post.inputs w.value.input

def Acq.before {LaterOp : Type → Type} {p : EndPrefix LaterOp} (a : Acq p) :
    Option parse.Input :=
  p[a.event].pre.inputs a.value.input

def Acq.after {LaterOp : Type → Type} {p : EndPrefix LaterOp} (a : Acq p) :
    Option parse.Input :=
  p[a.event].post.inputs a.value.input

theorem ModuleExec.mem_step {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {p : EndPrefix LaterOp} (run : ModuleExec I p) {ev : EndEvent LaterOp} (mem : ev ∈ p) :
    ∃ st, ModuleStep I st ev := by
  induction run with
  | nil => simp at mem
  | snoc _ _ step ih =>
    rcases List.mem_append.mp mem with prior | last
    · exact ih prior
    · simp only [List.mem_singleton] at last
      subst ev
      exact ⟨_, step⟩

/-- Invert a successful product event down to the publication guard and
the generic writer on the original arguments. -/
theorem Product.commit_at {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p) :
    ∃ before after pair module sec,
      w.before = some before ∧ w.after = some after ∧
      p[w.event].pre.pairs w.value.pair = some pair ∧ w.value.arg.AtABI module ∧
      parse.Input.ensure_publishes before = .ok (.Ok ()) ∧
      parse.artifact.Input.commit_hashed_artifact I.dictionary before pair module
        (abiProvenance w.value.tag) I.hasher = .ok (.Ok sec, after) ∧
      w.value.bytes = bytesAtReturn sec.bytes ∧ w.value.digest = digestAtReturn sec.hash ∧
      p[w.event].post.pairs w.value.pair = none ∧
      p[w.event].post.products p[w.event].index = some w.value ∧
      p[w.event].post.inputs = setHostEntry p[w.event].pre.inputs w.value.input (some after) := by
  obtain ⟨st, _, graph⟩ := run.mem_step (List.getElem_mem (h := w.event.isLt))
  have returned := w.returned
  simp only [Product.before, Product.after]
  generalize p[w.event] = ev at returned graph ⊢
  rcases ev with ⟨index, call, pre, ret, post, obs⟩
  cases call <;> try (change none = some _ at returned; cases returned)
  case moduleOp op =>
    cases op <;> try (change none = some _ at returned; cases returned)
    case commitArtifact i id arg tag =>
      cases ret with
      | Err _ => change none = some _ at returned; cases returned
      | Ok data =>
        obtain ⟨bytes, digest⟩ := data
        change some (⟨i, id, arg, tag, bytes, digest⟩ : ProductReturn) = some w.value at returned
        have returned := Option.some.inj returned
        dsimp only [moduleGraph, moduleGraphWith, movePair] at graph
        obtain ⟨_, raw, argAt, input, pair, verdict, after, inputAt, pairAt, callAt, _, final⟩ := graph
        cases verdict with
        | Err _ => exact nomatch final.1
        | Ok sec =>
          obtain ⟨out, rfl⟩ := final
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj out)
          obtain ⟨guard, written⟩ := ArtifactInterpretation.commit_success_iff.mp callAt
          simp only [← returned]
          refine ⟨input, after, pair, raw, sec, inputAt, ?_, pairAt, argAt, guard, written, rfl, rfl, ?_, ?_, rfl⟩ <;>
            simp [EndHostState.setInput, setHostEntry]

/-- Invert a successful acquisition event with its original bytes and hash. -/
theorem Acq.import_at {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p) :
    ∃ before after module fits tag,
      a.before = some before ∧ a.after = some after ∧ a.value.arg.AtABI module ∧
      parse.artifact.Input.import_hashed_artifact I.dictionary before module
        (abiBytes a.value.bytes fits) (abiDigest a.value.expected) I.hasher = .ok (.Ok tag, after) ∧
      a.value.tag = provenanceAtReturn tag ∧
      p[a.event].post.inputs = setHostEntry p[a.event].pre.inputs a.value.input (some after) := by
  obtain ⟨st, _, graph⟩ := run.mem_step (List.getElem_mem (h := a.event.isLt))
  have returned := a.returned
  simp only [Acq.before, Acq.after]
  generalize p[a.event] = ev at returned graph ⊢
  rcases ev with ⟨index, call, pre, ret, post, obs⟩
  cases call <;> try (change none = some _ at returned; cases returned)
  case moduleOp op =>
    cases op <;> try (change none = some _ at returned; cases returned)
    case importArtifact i arg bytes expected =>
      cases ret with
      | Err _ => change none = some _ at returned; cases returned
      | Ok tag =>
        change some (⟨i, arg, bytes, expected, tag⟩ : AcquisitionReturn) = some a.value at returned
        have returned := Option.some.inj returned
        dsimp only [moduleGraph, moduleGraphWith, mutateAt] at graph
        obtain ⟨_, raw, fits, argAt, input, after, inputAt, callAt, _, rfl⟩ := graph
        obtain ⟨⟨verdict, returnedInput⟩, called, result⟩ :=
          Leap.Refinement.Fixpoint.bind_eq_ok callAt
        cases verdict with
        | Err _ => exact nomatch congrArg Prod.fst (Result.ok_injective result)
        | Ok rawTag =>
          obtain ⟨tagAt, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
          simp only [← returned]
          exact ⟨input, returnedInput, raw, fits, rawTag, inputAt, by simp [EndHostState.setInput, setHostEntry],
            argAt, called, core.result.Result.Ok.inj tagAt.symm, rfl⟩

end Leap.EndStatement
