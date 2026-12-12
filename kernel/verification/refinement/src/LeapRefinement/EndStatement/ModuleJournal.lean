module

public import LeapRefinement.EndStatement.ModuleGraph
public import LeapRefinement.EndStatement.Journal

/-!
# The module journal

`ideas/kernel-soundness/module-interface.md`, "In the module case of `scan`" (the `advance` table and the journal
equations below it), with the amendments A1 and A5 of the module telescope.

**Representation.** The module journal runs the session journal of `EndStatement/Journal.lean` unchanged: every
session call advances an M1 `Journal` by M1's `advance` on the session projection of the event. Beside it each
input keeps the imported segments of its history in order, and each saved mark records how many segments its input
had and the input's module view data when it was saved. An M1 cut of an input is read relative to its segments
(`interpret`): with none it is the session history itself; otherwise it is the last segment's import followed by
the records the cut settled above its root. An import settles the opening flush, pushes a segment and resets the
input's M1 cut to `fresh`; a rollback to a saved mark restores the segment count and view data recorded at that
mark, so a rollback taken across an import drops the imported segment and the module it registered.

M1's `advance` only builds and restores cuts structurally (`.fresh`, `appendSubmitted`, a frame's saved `cut`); no
session transition evaluates the meaning of a cut, so reading its cuts relative to the segments changes no session
case.

**Observations.** `ModuleObs` is parallel to M1's `Obs`: every `Obs` constructor carrying a cut carries a
`ModuleHistory` here, and each docstring names its counterpart. An observation is interpreted when it is emitted,
at the segments in force after its event, and is not reinterpreted later.

Kernel sites are at pin `f7b82d7bdb`.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel ModuleWire

/-- The module view data of an input: registry, owners, routes, masks, active module and generation. -/
abbrev ViewData := parse.views.ModuleViews

/-- An import's acquisition: the event, the receiver, the module argument, the exact bytes and digest passed, the
returned provenance tag, the row delta its replay installed, and the receiver's view data after the import, which the
fold takes from the post input as `refresh` does. A history reads only the imported module's registry entry and the
members' displays from `views`. -/
structure AcquisitionRecord where
  event : Nat
  input : InputId
  arg : ModuleArg
  bytes : WireBytes
  digest : Digest
  tag : Provenance
  delta : RowDelta
  views : ViewData

/-- The registry entry of module `index` in the view data `views` (`views.artifacts`, which a commit and an import insert at `module.index`, `artifact/mod.rs:281,336`). -/
noncomputable def registryEntry (views : ViewData) (index : U32) : Option parse.artifact.Installed := by
  classical
  exact if h : ∃ e, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) MapRecord.record views.artifacts index = .ok (some e) then some (Classical.choose h) else none

/-- The declaration key at position `i` of an installed module's registered declaration table. -/
noncomputable def registeredKey (e : parse.artifact.Installed) (i : Nat) : Option U32 := by
  classical
  exact if h : ∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (k : U32),
      parse.artifact.InstalledRows.get e.rows .Declarations (UScalar.ofNatCore (ty := .Usize) i hi) = .ok (some k)
    then some (Classical.choose (Classical.choose_spec h)) else none

/-- The installed rows `rows` of an import of module `index` in directory order: at each position of the module's
registered declaration table (`InstalledRows`, written in directory order by `InstalledRows::from_owned`,
`artifact/mod.rs:72-88`), the row of `rows` at that key. The replay installs every directory member at a key not
declared before (`artifact/decls.rs:350`, `env.rs:662`), in directory order (`artifact/decls.rs:736-741`), so on a
successful import this is a rearrangement of `rows`; the import's physical clause states it. -/
noncomputable def orderedRows (views : ViewData) (index : U32) (rows : List (U32 × Kernel.env.Decl)) :
    List (U32 × Kernel.env.Decl) :=
  match registryEntry views index with
  | none => []
  | some e => (List.range rows.length).filterMap fun i =>
    (registeredKey e i).bind fun k => rows.find? (·.1 = k)

/-- The rows an acquisition installed, in directory order. -/
noncomputable def AcquisitionRecord.orderedRows (a : AcquisitionRecord) : List (U32 × Kernel.env.Decl) :=
  Leap.EndStatement.orderedRows a.views a.arg.index a.delta.rows

/-- A module history: a session history, or an import above a predecessor history followed by the submissions
settled after it. -/
inductive ModuleHistory where
  | base (h : HistoryCut)
  | imported (pred : ModuleHistory) (acquisition : AcquisitionRecord) (suffix : List SubmittedRecord)

/-- The records a session cut settled above its root, in order. -/
def HistoryCut.records : HistoryCut → List SubmittedRecord
  | .fresh _ => []
  | .snoc prev r => prev.records ++ [r]

/-- An imported segment of an input's history: the history it was imported above and its acquisition. -/
structure Segment where
  pred : ModuleHistory
  acquisition : AcquisitionRecord

/-- An M1 cut read relative to the input's imported segments. -/
def interpret (segments : List Segment) (h : HistoryCut) : ModuleHistory :=
  match segments.getLast? with
  | none => .base h
  | some s => .imported s.pred s.acquisition h.records

/-- What a saved mark records beside its M1 frame: its input's segment count and module view data. -/
structure SavedMark where
  segments : Nat
  views : ViewData

/-- A module observation. -/
inductive ModuleObs (LaterOp : Type → Type) where
  /-- `Obs.boundary`, at a session call. -/
  | sessionBoundary (eventIdx : Nat) (ev : CallEvent)
  /-- The boundary of a module call. -/
  | moduleBoundary (eventIdx : Nat) (ev : EndEvent LaterOp)
  /-- `Obs.currentState`. -/
  | currentState (eventIdx : Nat) (iid : InputId) (H : ModuleHistory) (Q : List SubmittedRecord)
      (failed : Bool) (arenas : CapturedArenas) (installedKeys : List InstalledEntry)
  /-- `Obs.savedFrame`, with the frame's cut read at the segments of its mark. -/
  | savedFrame (eventIdx : Nat) (iid : InputId) (frame : FrameState) (cut : ModuleHistory)
  /-- `Obs.settledState`. -/
  | settledState (eventIdx : Nat) (iid : InputId) (H : ModuleHistory) (arenas : CapturedArenas)
  /-- `Obs.retainedPrefix`. -/
  | retainedPrefix (eventIdx : Nat) (iid : InputId) (H : ModuleHistory) (arenas : CapturedArenas)
  /-- `Obs.freshReceipt`. -/
  | freshReceipt (eventIdx : Nat) (iid : InputId) (settledBase predecessor : ModuleHistory) (sub : SubmittedRecord)
  /-- `Obs.duplicateReceipt`. -/
  | duplicateReceipt (eventIdx : Nat) (iid : InputId) (H : ModuleHistory) (Q : List SubmittedRecord)
      (decl : Kernel.declaration.Declaration) (preArenas : CapturedArenas) (existing : List InstalledEntry)
      (delta : RowDelta)
  /-- `Obs.queryObs`. -/
  | queryObs (eventIdx : Nat) (iid : InputId) (H : ModuleHistory) (kind : QueryKind) (params : List U32)
      (arg1 : U32) (arg2 : Option U32) (n : Usize) (result : QueryResultVal) (preArenas postArenas : CapturedArenas)
  /-- `Obs.discrepancy`. -/
  | discrepancy (eventIdx : Nat) (reason : String)
  /-- A live input's module view data and root flag at the end of an event. -/
  | viewState (eventIdx : Nat) (iid : InputId) (views : ViewData) (isRoot : Bool)
  /-- The view data saved at a mark on a live input's stack at the end of an event. -/
  | savedViews (eventIdx : Nat) (iid : InputId) (token : TokenId) (views : ViewData)
  /-- A published section product with its producing cut. -/
  | productObs (eventIdx : Nat) (product : ProductReturn) (cut : ModuleHistory)

/-- The module journal: the M1 journal, each input's imported segments, the saved marks, each input's module view
data and root flag, the open module pairs, and the published products with their producing cuts. -/
structure ModuleJournal where
  session : Journal
  segments : InputId → List Segment
  saved : TokenId → Option SavedMark
  views : InputId → Option ViewData
  roots : List InputId
  pairs : TokenId → Option InputId
  products : Nat → Option (ProductReturn × ModuleHistory)

def ModuleJournal.empty : ModuleJournal where
  session := Journal.empty
  segments := fun _ => []
  saved := fun _ => none
  views := fun _ => none
  roots := []
  pairs := fun _ => none
  products := fun _ => none

/-- An M1 observation as a module observation, its cuts read at the segments of `J` (`interpret`). A saved frame
whose mark was not recorded is a discrepancy. -/
def ModuleJournal.lift {LaterOp : Type → Type} (J : ModuleJournal) : Obs → ModuleObs LaterOp
  | .boundary idx ev => .sessionBoundary idx ev
  | .currentState idx iid H Q failed arenas keys =>
    .currentState idx iid (interpret (J.segments iid) H) Q failed arenas keys
  | .savedFrame idx iid fr =>
    match J.saved fr.tokenId with
    | some m => .savedFrame idx iid fr (interpret ((J.segments iid).take m.segments) fr.cut)
    | none => .discrepancy idx "saved frame without a recorded mark"
  | .settledState idx iid H arenas => .settledState idx iid (interpret (J.segments iid) H) arenas
  | .retainedPrefix idx iid H arenas => .retainedPrefix idx iid (interpret (J.segments iid) H) arenas
  | .freshReceipt idx iid base pred sub =>
    .freshReceipt idx iid (interpret (J.segments iid) base) (interpret (J.segments iid) pred) sub
  | .duplicateReceipt idx iid H Q decl pre existing delta =>
    .duplicateReceipt idx iid (interpret (J.segments iid) H) Q decl pre existing delta
  | .queryObs idx iid H kind params a b n result pre post =>
    .queryObs idx iid (interpret (J.segments iid) H) kind params a b n result pre post
  | .discrepancy idx reason => .discrepancy idx reason

/-- The view data and root flag of every live input, and the view data saved at each mark on its stack. -/
def ModuleJournal.viewStates {LaterOp : Type → Type} (J : ModuleJournal) (idx : Nat) : List (ModuleObs LaterOp) :=
  J.session.liveIds.flatMap fun iid =>
    ((J.views iid).map fun v => ModuleObs.viewState idx iid v (iid ∈ J.roots)).toList ++
    (((J.session.inputs iid).map (·.frames)).getD []).filterMap fun fr =>
      (J.saved fr.tokenId).map fun m => .savedViews idx iid fr.tokenId m.views

/-- A session observation as a module observation: every cut is a session history. -/
def ModuleObs.ofSession {LaterOp : Type → Type} : Obs → ModuleObs LaterOp
  | .boundary idx ev => .sessionBoundary idx ev
  | .currentState idx iid H Q failed arenas keys => .currentState idx iid (.base H) Q failed arenas keys
  | .savedFrame idx iid fr => .savedFrame idx iid fr (.base fr.cut)
  | .settledState idx iid H arenas => .settledState idx iid (.base H) arenas
  | .retainedPrefix idx iid H arenas => .retainedPrefix idx iid (.base H) arenas
  | .freshReceipt idx iid base pred sub => .freshReceipt idx iid (.base base) (.base pred) sub
  | .duplicateReceipt idx iid H Q decl pre existing delta =>
    .duplicateReceipt idx iid (.base H) Q decl pre existing delta
  | .queryObs idx iid H kind params a b n result pre post =>
    .queryObs idx iid (.base H) kind params a b n result pre post
  | .discrepancy idx reason => .discrepancy idx reason

theorem ModuleObs.ofSession_injective {LaterOp : Type → Type} :
    Function.Injective (ModuleObs.ofSession (LaterOp := LaterOp)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [ModuleObs.ofSession]

/-- With no segments, reading an M1 observation at the journal is `ofSession`, provided a saved frame's mark is
recorded. -/
theorem ModuleJournal.lift_eq_ofSession {LaterOp : Type → Type} (J : ModuleJournal) (o : Obs)
    (hseg : ∀ i, J.segments i = [])
    (hmark : ∀ idx iid fr, o = .savedFrame idx iid fr → (J.saved fr.tokenId).isSome) :
    J.lift (LaterOp := LaterOp) o = ModuleObs.ofSession o := by
  cases o with
  | savedFrame idx iid fr =>
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hmark idx iid fr rfl)
    simp [ModuleJournal.lift, ModuleObs.ofSession, hm, hseg, interpret]
  | _ => simp [ModuleJournal.lift, ModuleObs.ofSession, hseg, interpret]

/-! ### Session calls -/

/-- The segment and mark bookkeeping after a session call, from the M1 journal before the call (`pre`) and the
post-state:
- a successful `checkpoint` records the input's segment count and view data at the new mark;
- a successful `rollbackCp` that rolled back the input's top frame restores the segment count and view data
  recorded at that mark; one whose token is not the top frame's, or on an empty stack, changes nothing here, since
  M1's `advance` reports it as a discrepancy (`Journal.lean:443-445`);
- `newInput` starts an input with no segments;
- every other call refreshes the receiver's view data from its post-state.
Entries are never removed. A token is the index of the event that issued it with a slot (`TokenId`), so no two
marks of a prefix share one, and an entry outlives its frame unread. A rollback whose mark has no entry is a
discrepancy. -/
noncomputable def ModuleJournal.afterSession {LaterOp : Type → Type} (J : ModuleJournal) (pre : Journal) (idx : Nat)
    (call : Call) (ret : CallReturn call) (post : EndHostState) : ModuleJournal × List (ModuleObs LaterOp) :=
  let refresh (i : InputId) : ModuleJournal × List (ModuleObs LaterOp) :=
    ({ J with views := fun j => if j = i then (post.inputs i).map (·.views) else J.views j }, [])
  match call, ret with
  | .newInput _, iid =>
    ({ (refresh iid).1 with segments := fun j => if j = iid then [] else J.segments j }, [])
  | .checkpoint i, .Ok tid =>
    match post.inputs i with
    | some inp =>
      ({ (refresh i).1 with
        saved := fun t => if t = tid then some ⟨(J.segments i).length, inp.views⟩ else J.saved t }, [])
    | none => refresh i
  | .rollbackCp i tid, .Ok () =>
    match (pre.inputs i).bind (·.frames.head?) with
    | some top =>
      if top.tokenId = tid then
        match J.saved tid with
        | some m =>
          ({ J with
              segments := fun j => if j = i then (J.segments i).take m.segments else J.segments j
              views := fun j => if j = i then some m.views else J.views j }, [])
        | none => (J, [.discrepancy idx "rolled-back mark without a recorded mark"])
      else (J, [])
    | none => (J, [])
  | .strName i .., _ | .numName i .., _ | .level i _, _ | .node i _, _ | .inspect i _, _ | .viewOp i _, _
  | .releaseMem i, _ | .takeRelease i, _ | .declare i _, _ | .flush i, _ | .checkpoint i, _
  | .commitCp i _, _ | .rollbackCp i _, _ | .whnfUnder i .., _ | .inferUnder i .., _ | .defEqUnder i .., _ =>
    refresh i

/-! ### Module calls -/

/-- The pre-checkpoint tests of an artifact begin or import (`opens` of `kernel-end-statement.md` §1.2), as the
extracted preflight functions evaluate them on the receiver: publication allowed (begin only,
`parse.Input::ensure_publishes`), imports resolved (`Module::resolve_imports`), and for an import the digest of
the bytes and the manifest prefix, then the input ready, outside a module, under its registered name and with no
unowned declaration (`open_module_artifact`, `artifact/mod.rs:198-212`). -/
def Opens {b : BuildIdentity} (I : ArtifactInterpretation b) (input : parse.Input)
    (raw : parse.artifact.Module) (importing : Option (Slice U8 × Array U8 32#usize)) : Prop :=
  (importing.isNone → parse.Input.ensure_publishes input = .ok (.Ok ())) ∧
  (∃ imports, parse.artifact.Module.resolve_imports raw input = .ok (.Ok imports) ∧
    ∀ bytes hash, importing = some (bytes, hash) →
      I.dictionary.hash I.hasher bytes = .ok hash ∧
      ∃ reader tag rest, parse.artifact.wire.Reader.new bytes = .ok reader ∧
        parse.artifact.manifest.read reader raw (alloc.vec.Vec.deref imports.modules) = .ok (.Ok tag, rest)) ∧
  parse.transaction.Input.transaction_ready input = .ok (.Ok ()) ∧
  parse.views.Input.in_module input = .ok false ∧
  parse.views.Input.native_module_name input raw.index = .ok (some raw.name) ∧
  parse.views.Input.has_unowned_declarations input = .ok false

/-- The opening settlement of a begin or import (`openingSettlement` of `module-interface.md:484`: "`opens e ∧ (ok
e.ret ∨ drained e.post)` … On this settlement advance `H := promote H Q` and empty `Q` even if a later bind restores
both temporary marks"): the pre-checkpoint tests pass and the call succeeds or leaves its receiver drained. It is
M1's rule for a checkpoint that flushed and then failed (`Journal.lean`, the `checkpoint` error case: a drained
post-state promotes the queue). A failed opening flush poisons the receiver, which is then not drained. -/
def OpeningSettlement {b : BuildIdentity} (I : ArtifactInterpretation b) (input after : parse.Input)
    (raw : parse.artifact.Module) (importing : Option (Slice U8 × Array U8 32#usize)) (succeeded : Bool) : Prop :=
  Opens I input raw importing ∧ (succeeded = true ∨ drained after)

/-- The arenas at a begin's or import's opening (`openingArenas e`): those of the receiver after the first
checkpoint the call takes, whether it succeeds or fails after its flush. `open_module_artifact` takes it on the
receiver as the call received it, every earlier test being a read (`artifact/mod.rs:192-213`, `:309-322`). -/
noncomputable def openingArenas (input : parse.Input) : Option CapturedArenas := by
  classical
  exact if h : ∃ verdict mid, parse.transaction.Input.checkpoint input = .ok (verdict, mid) then
    some (captureArenas (Classical.choose (Classical.choose_spec h)))
  else none

/-- Promote the receiver's queue into its settled cut (`promoteWithObservation`), observed at the opening arenas. -/
noncomputable def ModuleJournal.promote {LaterOp : Type → Type} (J : ModuleJournal) (idx : Nat) (i : InputId)
    (input : parse.Input) : ModuleJournal × List (ModuleObs LaterOp) :=
  match J.session.inputs i with
  | none => (J, [.discrepancy idx "opening settlement on a missing input"])
  | some ij =>
    match openingArenas input with
    | none => (J, [.discrepancy idx "opening settlement without an opening checkpoint"])
    | some arenas =>
      let H' := ij.H.appendSubmitted ij.Q
      let ij' : InputJournal := { ij with H := H', Q := [], installedKeys := settleInstalledKeys ij.installedKeys }
      ({ J with session := J.session.setInput i ij' }, [.settledState idx i (interpret (J.segments i) H') arenas])

/-- Refresh the receiver's poison bit, arenas and view data from its post-state. -/
noncomputable def ModuleJournal.refresh (J : ModuleJournal) (i : InputId) (after : parse.Input) : ModuleJournal :=
  match J.session.inputs i with
  | none => J
  | some ij =>
    { J with
      session := J.session.setInput i { ij with failed := after.transaction_failed, arenas := captureArenas after }
      views := fun j => if j = i then some after.views else J.views j }

/-- A frame saved at an artifact begin: the receiver's settled cut, entries and opening arenas before entry into the
new view. -/
noncomputable def openingFrame (idx : Nat) (ij : InputJournal) (mark : ActiveMark) (arenas : CapturedArenas) :
    FrameState where
  eventIdx := idx
  cut := ij.H
  tokenId := mark.id
  ownerId := mark.owner.val
  capturedArenas := arenas
  capturedEntries := ij.installedKeys

/-- The marks of the receiver that did not survive the call, from the top: the frames whose tokens are not among
the post-state's marks. On an error or rollback of an artifact pair the oldest removed mark is always rolled back:
`rollback_module_artifact` rolls back both marks (`artifact/mod.rs:234-237`), and every error path of
`commit_hashed_artifact` rolls back the publication mark, after committing or rolling back the inner one
(`artifact/mod.rs:254-307`). So the receiver returns to the oldest removed frame's saved cut, entries, segment count
and view data (`restoreRemoved`, amendment A5), observed as M1's `rollbackCp` observes its restored cut
(`.settledState idx iid fr.cut postArenas`, `Journal.lean:441`); with no removed frame it keeps its working cut and
queue. -/
noncomputable def ModuleJournal.survivors {LaterOp : Type → Type} (J : ModuleJournal) (idx : Nat) (i : InputId)
    (post : EndHostState) (after : parse.Input) : ModuleJournal × List (ModuleObs LaterOp) :=
  match J.session.inputs i with
  | none => (J, [.discrepancy idx "artifact restoration on a missing input"])
  | some ij =>
    let alive := (post.marks i).map (·.id)
    let removed := ij.frames.filter fun fr => fr.tokenId ∉ alive
    let kept := ij.frames.filter fun fr => fr.tokenId ∈ alive
    match removed.getLast? with
    | none => (J.refresh i after, [])
    | some oldest =>
      match J.saved oldest.tokenId with
      | none => (J, [.discrepancy idx "rolled-back artifact mark without a recorded mark"])
      | some m =>
        let ij' : InputJournal := { ij with
          H := oldest.cut, Q := [], frames := kept, failed := after.transaction_failed,
          arenas := captureArenas after, installedKeys := oldest.capturedEntries }
        let segs := (J.segments i).take m.segments
        ({ J with
            session := J.session.setInput i ij'
            segments := fun j => if j = i then segs else J.segments j
            views := fun j => if j = i then some m.views else J.views j },
          [.settledState idx i (interpret segs oldest.cut) (captureArenas after)])

/-- The installed entries of an import's replay delta, settled, at the import event, with the receiver as epoch as
M1 numbers a declare's fresh rows (`freshRowEntries iid idx`, `Journal.lean:294`). -/
def importedEntries (epoch idx : Nat) (rows : List (U32 × Kernel.env.Decl)) : List InstalledEntry :=
  settleInstalledKeys (freshRowEntries epoch idx rows)

/-- A failed opening flush (`module-interface.md:540`: "use the session's failed-flush case on its working
suffix"): M1's `flush` error case keeps the cut and queue, refreshes the poison bit and arenas, and observes the
retained prefix (`Journal.lean:334-340`). -/
noncomputable def ModuleJournal.failedFlush {LaterOp : Type → Type} (J : ModuleJournal) (idx : Nat) (i : InputId)
    (after : parse.Input) : List (ModuleObs LaterOp) :=
  match J.session.inputs i with
  | some ij => [.retainedPrefix idx i (interpret (J.segments i) ij.H) (captureArenas after)]
  | none => [.discrepancy idx "failed opening flush on a missing input"]

/-- A module call (the `advance` table of `module-interface.md:516-530`), on the journal from which the caller's
dropped inputs are erased. Each case cites the kernel function the call runs. A successful begin or import whose
opening settlement does not hold is a discrepancy.

While a module's two marks are on the receiver's stack, no session `commitCp` or `rollbackCp` succeeds: both check
that the checkpoint is the active transaction (`owns_checkpoint`, `parse/transaction.rs:522-528`), and the active
transaction is the inner module mark, which no caller token holds. So M1's frame transitions never succeed on a
frame list topped by artifact frames. -/
noncomputable def ModuleJournal.moduleCall {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) (J : ModuleJournal) (idx : Nat) {α : Type} (op : ModuleOp α) (ret : α)
    (pre post : EndHostState) (obs : EndHostObs) : ModuleJournal × List (ModuleObs LaterOp) := by
  classical
  exact match op, ret with
  -- `Input::new_root` (`parse.rs:333-364`): a fresh root input with no segments.
  | .newRoot _, iid =>
    match post.inputs iid with
    | none => (J, [.discrepancy idx "newRoot returned a missing input"])
    | some inp =>
      let ij : InputJournal := {
        iid := iid
        H := .fresh iid
        Q := []
        frames := []
        failed := inp.transaction_failed
        arenas := captureArenas inp
        installedKeys := [] }
      ({ J with
          session := J.session.setInput iid ij
          segments := fun j => if j = iid then [] else J.segments j
          views := fun j => if j = iid then some inp.views else J.views j
          roots := J.roots ++ [iid] }, [])
  -- `name_native_module`, `enter_root_view` (`parse/views.rs:493-596`): view data only.
  | .nameNative i _ _, _ =>
    match post.inputs i with
    | none => (J, [.discrepancy idx "view call on a missing input"])
    | some after => (J.refresh i after, [])
  | .enterRootView i _ _ _ _, _ =>
    match post.inputs i with
    | none => (J, [.discrepancy idx "view call on a missing input"])
    | some after => (J.refresh i after, [])
  -- `begin_module_artifact` (`artifact/mod.rs:192-232`): the opening settlement, then two saved marks.
  | .beginArtifact i arg, r =>
    match pre.inputs i, post.inputs i with
    | some input, some after =>
      let settles := ∃ raw, arg.AtABI raw ∧
        OpeningSettlement I input after raw none (match r with | .Ok _ => true | .Err _ => false)
      let (K, extra) := if settles then J.promote idx i input else (J, [])
      match r with
      | .Ok pair =>
        if ¬ settles then (J, [.discrepancy idx "begin succeeded without its opening settlement"]) else
        match K.session.inputs i, post.marks i, openingArenas input with
        | some ij, inner :: outer :: _, some arenas =>
          let m : SavedMark := ⟨(K.segments i).length, input.views⟩
          let ij' : InputJournal := { ij with
            frames := openingFrame idx ij inner arenas :: openingFrame idx ij outer arenas :: ij.frames,
            failed := after.transaction_failed, arenas := captureArenas after }
          ({ K with
              session := K.session.setInput i ij'
              saved := fun t => if t = inner.id ∨ t = outer.id then some m else K.saved t
              views := fun j => if j = i then some after.views else K.views j
              pairs := fun t => if t = pair then some i else K.pairs t }, extra)
        | _, _, _ => (K, extra ++ [.discrepancy idx "begin returned a pair without two marks or opening"])
      | .Err _ =>
        let failedFlush := ∃ raw, arg.AtABI raw ∧ Opens I input raw none ∧ ¬ drained after
        let (K', more) := K.survivors idx i post after
        (K', extra ++ more ++ if failedFlush then K'.failedFlush idx i after else [])
    | _, _ => (J, [.discrepancy idx "begin on a missing input"])
  -- `commit_module_artifact` (`artifact/mod.rs:247-307`): on success the module suffix is promoted, both marks
  -- close and the product is published at that cut; on error the pair is consumed and the receiver restored.
  | .commitArtifact i pair _ _, r =>
    let J := { J with pairs := fun t => if t = pair then none else J.pairs t }
    match post.inputs i, r with
    | some after, .Ok _ =>
      match J.session.inputs i, post.products idx with
      | some ij, some product =>
        let alive := (post.marks i).map (·.id)
        let H' := ij.H.appendSubmitted ij.Q
        let cut := interpret (J.segments i) H'
        let ij' : InputJournal := { ij with
          H := H', Q := [], frames := ij.frames.filter fun fr => fr.tokenId ∈ alive,
          failed := after.transaction_failed, arenas := captureArenas after,
          installedKeys := settleInstalledKeys ij.installedKeys }
        ({ J with
            session := J.session.setInput i ij'
            views := fun j => if j = i then some after.views else J.views j
            products := fun k => if k = idx then some (product, cut) else J.products k },
          [.productObs idx product cut])
      | _, _ => (J, [.discrepancy idx "commit succeeded without its input or product"])
    | some after, .Err _ => J.survivors idx i post after
    | none, _ => (J, [.discrepancy idx "commit on a missing input"])
  -- `rollback_module_artifact` (`artifact/mod.rs:234-237`).
  | .rollbackArtifact i pair, _ =>
    let J := { J with pairs := fun t => if t = pair then none else J.pairs t }
    match post.inputs i with
    | some after => J.survivors idx i post after
    | none => (J, [.discrepancy idx "rollback on a missing input"])
  -- `import_module_artifact` (`artifact/mod.rs:309-349`): the opening settlement, then on success a new segment
  -- above the settled cut, with the replay's rows as settled entries; the import's own pair has closed.
  | .importArtifact i arg bytes hash, r =>
    match pre.inputs i, post.inputs i with
    | some input, some after =>
      let settles := ∃ raw fits, arg.AtABI raw ∧
        OpeningSettlement I input after raw (some (abiBytes bytes fits, abiDigest hash))
          (match r with | .Ok _ => true | .Err _ => false)
      let (K, extra) := if settles then J.promote idx i input else (J, [])
      match r with
      | .Ok tag =>
        if ¬ settles then (J, [.discrepancy idx "import succeeded without its opening settlement"]) else
        match K.session.inputs i with
        | some ij =>
          let delta : RowDelta := ⟨obs.installedDelta, obs.removedKeys, captureArenas after⟩
          let seg : Segment := ⟨interpret (K.segments i) ij.H, ⟨idx, i, arg, bytes, hash, tag, delta, after.views⟩⟩
          let ij' : InputJournal := { ij with
            H := .fresh i, Q := [], failed := after.transaction_failed, arenas := captureArenas after,
            installedKeys := ij.installedKeys ++
              importedEntries i idx (orderedRows after.views arg.index obs.installedDelta) }
          ({ K with
              session := K.session.setInput i ij'
              segments := fun j => if j = i then K.segments i ++ [seg] else K.segments j
              views := fun j => if j = i then some after.views else K.views j }, extra)
        | none => (K, extra ++ [.discrepancy idx "import on a missing input"])
      | .Err _ =>
        let failedFlush := ∃ raw fits, arg.AtABI raw ∧
          Opens I input raw (some (abiBytes bytes fits, abiDigest hash)) ∧ ¬ drained after
        let (K', more) := K.survivors idx i post after
        (K', extra ++ more ++ if failedFlush then K'.failedFlush idx i after else [])
    | _, _ => (J, [.discrepancy idx "import on a missing input"])

/-- One event of a module prefix. A session call advances the M1 journal by M1's `advance` on its session
projection; a module call erases the caller's dropped inputs and advances the event counter as `advance` does,
then applies `moduleCall`. -/
noncomputable def ModuleJournal.advance {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) (J : ModuleJournal) (ev : EndEvent LaterOp) :
    ModuleJournal × List (ModuleObs LaterOp) :=
  match ev with
  | ⟨index, .session call, pre, ret, post, obs⟩ =>
    let (s', os) := Leap.EndStatement.advance J.session (sessionEventAt index call ret pre post obs)
    let (J', more) := ({ J with session := s' } : ModuleJournal).afterSession J.session J.session.nextEvent call ret post
    (J', os.map J'.lift ++ more)
  | ⟨_, .moduleOp op, pre, ret, post, obs⟩ =>
    let J0 : ModuleJournal := { J with
      session := { eraseDropped J.session obs.droppedInputs with nextEvent := J.session.nextEvent + 1 } }
    J0.moduleCall I J.session.nextEvent op ret pre post obs
  | ⟨_, .later _, _, _, _, _⟩ => (J, [.discrepancy J.session.nextEvent "call outside the module alphabet"])

/-- The boundary observation of an event. -/
def boundaryObs {LaterOp : Type → Type} (idx : Nat) (ev : EndEvent LaterOp) : ModuleObs LaterOp :=
  match ev with
  | ⟨index, .session call, pre, ret, post, obs⟩ => .sessionBoundary idx (sessionEventAt index call ret pre post obs)
  | ev => .moduleBoundary idx ev

/-- The module fold of a prefix: as M1's `scanAux`, with the boundary, the event's extra observations, the current
states and saved frames of the M1 journal read at the segments, and the view state of every live input. -/
noncomputable def moduleScanAux {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b) :
    ModuleJournal → List (ModuleObs LaterOp) → EndPrefix LaterOp → ModuleJournal × List (ModuleObs LaterOp)
  | J, os, [] => (J, os)
  | J, os, ev :: rest =>
    let idx := J.session.nextEvent
    let (J', extra) := J.advance I ev
    moduleScanAux I J'
      (os ++ [boundaryObs idx ev] ++ extra ++ (current idx J'.session).map J'.lift ++ J'.viewStates idx) rest

noncomputable def moduleScan {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    (p : EndPrefix LaterOp) : ModuleJournal × List (ModuleObs LaterOp) :=
  moduleScanAux I ModuleJournal.empty [] p

/-- The compulsory observations of a module prefix. -/
noncomputable def moduleObservations {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    (p : EndPrefix LaterOp) : List (ModuleObs LaterOp) :=
  (moduleScan I p).2

end Leap.EndStatement
