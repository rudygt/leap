module

public import LeapRefinement.EndStatement.ModuleJournal
public import LeapRefinement.EndStatement.ModuleJournalSession
public import LeapRefinement.EndStatement.Statement

/-!
# The physical accounting of module observations

`ideas/kernel-soundness/module-interface.md`, `ModulePhysicalAt` with `sessionPhysicalAtWithModuleFrames`: the session
kinds of module observation. Each clause is M1's `PhysicalAt` clause (`Statement.lean`) with the event's host states
read as module host states, the cut's installed entries read along the module history (`moduleCutEntries`), and the
cases a module call adds:
- a settled cut a begin or import promotes is observed at the opening checkpoint's receiver (`openingArenas`);
- a frame a begin saves is checked against the module marks and the opening checkpoint's receiver;
- view data is the receiver's, a mark's view data the receiver's at the mark;
- inside a view whose entry masked partial axioms (`select_partial_axioms`, `parse/views.rs:222–257`), the physical
  map holds each masked definition as its axiom: the cut's entries are compared as the mask presents them
  (`maskEntries`), and the mask's saved definitions are partial definitions among them.

On a prefix of session calls only, each clause is M1's clause at the session projection.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel
open ModuleWire (Digest Provenance WireBytes decodeSection)

/-- One installed row with its occurrence and the arenas it was installed at. -/
abbrev NamedRow := U32 × Occurrence × Kernel.env.Decl × CapturedArenas

/-- The rows a submitted record installed: the step by which `cutNamedRows` extends a cut. -/
def recordRows (r : SubmittedRecord) : List NamedRow :=
  (r.rows.rows.zipIdx).map fun ((k, d), pos) =>
    (k, { epoch := r.epoch, eventIdx := r.captured.eventIdx, rowInBlock := pos }, d, r.rows.postArenas)

theorem cutNamedRows_snoc (h : HistoryCut) (r : SubmittedRecord) :
    cutNamedRows (h.snoc r) = cutNamedRows h ++ recordRows r := rfl

/-- The rows an import's replay installed, at the import event, numbered by their directory position. -/
noncomputable def acquisitionRows (a : AcquisitionRecord) : List NamedRow :=
  (a.orderedRows.zipIdx).map fun ((k, d), pos) =>
    (k, { epoch := a.input, eventIdx := a.event, rowInBlock := pos }, d, a.delta.postArenas)

/-- The installed rows of a module history: M1's along a session history, the replay's rows at an import, and M1's
step for each submission settled after it. -/
noncomputable def moduleCutNamedRows : ModuleHistory → List NamedRow
  | .base h => cutNamedRows h
  | .imported pred a suffix => moduleCutNamedRows pred ++ acquisitionRows a ++ suffix.flatMap recordRows

/-- The settled installed entries of a module history. -/
noncomputable def moduleCutEntries (H : ModuleHistory) : List InstalledEntry :=
  (moduleCutNamedRows H).map fun (k, o, d, _) => { key := k, occ := o, settled := true, decl := d }

theorem moduleCutEntries_base (h : HistoryCut) : moduleCutEntries (.base h) = cutInstalledEntries h := rfl

/-- `EntryStatusInCut` along a module history. -/
def ModuleEntryStatusInCut (H : ModuleHistory) (Q : List SubmittedRecord) (e : InstalledEntry) : Prop :=
  if e.settled then
    ∃ arenas, (e.key, e.occ, e.decl, arenas) ∈ moduleCutNamedRows H
  else
    ∃ sub ∈ Q, ∃ pos,
      sub.rows.rows[pos]? = some (e.key, e.decl) ∧
      e.occ = { epoch := sub.epoch, eventIdx := sub.captured.eventIdx, rowInBlock := pos }

/-- The row a partial-axiom mask installs for a partial definition (`parse/views.rs:249–252`): the definition's name,
parameters and type, kind `Axiom`, unsafe, not partial, no identity. -/
def maskedAxiom (d : Kernel.env.Decl) : Kernel.env.Decl :=
  { «name» := d.«name», params := d.params, ty := d.ty, kind := .Axiom, unsafe_ := true, «partial» := false,
    identity := none }

/-- A row as the mask `saved` (the definitions it replaced) presents it. -/
noncomputable def maskedDecl (saved : List Kernel.env.Decl) (d : Kernel.env.Decl) : Kernel.env.Decl := by
  classical
  exact if d ∈ saved then maskedAxiom d else d

theorem maskedDecl_nil (d : Kernel.env.Decl) : maskedDecl [] d = d := by
  simp [maskedDecl]

/-- Installed entries as the mask `saved` presents them. -/
noncomputable def maskEntries (saved : List Kernel.env.Decl) (entries : List InstalledEntry) : List InstalledEntry :=
  entries.map fun e => { e with decl := maskedDecl saved e.decl }

/-- The definitions an input's active mask replaced (`ModuleViews::partial_definitions`). -/
def maskOf (inp : parse.Input) : List Kernel.env.Decl := inp.views.partial_definitions.val

/-- Catalogue equality through the input's mask: the definitions the mask replaced have distinct names and each is a
partial definition among the entries at its own key, and the physical map is the entries as the mask presents
them. -/
def MaskedCatalogueEq (inp : parse.Input) (entries : List InstalledEntry) : Prop :=
  (maskOf inp).Pairwise (fun a b => a.«name» ≠ b.«name») ∧
    (∀ d ∈ maskOf inp, d.«partial» = true ∧ ∃ e ∈ entries, e.key = d.«name» ∧ e.decl = d) ∧
    PhysicalCatalogueEq inp (maskEntries (maskOf inp) entries)

/-- Retained-prefix inclusion through the input's mask: the definitions the mask replaced have distinct names and
are partial definitions, and the entries as the mask presents them are in the physical map. -/
def MaskedCatalogueSub (inp : parse.Input) (entries : List InstalledEntry) : Prop :=
  (maskOf inp).Pairwise (fun a b => a.«name» ≠ b.«name») ∧ (∀ d ∈ maskOf inp, d.«partial» = true) ∧
    PhysicalCatalogueSub inp (maskEntries (maskOf inp) entries)

theorem maskEntries_nil (entries : List InstalledEntry) : maskEntries [] entries = entries := by
  simp [maskEntries, maskedDecl_nil]

theorem maskedCatalogueEq_iff {inp : parse.Input} (h : maskOf inp = []) (entries : List InstalledEntry) :
    MaskedCatalogueEq inp entries ↔ PhysicalCatalogueEq inp entries := by
  simp [MaskedCatalogueEq, h, maskEntries_nil]

theorem maskedCatalogueSub_iff {inp : parse.Input} (h : maskOf inp = []) (entries : List InstalledEntry) :
    MaskedCatalogueSub inp entries ↔ PhysicalCatalogueSub inp entries := by
  simp [MaskedCatalogueSub, h, maskEntries_nil]

/-- On a run of session calls only no input has an active mask, at any event's pre- or post-state: only a view
entry selects partial axioms (`parse/views.rs:639–672`). With it each clause of `ModuleSessionPhysicalAt` reads
M1's catalogue equality on such a run (`maskedCatalogueEq_iff`, `maskedCatalogueSub_iff`). -/
def SessionMasksEmpty : Prop :=
  ∀ {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b) (p : EndPrefix LaterOp),
    ModuleExec I p → SessionOnly p →
    ∀ ev ∈ p, ∀ i inp, (ev.pre.inputs i = some inp ∨ ev.post.inputs i = some inp) → maskOf inp = []

/-- `DuplicateMatches` along a module history, comparing the submitted declaration with the existing rows as the
mask `saved` presents them (`identical_redeclaration` reads the physical map, `declaration/identical.rs:353–559`). -/
def ModuleDuplicateMatches (H : ModuleHistory) (Q : List SubmittedRecord) (arenas : CapturedArenas)
    (fpRel : U32 → U128 → Prop) (saved : List Kernel.env.Decl) (d : Kernel.declaration.Declaration)
    (existing : List InstalledEntry) : Prop :=
  let ks := submittedPrimaryNames d
  ks ≠ [] ∧
  ks.Nodup ∧
  existing.map InstalledEntry.key = ks ∧
  (∀ e ∈ existing, ModuleEntryStatusInCut H Q e) ∧
  match d with
  | .MutualDefinitions defs s =>
    List.Forall₂ (fun a e =>
      dupSingle arenas fpRel (.Definition a.signature a.value a.hints s) (maskedDecl saved e.decl)) defs.val existing
  | .Inductive b =>
    (∀ i ∈ b.types.val,
      ∃ eI ∈ existing, eI.key = i.signature.«name» ∧ dupFormerEq arenas b i (maskedDecl saved eI.decl) ∧
      ∀ c ∈ i.constructors.val,
        ∃ eC ∈ existing, eC.key = c.signature.«name» ∧ dupCtorEq arenas b i c (maskedDecl saved eC.decl))
  | _ =>
    ∃ e, existing = [e] ∧ dupSingle arenas fpRel d (maskedDecl saved e.decl)

theorem moduleDuplicateMatches_base (h : HistoryCut) (Q : List SubmittedRecord) (arenas : CapturedArenas)
    (fpRel : U32 → U128 → Prop) (d : Kernel.declaration.Declaration) (existing : List InstalledEntry) :
    ModuleDuplicateMatches (.base h) Q arenas fpRel ([] : List Kernel.env.Decl) d existing ↔
      DuplicateMatches h Q arenas fpRel d existing := by
  simp only [ModuleDuplicateMatches, maskedDecl_nil]
  rfl

/-- M1's boundary clause depends on the event alone. -/
theorem physicalAt_boundary_iff (p : RustPrefix) (idx : Nat) (ev : CallEvent) :
    PhysicalAt p (.boundary idx ev) ↔ p[idx]? = some ev ∧ PhysicalAt [ev] (.boundary 0 ev) := by
  simp only [PhysicalAt]
  constructor
  · rintro ⟨h, m⟩; exact ⟨h, rfl, m⟩
  · rintro ⟨h, -, m⟩; exact ⟨h, m⟩

/-- The owners of an input's active marks, as the session projection reads them. -/
def EndHostState.activeOwners (st : EndHostState) (i : InputId) : List Nat := (st.session 0 0).activeOwnerIds i

/-- The owner the session projection gives a token. -/
def EndHostState.tokenOwner (st : EndHostState) (t : TokenId) : Option Nat := (st.session 0 0).tokenOwnerIds t

/-- The event is an artifact begin or import. -/
def EndEvent.opensArtifact {LaterOp : Type → Type} (ev : EndEvent LaterOp) : Prop :=
  (∃ i arg, ev.call = .moduleOp (ModuleOp.beginArtifact i arg)) ∨
  (∃ i arg bytes hash, ev.call = .moduleOp (ModuleOp.importArtifact i arg bytes hash))

/-- The event is an artifact begin. -/
def EndEvent.beginsArtifact {LaterOp : Type → Type} (ev : EndEvent LaterOp) : Prop :=
  ∃ i arg, ev.call = .moduleOp (ModuleOp.beginArtifact i arg)

/-- The receiver after the first checkpoint an artifact begin or import takes on input `i`. -/
def OpeningAt {LaterOp : Type → Type} (ev : EndEvent LaterOp) (i : InputId) (mid : parse.Input) : Prop :=
  ev.opensArtifact ∧ ∃ preInp verdict, ev.pre.inputs i = some preInp ∧
    parse.transaction.Input.checkpoint preInp = .ok (verdict, mid)

/-- The physical accounting of the session kinds of module observation. The module boundary and product kinds are
not constrained here; `ModulePhysicalAt` adds their clauses. -/
def ModuleSessionPhysicalAt {LaterOp : Type → Type} (p : EndPrefix LaterOp) : ModuleObs LaterOp → Prop
  | .discrepancy _ _ => False
  | .sessionBoundary idx cev =>
    ∃ index call pre ret post obs,
      p[idx]? = some ⟨index, .session call, pre, ret, post, obs⟩ ∧
      cev = sessionEventAt index call ret pre post obs ∧
      PhysicalAt [cev] (.boundary 0 cev)
  | .currentState idx iid H _ failed arenas installedKeys =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      inp.transaction_failed = failed ∧
      arenas = captureArenas inp ∧
      (if failed then MaskedCatalogueSub inp (moduleCutEntries H)
       else MaskedCatalogueEq inp installedKeys)
  | .savedFrame idx iid fr _ =>
    ∃ ev inp saveEv,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      fr.eventIdx ≤ idx ∧
      p[fr.eventIdx]? = some saveEv ∧
      ((saveEv.beginsArtifact ∧
        (∃ m ∈ ev.post.marks iid, m.id = fr.tokenId ∧ m.owner.val = fr.ownerId) ∧
        (∃ m ∈ (saveEv.post.marks iid).take 2, m.id = fr.tokenId ∧ m.owner.val = fr.ownerId) ∧
        ∃ mid, OpeningAt saveEv iid mid ∧ drained mid ∧
          fr.capturedArenas = captureArenas mid ∧ MaskedCatalogueEq mid fr.capturedEntries) ∨
       (¬ saveEv.beginsArtifact ∧
        ∃ saveInp,
          fr.ownerId ∈ ev.post.activeOwners iid ∧
          saveEv.post.inputs iid = some saveInp ∧
          (saveEv.post.activeOwners iid).head? = some fr.ownerId ∧
          saveEv.post.tokenOwner fr.tokenId = some fr.ownerId ∧
          drained saveInp ∧
          fr.capturedArenas = captureArenas saveInp ∧
          MaskedCatalogueEq saveInp fr.capturedEntries))
  | .settledState idx iid H arenas =>
    ∃ ev,
      p[idx]? = some ev ∧
      ((∃ inp, ev.post.inputs iid = some inp ∧ drained inp ∧ arenas = captureArenas inp ∧
          MaskedCatalogueEq inp (moduleCutEntries H)) ∨
       (∃ mid, OpeningAt ev iid mid ∧ drained mid ∧ arenas = captureArenas mid ∧
          MaskedCatalogueEq mid (moduleCutEntries H)))
  | .retainedPrefix idx iid H arenas =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      arenas = captureArenas inp ∧
      MaskedCatalogueSub inp (moduleCutEntries H)
  | .freshReceipt idx iid _ _ sub =>
    ∃ ev preInp inp,
      p[idx]? = some ev ∧
      ev.call = .session (.declare iid sub.captured.decl) ∧
      HEq ev.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some inp ∧
      (∀ nm ∈ submittedPrimaryNames sub.captured.decl,
        lookupDeclInMap preInp.env.decls nm = Result.ok none) ∧
      ExactFreshRows sub.captured.preArenas (preInputFingerprint preInp) sub.captured.decl sub.rows ∧
      (∀ r ∈ sub.rows.rows, lookupDeclInMap inp.env.decls r.1 = Result.ok (some r.2))
  | .duplicateReceipt idx iid H Q decl preArenas existing delta =>
    ∃ ev preInp inp,
      p[idx]? = some ev ∧
      ev.call = .session (.declare iid decl) ∧
      HEq ev.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some inp ∧
      preArenas = captureArenas preInp ∧
      ModuleDuplicateMatches H Q preArenas (preInputFingerprint preInp) (maskOf preInp) decl existing ∧
      delta.rows = [] ∧
      delta.removed = []
  | .queryObs idx iid H _ _ _ _ _ _ preArenas postArenas =>
    ∃ ev preInp postInp,
      p[idx]? = some ev ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some postInp ∧
      drained postInp ∧
      MaskedCatalogueEq postInp (moduleCutEntries H) ∧
      preArenas = captureArenas preInp ∧
      postArenas = captureArenas postInp ∧
      (∀ i n, preArenas.nodes i = some n → postArenas.nodes i = some n) ∧
      (∀ i u, preArenas.levels i = some u → postArenas.levels i = some u) ∧
      (∀ i k, preArenas.keys i = some k → postArenas.keys i = some k)
  | .viewState idx iid views isRoot =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      inp.views = views ∧ inp.root = isRoot
  | .savedViews idx iid token views =>
    ∃ ev saveEv,
      p[idx]? = some ev ∧
      token ∈ (ev.post.marks iid).map (·.id) ∧
      token.1 ≤ idx ∧
      p[token.1]? = some saveEv ∧
      ((saveEv.beginsArtifact ∧ ∃ inp, saveEv.pre.inputs iid = some inp ∧ inp.views = views) ∨
       (¬ saveEv.beginsArtifact ∧ ∃ inp, saveEv.post.inputs iid = some inp ∧ inp.views = views))
  | .moduleBoundary .. | .productObs .. => True

/-- What a module call leaves at its boundary. On an error the receiver is still live. A begin returns a pair it holds
above its two marks; a commit or rollback consumes its pair on either verdict (`artifact/mod.rs:234,249`). A new root is an empty,
drained root input outside any view. A root view records its module. A successful begin leaves the receiver drained
(both opening checkpoints flush). A successful commit or import closes the module's checkpoint, which flushes and
restores the partial definitions the view masked (`parse/transaction.rs:533–542`). A successful rollback restores
a drained checkpoint. An import installs its delta, removes nothing, and its bytes are a section whose manifest
carries the returned tag. -/
def ModuleBoundaryEffects {LaterOp : Type → Type} : EndEvent LaterOp → Prop
  | ⟨_, .moduleOp (.newRoot _), _, ret, post, _⟩ =>
    ∃ inp, post.inputs ret = some inp ∧ inp.root = true ∧ drained inp ∧ maskOf inp = [] ∧
      ∀ k, lookupDeclInMap inp.env.decls k = Result.ok none
  | ⟨_, .moduleOp (.nameNative i _ _), _, _, post, _⟩ => ∃ inp, post.inputs i = some inp
  | ⟨_, .moduleOp (.enterRootView i m _ _ _), _, .Ok (), post, _⟩ =>
    ∃ inp, post.inputs i = some inp ∧ inp.root_view = some m
  | ⟨_, .moduleOp (.enterRootView i _ _ _ _), _, .Err _, post, _⟩ => ∃ inp, post.inputs i = some inp
  | ⟨_, .moduleOp (.beginArtifact i _), _, .Ok tok, post, _⟩ =>
    ∃ inp pair, post.inputs i = some inp ∧ drained inp ∧ post.pairs tok = some pair ∧
      ((post.marks i).take 2).map (·.id) = [(tok.1, 1), tok]
  | ⟨_, .moduleOp (.beginArtifact i _), _, .Err _, post, _⟩ => ∃ inp, post.inputs i = some inp
  | ⟨_, .moduleOp (.commitArtifact i pair _ _), _, .Ok _, post, _⟩ =>
    ∃ inp, post.inputs i = some inp ∧ drained inp ∧ maskOf inp = [] ∧ post.pairs pair = none
  | ⟨_, .moduleOp (.commitArtifact i pair _ _), _, .Err _, post, _⟩ =>
    ∃ inp, post.inputs i = some inp ∧ post.pairs pair = none
  | ⟨_, .moduleOp (.rollbackArtifact i pair), _, .Ok (), post, _⟩ =>
    ∃ inp, post.inputs i = some inp ∧ drained inp ∧ post.pairs pair = none
  | ⟨_, .moduleOp (.rollbackArtifact i pair), _, .Err _, post, _⟩ =>
    ∃ inp, post.inputs i = some inp ∧ post.pairs pair = none
  | ⟨_, .moduleOp (.importArtifact i arg bytes _), _, .Ok tag, post, obs⟩ =>
    ∃ inp, post.inputs i = some inp ∧ drained inp ∧ maskOf inp = [] ∧ obs.removedKeys = [] ∧
      (∀ r ∈ obs.installedDelta, lookupDeclInMap inp.env.decls r.1 = Result.ok (some r.2)) ∧
      obs.installedDelta.Perm (orderedRows inp.views arg.index obs.installedDelta) ∧
      ∃ recs, decodeSection bytes = some recs ∧ recs.manifest.tag = tag
  | ⟨_, .moduleOp (.importArtifact i _ _ _), _, .Err _, post, _⟩ => ∃ inp, post.inputs i = some inp
  | ⟨_, .session _, _, _, _, _⟩ | ⟨_, .later _, _, _, _, _⟩ => False

/-- A product published at event `idx` with producing cut `cut`: the commit at `idx` returned its bytes and digest
and recorded it, and its producing cut is the receiver's catalogue after the commit. -/
def PhysicalProductAt {LaterOp : Type → Type} (p : EndPrefix LaterOp) (idx : Nat) (product : ProductReturn)
    (cut : ModuleHistory) : Prop :=
  ∃ ev inp,
    p[idx]? = some ev ∧
    ev.call = .moduleOp (ModuleOp.commitArtifact product.input product.pair product.arg product.tag) ∧
    HEq ev.ret (core.result.Result.Ok (product.bytes, product.digest) :
      core.result.Result (WireBytes × Digest) KernelError) ∧
    ev.post.products idx = some product ∧
    ev.post.inputs product.input = some inp ∧
    drained inp ∧
    MaskedCatalogueEq inp (moduleCutEntries cut)

/-- The physical accounting of module observations: the session kinds by `ModuleSessionPhysicalAt`, a module
boundary by its effects, and a product by the commit that returned it, whose producing cut is the receiver's
catalogue after the commit. -/
def ModulePhysicalAt {LaterOp : Type → Type} (p : EndPrefix LaterOp) : ModuleObs LaterOp → Prop
  | .moduleBoundary idx ev => p[idx]? = some ev ∧ ModuleBoundaryEffects ev
  | .productObs idx product cut => PhysicalProductAt p idx product cut
  | o => ModuleSessionPhysicalAt p o

end Leap.EndStatement
