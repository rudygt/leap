module

public import LeapRefinement.EndStatement.ModuleJournal
public import LeapRefinement.Decode
public import LeapRefinement.EndStatement.Statement
public import ModuleTheory.Cuts
public import LeapRefinement.EndStatement.ModuleExact

/-!
# The module journal's histories as module cuts

The journal's captured arenas, submitted records and histories as the module theory's cells, record views and
module histories over numeric handles: each handle is its word value, a name key's text is its UTF-8 reading, a row
is the view of its kernel declaration. This is the reading `ModuleWorldFamily` and the exact clauses use; the
session translation of the refinement (`Layered.Session.v`) is the same reading at `U32` handles.
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.SessionTheory Leap.ModuleTheory

/-! ### Cells -/

def keyN : env.NameKey → Option (KeyView Nat)
  | .Root => some .root
  | .Str p s => (strToUTF8? s).map (KeyView.str p.val)
  | .Num p n => some (.num p.val n.val)

def levelN : level_ast.Univ → LevelView Nat
  | .Zero => .zero
  | .Param n => .param n.val
  | .Succ u => .succ u.val
  | .Max a b => .max a.val b.val
  | .IMax a b => .imax a.val b.val

def nodeN : expr_ast.Node → NodeView Nat
  | .Bound i => .bound i.val
  | .Free f => .free f.val
  | .«Sort» l => .sort l.val
  | .Const n us => .const n.val ((UniverseArgs.toList us).map (·.val))
  | .App a b => .app a.val b.val
  | .Lam a b => .lam a.val b.val
  | .Pi a b => .pi a.val b.val
  | .Let a b c => .letE a.val b.val c.val
  | .Proj n i a => .proj n.val i.val a.val
  | .Nat k => .natLit k.val
  | .Str s => .strLit s

/-- Captured arenas as cells over numeric handles. -/
def cellsN (a : CapturedArenas) : Cells Nat where
  nameCount := a.nameCount
  levelCount := a.levelCount
  nodeCount := a.nodeCount
  key i := (a.keys i).bind keyN
  level i := (a.levels i).map levelN
  node i := (a.nodes i).map nodeN

/-! ### Rows and declarations -/

def hintsN : env.Hints → Metalean.Export.Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

def safetyN : declaration.Safety → Metalean.Export.Safety
  | .Safe => .safe
  | .Unsafe => .unsafe
  | .Partial => .partial

def quotKindN : declaration.QuotientKind → Metalean.Export.QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

def kindN : env.Kind → KindView Nat
  | .Axiom => .axiomRow
  | .Definition v h => .definition v.val (hintsN h)
  | .Opaque => .opaqueRow
  | .Inductive np ni ctors rec refl nst all res idx =>
    .former np.val ni.val (ctors.val.map (·.val)) rec refl nst.val (all.val.map (·.val)) res.val idx.val
  | .Constructor p np nf => .ctor p.val np.val nf.val
  | .Recursor np ni nm nmin rules k parent =>
    .recursor np.val ni.val nm.val nmin.val (rules.val.map fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩) k
      parent.val
  | .Quot s => .quotient s

def identityN : env.Identity → IdentityView Nat
  | .Body v th => .body v.val th
  | .Theorem h => .theoremHash h.val
  | .Inductive np ni ctors all nst rec refl uns =>
    .former np.val ni.val (ctors.val.map (·.val)) (all.val.map (·.val)) nst.val rec refl uns
  | .Constructor p np nf uns => .ctor p.val np.val nf.val uns

/-- A kernel declaration as its row. -/
def rowN (d : env.Decl) : RowView Nat where
  «name» := d.«name».val
  params := d.params.val.map (·.val)
  ty := d.ty.val
  kind := kindN d.kind
  unsafeFlag := d.unsafe_
  partialFlag := d.«partial»
  identity := d.identity.map identityN

def sigN (s : declaration.Signature) : SignatureView Nat := ⟨s.«name».val, s.params.val.map (·.val), s.ty.val⟩

def ctorN (c : declaration.Constructor) : SubmittedCtor Nat := ⟨sigN c.signature, c.fields.val, c.unsafe_⟩

def formerN (t : declaration.Inductive) : SubmittedFormer Nat :=
  ⟨sigN t.signature, t.indices.val, t.constructors.val.map ctorN, t.unsafe_⟩

def defN (d : declaration.MutualDefinition) : SubmittedDef Nat := ⟨sigN d.signature, d.value.val, hintsN d.hints⟩

/-- A submitted declaration as its view. -/
def declN : declaration.Declaration → DeclView Nat
  | .Axiom sig u => .axiomRow (sigN sig) u
  | .Definition sig v h s => .definition ⟨sigN sig, v.val, hintsN h⟩ (safetyN s)
  | .Theorem sig v => .theoremRow (sigN sig) v.val
  | .Opaque sig v u => .opaqueRow (sigN sig) v.val u
  | .Inductive blk => .block blk.params.val (blk.types.val.map formerN)
  | .Quotient sig k => .quotient (sigN sig) (quotKindN k)
  | .MutualDefinitions defs s => .mutualDefs (defs.val.map defN) (safetyN s)

/-- A submitted record as its view. -/
def recordN (q : SubmittedRecord) : RecordView Nat where
  epoch := q.epoch
  eventIdx := q.captured.eventIdx
  submitted := declN q.captured.decl
  before := cellsN q.captured.preArenas
  expectedNames := q.captured.expectedNames.map (·.val)
  submittedSafe := q.captured.submittedSafe
  rows := q.rows.rows.map fun x => (x.1.val, rowN x.2)
  removed := q.rows.removed.map (·.val)
  after := cellsN q.rows.postArenas

/-! ### Histories -/

/-- A session history as a module history: its records pushed in order above its fresh root. -/
def historyN : HistoryCut → Leap.ModuleTheory.ModuleHistory Nat
  | .fresh e => .fresh e
  | .snoc h q => .submitted (historyN h) (recordN q)

/-! ### Acquisitions -/

open ModuleWire in
/-- A directory block's group as the replay block's tag. -/
def groupTagN : BlockGroup → Fin 5
  | .single => 0
  | .«inductive» => 1
  | .«unsafe» => 2
  | .«partial» => 3
  | .bootstrapInductive => 4

/-- The display of an installed key in view data `views`: its copy's display, else the key itself
(`committed_display_name`, `parse/views.rs:921-923`). The replay registers each member's directory display there
(`artifact/decls.rs:713,740`, `parse/views.rs:420-455`). -/
noncomputable def displayN (views : ViewData) (key : U32) : Nat := by
  classical
  exact if h : ∃ d, lookupU32Key views.copy_of key = Result.ok (some d) then (Classical.choose h).val else key.val

/-- The qualified section of an acquisition record. -/
def AcquisitionRecord.sectionId (a : AcquisitionRecord) : ModuleWire.SectionId := importSectionId a.arg a.digest

open ModuleWire in
/-- The replay blocks of an acquisition from its decoded directory: block `bi` of the directory, its members at
consecutive declaration addresses from `start`, each with the installed row in directory order at that position,
its receiver placement at the import event, its key, its display and the cells after the import. -/
noncomputable def replayBlocksN (a : AcquisitionRecord) (rows : List (U32 × env.Decl)) :
    Nat → Nat → List DirBlock → List (ReplayBlock Nat)
  | _, _, [] => []
  | bi, start, blk :: bs =>
    { epoch := a.input
      importEvent := a.event
      sectionId := a.sectionId
      blockIndex := bi
      groupTag := groupTagN blk.group
      rows := (List.range blk.members.length).filterMap fun m => (rows[start + m]?).map fun r =>
        { address := ⟨a.sectionId, .decl, start + m⟩
          blockIndex := bi
          memberIndex := m
          addressMember := ⟨blk.digest, m.toUInt32⟩
          atReceiver := ⟨a.input, a.event, start + m⟩
          display := displayN a.views r.1
          key := r.1.val
          installed := rowN r.2
          cells := cellsN a.delta.postArenas } } ::
      replayBlocksN a rows (bi + 1) (start + blk.members.length) bs

/-- An acquisition as the module theory's: its event, receiver epoch, module, section, bytes, tag and the replay
blocks of its decoded directory over its rows in directory order. -/
noncomputable def acquisitionN (a : AcquisitionRecord) : Acquisition Nat where
  epoch := a.input
  event := a.event
  moduleIndex := a.arg.index.val
  sectionId := a.sectionId
  bytes := a.bytes
  returnedTag := a.tag
  blocks := match ModuleWire.decodeSection a.bytes with
    | some recs => replayBlocksN a a.orderedRows 0 0 recs.directory
    | none => []

/-- A module history as the module theory's: a session history's records, an import's acquisition, and the
submissions settled after it. -/
noncomputable def moduleHistoryN : Leap.EndStatement.ModuleHistory → Leap.ModuleTheory.ModuleHistory Nat
  | .base h => historyN h
  | .imported pred a suffix =>
    suffix.foldl (fun h q => .submitted h (recordN q)) (.imported (moduleHistoryN pred) (acquisitionN a))

/-! ### Directory positions -/

/-- A `filterMap` over the first `n` positions that keeps `n` entries skips none: its `i`-th entry is the image of
`i`. -/
theorem filterMap_range_getElem? {α : Type} (f : Nat → Option α) :
    ∀ n, ((List.range n).filterMap f).length = n → ∀ i < n, ((List.range n).filterMap f)[i]? = f i ∧ (f i).isSome
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hlen, i, hi => by
    rw [List.range_succ, List.filterMap_append] at hlen ⊢
    have hle := List.length_filterMap_le f (List.range n)
    rw [List.length_range] at hle
    cases hfn : f n with
    | none =>
      simp [hfn] at hlen
      omega
    | some y =>
      simp only [List.filterMap_cons, hfn, List.filterMap_nil, List.length_append, List.length_cons,
        List.length_nil] at hlen ⊢
      have hn : ((List.range n).filterMap f).length = n := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨h1, h2⟩ := filterMap_range_getElem? f n hn i hi
        rw [List.getElem?_append_left (by omega)]
        exact ⟨h1, h2⟩
      · rw [List.getElem?_append_right (by omega), hn, Nat.sub_self]
        simp [hfn]

/-- Under the import's rearrangement clause, the `i`-th row in directory order is the delta's row at the `i`-th
registered key, for every position of the delta: `acquisitionRows` numbers the rows by their directory positions. -/
theorem orderedRows_getElem? {views : ViewData} {index : U32} {rows : List (U32 × env.Decl)}
    (perm : rows.Perm (orderedRows views index rows)) {i : Nat} (hi : i < rows.length) :
    ∃ e k, registryEntry views index = some e ∧ registeredKey e i = some k ∧
      (orderedRows views index rows)[i]? = rows.find? (·.1 = k) ∧ (rows.find? (·.1 = k)).isSome := by
  have hlen := perm.length_eq
  unfold orderedRows at hlen ⊢
  cases he : registryEntry views index with
  | none => simp only [he, List.length_nil] at hlen; omega
  | some e =>
    simp only [he] at hlen ⊢
    obtain ⟨h1, h2⟩ := filterMap_range_getElem? _ rows.length hlen.symm i hi
    cases hk : registeredKey e i with
    | none => simp [hk] at h2
    | some k =>
      simp only [hk, Option.bind_some] at h1 h2
      exact ⟨e, k, rfl, hk, h1, h2⟩

/-! ### The receiver of an import -/

/-- The qualified section of a registry entry. -/
noncomputable def entrySection (e : parse.artifact.Installed) : Option ModuleWire.SectionId :=
  (strToUTF8? e.«name»).map fun n => ⟨n, digestAtReturn e.toolchain, digestAtReturn e.hash⟩

/-- The installed key of a dependency declaration address in view data `views`: the key at the address's index of
the registered module whose section is the address's. At most one registered module has a given section: a module
of a name already entered is refused (`parse/views.rs:182-184`), and the section carries the name. -/
noncomputable def registryKey (views : ViewData) (x : ModuleWire.RowAddress) : Option U32 := by
  classical
  exact if h : ∃ (m : U32) (e : parse.artifact.Installed) (k : U32), registryEntry views m = some e ∧
      entrySection e = some x.sectionId ∧ x.table = .decl ∧ registeredKey e x.index = some k
    then some (Classical.choose (Classical.choose_spec (Classical.choose_spec h))) else none

/-- Section `sid` is registered in `views` as module `m` or one of its transitive direct imports. -/
inductive InRegistryClosure (views : ViewData) : U32 → ModuleWire.SectionId → Prop
  | self {m : U32} {e : parse.artifact.Installed} {sid : ModuleWire.SectionId} :
      registryEntry views m = some e → entrySection e = some sid → InRegistryClosure views m sid
  | dep {m d : U32} {e : parse.artifact.Installed} {sid : ModuleWire.SectionId} :
      registryEntry views m = some e → d ∈ e.direct.val → InRegistryClosure views d sid →
        InRegistryClosure views m sid

/-- The receiver of an import above `pred`, read off the journal: the acquisition's replay blocks; a local declaration
address placed at its directory position at the import event, a dependency address at the placement of its
registered key in the receiver's cut; the row of the receiver's cut at each placement; and as masked the dependency
addresses whose module and display the import's partial axioms name (`select_partial_axioms`,
`parse/views.rs:222-257`). -/
noncomputable def receiverDeltaN (pred : Leap.EndStatement.ModuleHistory) (a : AcquisitionRecord) :
    ReceiverDelta := by
  classical
  let cut := (moduleHistoryN (.imported pred a ([] : List SubmittedRecord))).cut
  let byKey : Nat → Option Placement := fun k => ((cut.rows id).find? (·.row.name = k)).map (·.occ)
  let depKey : ModuleWire.RowAddress → Option Nat := fun x =>
    if x.sectionId ≠ a.sectionId ∧ InRegistryClosure a.views a.arg.index x.sectionId then
      (registryKey a.views x).map (·.val)
    else none
  exact
  { blocks := (acquisitionN a).blocks
    place := fun x =>
      if x.sectionId = a.sectionId ∧ x.table = .decl ∧ x.index < a.orderedRows.length then
        some ⟨a.input, a.event, x.index⟩
      else (depKey x).bind byKey
    byKey := byKey
    depKey := depKey
    rowAt := fun o => (cut.rows id).find? (·.occ = o)
    masked := fun x => decide (∃ md ∈ a.arg.partialAxioms, ∃ e k, registryEntry a.views md.1 = some e ∧
      entrySection e = some x.sectionId ∧ registryKey a.views x = some k ∧ displayN a.views k = md.2.val) }

/-! ### Physical placements in a selection -/

/-- The module journal after event `idx` of a prefix. -/
noncomputable def journalAfter {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    (p : EndPrefix LaterOp) (idx : Nat) : ModuleJournal :=
  (moduleScan I (p.take (idx + 1))).1

/-- The physical placement of a declaration address at a cut whose view data is `views`, for module `m`: when the
address is a declaration of `m`'s section or of a section in its transitive imports, the cut's row at the key the
registry gives the address. -/
noncomputable def physicalPlacement (cut : ModuleCut Nat) (views : ViewData) (m : U32) (x : ModuleWire.RowAddress) :
    Option Placement := by
  classical
  exact if x.table = .decl ∧ InRegistryClosure views m x.sectionId then
    (registryKey views x).bind fun k => ((cut.rows id).find? (·.row.name = k.val)).map (·.occ)
  else none

/-- The physical placement of an address at an acquisition's receiver, after the import. -/
noncomputable def acqPlacement {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    {p : EndPrefix LaterOp} (a : Acq p) (x : ModuleWire.RowAddress) : Option Placement :=
  match ((journalAfter I p a.event).segments a.value.input).getLast? with
  | some seg => physicalPlacement (moduleHistoryN (.imported seg.pred seg.acquisition ([] : List SubmittedRecord))).cut
      seg.acquisition.views a.value.arg.index x
  | none => none

/-- The physical placement of an address at a product's producing cut, after the commit. -/
noncomputable def writerPlacement {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    {p : EndPrefix LaterOp} (w : Product p) (x : ModuleWire.RowAddress) : Option Placement :=
  match (journalAfter I p w.event).products w.event, p[w.event].post.inputs w.value.input with
  | some (_, cut), some inp => physicalPlacement (moduleHistoryN cut).cut inp.views w.value.arg.index x
  | _, _ => none

end Leap.EndStatement
