module

public import LeapRefinement.EndStatement.ModuleWireView
public import LeapRefinement.EndStatement.ModuleSources
public import LeapRefinement.EndStatement.ModulePlans
public import LeapRefinement.EndStatement.ModuleStatement
public import ModuleTheory.Invariant
public import ModuleTheory.Ledger

/-!
# Section sources, receivers and replay

`ideas/kernel-soundness/module-interface.md`, "Evidence plans, external sources and replay" and "Source and overlap
equations": a section source with its virtual items and prefixes, the equation of a section's bytes with a source
(`EncodesSection`, `ExternalBytesEq`), the receiver's delta of an import, the placement of a source at a receiver
(`Placed`, `PlacedDelta`) and the replay equation of an acquisition (`ReplayEq`).

A source's row judgments are the module theory's steps at the source's own prefixes (`LeafPrefixesOK` for a leaf,
`CutOKM` of the producing cut for a writer). The row clause of `EncodesSection` says which role a safe row has, not
that the row is realized; those two carry the realization.
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open CategoryTheory Metalean Metalean.Checker.Value Leap.SessionTheory Leap.ModuleTheory
open ModuleWire

/-! ### Sources -/

/-- A section source: its completed world over the private seed, its cells with the slot of every qualified name,
level, term and declaration row and the address bound at each declaration slot, its local and dependency declaration
addresses with their source placements and rows, its ordered local blocks with their prefix worlds, its qualified
dependencies, its axiom ledger, its format projection, and the cut of its dependency items with its local items,
one per local block. -/
structure SectionSource where
  world : TWorld
  cells : Cells Nat
  slot : RowAddress → Option Nat
  boundAddress : Nat → Option RowAddress
  localDomain : Finset RowAddress
  depDomain : Finset RowAddress
  sourcePlacement : RowAddress → Option Placement
  atRow : RowAddress → Option (PlacedRow Nat)
  localBlocks : List (List RowAddress)
  dependencies : List SectionId
  prefixes : PrefixFamily world localBlocks
  ledger : List ModuleAxiom
  formatFields : SectionRecords
  dependencyCut : ModuleCut Nat
  localItems : List (ModuleItem Nat)

/-- The role of a source address in the completed source world. -/
def SectionSource.role (S : SectionSource) (x : RowAddress) : Option (RoleCoord (ζ := S.world.ζ)) :=
  (S.sourcePlacement x).bind S.world.coord

/-- `sourcePrefix S j`: the dependency cut with the first `j` local items pushed. -/
def SectionSource.sourcePrefix (S : SectionSource) (j : Nat) : ModuleCut Nat :=
  (S.localItems.take j).foldl ModuleCut.push S.dependencyCut

/-- The sections a manifest references, which its wire slots index, at its toolchain. -/
def referencedSections (recs : SectionRecords) : List SectionId :=
  recs.manifest.sparse.map fun d => ⟨d.1, recs.manifest.toolchain, d.2⟩

/-- The declaration addresses of a section's records. -/
def localDeclAddresses (sid : SectionId) (recs : SectionRecords) : Finset RowAddress :=
  ((List.range recs.payload.length).map fun i => (⟨sid, .decl, i⟩ : RowAddress)).toFinset

/-- `SourceRealizesRow` (amended 2026-12-07): the safe row at `x` stands in local block `j`, its block adds a role at
its placement, and every later block carries that coordinate along its arrow, up to the last prefix, which is the
completed world (`PrefixFamily.last`). That the row is realized is the step's, at the prefix (`LeafPrefixesOK` for a
leaf, `CutOKM` of the producing cut for a writer). -/
def SourceRealizesRow (S : SectionSource) (x : RowAddress) : Prop :=
  ∃ (j : Fin S.localBlocks.length) (o : Placement) (rc : RoleCoord (ζ := (S.prefixes.atPrefix j.succ).ζ)),
    x ∈ S.localBlocks[j] ∧ S.sourcePlacement x = some o ∧ (o, rc) ∈ S.prefixes.addedRoles j ∧
    (S.prefixes.atPrefix j.succ).coord o = some rc ∧
    ∀ k : Fin S.localBlocks.length, j < k →
      (S.prefixes.atPrefix k.succ).coord o =
        ((S.prefixes.atPrefix k.castSucc).coord o).map (·.map (S.prefixes.extension k).sigs)

/-- The qualified address a wire reference names: the section's own row at the self slot, else the row of the
referenced section at that slot (`resolveRef`; the slot indexes the manifest's referenced list, `manifest::read_references`,
`artifact/manifest.rs:94-123`, `artifact/arena.rs:420-425`). -/
def wireAddress (sid : SectionId) (deps : List SectionId) (table : TableKind) (w : WireRow) : Option RowAddress :=
  if w.slot = 0xffffffff then some ⟨sid, table, w.index.toNat⟩
  else (deps[w.slot.toNat]?).map fun d => ⟨d, table, w.index.toNat⟩

/-- A name record as the key view it encodes. -/
def wireKeyView (rN : WireRow → Nat) : NameRec → KeyView Nat
  | .root => .root
  | .str p c => .str (rN p) c
  | .num p limbs => .num (rN p) (wireNatVal limbs)

/-- The declaration addresses of a directory, block by block in order, members at consecutive indices. -/
def directoryAddresses (sid : SectionId) : Nat → List DirBlock → List (List RowAddress)
  | _, [] => []
  | start, b :: bs =>
    ((List.range b.members.length).map fun m => (⟨sid, .decl, start + m⟩ : RowAddress)) ::
      directoryAddresses sid (start + b.members.length) bs

/-- `EncodesSection sid bytes S` (`ExternalBytesEq` of the plan, for any section's bytes; amended 2026-12-07): the
bytes decode to the source's format projection; every wire reference of a table stands for the source slot of the
address it names; the section's own names, levels and terms are the source's cells at their slots; each local
declaration address has a slot bound to it, whose key is its directory display's; the local blocks are the
directory's, in order; the dependencies are the manifest's; a dependency address is a declaration of another section;
and each local address carries its decoded record as its row, in the source's cells, with the role a safe row's
block adds and no role on an unsafe row. Equality of the dependency addresses with the declarations of the
transitive imports is `Placed.domain` at the receiver. -/
def EncodesSection (sid : SectionId) (bytes : WireBytes) (S : SectionSource) : Prop :=
  ∃ (recs : SectionRecords) (srcN srcD srcL srcT : WireRow → Nat),
    decodeSection bytes = some recs ∧ S.formatFields = recs ∧
    (∀ w x, wireAddress sid (referencedSections recs) .name w = some x → S.slot x = some (srcN w)) ∧
    (∀ w x, wireAddress sid (referencedSections recs) .decl w = some x → S.slot x = some (srcD w)) ∧
    (∀ w x, wireAddress sid (referencedSections recs) .level w = some x → S.slot x = some (srcL w)) ∧
    (∀ w x, wireAddress sid (referencedSections recs) .term w = some x → S.slot x = some (srcT w)) ∧
    (∀ (i : Nat) (rec : NameRec), recs.names[i]? = some rec →
      ∃ n, S.slot ⟨sid, .name, i⟩ = some n ∧ S.cells.key n = some (wireKeyView srcN rec)) ∧
    (∀ (i : Nat) (rec : LevelRec), recs.levels[i]? = some rec →
      ∃ n, S.slot ⟨sid, .level, i⟩ = some n ∧ S.cells.level n = some (wireLevelView srcN srcL rec)) ∧
    (∀ (i : Nat) (rec : TermRec), recs.terms[i]? = some rec →
      ∃ n, S.slot ⟨sid, .term, i⟩ = some n ∧ S.cells.node n = some (wireNodeView srcD srcL srcT rec)) ∧
    S.localBlocks = directoryAddresses sid 0 recs.directory ∧
    S.localDomain = localDeclAddresses sid recs ∧
    S.localBlocks.flatten.toFinset = S.localDomain ∧
    (∀ (b : Nat) (blk : DirBlock) (m : Nat) (mem : DirMember) (x : RowAddress),
      recs.directory[b]? = some blk → blk.members[m]? = some mem →
      (directoryAddresses sid 0 recs.directory)[b]? >>= (·[m]?) = some x →
      ∃ n, S.slot x = some n ∧ S.boundAddress n = some x ∧ S.cells.key n = S.cells.key (srcN mem.display)) ∧
    (∃ direct sparse, manifestDependencies bytes = some (direct, sparse) ∧ S.dependencies = direct ++ sparse) ∧
    (∀ x ∈ S.depDomain, x.sectionId ≠ sid ∧ x.table = .decl) ∧
    ∀ x ∈ S.localDomain, ∃ (rec : PayloadRec) (sr : PlacedRow Nat) (n : Nat),
      recs.payload[x.index]? = some rec ∧ S.slot x = some n ∧ S.atRow x = some sr ∧
      S.sourcePlacement x = some sr.occ ∧ sr.cells = S.cells ∧ sr.row = wireRowView n srcN srcD srcL srcT rec ∧
      sr.safeRecord = decide sr.row.Safe ∧
      (if sr.row.Safe then SourceRealizesRow S x else S.role x = none)

/-- The qualified section of an import: its module's name and toolchain and the digest it was given. An acquisition
(`EndEvent.acquisition`, `ModuleGraph.lean:340`) and the journal's acquisition record both carry the event's digest
argument. -/
def importSectionId (arg : ModuleArg) (digest : Digest) : SectionId := ⟨arg.«name», arg.toolchain, digest⟩

/-- The qualified section of an acquisition. -/
def Acq.sectionId {LaterOp : Type → Type} {p : EndPrefix LaterOp} (a : Acq p) : SectionId :=
  importSectionId a.value.arg a.value.expected

/-- The qualified section of a product. -/
def Product.sectionId {LaterOp : Type → Type} {p : EndPrefix LaterOp} (w : Product p) : SectionId :=
  ⟨w.value.arg.«name», w.value.arg.toolchain, w.value.digest⟩

/-- `ExternalBytesEq a S` (amended 2026-12-07): the acquired bytes encode `S`. -/
def ExternalBytesEq {LaterOp : Type → Type} {p : EndPrefix LaterOp} (a : Acq p) (S : SectionSource) : Prop :=
  EncodesSection a.sectionId a.bytes S

/-! ### Receivers -/

/-- The receiver of an import: the replayed blocks, the placement of each local and dependency declaration address,
the placement of each declaration key, the key of each dependency address, the effective row at each placement,
and the dependency addresses the view's partial-axiom mask presents as axioms. The import's physical clause fixes
every field at its event. -/
structure ReceiverDelta where
  blocks : List (ReplayBlock Nat)
  place : RowAddress → Option Placement
  byKey : Nat → Option Placement
  depKey : RowAddress → Option Nat
  rowAt : Placement → Option (PlacedRow Nat)
  masked : RowAddress → Bool

/-- The placements the replay installs. -/
def ReceiverDelta.newOccurrences (e : ReceiverDelta) : List Placement :=
  e.blocks.flatMap fun b => b.rows.map (·.atReceiver)

/-- A row as a partial-axiom mask presents it: an unsafe axiom of its signature, as `maskedAxiom`. -/
def maskedRowView (r : RowView Nat) : RowView Nat :=
  { r with kind := .axiomRow, unsafeFlag := true, partialFlag := false, identity := none }

/-- The source row of `x` as the receiver's view presents it. -/
def effectivePlacedRow (e : ReceiverDelta) (x : RowAddress) (r : RowView Nat) : RowView Nat :=
  if e.masked x then maskedRowView r else r

/-! ### Placement of a source at a receiver -/

/-- Two worlds with the same private seed. -/
def SameSeed (V W : TWorld) : Prop :=
  W.ζseed = V.ζseed ∧ HEq W.seedEnv V.seedEnv ∧ HEq W.seedFromPUnit V.seedFromPUnit

/-- The composite of a chain of environment extensions. -/
def composeWorldExt : ∀ {k : Nat} (W : Fin (k + 1) → TWorld)
    (_ : ∀ j : Fin k, (W j.castSucc).E.as ⟶ (W j.succ).E.as), (W 0).E.as ⟶ (W (Fin.last k)).E.as
  | 0, _, _ => Env.Prefix.refl
  | _ + 1, W, ext =>
    Env.Prefix.trans (composeWorldExt (fun j => W j.castSucc) (fun j => ext j.castSucc)) (ext (Fin.last _))

/-- `StepSquare`: the receiver arrow maps each old source head as the next morphism does on its extension. -/
def StepSquare {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement} (m₀ : WMor Ws₀ Wt₀ φ)
    (m₁ : WMor Ws₁ Wt₁ φ) (exts : Ws₀.E.as ⟶ Ws₁.E.as) (extt : Wt₀.E.as ⟶ Wt₁.E.as) : Prop :=
  ∀ {sig} (η : Head Ws₀.ζ sig), m₁.ρ.apply (η.map exts.sigs) = (m₀.ρ.apply η).map extt.sigs

/-- `PlacedDelta S e V W`: receiver worlds from `V` to `W` along the source's local blocks, with a morphism from
each source prefix, the receiver arrow and extension square of each block, the receiver's effective row at each
placed address as the relocated source row, the roles at the completed world, the recursor permission at every
prefix, and the ledger extension. -/
structure PlacedDelta (S : SectionSource) (e : ReceiverDelta) (V W : TWorld) where
  shape : e.blocks.length = S.localBlocks.length
  recv : Fin (S.localBlocks.length + 1) → TWorld
  first : recv 0 = V
  last : recv (Fin.last S.localBlocks.length) = W
  place : Placement → Placement
  placeAgrees : ∀ x os or, S.sourcePlacement x = some os → e.place x = some or → place os = or
  mor : ∀ j, WMor (S.prefixes.atPrefix j) (recv j) place
  receiverExtensions : ∀ j : Fin S.localBlocks.length, (recv j.castSucc).E.as ⟶ (recv j.succ).E.as
  step : ∀ j : Fin S.localBlocks.length,
    ExtAt (mor j.castSucc) (S.prefixes.extension j) (S.prefixes.addedRoles j) (recv j.succ)
      (receiverExtensions j) (mor j.succ)
  square : ∀ j : Fin S.localBlocks.length,
    StepSquare (mor j.castSucc) (mor j.succ) (S.prefixes.extension j) (receiverExtensions j)
  rows : ∀ x o, e.place x = some o →
    ∃ sr rr ρ, S.atRow x = some sr ∧ e.rowAt o = some rr ∧
      RowPlaced sr.cells rr.cells ρ (effectivePlacedRow e x sr.row) rr.row
  roles : ∀ x o, e.place x = some o →
    W.coord o = (S.role x).map (Layered.Check.roleCoordMapHead
      (cast (by rw [S.prefixes.last, last]) (mor (Fin.last S.localBlocks.length)) : WMor S.world W place).ρ)
  recAllowed : ∀ j {ι : IndSig} (η : Head (S.prefixes.atPrefix j).ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ),
    ((recv j).E.get ((mor j).ρ.apply η)).block.RecAllowed ls v ↔
      ((S.prefixes.atPrefix j).E.get η).block.RecAllowed ls v

/-- The morphism from the completed source world into the receiver's last world. -/
def PlacedDelta.finalMor {S : SectionSource} {e : ReceiverDelta} {V W : TWorld} (d : PlacedDelta S e V W) :
    WMor S.world W d.place :=
  cast (by rw [S.prefixes.last, d.last]) (d.mor (Fin.last S.localBlocks.length))

/-- The composite receiver arrow of a placed delta, from `V` to `W`. -/
def PlacedDelta.composedExt {S : SectionSource} {e : ReceiverDelta} {V W : TWorld} (d : PlacedDelta S e V W) :
    V.E.as ⟶ W.E.as :=
  cast (by rw [d.first, d.last]) (composeWorldExt d.recv d.receiverExtensions)

/-- `LedgerExtensionAt`: the composite arrow maps every axiom of `V`, an axiom role of a placed source address is
its transported head at the receiver placement, and every axiom of `W` not in `V` is such a placed role. -/
def LedgerExtensionAt {S : SectionSource} {e : ReceiverDelta} {V W : TWorld} (d : PlacedDelta S e V W) : Prop :=
  (∀ (nl : Nat) (η : Head V.ζ (.const .axiom nl)) (o : Placement),
    V.coord o = some (.const .axiom nl η) → W.coord o = some (.const .axiom nl (η.map d.composedExt.sigs))) ∧
  (∀ (x : RowAddress) (o : Placement) (nl : Nat) (η : Head S.world.ζ (.const .axiom nl)),
    e.place x = some o → S.role x = some (.const .axiom nl η) →
      W.coord o = some (.const .axiom nl (d.finalMor.ρ.apply η))) ∧
  (∀ (o : Placement) (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    W.coord o = some (.const .axiom nl η) → V.coord o = none →
      ∃ x ηs, e.place x = some o ∧ S.role x = some (.const .axiom nl ηs) ∧ η = d.finalMor.ρ.apply ηs)

/-- `AboveSeedExtendsByPlacedDelta`: the receiver keeps its seed and its above-seed arrow extends by the composite. -/
def AboveSeedExtendsByPlacedDelta {S : SectionSource} {e : ReceiverDelta} (V W : TWorld)
    (d : PlacedDelta S e V W) : Prop :=
  SameSeed V W ∧ HEq (Env.Prefix.trans V.aboveSeed d.composedExt) W.aboveSeed

/-- `Placed S e V W`: the receiver's placement map has the source's local and dependency addresses as domain, is
injective, maps the local addresses onto the replay's new occurrences and each dependency address to the installed
placement of its key, and carries a placed delta with its above-seed extension and ledger extension. -/
structure Placed (S : SectionSource) (e : ReceiverDelta) (V W : TWorld) : Prop where
  domain : ∀ x, (e.place x).isSome ↔ x ∈ S.localDomain ∨ x ∈ S.depDomain
  injective : ∀ {x y o}, e.place x = some o → e.place y = some o → x = y
  installed : ∀ o, (∃ x ∈ S.localDomain, e.place x = some o) ↔ o ∈ e.newOccurrences
  dependencies : ∀ x ∈ S.depDomain, ∃ key, e.depKey x = some key ∧ e.place x = e.byKey key
  ordered : ∃ d : PlacedDelta S e V W, AboveSeedExtendsByPlacedDelta V W d ∧ LedgerExtensionAt d

/-! ### Replay -/

/-- A selected source of an acquisition: an outside root, or an eligible earlier writer with its projection. -/
inductive SelectedNode {LaterOp : Type → Type} {p : EndPrefix LaterOp} (a : Acq p) where
  | external (source : SectionSource)
  | writer (w : Product p) (source : SectionSource)

def SelectedNode.source {LaterOp : Type → Type} {p : EndPrefix LaterOp} {a : Acq p} :
    SelectedNode a → SectionSource
  | .external s => s
  | .writer _ s => s

/-- A selected node matches its acquisition: the bytes encode its source, and a writer is eligible. -/
def SelectedNode.MatchesAcquisition {LaterOp : Type → Type} {p : EndPrefix LaterOp} {a : Acq p} :
    SelectedNode a → Prop
  | .external s => ExternalBytesEq a s
  | .writer w s => Eligible w a ∧ ExternalBytesEq a s

/-- `ReplayEq`: an acquisition has selected nodes, its receiver keeps the seed, and every node matches the
acquisition and is placed at its receiver from `V` to `W`. -/
def ReplayEq {LaterOp : Type → Type} {p : EndPrefix LaterOp} {a : Acq p} (nodes : List (SelectedNode a))
    (e : ReceiverDelta) (V W : TWorld) : Prop :=
  nodes ≠ [] ∧ SameSeed V W ∧ ∀ n ∈ nodes, n.MatchesAcquisition ∧ Placed n.source e V W

end Leap.EndStatement
