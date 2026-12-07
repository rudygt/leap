module

public import LeapRefinement.EndStatement.ModuleExact
public import LeapRefinement.EndStatement.ModuleTranslation

/-!
# Evidence plans and root sources

`ideas/kernel-soundness/module-interface.md`, "Evidence plans, external sources and replay" and "Source and overlap
equations": the finite plan of an acquisition (`SectionPlan`), its leaves, the assignment of a source to each leaf,
and what a leaf source satisfies at each of its prefixes (`LeafPrefixesOK`) and at its completed world
(`CatalogueAndLedgerAtRoot`).

The acquisitions an observation needs (`AcquisitionSupporting`) and those a product's slice needs (`NeedsAt`) are
parameters here; the module family names them.
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open CategoryTheory Metalean Metalean.Checker.Value Leap.SessionTheory Leap.ModuleTheory
open ModuleWire

/-- A finite evidence plan of an acquisition: an outside root when no earlier product is eligible, or an eligible
earlier product with a plan for every acquisition its slice needs. -/
inductive SectionPlan {LaterOp : Type → Type} {p : EndPrefix LaterOp} (NeedsAt : Product p → List (Acq p)) :
    Acq p → Type where
  | external (a : Acq p) (h : ∀ w : Product p, ¬ Eligible w a) : SectionPlan NeedsAt a
  | writer (a : Acq p) (w : Product p) (h : Eligible w a) (child : ∀ a' ∈ NeedsAt w, SectionPlan NeedsAt a') :
      SectionPlan NeedsAt a

/-- The outside roots of a plan. -/
def SectionPlan.leaves {LaterOp : Type → Type} {p : EndPrefix LaterOp} {NeedsAt : Product p → List (Acq p)} :
    {a : Acq p} → SectionPlan NeedsAt a → List (Acq p)
  | _, .external a _ => [a]
  | _, .writer _ w _ child => (NeedsAt w).attach.flatMap fun ⟨a', h⟩ => (child a' h).leaves

/-- A plan for every acquisition in `support`. -/
def EvidencePlan {LaterOp : Type → Type} {p : EndPrefix LaterOp} (NeedsAt : Product p → List (Acq p))
    (support : List (Acq p)) : Type :=
  ∀ a ∈ support, SectionPlan NeedsAt a

/-- The outside roots of an evidence plan. -/
def unionLeaves {LaterOp : Type → Type} {p : EndPrefix LaterOp} {NeedsAt : Product p → List (Acq p)}
    {support : List (Acq p)} (plans : EvidencePlan NeedsAt support) : List (Acq p) :=
  support.attach.flatMap fun ⟨a, h⟩ => (plans a h).leaves

/-- A source for every outside root. -/
def RootAssignment {LaterOp : Type → Type} {p : EndPrefix LaterOp} (L : List (Acq p)) : Type :=
  (a : { x : Acq p // x ∈ L }) → SectionSource

/-- The virtual local items of a leaf source: one replay block per local block, whose rows are the block's
addresses in order, each at its source placement with its row in the source's cells. -/
def LeafItems (S : SectionSource) : Prop :=
  S.localItems.length = S.localBlocks.length ∧
  ∀ (j : Nat) (x : ModuleItem Nat), S.localItems[j]? = some x → ∃ b addrs, x = .replay b ∧
    S.localBlocks[j]? = some addrs ∧ b.rows.map (·.address) = addrs ∧
    ∀ r ∈ b.rows, S.sourcePlacement r.address = some r.atReceiver ∧ r.cells = S.cells ∧
      ∃ sr, S.atRow r.address = some sr ∧ sr.occ = r.atReceiver ∧ sr.row = r.installed

/-- `LedgerEq` at a source prefix (amended 2026-12-07): every safe axiom of the prefix's cut has an axiom role at its
occurrence, and every axiom head of the prefix world has a safe axiom of the cut. The type of each axiom is the one
its own step reads (`StepConstAt`), and for a dependency axiom the one its anchor carries. -/
def PrefixLedgerEq (C : CaptureData Nat) (h : ModuleCut Nat) (W : TWorld) : Prop :=
  (∀ a ∈ h.safeAxioms C, ∃ η : Head W.ζ (.const .axiom a.row.params.length),
    W.coord a.occ = some (.const .axiom a.row.params.length η)) ∧
  ∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ a ∈ h.safeAxioms C, a.row.params.length = nl ∧ W.coord a.occ = some (.const .axiom nl η)

/-- `LeafPrefixesOK` (L1, L2): the leaf's virtual items are its rows, and at every prefix its cut has unique
quotients, a well-formed world, an exact catalogue, coupled rows and its ledger; every local item is a certified
step between consecutive prefix worlds, with the prefix family's arrow and roles. -/
structure LeafPrefixesOK (fullInd : Bool) (C : CaptureData Nat) (S : SectionSource) : Prop where
  items : LeafItems S
  quotUnique : ∀ j : Fin (S.localBlocks.length + 1), QuotUniqueAt id C (S.sourcePrefix j)
  envWF : ∀ j : Fin (S.localBlocks.length + 1), EnvWF (S.prefixes.atPrefix j).E
  catOK : ∀ j : Fin (S.localBlocks.length + 1), CatOKM (S.sourcePrefix j) (S.prefixes.atPrefix j)
  cutSem : ∀ j : Fin (S.localBlocks.length + 1), CutSemM id C (S.sourcePrefix j) (S.prefixes.atPrefix j)
  ledger : ∀ j : Fin (S.localBlocks.length + 1), PrefixLedgerEq C (S.sourcePrefix j) (S.prefixes.atPrefix j)
  steps : ∀ (j : Fin S.localBlocks.length) (x : ModuleItem Nat), S.localItems[j.val]? = some x →
    StepR fullInd C (S.sourcePrefix j) x (S.prefixes.atPrefix j.castSucc) (S.prefixes.atPrefix j.succ) ∧
      BindingsExtendT (S.prefixes.atPrefix j.castSucc) (S.prefixes.atPrefix j.succ) (S.prefixes.extension j)
        (S.prefixes.addedRoles j)

/-- `CatalogueAndLedgerAtRoot` (amended 2026-12-07): the completed world's catalogue is exact for the source's whole
cut, every public role of it is bound (`CatOKM`), and the source's ledger is the cut's safe axioms in order. -/
structure CatalogueAndLedgerAtRoot (C : CaptureData Nat) (S : SectionSource) : Prop where
  catalogue : CatOKM (S.sourcePrefix S.localBlocks.length) S.world
  ledger : S.ledger = (S.sourcePrefix S.localBlocks.length).safeAxioms C

/-- `ExactProductAt` at a writer use: the producing cut is realized in the diagram; the product's bytes encode the
writer's source `S`; the source's last prefix is the producing slice `slice` (the producing cut's dependency
installations and local delta in order of production), and each of its prefixes is a cut of the diagram whose world
is the source's prefix world, the last being the completed world (`PrefixFamily.last`); and the source's catalogue
and ledger hold at its completed world. -/
def ExactProductAt {LaterOp : Type → Type} {p : EndPrefix LaterOp} (fullInd : Bool) (C : CaptureData Nat)
    (O : Origins Nat) (Base : BasePred) (D : TDiagramM) (w : Product p) (cut slice : ModuleCut Nat)
    (S : SectionSource) : Prop :=
  ∃ hc : D.inDom cut, CutOKM fullInd C O Base D cut hc ∧
    EncodesSection w.sectionId w.bytes S ∧
    S.sourcePrefix S.localBlocks.length = slice ∧
    (∀ j : Fin (S.localBlocks.length + 1), ∃ hj : D.inDom (S.sourcePrefix j),
      D.world (S.sourcePrefix j) hj = S.prefixes.atPrefix j) ∧
    CatalogueAndLedgerAtRoot C S

/-! ### Anchors of the fixed sources (L3) -/

/-- A finite list of dependency packages, each a source for a qualified section. -/
abbrev DependencyPackages : Type := List (ModuleWire.SectionId × SectionSource)

/-- `realizesDependencyCut packages S` (L3): the source's dependency cut is a sequence of replay items pushed on a
fresh root; its prefix worlds run from the common seed (`freshT`) to the source's first prefix world; each item is a
retained step between consecutive worlds; each replayed item has a morphism from the package of its section into
the world after it, which places every address of the item, at the item's row; and the dependency addresses are
exactly the addresses of the items, each at its row's placement with its row. -/
structure DependencyRealization (fullInd : Bool) (C : CaptureData Nat) (packages : DependencyPackages)
    (S : SectionSource) where
  epoch : Nat
  items : List (ReplayBlock Nat)
  cut : S.dependencyCut = items.foldl (fun h b => h.push (.replay b)) (.fresh epoch)
  worlds : Fin (items.length + 1) → TWorld
  first : worlds 0 = freshT
  last : worlds (Fin.last items.length) = S.prefixes.atPrefix 0
  steps : ∀ j : Fin items.length,
    StepR fullInd C ((items.take j).foldl (fun h b => h.push (.replay b)) (.fresh epoch)) (.replay items[j])
      (worlds j.castSucc) (worlds j.succ)
  packaged : ∀ j : Fin items.length,
    ∃ (P : SectionSource) (φ : Placement → Placement), (items[j].sectionId, P) ∈ packages ∧
      Nonempty (WMor P.world (worlds j.succ) φ) ∧
      ∀ r ∈ items[j].rows, ∃ o, P.sourcePlacement r.address = some o ∧ φ o = r.atReceiver
  depRows : ∀ x, x ∈ S.depDomain ↔ ∃ (j : Fin items.length) (r : ReplayRow Nat), r ∈ items[j].rows ∧ r.address = x
  depPlaced : ∀ (j : Fin items.length) (r : ReplayRow Nat), r ∈ items[j].rows →
    S.sourcePlacement r.address = some r.atReceiver ∧
      ∃ sr, S.atRow r.address = some sr ∧ sr.occ = r.atReceiver ∧ sr.row = r.installed

/-- A source's own dependency packages: every package of the list, and the source itself, realizes its dependency
cut from the list. -/
def PackagesRealize (fullInd : Bool) (C : CaptureData Nat) (packages : DependencyPackages) (S : SectionSource) :
    Prop :=
  Nonempty (DependencyRealization fullInd C packages S) ∧
    ∀ P ∈ packages, Nonempty (DependencyRealization fullInd C packages P.2)

/-- A node of the forced identification of a selection: an acquisition's receiver, a writer's producing cut, or the
`k`-th dependency package of a fixed source. -/
inductive AnchorNode {LaterOp : Type → Type} {p : EndPrefix LaterOp} (L : List (Acq p)) where
  | acq (a : Acq p)
  | writer (w : Product p)
  | package (a : { x : Acq p // x ∈ L }) (k : Nat)

/-- An edge of the forced identification (`module-interface.md`, "Comparing two origins"). Every edge identifies
one qualified address with itself: addresses carry their section. Two nodes that place the address at one physical
installation; an acquisition and the writer its plan selects; a fixed source and its package of the address's
section; a package and its package of the address's section. -/
inductive ForcedEdge {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    {p : EndPrefix LaterOp} {L : List (Acq p)} (selects : Acq p → Product p → Prop) (R : RootAssignment L)
    (packages : { x : Acq p // x ∈ L } → DependencyPackages) :
    AnchorNode L × ModuleWire.RowAddress → AnchorNode L × ModuleWire.RowAddress → Prop
  | acqs {a a' : Acq p} {x : ModuleWire.RowAddress} {o : Placement} :
      acqPlacement I a x = some o → acqPlacement I a' x = some o → ForcedEdge I selects R packages (.acq a, x) (.acq a', x)
  | acqWriter {a : Acq p} {w : Product p} {x : ModuleWire.RowAddress} {o : Placement} :
      acqPlacement I a x = some o → writerPlacement I w x = some o →
        ForcedEdge I selects R packages (.acq a, x) (.writer w, x)
  | writers {w w' : Product p} {x : ModuleWire.RowAddress} {o : Placement} :
      writerPlacement I w x = some o → writerPlacement I w' x = some o →
        ForcedEdge I selects R packages (.writer w, x) (.writer w', x)
  | select {a : Acq p} {w : Product p} {x : ModuleWire.RowAddress} :
      selects a w → (acqPlacement I a x).isSome → (writerPlacement I w x).isSome →
        ForcedEdge I selects R packages (.acq a, x) (.writer w, x)
  | leafPackage {a : { x : Acq p // x ∈ L }} {k : Nat} {sid : ModuleWire.SectionId} {P : SectionSource}
      {x : ModuleWire.RowAddress} :
      x ∈ (R a).depDomain → (packages a)[k]? = some (sid, P) → x.sectionId = sid →
        ForcedEdge I selects R packages (.acq a.val, x) (.package a k, x)
  | packagePackage {a : { x : Acq p // x ∈ L }} {k k' : Nat} {sidk sid : ModuleWire.SectionId}
      {Pk P : SectionSource} {x : ModuleWire.RowAddress} :
      (packages a)[k]? = some (sidk, Pk) → x ∈ Pk.depDomain → (packages a)[k']? = some (sid, P) → x.sectionId = sid →
        ForcedEdge I selects R packages (.package a k, x) (.package a k', x)

/-- The fixed source at a node, if it has one: an outside root's, or one of its packages. -/
noncomputable def AnchorNode.source {LaterOp : Type → Type} {p : EndPrefix LaterOp} {L : List (Acq p)}
    (R : RootAssignment L) (packages : { x : Acq p // x ∈ L } → DependencyPackages) :
    AnchorNode L → Option SectionSource
  | .acq a => by classical exact if h : a ∈ L then some (R ⟨a, h⟩) else none
  | .writer _ => none
  | .package a k => ((packages a)[k]?).map (·.2)

/-- The private seed head of a world. -/
def seedHead (W : TWorld) : Head W.ζ (.inductive PUnit.sig) :=
  (Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs

/-- `agreesAt` (L3): two fixed sources agree on the addresses `D` their component joins between them, at the anchor
`x`. A common environment over the matched heads maps injectively into both worlds (`EnvMap`, with decorations), its seed to both
seeds; every head of it is the seed or the head of a role at an address of `D`; at every address of `D` the two
sources have a role or neither does, the two being the images of one common role; and at `x` the two rows are one
relocated row. The entry of each matched head is so written over matched heads only, and the ledger and the
prerequisites an entry names (the `Eq` of a quotient) are carried by the roles and `EnvMap`. -/
def AgreesAt (A B : SectionSource) (D : ModuleWire.RowAddress → Prop) (x : ModuleWire.RowAddress) : Prop :=
  ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (decor₀ : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)), Option (IndBlockDecor E₀ η))
    (i : HeadRen ζ₀ A.world.ζ) (ρ : HeadRen ζ₀ B.world.ζ) (s₀ : Head ζ₀ (.inductive PUnit.sig)),
    i.Injective ∧ ρ.Injective ∧ Layered.Check.EnvMap E₀ A.world.E i ∧ Layered.Check.EnvMap E₀ B.world.E ρ ∧
    (∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)),
      A.world.indDecor (i.apply η) = (decor₀ η).map (Layered.Check.indBlockDecorMapHead i) ∧
      B.world.indDecor (ρ.apply η) = (decor₀ η).map (Layered.Check.indBlockDecorMapHead ρ)) ∧
    i.apply s₀ = seedHead A.world ∧ ρ.apply s₀ = seedHead B.world ∧
    (∀ {sig : Sig} (η : Head ζ₀ sig), (i.apply η).position = (seedHead A.world).position ∨
      ∃ y rc, D y ∧ A.role y = some rc ∧ rc.entryIndex = (i.apply η).position) ∧
    (∀ y, D y → ((A.role y).isNone ↔ (B.role y).isNone) ∧
      ∀ rc, A.role y = some rc → ∃ rc₀, rc = Layered.Check.roleCoordMapHead i rc₀ ∧
        B.role y = some (Layered.Check.roleCoordMapHead ρ rc₀)) ∧
    ∀ ra rb, A.atRow x = some ra → B.atRow x = some rb → ∃ ρr, RowPlaced ra.cells rb.cells ρr ra.row rb.row

/-- The writers a plan selects for its acquisitions. -/
def SectionPlan.Selects {LaterOp : Type → Type} {p : EndPrefix LaterOp} {NeedsAt : Product p → List (Acq p)} :
    {a : Acq p} → SectionPlan NeedsAt a → Acq p → Product p → Prop
  | _, .external _ _, _, _ => False
  | _, .writer a w _ child, a', w' => (a' = a ∧ w' = w) ∨ ∃ a'' h, (child a'' h).Selects a' w'

/-- `SharedDependenciesAgree` (L3, `module-interface.md`): every fixed source has its own dependency packages, which
with it realize their dependency cuts from the common seed (`realizesDependencyCut`); and any two fixed sources whose
anchors at one address are joined by a path of forced identifications (`forcedOverlap`) agree there (`agreesAt`),
against all addresses their component joins. -/
def SharedDependenciesAgree {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    {p : EndPrefix LaterOp} (fullInd : Bool) (C : CaptureData Nat) {NeedsAt : Product p → List (Acq p)}
    {support : List (Acq p)} (plans : EvidencePlan NeedsAt support) (R : RootAssignment (unionLeaves plans)) : Prop :=
  ∃ packages : { x : Acq p // x ∈ unionLeaves plans } → DependencyPackages,
    (∀ a, PackagesRealize fullInd C (packages a) (R a)) ∧
    let selects : Acq p → Product p → Prop := fun a w => ∃ a₀ h, (plans a₀ h).Selects a w
    let joined := Relation.EqvGen (ForcedEdge I selects R packages)
    ∀ (n m : AnchorNode (unionLeaves plans)) (A B : SectionSource) (x : ModuleWire.RowAddress),
      n.source R packages = some A → m.source R packages = some B → joined (n, x) (m, x) →
      AgreesAt A B (fun y => joined (n, y) (m, y)) x

/-- `RootPremises` (`module-interface.md`): every outside root's bytes encode its source, its world is well formed,
its catalogue and ledger hold at its completed world, its prefixes are coupled and certified, and the roots' shared
dependencies agree. -/
structure RootPremises {LaterOp : Type → Type} {b : BuildIdentity} (I : ArtifactInterpretation b)
    {p : EndPrefix LaterOp} (fullInd : Bool) (C : CaptureData Nat) {NeedsAt : Product p → List (Acq p)}
    {support : List (Acq p)} (plans : EvidencePlan NeedsAt support) (R : RootAssignment (unionLeaves plans)) :
    Prop where
  externalBytes : ∀ a, ExternalBytesEq a.val (R a)
  envWF : ∀ a, EnvWF (R a).world.E
  catalogue : ∀ a, CatalogueAndLedgerAtRoot C (R a)
  prefixes : ∀ a, LeafPrefixesOK fullInd C (R a)
  shared : SharedDependenciesAgree I fullInd C plans R

end Leap.EndStatement
