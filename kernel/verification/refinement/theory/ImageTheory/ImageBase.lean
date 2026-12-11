module

public import ImageTheory.BaseReady
public import ImageTheory.Thaw
public import ImageTheory.Seeds
public import ImageTheory.Virtual

/-!
# The base case of the invariant at file and thaw bases

`ImageSelection` is what the fixed selection gives the theory at an initial base: the producer cut of
a thaw, and the selected source cuts and the representative's terminal virtual cut of a file base.
`FilePlacement` relates a source cut to a file base (the theory-side fields of the interface's
placement). `ImageBase` is the base case of `RealizesM` at a file or a thaw (image interface, "Cut
and diagram at an acquired base"); it reads only worlds of cuts of the diagram, so it survives
extension (`imageBase_mono`). B3 (`thaw_world`) makes a thaw base ready from its producer.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- A selected source node of a file acquisition: its source cut and its certified presentation
from the private seed. A presentation begins at a fresh input, never at a base, so the coherence
induction descends in rank only at thaw bases. -/
structure SourceNode where
  cut : ModuleCut Nat
  presentation : ModuleCut Nat

/-- The selection's data at the initial bases. -/
structure ImageSelection where
  /-- The producer's cut at the freeze a thaw base thaws. -/
  producer : ModuleCut Nat → ModuleCut Nat
  /-- The selected source nodes of a file base, the representative first. -/
  nodes : ModuleCut Nat → List SourceNode
  /-- The terminal cut of the representative's virtual chain of a file base. -/
  terminal : ModuleCut Nat → ModuleCut Nat
  /-- The encoding of a source's capture cells into a file base's virtual chain. -/
  encode : ModuleCut Nat → Cells Nat → Cells Nat
  /-- The order of the bases in the selection: a thaw comes after its producer's base. -/
  rank : ModuleCut Nat → Nat

/-- An axiom occurrence and its image: the source occurrence holds an axiom head, the image holds
the mapped head, and its type is the mapped type. -/
def AxiomImage {Ws W : TWorld} (ρ : HeadRen Ws.ζ W.ζ) (o o' : Placement) : Prop :=
  ∃ (nl : Nat) (η : Head Ws.ζ (.const .axiom nl)), Ws.coord o = some (.const .axiom nl η) ∧
    W.coord o' = some (.const .axiom nl (ρ.apply η)) ∧
    (W.E.get (ρ.apply η)).constType = (Ws.E.get η).constType.mapHead ρ

/-- The reads of an axiom's type at its introducing capture and of its image's at its own: the
image's type root and parameters are the relocated ones, its tree is the relocated tree, and every
operand and spelling of the source tree resolved at the source's introducing capture is resolved at
the image's to the placed occurrence (X1 (ii)). -/
def AxiomReadsPlaced (C : CaptureData Nat) (place : Placement → Placement) (reloc : Reloc)
    (a a' : ModuleAxiom) : Prop :=
  a'.row.ty = reloc.node a.row.ty ∧ a'.row.params = a.row.params.map reloc.name ∧
  TreePlaced (C.capture a.occ a.site).cells (C.capture a'.occ a'.site).cells reloc a.row.ty ∧
  RefsPlacedAt place reloc (capAt id C a.intro a.occ a.site) (capAt id C a'.intro a'.occ a'.site)
    (TreeDeclOperand (C.capture a.occ a.site).cells a.row.ty)
    (TreeSpelling (C.capture a.occ a.site).cells a.row.ty)

/-- The ledgers of a source cut and a file base correspond under the placement, relocation and head
map: every safe axiom of either has its counterpart in the other at the placed occurrence, with the
mapped head and type, and its type read at the two introducing captures as placed. -/
def LedgerImageEq (C : CaptureData Nat) (place : Placement → Placement) (reloc : Reloc) {Ws W : TWorld}
    (ρ : HeadRen Ws.ζ W.ζ) (hS h : ModuleCut Nat) : Prop :=
  (∀ a ∈ hS.safeAxioms C, ∃ a' ∈ h.safeAxioms C, a'.occ = place a.occ ∧ AxiomImage ρ a.occ a'.occ ∧
    AxiomReadsPlaced C place reloc a a') ∧
  (∀ a' ∈ h.safeAxioms C, ∃ a ∈ hS.safeAxioms C, a'.occ = place a.occ ∧ AxiomImage ρ a.occ a'.occ ∧
    AxiomReadsPlaced C place reloc a a')

/-- The safe axioms of a cut with distinct row placements are at distinct occurrences. -/
theorem safeAxioms_nodup {C : CaptureData Nat} {h : ModuleCut Nat} (rows : CutRowsWF id C h) :
    ((h.safeAxioms C).map (·.occ)).Nodup :=
  (safeAxioms_occ_sublist C h).nodup rows.1

/-- The ledger correspondence is one to one on occurrences: on a cut with distinct row placements a
source axiom has exactly one counterpart, and with an injective placement a receiver axiom stands
for exactly one source axiom. -/
theorem LedgerImageEq.unique {C : CaptureData Nat} {place : Placement → Placement} {h : ModuleCut Nat}
    (rows : CutRowsWF id C h) {a : ModuleAxiom} {a₁ a₂ : ModuleAxiom}
    (h₁ : a₁ ∈ h.safeAxioms C) (h₂ : a₂ ∈ h.safeAxioms C) (o₁ : a₁.occ = place a.occ)
    (o₂ : a₂.occ = place a.occ) : a₁ = a₂ :=
  List.inj_on_of_nodup_map (safeAxioms_nodup rows) h₁ h₂ (o₁.trans o₂.symm)

theorem LedgerImageEq.unique_source {C : CaptureData Nat} {place : Placement → Placement}
    {hS : ModuleCut Nat} (rows : CutRowsWF id C hS)
    (injective : Set.InjOn place {o | o ∈ (hS.rows id).map (·.occ)}) {a' : ModuleAxiom}
    {a₁ a₂ : ModuleAxiom} (h₁ : a₁ ∈ hS.safeAxioms C) (h₂ : a₂ ∈ hS.safeAxioms C)
    (o₁ : a'.occ = place a₁.occ) (o₂ : a'.occ = place a₂.occ) : a₁ = a₂ := by
  have sub := safeAxioms_occ_sublist C hS
  have m₁ : a₁.occ ∈ (hS.rows id).map (·.occ) := sub.subset (List.mem_map_of_mem h₁)
  have m₂ : a₂.occ ∈ (hS.rows id).map (·.occ) := sub.subset (List.mem_map_of_mem h₂)
  exact List.inj_on_of_nodup_map (safeAxioms_nodup rows) h₁ h₂ (injective m₁ m₂ (o₁.symm.trans o₂))

/-- The source's selected certified presentation `p` from the private seed: a cut of the diagram
rooted at a fresh cut whose world is the source's endpoint. Its prefixes are cuts of the diagram,
whose worlds embed into the endpoint by the diagram's own extensions. -/
structure CertifiedPrefixesAt (D : TDiagramM) (p : ModuleCut Nat) (Ws : TWorld) : Prop where
  rooted : ∃ e, p.root = .fresh e
  inDom : D.inDom p
  endpoint : D.world p inDom = Ws

/-- A selected source cut placed onto a file base: the rows, origins, records, uses and quotient
captures under one placement and relocation, the world morphism onto the receiver's heads with the
transported roles, the ledger correspondence, and the source's certified presentation. -/
structure FilePlacement (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    (hS presentation h : ModuleCut Nat) (Ws W : TWorld) where
  place : Placement → Placement
  reloc : Reloc
  injective : Set.InjOn place {o | o ∈ (hS.rows id).map (·.occ)}
  records : ∀ r ∈ hS.rows id, ∃ r' ∈ h.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
    RowPlaced r.cells r'.cells reloc r.row r'.row
  onto : ∀ r' ∈ h.rows id, ∃ r ∈ hS.rows id, r'.occ = place r.occ
  origin : ∀ r ∈ hS.rows id, O.org (place r.occ) = O.org r.occ
  uses : ∀ r ∈ hS.rows id, ∀ r' ∈ h.rows id, r'.occ = place r.occ → ∀ site, RowReadSite.InRow r.row site →
    RefsPlacedAt place reloc (capAt id C hS r.occ (.installed site))
      (capAt id C h r'.occ (.installed (RowReadSite.reloc reloc site))) (RowOperand r) (RowSpelling r)
  quotient : ∀ r ∈ hS.rows id, ∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)
  map : WMor Ws W place
  ontoHeads : ∀ sig (η : Head W.ζ sig), ∃ ηs : Head Ws.ζ sig, map.ρ.apply ηs = η
  roles : ∀ r ∈ hS.rows id, W.coord (place r.occ) = (Ws.coord r.occ).map (roleCoordMapHead map.ρ)
  ledger : LedgerImageEq C place reloc map.ρ hS h
  chain : CertifiedPrefixesAt D presentation Ws

/-- The row correspondence of a file placement is a bijection when the placements of each cut are
distinct (`CutRowsWF`): each receiver row stands for exactly one source row, and each source row
for exactly one receiver row. -/
theorem FilePlacement.rows_bijective {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W)
    (nodupS : ((hS.rows id).map (·.occ)).Nodup) (nodupT : ((h.rows id).map (·.occ)).Nodup) :
    (∀ r' ∈ h.rows id, ∃ r ∈ hS.rows id, r'.occ = p.place r.occ ∧
      ∀ r₁ ∈ hS.rows id, r'.occ = p.place r₁.occ → r₁ = r) ∧
    (∀ r ∈ hS.rows id, ∃ r' ∈ h.rows id, r'.occ = p.place r.occ ∧
      ∀ r₁ ∈ h.rows id, r₁.occ = p.place r.occ → r₁ = r') := by
  constructor
  · intro r' hr'
    obtain ⟨r, hr, hocc⟩ := p.onto r' hr'
    refine ⟨r, hr, hocc, fun r₁ hr₁ hocc₁ => ?_⟩
    have same : r₁.occ = r.occ :=
      p.injective (List.mem_map_of_mem hr₁) (List.mem_map_of_mem hr) (hocc₁.symm.trans hocc)
    exact List.inj_on_of_nodup_map nodupS hr₁ hr same
  · intro r hr
    obtain ⟨r', hr', hocc, -⟩ := p.records r hr
    exact ⟨r', hr', hocc, fun r₁ hr₁ hocc₁ =>
      List.inj_on_of_nodup_map nodupT hr₁ hr' (hocc₁.trans hocc.symm)⟩

/-- The representative's placed chain: every prefix of its presentation and of the terminal virtual
cut, from their roots one push at a time, in the diagram, each the virtual image of the other, with
the placed-step morphisms of PD, ending at the presentation and the terminal cut with the
placement's own head map. -/
def RepresentativeChain (C : CaptureData Nat) (D : TDiagramM) (enc : Cells Nat → Cells Nat)
    (place : Placement → Placement) (presentation terminal : ModuleCut Nat) {Ws W : TWorld}
    (ρ : HeadRen Ws.ζ W.ζ) : Prop :=
  ∃ (k : Nat) (src tgt : Fin (k + 1) → ModuleCut Nat) (srcItem tgtItem : Fin k → ModuleItem Nat)
    (Wsj Wtj : Fin (k + 1) → TWorld) (mor : ∀ j, WMor (Wsj j) (Wtj j) place),
    Nonempty (PlacedChainW k Wsj Wtj place mor) ∧
    src 0 = presentation.root ∧ (∃ vid, tgt 0 = .fresh vid) ∧
    (∀ j : Fin k, src j.succ = (src j.castSucc).push (srcItem j)) ∧
    (∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (tgtItem j)) ∧
    (∀ j, ∃ hs : D.inDom (src j), D.world _ hs = Wsj j) ∧
    (∀ j, ∃ ht : D.inDom (tgt j), D.world _ ht = Wtj j) ∧
    (∀ j, VirtualOf C enc place (src j) (tgt j)) ∧
    src (Fin.last k) = presentation ∧ tgt (Fin.last k) = terminal ∧
    HEq (mor (Fin.last k)).ρ ρ

theorem RepresentativeChain.mono {C : CaptureData Nat} {D D' : TDiagramM} (hle : D.Le D')
    {enc : Cells Nat → Cells Nat} {place : Placement → Placement} {pres term : ModuleCut Nat}
    {Ws W : TWorld} {ρ : HeadRen Ws.ζ W.ζ} (c : RepresentativeChain C D enc place pres term ρ) :
    RepresentativeChain C D' enc place pres term ρ := by
  obtain ⟨k, src, tgt, si, ti, Wsj, Wtj, mor, pc, r₀, v₀, ss, ts, hs, ht, virt, hsrc, htgt, hρ⟩ := c
  refine ⟨k, src, tgt, si, ti, Wsj, Wtj, mor, pc, r₀, v₀, ss, ts, fun j => ?_, fun j => ?_, virt, hsrc,
    htgt, hρ⟩
  · obtain ⟨hj, e⟩ := hs j; exact ⟨hle.inDom hj, (hle.world hj _).trans e⟩
  · obtain ⟨hj, e⟩ := ht j; exact ⟨hle.inDom hj, (hle.world hj _).trans e⟩

/-- The base case of `RealizesM` at an initial base. A file base: each selected node's cut and
presentation are in the diagram with the same world up to its seed and the same rows, and the node
is placed onto the base; the first node is the representative, whose placed virtual chain under its
placement ends at the terminal cut; and its world is the terminal cut's reseeded, with the same rows
and safe axioms. A thaw: its world is its producer's, with the producer's rows and safe axioms, and
its producer's base comes earlier in the selection. -/
noncomputable def ImageBase (C : CaptureData Nat) (O : Origins Nat) (sel : ImageSelection) : BasePred :=
  fun D h hh =>
    match h, hh with
    | .fileBase e a rs, hh =>
      let h : ModuleCut Nat := .fileBase e a rs
      (∀ n ∈ sel.nodes h, ∃ (hhS : D.inDom n.cut) (hhP : D.inDom n.presentation),
        (D.world n.cut hhS).reseed = (D.world n.presentation hhP).reseed ∧
        RowsAgree id n.presentation n.cut ∧ Nonempty (FilePlacement C O D n.cut n.presentation h (D.world n.presentation hhP) (D.world h hh))) ∧
      (∃ rep rest, sel.nodes h = rep :: rest ∧ ∃ hhP : D.inDom rep.presentation,
        ∃ p : FilePlacement C O D rep.cut rep.presentation h (D.world rep.presentation hhP) (D.world h hh),
          VirtualOf C (sel.encode h) p.place rep.presentation (sel.terminal h) ∧
          RepresentativeChain C D (sel.encode h) p.place rep.presentation (sel.terminal h) p.map.ρ) ∧
      ∃ hv : D.inDom (sel.terminal h), D.world h hh = (D.world _ hv).reseed ∧
        RowsAgree id (sel.terminal h) h ∧ ∀ a, a ∈ h.safeAxioms C ↔ a ∈ (sel.terminal h).safeAxioms C
    | .thawBase e t f i rs, hh =>
      let h : ModuleCut Nat := .thawBase e t f i rs
      ∃ hw : D.inDom (sel.producer h), D.world h hh = D.world _ hw ∧
        (sel.producer h).rows id = h.rows id ∧
        (∀ a, a ∈ h.safeAxioms C ↔ a ∈ (sel.producer h).safeAxioms C) ∧
        sel.rank (sel.producer h).root < sel.rank h
    | _, _ => False

theorem CertifiedPrefixesAt.mono {D D' : TDiagramM} (hle : D.Le D') {p : ModuleCut Nat} {Ws : TWorld}
    (c : CertifiedPrefixesAt D p Ws) : CertifiedPrefixesAt D' p Ws :=
  ⟨c.rooted, hle.inDom c.inDom, (hle.world c.inDom _).trans c.endpoint⟩

/-- A file placement in a diagram is one in every extension of it. -/
def FilePlacement.mono {C : CaptureData Nat} {O : Origins Nat} {D D' : TDiagramM} (hle : D.Le D')
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W) :
    FilePlacement C O D' hS pres h Ws W :=
  { p with chain := p.chain.mono hle }

/-- The base case survives every extension of the diagram. -/
theorem imageBase_mono (C : CaptureData Nat) (O : Origins Nat) (sel : ImageSelection) (D : TDiagramM) :
    BaseMono (ImageBase C O sel) D := by
  intro D' hle h hh hh' base
  cases h with
  | fileBase e a rs =>
    obtain ⟨placed, ⟨rep, rest, hnodes, hhR, p, virt, chain⟩, hv, hw, rows, ax⟩ := base
    refine ⟨fun hS mem => ?_, ⟨rep, rest, hnodes, hle.inDom hhR, ?_⟩, hle.inDom hv, ?_, rows, ax⟩
    · obtain ⟨hhS, hhP, same, rowsP, ⟨p⟩⟩ := placed hS mem
      refine ⟨hle.inDom hhS, hle.inDom hhP, ?_, rowsP, ⟨?_⟩⟩
      · rw [hle.world hhS, hle.world hhP]; exact same
      · rw [hle.world hhP, hle.world hh]
        exact p.mono hle
    · revert p virt chain
      rw [hle.world hhR, hle.world hh]
      intro p virt chain
      exact ⟨p.mono hle, virt, chain.mono hle⟩
    · rw [hle.world hh, hle.world hv]; exact hw
  | thawBase e t f i rs =>
    obtain ⟨hw, hworld, rows, ax, rank⟩ := base
    refine ⟨hle.inDom hw, ?_, rows, ax, rank⟩
    rw [hle.world hh, hle.world hw]; exact hworld
  | fresh => exact base.elim
  | push => exact base.elim

/-- The ledger of a cut is the ledger of another with the same world and the same safe axioms. -/
theorem ledgerM_of_same {C : CaptureData Nat} {D : TDiagramM} {h h' : ModuleCut Nat}
    {hh : D.inDom h} {hh' : D.inDom h'} (world : D.world h hh = D.world h' hh')
    (axioms : ∀ a, a ∈ h.safeAxioms C ↔ a ∈ h'.safeAxioms C) (l : LedgerM C D h' hh') :
    LedgerM C D h hh := by
  unfold LedgerM at l ⊢
  rw [world]
  exact ⟨fun a ha => l.1 a ((axioms a).mp ha), fun nl η => by
    obtain ⟨a, ha, hl, hco⟩ := l.2 nl η
    exact ⟨a, (axioms a).mpr ha, hl, hco⟩⟩

/-- B3: a thaw base whose world is its producer's is ready, given the producer's quotient
uniqueness and, at each read site it demands beyond its installed fields, a demand of the producer
or the reserved clause directly. -/
theorem thaw_world {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    {e t f i : Nat} {rs : List (PlacedRow Nat)} (fresh : ¬ D.inDom (.thawBase e t f i rs))
    (hw : D.inDom (sel.producer (.thawBase e t f i rs)))
    (hrows : (sel.producer (.thawBase e t f i rs)).rows id = rs)
    (axioms : ∀ a, a ∈ (ModuleCut.thawBase e t f i rs).safeAxioms C ↔
      a ∈ (sel.producer (.thawBase e t f i rs)).safeAxioms C)
    (unique : QuotUniqueAt id C (sel.producer (.thawBase e t f i rs)))
    (rank : sel.rank (sel.producer (.thawBase e t f i rs)).root < sel.rank (.thawBase e t f i rs))
    (hcov : ∀ o site, NotInstalled site → C.entryDemand (.thawBase e t f i rs) o site →
      C.entryDemand (sel.producer (.thawBase e t f i rs)) o site ∨
        Reserved (D.world _ hw)
          (TWorld.chkAt (D.world _ hw) (capAt id C (.thawBase e t f i rs) o site))) :
    BaseReady C O (ImageBase C O sel)
      (D.extend (.thawBase e t f i rs) (D.world _ hw) (closes_base D (h := .thawBase e t f i rs) trivial)) (.thawBase e t f i rs)
      (.inr rfl) := by
  let θ : ModuleCut Nat := .thawBase e t f i rs
  let w := sel.producer θ
  let D' := D.extend θ (D.world w hw) (closes_base D (h := .thawBase e t f i rs) trivial)
  have hle : D.Le D' := D.extend_le _ _ _
  have hW : D'.world θ (.inr rfl) = D.world w hw := extend_world_new fresh _
  have hw' : D'.inDom w := hle.inDom hw
  have hWw : D'.world w hw' = D.world w hw := hle.world hw hw'
  obtain ⟨⟨-, wf, cat, ledger⟩, sem⟩ := inv.«ok» w hw
  obtain ⟨semθ, uniqueθ, orgθ⟩ := thaw_transfer id C hrows hcov sem O
  refine ⟨?_, ?_, ?_, ?_, ?_, uniqueθ.mpr unique, orgθ.mpr (inv.orgInj w hw), ?_⟩
  · exact ⟨hw', hW.trans hWw.symm, hrows, axioms, rank⟩
  · rw [hW]; exact wf
  · rw [hW]; exact (thaw_catOKM hrows _).mpr cat
  · exact ledgerM_of_same (hW.trans hWw.symm) axioms (LedgerM.mono hle hw hw' ledger)
  · rw [hW]; exact semθ
  · rw [hW]; exact fun η => inv.former w hw η

/-- B3 with B5: the invariant extends by a thaw base at its producer's world. -/
theorem thaw_extends {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    {e t f i : Nat} {rs : List (PlacedRow Nat)} (fresh : ¬ D.inDom (.thawBase e t f i rs))
    (hw : D.inDom (sel.producer (.thawBase e t f i rs)))
    (hrows : (sel.producer (.thawBase e t f i rs)).rows id = rs)
    (axioms : ∀ a, a ∈ (ModuleCut.thawBase e t f i rs).safeAxioms C ↔
      a ∈ (sel.producer (.thawBase e t f i rs)).safeAxioms C)
    (unique : QuotUniqueAt id C (sel.producer (.thawBase e t f i rs)))
    (rank : sel.rank (sel.producer (.thawBase e t f i rs)).root < sel.rank (.thawBase e t f i rs))
    (hcov : ∀ o site, NotInstalled site → C.entryDemand (.thawBase e t f i rs) o site →
      C.entryDemand (sel.producer (.thawBase e t f i rs)) o site ∨
        Reserved (D.world _ hw)
          (TWorld.chkAt (D.world _ hw) (capAt id C (.thawBase e t f i rs) o site))) :
    Inv fullInd C O (ImageBase C O sel)
      (D.extend (.thawBase e t f i rs) (D.world _ hw) (closes_base D (h := .thawBase e t f i rs) trivial)) :=
  inv_extend_base inv (imageBase_mono C O sel D) (h := .thawBase e t f i rs) trivial fresh
    (thaw_world inv fresh hw hrows axioms unique rank hcov)

/-- The ledger of a cut whose world is another's reseeded, with the same safe axioms. -/
theorem ledgerM_of_reseed {C : CaptureData Nat} {D : TDiagramM} {h h' : ModuleCut Nat}
    {hh : D.inDom h} {hh' : D.inDom h'} (world : D.world h hh = (D.world h' hh').reseed)
    (axioms : ∀ a, a ∈ h.safeAxioms C ↔ a ∈ h'.safeAxioms C) (l : LedgerM C D h' hh') :
    LedgerM C D h hh := by
  unfold LedgerM at l ⊢
  rw [world]
  exact ⟨fun a ha => l.1 a ((axioms a).mp ha), fun nl η => by
    obtain ⟨a, ha, hl, hco⟩ := l.2 nl η
    exact ⟨a, (axioms a).mpr ha, hl, hco⟩⟩

/-- B0 for the module coupling. -/
theorem cutSemM_reseed (C : CaptureData Nat) (h : ModuleCut Nat) (W : TWorld) :
    CutSemM id C h W → CutSemM id C h W.reseed :=
  fun S => ⟨S.rows, S.ctorKind, S.quotGroups, S.quotKind,
    fun o site hd => (reserved_reseed W _).mpr (S.reserved o site hd), S.propProj⟩

/-- B1, the base at the end of the chain: a file base whose rows are those of the representative's
terminal virtual cut, at that cut's reseeded world, is ready, given its placements, its ledger tie,
its quotient uniqueness (B6) and the cover of its demands beyond installed fields. -/
theorem file_world {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    {e a : Nat} {rs : List (PlacedRow Nat)} (fresh : ¬ D.inDom (.fileBase e a rs))
    (hv : D.inDom (sel.terminal (.fileBase e a rs)))
    (rows : RowsAgree id (sel.terminal (.fileBase e a rs)) (.fileBase e a rs))
    (placed : ∀ n ∈ sel.nodes (.fileBase e a rs), ∃ (hhS : D.inDom n.cut) (hhP : D.inDom n.presentation),
      (D.world n.cut hhS).reseed = (D.world n.presentation hhP).reseed ∧
      RowsAgree id n.presentation n.cut ∧ Nonempty (FilePlacement C O D n.cut n.presentation (.fileBase e a rs) (D.world n.presentation hhP)
        (D.world _ hv).reseed))
    (representative : ∃ rep rest, sel.nodes (.fileBase e a rs) = rep :: rest ∧
      ∃ hhP : D.inDom rep.presentation,
      ∃ p : FilePlacement C O D rep.cut rep.presentation (.fileBase e a rs) (D.world rep.presentation hhP)
        (D.world _ hv).reseed,
        VirtualOf C (sel.encode (.fileBase e a rs)) p.place rep.presentation
          (sel.terminal (.fileBase e a rs)) ∧
        RepresentativeChain C D (sel.encode (.fileBase e a rs)) p.place rep.presentation
          (sel.terminal (.fileBase e a rs)) p.map.ρ)
    (axioms : ∀ x, x ∈ (ModuleCut.fileBase e a rs).safeAxioms C ↔
      x ∈ (sel.terminal (.fileBase e a rs)).safeAxioms C)
    (unique : QuotUniqueAt id C (.fileBase e a rs))
    (hcov : ∀ o site, NotInstalled site → C.entryDemand (.fileBase e a rs) o site →
      C.entryDemand (sel.terminal (.fileBase e a rs)) o site ∨
        Reserved (D.world _ hv) (TWorld.chkAt (D.world _ hv) (capAt id C (.fileBase e a rs) o site))) :
    BaseReady C O (ImageBase C O sel)
      (D.extend (.fileBase e a rs) (D.world _ hv).reseed (closes_base D (h := .fileBase e a rs) trivial))
      (.fileBase e a rs) (.inr rfl) := by
  let h : ModuleCut Nat := .fileBase e a rs
  let v := sel.terminal h
  let D' := D.extend h (D.world v hv).reseed (closes_base D (h := h) trivial)
  have hle : D.Le D' := D.extend_le _ _ _
  have hW : D'.world h (.inr rfl) = (D.world v hv).reseed := extend_world_new fresh _
  have hv' : D'.inDom v := hle.inDom hv
  have hWv : D'.world v hv' = D.world v hv := hle.world hv hv'
  obtain ⟨⟨-, wf, cat, ledger⟩, sem⟩ := inv.«ok» v hv
  obtain ⟨rep, rest, hnodes, hhR, pR, virt, chain⟩ := representative
  refine ⟨⟨fun hS mem => ?_, ⟨rep, rest, hnodes, hle.inDom hhR, ?_⟩, hv', ?_, rows, axioms⟩, ?_, ?_, ?_, ?_,
    unique, ?_, ?_⟩
  · obtain ⟨hhS, hhP, same, rowsP, ⟨p⟩⟩ := placed hS mem
    refine ⟨hle.inDom hhS, hle.inDom hhP, ?_, rowsP, ⟨?_⟩⟩
    · rw [hle.world hhS, hle.world hhP]; exact same
    · rw [hle.world hhP, hW]
      exact p.mono hle
  · revert pR virt chain
    rw [hle.world hhR, hW]
    intro pR virt chain
    exact ⟨pR.mono hle, virt, chain.mono hle⟩
  · rw [hW, hWv]
  · rw [hW]; exact wf
  · rw [hW]; exact (catOKM_reseed _ _).mp ((catOKM_ext rows _).mp cat)
  · exact ledgerM_of_reseed (hW.trans (by rw [hWv])) axioms (LedgerM.mono hle hv hv' ledger)
  · rw [hW]; exact cutSemM_reseed C h _ (cutSemM_transfer id C rows hcov sem)
  · exact (orgInj_ext id O rows).mp (inv.orgInj v hv)
  · rw [hW]; exact fun η => inv.former v hv η

end Leap.ImageTheory
