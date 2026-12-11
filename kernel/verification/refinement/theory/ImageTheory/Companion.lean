module

public import ImageTheory.Chain
public import ModuleTheory.Replay

/-!
# The selected evidence of a virtual push (B1)

`ItemReads` states, at the level of cuts and capture data, what a placement of an item reads: the
item placement with one relocation per source row, the placed rows, installed references, quotient
captures and axiom reads. The same relation describes a source push's reads from its origin's home
(`SourceAt`, recorded by the selected history, absent at a home item) and a virtual push's reads from
its source push (`Companion`, supplied by the encoding). For a push that consumes a record, the
selection fixes one retained record of the home with the home's certified step and its counterparts
in the source and virtual pushes (`RecordChain`), each leg a `RecordLeg` with one keep flag and the
home's quotient operands carried through. Composed through the intermediate row and record, these
give the virtual push's reads from the home, from which, with the facts of the diagram, R and B1d
take their transport hypotheses.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- The reads of `x` pushed on `s` from `x₀` pushed on `s₀` over the placement `φ`: the item placement,
one relocation per row of `x₀`, the rows placed under it, the installed references and quotient
captures through it, and the axiom reads. -/
structure ItemReads (C : CaptureData Nat) (O : Origins Nat) (φ : Placement → Placement)
    (s₀ : ModuleCut Nat) (x₀ : ModuleItem Nat) (s : ModuleCut Nat) (x : ModuleItem Nat) where
  place : ItemPlaced O φ x₀ x
  reloc : PlacedRow Nat → Reloc
  rel : ∀ r₀ ∈ x₀.rows id, ∀ r ∈ x.rows id, r.occ = φ r₀.occ →
    RowPlaced r₀.cells r.cells (reloc r₀) r₀.row r.row
  refs : ∀ r₀ ∈ x₀.rows id, ∀ r ∈ x.rows id, r.occ = φ r₀.occ → ∀ site, RowReadSite.InRow r₀.row site →
    RefsPlacedAt φ (reloc r₀) (capAt id C (s₀.push x₀) r₀.occ (.installed site))
      (capAt id C (s.push x) r.occ (.installed (RowReadSite.reloc (reloc r₀) site)))
      (RowOperand r₀) (RowSpelling r₀)
  capPlaced : ∀ r₀ ∈ x₀.rows id, ∀ tag, r₀.row.kind = .quotient tag → CapturePlaced C φ r₀.occ (φ r₀.occ)
  axiomSites : ∀ r₀ ∈ x₀.rows id, r₀.safeRecord = true → r₀.row.kind = .axiomRow →
    ∀ r ∈ x.rows id, r.occ = φ r₀.occ →
    TreePlaced (C.capture r₀.occ (axiomSite x₀)).cells (C.capture r.occ (axiomSite x)).cells
      (reloc r₀) r₀.row.ty ∧
    RefsPlacedAt φ (reloc r₀) (capAt id C s₀ r₀.occ (axiomSite x₀)) (capAt id C s r.occ (axiomSite x))
      (TreeDeclOperand (C.capture r₀.occ (axiomSite x₀)).cells r₀.row.ty)
      (TreeSpelling (C.capture r₀.occ (axiomSite x₀)).cells r₀.row.ty)

/-- One leg of a record chain: the record `q'` at `occ'`, read on `s`, is the placed counterpart over
`φ` and `ρ` of the record `q` at `occ`, read on `s₀`, under the keep flag `keep`: the same safety, the
placed declaration of a safe record (a flagged record's only in that it is not a safe mutual
definition), the placed signature and kept value of a safe record, and for a safe quotient the
placed prerequisites and the operands `ops` of `q`'s signature site resolving to their placements. -/
def RecordLeg (C : CaptureData Nat) (φ : Placement → Placement) (ρ : Reloc) (s₀ s : ModuleCut Nat)
    (keep : Bool) (ops : QuotOperands) (q : RecordView Nat) (occ : Nat → Placement) (sites : RecordSites)
    (q' : RecordView Nat) (occ' : Nat → Placement) (sites' : RecordSites) : Prop :=
  q'.submittedSafe = q.submittedSafe ∧
    (q.submittedSafe = true → DeclPlaced ρ keep q.submitted q'.submitted) ∧
    (q.submittedSafe = false → ∀ ds, q'.submitted ≠ .mutualDefs ds .safe) ∧
    occ' 0 = φ (occ 0) ∧
    (q.submittedSafe = true → ∀ sig, DeclView.sig? q.submitted = some sig →
      (sig.params.map ρ.name).Nodup ∧
      TreePlaced (capAt id C s₀ (occ 0) sites.sig).cells (capAt id C s (occ' 0) sites'.sig).cells ρ sig.ty ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.sig) (capAt id C s (occ' 0) sites'.sig) sig.ty) ∧
    (q.submittedSafe = true → ∀ v, DeclView.keptValue? keep q.submitted = some v →
      TreePlaced (capAt id C s₀ (occ 0) sites.value).cells (capAt id C s (occ' 0) sites'.value).cells ρ v ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.value) (capAt id C s (occ' 0) sites'.value) v) ∧
    (q.submittedSafe = true → ∀ sig k, q.submitted = .quotient sig k →
      CapturePlaced C φ (occ 0) (occ' 0) ∧
      ∀ n ∈ ops.handles, ∀ p, resolveAt (capAt id C s₀ (occ 0) sites.sig) n = some p →
        resolveAt (capAt id C s (occ' 0) sites'.sig) (ρ.decl n) = some (φ p))

/-- How the selected history placed a source push `σ₀.push x`: it is the home item at its home, or
the history placed it from the home over `φ` with item reads. -/
inductive SourceAt (C : CaptureData Nat) (O : Origins Nat) (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) : Type
  | home : σ₀ = O.home₀ (O.orgRec x) → x = O.homeItem (O.orgRec x) → SourceAt C O σ₀ x
  | placed (φ : Placement → Placement) :
      OriginEmbedding id O (O.home₁ (O.orgRec x)) (σ₀.push x) φ →
      ItemReads C O φ (O.home₀ (O.orgRec x)) (O.homeItem (O.orgRec x)) σ₀ x → SourceAt C O σ₀ x

/-- The selected history obtains the source reads from the transport witness
of the actual push. -/
def SourceAt.ofTransportReady {D : TDiagramM} {C : CaptureData Nat} {O : Origins Nat}
    {σ₀ : ModuleCut Nat} {x : ModuleItem Nat} {hσ : D.inDom σ₀}
    (ready : TransportReady D C O σ₀ x hσ) : SourceAt C O σ₀ x :=
  .placed ready.φ ready.embed
    { place := ready.place
      reloc := ready.reloc
      rel := ready.rel
      refs := ready.refs
      capPlaced := ready.capPlaced
      axiomSites := ready.axiomSites }

/-- The encoding's companion of a virtual push `v₀.push y` relocating the source push `σ₀.push x`
under `place`: the same origin record, the item reads and the parameters of the new rows. -/
structure Companion (C : CaptureData Nat) (O : Origins Nat) (place : Placement → Placement)
    (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat) where
  origin : O.orgRec y = O.orgRec x
  reads : ItemReads C O place σ₀ x v₀ y
  params : ∀ r ∈ y.rows id, r.row.params.Nodup

/-- A retained record of the home item of `κ` with the home's certified step at the diagram's home
worlds, and for a safe quotient the operands of its signature site bound to its captured
prerequisites. -/
def HomeRecord (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM) (κ : O.OrgRec)
    (h₀ : D.inDom (O.home₀ κ)) (h₁ : D.inDom (O.home₁ κ)) (q : RecordView Nat) (occ : Nat → Placement)
    (sites : RecordSites) (keep : Bool) (ops : QuotOperands) : Prop :=
  RetainedAt (O.homeItem κ) q occ sites keep ∧
    StepRecordAt fullInd C (O.home₀ κ) (O.home₁ κ) q occ sites keep (D.world _ h₀) (D.world _ h₁) ∧
    (q.submittedSafe = true → ∀ sig k, q.submitted = .quotient sig k →
      ops.Bind (capAt id C (O.home₀ κ) (occ 0) sites.sig) (C.quotient (occ 0)))

/-- A safe quotient record's certified step binds the operands of its signature site to its captured
prerequisites. -/
theorem quotOps_of_step {fullInd : Bool} {C : CaptureData Nat} {h t : ModuleCut Nat}
    {q : RecordView Nat} {occ : Nat → Placement} {sites : RecordSites} {keep : Bool} {W₀ W₁ : TWorld}
    (step : StepRecordAt fullInd C h t q occ sites keep W₀ W₁) (hs : q.submittedSafe = true)
    {sig : SignatureView Nat} {k : Metalean.Export.QuotKind} (hq : q.submitted = .quotient sig k) :
    ∃ ops : QuotOperands, ops.Bind (capAt id C h (occ 0) sites.sig) (C.quotient (occ 0)) := by
  unfold StepRecordAt at step
  revert step
  rw [hs, hq]
  cases k with
  | type =>
    intro step
    obtain ⟨_, _, _, _, _, ops, _, _, _, _, bind, _⟩ := step
    exact ⟨ops, bind⟩
  | _ =>
    intro step
    obtain ⟨_, _, _, _, _, _, ops, _, _, _, bind, _⟩ := step
    exact ⟨ops, bind⟩

/-- The home record of an origin whose home item is not an input's own replay, from the invariant:
the home's certified step on a retained record, with the operands its step binds. -/
theorem homeRecord_of_inv {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} (inv : Inv fullInd C O Base D) {κ : O.OrgRec} (h₀ : D.inDom (O.home₀ κ))
    (h₁ : D.inDom (O.home₁ κ))
    (certified : ∀ b, O.homeItem κ = .replay b → C.qualifiedReplay b = true) :
    ∃ q occ sites keep ops, HomeRecord fullInd C O D κ h₀ h₁ q occ sites keep ops := by
  have h₁' : D.inDom ((O.home₀ κ).push (O.homeItem κ)) := h₁
  obtain ⟨⟨real, -⟩, -⟩ := inv.«ok» _ h₁'
  unfold RealizesM at real
  obtain ⟨-, stepI⟩ := real
  obtain ⟨q, occ, sites, keep, hret, step⟩ := homeStepR stepI certified
  by_cases hq : q.submittedSafe = true ∧ ∃ sig k, q.submitted = .quotient sig k
  · obtain ⟨hs, sig, k, hsub⟩ := hq
    obtain ⟨ops, bind⟩ := quotOps_of_step step hs hsub
    exact ⟨q, occ, sites, keep, ops, hret, step, fun _ _ _ _ => bind⟩
  · refine ⟨q, occ, sites, keep, ⟨0, none, none⟩, hret, step, fun hs sig k hsub => ?_⟩
    exact absurd ⟨hs, sig, k, hsub⟩ hq

/-- The selected record chain of a virtual push that consumes a record: one retained record of the
home with its certified step, and its counterparts in the source push (absent at a home item) and the
virtual push, with one keep flag and the home's quotient operands carried through. -/
def RecordChain (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    (place : Placement → Placement) {σ₀ : ModuleCut Nat} {x : ModuleItem Nat} (src : SourceAt C O σ₀ x)
    (v₀ : ModuleCut Nat) (y : ModuleItem Nat) : Prop :=
  ∀ (h₀ : D.inDom (O.home₀ (O.orgRec x))) (h₁ : D.inDom (O.home₁ (O.orgRec x))),
    ∃ q occ sites keep ops, HomeRecord fullInd C O D (O.orgRec x) h₀ h₁ q occ sites keep ops ∧
      match src with
      | .home .. => ∃ qy occy sitesy ρy, RetainedAt y qy occy sitesy keep ∧
          RecordLeg C place ρy (O.home₀ (O.orgRec x)) v₀ keep ops q occ sites qy occy sitesy
      | .placed φ _ _ => ∃ qx occx sitesx ρx, RetainedAt x qx occx sitesx keep ∧
          RecordLeg C φ ρx (O.home₀ (O.orgRec x)) σ₀ keep ops q occ sites qx occx sitesx ∧
          ∃ qy occy sitesy ρy, RetainedAt y qy occy sitesy keep ∧
            RecordLeg C place ρy σ₀ v₀ keep (ops.reloc ρx) qx occx sitesx qy occy sitesy

/-- The selected evidence of a virtual push `v₀.push y` relocating `σ₀.push x` under `place`: the
certified classification of the home, how the history placed the source push, the encoding's
companion, and, when the virtual push consumes a record, the record chain. -/
structure PushEvidence (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    (place : Placement → Placement) (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat)
    (y : ModuleItem Nat) where
  certified : ∀ b', O.homeItem (O.orgRec x) = .replay b' → C.qualifiedReplay b' = true
  source : SourceAt C O σ₀ x
  companion : Companion C O place σ₀ x v₀ y
  record : (∀ b, y = .replay b → C.qualifiedReplay b = true) → RecordChain fullInd C O D place source v₀ y

end Leap.ImageTheory
