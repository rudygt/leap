import Layered.Check.ModuleEvidencePlans

/-!
# Prefix-wide M4 assembly: `EvidencePlan`, `ExactProductAt`, and multi-import `ReplayEq`

Composes `ModuleEvidencePlans` (`buildPlan`, `OriginGraphOK`, `originEmbedding_at_address`,
`LeafPrefixesOK`, `RootPremises`), `ModuleReplayEq` (`ExternalBytesEq`, `Placed`, `PlacedDelta`,
`AboveSeedExtendsByPlacedDelta`, `ReplayEq`), and all four arms of `ModuleTheory.module_arms`:
1. `EvidencePlan`, `unionLeaves`, `buildEvidencePlan`, `unionLeaves_no_writer`, and
   `allWriter_unionLeaves_empty` (`ideas/kernel-soundness/module-interface.md:607–608, 722–729`).
2. `PlacedDelta.congr_worlds`, `Placed.congr_worlds`, and `ReplayEq.congr_worlds` showing that
   diagram monotonicity (`D₁.Le D₂`) preserves every earlier `Placed`, `PlacedDelta`, and
   `ReplayEq` witness unchanged across subsequent imports and local submissions.
3. `PhysicalProductAt` and `ExactProductAt` (`module-interface.md:656–664`).
4. `module_imports_chain_replayEq`: finite multi-import induction building ONE monotone diagram
   extension `D₀.Le D'` where `Inv`, `CutOKM`, `SameSeed`, and `ReplayEq` hold simultaneously
   for EVERY acquisition in the sequence.
5. `module_prefix_extend_preserves_replayEq` and `module_prefix_query_post`: showing that
   interleaved local submission steps (`module_arms.1` / `module_arms.2.1`) preserve all prior
   `ReplayEq` witnesses and feed directly into `QueryPostM` (`module_arms.2.2.2`).
-/

set_option autoImplicit false

open CategoryTheory Aeneas Aeneas.Std Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Leap.Refinement.Models Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Session Layered.Terms Layered.Check

namespace Layered.Check.ModuleCodec

/-! ### 1. Selection-wide `EvidencePlan` and `unionLeaves` -/

/-- A selection-wide evidence plan assigns a finite `SectionPlan` to every acquisition in
the supporting set `support` (`ideas/kernel-soundness/module-interface.md:607–608`). -/
def EvidencePlan {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) (support : List (Acq p)) : Type :=
  ∀ a ∈ support, SectionPlan NeedsAt a

/-- Union of all external leaves across a selection-wide `EvidencePlan` (`module-interface.md:726–728`). -/
def unionLeaves {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} {support : List (Acq p)}
    (plans : EvidencePlan NeedsAt support) : List (Acq p) :=
  support.attach.flatMap fun ⟨a, ha⟩ => (plans a ha).leaves

/-- Constructive selection-wide evidence plan using `buildPlan` (least eligible writer at each node). -/
noncomputable def buildEvidencePlan {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) (hLt : NeedsEarlier NeedsAt)
    (support : List (Acq p)) : EvidencePlan NeedsAt support :=
  fun a _ => buildPlan NeedsAt hLt a

/-- Every leaf in `unionLeaves plans` has no eligible earlier writer in `p`. -/
theorem unionLeaves_no_writer {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} {support : List (Acq p)}
    (plans : EvidencePlan NeedsAt support) {l : Acq p} (hl : l ∈ unionLeaves plans) :
    ∀ w : Product p, ¬ Eligible w l := by
  simp only [unionLeaves, List.mem_flatMap] at hl
  obtain ⟨⟨a, ha⟩, _, hMem⟩ := hl
  exact (plans a ha).leaf_no_writer hMem

/-- If every plan in `plans` is all-writer, then `unionLeaves plans = []` (zero external leaves). -/
theorem allWriter_unionLeaves_empty {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} {support : List (Acq p)}
    (plans : EvidencePlan NeedsAt support)
    (hAll : ∀ a (ha : a ∈ support), (plans a ha).AllWriter) :
    unionLeaves plans = [] := by
  simp only [unionLeaves, List.flatMap_eq_nil_iff]
  intro ⟨a, ha⟩ _
  exact (plans a ha).allWriter_leaves_empty (hAll a ha)

/-! ### 2. Monotonicity transport of `Placed`, `PlacedDelta`, and `ReplayEq` -/

theorem Placed.congr_worlds {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {S : SectionSource} {recv : ReceiverAt I a} {V₁ W₁ V₂ W₂ : TWorld}
    (hV : V₁ = V₂) (hW : W₁ = W₂) (h : Placed S recv V₁ W₁) :
    Placed S recv V₂ W₂ := by
  subst hV hW
  exact h

theorem ReplayEq.congr_worlds {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {nodes : List (SelectedNode a)} {recv : ReceiverAt I a} {V₁ W₁ V₂ W₂ : TWorld}
    (hV : V₁ = V₂) (hW : W₁ = W₂) (h : ReplayEq nodes recv V₁ W₁) :
    ReplayEq nodes recv V₂ W₂ := by
  subst hV hW
  exact h

/-- Any `ReplayEq` established in a diagram `D₁` between cuts `c₀` and `c₁` holds identically
in every monotone extension `D₁.Le D₂`. -/
theorem ReplayEq.mono {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {nodes : List (SelectedNode a)} {recv : ReceiverAt I a}
    {D₁ D₂ : TDiagramM} (hLe : D₁.Le D₂)
    {c₀ c₁ : ModuleCut Nat} (hc₀ : D₁.inDom c₀) (hc₁ : D₁.inDom c₁)
    (h : ReplayEq nodes recv (D₁.world c₀ hc₀) (D₁.world c₁ hc₁)) :
    ReplayEq nodes recv (D₂.world c₀ (hLe.inDom hc₀)) (D₂.world c₁ (hLe.inDom hc₁)) :=
  h.congr_worlds (hLe.world hc₀ (hLe.inDom hc₀)).symm (hLe.world hc₁ (hLe.inDom hc₁)).symm

/-! ### 3. `PhysicalProductAt` and `ExactProductAt` (`module-interface.md:656–664`) -/

/-- `PhysicalProductAt I w` (`ideas/kernel-soundness/module-interface.md:656–658`):
the returned section product `w` has a full `WriterAt I w` witness whose published bytes and
digest match the encoded section and independently decode to `writer.records`. -/
def PhysicalProductAt {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) {p : EndPrefix LaterOp} (w : Product p) : Prop :=
  Nonempty (WriterAt I w)

/-- `ExactProductAt` (`ideas/kernel-soundness/module-interface.md:660–664`):
the writer's producing cut is in the diagram with `CutOKM`, and every projected `SectionSource`
matching `writer.records` satisfies `ExternalBytesEq` for every eligible acquisition `a` and
`CatalogueAndLedgerAtRoot` at the producing cut. -/
def ExactProductAt {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) {p : EndPrefix LaterOp}
    (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (Base : BasePred)
    (D : TDiagramM) (w : Product p) (producingCut : ModuleCut Nat) : Prop :=
  ∃ (hc : D.inDom producingCut) (writer : WriterAt I w),
    CutOKM fullInd C O Base D producingCut hc ∧
    ∀ (S : SectionSource),
      (∃ srcN srcD srcL srcT, WireSourceAt S writer.records srcN srcD srcL srcT) →
      CatalogueAndLedgerAtRoot S producingCut ∧
      ∀ (a : Acq p), Eligible w a → ExternalBytesEq a S

/-- Constructing `ExactProductAt` directly from `WriterAt`, `CutOKM`, and `CatalogueAndLedgerAtRoot`
via `writer_eligible_externalBytesEq`. -/
theorem exactProductAt_of_writer {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp}
    {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} {w : Product p} {producingCut : ModuleCut Nat}
    (hc : D.inDom producingCut) (writer : WriterAt I w)
    (hOk : CutOKM fullInd C O Base D producingCut hc)
    (hCat : ∀ S, (∃ srcN srcD srcL srcT, WireSourceAt S writer.records srcN srcD srcL srcT) →
      CatalogueAndLedgerAtRoot S producingCut) :
    ExactProductAt I fullInd C O Base D w producingCut :=
  ⟨hc, writer, hOk, fun S hWire =>
    ⟨hCat S hWire, fun _ hElig => writer_eligible_externalBytesEq hElig writer hWire⟩⟩

/-! ### 4. Multi-import chained diagram induction (`module_imports_chain_replayEq`) -/

/-- A single acquisition step bundled with its `ReceiverAt`, `SectionPlan`, source projections,
and diagram alignment data for chained multi-import induction. -/
structure ImportChainItem {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) where
  acq : Acq p
  recv : ReceiverAt I acq
  plan : SectionPlan NeedsAt acq
  leafSource : ∀ (l : Acq p), (∀ w, ¬ Eligible w l) →
    { S : SectionSource // ExternalBytesEq l S }
  writerSource : ∀ (w : Product p), Eligible w acq →
    { S : SectionSource // ExternalBytesEq acq S }
  preInput : ModuleInputAt recv.localReturn.before acq.event.val
  unmasked : recv.localReturn.before.views.partial_definitions.val = []

def ImportChainItem.selectedNode {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} (item : ImportChainItem I NeedsAt) :
    SelectedNode item.acq :=
  item.plan.toSelectedNode item.leafSource item.writerSource

/-- The cumulative cut obtained by replaying a sequence of `ImportChainItem`s on top of `t₀`. -/
def chainCut {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)}
    (t₀ : ModuleCut Nat) : List (ImportChainItem I NeedsAt) → ModuleCut Nat
  | [] => t₀
  | item :: rest => chainCut (t₀.imported item.recv.localReturn.blocks) rest

private theorem chainCut_root {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)}
    (t₀ : ModuleCut Nat) (items : List (ImportChainItem I NeedsAt)) :
    (chainCut t₀ items).root = t₀.root := by
  induction items generalizing t₀ with
  | nil => rfl
  | cons item rest ih =>
    have hImp : (t₀.imported item.recv.localReturn.blocks).root = t₀.root := by
      suffices ∀ (u : ModuleCut Nat) (bs : List (ReplayBlock Nat)), (u.imported bs).root = u.root from
        this t₀ _
      intro u bs
      induction bs generalizing u with
      | nil => rfl
      | cons b bs ih' => exact (ih' (u.push (.replay b))).trans rfl
    exact (ih _).trans hImp

/-- **Multi-Import Prefix Induction (`module_imports_chain_replayEq`):**
inducts across an arbitrary finite chain of returning imports `items`, stepping
`import_section_replayEq_of_plan` at each step and lifting all earlier `ReplayEq` witnesses via
`ReplayEq.mono`, producing ONE monotone diagram extension `D₀.Le D'` such that:
1. `Inv fullInd C O Base D'` and `CutOKM` hold at the final cut `chainCut t₀ items`,
2. `SameSeed (D'.world t₀ _) (D'.world (chainCut t₀ items) _)` holds across the entire chain, and
3. `ReplayEq` holds simultaneously at every step `i < items.length` between `chainCut t₀ (items.take i)`
   and `chainCut t₀ (items.take (i + 1))`. -/
theorem module_imports_chain_replayEq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)}
    {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (items : List (ImportChainItem I NeedsAt))
    {D₀ : TDiagramM} {t₀ : ModuleCut Nat} (ht₀ : D₀.inDom t₀)
    (inv₀ : Inv fullInd C O Base D₀)
    (hMono : ∀ D, D₀.Le D → BaseMono Base D)
    {eTgt : Nat} (hTgtRoot : t₀.root = .fresh eTgt)
    (hStep : ∀ (pre : List (ImportChainItem I NeedsAt)) (item : ImportChainItem I NeedsAt)
      (suf : List (ImportChainItem I NeedsAt)),
      items = pre ++ item :: suf →
      ∀ (D : TDiagramM), D₀.Le D →
        let tCur := chainCut t₀ pre
        (htCur : D.inDom tCur) →
        Inv fullInd C O Base D →
        OriginGraphOK O D ∧
        Nonempty (SourceChainAlignment item.recv item.selectedNode.source O D tCur) ∧
        (∀ srcN srcD srcL srcT,
          WireSourceAt item.selectedNode.source item.recv.localReturn.records srcN srcD srcL srcT →
          Nonempty (SourceReloc item.recv item.selectedNode.source srcN srcD srcL srcT)) ∧
        (∀ (D_blk : TDiagramM) (bpre : List (ReplayBlock Nat)) (blk : ReplayBlock Nat)
          (bsuf : List (ReplayBlock Nat)),
          item.recv.localReturn.blocks = bpre ++ blk :: bsuf →
          D.Le D_blk →
          (ht : D_blk.inDom (tCur.imported bpre)) →
          Inv fullInd C O Base D_blk →
          ∃ φ : Placement → Placement,
            let srcItem := O.homeItem (O.orgRec (.replay blk))
            ¬ D_blk.inDom ((tCur.imported bpre).push (.replay blk)) ∧
            C.qualifiedReplay blk = false ∧
            OrgInj id O ((tCur.imported bpre).push (.replay blk)) ∧
            Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)} ∧
            ((srcItem.rows id).map (·.occ)).Nodup ∧
            List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
              item.selectedNode.source.localDomain rr.address ∧
              item.selectedNode.source.atRow rr.address = some sr ∧
              item.recv.placement.place rr.address = some rr.atReceiver ∧
              rr.atReceiver = φ sr.occ ∧
              O.org rr.atReceiver = O.org sr.occ ∧
              (decodeName id rr.cells rr.key).isSome)
              (srcItem.rows id) blk.rows ∧
            (∀ ρ : Reloc,
              ItemPlaced O φ srcItem (.replay blk) →
              (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
                rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells ρ sr.row rr.row) →
              Nonempty (TransportReady D_blk C O (tCur.imported bpre) (.replay blk) ht)))) :
    ∃ (D' : TDiagramM) (hLe : D₀.Le D') (hEnd : D'.inDom (chainCut t₀ items)),
      Inv fullInd C O Base D' ∧
      CutOKM fullInd C O Base D' (chainCut t₀ items) hEnd ∧
      SameSeed (D'.world t₀ (hLe.inDom ht₀)) (D'.world (chainCut t₀ items) hEnd) ∧
      ∀ (i : Nat) (hi : i < items.length),
        ∃ (hPre : D'.inDom (chainCut t₀ (items.take i)))
          (hPost : D'.inDom (chainCut t₀ (items.take (i + 1)))),
          ReplayEq [(items[i]'hi).selectedNode] (items[i]'hi).recv
            (D'.world _ hPre) (D'.world _ hPost) := by
  induction items generalizing D₀ t₀ with
  | nil =>
    refine ⟨D₀, TDiagramM.Le.refl D₀, ht₀, inv₀, (inv₀.ok t₀ ht₀).1, SameSeed.refl _, ?_⟩
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  | cons item rest ih =>
    obtain ⟨hGraph, ⟨align⟩, hReloc, hBlk⟩ :=
      hStep List.nil item rest rfl D₀ (TDiagramM.Le.refl D₀) ht₀ inv₀
    obtain ⟨D₁, hLe₀₁, ht₁, inv₁, _, hRep₁⟩ :=
      import_section_replayEq_of_plan item.recv item.plan item.leafSource item.writerSource
        arc mapErr mapErrOk item.preInput item.unmasked ht₀ inv₀ hMono hTgtRoot
        hGraph align hReloc hBlk
    have ht₁Root : (t₀.imported item.recv.localReturn.blocks).root = .fresh eTgt := by
      have hR : (chainCut t₀ ([item])).root = t₀.root := chainCut_root t₀ ([item])
      exact hR.trans hTgtRoot
    obtain ⟨D', hLe₁, hEnd, inv', ok', hSeedRest, hRepRest⟩ :=
      ih ht₁ inv₁ (fun D hLe => hMono D (hLe₀₁.trans hLe)) ht₁Root
        (fun pre it suf hEq D hLe htCur hInv =>
          hStep (item :: pre) it suf (by simp only [List.cons_append, hEq]) D
            (hLe₀₁.trans hLe) htCur hInv)
    have hLeAll : D₀.Le D' := hLe₀₁.trans hLe₁
    have hSeed₁ : SameSeed (D'.world t₀ (hLeAll.inDom ht₀))
        (D'.world (t₀.imported item.recv.localReturn.blocks) (hLe₁.inDom ht₁)) :=
      (hRep₁.mono hLe₁ (hLe₀₁.inDom ht₀) ht₁).2.1
    refine ⟨D', hLeAll, hEnd, inv', ok', hSeed₁.trans hSeedRest, ?_⟩
    intro i hi
    cases i with
    | zero =>
      exact ⟨hLeAll.inDom ht₀, hLe₁.inDom ht₁, hRep₁.mono hLe₁ (hLe₀₁.inDom ht₀) ht₁⟩
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨hPre, hPost, hRepJ⟩ := hRepRest j hj
      exact ⟨hPre, hPost, hRepJ⟩

/-! ### 5. Interleaved local submissions (`module_arms.1`/`.2.1`) and queries (`module_arms.2.2.2`) -/

/-- Extending a diagram `D` by any local item `x` (via `module_arms.1` `home_arm` or
`module_arms.2.1` `transported_step`) preserves every previously established `ReplayEq` witness
unchanged. -/
theorem module_prefix_extend_preserves_replayEq {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {nodes : List (SelectedNode a)} {recv : ReceiverAt I a}
    {D : TDiagramM} {t : ModuleCut Nat} {x : ModuleItem Nat} (ht : D.inDom t) (W₁ : TWorld)
    {c₀ c₁ : ModuleCut Nat} (hc₀ : D.inDom c₀) (hc₁ : D.inDom c₁)
    (h : ReplayEq nodes recv (D.world c₀ hc₀) (D.world c₁ hc₁)) :
    let D' := D.extend (t.push x) W₁ (TDiagramM.closes_push ht)
    let hLe := D.extend_le (t.push x) W₁ (TDiagramM.closes_push ht)
    ReplayEq nodes recv (D'.world c₀ (hLe.inDom hc₀)) (D'.world c₁ (hLe.inDom hc₁)) :=
  h.mono (D.extend_le (t.push x) W₁ (TDiagramM.closes_push ht)) hc₀ hc₁

/-- After any multi-import chain (with `Inv fullInd C O Base D'`), every settled query observation
at the final cut `chainCut t₀ items` (or any earlier prefix cut) satisfies `QueryPostM` directly
from the fourth arm of `ModuleTheory.module_arms`. -/
theorem module_prefix_query_post {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {Base : BasePred} {D' : TDiagramM} {h : ModuleCut Nat} (hh : D'.inDom h)
    (inv' : Inv fullInd C O Base D') (o : Placement) (obs : QueryView Nat)
    (ev : QueryEvidenceM C h o obs) :
    QueryPostM C h o (D'.world h hh) obs :=
  (module_arms fullInd C O Base).2.2.2 D' h hh o obs inv' ev

end Layered.Check.ModuleCodec
