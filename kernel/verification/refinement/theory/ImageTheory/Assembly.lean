module

public import ImageTheory.Compose
public import ImageTheory.Coherence
public import ModuleTheory.FirstRow

/-!
# The transport hypotheses at a virtual push (B1)

From a virtual push's selected evidence read from its origin's home (`PushEvidence.fromHome`) and the
facts of an invariant diagram, the hypotheses of R and of B1d at the push: the home's facts from its
well-formedness and the invariant, the morphism from the home's predecessor from coherence (B4), the
target's facts from its well-formedness and quotient uniqueness, and the item reads and record leg
from the evidence (`select_virtual`). The reserved sites of the target and the target's block step
are the two bridges the statement names, at the selected placement, morphism and record.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Leap.EndStatement Metalean Metalean.Checker.Value Layered.Check

/-- A placement of a pushed item into a pushed item, whose new rows all stand at placed rows of the
source item, places the earlier cut into the earlier cut. -/
theorem embed_pred {O : Origins Nat} {s₀ s : ModuleCut Nat} {x₀ x : ModuleItem Nat}
    {φ : Placement → Placement} (embed : OriginEmbedding id O (s₀.push x₀) (s.push x) φ)
    (backward : ∀ r' ∈ x.rows id, ∃ r ∈ x₀.rows id, r'.occ = φ r.occ ∧ r'.safeRecord = r.safeRecord)
    (inj : OrgInj id O (s₀.push x₀)) (nodup : (((s₀.push x₀).rows id).map (·.occ)).Nodup) :
    OriginEmbedding id O s₀ s φ := by
  intro o ho
  have ho' : o ∈ ((s₀.push x₀).rows id).map (·.occ) := occ_push_left ho
  obtain ⟨hm, horg⟩ := embed o ho'
  refine ⟨?_, horg⟩
  rw [ModuleCut.rows, List.map_append] at hm
  rcases List.mem_append.mp hm with h | h
  · exact h
  · exfalso
    obtain ⟨r', hr', hocc'⟩ := List.mem_map.mp h
    obtain ⟨r, hr, hocc, -⟩ := backward r' hr'
    have hrin : r.occ ∈ ((s₀.push x₀).rows id).map (·.occ) := occ_push_right (List.mem_map_of_mem hr)
    have same : o = r.occ := inj ho' hrin
      (horg.symm.trans ((congrArg O.org (hocc'.symm.trans hocc)).trans (embed r.occ hrin).2))
    rw [ModuleCut.rows, List.map_append] at nodup
    exact (List.nodup_append.mp nodup).2.2 o ho r.occ (List.mem_map_of_mem hr) same

/-- The selected record of a record-consuming virtual push: a retained record of the home with the
home's certified step and bound quotient operands, and its placed counterpart in the push under the
selected placement. -/
structure RecordSelection (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    {y : ModuleItem Nat} (h₀ : D.inDom (O.home₀ (O.orgRec y))) (h₁ : D.inDom (O.home₁ (O.orgRec y)))
    (φ : Placement → Placement) (v₀ : ModuleCut Nat) where
  q : RecordView Nat
  occ : Nat → Placement
  sites : RecordSites
  keep : Bool
  ops : QuotOperands
  qy : RecordView Nat
  occy : Nat → Placement
  sitesy : RecordSites
  ρ : Reloc
  home : HomeRecord fullInd C O D (O.orgRec y) h₀ h₁ q occ sites keep ops
  retained : RetainedAt y qy occy sitesy keep
  leg : RecordLeg C φ ρ (O.home₀ (O.orgRec y)) v₀ keep ops q occ sites qy occy sitesy

/-- The selected data of a virtual push read from its origin's home: the home's cuts in the diagram,
its certified classification, the placement over an origin embedding with the morphism from the
home's predecessor, the item reads, the parameters of the new rows, and on the record-consuming route
the selected record. -/
structure VirtualSelection (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    (v₀ : ModuleCut Nat) (y : ModuleItem Nat) (ht₀ : D.inDom v₀) where
  h₀ : D.inDom (O.home₀ (O.orgRec y))
  h₁ : D.inDom (O.home₁ (O.orgRec y))
  certified : ∀ b', O.homeItem (O.orgRec y) = .replay b' → C.qualifiedReplay b' = true
  φ : Placement → Placement
  m : WMor (D.world _ h₀) (D.world v₀ ht₀) φ
  embed : OriginEmbedding id O (O.home₁ (O.orgRec y)) (v₀.push y) φ
  reads : ItemReads C O φ (O.home₀ (O.orgRec y)) (O.homeItem (O.orgRec y)) v₀ y
  params : ∀ r ∈ y.rows id, r.row.params.Nodup
  record : (∀ b, y = .replay b → C.qualifiedReplay b = true) → RecordSelection fullInd C O D h₀ h₁ φ v₀

/-- B1, the selection at a virtual push: from the push's evidence, the origin embedding of the source
push into it and the home's well-formedness, the selected data, with the morphism from coherence (B4)
over the placement restricted to the home's predecessor. -/
theorem select_virtual {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D) (hc : Coherent D O)
    {place : Placement → Placement} {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat}
    (ht₀ : D.inDom v₀) (hx : D.inDom (σ₀.push x))
    (ev : PushEvidence fullInd C O D place σ₀ x v₀ y)
    (oeV : OriginEmbedding id O (σ₀.push x) (v₀.push y) place)
    (wfH : CutWF C (O.home₁ (O.orgRec y))) :
    Nonempty (VirtualSelection fullInd C O D v₀ y ht₀) := by
  have origin := ev.companion.origin
  have certified := ev.certified
  have params := ev.companion.params
  obtain ⟨φ, embed, ⟨reads⟩, rec⟩ := ev.fromHome oeV
  obtain ⟨h₀x, h₁x, -⟩ := hc.home σ₀ x hx
  have h₀ : D.inDom (O.home₀ (O.orgRec y)) := by rw [origin]; exact h₀x
  have h₁ : D.inDom (O.home₁ (O.orgRec y)) := by rw [origin]; exact h₁x
  have wfH' : CutWF C ((O.home₀ (O.orgRec y)).push (O.homeItem (O.orgRec y))) := wfH
  have oe₀ : OriginEmbedding id O (O.home₀ (O.orgRec y)) v₀ φ :=
    embed_pred embed reads.place.backward (inv.orgInj _ h₁) wfH'.rowsWF.1
  obtain ⟨m⟩ := coherence_image inv hc _ _ le_rfl h₀ v₀ ht₀ φ oe₀
  refine ⟨⟨h₀, h₁, (by rw [origin]; exact certified), φ, m, embed, reads, params, fun c => ?_⟩⟩
  exact Classical.choice (by
    obtain ⟨q, occ, sites, keep, ops, home, qy, occy, sitesy, ρ, ret, leg⟩ := rec c h₀ h₁
    exact ⟨⟨q, occ, sites, keep, ops, qy, occy, sitesy, ρ, home, ret, leg⟩⟩)

/-- The reserved sites of a virtual push at its selected placement and morphism, the first bridge of
B1: for every eligible successor of the receiver and every demanded site of the new cut, the site
keeps its predecessor's reserved support, maps back to a demanded site of the home, or is reserved. -/
def ReservedBridge {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {v₀ : ModuleCut Nat} {y : ModuleItem Nat} {ht₀ : D.inDom v₀}
    (s : VirtualSelection fullInd C O D v₀ y ht₀) : Prop :=
  ∀ (exts : (D.world _ s.h₀).E.as ⟶ (D.world _ s.h₁).E.as)
    (addeds : List (Placement × RoleCoord (ζ := (D.world _ s.h₁).ζ))) (Wt₁ : TWorld)
    (extt : (D.world v₀ ht₀).E.as ⟶ Wt₁.E.as) (m₁ : WMor (D.world _ s.h₁) Wt₁ s.φ),
    BindingsExtendT (D.world _ s.h₀) (D.world _ s.h₁) exts addeds → ExtAt s.m exts addeds Wt₁ extt m₁ →
    ∀ o site, Demanded id C (v₀.push y) o site →
    (Demanded id C v₀ o site ∧ ∀ k ∈ ModuleTheory.reservedNames,
    (TWorld.chkAt Wt₁ (capAt id C (v₀.push y) o site)).support k =
    (TWorld.chkAt (D.world v₀ ht₀) (capAt id C v₀ o site)).support k) ∨
    (∃ o₀ site₀, Demanded id C (O.home₁ (O.orgRec y)) o₀ site₀ ∧ ∀ k ∈ ModuleTheory.reservedNames,
    (TWorld.chkAt Wt₁ (capAt id C (v₀.push y) o site)).support k =
    ((TWorld.chkAt (D.world _ s.h₁) (capAt id C (O.home₁ (O.orgRec y)) o₀ site₀)).support k).map s.φ) ∨
    Reserved Wt₁ (TWorld.chkAt Wt₁ (capAt id C (v₀.push y) o site))

/-- The block step of a record-consuming virtual push at its selected record, placement and
morphism, the second bridge of B1: when the selected record is a safe block, for every eligible
extension of the home's bindings, the home's block step transported to the push. -/
def BlockBridge {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {v₀ : ModuleCut Nat} {y : ModuleItem Nat} {ht₀ : D.inDom v₀}
    (s : VirtualSelection fullInd C O D v₀ y ht₀) : Prop :=
  ∀ (c : ∀ b, y = .replay b → C.qualifiedReplay b = true)
    (exts : (D.world _ s.h₀).E.as ⟶ (D.world _ s.h₁).E.as)
    (addeds : List (Placement × RoleCoord (ζ := (D.world _ s.h₁).ζ))),
    BindingsExtendT (D.world _ s.h₀) (D.world _ s.h₁) exts addeds →
    ∀ params types, (s.record c).q.submittedSafe = true → (s.record c).q.submitted = .block params types →
      StepBlockC id fullInd (moduleBlockReads C (O.home₀ (O.orgRec y)) (O.home₁ (O.orgRec y))
        (s.record c).occ (s.record c).q.before params types (D.world _ s.h₀) (D.world _ s.h₁))
        (s.record c).q.before (s.record c).q.after (s.record c).q.rows params types →
      ∃ Wt₁, Ext s.m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
        StepBlockC id fullInd (moduleBlockReads C v₀ (v₀.push y) (s.record c).occy (s.record c).qy.before
          params (types.map (SubmittedFormer.reloc (s.record c).ρ)) (D.world v₀ ht₀) Wt₁)
          (s.record c).qy.before (s.record c).qy.after (s.record c).qy.rows params
          (types.map (SubmittedFormer.reloc (s.record c).ρ))

/-- B1, the transport hypotheses at a virtual push: from its selected data, the home's and the
target's well-formedness, the target's quotient uniqueness, and the two bridges at the selection, the
hypotheses of R and, on the record-consuming route, the record target of B1d. -/
theorem transport_virtual {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} (inv : Inv fullInd C O Base D) {v₀ : ModuleCut Nat} {y : ModuleItem Nat}
    {ht₀ : D.inDom v₀} (s : VirtualSelection fullInd C O D v₀ y ht₀)
    (wfH : CutWF C (O.home₁ (O.orgRec y))) (wfT : CutWF C (v₀.push y))
    (quotUnique : QuotUniqueAt id C (v₀.push y))
    (reserved : ReservedBridge s) (block : BlockBridge s) :
    ∃ ready : TransportReady D C O v₀ y ht₀,
      (∀ b, y = .replay b → C.qualifiedReplay b = true) →
        RecordTargetPlaced fullInd C O D y ht₀ ready.h₀ ready.h₁ ready.m := by
  have wfH' : CutWF C ((O.home₀ (O.orgRec y)).push (O.homeItem (O.orgRec y))) := wfH
  have catT₀ : CatOKM v₀ (D.world v₀ ht₀) := (inv.«ok» v₀ ht₀).1.2.2.1
  refine ⟨⟨s.h₀, s.h₁, s.certified, s.φ, s.m, s.embed, s.reads.place, wfH'.rowsWF, wfT.rowsWF,
    wfH'.quotMatch, quotUnique, wfT.quotMatch,
    fun q occ sites keep hret sig k hs hq => memberRow_of_wf wfH' hret hs hq, s.reads.capPlaced,
    fun r hr => wfH'.cellsAgree r (List.mem_append_right _ hr), wfT.cellsAgree, s.params, s.reads.reloc,
    s.reads.rel, s.reads.refs, s.reads.axiomSites, reserved⟩, fun c => ?_⟩
  let r := s.record c
  obtain ⟨hret, step, bind⟩ := r.home
  obtain ⟨ls, ld, lf, lo, lsig, lval, lq⟩ := r.leg
  refine ⟨r.q, r.occ, r.sites, r.keep, hret, step, r.qy, r.occy, r.sitesy, r.ρ, r.retained, ls, ld, lf, lo,
    ?_, lsig, lval, fun hs sig k hq => ⟨(lq hs sig k hq).1, r.ops, bind hs sig k hq, (lq hs sig k hq).2⟩,
    fun exts addeds hb => block c exts addeds hb⟩
  intro hs sig hsig
  obtain ⟨r₀, hr₀, hocc₀⟩ := firstRow_of_wf wfH' hret hs hsig
  obtain ⟨r', hr', hocc', -⟩ := s.reads.place.forward r₀ hr₀
  cases hco : (D.world v₀ ht₀).coord (s.φ (r.occ 0)) with
  | none => rfl
  | some rc =>
    exfalso
    have hin := catT₀.occ hco
    have nd := wfT.rowsWF.1
    rw [ModuleCut.rows, List.map_append] at nd
    exact (List.nodup_append.mp nd).2.2 _ hin _ (List.mem_map_of_mem hr') (by rw [hocc', hocc₀])

end Leap.ImageTheory
