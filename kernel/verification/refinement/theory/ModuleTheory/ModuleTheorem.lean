module

public import ModuleTheory.HomeArms
public import ModuleTheory.Queries

/-!
# The theorem the refinement composes with

`module_arms` collects the four clauses of the module theory (§7): an item at home takes the session
arm at its home cut, at captures (`home_arm`); an item away from home, a submission or a placed
submission or a certified replay, takes its origin's home step transported along the origin
embedding (`transported_step`, with RC for the body of a submission's theorem or erased opaque); an
input's replayed block takes R (`replay_block`); and a query at a settled cut takes T22
(`query_arm`).

This is the theory side of the theorem the refinement composes with. Its first clause takes
`HomeRecordEvidence`, which keeps of the refinement's `HomeEvidence` exactly what the arms read.
Two block suppliers remain hypotheses: at home the internal `HomeBlockStep`, whose bridge from the
public `HomeBlock` is owed, and away from home the block's transported step inside
`RecordTargetPlaced` (X2's block case, from `StepBlockC` at the home cuts to `StepBlockC` at `t₀`). `qualifiedReplay` separates a certified source's replayed block, which takes its
home's certified step (second clause), from an input's own replayed block (third clause).
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The base predicate survives every extension of the diagram. -/
def BaseMono (Base : BasePred) (D : TDiagramM) : Prop :=
  ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h), Base D h hh → Base D' h hh'

theorem module_arms (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (Base : BasePred) :
    -- an item at home
    (∀ (D : TDiagramM) (h : ModuleCut Nat) (q : RecordView Nat) (hh : D.inDom h),
      Inv fullInd C O Base D → BaseMono Base D →
      O.home₀ (O.orgRec (.submitted q)) = h → O.homeItem (O.orgRec (.submitted q)) = .submitted q →
      ¬ D.inDom (h.push (.submitted q)) → OrgInj id O (h.push (.submitted q)) →
      CutWF C (h.push (.submitted q)) → QuotUniqueAt id C (h.push (.submitted q)) →
      HomeRecordEvidence fullInd C O Base h q → HomeCaptures fullInd C D h q hh →
      ∃ W₁ : TWorld,
        Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh))) ∧
    -- an item away from home
    (∀ (D : TDiagramM) (t₀ : ModuleCut Nat) (y : ModuleItem Nat) (ht₀ : D.inDom t₀),
      Inv fullInd C O Base D → BaseMono Base D → ¬ D.inDom (t₀.push y) →
      ErasedBodyEvidence C t₀ y → (∀ b, y = .replay b → C.qualifiedReplay b = true) →
      OrgInj id O (t₀.push y) → ∀ ready : TransportReady D C O t₀ y ht₀,
      RecordTargetPlaced fullInd C O D y ht₀ ready.h₀ ready.h₁ ready.m →
      ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (t₀.push y) W₁ (TDiagramM.closes_push ht₀))) ∧
    -- an input's replayed block
    (∀ (D : TDiagramM) (t₀ : ModuleCut Nat) (b : ReplayBlock Nat) (ht₀ : D.inDom t₀),
      Inv fullInd C O Base D → BaseMono Base D → ¬ D.inDom (t₀.push (.replay b)) →
      C.qualifiedReplay b = false → OrgInj id O (t₀.push (.replay b)) →
      TransportReady D C O t₀ (.replay b) ht₀ →
      ∃ W₁ : TWorld,
        Inv fullInd C O Base (D.extend (t₀.push (.replay b)) W₁ (TDiagramM.closes_push ht₀))) ∧
    -- queries
    (∀ (D : TDiagramM) (h : ModuleCut Nat) (hh : D.inDom h) (o : Placement) (obs : QueryView Nat),
      Inv fullInd C O Base D → QueryEvidenceM C h o obs → QueryPostM C h o (D.world h hh) obs) :=
  ⟨fun _ _ _ hh inv mono home₀ atHome fresh orgInj₁ wf unique ev caps =>
      home_arm inv mono hh home₀ atHome fresh orgInj₁ wf unique ev caps,
    fun _ _ _ ht₀ inv mono fresh body retained orgInj₁ ready target =>
      (transported_step inv mono ht₀ fresh body retained orgInj₁ ready target).imp fun _ h => h.1,
    fun _ _ _ ht₀ inv mono fresh input orgInj₁ ready =>
      replay_block inv mono ht₀ fresh input orgInj₁ ready,
    fun _ _ hh _ _ inv ev => query_arm inv hh ev⟩

end Leap.ModuleTheory
