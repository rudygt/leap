module

public import ModuleTheory.Invariant

/-!
# Queries at their captures (T22)

A standalone query at a settled cut reads its operands at its operand capture and its answer at its
answer capture. Its evidence is the signed postcondition in every coupled world of the cut, and the
module invariant supplies that world.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The query postcondition at the query's captures at occurrence `o` of cut `h`: the operands read
at the operand capture, the answer at the answer capture. The world enters only through `pubAt`,
the roles of the occurrences each capture resolves to. The refinement owes that the recorded answer
capture follows the routing of the returned answer: an older copied or exposed reference at its
introducing bound key, a query operand at its operand binding, and a synthetic reference at the
checker's resolution, on the full settled catalogue. -/
noncomputable def QueryPostM (C : CaptureData Nat) (h : ModuleCut Nat) (o : Placement) (W : TWorld)
    (obs : QueryView Nat) : Prop :=
  QueryPostWith id W (TWorld.pubAt W (capAt id C h o (.queryOperand 0)))
    (TWorld.pubAt W (capAt id C h o (.queryAnswer 0))) obs

/-- Evidence for a successful query: its postcondition in every coupled world of the cut. -/
def QueryEvidenceM (C : CaptureData Nat) (h : ModuleCut Nat) (o : Placement) (obs : QueryView Nat) :
    Prop :=
  ∀ W : TWorld, EnvWF W.E → CatOKM h W → CutSemM id C h W → QueryPostM C h o W obs

/-- T22 at captures. -/
theorem query_arm {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} (inv : Inv fullInd C O Base D) {h : ModuleCut Nat} (hh : D.inDom h)
    {o : Placement} {obs : QueryView Nat} (ev : QueryEvidenceM C h o obs) :
    QueryPostM C h o (D.world h hh) obs := by
  obtain ⟨⟨-, wf, cat, -⟩, sem⟩ := inv.«ok» h hh
  exact ev _ wf cat sem

end Leap.ModuleTheory
