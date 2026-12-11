module

public import ModuleTheory.Ledger
public import SessionTheory.Arms

/-! # The fresh module diagram and its canonical seed morphism -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

/-- A diagram before any item is introduced. -/
noncomputable def TDiagramM.seed : TDiagramM where
  inDom h := ∃ epoch, h = .fresh epoch
  closed := by
    rintro h x ⟨epoch, notPush⟩
    cases notPush
  world _ _ := freshT

/-- All fresh cuts share the private seed and have empty public catalogues. -/
theorem module_seed (C : CaptureData Nat) (epoch : Nat) :
    CutWF C (.fresh epoch) ∧ EnvWF freshT.E ∧ CatOKM (.fresh epoch) freshT ∧
      LedgerM C TDiagramM.seed (.fresh epoch) ⟨epoch, rfl⟩ ∧ CutSemM id C (.fresh epoch) freshT := by
  refine ⟨.fresh epoch, punitEnv_wf, ?_, ?_, ?_⟩
  · constructor
    · intro o
      simp [freshT, ModuleCut.safeOccs, ModuleCut.rows]
    · intro sig η
      cases η with
      | here => simp [RolesBound, freshT]
      | there η => cases η
  · constructor
    · intro a ha
      cases ha
    · intro nl η
      cases η with
      | there η => cases η
  · constructor
    · intro wf r hr
      cases hr
    · intro r ι η s c hr
      cases hr
    · intro q hq
      cases hq
    · intro p k η impossible
      cases impossible
    · intro o site _
      have absent : ∀ k, (TWorld.chkAt freshT (capAt id C (.fresh epoch) o site)).support k = none := by
        intro k
        simp [TWorld.chkAt, freshT, onCoordinates]
      refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ h _ => ?_⟩
      all_goals rw [absent] at h; cases h
    · exact propProj_none _ _ _ (fun _ => rfl)

/-- The embedding of the private seed into any catalogued module world. -/
noncomputable def WMor.fromFresh {h : ModuleCut Nat} {W : TWorld} (cat : CatOKM h W)
    (φ : Placement → Placement) : WMor freshT W φ where
  ρ := W.pre.sigs.toHeadRen
  env := EnvMap.ofPrefix W.pre
  inj := HeadRen.Injective.ofPrefix W.pre.sigs
  seed := rfl
  coord _ _ impossible := by cases impossible
  decor := by
    intro ι η
    cases η with
    | here =>
      have privateHead := cat.roles (.inductive PUnit.sig)
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs)
      change W.indDecor ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs) = none
      simpa [RolesBound] using privateHead
    | there η => cases η

end Leap.ModuleTheory
