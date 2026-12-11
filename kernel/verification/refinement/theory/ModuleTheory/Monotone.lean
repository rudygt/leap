module

public import ModuleTheory.Invariant

/-!
# The invariant's clauses under extension of the diagram

Every clause the invariant states about a cut reads the diagram only through the worlds of that cut,
its predecessors, its axioms' introducers and its items' homes. A larger diagram keeps those
worlds, so the clauses hold there unchanged.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

variable {D D' : TDiagramM}

theorem TDiagramM.Le.world (hle : D.Le D') {h : ModuleCut Nat} (hh : D.inDom h) (hh' : D'.inDom h) :
    D'.world h hh' = D.world h hh := by
  obtain ⟨_, eq⟩ := hle h hh
  exact eq

theorem TDiagramM.Le.inDom (hle : D.Le D') {h : ModuleCut Nat} (hh : D.inDom h) : D'.inDom h :=
  (hle h hh).1

theorem ReplayStepT.mono (hle : D.Le D') {O : Origins Nat} {t₀ : ModuleCut Nat} {b : ModuleItem Nat}
    (h : ReplayStepT D O t₀ b) : ReplayStepT D' O t₀ b := by
  obtain ⟨hh₀, hh₁, h₀, h₁, φ, m, exts, addeds, hb, hext⟩ := h
  refine ⟨hle.inDom hh₀, hle.inDom hh₁, hle.inDom h₀, hle.inDom h₁, φ, ?_⟩
  rw [hle.world hh₀, hle.world hh₁, hle.world h₀, hle.world h₁]
  exact ⟨m, exts, addeds, hb, hext⟩

theorem HomeAt.mono (hle : D.Le D') {O : Origins Nat} {u : ModuleCut Nat} {x : ModuleItem Nat}
    {hu : D.inDom (u.push x)} (h : HomeAt D O u x hu) : HomeAt D' O u x (hle.inDom hu) := by
  obtain ⟨h₀, h₁, φ, m, exts, addeds, oe, hb, hext⟩ := h
  refine ⟨hle.inDom h₀, hle.inDom h₁, φ, ?_⟩
  rw [hle.world h₀, hle.world h₁, hle.world (D.closed hu) (D'.closed (hle.inDom hu)),
    hle.world hu]
  exact ⟨m, exts, addeds, oe, hb, hext⟩

theorem ItemStep.mono (hle : D.Le D') {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {h : ModuleCut Nat} {x : ModuleItem Nat} {W₀ W₁ : TWorld}
    (step : ItemStep fullInd C O D h x W₀ W₁) : ItemStep fullInd C O D' h x W₀ W₁ := by
  cases x with
  | submitted q => exact step
  | placedSubmitted q place => exact step
  | replay b =>
    simp only [ItemStep] at step ⊢
    by_cases hq : C.qualifiedReplay b = true
    · simp only [hq, ↓reduceIte] at step ⊢; exact step
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at step ⊢; exact ReplayStepT.mono hle step

theorem RealizesM.mono (hle : D.Le D') {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {Base : BasePred} (base : ∀ h (hh : D.inDom h) (hh' : D'.inDom h), Base D h hh → Base D' h hh') :
    ∀ (h : ModuleCut Nat) (hh : D.inDom h) (hh' : D'.inDom h),
      RealizesM fullInd C O Base D h hh → RealizesM fullInd C O Base D' h hh'
  | .fresh e, hh, hh', r => by
    unfold RealizesM at r ⊢
    rw [hle.world hh hh']
    exact r
  | .fileBase e a rs, hh, hh', r => base _ hh hh' r
  | .thawBase e t f i rs, hh, hh', r => base _ hh hh' r
  | .push h x, hh, hh', r => by
    unfold RealizesM at r ⊢
    refine ⟨RealizesM.mono hle base h (D.closed hh) (D'.closed hh') r.1, ?_⟩
    rw [hle.world (D.closed hh) (D'.closed hh'), hle.world hh hh']
    exact ItemStep.mono hle r.2

theorem LedgerM.mono (hle : D.Le D') {C : CaptureData Nat} {h : ModuleCut Nat} (hh : D.inDom h)
    (hh' : D'.inDom h) (l : LedgerM C D h hh) : LedgerM C D' h hh' := by
  unfold LedgerM at l ⊢
  rw [hle.world hh hh']
  refine ⟨fun a ha => ?_, l.2⟩
  obtain ⟨hi, rest⟩ := l.1 a ha
  refine ⟨hle.inDom hi, ?_⟩
  rw [hle.world hi]
  exact rest

end Leap.ModuleTheory
