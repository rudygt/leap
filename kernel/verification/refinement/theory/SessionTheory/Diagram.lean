module

public import SessionTheory.Ledger

/-!
# Theory diagrams

Monotonicity of the realization, the ledger and `CutOKT` along `TDiagram.Le` (theory paper §3,
`TDiagram.Le` lemmas), and the coupling of an extended diagram at all its cuts (T23).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

theorem RealizesT.mono {fullInd : Bool} {D D' : TDiagram H} (hle : D.Le D') :
    ∀ (h : Cut H) (hh : D.inDom h) (hh' : D'.inDom h),
      RealizesT index fullInd D h hh → RealizesT index fullInd D' h hh'
  | .fresh _, hh, hh', R => by
    obtain ⟨_, hw⟩ := hle _ hh
    simp only [RealizesT] at R ⊢
    rw [hw]
    exact R
  | .snoc h q, hh, hh', R => by
    simp only [RealizesT] at R ⊢
    obtain ⟨_, hw⟩ := hle _ hh
    obtain ⟨_, hw₀⟩ := hle _ (D.closed _ hh)
    rw [hw, hw₀]
    exact ⟨RealizesT.mono hle h _ _ R.1, R.2⟩

theorem LedgerT.mono {D D' : TDiagram H} (hle : D.Le D') {h : Cut H} {hh : D.inDom h}
    {hh' : D'.inDom h} (L : LedgerT index D h hh) : LedgerT index D' h hh' := by
  obtain ⟨_, hw⟩ := hle _ hh
  simp only [LedgerT] at L ⊢
  rw [hw]
  refine ⟨?_, L.2⟩
  intro a hm
  obtain ⟨hhI, rest⟩ := L.1 a hm
  obtain ⟨hhI', hwI⟩ := hle _ hhI
  refine ⟨hhI', ?_⟩
  rw [hwI]
  exact rest

theorem CutOKT.mono {fullInd : Bool} {D D' : TDiagram H} (hle : D.Le D') {h : Cut H}
    {hh : D.inDom h} {hh' : D'.inDom h} (C : CutOKT index fullInd D h hh) :
    CutOKT index fullInd D' h hh' := by
  obtain ⟨_, hw⟩ := hle _ hh
  refine ⟨RealizesT.mono index hle h hh hh' C.1, ?_, ?_, LedgerT.mono index hle C.2.2.2⟩
  · rw [hw]; exact C.2.1
  · rw [hw]; exact C.2.2.1

/-- T23. -/
theorem allSem_extend {D : TDiagram H} {k : Cut H} {W : TWorld} {hcl : D.Closes k}
    (hall : ∀ h' hh', CutSem index h' (D.world h' hh')) (hk : ¬ D.inDom k)
    (hW : CutSem index k W) :
    ∀ h' hh', CutSem index h' ((D.extend k W hcl).world h' hh') := by
  intro h' hh'
  by_cases hd : D.inDom h'
  · rw [TDiagram.extend_world_old D hd]; exact hall h' hd
  · have : h' = k := hh'.resolve_left hd
    subst this
    rw [TDiagram.extend_world_new D hk]; exact hW

/-- T23 for `CutOKT`: an extension keeps every old cut's `CutOKT`. -/
theorem allOK_extend {fullInd : Bool} {D : TDiagram H} {k : Cut H} {W : TWorld}
    {hcl : D.Closes k} (hall : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hW : ∀ hh, CutOKT index fullInd (D.extend k W hcl) k hh) :
    ∀ h' hh', CutOKT index fullInd (D.extend k W hcl) h' hh' := by
  intro h' hh'
  by_cases hd : D.inDom h'
  · exact CutOKT.mono index (D.extend_le k W hcl) (hall h' hd)
  · have : h' = k := hh'.resolve_left hd
    subst this
    exact hW hh'

end Leap.SessionTheory
