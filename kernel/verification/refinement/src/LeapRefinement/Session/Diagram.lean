module

public import LeapRefinement.Session.Physical

/-!
# Growing diagrams

A session's diagram only grows: a call adds worlds at the cuts it settles or creates and keeps
every world it had. `CutOK` and per-observation exactness at a cut read only the worlds at that
cut and its predecessors, so they survive the growth.
-/

@[expose] public section

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value

namespace Leap.EndStatement

/-- `D'` keeps every world of `D`. -/
def Diagram.Le (D D' : Diagram) : Prop :=
  ∀ h (hh : D.inDom h), ∃ hh' : D'.inDom h, D'.world h hh' = D.world h hh

theorem Diagram.Le.refl (D : Diagram) : D.Le D := fun _ hh => ⟨hh, rfl⟩

theorem Diagram.Le.trans {D₁ D₂ D₃ : Diagram} (h₁ : D₁.Le D₂) (h₂ : D₂.Le D₃) : D₁.Le D₃ := by
  intro h hh
  obtain ⟨hh₂, hw₂⟩ := h₁ h hh
  obtain ⟨hh₃, hw₃⟩ := h₂ h hh₂
  exact ⟨hh₃, hw₃.trans hw₂⟩

/-- The predecessor of a cut is in a diagram's domain. -/
def Diagram.Closes (D : Diagram) : HistoryCut → Prop
  | .fresh _ => True
  | .snoc h _ => D.inDom h

open Classical in
/-- Add a world at `h`, keeping every existing world. -/
noncomputable def Diagram.extend (D : Diagram) (h : HistoryCut) (W : World) (hcl : D.Closes h) :
    Diagram where
  inDom h' := D.inDom h' ∨ h' = h
  closed h' hh' := by
    rcases hh' with hd | rfl
    · have := D.closed h' hd
      cases h' with
      | fresh => trivial
      | snoc h'' _ => exact .inl this
    · cases h' with
      | fresh => trivial
      | snoc h'' _ => exact .inl hcl
  world h' hh' := if hd : D.inDom h' then D.world h' hd else W

theorem Diagram.extend_le (D : Diagram) (h : HistoryCut) (W : World) (hcl : D.Closes h) :
    D.Le (D.extend h W hcl) :=
  fun _ hh => ⟨.inl hh, by simp [Diagram.extend, hh]⟩

theorem Diagram.extend_self (D : Diagram) (h : HistoryCut) (W : World) (hcl : D.Closes h) :
    (D.extend h W hcl).inDom h := .inr rfl

theorem Diagram.inDom_of_cutPred {D : Diagram} {h h' : HistoryCut} (hp : CutPred h h')
    (hh : D.inDom h') : D.inDom h := by
  induction hp with
  | refl => exact hh
  | snoc _ ih => exact ih (D.closed _ hh)

/-! ### Monotonicity -/

theorem RealizesCore.mono {fullInd : Bool} {D D' : Diagram} (hle : D.Le D') :
    ∀ (h : HistoryCut) (hh : D.inDom h) (hh' : D'.inDom h),
      RealizesCore fullInd D h hh → RealizesCore fullInd D' h hh'
  | .fresh _, hh, hh', H => by
    obtain ⟨_, hw⟩ := hle _ hh
    simp only [RealizesCore] at H ⊢
    rw [hw]
    exact H
  | .snoc h ev, hh, hh', H => by
    simp only [RealizesCore] at H ⊢
    obtain ⟨_, hw⟩ := hle _ hh
    obtain ⟨_, hw₀⟩ := hle _ (D.closed _ hh)
    rw [hw, hw₀]
    exact ⟨RealizesCore.mono hle h _ _ H.1, H.2⟩

theorem CatalogueEq.mono {D D' : Diagram} (hle : D.Le D') {h : HistoryCut} {hh : D.inDom h}
    {hh' : D'.inDom h} (H : CatalogueEq D h hh) : CatalogueEq D' h hh' := by
  obtain ⟨_, hw⟩ := hle _ hh
  simp only [CatalogueEq] at H ⊢
  rw [hw]
  exact H

theorem AxiomLedger.mono {D D' : Diagram} (hle : D.Le D') {h : HistoryCut} {hh : D.inDom h}
    {hh' : D'.inDom h} (H : AxiomLedger D h hh) : AxiomLedger D' h hh' := by
  obtain ⟨_, hw⟩ := hle _ hh
  simp only [AxiomLedger] at H ⊢
  rw [hw]
  refine ⟨?_, H.2⟩
  intro entry hm
  obtain ⟨hhI, rest⟩ := H.1 entry hm
  obtain ⟨hhI', hwI⟩ := hle _ hhI
  refine ⟨hhI', ?_⟩
  rw [hwI]
  exact rest

theorem CutOKCore.mono {fullInd : Bool} {D D' : Diagram} (hle : D.Le D') {h : HistoryCut}
    {hh : D.inDom h} {hh' : D'.inDom h} (H : CutOKCore fullInd D h hh) :
    CutOKCore fullInd D' h hh' := by
  obtain ⟨_, hw⟩ := hle _ hh
  refine ⟨RealizesCore.mono hle h hh hh' H.1, ?_, CatalogueEq.mono hle H.2.2.1,
    AxiomLedger.mono hle H.2.2.2⟩
  rw [hw]
  exact H.2.1

/-! ### Per-observation exactness against a diagram -/

/-- `ExactAtCore` read against a bare diagram. -/
def ExactIn (fullInd : Bool) (D : Diagram) : Obs → Prop
  | .boundary _ _ => True
  | .currentState _ _ H _ _ _ _ => ∃ hh : D.inDom H, CutOKCore fullInd D H hh
  | .savedFrame _ _ fr => ∃ hh : D.inDom fr.cut, CutOKCore fullInd D fr.cut hh
  | .settledState _ _ H _ => ∃ hh : D.inDom H, CutOKCore fullInd D H hh
  | .retainedPrefix _ _ H _ => ∃ hh : D.inDom H, CutOKCore fullInd D H hh
  | .freshReceipt _ _ settledBase _ sub =>
    (∃ hh : D.inDom settledBase, CutOKCore fullInd D settledBase hh) ∧
    ExactFreshRows sub.captured.preArenas (fun _ _ => True) sub.captured.decl sub.rows
  | .duplicateReceipt _ _ H Q decl preArenas existing delta =>
    (∃ hh : D.inDom H, CutOKCore fullInd D H hh) ∧
    DuplicateMatches H Q preArenas (fun _ _ => True) decl existing ∧
    delta.rows = [] ∧ delta.removed = []
  | .queryObs eventIdx iid H kind params arg1 arg2 n result preArenas postArenas =>
    ∃ hh : D.inDom H,
      CutOKCore fullInd D H hh ∧
      QueryPost (D.world H hh) iid eventIdx kind params arg1 arg2 n result preArenas postArenas
  | .discrepancy _ _ => False

theorem exactAtCore_iff {fullInd : Bool} {p : RustPrefix} {J : Selection p} (F : WorldFamily p J)
    (o : Obs) : ExactAtCore fullInd F o ↔ ExactIn fullInd F.diagram o := by
  cases o <;> rfl

theorem ExactIn.mono {fullInd : Bool} {D D' : Diagram} (hle : D.Le D') {o : Obs}
    (H : ExactIn fullInd D o) : ExactIn fullInd D' o := by
  have cut : ∀ {h : HistoryCut}, (∃ hh : D.inDom h, CutOKCore fullInd D h hh) →
      ∃ hh : D'.inDom h, CutOKCore fullInd D' h hh := by
    rintro h ⟨hh, hc⟩
    obtain ⟨hh', _⟩ := hle _ hh
    exact ⟨hh', hc.mono hle⟩
  cases o with
  | boundary => trivial
  | discrepancy => exact H
  | currentState => exact cut H
  | savedFrame => exact cut H
  | settledState => exact cut H
  | retainedPrefix => exact cut H
  | freshReceipt => exact ⟨cut H.1, H.2⟩
  | duplicateReceipt => exact ⟨cut H.1, H.2⟩
  | queryObs eventIdx iid H' kind params a1 a2 n res pa qa =>
    obtain ⟨hh, hc, hq⟩ := H
    obtain ⟨hh', hw⟩ := hle _ hh
    refine ⟨hh', hc.mono hle, ?_⟩
    rw [hw]
    exact hq

/-- Every support cut of an exact observation is in the domain. -/
theorem ExactIn.support {fullInd : Bool} {D : Diagram} {o : Obs} (hE : ExactIn fullInd D o) :
    ∀ h ∈ obsSupportCuts o, D.inDom h := by
  intro h hm
  cases o with
  | boundary => simp [obsSupportCuts] at hm
  | discrepancy => simp [obsSupportCuts] at hm
  | currentState => simp only [obsSupportCuts, List.mem_singleton] at hm; subst hm; exact hE.1
  | savedFrame => simp only [obsSupportCuts, List.mem_singleton] at hm; subst hm; exact hE.1
  | settledState => simp only [obsSupportCuts, List.mem_singleton] at hm; subst hm; exact hE.1
  | retainedPrefix => simp only [obsSupportCuts, List.mem_singleton] at hm; subst hm; exact hE.1
  | freshReceipt => simp only [obsSupportCuts, List.mem_singleton] at hm; subst hm; exact hE.1.1
  | duplicateReceipt => simp only [obsSupportCuts, List.mem_singleton] at hm; subst hm; exact hE.1.1
  | queryObs => simp only [obsSupportCuts, List.mem_singleton] at hm; subst hm; exact hE.1

/-! ### Fixed-shape exactness from the physical observations -/

theorem ExactFreshRows.trivFp {a : CapturedArenas} {fp : U32 → U128 → Prop}
    {d : Kernel.declaration.Declaration} {δ : RowDelta} (h : ExactFreshRows a fp d δ) :
    ExactFreshRows a (fun _ _ => True) d δ := by
  cases d with
  | Theorem sig v =>
    obtain ⟨h1, h2, h3, h4, r, h5, h6, h7, h8, h9⟩ := h
    exact ⟨h1, h2, h3, h4, r, h5, h6, h7, h8, h9.imp id (fun ⟨f, hf, _⟩ => ⟨f, hf, trivial⟩)⟩
  | _ => exact h

theorem dupSingle.trivFp {a : CapturedArenas} {fp : U32 → U128 → Prop}
    {d : Kernel.declaration.Declaration} {r : Kernel.env.Decl} (h : dupSingle a fp d r) :
    dupSingle a (fun _ _ => True) d r := by
  cases d with
  | Theorem sig v =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, h3, h4.imp id (fun ⟨f, hf, _⟩ => ⟨f, hf, trivial⟩)⟩
  | _ => exact h

theorem DupShape.trivFp {a : CapturedArenas} {fp : U32 → U128 → Prop}
    {d : Kernel.declaration.Declaration} {ex : List InstalledEntry} (h : DupShape a fp d ex) :
    DupShape a (fun _ _ => True) d ex := by
  cases d with
  | MutualDefinitions defs s => exact h
  | Inductive b => exact h
  | Theorem sig v =>
    obtain ⟨e, he, hs⟩ := h
    exact ⟨e, he, dupSingle.trivFp hs⟩
  | _ => exact h

theorem DuplicateMatches.trivFp {H : HistoryCut} {Q : List SubmittedRecord} {a : CapturedArenas}
    {fp : U32 → U128 → Prop} {d : Kernel.declaration.Declaration} {ex : List InstalledEntry}
    (h : DuplicateMatches H Q a fp d ex) : DuplicateMatches H Q a (fun _ _ => True) d ex := by
  rw [DuplicateMatches_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trivFp⟩

end Leap.EndStatement
