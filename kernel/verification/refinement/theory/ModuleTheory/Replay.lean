module

public import ModuleTheory.Monotone
public import ModuleTheory.StepDispatch

/-!
# Adding a placed item to the diagram (R)

`inv_extend`: when the step of an item's home has been transported to the receiver's predecessor
(X0 and X2) and the coupling moved along it (X1), the diagram extended by the receiver's new world
keeps the invariant. The new cut is realized by the transported step, its item's home is the step
it was transported from, and every older cut keeps its clauses (`Monotone.lean`).
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

variable {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}

theorem extend_world_old {t : ModuleCut Nat} {W : TWorld} {close : D.Closes t} {h : ModuleCut Nat}
    (hh : D.inDom h) (hh' : (D.extend t W close).inDom h) : (D.extend t W close).world h hh' = D.world h hh :=
  (D.extend_le t W close).world hh hh'

theorem extend_world_new {t : ModuleCut Nat} {W : TWorld} {close : D.Closes t} (fresh : ¬ D.inDom t)
    (hh' : (D.extend t W close).inDom t) : (D.extend t W close).world t hh' = W := by
  simp [TDiagramM.extend, fresh]

theorem push_inj {h h' : ModuleCut Nat} {x x' : ModuleItem Nat} (e : h.push x = h'.push x') :
    h = h' ∧ x = x' := by
  cases e; exact ⟨rfl, rfl⟩

/-- The extended diagram keeps the invariant, given the new cut's step, world, coupling, formers,
reflection of decorations and its item's home. -/
theorem inv_extend_core (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {t₀ : ModuleCut Nat} {y : ModuleItem Nat} (ht₀ : D.inDom t₀) (fresh : ¬ D.inDom (t₀.push y))
    {Wt₁ : TWorld} (wf₁ : EnvWF Wt₁.E)
    (itemStep : ItemStep fullInd C O (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) t₀ y
      (D.world t₀ ht₀) Wt₁)
    (orgInj₁ : OrgInj id O (t₀.push y))
    (coupled : CatOKM (t₀.push y) Wt₁ ∧ CutSemM id C (t₀.push y) Wt₁ ∧
      LedgerM C (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) (t₀.push y)
        (TDiagramM.extend_self _ _ _ _))
    (former₁ : ∀ {ι} (_η : Head Wt₁.ζ (.inductive ι)), 0 < ι.nsorts)
    (reflect₁ : ∀ (ext : (D.world t₀ ht₀).E.as ⟶ Wt₁.E.as) {ι} (η : Head (D.world t₀ ht₀).ζ (.inductive ι))
      d₁, Wt₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, (D.world t₀ ht₀).indDecor η = some d₀ ∧ d₁ = d₀.map ext)
    (homeNew : HomeAt (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) O t₀ y
      (TDiagramM.extend_self _ _ _ _)) :
    Inv fullInd C O Base (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) := by
  let D' := D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)
  have hle : D.Le D' := D.extend_le _ _ _
  have newW : ∀ hh : D'.inDom (t₀.push y), D'.world _ hh = Wt₁ := extend_world_new fresh
  have t₀W : ∀ hh : D'.inDom t₀, D'.world t₀ hh = D.world t₀ ht₀ := extend_world_old ht₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    by_cases hd : D.inDom h
    · obtain ⟨⟨r, wf, cat, ledger⟩, sem⟩ := inv.«ok» h hd
      have hw := extend_world_old hd hh
      refine ⟨⟨RealizesM.mono hle (baseMono D' hle) h hd hh r, ?_, ?_, LedgerM.mono hle hd hh ledger⟩, ?_⟩
      · rw [hw]; exact wf
      · rw [hw]; exact cat
      · rw [hw]; exact sem
    · have ht : h = t₀.push y := hh.resolve_left hd
      subst ht
      have hw := newW hh
      obtain ⟨cat, sem, ledger⟩ := coupled
      refine ⟨⟨⟨RealizesM.mono hle (baseMono D' hle) t₀ ht₀ (D'.closed hh) (inv.«ok» t₀ ht₀).1.1, ?_⟩,
        ?_, ?_, ledger⟩, ?_⟩
      · rw [t₀W, hw]; exact itemStep
      · rw [hw]; exact wf₁
      · rw [hw]; exact cat
      · rw [hw]; exact sem
  · intro h hh
    by_cases hd : D.inDom h
    · exact inv.orgInj h hd
    · rw [hh.resolve_left hd]; exact orgInj₁
  · intro h hh ι η
    by_cases hd : D.inDom h
    · revert η
      rw [extend_world_old hd hh]
      exact inv.former h hd
    · have ht : h = t₀.push y := hh.resolve_left hd
      subst ht
      revert η
      rw [newW hh]
      exact former₁
  · intro h x hh ext ι η d₁ hd₁
    by_cases hd : D.inDom (h.push x)
    · revert ext η d₁
      rw [extend_world_old hd hh, extend_world_old (D.closed hd) (D'.closed hh)]
      intro ext η d₁ hd₁
      exact inv.reflect h x hd ext η d₁ hd₁
    · obtain ⟨rfl, rfl⟩ := push_inj (hh.resolve_left hd)
      revert ext η d₁
      rw [newW hh, t₀W]
      exact fun ext η d₁ hd₁ => reflect₁ ext η d₁ hd₁
  · intro u x hu
    by_cases hd : D.inDom (u.push x)
    · exact HomeAt.mono hle (inv.home u x hd)
    · obtain ⟨rfl, rfl⟩ := push_inj (hu.resolve_left hd)
      exact homeNew

/-- R, given the transported step and the coupling it carries: the extended diagram keeps the
invariant. -/
theorem inv_extend (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {t₀ : ModuleCut Nat} {y : ModuleItem Nat} (ht₀ : D.inDom t₀) (fresh : ¬ D.inDom (t₀.push y))
    (h₀ : D.inDom (O.home₀ (O.orgRec y))) (h₁ : D.inDom (O.home₁ (O.orgRec y)))
    {φ : Placement → Placement} (m : WMor (D.world _ h₀) (D.world t₀ ht₀) φ)
    (embed : OriginEmbedding id O (O.home₁ (O.orgRec y)) (t₀.push y) φ)
    {exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as}
    {addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))}
    (homeB : BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds)
    {Wt₁ : TWorld} {extt : (D.world t₀ ht₀).E.as ⟶ Wt₁.E.as} {m₁ : WMor (D.world _ h₁) Wt₁ φ}
    (step : ExtAt m exts addeds Wt₁ extt m₁) (wf₁ : EnvWF Wt₁.E)
    (itemStep : ItemStep fullInd C O (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) t₀ y
      (D.world t₀ ht₀) Wt₁)
    (orgInj₁ : OrgInj id O (t₀.push y))
    (coupled : CatOKM (t₀.push y) Wt₁ ∧ CutSemM id C (t₀.push y) Wt₁ ∧
      LedgerM C (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) (t₀.push y)
        (TDiagramM.extend_self _ _ _ _)) :
    Inv fullInd C O Base (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) := by
  have hle := D.extend_le (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)
  refine inv_extend_core inv baseMono ht₀ fresh wf₁ itemStep orgInj₁ coupled ?_ ?_ ?_
  · intro ι η
    rcases step.2.2.1 η with ⟨η₀, -⟩ | ⟨ηs, -, -⟩
    · exact inv.former _ ht₀ η₀
    · exact inv.former _ h₁ ηs
  · intro ext ι η d₁ hd₁
    obtain rfl : ext = extt := envPrefix_eq ext extt
    exact step.2.2.2 η d₁ hd₁
  · refine ⟨hle.inDom h₀, hle.inDom h₁, φ, ?_⟩
    rw [extend_world_old h₀, extend_world_old h₁, extend_world_old ht₀, extend_world_new fresh]
    exact ⟨m, exts, addeds, embed, homeB, extt, m₁, step⟩

/-! ### The certified step of a home -/

section HomeStep

variable {h t : ModuleCut Nat} {q : RecordView Nat} {occ : Nat → Placement} {sites : RecordSites}
  {W₀ W₁ : TWorld}

/-- A certified step with its body read is certified without it. -/
theorem StepRecordAt.erase (keep : Bool) (step : StepRecordAt fullInd C h t q occ sites true W₀ W₁) :
    StepRecordAt fullInd C h t q occ sites keep W₀ W₁ := by
  cases keep
  · unfold StepRecordAt at step ⊢
    revert step
    cases q.submittedSafe <;> cases q.submitted with
    | theoremRow sig v => intro step; first | exact step | exact StepConstAt.erase_opaque step
    | opaqueRow sig v u => cases u <;> intro step <;> first | exact step | exact StepConstAt.erase_opaque step
    | axiomRow sig u => cases u <;> exact id
    | definition d sft => cases sft <;> exact id
    | block params types => exact id
    | quotient sig k => cases k <;> exact id
    | mutualDefs defs sft => cases sft <;> exact id
  · exact step

/-- A submission's certified step is its retained step. -/
theorem StepM.toStepR {q : RecordView Nat} (step : StepM fullInd C h q W₀ W₁) :
    StepR fullInd C h (.submitted q) W₀ W₁ :=
  ⟨q, _, .submitted, keepsBody q, ⟨rfl, rfl, rfl, rfl⟩, StepRecordAt.erase _ step⟩

/-- Every certified step extends its predecessor's bindings. -/
theorem StepRecordAt.bindings {keep : Bool} (step : StepRecordAt fullInd C h t q occ sites keep W₀ W₁) :
    ∃ (ext : W₀.E.as ⟶ W₁.E.as) (l : List (Placement × RoleCoord (ζ := W₁.ζ))),
      BindingsExtendT W₀ W₁ ext l := by
  unfold StepRecordAt at step
  revert step
  cases q.submittedSafe <;> cases q.submitted with
  | axiomRow sig u =>
    cases u <;> intro step <;> first
      | exact step.elim
      | (obtain ⟨_, _, ext, _, hb⟩ := step; exact ⟨ext, _, hb⟩)
      | (obtain ⟨_, _, _, _, _, _, _, _, _, _, ext, hb⟩ := step; exact ⟨ext, _, hb⟩)
  | definition d sft =>
    cases sft <;> intro step <;> first
      | exact step.elim
      | (obtain ⟨_, _, ext, _, hb⟩ := step; exact ⟨ext, _, hb⟩)
      | (obtain ⟨_, _, _, _, _, _, _, _, _, _, ext, hb⟩ := step; exact ⟨ext, _, hb⟩)
  | theoremRow sig v =>
    intro step; first
      | (obtain ⟨_, _, ext, _, hb⟩ := step; exact ⟨ext, _, hb⟩)
      | (obtain ⟨_, _, _, _, _, _, _, _, _, _, ext, hb⟩ := step; exact ⟨ext, _, hb⟩)
  | opaqueRow sig v u =>
    cases u <;> intro step <;> first
      | exact step.elim
      | (obtain ⟨_, _, ext, _, hb⟩ := step; exact ⟨ext, _, hb⟩)
      | (obtain ⟨_, _, _, _, _, _, _, _, _, _, ext, hb⟩ := step; exact ⟨ext, _, hb⟩)
  | block params types =>
    intro step; first
      | (obtain ⟨_, _, ext, _, hb⟩ := step; exact ⟨ext, _, hb⟩)
      | (obtain ⟨_, _, _, _, _, ext, _, _, hb, _⟩ := step; exact ⟨ext, _, hb⟩)
  | quotient sig k =>
    cases k <;> intro step <;> first
      | (obtain ⟨_, _, ext, _, hb⟩ := step; exact ⟨ext, _, hb⟩)
      | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ext, hb⟩ := step
         exact ⟨ext, _, hb⟩)
      | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ext, hb⟩ := step; exact ⟨ext, _, hb⟩)
  | mutualDefs defs sft =>
    cases sft <;> intro step <;> first
      | exact step.elim
      | (obtain ⟨_, _, ext, _, hb⟩ := step; exact ⟨ext, _, hb⟩)

end HomeStep

/-- The step of a home item is certified. -/
theorem homeStepR {h : ModuleCut Nat} {x : ModuleItem Nat} {W₀ W₁ : TWorld}
    (step : ItemStep fullInd C O D h x W₀ W₁)
    (certified : ∀ b, x = .replay b → C.qualifiedReplay b = true) : StepR fullInd C h x W₀ W₁ := by
  cases x with
  | submitted q => exact StepM.toStepR step
  | placedSubmitted q place => exact step
  | replay b =>
    have hq := certified b rfl
    simp only [ItemStep, hq, ↓reduceIte] at step
    exact step

/-- The hypotheses of R and of the transported step for an item `y` pushed on `t₀`: both home cuts
of its origin in the diagram, the morphism from the home's predecessor and the origin embedding, the
item's placement, the rows and captures of the two cuts, and the capture hypotheses of X1. -/
structure TransportReady (D : TDiagramM) (C : CaptureData Nat) (O : Origins Nat) (t₀ : ModuleCut Nat)
    (y : ModuleItem Nat) (ht₀ : D.inDom t₀) where
  h₀ : D.inDom (O.home₀ (O.orgRec y))
  h₁ : D.inDom (O.home₁ (O.orgRec y))
  certified : ∀ b', O.homeItem (O.orgRec y) = .replay b' → C.qualifiedReplay b' = true
  φ : Placement → Placement
  m : WMor (D.world _ h₀) (D.world t₀ ht₀) φ
  embed : OriginEmbedding id O (O.home₁ (O.orgRec y)) (t₀.push y) φ
  place : ItemPlaced O φ (O.homeItem (O.orgRec y)) y
  rowsS : CutRowsWF id C (O.home₁ (O.orgRec y))
  rowsT : CutRowsWF id C (t₀.push y)
  matchS : QuotCapturesMatch C ((O.home₁ (O.orgRec y)).rows id)
  quotUnique : QuotUniqueAt id C (t₀.push y)
  matchT : QuotCapturesMatch C ((t₀.push y).rows id)
  memberRow : ∀ q occ sites keep, RetainedAt (O.homeItem (O.orgRec y)) q occ sites keep → ∀ sig k,
    q.submittedSafe = true → q.submitted = .quotient sig k →
    ∃ r₀ ∈ (O.homeItem (O.orgRec y)).rows id, r₀.occ = occ 0 ∧ ∃ tag, r₀.row.kind = .quotient tag
  capPlaced : ∀ r₀ ∈ (O.homeItem (O.orgRec y)).rows id, ∀ tag,
    r₀.row.kind = .quotient tag → CapturePlaced C φ r₀.occ (φ r₀.occ)
  cellsS : ∀ r ∈ (O.homeItem (O.orgRec y)).rows id, InstalledCellsAgree C r
  cellsT : ∀ r ∈ (t₀.push y).rows id, InstalledCellsAgree C r
  params : ∀ r ∈ y.rows id, r.row.params.Nodup
  reloc : PlacedRow Nat → Reloc
  rel : ∀ r₀ ∈ (O.homeItem (O.orgRec y)).rows id, ∀ r ∈ y.rows id,
    r.occ = φ r₀.occ → RowPlaced r₀.cells r.cells (reloc r₀) r₀.row r.row
  refs : ∀ r₀ ∈ (O.homeItem (O.orgRec y)).rows id, ∀ r ∈ y.rows id,
    r.occ = φ r₀.occ → ∀ site, RowReadSite.InRow r₀.row site →
    RefsPlacedAt φ (reloc r₀) (capAt id C (O.home₁ (O.orgRec y)) r₀.occ (.installed site))
    (capAt id C (t₀.push y) r.occ (.installed (RowReadSite.reloc (reloc r₀) site)))
    (RowOperand r₀) (RowSpelling r₀)
  axiomSites : ∀ r₀ ∈ (O.homeItem (O.orgRec y)).rows id, r₀.safeRecord = true →
    r₀.row.kind = .axiomRow → ∀ r ∈ y.rows id, r.occ = φ r₀.occ →
    TreePlaced (C.capture r₀.occ (axiomSite (O.homeItem (O.orgRec y)))).cells
    (C.capture r.occ (axiomSite y)).cells (reloc r₀) r₀.row.ty ∧
    RefsPlacedAt φ (reloc r₀)
    (capAt id C (O.home₀ (O.orgRec y)) r₀.occ (axiomSite (O.homeItem (O.orgRec y))))
    (capAt id C t₀ r.occ (axiomSite y))
    (TreeDeclOperand (C.capture r₀.occ (axiomSite (O.homeItem (O.orgRec y)))).cells r₀.row.ty)
    (TreeSpelling (C.capture r₀.occ (axiomSite (O.homeItem (O.orgRec y)))).cells r₀.row.ty)
  reservedSites : ∀ (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
    (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))) (Wt₁ : TWorld)
    (extt : (D.world t₀ ht₀).E.as ⟶ Wt₁.E.as) (m₁ : WMor (D.world _ h₁) Wt₁ φ),
    BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds → ExtAt m exts addeds Wt₁ extt m₁ →
    ∀ o site, Demanded id C (t₀.push y) o site →
    (Demanded id C t₀ o site ∧ ∀ k ∈ reservedNames,
    (TWorld.chkAt Wt₁ (capAt id C (t₀.push y) o site)).support k =
    (TWorld.chkAt (D.world t₀ ht₀) (capAt id C t₀ o site)).support k) ∨
    (∃ o₀ site₀, Demanded id C (O.home₁ (O.orgRec y)) o₀ site₀ ∧ ∀ k ∈ reservedNames,
    (TWorld.chkAt Wt₁ (capAt id C (t₀.push y) o site)).support k =
    ((TWorld.chkAt (D.world _ h₁) (capAt id C (O.home₁ (O.orgRec y)) o₀ site₀)).support k).map φ) ∨
    Reserved Wt₁ (TWorld.chkAt Wt₁ (capAt id C (t₀.push y) o site))

/-- The home item's certified step on a retained record of it, and the placed counterpart of that
record: its occurrences and sites, its retained fields (a flagged record's only in that it is not
a safe mutual definition), the vacancy of the placed first occurrence in the receiver's
predecessor for a safe single declaration (the other branches do not consume this test), the placed
signature, kept value and quotient prerequisites of a safe
record, and the supplier of the block's transported step. The caller chooses the retained record
whose step is the home's. -/
def RecordTargetPlaced (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    {t₀ : ModuleCut Nat} (y : ModuleItem Nat) (ht₀ : D.inDom t₀)
    (h₀ : D.inDom (O.home₀ (O.orgRec y))) (h₁ : D.inDom (O.home₁ (O.orgRec y)))
    {φ : Placement → Placement} (m : WMor (D.world _ h₀) (D.world t₀ ht₀) φ) : Prop :=
  ∃ q occ sites keep, RetainedAt (O.homeItem (O.orgRec y)) q occ sites keep ∧
    StepRecordAt fullInd C (O.home₀ (O.orgRec y)) (O.home₁ (O.orgRec y)) q occ sites keep
      (D.world _ h₀) (D.world _ h₁) ∧
      ∃ q' occ' sites' ρ, RetainedAt y q' occ' sites' keep ∧ q'.submittedSafe = q.submittedSafe ∧
        (q.submittedSafe = true → DeclPlaced ρ keep q.submitted q'.submitted) ∧
        (q.submittedSafe = false → ∀ ds, q'.submitted ≠ .mutualDefs ds .safe) ∧
        occ' 0 = φ (occ 0) ∧
        (q.submittedSafe = true → ∀ sig, DeclView.sig? q.submitted = some sig →
          (D.world t₀ ht₀).coord (φ (occ 0)) = none) ∧
        (q.submittedSafe = true → ∀ sig, DeclView.sig? q.submitted = some sig → (sig.params.map ρ.name).Nodup ∧
          TreePlaced (capAt id C (O.home₀ (O.orgRec y)) (occ 0) sites.sig).cells
            (capAt id C t₀ (occ' 0) sites'.sig).cells ρ sig.ty ∧
          TreeRefsPlaced φ ρ (capAt id C (O.home₀ (O.orgRec y)) (occ 0) sites.sig)
            (capAt id C t₀ (occ' 0) sites'.sig) sig.ty) ∧
        (q.submittedSafe = true → ∀ v, DeclView.keptValue? keep q.submitted = some v →
          TreePlaced (capAt id C (O.home₀ (O.orgRec y)) (occ 0) sites.value).cells
            (capAt id C t₀ (occ' 0) sites'.value).cells ρ v ∧
          TreeRefsPlaced φ ρ (capAt id C (O.home₀ (O.orgRec y)) (occ 0) sites.value)
            (capAt id C t₀ (occ' 0) sites'.value) v) ∧
        (q.submittedSafe = true → ∀ sig k, q.submitted = .quotient sig k →
          CapturePlaced C φ (occ 0) (occ' 0) ∧ ∃ ops : QuotOperands,
            ops.Bind (capAt id C (O.home₀ (O.orgRec y)) (occ 0) sites.sig) (C.quotient (occ 0)) ∧
            ∀ n ∈ ops.handles, ∀ p,
              resolveAt (capAt id C (O.home₀ (O.orgRec y)) (occ 0) sites.sig) n = some p →
              resolveAt (capAt id C t₀ (occ' 0) sites'.sig) (ρ.decl n) = some (φ p)) ∧
        ∀ (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
          (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))),
          BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds →
          (∀ params types, q.submittedSafe = true → q.submitted = .block params types →
            StepBlockC id fullInd (moduleBlockReads C (O.home₀ (O.orgRec y)) (O.home₁ (O.orgRec y)) occ
              q.before params types (D.world _ h₀) (D.world _ h₁)) q.before q.after q.rows params types →
            ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
              StepBlockC id fullInd (moduleBlockReads C t₀ (t₀.push y) occ' q'.before params
                (types.map (SubmittedFormer.reloc ρ)) (D.world t₀ ht₀) Wt₁)
                q'.before q'.after q'.rows params (types.map (SubmittedFormer.reloc ρ)))

/-- V at the receiver: the target cut's quotient uniqueness makes the new role of a placed member
vacant in the receiver's predecessor world. -/
theorem memberVacant_of_unique {t₀ : ModuleCut Nat} {y : ModuleItem Nat} {Ws₀ Wt₀ : TWorld}
    {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ) (semT₀ : CutSemM id C t₀ Wt₀)
    (rowsT : CutRowsWF id C (t₀.push y)) (unique : QuotUniqueAt id C (t₀.push y))
    (matchT : QuotCapturesMatch C ((t₀.push y).rows id)) {o : Placement}
    (placed : CapturePlaced C φ o (φ o)) {r : PlacedRow Nat} (hr : r ∈ y.rows id) (hocc : r.occ = φ o)
    {tag : String} (hk : r.row.kind = .quotient tag) : MemberVacant C o m := by
  intro ηQ family hne hfam hco
  have hrT : r ∈ (t₀.push y).rows id := List.mem_append_right _ hr
  have hq : C.quotient (φ o) = (C.quotient o).map φ := placed
  have rowT : (C.quotient (φ o)).row = φ o := by rw [← hocc]; exact (matchT r hrT tag hk).1
  have installed : C.quotient (φ o) ∈ (t₀.push y).quotCaptures id C :=
    mem_quotCaptures.mpr ⟨r, hrT, ⟨tag, hk⟩, by rw [hocc]⟩
  have kept : t₀.quotCaptures id C ⊆ (t₀.push y).quotCaptures id C :=
    ModuleCut.quotCaptures_subset id C (.skip y (Sub.refl' t₀))
  have fresh : ∀ c ∈ t₀.quotCaptures id C, c.row ≠ (C.quotient (φ o)).row := by
    intro c hc heq
    obtain ⟨r', hr', ⟨tag', hk'⟩, rfl⟩ := mem_quotCaptures.mp hc
    have hrow' := (matchT r' (List.mem_append_left _ hr') tag' hk').1
    have e : r'.occ = r.occ := hrow'.symm.trans (heq.trans (rowT.trans hocc.symm))
    have hmem : r'.occ ∈ (y.rows id).map (·.occ) := by rw [e]; exact List.mem_map_of_mem hr
    have hn := rowsT.1
    simp only [ModuleCut.rows, List.map_append] at hn
    exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem hr') hmem
  have famT : (C.quotient (φ o)).family = some (φ family) := by rw [hq]; simp [QuotCapture.map, hfam]
  have kindT : (C.quotient (φ o)).kind = (C.quotient o).kind := by rw [hq]; rfl
  have typeT : Wt₀.coord (φ family) = some (.quotTy (m.ρ.apply ηQ)) := m.coord family _ hco
  have := vacant_of_unique kept unique semT₀.quotGroups semT₀.quotKind installed fresh
    (by rw [kindT]; exact hne) famT typeT
  rw [kindT] at this
  exact this

/-- R: a replay block of an input whose origin's home is in the diagram extends the invariant, its
world the home step transported along a morphism from the home's predecessor. -/
theorem replay_block (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {t₀ : ModuleCut Nat} {b : ReplayBlock Nat} (ht₀ : D.inDom t₀)
    (fresh : ¬ D.inDom (t₀.push (.replay b))) (input : C.qualifiedReplay b = false)
    (orgInj₁ : OrgInj id O (t₀.push (.replay b))) (ready : TransportReady D C O t₀ (.replay b) ht₀) :
    ∃ Wt₁, Inv fullInd C O Base (D.extend (t₀.push (.replay b)) Wt₁ (TDiagramM.closes_push ht₀)) := by
  obtain ⟨h₀, h₁, certified, φ, m, embed, place, rowsS, rowsT, matchS, quotUnique, matchT, memberRow, capPlaced, cellsS,
    cellsT, params, reloc, rel, refs, axiomSites, reservedSites⟩ := ready
  obtain ⟨⟨_, wfH₀, catH₀, ledgerH₀⟩, _⟩ := inv.«ok» _ h₀
  have h₁' : D.inDom ((O.home₀ (O.orgRec (.replay b))).push (O.homeItem (O.orgRec (.replay b)))) := h₁
  obtain ⟨⟨realH₁, wfH₁, catH₁, ledgerH₁⟩, semH₁⟩ := inv.«ok» _ h₁'
  obtain ⟨⟨_, wfT₀, catT₀, ledgerT₀⟩, semT₀⟩ := inv.«ok» _ ht₀
  unfold RealizesM at realH₁
  obtain ⟨_, homeStep⟩ := realH₁
  obtain ⟨q, occ, sites, keep, hret, step⟩ := homeStepR homeStep certified
  obtain ⟨exts, addeds, homeB⟩ := step.bindings
  have reflect : ∀ {ι} (η : Head (D.world _ h₀).ζ (.inductive ι)) d₁,
      (D.world _ h₁').indDecor (η.map exts.sigs) = some d₁ →
        ∃ d₀, (D.world _ h₀).indDecor η = some d₀ ∧ d₁ = d₀.map exts :=
    fun η d₁ h => inv.reflect (O.home₀ (O.orgRec (.replay b))) (O.homeItem (O.orgRec (.replay b))) h₁' exts
      η d₁ h
  have vacantT : ∀ p ∈ addeds, (D.world t₀ ht₀).coord (φ p.1) = none := by
    intro p hp
    obtain ⟨r₀, hr₀, hocc, -⟩ := added_row homeB catH₀ catH₁ hp
    obtain ⟨r'', hr'', hocc'', -⟩ := place.forward r₀ hr₀
    cases hc : (D.world t₀ ht₀).coord (φ p.1) with
    | none => rfl
    | some rc =>
      refine (disjoint_item rowsT (catT₀.occ hc) ?_).elim
      rw [← hocc, ← hocc'']
      exact List.mem_map_of_mem hr''
  have places : ∀ {p p' : Placement × RoleCoord (ζ := (D.world _ h₁).ζ)},
      p ∈ addeds → p' ∈ addeds → φ p.1 = φ p'.1 → p.1 = p'.1 := by
    intro p p' hp hp' heq
    obtain ⟨r₀, hr₀, hocc, -⟩ := added_row homeB catH₀ catH₁ hp
    obtain ⟨r₁, hr₁, hocc₁, -⟩ := added_row homeB catH₀ catH₁ hp'
    rw [← hocc, ← hocc₁] at heq ⊢
    exact place.injective (List.mem_map_of_mem hr₀) (List.mem_map_of_mem hr₁) heq
  obtain ⟨Wt₁, ⟨extt, m₁, stepExt⟩, hwf⟩ := ext_of_stepRecord m step wfH₁ homeB reflect vacantT places
    (fun sig k hs hq => by
      obtain ⟨r₀, hr₀, hocc₀, tag, hk₀⟩ := memberRow q occ sites keep hret sig k hs hq
      obtain ⟨r', hr', hocc', -, -, ρ', hρ'⟩ := place.forward r₀ hr₀
      have hk' : r'.row.kind = .quotient tag := by rw [hρ'.kind, hk₀]; rfl
      rw [← hocc₀]
      exact memberVacant_of_unique m semT₀ rowsT quotUnique matchT (capPlaced r₀ hr₀ tag hk₀) hr' hocc' hk') wfT₀
  have coupled := coupling_transported place fresh homeB stepExt wfH₁ wfT₀ catH₀ catH₁ catT₀ semH₁ semT₀
    ledgerH₀ ledgerH₁ ledgerT₀ rowsS rowsT matchS capPlaced cellsS cellsT params reloc rel refs axiomSites
    (reservedSites exts addeds Wt₁ extt m₁ homeB stepExt)
  refine ⟨Wt₁, inv_extend inv baseMono ht₀ fresh h₀ h₁ m embed homeB stepExt hwf ?_ orgInj₁ coupled⟩
  simp only [ItemStep, input, Bool.false_eq_true, ↓reduceIte]
  have hle := D.extend_le (t₀.push (.replay b)) Wt₁ (TDiagramM.closes_push ht₀)
  refine ⟨hle.inDom ht₀, .inr rfl, hle.inDom h₀, hle.inDom h₁, φ, ?_⟩
  rw [hle.world h₀, hle.world h₁, hle.world ht₀]
  refine ⟨m, exts, addeds, homeB, ?_⟩
  have hw : (D.extend (t₀.push (.replay b)) Wt₁ (TDiagramM.closes_push ht₀)).world (t₀.push (.replay b))
      (.inr rfl) = Wt₁ := extend_world_new fresh _
  rw [hw]
  exact ⟨extt, m₁, stepExt⟩

/-- RC: an opaque step without its body takes the body of the record's own evidence, retyped at
the step's type. -/
theorem StepConstAt.withBody {h : ModuleCut Nat} {o : Placement} {sigSite valueSite : ReadSite Nat}
    {sig : SignatureView Nat} {isThm : Bool} {W₀ W₁ : TWorld} {v : Nat}
    (step : StepConstAt C h o sigSite valueSite sig none isThm .opaque W₀ W₁)
    (ev : ConstEvidenceAt C h o sigSite valueSite sig (some v) isThm)
    (wf₀ : EnvWF W₀.E) (cat₀ : CatOKM h W₀) (sem₀ : CutSemM id C h W₀) :
    StepConstAt C h o sigSite valueSite sig (some v) isThm .opaque W₀ W₁ := by
  obtain ⟨nd, A, u, entry, read, typing, thm, ⟨hent, -⟩, rest⟩ := step
  unfold ConstEvidenceAt at ev
  obtain ⟨-, -, evW⟩ := ev
  obtain ⟨nd', A', u', read', -, -, body⟩ := evW W₀ wf₀ cat₀ sem₀
  obtain ⟨t, readV, -⟩ := body v rfl
  obtain ⟨readV', typV⟩ := const_retyped read' read readV
  exact ⟨nd, A, u, entry, read, typing, thm, ⟨hent, fun v' hv => by cases hv; exact ⟨t, readV', typV⟩⟩, rest⟩

/-- The evidence a submission away from home needs for its body: for a safe theorem, or a safe
opaque whose retained identity is not its body (`keepsBody` false), the record's own scoped
constant evidence at its predecessor. Any other item needs none. -/
def ErasedBodyEvidence (C : CaptureData Nat) (t₀ : ModuleCut Nat) (y : ModuleItem Nat) : Prop :=
  ∀ q', y = .submitted q' → keepsBody q' = false → q'.submittedSafe = true →
    ∀ sig v isThm, (q'.submitted = .theoremRow sig v ∧ isThm = true ∨
        q'.submitted = .opaqueRow sig v false ∧ isThm = false) →
      ConstEvidenceAt C t₀ ⟨q'.epoch, q'.eventIdx, 0⟩ (.submittedSignature 0) (.submittedValue 0) sig
        (some v) isThm

/-- An item that is not a submission needs no body evidence. -/
theorem ErasedBodyEvidence.of_not_submission {t₀ : ModuleCut Nat} {y : ModuleItem Nat}
    (notSubmission : ∀ q, y ≠ .submitted q) : ErasedBodyEvidence C t₀ y :=
  fun q' hy => (notSubmission q' hy).elim

/-- A submission's retained step is its step: the body of a theorem or of an opaque whose retained
identity is not its body comes from the record's own evidence (RC). -/
theorem stepM_of_stepR {t₀ : ModuleCut Nat} {q' : RecordView Nat} {W₀ W₁ : TWorld}
    (wf₀ : EnvWF W₀.E) (cat₀ : CatOKM t₀ W₀) (sem₀ : CutSemM id C t₀ W₀)
    (body : ErasedBodyEvidence C t₀ (.submitted q'))
    (step : StepR fullInd C t₀ (.submitted q') W₀ W₁) : StepM fullInd C t₀ q' W₀ W₁ := by
  obtain ⟨q, occ, sites, keep, ⟨hq', hocc, hsites, hkeep⟩, st⟩ := step
  rw [hq', hocc, hsites, hkeep] at st
  unfold StepM
  cases hs : q'.submittedSafe <;> rcases hq : q'.submitted with ⟨sig, _ | _⟩ | ⟨d, _ | _ | _⟩ |
    ⟨sig, v⟩ | ⟨sig, v, _ | _⟩ | ⟨np, ts⟩ | ⟨sig, k⟩ | ⟨ds, _ | _ | _⟩ <;>
    simp only [StepRecordAt, hs, hq, ↓reduceIte] at st ⊢
  all_goals first
    | exact st
    | (cases k <;> exact st)
    | skip
  · have hk : keepsBody q' = false := by simp [keepsBody, hq]
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at st
    exact st.withBody (body q' rfl hk hs sig v true (.inl ⟨hq, rfl⟩)) wf₀ cat₀ sem₀
  · cases hk : keepsBody q' <;> simp only [hk, Bool.false_eq_true, ↓reduceIte] at st
    · exact st.withBody (body q' rfl hk hs sig v false (.inr ⟨hq, rfl⟩)) wf₀ cat₀ sem₀
    · exact st

/-- An item that takes the certified step of its origin's home on its retained record, at placed
occurrences and placed captures, extends the invariant, and its world is the home step transported
along a morphism from the home's predecessor. Two instances: B1d (and R at a leaf block), a placed
submission or a certified replay, with `ErasedBodyEvidence.of_not_submission` and no body claimed;
and the second clause of the module theorem, a submission away from home, whose own step reads the
body of a theorem or erased opaque from the record's evidence (RC). -/
theorem transported_step (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {t₀ : ModuleCut Nat} {y : ModuleItem Nat} (ht₀ : D.inDom t₀)
    (fresh : ¬ D.inDom (t₀.push y))
    (body : ErasedBodyEvidence C t₀ y)
    (retained : ∀ b, y = .replay b → C.qualifiedReplay b = true)
    (orgInj₁ : OrgInj id O (t₀.push y)) (ready : TransportReady D C O t₀ y ht₀)
    (target : RecordTargetPlaced fullInd C O D y ht₀ ready.h₀ ready.h₁ ready.m) :
    ∃ Wt₁, Inv fullInd C O Base (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) ∧
      ReplayStepT (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) O t₀ y := by
  obtain ⟨h₀, h₁, certified, φ, m, embed, place, rowsS, rowsT, matchS, quotUnique, matchT, memberRow, capPlaced, cellsS,
    cellsT, params, reloc, rel, refs, axiomSites, reservedSites⟩ := ready
  obtain ⟨⟨_, wfH₀, catH₀, ledgerH₀⟩, _⟩ := inv.«ok» _ h₀
  have h₁' : D.inDom ((O.home₀ (O.orgRec y)).push (O.homeItem (O.orgRec y))) := h₁
  obtain ⟨⟨-, wfH₁, catH₁, ledgerH₁⟩, semH₁⟩ := inv.«ok» _ h₁'
  obtain ⟨⟨_, wfT₀, catT₀, ledgerT₀⟩, semT₀⟩ := inv.«ok» _ ht₀
  obtain ⟨q, occ, sites, keep, hret, step, q', occ', sites', ρ, hret', safe, decl, flaggedShape, hocc,
    vacant, sigPlaced, valPlaced, quotPlaced, suppliers⟩ := target
  obtain ⟨exts, addeds, homeB⟩ := step.bindings
  have reflect : ∀ {ι} (η : Head (D.world _ h₀).ζ (.inductive ι)) d₁,
      (D.world _ h₁').indDecor (η.map exts.sigs) = some d₁ →
        ∃ d₀, (D.world _ h₀).indDecor η = some d₀ ∧ d₁ = d₀.map exts :=
    fun η d₁ h => inv.reflect (O.home₀ (O.orgRec y)) (O.homeItem (O.orgRec y)) h₁' exts η d₁ h
  have block := suppliers exts addeds homeB
  obtain ⟨Wt₁, ⟨extt, m₁, stepExt⟩, hwf, stepT⟩ := stepRecord_transported m wfT₀ wfH₁ catT₀ safe decl
    flaggedShape hocc
    step homeB reflect vacant sigPlaced valPlaced quotPlaced
    (fun sig k hs hq => by
      obtain ⟨r₀, hr₀, hocc₀, tag, hk₀⟩ := memberRow q occ sites keep hret sig k hs hq
      obtain ⟨r', hr', hocc', -, -, ρ', hρ'⟩ := place.forward r₀ hr₀
      have hk' : r'.row.kind = .quotient tag := by rw [hρ'.kind, hk₀]; rfl
      rw [← hocc₀]
      exact memberVacant_of_unique m semT₀ rowsT quotUnique matchT (capPlaced r₀ hr₀ tag hk₀) hr' hocc' hk') block
  have coupled := coupling_transported place fresh homeB stepExt wfH₁ wfT₀ catH₀ catH₁ catT₀ semH₁ semT₀
    ledgerH₀ ledgerH₁ ledgerT₀ rowsS rowsT matchS capPlaced cellsS cellsT params reloc rel refs axiomSites
    (reservedSites exts addeds Wt₁ extt m₁ homeB stepExt)
  have hle := D.extend_le (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)
  have hw : (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)).world (t₀.push y) (.inr rfl) = Wt₁ :=
    extend_world_new fresh _
  have stepR : StepR fullInd C t₀ y (D.world t₀ ht₀) Wt₁ := ⟨q', occ', sites', keep, hret', stepT⟩
  have itemStep : ItemStep fullInd C O (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) t₀ y
      (D.world t₀ ht₀) Wt₁ := by
    cases y with
    | submitted q₀ => exact stepM_of_stepR wfT₀ catT₀ semT₀ body stepR
    | placedSubmitted q₀ place₀ => exact stepR
    | replay b =>
      simp only [ItemStep, retained b rfl, ↓reduceIte]
      exact stepR
  refine ⟨Wt₁, inv_extend inv baseMono ht₀ fresh h₀ h₁ m embed homeB stepExt hwf itemStep orgInj₁ coupled, ?_⟩
  refine ⟨hle.inDom ht₀, .inr rfl, hle.inDom h₀, hle.inDom h₁, φ, ?_⟩
  rw [hle.world h₀, hle.world h₁, hle.world ht₀]
  refine ⟨m, exts, addeds, homeB, ?_⟩
  rw [hw]
  exact ⟨extt, m₁, stepExt⟩

end Leap.ModuleTheory
