module

public import ModuleTheory.HomeQuotient

/-!
# The first clause of the module theorem: an item at home

`HomeRecordEvidence` dispatches a submission's evidence by its kind, as the session's
`RecordEvidence` does: the scoped constant evidence of a safe constant and `QuotEvidenceAt` of a
quotient. A safe block takes `HomeBlockStep`, an internal hypothesis standing for the handoff from
the inductive milestone: at every coupled world of the predecessor, the block's step and the facts
about its new rows, heads and roles that the coupling at the extended cut reads. The block's public
evidence is `HomeBlock`; the bridge from it to `HomeBlockStep` is owed. `home_arm` extends the
invariant by a submission at its home; the diagram's own obligations (bases, origins, homes) are
discharged here, not by the handoff.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The handoff from the inductive milestone for a safe block at its home: at every coupled world
of the predecessor, the block's step, its `BindingsExtendT` and decoration reflection, the
well-formed extended environment, and what the coupling at the extended cut reads of the new rows,
heads and roles. -/
noncomputable def HomeBlockStep (fullInd : Bool) (C : CaptureData Nat) (h : ModuleCut Nat)
    (q : RecordView Nat) : Prop :=
  let x : ModuleItem Nat := .submitted q
  ∀ W₀ : TWorld, EnvWF W₀.E → CatOKM h W₀ → CutSemM id C h W₀ →
  ∃ (W₁ : TWorld) (ext : W₀.E.as ⟶ W₁.E.as) (added : List (Placement × RoleCoord (ζ := W₁.ζ))),
    StepM fullInd C h q W₀ W₁ ∧ BindingsExtendT W₀ W₁ ext added ∧
    (∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext) ∧
    EnvWF W₁.E ∧
    (∀ o, (∃ p ∈ added, p.1 = o) ↔ o ∈ ((x.rows id).filter (·.safeRecord)).map (·.occ)) ∧
    (∀ sig (η : Head W₁.ζ sig), (∃ η₀ : Head W₀.ζ sig, η = η₀.map ext.sigs) ∨ RolesBound W₁ sig η) ∧
    (∀ (wf₁ : EnvWF W₁.E) r, r ∈ x.rows id → r.safeRecord = true →
      RowReadsAt id C (h.push x) W₁ wf₁ r) ∧
    (∀ p ∈ added, ∀ {ι} (η : Head W₁.ζ (.inductive ι)) s c, p.2 = .ctor η s c →
      ∃ r ∈ x.rows id, r.occ = p.1 ∧ ∃ parent np nf, r.row.kind = .ctor parent np nf) ∧
    QuotGroups (x.quotCaptures C) W₁ ∧
    (∀ p ∈ added, ∀ k (ηQ : Head W₁.ζ .quot), p.2 = quotRole k ηQ →
      ∃ c ∈ x.quotCaptures C, c.row = p.1 ∧ c.kind = k) ∧
    (∀ {ι} (η : Head W₁.ζ (.inductive ι)) d, W₁.indDecor η = some d →
      (∀ η₀ : Head W₀.ζ (.inductive ι), η ≠ η₀.map ext.sigs) →
      PropProjMotiveOKMapStable W₁.E W₁.pre η d) ∧
    (∀ {ι} (η : Head W₁.ζ (.inductive ι)), (∀ η₀ : Head W₀.ζ (.inductive ι), η ≠ η₀.map ext.sigs) →
      0 < ι.nsorts) ∧
    (∀ a ∈ axiomsOf h (axiomSite x) (x.rows id), False) ∧
    (∀ (nl : Nat) (η : Head W₁.ζ (.const .axiom nl)), ∃ η₀ : Head W₀.ζ (.const .axiom nl), η = η₀.map ext.sigs)

/-- The evidence each home arm receives, by the kind of the submission. -/
noncomputable def HomeRecordEvidence (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat)
    (Base : BasePred) (h : ModuleCut Nat) (q : RecordView Nat) : Prop :=
  let o : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => False
  | false, _ => True
  | true, .axiomRow sig false =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) sig none false
  | true, .definition d .safe =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) d.sig (some d.value) false
  | true, .theoremRow sig v =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) sig (some v) true
  | true, .opaqueRow sig v false =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) sig (some v) false
  | true, .quotient sig k => QuotEvidenceAt C h q sig (SessionTheory.quotKind k)
  | true, .block _ _ => HomeBlockStep fullInd C h q
  | true, _ => False

/-- The home arm of a safe block, from the inductive milestone's handoff. -/
theorem home_block {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    (block : HomeBlockStep fullInd C h q) (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  obtain ⟨rows, -, -, -, -⟩ := wf.submittedParts
  obtain ⟨⟨-, wf₀, cat₀, ledger₀⟩, sem₀⟩ := inv.«ok» h hh
  obtain ⟨W₁, ext, added, step, hB, reflect, wf₁, coverage, roles, newRows, ctor, groups, kinds, prop,
    newFormer, noAxioms, axiomHeads⟩ := block (D.world h hh) wf₀ cat₀ sem₀
  have former₁ : ∀ {ι} (_η : Head W₁.ζ (.inductive ι)), 0 < ι.nsorts := by
    intro ι η
    by_cases old : ∃ η₀ : Head (D.world h hh).ζ (.inductive ι), η = η₀.map ext.sigs
    · obtain ⟨η₀, -⟩ := old
      exact inv.former h hh η₀
    · exact newFormer η fun η₀ e => old ⟨η₀, e⟩
  have coupled := coupling_home hh fresh hB reflect wf₀ cat₀ sem₀ ledger₀ rows cells coverage roles
    newRows ctor groups kinds (caps.reserved _ _ _ hB step) prop (fun a ha => (noAxioms a ha).elim)
    (fun nl η => .inl (axiomHeads nl η))
  subst home₀
  exact ⟨W₁, home_extend inv baseMono hh atHome fresh hB reflect wf₁ step orgInj₁ coupled former₁⟩

/-- An item at home: the session arm at its home cut, at captures. -/
theorem home_arm {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}
    (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (unique : QuotUniqueAt id C (h.push (.submitted q)))
    (ev : HomeRecordEvidence fullInd C O Base h q) (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  have shape := wf.submittedParts.2.2.1
  have cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r := fun r hr =>
    wf.cellsAgree r (List.mem_append_left _ hr)
  rcases hq : q.submitted with ⟨sig, _ | _⟩ | ⟨d, _ | _ | _⟩ | ⟨sig, v⟩ | ⟨sig, v, _ | _⟩ |
    ⟨np, ts⟩ | ⟨sig, k⟩ | ⟨ds, _ | _ | _⟩ <;>
  cases hs : q.submittedSafe <;>
  simp only [HomeRecordEvidence, hs, hq] at ev
  all_goals first
    | exact ev.elim
    | exact home_flagged inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs caps
    | exact home_axiom inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq ev caps
    | exact home_def inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq ev caps
    | exact home_block inv baseMono hh home₀ atHome fresh orgInj₁ wf cells ev caps
    | skip
  · -- a theorem
    refine home_opaque inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs ?_ (fun W₀ W₁ st => ?_)
      (by simp [submittedField, hq]) ev caps
    · simp only [ModuleRecordShape, RecordShape, hs, hq] at shape; exact shape
    · simp only [StepM, StepRecordAt, hs, hq, ↓reduceIte]; exact st
  · -- an opaque
    refine home_opaque inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs ?_ (fun W₀ W₁ st => ?_)
      (by simp [submittedField, hq]) ev caps
    · simp only [ModuleRecordShape, RecordShape, hs, hq] at shape; exact shape
    · simp only [StepM, StepRecordAt, hs, hq, ↓reduceIte]; exact st
  · -- a quotient
    cases k with
    | type => exact home_quot_type inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq ev caps
    | _ =>
      exact home_quot_member inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq (by decide) ev
        unique caps

end Leap.ModuleTheory
