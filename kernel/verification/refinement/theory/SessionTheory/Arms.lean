module

public import SessionTheory.ArmQuot

/-!
# The seed, the arms and the queries

Theory paper T20–T22: the seed diagram of the fresh cuts, the dispatch of a record to its arm by
the kind of its submission, the queries, and `session_arms`, the theorem the refinement composes
with.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### T21: the seed -/

/-- The world of a fresh cut: the private `PUnit` seed with no bindings. -/
noncomputable def freshT : TWorld where
  ζseed := punitSigs
  ζ := punitSigs
  seedEnv := punitEnv
  E := punitEnv
  seedFromPUnit := .refl
  aboveSeed := .refl
  coord _ := none
  indDecor _ := none
  coordInj _ _ _ h := by cases h
  seedPriv _ _ h := by cases h

/-- The diagram of the fresh cuts. -/
noncomputable def seedT : TDiagram H where
  inDom h := ∃ i, h = .fresh i
  closed h hh := by obtain ⟨i, rfl⟩ := hh; trivial
  world _ _ := freshT

/-- T21. -/
theorem seed (fullInd : Bool) (i : Nat) :
    CutOKT index fullInd (seedT (H := H)) (.fresh i) ⟨i, rfl⟩ ∧ CutSem index (.fresh i) freshT := by
  have hsup : ∀ (c : Cells H) k, (freshT.chk index (.fresh i) c).support k = none := by
    intro c k
    simp [TWorld.chk, TWorld.pub, onCoordinates, supportAt, atName, Cut.named, Cut.rows]
  refine ⟨⟨⟨rfl, rfl, HEq.rfl, HEq.rfl, fun _ => rfl, fun _ => rfl⟩, punitEnv_wf, ⟨?_, ?_⟩, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, propProj_none _ _ _ fun _ => rfl⟩⟩
  · intro o
    simp [seedT, freshT, Cut.safeOccs, Cut.rows]
  · intro sig η
    cases η with
    | here => simp [RolesBound, seedT, freshT]
    | there η' => cases η'
  · unfold LedgerT
    refine ⟨fun a ha => ?_, fun nl η => ?_⟩
    · simp [Cut.safeAxioms] at ha
    · cases η with
      | there η' => cases η'
  · intro _ r hr; simp [Cut.rows] at hr
  · intro r _ _ _ _ hr; simp [Cut.rows] at hr
  · intro r _ hr; simp [Cut.rows] at hr
  · intro η₁
    cases η₁ with
    | there η' => cases η'
  · intro ηQ
    cases ηQ with
    | there η' => cases η'
  · intro c
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ h _ => ?_⟩ <;>
      rw [hsup] at h <;> cases h

/-! ### T22: queries -/

/-- T22. -/
theorem query_arm {fullInd : Bool} {D : TDiagram H} {h : Cut H} {hh : D.inDom h}
    {obs : QueryView H} (hok : CutOKT index fullInd D h hh) (hS : CutSem index h (D.world h hh))
    (hev : QueryEvidence index h obs) : QueryPostT index h (D.world h hh) obs :=
  hev _ hok.2.1 hok.2.2.1 hS

/-! ### The arms -/

/-- The evidence each arm receives, by the dispatch of `StepT`. -/
noncomputable def RecordEvidence (fullInd : Bool) (h : Cut H) (q : RecordView H) : Prop :=
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => True
  | false, _ => True
  | true, .axiomRow sig false => ConstEvidence index h q sig none false ∧ ConstNameOK index q sig
  | true, .definition d .safe =>
    ConstEvidence index h q d.sig (some d.value) false ∧ ConstNameOK index q d.sig
  | true, .theoremRow sig v => ConstEvidence index h q sig (some v) true ∧ ConstNameOK index q sig
  | true, .opaqueRow sig v false =>
    ConstEvidence index h q sig (some v) false ∧ ConstNameOK index q sig
  | true, .quotient sig k => QuotEvidence index h q sig (quotKind k)
  | true, .block _ _ => BlockArm index fullInd h q
  | true, _ => True

/-- T18 or T19, by the kind of the quotient primitive. -/
theorem arm_quot {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    {sig : SignatureView H} {k : Metalean.Export.QuotKind} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .quotient sig k) (hev : QuotEvidence index h q sig (quotKind k)) :
    ArmGoal index fullInd D h q hh := by
  by_cases hk : k = .type
  · subst hk
    exact arm_quot_type index hh hD hSall hwf hnew hsafe hsub hev
  · exact arm_quot_member index hh hD hSall hwf hnew hsafe hsub hk hev

/-- Every record reaches its arm (T16–T20); a record whose submission no arm takes is excluded by
the shape of a well-formed cut. -/
theorem arm {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    (hev : RecordEvidence index fullInd h q) : ArmGoal index fullInd D h q hh := by
  have hshape := hwf.shape
  rcases hq : q.submitted with ⟨sig, _ | _⟩ | ⟨d, _ | _ | _⟩ | ⟨sig, v⟩ | ⟨sig, v, _ | _⟩ |
    ⟨np, ts⟩ | ⟨sig, k⟩ | ⟨ds, _ | _ | _⟩ <;>
  cases hs : q.submittedSafe <;>
  simp only [RecordShape, RecordEvidence, hs, hq] at hshape hev
  all_goals first
    | exact arm_flagged index hh hD hSall hwf hnew hs fun W₀ W₁ hf => by
        simp only [StepT, hs, hq]; exact hf
    | exact arm_axiom index hh hD hSall hwf hnew hs hq hev.1 hev.2
    | exact arm_def index hh hD hSall hwf hnew hs hq hev.1 hev.2
    | exact arm_opaque index hh hD hSall hwf hnew hs hshape (fun W₀ W₁ h => by
        simp only [StepT, hs, hq]; exact h) hev.1 hev.2
    | exact arm_quot index hh hD hSall hwf hnew hs hq hev
    | exact hev D hh hD hSall hnew

/-! ### The theorem the refinement composes with -/

theorem session_arms (fullInd : Bool) :
    (∀ i, CutOKT index fullInd seedT (.fresh i) ⟨i, rfl⟩ ∧ CutSem index (.fresh i) freshT) ∧
    (∀ (D : TDiagram H) (h : Cut H) (q : RecordView H) (hh : D.inDom h),
      (∀ h' hh', CutOKT index fullInd D h' hh') → (∀ h' hh', CutSem index h' (D.world h' hh')) →
      CutWF index (h.snoc q) → ¬ D.inDom (h.snoc q) → RecordEvidence index fullInd h q →
      ArmGoal index fullInd D h q hh) ∧
    (∀ (D : TDiagram H) (h : Cut H) (hh : D.inDom h) obs,
      CutOKT index fullInd D h hh → CutSem index h (D.world h hh) → QueryEvidence index h obs →
      QueryPostT index h (D.world h hh) obs) :=
  ⟨seed index fullInd, fun _ _ _ hh hD hS hwf hnew hev => arm index hh hD hS hwf hnew hev,
    fun _ _ _ _ hok hS hev => query_arm index hok hS hev⟩

end Leap.SessionTheory
