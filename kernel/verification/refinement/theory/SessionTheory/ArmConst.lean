module

public import SessionTheory.Coupling
public import SessionTheory.Diagram
public import SessionTheory.Grow
public import SessionTheory.NewRows
public import SessionTheory.PropProj

/-!
# The arms of a safe constant record and of a flagged record

Theory paper §4.6, T15 (`occ_fresh`), T16 (`arm_const`), T17 (`arm_flagged`).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### Shapes of a single-row record -/

theorem typedRead_typing_nil {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {nodes : Nat → Option (NodeView H)}
    {levels : Nat → Option (LevelView H)} {ps : List H} {hnd : ps.Nodup}
    {φ : H → Option (Var 0)} {e : H} {r T : Expr ζ ps.length 0}
    (h : TypedRead index E K B nodes levels ps hnd .nil φ e r T) : E[.nil] ⊢[K] r : T := by
  have h2 := h.2.1
  have hσ : (LocalTele.nil : LocalTele ζ ps.length 0 0).letSubst = Subst.id :=
    funext fun v => v.elim0
  simpa [LocalTele.toCtx, hσ] using h2

theorem placed_single {q : RecordView H} {k : H} {r : RowView H} (hrows : q.rows = [(k, r)])
    {nm : Lean.Name} (hdec : decodeName index q.after k = some nm) :
    q.placed index = [⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩] := by
  simp [RecordView.placed, hrows, List.zipIdx, hdec]

/-- The one row of a single-row record, with the name its key denotes. -/
theorem single_row {q : RecordView H} {sig : SignatureView H} {kindOK : KindView H → Prop}
    (hcells : CellsLe q.before q.after) (hs : SingleRowShape index q sig kindOK) :
    ∃ (r : RowView H) (nm : Lean.Name), q.rows = [(sig.name, r)] ∧ r.name = sig.name ∧
      r.params = sig.params ∧ r.ty = sig.ty ∧ r.Safe ∧ kindOK r.kind ∧
      NameDenotes index q.before.key sig.name nm ∧
      q.placed index = [⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩] := by
  obtain ⟨r, hrows, hn, hp, ht, hsafe, hk, nm, hnm⟩ := hs
  have hdec : decodeName index q.after sig.name = some nm :=
    (decodeName_eq_some index).mpr (nameDenotes_mono index hcells hnm)
  exact ⟨r, nm, hrows, hn, hp, ht, hsafe, hk, hnm, placed_single index hrows hdec⟩

/-- T15: the new placement has no coordinate in the predecessor world. -/
theorem occ_fresh {W₀ : TWorld} {h : Cut H} {q : RecordView H} (hcat : CatOK index h W₀)
    (hwf : CutWF index (h.snoc q)) {r : PlacedRow H} (hr : r ∈ q.placed index) :
    W₀.coord r.occ = none := by
  cases hc : W₀.coord r.occ with
  | none => rfl
  | some rc =>
    exfalso
    have hold := old_of_coord index hcat hwf (List.mem_append_right _ hr) hc
    have hn := hwf.occs
    rw [rows_snoc, List.map_append] at hn
    exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem hold) (List.mem_map_of_mem hr)

/-- The reading of the record's type at the cells after the call, from its typed read before. -/
theorem read_after {W : TWorld} {h : Cut H} {q : RecordView H} (hcells : CellsLe q.before q.after)
    {ps : List H} {hnd : ps.Nodup} {e : H} {X : Expr W.ζ ps.length 0} {T : Expr W.ζ ps.length 0}
    (hT : TypedRead index W.E .all (W.pub index h q.before) q.before.node q.before.level ps hnd .nil
      (fun _ => none) e X T) :
    ExprDenotes index W.E .all (W.chk index h q.after) q.after.node q.after.level ps hnd .nil
      (fun _ => none) e X :=
  reads_grow_chk index W h hcells (reads_pub_to_chk index W h q.before hT.1)


/-! ### Assembling an arm -/

/-- An arm from its world: the step, the next world's well-formed environment, catalogue,
ledger and coupling. -/
theorem armGoal_of {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hnew : ¬ D.inDom (h.snoc q)) (hR₀ : RealizesT index fullInd D h hh)
    {W₁ : TWorld} (hstep : StepT index fullInd h q (D.world h hh) W₁) (hE₁ : EnvWF W₁.E)
    (hcat : CatOK index (h.snoc q) W₁)
    (hL : LedgerT index (D.extend (h.snoc q) W₁ hh) (h.snoc q) (D.extend_self _ _ _))
    (hS : CutSem index (h.snoc q) W₁) :
    ArmGoal index fullInd D h q hh := by
  have hw₁ := TDiagram.extend_world_new D (k := h.snoc q) (W := W₁) (hcl := hh) hnew
    (D.extend_self (h.snoc q) W₁ hh)
  refine ⟨W₁, ⟨?_, ?_, ?_, hL⟩, hS⟩
  · simp only [RealizesT]
    refine ⟨RealizesT.mono index (D.extend_le (h.snoc q) W₁ hh) h hh _ hR₀, ?_⟩
    rw [TDiagram.extend_world_old D (k := h.snoc q) (W := W₁) (hcl := hh) hh, hw₁]
    exact hstep
  · rw [hw₁]; exact hE₁
  · rw [hw₁]; exact hcat

/-- The names of the reserved inductive, constructor and quotient primitives. -/
def reservedNames : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq, `Quot, `Quot.mk, `Quot.lift,
    `Quot.ind]

/-- The arm of a record whose one safe row adds one constant head. -/
theorem arm_snoc_const {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    {kind : ConstKind} {nl : Nat} (entry : Entry (D.world h hh).ζ (.const kind nl))
    (hWF : EntryWF (D.world h hh).E entry)
    {r : RowView H} {nm : Lean.Name}
    (hplaced : q.placed index = [⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩])
    (hsafe : q.submittedSafe = true) (hnm : nm ∉ reservedNames) :
    let W₀ := D.world h hh
    let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
    let W₁ := W₀.snoc entry occ (.const kind nl .here) rfl
    StepT index fullInd h q W₀ W₁ →
    (∀ hE₁ : EnvWF W₁.E, RowReads index (W₁.logical index hE₁ (h.snoc q) q.after List.nil .nil) r occ) →
    (∀ a ∈ q.newAxioms index h, ∃ (η₁ : Head W₁.ζ (.const .axiom a.row.params.length))
      (hnd : a.row.params.Nodup) (A₀ : Expr W₀.ζ a.row.params.length 0),
      W₁.coord a.occ = some (.const .axiom a.row.params.length η₁) ∧
      ExprDenotes index W₀.E .all (W₀.pub index h a.cells)
        a.cells.node a.cells.level a.row.params hnd .nil (fun _ => none) a.row.ty A₀ ∧
      (W₁.E.get η₁).constType = A₀.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl).sigs) →
    (∀ (nl' : Nat) (η : Head W₁.ζ (.const .axiom nl')),
      (∃ η₀ : Head W₀.ζ (.const .axiom nl'),
        η = η₀.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl).sigs) ∨
      ∃ a ∈ q.newAxioms index h, a.row.params.length = nl' ∧
        W₁.coord a.occ = some (.const .axiom nl' η)) →
    ArmGoal index fullInd D h q hh := by
  intro W₀ occ W₁ hstep hrow hax hbx
  obtain ⟨hR₀, hE₀, hcat₀, hL₀⟩ := hD h hh
  have hS₀ := hSall h hh
  have hr : (⟨nm, occ, r, q.after, q.submittedSafe⟩ : PlacedRow H) ∈ q.placed index := by
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hfresh : W₀.coord occ = none := occ_fresh index hcat₀ hwf hr
  have hB := snoc_extends W₀ entry occ (.const kind nl .here) rfl hfresh
  have hE₁ : EnvWF W₁.E := EnvWF.snoc hE₀ hWF
  have hadded : ∀ p ∈ [(occ, (RoleCoord.const kind nl Head.here : RoleCoord (ζ := W₁.ζ)))],
      ∃ r' ∈ q.placed index, r'.occ = p.1 := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨_, hr, rfl⟩
  have hreflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁,
      W₁.indDecor (η.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl).sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map (Env.Prefix.step .refl) := by
    intro ι η d₁ hd
    change W₁.indDecor (.there η) = some d₁ at hd
    rw [TWorld.snoc_indDecor_there W₀ entry occ (.const kind nl .here) rfl η] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨d₀, hd₀, rfl⟩
  have hnames : ∀ r' ∈ q.placed index, r'.name ∉ reservedNames := by
    intro r' hr'
    rw [hplaced, List.mem_singleton] at hr'
    subst hr'; exact hnm
  refine armGoal_of index hh hnew hR₀ hstep hE₁ ?_ ?_ ?_
  · -- T13
    refine catOK_step index hcat₀ hB ?_ ?_ (fun η d₁ hd => hreflect η d₁ hd)
    · intro o
      rw [hplaced]
      simp only [List.mem_singleton, exists_eq_left, hsafe, true_and]
      constructor
      · rintro rfl; rfl
      · intro h; exact h
    · intro sig η
      cases η with
      | here => exact .inr ⟨occ, by simp [W₁, TWorld.snoc]⟩
      | there η₀ => exact .inl ⟨η₀, rfl⟩
  · -- T14
    exact ledger_step index hh hL₀ hnew hB hax hbx
  · -- T10
    refine cutSem_step index hwf hE₀ hE₁ hcat₀ hB hS₀ ?_ (fun η d₁ hd => hreflect η d₁ hd)
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro r' hr' _
      rw [hplaced, List.mem_singleton] at hr'
      subst hr'
      exact hrow hE₁
    · intro p hp ι η s c hc
      rw [List.mem_singleton] at hp; subst hp
      cases hc
    · intro p hp η
      rw [List.mem_singleton] at hp; subst hp
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> cases h
    · intro η₁ η₂
      cases η₁ with
      | there η₁' =>
        cases η₂ with
        | there η₂' => exact congrArg Head.there (hS₀.quotOne η₁' η₂')
    · refine quotEq_step index hwf hB hadded ?_ ?_ hS₀.quotEq
      · intro η₁
        cases η₁ with
        | there η₀ => exact ⟨η₀, rfl⟩
      · intro r' hr' he
        exact hnames r' hr' (he ▸ by simp [reservedNames])
    · refine reserved_step index hwf hB hS₀ hadded ?_
      intro r' hr' hm
      exact hnames r' hr' (by simp [reservedNames] at hm ⊢; rcases hm with h | h | h | h | h | h | h <;> simp [h])
    · exact propProj_snoc W₀ entry occ _ rfl hS₀.propProj

end Leap.SessionTheory
