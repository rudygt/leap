module

public import SessionTheory.ArmConst

/-!
# The arms of safe axiom, definition, theorem and opaque records

Theory paper T16 for each kind of constant record.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-- The submitted type (or body) of a record, read before the call in the predecessor world, read
at the cells after the call in an extended world. -/
theorem new_reading {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hB : BindingsExtendT W₀ W₁ ext added)
    (hcells : CellsLe q.before q.after) {ps : List H} {hnd : ps.Nodup} {e : H}
    {A T : Expr W₀.ζ ps.length 0}
    (hT : TypedRead index W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level ps hnd .nil
      (fun _ => none) e A T)
    (hP : ProjTeleOK index W₀.E (W₀.chk index h q.before) q.before.node e A) :
    ExprDenotes index W₁.E .all (W₁.chk index (h.snoc q) q.after) q.after.node q.after.level ps hnd
      .nil (fun _ => none) e (A.map ext.sigs) ∧
    ProjTeleOK index W₁.E (W₁.chk index (h.snoc q) q.after) q.after.node e (A.map ext.sigs) := by
  have hext := tableExt_step index (h := h) (q := q) hB (CellsLe.refl q.after)
  exact ⟨reads_map index hext (fun _ _ h => h) (fun _ _ h => h) (read_after index hcells hT),
    projTeleOK_map index hext (fun _ _ h => h) (projTeleOK_grow_chk index W₀ h hcells hP)⟩

theorem newAxioms_single {h : Cut H} {q : RecordView H} {nm : Lean.Name} {r : RowView H}
    (hplaced : q.placed index = [⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩])
    (hsafe : q.submittedSafe = true) :
    q.newAxioms index h =
      (match r.kind with
       | .axiomRow => [⟨⟨q.epoch, q.eventIdx, 0⟩, h, r, q.after⟩]
       | _ => []) := by
  cases hk : r.kind <;> simp [RecordView.newAxioms, hsafe, hplaced, hk]

/-- T16 for a safe axiom record. -/
theorem arm_axiom {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    {sig : SignatureView H} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .axiomRow sig false)
    (hev : ConstEvidence index h q sig none false) (hname : ConstNameOK index q sig) :
    ArmGoal index fullInd D h q hh := by
  have hshape : SingleRowShape index q sig (· = .axiomRow) := by
    have := hwf.shape; simp only [RecordShape, hsafe, hsub] at this; exact this
  obtain ⟨r, nm, hrows, hrn, hrp, hrt, hrsafe, hrk, hnm, hplaced⟩ :=
    single_row index hwf.cells hshape
  obtain ⟨hR₀, hE₀, hcat₀, hL₀⟩ := hD h hh
  have hS₀ := hSall h hh
  obtain ⟨hnd, A, u, hTR, hPT, -, -⟩ := hev (D.world h hh) hE₀ hcat₀ hS₀
  have hA := typedRead_typing_nil index hTR
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let nl := sig.params.length
  let W₁ := W₀.snoc (.axiom A) occ (.const .axiom nl .here) rfl
  have hr : (⟨nm, occ, r, q.after, q.submittedSafe⟩ : PlacedRow H) ∈ q.placed index := by
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hB := snoc_extends W₀ (.axiom A) occ (.const .axiom nl .here) rfl
    (occ_fresh index hcat₀ hwf hr)
  obtain ⟨hrd, hpt⟩ := new_reading index hB hwf.cells hTR hPT
  have hnmOK : nm ∉ reservedNames := hname nm hnm
  -- the row's own fields are the signature's
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk
  subst hrp hrt hrk
  let row : RowView H := ⟨⟨rn, rps, rty⟩, .axiomRow, ru, rp, rid⟩
  refine arm_snoc_const index hh hD hSall hwf hnew (.axiom A) (EntryWF.axiom ⟨u, hA⟩) hplaced hsafe
    hnmOK ?_ ?_ ?_ ?_
  · simp only [StepT, hsafe, hsub]
    exact ⟨hnd, A, u, .axiom A, hTR, hA, fun h => absurd h (by decide), ⟨rfl, HEq.rfl⟩, rfl,
      HEq.rfl, Env.Prefix.step .refl, hB⟩
  · intro hE₁
    have hco : W₁.coord occ = some (.const .axiom nl .here) := by simp [W₁, occ, TWorld.snoc]
    exact rowReads_new_axiom index (d := row) rfl hco hrd hpt
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := .axiom A) .refl) hA)
  · intro a ha
    rw [newAxioms_single index hplaced hsafe] at ha
    simp only [List.mem_singleton] at ha
    subst ha
    refine ⟨.here, hnd, A, by simp [TWorld.snoc], ?_, rfl⟩
    exact reads_chk_to_pub index W₀ h q.after (read_after index hwf.cells hTR)
  · intro nl' η
    cases η with
    | here =>
      refine .inr ⟨⟨occ, h, row, q.after⟩, ?_, rfl, by simp [occ, TWorld.snoc]⟩
      rw [newAxioms_single index hplaced hsafe]
      exact List.mem_singleton.mpr rfl
    | there η₀ => exact .inl ⟨η₀, rfl⟩


/-- T16 for a safe definition record. -/
theorem arm_def {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    {dsub : SubmittedDef H} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .definition dsub .safe)
    (hev : ConstEvidence index h q dsub.sig (some dsub.value) false)
    (hname : ConstNameOK index q dsub.sig) :
    ArmGoal index fullInd D h q hh := by
  have hshape : SingleRowShape index q dsub.sig (fun k => ∃ hints, k = .definition dsub.value hints) := by
    have := hwf.shape; simp only [RecordShape, hsafe, hsub] at this; exact this
  obtain ⟨r, nm, hrows, hrn, hrp, hrt, hrsafe, ⟨hints, hrk⟩, hnm, hplaced⟩ :=
    single_row index hwf.cells hshape
  obtain ⟨hR₀, hE₀, hcat₀, hL₀⟩ := hD h hh
  have hS₀ := hSall h hh
  obtain ⟨hnd, A, u, hTR, hPT, -, hbody⟩ := hev (D.world h hh) hE₀ hcat₀ hS₀
  obtain ⟨v', hTV, hPV⟩ := hbody dsub.value rfl
  have hA := typedRead_typing_nil index hTR
  have hv := typedRead_typing_nil index hTV
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let nl := dsub.sig.params.length
  let W₁ := W₀.snoc (.def A v') occ (.const .def nl .here) rfl
  have hr : (⟨nm, occ, r, q.after, q.submittedSafe⟩ : PlacedRow H) ∈ q.placed index := by
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hB := snoc_extends W₀ (.def A v') occ (.const .def nl .here) rfl
    (occ_fresh index hcat₀ hwf hr)
  obtain ⟨hrd, hpt⟩ := new_reading index hB hwf.cells hTR hPT
  obtain ⟨hvd, hvp⟩ := new_reading index hB hwf.cells hTV hPV
  have hnmOK : nm ∉ reservedNames := hname nm hnm
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨⟨sn, sps, sty⟩, sval, shints⟩ := dsub
  simp only at hrn hrp hrt hrk
  subst hrp hrt hrk
  let row : RowView H := ⟨⟨rn, rps, rty⟩, .definition sval hints, ru, rp, rid⟩
  refine arm_snoc_const index hh hD hSall hwf hnew (.def A v') (EntryWF.def ⟨u, hA⟩ hv) hplaced
    hsafe hnmOK ?_ ?_ ?_ ?_
  · simp only [StepT, hsafe, hsub]
    exact ⟨hnd, A, u, .def A v', hTR, hA, fun h => absurd h (by decide),
      ⟨v', hTV, hv, .inl ⟨rfl, HEq.rfl⟩⟩, rfl, HEq.rfl, Env.Prefix.step .refl, hB⟩
  · intro hE₁
    have hco : W₁.coord occ = some (.const .def nl .here) := by simp [W₁, occ, TWorld.snoc]
    exact rowReads_new_def index (d := row) rfl hco hrd hpt
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := .def A v') .refl) hA) hvd hvp
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := .def A v') .refl) hv)
  · intro a ha
    rw [newAxioms_single index hplaced hsafe] at ha
    cases ha
  · intro nl' η
    cases η with
    | there η₀ => exact .inl ⟨η₀, rfl⟩

/-- T16 for a safe opaque record, or a theorem (`isThm`). -/
theorem arm_opaque {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    {sig : SignatureView H} {v : H} {isThm : Bool} (hsafe : q.submittedSafe = true)
    (hshape : SingleRowShape index q sig (· = .opaqueRow))
    (hdisp : ∀ W₀ W₁, StepConst index h q sig (some v) isThm .opaque W₀ W₁ →
      StepT index fullInd h q W₀ W₁)
    (hev : ConstEvidence index h q sig (some v) isThm) (hname : ConstNameOK index q sig) :
    ArmGoal index fullInd D h q hh := by
  obtain ⟨r, nm, hrows, hrn, hrp, hrt, hrsafe, hrk, hnm, hplaced⟩ :=
    single_row index hwf.cells hshape
  obtain ⟨hR₀, hE₀, hcat₀, hL₀⟩ := hD h hh
  have hS₀ := hSall h hh
  obtain ⟨hnd, A, u, hTR, hPT, hthm, hbody⟩ := hev (D.world h hh) hE₀ hcat₀ hS₀
  obtain ⟨v', hTV, -⟩ := hbody v rfl
  have hA := typedRead_typing_nil index hTR
  have hv := typedRead_typing_nil index hTV
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let nl := sig.params.length
  let W₁ := W₀.snoc (.opaque A) occ (.const .opaque nl .here) rfl
  have hr : (⟨nm, occ, r, q.after, q.submittedSafe⟩ : PlacedRow H) ∈ q.placed index := by
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hB := snoc_extends W₀ (.opaque A) occ (.const .opaque nl .here) rfl
    (occ_fresh index hcat₀ hwf hr)
  obtain ⟨hrd, hpt⟩ := new_reading index hB hwf.cells hTR hPT
  have hnmOK : nm ∉ reservedNames := hname nm hnm
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk
  subst hrp hrt hrk
  let row : RowView H := ⟨⟨rn, rps, rty⟩, .opaqueRow, ru, rp, rid⟩
  refine arm_snoc_const index hh hD hSall hwf hnew (.opaque A) (EntryWF.opaque hv ⟨u, hA⟩) hplaced
    hsafe hnmOK ?_ ?_ ?_ ?_
  · exact hdisp _ _ ⟨hnd, A, u, .opaque A, hTR, hA, hthm, ⟨v', hTV, hv, .inr ⟨rfl, HEq.rfl⟩⟩, rfl,
      HEq.rfl, Env.Prefix.step .refl, hB⟩
  · intro hE₁
    have hco : W₁.coord occ = some (.const .opaque nl .here) := by simp [W₁, occ, TWorld.snoc]
    exact rowReads_new_opaque index (d := row) rfl hco hrd hpt
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := .opaque A) .refl) hA)
  · intro a ha
    rw [newAxioms_single index hplaced hsafe] at ha
    cases ha
  · intro nl' η
    cases η with
    | there η₀ => exact .inl ⟨η₀, rfl⟩


/-! ### T17: flagged records -/

theorem bindingsExtend_refl (W : TWorld) : BindingsExtendT W W .refl ([]) := by
  refine ⟨rfl, HEq.rfl, HEq.rfl, ?_, ?_, ?_, ?_⟩
  · intro o rc h; rw [h, envPrefix_refl_sigs, roleCoord_map_refl]
  · intro o rc h; exact .inl ⟨rc, h, (roleCoord_map_refl rc).symm⟩
  · intro p hp; cases hp
  · intro ι η d h
    change W.indDecor η = _
    rw [h]; exact congrArg some (indBlockDecor_map_refl d).symm

/-- At a step whose new rows have no coordinate, a spelling the checker table supports at the
next cut is supported by an old row. -/
theorem chk_support_uncoord {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H}
    {ext : W₀.E.as ⟶ W₁.E.as} {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hB : BindingsExtendT W₀ W₁ ext added)
    (h0 : ∀ p ∈ added, ∃ r ∈ q.placed index, r.occ = p.1)
    (hwf : CutWF index (h.snoc q)) (hnone : ∀ r ∈ q.placed index, W₁.coord r.occ = none)
    {sp : Lean.Name} {c : Cells H} {occ : Placement}
    (hs : (W₁.chk index (h.snoc q) c).support sp = some occ) :
    (W₀.chk index h c).support sp = some occ ∧
      ∃ rc₀, W₀.coord occ = some rc₀ ∧ W₁.coord occ = some (rc₀.map ext.sigs) := by
  simp only [TWorld.chk, onCoordinates_eq_some, TWorld.pub, supportAt] at hs ⊢
  obtain ⟨hs, hc⟩ := hs
  split at hs
  · rename_i hsp
    obtain ⟨r, hr, hrn, hro⟩ := (atName_named index hwf.names).mp hs
    rcases List.mem_append.mp hr with hold | hnew
    · subst hro
      obtain ⟨rc₁, hrc₁⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨rc₀, h₀, rfl⟩ := coord_old index hB h0 hwf hold hrc₁
      have hat : atName (h.named index) sp = some r.occ :=
        (atName_named index (names_pred index hwf.names)).mpr ⟨r, hold, hrn, rfl⟩
      refine ⟨⟨?_, by rw [h₀]; rfl⟩, rc₀, h₀, hrc₁⟩
      rw [ite_eq_left hsp]
      exact hat
    · subst hro
      rw [hnone r hnew] at hc
      cases hc
  · cases hs

/-- T17. -/
theorem arm_flagged {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    (hflag : q.submittedSafe = false)
    (hdisp : ∀ W₀ W₁, StepFlagged W₀ W₁ → StepT index fullInd h q W₀ W₁) :
    ArmGoal index fullInd D h q hh := by
  obtain ⟨hR₀, hE₀, hcat₀, hL₀⟩ := hD h hh
  have hS₀ := hSall h hh
  let W₀ := D.world h hh
  have hB := bindingsExtend_refl W₀
  have hsafe : ∀ r ∈ q.placed index, r.safeRecord = false := by
    intro r hr
    simp only [RecordView.placed, List.mem_filterMap, Option.map_eq_some_iff] at hr
    obtain ⟨_, _, _, _, rfl⟩ := hr
    exact hflag
  have hnone : ∀ r ∈ q.placed index, W₀.coord r.occ = none := by
    intro r hr
    cases hc : W₀.coord r.occ with
    | none => rfl
    | some rc =>
      exfalso
      have hold := old_of_coord index hcat₀ hwf (List.mem_append_right _ hr) hc
      have hn := hwf.occs
      rw [rows_snoc, List.map_append] at hn
      exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem hold) (List.mem_map_of_mem hr)
  have h0 : ∀ p ∈ ([] : List (Placement × RoleCoord (ζ := W₀.ζ))),
      ∃ r ∈ q.placed index, r.occ = p.1 := fun _ hp => by cases hp
  have hreflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁,
      W₀.indDecor (η.map (Env.Prefix.refl (E := W₀.E)).sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map .refl :=
    fun η d₁ hd => ⟨d₁, hd, (indBlockDecor_map_refl d₁).symm⟩
  refine armGoal_of index hh hnew hR₀ (hdisp _ _ ⟨rfl, HEq.rfl, .refl, HEq.rfl, hB⟩) hE₀ ?_ ?_ ?_
  · refine catOK_step index hcat₀ hB ?_ ?_ (fun η d₁ hd => hreflect η d₁ hd)
    · intro o
      simp only [List.not_mem_nil, false_and, exists_false, hflag, Bool.false_eq_true]
    · intro sig η
      exact .inl ⟨η, rfl⟩
  · refine ledger_step index hh hL₀ hnew hB ?_ ?_
    · intro a ha
      simp [RecordView.newAxioms, hflag] at ha
    · intro nl η
      exact .inl ⟨η, rfl⟩
  · refine cutSem_step index hwf hE₀ hE₀ hcat₀ hB hS₀ ?_ (fun η d₁ hd => hreflect η d₁ hd)
      ?_ ?_ hS₀.quotOne ?_ ?_ hS₀.propProj
    · intro r hr hs
      rw [hsafe r hr] at hs; cases hs
    · intro p hp; cases hp
    · intro p hp; cases hp
    · intro ηQ c occ ηEq hs hco
      obtain ⟨hs₀, -⟩ := chk_support_uncoord index hB h0 hwf hnone hs
      exact hS₀.quotEq ηQ c occ ηEq hs₀ hco
    · intro c
      refine reserved_lift (tableExt_step index hB (CellsLe.refl c)) ?_ (hS₀.reserved c)
      intro sp _ occ hs
      exact chk_support_uncoord index hB h0 hwf hnone hs

end Leap.SessionTheory
