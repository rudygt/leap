module

public import ModuleTheory.Chain
public import ModuleTheory.HomeCoupling

/-!
# The arms of the module theorem

An item at home takes its own step: its home is the cut it is pushed on, the morphism from the
home's predecessor is the identity, and the receiver step is the home step itself
(`ext_self`). So `home_extend` reduces the arm of an item at home to its step, its world and the
coupling at the new cut, through `inv_extend_core`.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- A step is its own transport along the identity. -/
theorem ext_self {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hb : BindingsExtendT W₀ W₁ ext added)
    (reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext) :
    ExtAt (WMor.id W₀) ext added W₁ ext (WMor.id W₁) := by
  refine ⟨fun _ => rfl, ?_, ?_, reflect⟩
  · have hl : (added.map fun (o, rc) => (_root_.id o, roleCoordMapHead (WMor.id W₁).ρ rc)) = added := by
      simp [WMor.id]
    rw [hl]
    exact hb
  · intro sig η
    by_cases old : ∃ η₀ : Head W₀.ζ sig, η = η₀.map ext.sigs
    · exact .inl old
    · exact .inr ⟨η, rfl, fun η₀ h => old ⟨η₀, h⟩⟩

variable {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}

/-- An item at home extends the invariant by its own step, given its world and the coupling at the
new cut. -/
theorem home_extend (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {x : ModuleItem Nat} (ht₀ : D.inDom (O.home₀ (O.orgRec x)))
    (atHome : O.homeItem (O.orgRec x) = x)
    (fresh : ¬ D.inDom ((O.home₀ (O.orgRec x)).push x))
    {W₁ : TWorld} {ext : (D.world _ ht₀).E.as ⟶ W₁.E.as} {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hb : BindingsExtendT (D.world _ ht₀) W₁ ext added)
    (reflect : ∀ {ι} (η : Head (D.world _ ht₀).ζ (.inductive ι)) d₁,
      W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, (D.world _ ht₀).indDecor η = some d₀ ∧ d₁ = d₀.map ext)
    (wf₁ : EnvWF W₁.E)
    (itemStep : ItemStep fullInd C O (D.extend ((O.home₀ (O.orgRec x)).push x) W₁
      (TDiagramM.closes_push ht₀)) (O.home₀ (O.orgRec x)) x (D.world _ ht₀) W₁)
    (orgInj₁ : OrgInj id O ((O.home₀ (O.orgRec x)).push x))
    (coupled : CatOKM ((O.home₀ (O.orgRec x)).push x) W₁ ∧
      CutSemM id C ((O.home₀ (O.orgRec x)).push x) W₁ ∧
      LedgerM C (D.extend ((O.home₀ (O.orgRec x)).push x) W₁ (TDiagramM.closes_push ht₀))
        ((O.home₀ (O.orgRec x)).push x) (TDiagramM.extend_self _ _ _ _))
    (former₁ : ∀ {ι} (_η : Head W₁.ζ (.inductive ι)), 0 < ι.nsorts) :
    Inv fullInd C O Base (D.extend ((O.home₀ (O.orgRec x)).push x) W₁ (TDiagramM.closes_push ht₀)) := by
  have homeNew : HomeAt (D.extend ((O.home₀ (O.orgRec x)).push x) W₁ (TDiagramM.closes_push ht₀)) O
      (O.home₀ (O.orgRec x)) x (TDiagramM.extend_self _ _ _ _) := by
    have e₁ : O.home₁ (O.orgRec x) = (O.home₀ (O.orgRec x)).push x := by
      unfold Origins.home₁; rw [atHome]
    unfold HomeAt
    dsimp only
    rw [e₁]
    refine ⟨TDiagramM.closed _ (TDiagramM.extend_self _ _ _ _), TDiagramM.extend_self _ _ _ _, _root_.id, ?_⟩
    rw [extend_world_old ht₀, extend_world_new fresh]
    exact ⟨WMor.id _, ext, added, fun o h => ⟨h, rfl⟩, hb, ext, WMor.id W₁, ext_self hb reflect⟩
  refine inv_extend_core inv baseMono ht₀ fresh wf₁ itemStep orgInj₁ coupled former₁ ?_ homeNew
  intro ext' ι η d₁ hd₁
  obtain rfl : ext' = ext := envPrefix_eq _ _
  exact reflect η d₁ hd₁

/-- The new placement of a submission has no coordinate in the predecessor's world. -/
theorem home_occ_free {h : ModuleCut Nat} {x : ModuleItem Nat} {W : TWorld} (cat : CatOKM h W)
    (rows : CutRowsWF id C (h.push x)) {r : PlacedRow Nat} (hr : r ∈ x.rows id) : W.coord r.occ = none := by
  cases hc : W.coord r.occ with
  | none => rfl
  | some rc =>
    exfalso
    have old := old_row cat rows (List.mem_append_right _ hr) hc
    have hn := rows.1
    simp only [ModuleCut.rows, List.map_append] at hn
    exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem old) (List.mem_map_of_mem hr)

/-- Decorations of old heads reflect along a constant snoc. -/
theorem snoc_reflect (W₀ : TWorld) {kind : ConstKind} {nl : Nat} (entry : Entry W₀.ζ (.const kind nl))
    (occ : Placement) :
    ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁,
      (W₀.snoc entry occ (.const kind nl .here) rfl).indDecor
        (η.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl).sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map (Env.Prefix.step .refl) := by
  intro ι η d₁ hd
  change (W₀.snoc entry occ (.const kind nl .here) rfl).indDecor (.there η) = some d₁ at hd
  rw [TWorld.snoc_indDecor_there W₀ entry occ (.const kind nl .here) rfl η] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨d₀, hd₀, rfl⟩

/-- The arm of a safe submission at home whose one row adds one constant head. -/
theorem home_snoc_const (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (rows : CutRowsWF id C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    {kind : ConstKind} {nl : Nat} (entry : Entry (D.world h hh).ζ (.const kind nl))
    (entryWF : EntryWF (D.world h hh).E entry) {r : RowView Nat} {nm : Lean.Name}
    (hplaced : q.placed id = [⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩])
    (hsafe : q.submittedSafe = true) (notQuot : ∀ tag, r.kind ≠ .quotient tag) :
    let W₀ := D.world h hh
    let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
    let W₁ := W₀.snoc entry occ (.const kind nl .here) rfl
    let ext : W₀.E.as ⟶ W₁.E.as := Env.Prefix.step .refl
    BindingsExtendT W₀ W₁ ext ([(occ, RoleCoord.const kind nl .here)]) →
    StepM fullInd C h q W₀ W₁ →
    (∀ wf₁ : EnvWF W₁.E,
      RowReadsAt id C (h.push (.submitted q)) W₁ wf₁ ⟨nm, occ, r, q.after, q.submittedSafe⟩) →
    (∀ a ∈ axiomsOf h (axiomSite (.submitted q)) ((ModuleItem.submitted q).rows id),
      ∃ (η : Head W₁.ζ (.const .axiom a.row.params.length)) (nd : a.row.params.Nodup)
        (A : Expr W₀.ζ a.row.params.length 0),
        let c := capAt id C h a.occ a.site
        W₁.coord a.occ = some (.const .axiom a.row.params.length η) ∧
        ExprDenotes id W₀.E .all (TWorld.pubAt W₀ c)
          c.cells.node c.cells.level a.row.params nd .nil (fun _ => none) a.row.ty A ∧
        (W₁.E.get η).constType = A.map ext.sigs) →
    (∀ (nl' : Nat) (η : Head W₁.ζ (.const .axiom nl')),
      (∃ η₀ : Head W₀.ζ (.const .axiom nl'), η = η₀.map ext.sigs) ∨
      ∃ a ∈ axiomsOf h (axiomSite (.submitted q)) ((ModuleItem.submitted q).rows id),
        a.row.params.length = nl' ∧ W₁.coord a.occ = some (.const .axiom nl' η)) →
    HomeReservedAt C h (.submitted q) W₀ W₁ →
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  subst home₀
  intro W₀ occ W₁ ext hB step hrow hax hbx hres
  obtain ⟨⟨-, wf₀, cat₀, ledger₀⟩, sem₀⟩ := inv.«ok» _ hh
  have itemRows : (ModuleItem.submitted q).rows id = q.placed id := rfl
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext :=
    fun η d₁ hd => snoc_reflect W₀ entry occ η d₁ hd
  have wf₁ : EnvWF W₁.E := EnvWF.snoc wf₀ entryWF
  have noQuot : ModuleItem.quotCaptures C (.submitted q) = [] := by
    simp only [ModuleItem.quotCaptures, itemRows, hplaced, List.filterMap_cons, List.filterMap_nil]
  have coupled := coupling_home hh fresh hB reflect wf₀ cat₀ sem₀ ledger₀ rows cells
    (fun o => by
      rw [itemRows, hplaced]
      simp only [List.mem_singleton, exists_eq_left, List.filter_cons, hsafe, ↓reduceIte,
        List.filter_nil, List.map_cons, List.map_nil]
      exact eq_comm)
    (fun sig η => by
      cases η with
      | here => exact .inr ⟨occ, by simp [W₁, TWorld.snoc]⟩
      | there η₀ => exact .inl ⟨η₀, rfl⟩)
    (fun wf r' hr' _ => by
      rw [itemRows, hplaced, List.mem_singleton] at hr'
      subst hr'
      exact hrow wf)
    (fun p hp ι η s c hc => by
      rw [List.mem_singleton] at hp; subst hp; cases hc)
    (by rw [noQuot]; intro c hc; cases hc)
    (fun p hp k ηQ hk => by
      rw [List.mem_singleton] at hp; subst hp
      cases k <;> cases hk)
    hres
    (fun η d _ hne => by
      cases η with
      | there η₀ => exact absurd rfl (hne η₀))
    hax hbx
  have former₁ : ∀ {ι} (_η : Head W₁.ζ (.inductive ι)), 0 < ι.nsorts := by
    intro ι η
    cases η with
    | there η₀ => exact inv.former _ hh η₀
  exact ⟨W₁, home_extend inv baseMono hh atHome fresh hB reflect wf₁ step orgInj₁ coupled former₁⟩

theorem CutWF.submittedParts {h : ModuleCut Nat} {q : RecordView Nat}
    (wf : CutWF C (h.push (.submitted q))) :
    CutRowsWF id C (h.push (.submitted q)) ∧ CellsLe q.before q.after ∧ ModuleRecordShape id q ∧
      QuotRowsSafe (q.placed id) ∧ QuotCapturesMatch C (q.placed id) := by
  cases wf with
  | submitted _ rows _ _ cellsLe _ shape qmatch quotSafe _ => exact ⟨rows, cellsLe, shape, quotSafe, qmatch⟩

/-- The home arm of a safe axiom (T16 at captures). -/
theorem home_axiom (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    {sig : SignatureView Nat} (hsafe : q.submittedSafe = true) (hsub : q.submitted = .axiomRow sig false)
    (ev : ConstEvidenceAt C h ⟨q.epoch, q.eventIdx, 0⟩ (.submittedSignature 0) (.submittedValue 0) sig
      none false)
    (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  obtain ⟨rows, cellsLe, shape, -, -⟩ := wf.submittedParts
  have hs : SingleRowShape id q sig (· = .axiomRow) := by
    simp only [ModuleRecordShape, RecordShape, hsafe, hsub] at shape; exact shape
  obtain ⟨r, nm, -, hrn, hrp, hrt, -, hrk, -, hplaced⟩ := single_row id cellsLe hs
  obtain ⟨⟨-, wf₀, cat₀, -⟩, sem₀⟩ := inv.«ok» h hh
  obtain ⟨nd, A, u, read, proj, -, -⟩ := ev.2.2 (D.world h hh) wf₀ cat₀ sem₀
  have hA := typedRead_typing_nil id read
  obtain ⟨tree, refs⟩ := caps.installed hsafe .signature (.submittedSignature 0) sig.ty
    (by simp [submittedField, hsub])
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk
  subst hrp hrt hrk
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let entry : Entry W₀.ζ (.const .axiom rps.length) := .axiom A
  let W₁ := W₀.snoc entry occ (.const .axiom rps.length .here) rfl
  let ext : W₀.E.as ⟶ W₁.E.as := Env.Prefix.step .refl
  let row : RowView Nat := ⟨⟨rn, rps, rty⟩, .axiomRow, ru, rp, rid⟩
  have hr : (⟨nm, occ, row, q.after, q.submittedSafe⟩ : PlacedRow Nat) ∈ (ModuleItem.submitted q).rows id := by
    change _ ∈ q.placed id
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hB : BindingsExtendT W₀ W₁ ext ([(occ, RoleCoord.const .axiom rps.length .here)]) :=
    snoc_extends W₀ entry occ (.const .axiom rps.length .here) rfl (home_occ_free cat₀ rows hr)
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext :=
    fun η d₁ hd => snoc_reflect W₀ entry occ η d₁ hd
  have step : StepM fullInd C h q W₀ W₁ := by
    simp only [StepM, StepRecordAt, hsafe, hsub]
    exact ⟨nd, A, u, entry, read, hA, fun h => absurd h (by decide), ⟨rfl, HEq.rfl⟩, rfl, HEq.rfl, ext, hB⟩
  have hco : W₁.coord occ = some (.const .axiom rps.length .here) := by simp [W₁, TWorld.snoc]
  refine home_snoc_const inv baseMono hh home₀ atHome fresh orgInj₁ rows cells entry
    (EntryWF.axiom ⟨u, hA⟩) hplaced hsafe (fun tag h => by cases h) hB step ?_ ?_ ?_
    (caps.reserved _ _ _ hB step)
  · intro wf₁
    obtain ⟨hd, hp⟩ := installed_reads hB reflect
      (source := capAt id C h occ (.submittedSignature 0))
      (target := capAt id C (h.push (.submitted q)) occ (.installed .signature)) tree refs read proj
    unfold RowReadsAt
    dsimp only
    exact rowReads_new_axiom id (d := row) rfl hco hd hp
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl) hA)
  · intro a ha
    obtain ⟨r', hr', -, -, rfl⟩ := mem_axiomsOf.mp ha
    change r' ∈ q.placed id at hr'
    rw [hplaced, List.mem_singleton] at hr'
    subst hr'
    exact ⟨.here, nd, A, hco, read.1, rfl⟩
  · intro nl' η
    cases η with
    | here =>
      exact .inr ⟨⟨occ, h, row, .submittedSignature 0⟩, mem_axiomsOf.mpr ⟨_, hr, hsafe, rfl, rfl⟩,
        rfl, hco⟩
    | there η₀ => exact .inl ⟨η₀, rfl⟩

/-- The home arm of a safe definition (T16 at captures). -/
theorem home_def (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    {dsub : SubmittedDef Nat} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .definition dsub .safe)
    (ev : ConstEvidenceAt C h ⟨q.epoch, q.eventIdx, 0⟩ (.submittedSignature 0) (.submittedValue 0)
      dsub.sig (some dsub.value) false)
    (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  obtain ⟨rows, cellsLe, shape, -, -⟩ := wf.submittedParts
  have hs : SingleRowShape id q dsub.sig (fun k => ∃ hints, k = .definition dsub.value hints) := by
    simp only [ModuleRecordShape, RecordShape, hsafe, hsub] at shape; exact shape
  obtain ⟨r, nm, -, hrn, hrp, hrt, -, ⟨hints, hrk⟩, -, hplaced⟩ := single_row id cellsLe hs
  obtain ⟨⟨-, wf₀, cat₀, -⟩, sem₀⟩ := inv.«ok» h hh
  obtain ⟨nd, A, u, read, proj, -, body⟩ := ev.2.2 (D.world h hh) wf₀ cat₀ sem₀
  obtain ⟨t, readV, projV⟩ := body dsub.value rfl
  have hA := typedRead_typing_nil id read
  have ht := typedRead_typing_nil id readV
  obtain ⟨tree, refs⟩ := caps.installed hsafe .signature (.submittedSignature 0) dsub.sig.ty
    (by simp [submittedField, hsub])
  obtain ⟨treeV, refsV⟩ := caps.installed hsafe .value (.submittedValue 0) dsub.value
    (by simp [submittedField, hsub])
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨⟨sn, sps, sty⟩, sval, shints⟩ := dsub
  simp only at hrn hrp hrt hrk
  subst hrp hrt hrk
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let entry : Entry W₀.ζ (.const .def rps.length) := .def A t
  let W₁ := W₀.snoc entry occ (.const .def rps.length .here) rfl
  let ext : W₀.E.as ⟶ W₁.E.as := Env.Prefix.step .refl
  let row : RowView Nat := ⟨⟨rn, rps, rty⟩, .definition sval hints, ru, rp, rid⟩
  have hr : (⟨nm, occ, row, q.after, q.submittedSafe⟩ : PlacedRow Nat) ∈ (ModuleItem.submitted q).rows id := by
    change _ ∈ q.placed id
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hB : BindingsExtendT W₀ W₁ ext ([(occ, RoleCoord.const .def rps.length .here)]) :=
    snoc_extends W₀ entry occ (.const .def rps.length .here) rfl (home_occ_free cat₀ rows hr)
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext :=
    fun η d₁ hd => snoc_reflect W₀ entry occ η d₁ hd
  have step : StepM fullInd C h q W₀ W₁ := by
    simp only [StepM, StepRecordAt, hsafe, hsub]
    exact ⟨nd, A, u, entry, read, hA, fun h => absurd h (by decide), ⟨sval, t, rfl, readV, ht, HEq.rfl⟩,
      rfl, HEq.rfl, ext, hB⟩
  have hco : W₁.coord occ = some (.const .def rps.length .here) := by simp [W₁, TWorld.snoc]
  refine home_snoc_const inv baseMono hh home₀ atHome fresh orgInj₁ rows cells entry
    (EntryWF.def ⟨u, hA⟩ ht) hplaced hsafe (fun tag h => by cases h) hB step ?_ ?_ ?_
    (caps.reserved _ _ _ hB step)
  · intro wf₁
    obtain ⟨hd, hp⟩ := installed_reads hB reflect
      (source := capAt id C h occ (.submittedSignature 0))
      (target := capAt id C (h.push (.submitted q)) occ (.installed .signature)) tree refs read proj
    obtain ⟨hvd, hvp⟩ := installed_reads hB reflect
      (source := capAt id C h occ (.submittedValue 0))
      (target := capAt id C (h.push (.submitted q)) occ (.installed .value)) treeV refsV readV projV
    unfold RowReadsAt
    dsimp only
    exact rowReads_new_def id (d := row) rfl hco hd hp
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl) hA) hvd hvp
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl) ht)
  · intro a ha
    obtain ⟨r', hr', -, hk, -⟩ := mem_axiomsOf.mp ha
    change r' ∈ q.placed id at hr'
    rw [hplaced, List.mem_singleton] at hr'
    subst hr'
    cases hk
  · intro nl' η
    cases η with
    | there η₀ => exact .inl ⟨η₀, rfl⟩

/-- The home arm of a safe opaque or theorem record (T16 at captures). -/
theorem home_opaque (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    {sig : SignatureView Nat} {v : Nat} {isThm : Bool} (hsafe : q.submittedSafe = true)
    (hshape : SingleRowShape id q sig (· = .opaqueRow))
    (hdisp : ∀ W₀ W₁, StepConstAt C h ⟨q.epoch, q.eventIdx, 0⟩ (.submittedSignature 0)
      (.submittedValue 0) sig (some v) isThm .opaque W₀ W₁ → StepM fullInd C h q W₀ W₁)
    (sigField : submittedField q .signature = some (.submittedSignature 0, sig.ty))
    (ev : ConstEvidenceAt C h ⟨q.epoch, q.eventIdx, 0⟩ (.submittedSignature 0) (.submittedValue 0)
      sig (some v) isThm)
    (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  obtain ⟨rows, cellsLe, -, -, -⟩ := wf.submittedParts
  obtain ⟨r, nm, -, hrn, hrp, hrt, -, hrk, -, hplaced⟩ := single_row id cellsLe hshape
  obtain ⟨⟨-, wf₀, cat₀, -⟩, sem₀⟩ := inv.«ok» h hh
  obtain ⟨nd, A, u, read, proj, thm, body⟩ := ev.2.2 (D.world h hh) wf₀ cat₀ sem₀
  obtain ⟨t, readV, -⟩ := body v rfl
  have hA := typedRead_typing_nil id read
  have ht := typedRead_typing_nil id readV
  obtain ⟨tree, refs⟩ := caps.installed hsafe .signature (.submittedSignature 0) sig.ty sigField
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk
  subst hrp hrt hrk
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let entry : Entry W₀.ζ (.const .opaque rps.length) := .opaque A
  let W₁ := W₀.snoc entry occ (.const .opaque rps.length .here) rfl
  let ext : W₀.E.as ⟶ W₁.E.as := Env.Prefix.step .refl
  let row : RowView Nat := ⟨⟨rn, rps, rty⟩, .opaqueRow, ru, rp, rid⟩
  have hr : (⟨nm, occ, row, q.after, q.submittedSafe⟩ : PlacedRow Nat) ∈ (ModuleItem.submitted q).rows id := by
    change _ ∈ q.placed id
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hB : BindingsExtendT W₀ W₁ ext ([(occ, RoleCoord.const .opaque rps.length .here)]) :=
    snoc_extends W₀ entry occ (.const .opaque rps.length .here) rfl (home_occ_free cat₀ rows hr)
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext :=
    fun η d₁ hd => snoc_reflect W₀ entry occ η d₁ hd
  have step : StepM fullInd C h q W₀ W₁ :=
    hdisp _ _ ⟨nd, A, u, entry, read, hA, thm, ⟨HEq.rfl, fun v' hv => by cases hv; exact ⟨t, readV, ht⟩⟩,
      rfl, HEq.rfl, ext, hB⟩
  have hco : W₁.coord occ = some (.const .opaque rps.length .here) := by simp [W₁, TWorld.snoc]
  refine home_snoc_const inv baseMono hh home₀ atHome fresh orgInj₁ rows cells entry
    (EntryWF.opaque ht ⟨u, hA⟩) hplaced hsafe (fun tag h => by cases h) hB step ?_ ?_ ?_
    (caps.reserved _ _ _ hB step)
  · intro wf₁
    obtain ⟨hd, hp⟩ := installed_reads hB reflect
      (source := capAt id C h occ (.submittedSignature 0))
      (target := capAt id C (h.push (.submitted q)) occ (.installed .signature)) tree refs read proj
    unfold RowReadsAt
    dsimp only
    exact rowReads_new_opaque id (d := row) rfl hco hd hp
      (Defeq.map (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl) hA)
  · intro a ha
    obtain ⟨r', hr', -, hk, -⟩ := mem_axiomsOf.mp ha
    change r' ∈ q.placed id at hr'
    rw [hplaced, List.mem_singleton] at hr'
    subst hr'
    cases hk
  · intro nl' η
    cases η with
    | there η₀ => exact .inl ⟨η₀, rfl⟩

theorem placed_safe {q : RecordView Nat} {r : PlacedRow Nat} (hr : r ∈ q.placed id) :
    r.safeRecord = q.submittedSafe := by
  simp only [RecordView.placed, List.mem_filterMap, Option.map_eq_some_iff] at hr
  obtain ⟨_, _, _, _, rfl⟩ := hr
  rfl

/-- The home arm of a flagged record (T17 at captures): the world is unchanged. -/
theorem home_flagged (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    (hflag : q.submittedSafe = false)
    (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  subst home₀
  obtain ⟨rows, -, shape, quotSafe, -⟩ := wf.submittedParts
  obtain ⟨⟨-, wf₀, cat₀, ledger₀⟩, sem₀⟩ := inv.«ok» _ hh
  let W₀ := D.world _ hh
  have hB := bindingsExtend_refl W₀
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁,
      W₀.indDecor (η.map (Env.Prefix.refl (E := W₀.E)).sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map .refl :=
    fun η d₁ hd => ⟨d₁, hd, (indBlockDecor_map_refl d₁).symm⟩
  have step : StepM fullInd C (O.home₀ (O.orgRec (.submitted q))) q W₀ W₀ := by
    have notMutual : ∀ ds, q.submitted ≠ .mutualDefs ds .safe := fun ds hm => by
      simp only [ModuleRecordShape, RecordShape, hflag, hm] at shape
    unfold StepM StepRecordAt
    rw [hflag]
    cases hq : q.submitted <;> first
      | exact ⟨rfl, HEq.rfl, .refl, HEq.rfl, hB⟩
      | (rename_i ds safety
         cases safety <;> first
           | exact absurd hq (notMutual ds)
           | exact ⟨rfl, HEq.rfl, .refl, HEq.rfl, hB⟩)
  have unsafeRows : ∀ r ∈ (ModuleItem.submitted q).rows id, r.safeRecord = false :=
    fun r hr => (placed_safe hr).trans hflag
  have noQuot : ModuleItem.quotCaptures C (.submitted q) = [] := by
    unfold ModuleItem.quotCaptures
    refine List.filterMap_eq_nil_iff.mpr fun r hr => ?_
    split
    · rename_i tag hk
      have := (quotSafe r hr tag hk).symm.trans (unsafeRows r hr)
      cases this
    · rfl
  have coupled := coupling_home hh fresh hB reflect wf₀ cat₀ sem₀ ledger₀ rows cells
    (fun o => by
      constructor
      · rintro ⟨p, hp, -⟩; cases hp
      · intro ho
        obtain ⟨r, hr, -⟩ := List.mem_map.mp ho
        have := (List.mem_filter.mp hr)
        rw [unsafeRows r this.1] at this
        cases this.2)
    (fun sig η => .inl ⟨η, rfl⟩)
    (fun _ r hr hs => by rw [unsafeRows r hr] at hs; cases hs)
    (fun p hp => by cases hp)
    (by rw [noQuot]; intro c hc; cases hc)
    (fun p hp => by cases hp)
    (caps.reserved _ _ _ hB step)
    (fun η d _ hne => absurd rfl (hne η))
    (fun a ha => by
      obtain ⟨r, hr, hs, -⟩ := mem_axiomsOf.mp ha
      rw [unsafeRows r hr] at hs; cases hs)
    (fun nl η => .inl ⟨η, rfl⟩)
  exact ⟨W₀, home_extend inv baseMono hh atHome fresh hB reflect wf₀ step orgInj₁ coupled
    (fun η => inv.former _ hh η)⟩

end Leap.ModuleTheory
