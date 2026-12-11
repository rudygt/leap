module

public import ModuleTheory.Coupling
public import ModuleTheory.Catalogue
public import ModuleTheory.PlacedCells

/-!
# Cuts with the same row faces

Image theory B1a (`cut_ext`): the module catalogue, coupling, quotient uniqueness and origin
injectivity read a cut only through the faces of its rows (placement, row view, safety flag) and
the captures at those placements. Two cuts with the same row faces satisfy them alike; their item
structure and their rows' stored cells are not read.
-/

@[expose] public section

namespace Leap.ImageTheory

open Metalean Leap.SessionTheory Leap.ModuleTheory

variable {H : Type} (index : H → Nat) (C : CaptureData H)

/-- Two cuts have the same row faces: placements, row views and safety flags. The rows' cells are
not compared; in two well-formed cuts over one capture data the rows at a placement agree on what
they read, each agreeing there with the placement's signature capture (`CutWF.cells_agree`). -/
def RowsAgree (h h' : ModuleCut H) : Prop :=
  ∀ o row s, (∃ r ∈ h.rows index, r.occ = o ∧ r.row = row ∧ r.safeRecord = s) ↔
    (∃ r ∈ h'.rows index, r.occ = o ∧ r.row = row ∧ r.safeRecord = s)

theorem RowsAgree.of_mem {h h' : ModuleCut H} (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index) :
    RowsAgree index h h' := by
  intro o row s
  simp only [hr]

theorem RowsAgree.symm {h h' : ModuleCut H} (hr : RowsAgree index h h') : RowsAgree index h' h :=
  fun o row s => (hr o row s).symm

/-- The row of `h'` with a given face has a row of `h` with the same face. -/
theorem RowsAgree.face {h h' : ModuleCut H} (hr : RowsAgree index h h') {r' : PlacedRow H}
    (hm : r' ∈ h'.rows index) :
    ∃ r ∈ h.rows index, r.occ = r'.occ ∧ r.row = r'.row ∧ r.safeRecord = r'.safeRecord :=
  (hr r'.occ r'.row r'.safeRecord).mpr ⟨r', hm, rfl, rfl, rfl⟩

theorem RowsAgree.occ {h h' : ModuleCut H} (hr : RowsAgree index h h') (p : Placement) :
    p ∈ (h.rows index).map (·.occ) ↔ p ∈ (h'.rows index).map (·.occ) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨r, hm, rfl⟩
    obtain ⟨r', hm', ho, -, -⟩ := hr.symm.face index hm
    exact ⟨r', hm', ho⟩
  · rintro ⟨r', hm', rfl⟩
    obtain ⟨r, hm, ho, -, -⟩ := hr.face index hm'
    exact ⟨r, hm, ho⟩

/-- Rows at one placement and with one row view, of two well-formed cuts over one capture data,
agree on what the row reads: each agrees there with the placement's signature capture. -/
theorem _root_.Leap.ModuleTheory.CutWF.cells_agree {C : CaptureData Nat}
    {h h' : ModuleCut Nat} (wf : CutWF C h) (wf' : CutWF C h') {r r' : PlacedRow Nat}
    (hr : r ∈ h.rows id) (hr' : r' ∈ h'.rows id) (hocc : r.occ = r'.occ) (hrow : r.row = r'.row) :
    CellsAgreeBelow r.cells r'.cells (RowView.termRoots r.row) (RowView.levelRoots r.row) := by
  obtain ⟨aN, aL, aR⟩ := wf.cellsAgree r hr .signature trivial
  obtain ⟨bN, bL, bR⟩ := wf'.cellsAgree r' hr' .signature trivial
  rw [← hocc, ← hrow] at bN bL bR
  set c := (C.capture r.occ (.installed .signature)).cells
  -- paths through `r.cells` are paths through the capture, hence through `r'.cells`
  have pathN : ∀ root ∈ RowView.termRoots r.row, ∀ i, Below r.cells.node NodeView.children root i →
      Below r'.cells.node NodeView.children root i :=
    fun root h i hi => Below.transfer (bN root h) (Below.transfer_fwd (aN root h) hi)
  refine ⟨fun root h i hi => ?_, fun root h i cell hi hc u hu v hv => ?_, fun root h v hv => ?_⟩
  · rw [← bN root h i (pathN root h i hi), aN root h i hi]
  · have hi' := pathN root h i hi
    have hc' : r'.cells.node i = some cell := by
      rw [← bN root h i hi', aN root h i hi]; exact hc
    have hvc := Below.transfer_fwd (aL root h i cell hi hc u hu) hv
    have hv' := Below.transfer (bL root h i cell hi' hc' u hu) hvc
    rw [← bL root h i cell hi' hc' u hu v hv', aL root h i cell hi hc u hu v hv]
  · have hv' := Below.transfer (bR root h) (Below.transfer_fwd (aR root h) hv)
    rw [← bR root h v hv', aR root h v hv]

theorem capAt_ext {h h' : ModuleCut H} (hr : RowsAgree index h h')
    (o : Placement) (site : ReadSite H) : capAt index C h o site = capAt index C h' o site := by
  have hocc : ∀ p, ((h.rows index).map (·.occ)).contains p = ((h'.rows index).map (·.occ)).contains p := by
    intro p
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem]
    exact hr.occ index p
  unfold capAt
  congr 1
  funext p
  simp only [inScopeAt, hocc p]

theorem quotCaptures_mem {h h' : ModuleCut H} (hr : RowsAgree index h h')
    (c : QuotCapture) : c ∈ h.quotCaptures index C ↔ c ∈ h'.quotCaptures index C := by
  have key : ∀ {h h' : ModuleCut H}, RowsAgree index h h' →
      c ∈ h.quotCaptures index C → c ∈ h'.quotCaptures index C := by
    intro h h' hr hc
    simp only [ModuleCut.quotCaptures, List.mem_filterMap] at hc ⊢
    obtain ⟨r, hm, hc⟩ := hc
    obtain ⟨r', hm', ho, hrow, -⟩ := hr.symm.face index hm
    exact ⟨r', hm', by rw [ho, hrow]; exact hc⟩
  exact ⟨key hr, key hr.symm⟩

theorem quotGroups_ext {l l' : List QuotCapture} (hm : ∀ c, c ∈ l ↔ c ∈ l') (W : TWorld) :
    QuotGroups l W ↔ QuotGroups l' W := by
  simp only [QuotGroups, hm]

theorem quotUnique_ext {l l' : List QuotCapture} (hm : ∀ c, c ∈ l ↔ c ∈ l') :
    QuotUnique l ↔ QuotUnique l' := by
  simp only [QuotUnique, hm]

theorem quotKind_ext {l l' : List QuotCapture} (hm : ∀ c, c ∈ l ↔ c ∈ l') (W : TWorld) :
    ModuleTheory.quotKind l W ↔ ModuleTheory.quotKind l' W := by
  simp only [ModuleTheory.quotKind, hm]

/-- A row reads in a cut through its placement and row view only. -/
theorem rowReadsAt_face {h h' : ModuleCut H} (hr : RowsAgree index h h') (W : TWorld)
    (wf : EnvWF W.E) {r r' : PlacedRow H} (ho : r.occ = r'.occ) (hrow : r.row = r'.row) :
    RowReadsAt index C h W wf r ↔ RowReadsAt index C h' W wf r' := by
  have hcap := funext fun o => funext fun site => capAt_ext index C hr o site
  unfold RowReadsAt
  rw [hcap, ho, hrow]

/-- A read site other than an installed field. -/
def NotInstalled : ReadSite H → Prop
  | .installed _ => False
  | _ => True

/-- B1a, forward: a cut with the same row faces is coupled in `W` when every read site it demands
beyond its installed fields is demanded by the source cut too, or is reserved directly. -/
theorem cutSemM_transfer {h h' : ModuleCut H} (hr : RowsAgree index h h') {W : TWorld}
    (hcov : ∀ o site, NotInstalled site → C.entryDemand h' o site →
      C.entryDemand h o site ∨ Reserved W (TWorld.chkAt W (capAt index C h' o site)))
    (S : CutSemM index C h W) : CutSemM index C h' W := by
  have hq := quotCaptures_mem index C hr
  refine ⟨fun wf r' hm hs => ?_, fun r' ι η s c hm hc => ?_,
    (quotGroups_ext hq W).mp S.quotGroups, (quotKind_ext hq W).mp S.quotKind,
    fun o site hdem => ?_, S.propProj⟩
  · obtain ⟨r, hmr, ho, hrow, hsafe⟩ := hr.face index hm
    exact (rowReadsAt_face index C hr W wf ho hrow).mp (S.rows wf r hmr (hsafe.trans hs))
  · obtain ⟨r, hmr, ho, hrow, -⟩ := hr.face index hm
    rw [← hrow]
    exact S.ctorKind r η s c hmr (ho ▸ hc)
  · by_cases hi : ∃ f, site = .installed f
    · obtain ⟨f, rfl⟩ := hi
      obtain ⟨r', hm', ho, hs⟩ := hdem
      obtain ⟨r, hmr, ho', hrow, -⟩ := hr.face index hm'
      exact capAt_ext index C hr o _ ▸ S.reserved o _ ⟨r, hmr, ho'.trans ho, hrow ▸ hs⟩
    · have hn : NotInstalled site := by
        cases site <;> simp_all [NotInstalled]
      have hdem' : C.entryDemand h' o site := by
        cases site <;> simp_all [Demanded]
      rcases hcov o site hn hdem' with hsrc | hres
      · have hsrc' : Demanded index C h o site := by
          cases site <;> simp_all [Demanded]
        exact capAt_ext index C hr o site ▸ S.reserved o site hsrc'
      · exact hres

/-- B1a, symmetric: cuts with the same row faces whose read sites beyond installed fields are
demanded alike are coupled alike. -/
theorem cutSemM_ext {h h' : ModuleCut H} (hr : RowsAgree index h h')
    (hd : ∀ o site, NotInstalled site → (C.entryDemand h o site ↔ C.entryDemand h' o site))
    (W : TWorld) : CutSemM index C h W ↔ CutSemM index C h' W :=
  ⟨cutSemM_transfer index C hr fun o site hn hdem => .inl ((hd o site hn).mpr hdem),
    cutSemM_transfer index C hr.symm fun o site hn hdem => .inl ((hd o site hn).mp hdem)⟩

/-- B1a for quotient uniqueness. -/
theorem quotUniqueAt_ext {h h' : ModuleCut H} (hr : RowsAgree index h h') :
    QuotUniqueAt index C h ↔ QuotUniqueAt index C h' :=
  quotUnique_ext (quotCaptures_mem index C hr)

/-- B1a for origin injectivity. -/
theorem orgInj_ext (O : Origins H) {h h' : ModuleCut H}
    (hr : RowsAgree index h h') : OrgInj index O h ↔ OrgInj index O h' := by
  have hs : {o | o ∈ (h.rows index).map (·.occ)} = {o | o ∈ (h'.rows index).map (·.occ)} := by
    ext o; exact hr.occ index o
  unfold OrgInj
  rw [hs]

/-- B1a for the module catalogue. -/
theorem catOKM_ext {h h' : ModuleCut Nat} (hr : RowsAgree id h h') (W : TWorld) :
    CatOKM h W ↔ CatOKM h' W := by
  have hs : ∀ o, o ∈ h.safeOccs id ↔ o ∈ h'.safeOccs id := by
    intro o
    simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨r, ⟨hm, hsafe⟩, rfl⟩
      obtain ⟨r', hm', ho, -, hs'⟩ := hr.symm.face id hm
      exact ⟨r', ⟨hm', hs'.trans hsafe⟩, ho⟩
    · rintro ⟨r', ⟨hm', hsafe⟩, rfl⟩
      obtain ⟨r, hm, ho, -, hs'⟩ := hr.face id hm'
      exact ⟨r, ⟨hm, hs'.trans hsafe⟩, ho⟩
  exact ⟨fun ⟨d, r⟩ => ⟨fun o => (d o).trans (hs o), r⟩,
    fun ⟨d, r⟩ => ⟨fun o => (d o).trans (hs o).symm, r⟩⟩

end Leap.ImageTheory
