module

public import ModuleTheory.Replay

/-!
# The coupling along a step at home

An item at home extends its predecessor's world by its own step. The catalogue, the cut semantics
and the ledger of the extended cut follow from the predecessor's and from the facts the item's arm
establishes about its new rows, roles, heads and captures (session T10, T11, T13, T14 at captures).
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

variable {C : CaptureData Nat}

/-- The quotient captures of an item's rows. -/
noncomputable def ModuleItem.quotCaptures (C : CaptureData Nat) (x : ModuleItem Nat) : List QuotCapture :=
  (x.rows id).filterMap fun r =>
    match r.row.kind with
    | .quotient _ => some (C.quotient r.occ)
    | _ => none

theorem quotCaptures_push (h : ModuleCut Nat) (x : ModuleItem Nat) :
    (h.push x).quotCaptures id C = h.quotCaptures id C ++ x.quotCaptures C := by
  simp only [ModuleCut.quotCaptures, ModuleItem.quotCaptures, ModuleCut.rows, List.filterMap_append]
  congr 1
  refine List.filterMap_congr fun r _ => ?_
  cases r.row.kind <;> rfl

/-- A row of the extended cut with a coordinate in the predecessor's world is a row of the
predecessor. -/
theorem old_row {h : ModuleCut Nat} {x : ModuleItem Nat} {W : TWorld} (cat : CatOKM h W)
    (rows : CutRowsWF id C (h.push x)) {r : PlacedRow Nat} (hr : r ∈ (h.push x).rows id)
    {rc : RoleCoord (ζ := W.ζ)} (hc : W.coord r.occ = some rc) : r ∈ h.rows id := by
  have hs := (cat.dom r.occ).mp ⟨rc, hc⟩
  simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter] at hs
  obtain ⟨r', ⟨hr', -⟩, ho⟩ := hs
  have same : r' = r :=
    List.inj_on_of_nodup_map rows.1 (List.mem_append_left _ hr') hr ho
  exact same ▸ hr'

/-- The submitted site and root of each installed field a safe constant or quotient row of a
home submission reads. The row's tree at that field is the submitted one: `RecordShape` makes the
row's type the signature's type and a definition row's value the submitted value. A block's rows
take their installed readings from the block's own evidence. -/
def submittedField (q : RecordView Nat) : RowReadSite Nat → Option (ReadSite Nat × Nat)
  | .signature =>
    match q.submitted with
    | .axiomRow sig _ | .theoremRow sig _ | .opaqueRow sig _ _ | .quotient sig _ =>
      some (.submittedSignature 0, sig.ty)
    | .definition d _ => some (.submittedSignature 0, d.sig.ty)
    | _ => none
  | .value =>
    match q.submitted with
    | .definition d _ => some (.submittedValue 0, d.value)
    | _ => none
  | _ => none

/-- An installed field of a row at home reads as its submission: the installed capture's cells
carry the submitted tree, and every operand and spelling of that tree the submitted capture at the
predecessor resolves, the installed capture at the extended cut resolves to the same occurrence. -/
def InstalledAsSubmitted (C : CaptureData Nat) (h : ModuleCut Nat) (x : ModuleItem Nat) (o : Placement)
    (submitted : ReadSite Nat) (installed : RowReadSite Nat) (root : Nat) : Prop :=
  TreePlaced (C.capture o submitted).cells (C.capture o (.installed installed)).cells Reloc.id root ∧
  TreeRefsPlaced _root_.id Reloc.id (capAt id C h o submitted)
    (capAt id C (h.push x) o (.installed installed)) root

/-- Premise H: every installed field of a safe constant or quotient submission at home reads as
its submission. -/
def HomeInstalled (C : CaptureData Nat) (h : ModuleCut Nat) (q : RecordView Nat) : Prop :=
  ∀ site submitted root, submittedField q site = some (submitted, root) →
    InstalledAsSubmitted C h (.submitted q) ⟨q.epoch, q.eventIdx, 0⟩ submitted site root

/-- (iii-home): every site demanded at the extended cut has a site demanded at `h` with the same
reserved supports, misses included, or is reserved directly in `W₁`. -/
def HomeReservedAt (C : CaptureData Nat) (h : ModuleCut Nat) (x : ModuleItem Nat) (W₀ W₁ : TWorld) :
    Prop :=
  ∀ o site, Demanded id C (h.push x) o site →
    (∃ o₀ site₀, Demanded id C h o₀ site₀ ∧ ∀ k ∈ reservedNames,
      (TWorld.chkAt W₁ (capAt id C (h.push x) o site)).support k =
        (TWorld.chkAt W₀ (capAt id C h o₀ site₀)).support k) ∨
    Reserved W₁ (TWorld.chkAt W₁ (capAt id C (h.push x) o site))

/-- The capture hypotheses of a submission at home: (H) for a safe record, and (iii-home) at every
world its step relates to the predecessor's. -/
structure HomeCaptures (fullInd : Bool) (C : CaptureData Nat) (D : TDiagramM) (h : ModuleCut Nat)
    (q : RecordView Nat) (hh : D.inDom h) : Prop where
  installed : q.submittedSafe = true → HomeInstalled C h q
  reserved : ∀ (W₁ : TWorld) (ext : (D.world h hh).E.as ⟶ W₁.E.as)
    (added : List (Placement × RoleCoord (ζ := W₁.ζ))),
    BindingsExtendT (D.world h hh) W₁ ext added → StepM fullInd C h q (D.world h hh) W₁ →
    HomeReservedAt C h (.submitted q) (D.world h hh) W₁

/-- A public reading at the source capture is a checker reading at the target capture: the
target resolves the placed operands to placements with the mapped coordinates. -/
theorem TreeRefsPlaced.pubChk {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {ρ : Reloc} {source target : Capture Nat} {root : Nat} (h : TreeRefsPlaced φ ρ source target root) :
    TreeBindingsPlaced source.cells ρ root (TWorld.pubAt Ws source) (TWorld.chkAt Wt target) m.ρ where
  seed := m.seed
  decor := fun η d hd => by
    change Wt.indDecor (m.ρ.apply η) = _
    rw [m.decor η, show Ws.indDecor η = some d from hd]
    rfl
  decl := by
    intro i cell below atCell n hn o rc read role
    have targetRole := m.coord _ _ role
    exact ⟨φ o, onCoordinates_eq_some.mpr ⟨h.resolve ⟨i, cell, below, atCell, hn⟩ read,
      by simp [targetRole]⟩, targetRole⟩
  support := by
    intro i cell below atCell s hs o rc read role
    have targetRole := m.coord _ _ role
    exact ⟨φ o, onCoordinates_eq_some.mpr ⟨h.support ⟨i, cell, below, atCell, hs⟩ read,
      by simp [targetRole]⟩, targetRole⟩

theorem denotes_reloc_id {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable Nat E pre}
    {nodes : Nat → Option (NodeView Nat)} {levels : Nat → Option (LevelView Nat)}
    {ps : List Nat} {nd : ps.Nodup} {root : Nat} {e : Expr ζ ps.length 0} :
    ∀ (ps' : List Nat) (_ : ps' = ps) (hm : ps'.Nodup) (hl : ps.length = ps'.length),
      ExprDenotes id E .all B nodes levels ps' hm (arityTele hl .nil) (fun _ => none) root
        (arityExpr hl e) →
      ExprDenotes id E .all B nodes levels ps nd .nil (fun _ => none) root e := by
  intro ps' hps
  subst hps
  intro hm hl h
  exact h

/-- An installed field that reads as its submission: the submitted reading in the predecessor
world is the checker reading of the installed capture in the extended world. -/
theorem installed_reads {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hb : BindingsExtendT W₀ W₁ ext added)
    (reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext)
    {source target : Capture Nat} {root : Nat}
    (tree : TreePlaced source.cells target.cells Reloc.id root)
    (refs : TreeRefsPlaced _root_.id Reloc.id source target root)
    {ps : List Nat} {nd : ps.Nodup} {e T : Expr W₀.ζ ps.length 0}
    (read : ClosedReadAt id W₀ source ps nd root e T)
    (proj : ProjTeleOK id W₀.E (TWorld.chkAt W₀ source) source.cells.node root e) :
    ExprDenotes id W₁.E .all (TWorld.chkAt W₁ target) target.cells.node target.cells.level ps nd .nil
      (fun _ => none) root (e.map ext.sigs) ∧
    ProjTeleOK id W₁.E (TWorld.chkAt W₁ target) target.cells.node root (e.map ext.sigs) := by
  let keep := WMor.ofPrefix hb reflect
  have hm : (ps.map Reloc.id.name).Nodup := by simpa [Reloc.id] using nd
  have d := reads_placed keep.env (MapsToHeadRen.all_right .all keep.ρ) tree (refs.pubChk keep) hm
    read.1 .root
  have p := projTeleOK_placed keep.env tree (refs.chk keep) proj .root
  rw [Expr.map_eq_mapHead]
  exact ⟨denotes_reloc_id _ (by simp [Reloc.id]) hm _ d, p⟩

/-- The coupling of the cut extended by an item at home. -/
theorem coupling_home {D : TDiagramM} {h : ModuleCut Nat} {x : ModuleItem Nat} (hh : D.inDom h)
    (fresh : ¬ D.inDom (h.push x)) {W₁ : TWorld} {ext : (D.world h hh).E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hb : BindingsExtendT (D.world h hh) W₁ ext added)
    (reflect : ∀ {ι} (η : Head (D.world h hh).ζ (.inductive ι)) d₁,
      W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, (D.world h hh).indDecor η = some d₀ ∧ d₁ = d₀.map ext)
    (wf₀ : EnvWF (D.world h hh).E) (cat₀ : CatOKM h (D.world h hh))
    (sem₀ : CutSemM id C h (D.world h hh)) (ledger₀ : LedgerM C D h hh)
    (rows : CutRowsWF id C (h.push x)) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    (coverage : ∀ o, (∃ p ∈ added, p.1 = o) ↔ o ∈ ((x.rows id).filter (·.safeRecord)).map (·.occ))
    (roles : ∀ sig (η : Head W₁.ζ sig),
      (∃ η₀ : Head (D.world h hh).ζ sig, η = η₀.map ext.sigs) ∨ RolesBound W₁ sig η)
    (newRows : ∀ (wf₁ : EnvWF W₁.E) r, r ∈ x.rows id → r.safeRecord = true →
      RowReadsAt id C (h.push x) W₁ wf₁ r)
    (ctor : ∀ p ∈ added, ∀ {ι} (η : Head W₁.ζ (.inductive ι)) s c, p.2 = .ctor η s c →
      ∃ r ∈ x.rows id, r.occ = p.1 ∧ ∃ parent np nf, r.row.kind = .ctor parent np nf)
    (newGroups : QuotGroups (x.quotCaptures C) W₁)
    (newKinds : ∀ p ∈ added, ∀ k (ηQ : Head W₁.ζ .quot), p.2 = quotRole k ηQ →
      ∃ c ∈ x.quotCaptures C, c.row = p.1 ∧ c.kind = k)
    (reservedSites : HomeReservedAt C h x (D.world h hh) W₁)
    (newProp : ∀ {ι} (η : Head W₁.ζ (.inductive ι)) d, W₁.indDecor η = some d →
      (∀ η₀ : Head (D.world h hh).ζ (.inductive ι), η ≠ η₀.map ext.sigs) →
      PropProjMotiveOKMapStable W₁.E W₁.pre η d)
    (newAxioms : ∀ a ∈ axiomsOf h (axiomSite x) (x.rows id),
      ∃ (η : Head W₁.ζ (.const .axiom a.row.params.length)) (nd : a.row.params.Nodup)
        (A : Expr (D.world h hh).ζ a.row.params.length 0),
        let c := capAt id C h a.occ a.site
        W₁.coord a.occ = some (.const .axiom a.row.params.length η) ∧
        ExprDenotes id (D.world h hh).E .all (TWorld.pubAt (D.world h hh) c)
          c.cells.node c.cells.level a.row.params nd .nil (fun _ => none) a.row.ty A ∧
        (W₁.E.get η).constType = A.map ext.sigs)
    (axiomHeads : ∀ (nl : Nat) (η : Head W₁.ζ (.const .axiom nl)),
      (∃ η₀ : Head (D.world h hh).ζ (.const .axiom nl), η = η₀.map ext.sigs) ∨
      ∃ a ∈ axiomsOf h (axiomSite x) (x.rows id), a.row.params.length = nl ∧
        W₁.coord a.occ = some (.const .axiom nl η)) :
    CatOKM (h.push x) W₁ ∧ CutSemM id C (h.push x) W₁ ∧
      LedgerM C (D.extend (h.push x) W₁ (TDiagramM.closes_push hh)) (h.push x)
        (TDiagramM.extend_self _ _ _ _) := by
  let W₀ := D.world h hh
  let keep : WMor W₀ W₁ _root_.id := WMor.ofPrefix hb reflect
  have rowEq : ∀ {r r' : PlacedRow Nat}, r ∈ (h.push x).rows id → r' ∈ x.rows id → r'.occ = r.occ →
      r' = r := fun hr hr' ho =>
    List.inj_on_of_nodup_map rows.1 (List.mem_append_right _ hr') hr ho
  refine ⟨⟨fun o => ?_, fun sig η => ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- catalogue: domain
    rw [ModuleCut.safeOccs_push, List.mem_append, ← coverage o, ← cat₀.dom o]
    constructor
    · rintro ⟨rc, lookup⟩
      rcases hb.2.2.2.2.1 o rc lookup with ⟨prior, hPrior, _⟩ | new
      · exact .inl ⟨prior, hPrior⟩
      · exact .inr ⟨_, new, rfl⟩
    · rintro (⟨rc, old⟩ | ⟨p, new, rfl⟩)
      · exact ⟨_, keep.coord _ _ old⟩
      · exact ⟨p.2, (hb.2.2.2.2.2.1 p new).2⟩
  · -- catalogue: roles
    rcases roles sig η with ⟨η₀, rfl⟩ | bound
    · exact rolesBound_map keep (cat₀.roles sig η₀)
    · exact bound
  · -- rows
    intro wf r hr hs
    rcases List.mem_append.mp hr with old | new
    · exact rowReadsAt_keep keep (cells r old) (sem₀.rows wf₀ r old hs)
    · exact newRows wf r new hs
  · -- constructor kinds
    intro r ι η s c hr hco
    rcases hb.2.2.2.2.1 r.occ _ hco with ⟨rc₀, h₀, hmap⟩ | hadd
    · cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at hmap
      rename_i ι₀ η₀ s₀ c₀
      exact sem₀.ctorKind r η₀ s₀ c₀ (old_row cat₀ rows hr h₀) h₀
    · obtain ⟨r', hr', ho, hk⟩ := ctor _ hadd η s c rfl
      rw [rowEq hr hr' ho] at hk
      exact hk
  · -- quotient groups
    have G := quotGroups_transported keep (WMor.id W₁) sem₀.quotGroups newGroups
    have mapId : QuotCapture.map _root_.id = _root_.id := by
      funext q; cases q; simp [QuotCapture.map]
    rw [mapId, List.map_id] at G
    rw [quotCaptures_push]
    exact G
  · -- quotient kinds
    intro p k η atNew
    rw [quotCaptures_push]
    rcases hb.2.2.2.2.1 p _ atNew with ⟨rc, atOld, mapped⟩ | new
    · rw [← roleCoordMapHead_prefix] at mapped
      obtain ⟨η₀, rfl, _⟩ := quotRole_preimage mapped.symm
      obtain ⟨q, hq, row, kind⟩ := sem₀.quotKind p k η₀ atOld
      exact ⟨q, List.mem_append_left _ hq, row, kind⟩
    · obtain ⟨q, hq, row, kind⟩ := newKinds _ new k η rfl
      exact ⟨q, List.mem_append_right _ hq, row, kind⟩
  · -- reserved primitives
    intro o site hd
    rcases reservedSites o site hd with ⟨o₀, site₀, hd₀, hsup⟩ | direct
    · exact reserved_map keep (fun k hk => by rw [hsup k hk, Option.map_id]; rfl)
        (sem₀.reserved o₀ site₀ hd₀)
    · exact direct
  · -- projection motives
    intro ι η d hd
    by_cases old : ∃ η₀ : Head W₀.ζ (.inductive ι), η = η₀.map ext.sigs
    · obtain ⟨η₀, rfl⟩ := old
      obtain ⟨d₀, hd₀, rfl⟩ := reflect η₀ d hd
      rw [← indBlockDecorMapHead_prefix]
      exact mapStable_map ext.sigs.toHeadRen (EnvMap.ofPrefix ext) (seed_map ext)
        (sem₀.propProj η₀ d₀ hd₀)
    · exact newProp η d hd fun η₀ e => old ⟨η₀, e⟩
  · -- ledger
    have hW : (D.extend (h.push x) W₁ (TDiagramM.closes_push hh)).world (h.push x)
        (TDiagramM.extend_self _ _ _ _) = W₁ := extend_world_new fresh _
    unfold LedgerM
    simp only
    rw [hW]
    obtain ⟨hfwd, hbwd⟩ := ledger₀
    have le := D.extend_le (h.push x) W₁ (TDiagramM.closes_push hh)
    refine ⟨fun a ha => ?_, fun nl η => ?_⟩
    · simp only [ModuleCut.safeAxioms, List.mem_append] at ha
      rcases ha with old | new
      · obtain ⟨hi, preI, η, nd, A, hco, hrd, hty⟩ := hfwd a old
        refine ⟨TDiagramM.Le.inDom le hi, ?_⟩
        rw [extend_world_old hi]
        refine ⟨preI ≫ ext, η.map ext.sigs, nd, A, hb.2.2.2.1 _ _ hco, hrd, ?_⟩
        rw [Env.get_map ext, constType_map, hty, expr_map_trans]
        exact congrArg (fun p => Expr.map p A) (sigsPrefix_eq _ _)
      · have hint : a.intro = h := by
          obtain ⟨r, -, -, -, rfl⟩ := mem_axiomsOf.mp new
          rfl
        obtain ⟨η, nd, A, hco, hrd, hty⟩ := newAxioms a new
        have hi : D.inDom a.intro := hint ▸ hh
        refine ⟨TDiagramM.Le.inDom le hi, ?_⟩
        rw [extend_world_old hi]
        subst hint
        exact ⟨ext, η, nd, A, hco, hrd, hty⟩
    · rcases axiomHeads nl η with ⟨η₀, rfl⟩ | ⟨a, ha, hl, hco⟩
      · obtain ⟨a, hmem, hl, hco⟩ := hbwd nl η₀
        exact ⟨a, by simp only [ModuleCut.safeAxioms]; exact List.mem_append_left _ hmem, hl,
          hb.2.2.2.1 _ _ hco⟩
      · exact ⟨a, by simp only [ModuleCut.safeAxioms]; exact List.mem_append_right _ ha, hl, hco⟩

end Leap.ModuleTheory
