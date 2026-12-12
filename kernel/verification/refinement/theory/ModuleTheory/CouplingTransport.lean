module

public import ModuleTheory.RowTransport
public import ModuleTheory.References
public import ModuleTheory.Morphism
public import ModuleTheory.ItemPlacement
public import ModuleTheory.Coherence
public import ModuleTheory.Ledger
public import ModuleTheory.PlacedCells

/-!
# The coupling along a placed step (X1)

`rowReadsAt_placed` reads a placed row at its captures from the reading of the row it stands for
at the source's captures, along a world morphism: the captures of installed fields are in the rows'
own cells, and the operands and spellings a reading reaches resolve, through the target's captures,
to the placed occurrences.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The declaration operands a reading of a row reaches: those of its trees and of its kind. -/
def RowOperand (r : PlacedRow Nat) (n : Nat) : Prop :=
  (∃ root ∈ RowView.termRoots r.row, TreeDeclOperand r.cells root n) ∨ n ∈ RowView.kindDecls r.row

/-- The fixed spellings a reading of a row's trees demands. -/
def RowSpelling (r : PlacedRow Nat) (s : Lean.Name) : Prop :=
  ∃ root ∈ RowView.termRoots r.row, TreeSpelling r.cells root s

theorem onCoordinates_some {α : Type} {coord : Placement → Option α} {o : Option Placement}
    {p : Placement} (h : onCoordinates coord o = some p) : o = some p ∧ (coord p).isSome := by
  cases o with
  | none => cases h
  | some q =>
    simp only [onCoordinates, Option.bind_some] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h

theorem onCoordinates_of {α : Type} {coord : Placement → Option α} {p : Placement} {a : α}
    (hc : coord p = some a) : onCoordinates coord (some p) = some p := by
  simp [onCoordinates, hc]

@[simp] theorem capAt_cells {H : Type} (index : H → Nat) (C : CaptureData H) (h : ModuleCut H)
    (o : Placement) (site : ReadSite H) : (capAt index C h o site).cells = (C.capture o site).cells :=
  rfl

theorem inRow_reloc (ρ : Reloc) {d : RowView Nat} {site : RowReadSite Nat}
    (h : RowReadSite.InRow d site) :
    RowReadSite.InRow (RowView.reloc ρ d) (RowReadSite.reloc ρ site) := by
  cases site with
  | signature => trivial
  | value =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | formerCtor j =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | formerLevel =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | owner =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | ruleCtor rule =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
    exact ⟨rule, h, rfl⟩
  | ruleRhs rule =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
    exact ⟨rule, h, rfl⟩

/-- A level placement moves to cells agreeing with the source below the root and with the target
below the placed root. -/
theorem LevelsPlaced.through {a a' b b' : Cells Nat} {ρ : Reloc} {u : Nat} (p : LevelsPlaced a b ρ u)
    (src : ∀ v, Below a.level LevelView.children u v → a'.level v = a.level v)
    (tgt : ∀ v, Below b.level LevelView.children (ρ.level u) v → b'.level v = b.level v) :
    LevelsPlaced a' b' ρ u := by
  intro v lv hv hlv
  have hv' := Below.transfer src hv
  have := p v lv hv' (by rw [← src v hv']; exact hlv)
  rw [tgt _ (LevelsPlaced.below p hv')]
  exact this

/-- A tree placement moves to cells agreeing with the source below the root, on its nodes and their
levels, and with the target below the placed root. -/
theorem TreePlaced.through {a a' b b' : Cells Nat} {ρ : Reloc} {root : Nat} (p : TreePlaced a b ρ root)
    (src : ∀ i, Below a.node NodeView.children root i → a'.node i = a.node i)
    (srcL : ∀ i cell, Below a.node NodeView.children root i → a.node i = some cell →
      ∀ u ∈ NodeView.levels cell, ∀ v, Below a.level LevelView.children u v → a'.level v = a.level v)
    (tgt : ∀ i, Below b.node NodeView.children (ρ.node root) i → b'.node i = b.node i)
    (tgtL : ∀ i cell, Below b.node NodeView.children (ρ.node root) i → b.node i = some cell →
      ∀ u ∈ NodeView.levels cell, ∀ v, Below b.level LevelView.children u v → b'.level v = b.level v) :
    TreePlaced a' b' ρ root where
  node {i cell} hi hc := by
    have hi' := Below.transfer src hi
    have hc' : a.node i = some cell := by rw [← src i hi']; exact hc
    rw [tgt _ (p.below hi')]
    exact p.node hi' hc'
  level {i cell u v lv} hi hc hu hv hlv := by
    have hi' := Below.transfer src hi
    have hc' : a.node i = some cell := by rw [← src i hi']; exact hc
    have hv' := Below.transfer (srcL i cell hi' hc' u hu) hv
    have hlv' : a.level v = some lv := by rw [← srcL i cell hi' hc' u hu v hv']; exact hlv
    have hu' : ρ.level u ∈ NodeView.levels (NodeView.reloc ρ cell) := by
      rw [NodeView.levels_reloc]; exact List.mem_map_of_mem hu
    have hvB := LevelsPlaced.below (fun v lv hv hlv => p.level hi' hc' hu hv hlv) hv'
    rw [tgtL _ _ (p.below hi') (p.node hi' hc') _ hu' _ hvB]
    exact p.level hi' hc' hu hv' hlv'

/-- X1, the rows clause: a placed row reads at its captures as the row it stands for, when each
row's installed captures agree with its cells on what it reads. -/
theorem rowReadsAt_placed {C : CaptureData Nat} {s t : ModuleCut Nat} {Ws Wt : TWorld}
    {φ : Placement → Placement} (m : WMor Ws Wt φ) {wfs : EnvWF Ws.E} {wft : EnvWF Wt.E}
    {r r' : PlacedRow Nat} {ρ : Reloc}
    (row : RowPlaced r.cells r'.cells ρ r.row r'.row) (hm : r'.row.params.Nodup)
    (occ : r'.occ = φ r.occ)
    (srcCells : InstalledCellsAgree C r) (tgtCells : InstalledCellsAgree C r')
    (refs : ∀ site, RowReadSite.InRow r.row site →
      RefsPlacedAt φ ρ (capAt id C s r.occ (.installed site))
        (capAt id C t r'.occ (.installed (RowReadSite.reloc ρ site))) (RowOperand r) (RowSpelling r))
    (reads : RowReadsAt id C s Ws wfs r) : RowReadsAt id C t Wt wft r' := by
  have rowEq := row.eq
  have inRow' : ∀ site, RowReadSite.InRow r.row site →
      RowReadSite.InRow r'.row (RowReadSite.reloc ρ site) := fun site h => by
    rw [rowEq]; exact inRow_reloc ρ h
  have rootT : ∀ root ∈ RowView.termRoots r.row, ρ.node root ∈ RowView.termRoots r'.row :=
    fun root h => by rw [row.termRoots]; exact List.mem_map_of_mem h
  have rootL : ∀ root ∈ RowView.levelRoots r.row, ρ.level root ∈ RowView.levelRoots r'.row :=
    fun root h => by rw [row.levelRoots]; exact List.mem_map_of_mem h
  unfold RowReadsAt at reads ⊢
  dsimp only at reads ⊢
  refine rowReads_placed m.env rowEq hm ⟨fun site hs root hroot => ⟨?_, ?_⟩, fun site hs root hroot => ?_,
    ?_, ?_⟩ ?_ reads
  · exact TreePlaced.through (row.trees root hroot) ((srcCells site hs).1 root hroot)
      ((srcCells site hs).2.1 root hroot) ((tgtCells _ (inRow' site hs)).1 _ (rootT root hroot))
      ((tgtCells _ (inRow' site hs)).2.1 _ (rootT root hroot))
  · refine ⟨m.seed, ?_, ?_, ?_⟩
    · intro ι η d hd
      change Wt.indDecor (m.ρ.apply η) = _
      rw [m.decor η]
      change Ws.indDecor η = some d at hd
      rw [hd]
      rfl
    · intro i cell below hc n hn o rc hres hco
      obtain ⟨hres', -⟩ := onCoordinates_some hres
      have below' := Below.transfer ((srcCells site hs).1 root hroot) below
      have hc' : r.cells.node i = some cell := by
        rw [← (srcCells site hs).1 root hroot i below']; exact hc
      have mapped := (refs site hs).resolve (.inl ⟨root, hroot, i, cell, below', hc', hn⟩) hres'
      have hco' := m.coord o rc hco
      exact ⟨φ o, by
        change onCoordinates Wt.coord (resolveAt _ (ρ.decl n)) = some (φ o)
        rw [mapped]; exact onCoordinates_of hco', hco'⟩
    · intro i cell below hc k hk o rc hsup hco
      obtain ⟨hsup', -⟩ := onCoordinates_some hsup
      have below' := Below.transfer ((srcCells site hs).1 root hroot) below
      have hc' : r.cells.node i = some cell := by
        rw [← (srcCells site hs).1 root hroot i below']; exact hc
      have mapped := (refs site hs).support ⟨root, hroot, i, cell, below', hc', hk⟩ hsup'
      have hco' := m.coord o rc hco
      exact ⟨φ o, by
        change onCoordinates Wt.coord (supportAt _ k) = some (φ o)
        rw [mapped]; exact onCoordinates_of hco', hco'⟩
  · exact LevelsPlaced.through (row.levels root hroot) ((srcCells site hs).2.2 root hroot)
      ((tgtCells _ (inRow' site hs)).2.2 _ (rootL root hroot))
  · intro site hs n hn p rc hres hco
    obtain ⟨hres', -⟩ := onCoordinates_some hres
    have mapped := (refs site hs).resolve (.inr hn) hres'
    have hco' := m.coord p rc hco
    exact ⟨φ p, by
      change onCoordinates Wt.coord (resolveAt _ (ρ.decl n)) = some (φ p)
      rw [mapped]; exact onCoordinates_of hco', hco'⟩
  · intro ι η
    exact m.decor η
  · intro rc hco
    rw [occ]
    exact m.coord _ rc hco

/-! ### The kinds of coordinates along a placed step -/

section Placed

variable {O : Origins Nat} {C : CaptureData Nat} {φ : Placement → Placement}
  {s₀ t₀ : ModuleCut Nat} {x y : ModuleItem Nat}
  {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {m : WMor Ws₀ Wt₀ φ} {m₁ : WMor Ws₁ Wt₁ φ}
  {exts : Ws₀.E.as ⟶ Ws₁.E.as} {extt : Wt₀.E.as ⟶ Wt₁.E.as}
  {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}

/-- A row of the placed item and the row it stands for. -/
theorem ItemPlaced.pair (place : ItemPlaced O φ x y) (nodup : ((y.rows id).map (·.occ)).Nodup)
    {r : PlacedRow Nat} (hr : r ∈ y.rows id) :
    ∃ r₀ ∈ x.rows id, r.occ = φ r₀.occ ∧ r.safeRecord = r₀.safeRecord ∧
      ∃ ρ, RowPlaced r₀.cells r.cells ρ r₀.row r.row := by
  obtain ⟨r₀, h₀, hocc, hsafe⟩ := place.backward r hr
  obtain ⟨r'', h'', hocc', _, _, ρ, hρ⟩ := place.forward r₀ h₀
  have same : r'' = r := List.inj_on_of_nodup_map nodup h'' hr (hocc'.trans hocc.symm)
  subst same
  exact ⟨r₀, h₀, hocc, hsafe, ρ, hρ⟩

theorem nodup_item {h : ModuleCut Nat} {x : ModuleItem Nat} (rows : CutRowsWF id C (h.push x)) :
    ((x.rows id).map (·.occ)).Nodup := by
  have := rows.1
  rw [ModuleCut.rows, List.map_append] at this
  exact (List.nodup_append.mp this).2.1

theorem disjoint_item {h : ModuleCut Nat} {x : ModuleItem Nat} (rows : CutRowsWF id C (h.push x))
    {o : Placement} (hh : o ∈ (h.rows id).map (·.occ)) (hx : o ∈ (x.rows id).map (·.occ)) : False := by
  have := rows.1
  rw [ModuleCut.rows, List.map_append] at this
  exact List.disjoint_of_nodup_append this hh hx

/-- A new binding of the home step sits at a row of its item. -/
theorem added_row (homeB : BindingsExtendT Ws₀ Ws₁ exts addeds) (catS₀ : CatOKM s₀ Ws₀)
    (catS₁ : CatOKM (s₀.push x) Ws₁) {p : Placement × RoleCoord (ζ := Ws₁.ζ)} (hp : p ∈ addeds) :
    ∃ r ∈ x.rows id, r.occ = p.1 ∧ r.safeRecord = true := by
  obtain ⟨vacant, bound⟩ := homeB.2.2.2.2.2.1 p hp
  have hs := (catS₁.dom p.1).mp ⟨_, bound⟩
  rw [ModuleCut.safeOccs_push, List.mem_append] at hs
  rcases hs with old | new
  · obtain ⟨rc, hc⟩ := (catS₀.dom p.1).mpr old
    rw [vacant] at hc
    cases hc
  · obtain ⟨r, hr, hro⟩ := List.mem_map.mp new
    exact ⟨r, (List.mem_filter.mp hr).1, hro, (List.mem_filter.mp hr).2⟩

/-- X1, the constructor clause. -/
theorem ctorKind_transported (place : ItemPlaced O φ x y)
    (homeB : BindingsExtendT Ws₀ Ws₁ exts addeds) (step : ExtAt m exts addeds Wt₁ extt m₁)
    (catS₀ : CatOKM s₀ Ws₀) (catS₁ : CatOKM (s₀.push x) Ws₁) (catT₀ : CatOKM t₀ Wt₀)
    (rowsT : CutRowsWF id C (t₀.push y))
    (semS₁ : ∀ (r : PlacedRow Nat) {ι} (η : Head Ws₁.ζ (.inductive ι)) s c, r ∈ (s₀.push x).rows id →
      Ws₁.coord r.occ = some (.ctor η s c) → ∃ parent np nf, r.row.kind = .ctor parent np nf)
    (semT₀ : ∀ (r : PlacedRow Nat) {ι} (η : Head Wt₀.ζ (.inductive ι)) s c, r ∈ t₀.rows id →
      Wt₀.coord r.occ = some (.ctor η s c) → ∃ parent np nf, r.row.kind = .ctor parent np nf) :
    ∀ (r : PlacedRow Nat) {ι} (η : Head Wt₁.ζ (.inductive ι)) s c, r ∈ (t₀.push y).rows id →
      Wt₁.coord r.occ = some (.ctor η s c) → ∃ parent np nf, r.row.kind = .ctor parent np nf := by
  intro r ι η s c hr hc
  rcases step.2.1.2.2.2.2.1 r.occ _ hc with ⟨rc₀, h₀, hmap⟩ | hnew
  · rcases List.mem_append.mp hr with old | new
    · cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at hmap
      exact semT₀ r _ _ _ old h₀
    · exact (disjoint_item rowsT (catT₀.occ h₀) (List.mem_map_of_mem new)).elim
  · obtain ⟨⟨p, rcs⟩, hp, heq⟩ := List.mem_map.mp hnew
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hpo, hrc⟩ := heq
    obtain ⟨r₀, hr₀, hocc₀, -⟩ := added_row homeB catS₀ catS₁ hp
    have bound := (bindingsExtend_mem_iff homeB).mp hp |>.2
    cases rcs <;> simp only [roleCoordMapHead, reduceCtorEq] at hrc
    obtain ⟨parent, np, nf, hk⟩ := semS₁ r₀ _ _ _ (List.mem_append_right _ hr₀) (by rw [hocc₀]; exact bound)
    obtain ⟨r'', hr'', hocc'', -, -, ρ, hρ⟩ := place.forward r₀ hr₀
    have hpr : r''.occ = r.occ := by rw [hocc'', hocc₀, hpo]
    have hrr : r'' ∈ (t₀.push y).rows id := List.mem_append_right _ hr''
    have same : r'' = r := List.inj_on_of_nodup_map rowsT.1 hrr hr hpr
    subst same
    exact ⟨_, _, _, by rw [hρ.kind, hk]; rfl⟩

theorem mem_quotCaptures {h : ModuleCut Nat} {c : QuotCapture} :
    c ∈ h.quotCaptures id C ↔ ∃ r ∈ h.rows id, (∃ tag, r.row.kind = .quotient tag) ∧ c = C.quotient r.occ := by
  unfold ModuleCut.quotCaptures
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hc⟩
    split at hc
    · rename_i tag hk; cases hc; exact ⟨r, hr, ⟨tag, hk⟩, rfl⟩
    · cases hc
  · rintro ⟨r, hr, ⟨tag, hk⟩, rfl⟩
    exact ⟨r, hr, by rw [hk]⟩

/-- X1, the quotient group clause. -/
theorem quotGroups_placed (place : ItemPlaced O φ x y) (rowsT : CutRowsWF id C (t₀.push y))
    (keep : WMor Wt₀ Wt₁ id) (m₁ : WMor Ws₁ Wt₁ φ)
    (oldG : QuotGroups (t₀.quotCaptures id C) Wt₀)
    (srcG : QuotGroups ((s₀.push x).quotCaptures id C) Ws₁)
    (capPlaced : ∀ r₀ ∈ x.rows id, ∀ tag, r₀.row.kind = .quotient tag →
      CapturePlaced C φ r₀.occ (φ r₀.occ)) :
    QuotGroups ((t₀.push y).quotCaptures id C) Wt₁ := by
  have G := quotGroups_transported keep m₁ oldG srcG
  intro c hc
  apply G
  obtain ⟨r, hr, ⟨tag, hk⟩, rfl⟩ := mem_quotCaptures.mp hc
  rcases List.mem_append.mp hr with old | new
  · exact List.mem_append_left _ (mem_quotCaptures.mpr ⟨r, old, ⟨tag, hk⟩, rfl⟩)
  · obtain ⟨r₀, hr₀, hocc, -, ρ, hρ⟩ := place.pair (nodup_item rowsT) new
    have hk₀ : r₀.row.kind = .quotient tag := by
      have := hρ.kind; rw [hk] at this; exact reloc_quotient this.symm
    refine List.mem_append_right _ (List.mem_map.mpr ⟨C.quotient r₀.occ,
      mem_quotCaptures.mpr ⟨r₀, List.mem_append_right _ hr₀, ⟨tag, hk₀⟩, rfl⟩, ?_⟩)
    rw [hocc, capPlaced r₀ hr₀ tag hk₀]

/-- X1, the quotient kind clause. -/
theorem quotKind_placed (place : ItemPlaced O φ x y) (rowsS : CutRowsWF id C (s₀.push x))
    (homeB : BindingsExtendT Ws₀ Ws₁ exts addeds) (step : ExtAt m exts addeds Wt₁ extt m₁)
    (catS₀ : CatOKM s₀ Ws₀) (catS₁ : CatOKM (s₀.push x) Ws₁)
    (matchS : QuotCapturesMatch C ((s₀.push x).rows id))
    (oldK : ModuleTheory.quotKind (t₀.quotCaptures id C) Wt₀)
    (srcK : ModuleTheory.quotKind ((s₀.push x).quotCaptures id C) Ws₁)
    (capPlaced : ∀ r₀ ∈ x.rows id, ∀ tag, r₀.row.kind = .quotient tag →
      CapturePlaced C φ r₀.occ (φ r₀.occ)) :
    ModuleTheory.quotKind ((t₀.push y).quotCaptures id C) Wt₁ := by
  refine quotKind_transported step homeB oldK srcK ?_ ?_
  · intro c hc
    obtain ⟨r, hr, hk, rfl⟩ := mem_quotCaptures.mp hc
    exact mem_quotCaptures.mpr ⟨r, List.mem_append_left _ hr, hk, rfl⟩
  · intro q hq hadded
    obtain ⟨r₀, hr₀, ⟨tag, hk₀⟩, rfl⟩ := mem_quotCaptures.mp hq
    obtain ⟨⟨o, rc⟩, hp, ho⟩ := List.mem_map.mp hadded
    obtain ⟨r, hr, hro, -⟩ := added_row homeB catS₀ catS₁ hp
    have hrow := (matchS r₀ hr₀ tag hk₀).1
    have same : r = r₀ := List.inj_on_of_nodup_map rowsS.1 (List.mem_append_right _ hr) hr₀
      (by rw [hro]; exact ho.trans hrow)
    subst same
    obtain ⟨r'', hr'', hocc'', -, -, ρ, hρ⟩ := place.forward r hr
    have hk'' : r''.row.kind = .quotient tag := by rw [hρ.kind, hk₀]; rfl
    refine mem_quotCaptures.mpr ⟨r'', List.mem_append_right _ hr'', ⟨tag, hk''⟩, ?_⟩
    rw [hocc'', capPlaced r hr tag hk₀]

/-! ### The projection-motive invariant along a morphism -/

theorem decorMapHead_comp {ζ ζ' ζ₂ : Sigs} {E : Env ζ} {E' : Env ζ'} {E₂ : Env ζ₂}
    (r₁ : HeadRen ζ ζ') (r : HeadRen ζ' ζ₂) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) :
    (indBlockDecorMapHead (E₂ := E') r₁ d).mapHead (E₂ := E₂) r = d.mapHead (E₂ := E₂) (r.comp r₁) := by
  cases d
  simp only [IndBlockDecor.mapHead, indBlockDecorMapHead, Ctx.mapHead_comp]
  rfl

/-- The map-stable motive clause moves along a seed-preserving environment map. -/
theorem mapStable_map {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {pre : punitEnv.as ⟶ E.as}
    {pre' : punitEnv.as ⟶ E'.as} (r₁ : HeadRen ζ ζ') (hM₁ : EnvMap E E' r₁)
    (hseed₁ : r₁.apply (Head.here.map pre.sigs) = Head.here.map pre'.sigs)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {d : IndBlockDecor E η}
    (h : PropProjMotiveOKMapStable E pre η d) :
    PropProjMotiveOKMapStable E' pre' (r₁.apply η) (indBlockDecorMapHead r₁ d) := by
  intro ζ₂ E₂ hE₂ pre₂ r hM hseed
  have := h hE₂ pre₂ (r.comp r₁) (hM.comp hM₁) (by rw [HeadRen.comp_apply, hseed₁, hseed])
  rw [decorMapHead_comp]
  exact this

/-- X1, the projection-motive clause. -/
theorem propProj_placed (step : ExtAt m exts addeds Wt₁ extt m₁)
    (srcP : PropProjMotiveOKStable Ws₁.E Ws₁.pre Ws₁.indDecor)
    (oldP : PropProjMotiveOKStable Wt₀.E Wt₀.pre Wt₀.indDecor) :
    PropProjMotiveOKStable Wt₁.E Wt₁.pre Wt₁.indDecor := by
  intro ι η d hd
  rcases step.2.2.1 η with ⟨η₀, rfl⟩ | ⟨ηs, rfl, -⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := step.2.2.2 η₀ d hd
    rw [← indBlockDecorMapHead_prefix]
    exact mapStable_map extt.sigs.toHeadRen (EnvMap.ofPrefix extt) (seed_map extt) (oldP η₀ d₀ hd₀)
  · change Wt₁.indDecor (m₁.ρ.apply ηs) = some d at hd
    rw [m₁.decor] at hd
    obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact mapStable_map m₁.ρ m₁.env m₁.seed (srcP ηs ds hds)

/-! ### The ledger along a placed step -/

theorem const_cast {ζ : Sigs} {k : ConstKind} {n n' : Nat} (h : n = n') (η : Head ζ (.const k n)) :
    RoleCoord.const k n η = RoleCoord.const k n' (h ▸ η) := by
  subst h
  rfl

theorem constType_cast {ζ ζ' : Sigs} {E : Env ζ} {k : ConstKind} {n n' : Nat} (h : n = n')
    (η : Head ζ (.const k n)) {B : Expr ζ' n 0} {p : ζ' ⟶ ζ}
    (eq : (E.get η).constType = B.map p) : (E.get (h ▸ η)).constType = (arityExpr h B).map p := by
  subst h
  exact eq

/-- The pub tables of two placed captures carry the bindings of a placed tree. -/
theorem pubBindings_placed {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {cs ct : Capture Nat} {a : Cells Nat} {ρ : Reloc} {root : Nat}
    (refs : RefsPlacedAt φ ρ cs ct (TreeDeclOperand a root) (TreeSpelling a root)) :
    TreeBindingsPlaced a ρ root (TWorld.pubAt Ws cs) (TWorld.pubAt Wt ct) m.ρ := by
  refine ⟨m.seed, ?_, ?_, ?_⟩
  · intro ι η d hd
    change Wt.indDecor (m.ρ.apply η) = _
    rw [m.decor η]
    change Ws.indDecor η = some d at hd
    rw [hd]
    rfl
  · intro i cell below hc n hn o rc hres hco
    exact ⟨φ o, refs.resolve ⟨i, cell, below, hc, hn⟩ hres, m.coord o rc hco⟩
  · intro i cell below hc k hk o rc hsup hco
    exact ⟨φ o, refs.support ⟨i, cell, below, hc, hk⟩ hsup, m.coord o rc hco⟩

/-- X1, the ledger clause: an axiom of the placed item is ledgered at its placed head, read at its
introducing capture along the morphism from the home's predecessor. -/
theorem ledger_placed {D : TDiagramM} (place : ItemPlaced O φ x y)
    {hs₀ : D.inDom s₀} {hs₁ : D.inDom (s₀.push x)} {ht₀ : D.inDom t₀}
    (fresh : ¬ D.inDom (t₀.push y))
    {m : WMor (D.world s₀ hs₀) (D.world t₀ ht₀) φ} {m₁ : WMor (D.world _ hs₁) Wt₁ φ}
    {exts : (D.world s₀ hs₀).E.as ⟶ (D.world _ hs₁).E.as} {extt : (D.world t₀ ht₀).E.as ⟶ Wt₁.E.as}
    {addeds : List (Placement × RoleCoord (ζ := (D.world _ hs₁).ζ))}
    (homeB : BindingsExtendT (D.world s₀ hs₀) (D.world _ hs₁) exts addeds)
    (step : ExtAt m exts addeds Wt₁ extt m₁)
    (rowsT : CutRowsWF id C (t₀.push y))
    (ledgerS₀ : LedgerM C D s₀ hs₀) (ledgerS₁ : LedgerM C D (s₀.push x) hs₁)
    (ledgerT₀ : LedgerM C D t₀ ht₀)
    (params : ∀ r ∈ y.rows id, r.row.params.Nodup) (reloc : PlacedRow Nat → Reloc)
    (rel : ∀ r₀ ∈ x.rows id, ∀ r ∈ y.rows id, r.occ = φ r₀.occ →
      RowPlaced r₀.cells r.cells (reloc r₀) r₀.row r.row)
    (sites : ∀ r₀ ∈ x.rows id, r₀.safeRecord = true → r₀.row.kind = .axiomRow →
      ∀ r ∈ y.rows id, r.occ = φ r₀.occ →
      TreePlaced (C.capture r₀.occ (axiomSite x)).cells (C.capture r.occ (axiomSite y)).cells (reloc r₀)
        r₀.row.ty ∧
      RefsPlacedAt φ (reloc r₀) (capAt id C s₀ r₀.occ (axiomSite x)) (capAt id C t₀ r.occ (axiomSite y))
        (TreeDeclOperand (C.capture r₀.occ (axiomSite x)).cells r₀.row.ty)
        (TreeSpelling (C.capture r₀.occ (axiomSite x)).cells r₀.row.ty)) :
    LedgerM C (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) (t₀.push y)
      (TDiagramM.extend_self _ _ _ _) := by
  let D' := D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)
  have hW : D'.world (t₀.push y) (TDiagramM.extend_self _ _ _ _) = Wt₁ :=
    TDiagramM.extend_world Wt₁ _ fresh
  have keepD : ∀ h (hh : D.inDom h), D'.world h (.inl hh) = D.world h hh := fun h hh => by
    simp [D', TDiagramM.extend, hh]
  have square : m₁.ρ.comp exts.sigs.toHeadRen = extt.sigs.toHeadRen.comp m.ρ := by
    ext sig η; exact step.1 η
  unfold LedgerM
  rw [hW]
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with old | new
    · obtain ⟨hi, ext₀, η, nd, A, hco, hread, hty⟩ := ledgerT₀.1 a old
      refine ⟨.inl hi, ?_⟩
      rw [keepD a.intro hi]
      refine ⟨ext₀.trans extt, η.map extt.sigs, nd, A, step.2.1.2.2.2.1 _ _ hco, hread, ?_⟩
      rw [show (Wt₁.E.get (η.map extt.sigs)).constType =
          ((D.world t₀ ht₀).E.get η).constType.mapHead extt.sigs.toHeadRen from
          EnvMap.get_constType (EnvMap.ofPrefix extt) η, hty,
        Expr.map_eq_mapHead, Expr.map_eq_mapHead, Expr.mapHead_comp, ← Sigs.Prefix.toHeadRen_comp]
      congr 2
      exact sigsPrefix_eq _ _
    · obtain ⟨r, hr, hs, hk, rfl⟩ := mem_axiomsOf.mp new
      obtain ⟨r₀, hr₀, hocc, hsafe, -⟩ := place.pair (nodup_item rowsT) hr
      have hρ := rel r₀ hr₀ r hr hocc
      have hk₀ : r₀.row.kind = .axiomRow := by
        have := hρ.kind
        rw [hk] at this
        cases hkk : r₀.row.kind <;> simp only [hkk, KindView.reloc, reduceCtorEq] at this
        rfl
      have mem₀ : (⟨r₀.occ, s₀, r₀.row, axiomSite x⟩ : ModuleAxiom) ∈ (s₀.push x).safeAxioms C :=
        List.mem_append_right _ (mem_axiomsOf.mpr ⟨r₀, hr₀, hsafe ▸ hs, hk₀, rfl⟩)
      obtain ⟨_, ext_s, ηs, _, A, hco₀, hread₀, hty₀⟩ := ledgerS₁.1 _ mem₀
      obtain ⟨tp, refs⟩ := sites r₀ hr₀ (hsafe ▸ hs) hk₀ r hr hocc
      have nd := params r hr
      have hrow := hρ.eq
      refine ⟨.inl ht₀, ?_⟩
      rw [keepD t₀ ht₀]
      dsimp only
      rw [hrow] at nd ⊢
      have hlen : r₀.row.params.length = (r₀.row.params.map (reloc r₀).name).length :=
        (List.length_map _).symm
      have read := reads_placed m.env (MapsToHeadRen.all_right .all m.ρ) tp (pubBindings_placed m refs) nd
        hread₀ .root
      dsimp only [localTeleMapHead] at read
      rw [arityTele_nil] at read
      refine ⟨extt, hlen ▸ m₁.ρ.apply ηs, nd, arityExpr hlen (A.mapHead m.ρ), ?_, read, ?_⟩
      · have hc : Wt₁.coord r.occ = some (.const .axiom r₀.row.params.length (m₁.ρ.apply ηs)) := by
          rw [hocc]; exact m₁.coord _ _ hco₀
        exact hc.trans (congrArg some (const_cast hlen _))
      · apply constType_cast hlen
        rw [EnvMap.get_constType m₁.env ηs, hty₀, Expr.map_eq_mapHead, Expr.map_eq_mapHead,
          Expr.mapHead_comp, Expr.mapHead_comp, sigsPrefix_eq ext_s.sigs exts.sigs, square]
  · intro nl η
    rcases step.2.2.1 η with ⟨η₀, rfl⟩ | ⟨ηs, rfl, hnew⟩
    · obtain ⟨a, ha, hlen, hco⟩ := ledgerT₀.2 nl η₀
      exact ⟨a, List.mem_append_left _ ha, hlen, step.2.1.2.2.2.1 _ _ hco⟩
    · obtain ⟨a₀, ha₀, hlen₀, hco₀⟩ := ledgerS₁.2 nl ηs
      rcases List.mem_append.mp ha₀ with old | new
      · obtain ⟨_, _, η', _, _, hco', _, _⟩ := ledgerS₀.1 a₀ old
        have moved := homeB.2.2.2.1 _ _ hco'
        rw [hco₀] at moved
        have := RoleCoord.const.inj (Option.some.inj moved)
        obtain ⟨-, hn, hη⟩ := this
        subst hn
        exact (hnew η' (eq_of_heq hη)).elim
      · obtain ⟨r₀, hr₀, hs₀', hk₀, rfl⟩ := mem_axiomsOf.mp new
        obtain ⟨r'', hr'', hocc'', -, hsafe'', -⟩ := place.forward r₀ hr₀
        have hρ := rel r₀ hr₀ r'' hr'' hocc''
        have hk'' : r''.row.kind = .axiomRow := by rw [hρ.kind, hk₀]; rfl
        refine ⟨⟨r''.occ, t₀, r''.row, axiomSite y⟩,
          List.mem_append_right _ (mem_axiomsOf.mpr ⟨r'', hr'', hsafe''.trans hs₀', hk'', rfl⟩), ?_, ?_⟩
        · change r''.row.params.length = nl
          rw [hρ.params, List.length_map]
          exact hlen₀
        · change Wt₁.coord r''.occ = _
          rw [hocc'']
          exact m₁.coord _ _ hco₀

/-! ### Reserved spellings along a morphism -/

/-- The seven spellings the reserved clause reads. -/
def reservedNames : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq]

/-- The reserved clause moves along a morphism when the target table's reserved supports are the
placed source supports. -/
theorem reserved_map {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {cs ct : Capture Nat}
    (hsup : ∀ k ∈ reservedNames,
      (TWorld.chkAt Wt ct).support k = ((TWorld.chkAt Ws cs).support k).map φ)
    (src : Reserved Ws (TWorld.chkAt Ws cs)) : Reserved Wt (TWorld.chkAt Wt ct) := by
  have decor : DecorPlaced (TWorld.chkAt Ws cs) (TWorld.chkAt Wt ct) m.ρ := by
    intro ι η d hd
    change Wt.indDecor (m.ρ.apply η) = _
    rw [m.decor η]
    change Ws.indDecor η = some d at hd
    rw [hd]
    rfl
  have placed : SupportPlaced (TWorld.chkAt Ws cs) (TWorld.chkAt Wt ct) m.ρ reservedNames := by
    intro k hk o rc hs hc
    exact ⟨φ o, by rw [hsup k hk, hs]; rfl, m.coord o rc hc⟩
  have sub : ∀ names : List Lean.Name, names ⊆ reservedNames →
      SupportPlaced (TWorld.chkAt Ws cs) (TWorld.chkAt Wt ct) m.ρ names :=
    fun _ hsub k hk => placed k (hsub hk)
  have back : ∀ k ∈ reservedNames, ∀ occ, (TWorld.chkAt Wt ct).support k = some occ →
      ∃ occ₀, (TWorld.chkAt Ws cs).support k = some occ₀ ∧ occ = φ occ₀ := by
    intro k hk occ h
    rw [hsup k hk] at h
    obtain ⟨occ₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨occ₀, h₀, rfl⟩
  have natSub : natLitNames ⊆ reservedNames := by simp [natLitNames, reservedNames]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro occ h
    obtain ⟨occ₀, h₀, -⟩ := back _ (by simp [reservedNames]) occ h
    obtain ⟨natT, hnat, hlits⟩ := src.nat occ₀ h₀
    refine ⟨natT.mapHead m.ρ, litC_mapHead m.env decor placed (by simp [reservedNames]) hnat, ?_⟩
    intro k
    obtain ⟨t, ht, hty⟩ := hlits k
    exact ⟨t.mapHead m.ρ, litN_mapHead m.env decor (sub _ natSub) ht, defeq_mapHead m.env hty⟩
  · intro occ h
    obtain ⟨occ₀, h₀, -⟩ := back _ (by simp [reservedNames]) occ h
    obtain ⟨t, ht⟩ := src.zero occ₀ h₀
    exact ⟨t.mapHead m.ρ, litC_mapHead m.env decor placed (by simp [reservedNames]) ht⟩
  · intro occ h
    obtain ⟨occ₀, h₀, -⟩ := back _ (by simp [reservedNames]) occ h
    obtain ⟨t, ht⟩ := src.succ occ₀ h₀
    exact ⟨t.mapHead m.ρ, litC_mapHead m.env decor placed (by simp [reservedNames]) ht⟩
  · intro occ h
    obtain ⟨occ₀, h₀, -⟩ := back _ (by simp [reservedNames]) occ h
    obtain ⟨boolT, bt, bf, hb, ht, hf, htt, hft⟩ := src.bool occ₀ h₀
    exact ⟨boolT.mapHead m.ρ, bt.mapHead m.ρ, bf.mapHead m.ρ,
      litC_mapHead m.env decor placed (by simp [reservedNames]) hb,
      litC_mapHead m.env decor placed (by simp [reservedNames]) ht,
      litC_mapHead m.env decor placed (by simp [reservedNames]) hf,
      defeq_mapHead m.env htt, defeq_mapHead m.env hft⟩
  · intro occ rc h hc
    obtain ⟨occ₀, h₀, rfl⟩ := back _ (by simp [reservedNames]) occ h
    obtain ⟨-, hsome⟩ := onCoordinates_some h₀
    obtain ⟨rc₀, hc₀⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨ηEq, rfl, hblock⟩ := src.eq occ₀ rc₀ h₀ hc₀
    have mapped := m.coord occ₀ _ hc₀
    change Wt.coord (φ occ₀) = some rc at hc
    rw [hc] at mapped
    cases mapped
    exact ⟨m.ρ.apply ηEq, rfl, by rw [EnvMap.get_block m.env ηEq, hblock, eq_block_mapHead]⟩

/-! ### Rows of the predecessor along the receiver's prefix -/

/-- The identity relocation. -/
def Reloc.id : Reloc := ⟨_root_.id, _root_.id, _root_.id, _root_.id⟩

@[simp] theorem Reloc.id_decl : Reloc.id.decl = _root_.id := rfl
@[simp] theorem Reloc.id_name : Reloc.id.name = _root_.id := rfl
@[simp] theorem Reloc.id_node : Reloc.id.node = _root_.id := rfl
@[simp] theorem Reloc.id_level : Reloc.id.level = _root_.id := rfl

@[simp] theorem NodeView.reloc_id (cell : NodeView Nat) : NodeView.reloc Reloc.id cell = cell := by
  cases cell <;> simp [NodeView.reloc]

@[simp] theorem LevelView.reloc_id (lv : LevelView Nat) : LevelView.reloc Reloc.id lv = lv := by
  cases lv <;> simp [LevelView.reloc]

@[simp] theorem RuleView.reloc_id (rule : RuleView Nat) : RuleView.reloc Reloc.id rule = rule := by
  cases rule; rfl

@[simp] theorem KindView.reloc_id (k : KindView Nat) : KindView.reloc Reloc.id k = k := by
  have hr : RuleView.reloc Reloc.id = _root_.id := funext RuleView.reloc_id
  cases k <;> simp [KindView.reloc, hr]

@[simp] theorem IdentityView.reloc_id (i : IdentityView Nat) : IdentityView.reloc Reloc.id i = i := by
  cases i <;> simp [IdentityView.reloc]

@[simp] theorem RowReadSite.reloc_id (site : RowReadSite Nat) : RowReadSite.reloc Reloc.id site = site := by
  cases site <;> simp [RowReadSite.reloc]

theorem rowPlaced_id (a : Cells Nat) (d : RowView Nat) : RowPlaced a a Reloc.id d d where
  name := rfl
  params := by simp
  ty := rfl
  kind := by simp
  unsafeFlag := rfl
  partialFlag := rfl
  identity := by cases d.identity <;> simp
  trees := fun root _ => ⟨fun _ hc => by rw [NodeView.reloc_id]; exact hc,
    fun _ _ _ _ hlv => by rw [LevelView.reloc_id]; exact hlv⟩
  levels := fun _ _ _ _ _ hlv => by rw [LevelView.reloc_id]; exact hlv

theorem Sub.refl' : ∀ h : ModuleCut Nat, Sub h h
  | .fresh e => .fresh e
  | .fileBase e a rs => .fileBase e a rs
  | .thawBase e t f i rs => .thawBase e t f i rs
  | .push h x => .keep x (Sub.refl' h)

theorem resolveAt_capAt_mono {s t : ModuleCut Nat} (sub : Sub s t) {o : Placement} {site : ReadSite Nat}
    {n : Nat} {p : Placement} (h : resolveAt (capAt id C s o site) n = some p) :
    resolveAt (capAt id C t o site) n = some p := by
  unfold capAt at h ⊢
  rw [resolveAt_restrict] at h ⊢
  cases hq : resolveAt (C.capture o site) n with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only [Option.filter] at h ⊢
    split at h
    · rename_i hk
      cases h
      simp only [inScopeAt_mono id C sub o site _ hk, ↓reduceIte]
    · cases h

theorem supportAt_capAt_mono {s t : ModuleCut Nat} (sub : Sub s t) {o : Placement} {site : ReadSite Nat}
    {k : Lean.Name} {p : Placement} (h : supportAt (capAt id C s o site) k = some p) :
    supportAt (capAt id C t o site) k = some p := by
  unfold capAt at h ⊢
  rw [supportAt_restrict] at h ⊢
  cases hq : supportAt (C.capture o site) k with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only [Option.filter] at h ⊢
    split at h
    · rename_i hk
      cases h
      simp only [inScopeAt_mono id C sub o site _ hk, ↓reduceIte]
    · cases h

/-- A row of the predecessor reads in the extended world as before. -/
theorem rowReadsAt_keep {t₀ : ModuleCut Nat} {y : ModuleItem Nat} {Wt₀ Wt₁ : TWorld}
    (keep : WMor Wt₀ Wt₁ _root_.id) {wf₀ : EnvWF Wt₀.E} {wf₁ : EnvWF Wt₁.E} {r : PlacedRow Nat}
    (cells : InstalledCellsAgree C r) (reads : RowReadsAt id C t₀ Wt₀ wf₀ r) :
    RowReadsAt id C (t₀.push y) Wt₁ wf₁ r := by
  have hnd : r.row.params.Nodup := by
    unfold RowReadsAt RowReadsWith at reads
    obtain ⟨_, hnd, _⟩ := reads
    exact hnd
  refine rowReadsAt_placed keep (rowPlaced_id r.cells r.row) (by simpa using hnd) rfl cells cells
    (fun site _ => ?_) reads
  rw [RowReadSite.reloc_id]
  exact ⟨fun _ h => resolveAt_capAt_mono (.skip y (Sub.refl' t₀)) h,
    fun _ h => supportAt_capAt_mono (.skip y (Sub.refl' t₀)) h⟩

/-! ### X1 -/

/-- X1: along a placed step the receiver's extended cut is catalogued, coupled and ledgered. -/
theorem coupling_transported {D : TDiagramM} (place : ItemPlaced O φ x y)
    {hs₀ : D.inDom s₀} {hs₁ : D.inDom (s₀.push x)} {ht₀ : D.inDom t₀}
    (fresh : ¬ D.inDom (t₀.push y))
    {m : WMor (D.world s₀ hs₀) (D.world t₀ ht₀) φ} {m₁ : WMor (D.world _ hs₁) Wt₁ φ}
    {exts : (D.world s₀ hs₀).E.as ⟶ (D.world _ hs₁).E.as} {extt : (D.world t₀ ht₀).E.as ⟶ Wt₁.E.as}
    {addeds : List (Placement × RoleCoord (ζ := (D.world _ hs₁).ζ))}
    (homeB : BindingsExtendT (D.world s₀ hs₀) (D.world _ hs₁) exts addeds)
    (step : ExtAt m exts addeds Wt₁ extt m₁)
    (wfS₁ : EnvWF (D.world _ hs₁).E) (wfT₀ : EnvWF (D.world t₀ ht₀).E)
    (catS₀ : CatOKM s₀ (D.world s₀ hs₀)) (catS₁ : CatOKM (s₀.push x) (D.world _ hs₁))
    (catT₀ : CatOKM t₀ (D.world t₀ ht₀))
    (semS₁ : CutSemM id C (s₀.push x) (D.world _ hs₁)) (semT₀ : CutSemM id C t₀ (D.world t₀ ht₀))
    (ledgerS₀ : LedgerM C D s₀ hs₀) (ledgerS₁ : LedgerM C D (s₀.push x) hs₁)
    (ledgerT₀ : LedgerM C D t₀ ht₀)
    (rowsS : CutRowsWF id C (s₀.push x)) (rowsT : CutRowsWF id C (t₀.push y))
    (matchS : QuotCapturesMatch C ((s₀.push x).rows id))
    (capPlaced : ∀ r₀ ∈ x.rows id, ∀ tag, r₀.row.kind = .quotient tag →
      CapturePlaced C φ r₀.occ (φ r₀.occ))
    (cellsS : ∀ r ∈ x.rows id, InstalledCellsAgree C r)
    (cellsT : ∀ r ∈ (t₀.push y).rows id, InstalledCellsAgree C r)
    (params : ∀ r ∈ y.rows id, r.row.params.Nodup) (reloc : PlacedRow Nat → Reloc)
    (rel : ∀ r₀ ∈ x.rows id, ∀ r ∈ y.rows id, r.occ = φ r₀.occ →
      RowPlaced r₀.cells r.cells (reloc r₀) r₀.row r.row)
    (refs : ∀ r₀ ∈ x.rows id, ∀ r ∈ y.rows id, r.occ = φ r₀.occ →
      ∀ site, RowReadSite.InRow r₀.row site →
      RefsPlacedAt φ (reloc r₀) (capAt id C (s₀.push x) r₀.occ (.installed site))
        (capAt id C (t₀.push y) r.occ (.installed (RowReadSite.reloc (reloc r₀) site))) (RowOperand r₀)
        (RowSpelling r₀))
    (axiomSites : ∀ r₀ ∈ x.rows id, r₀.safeRecord = true → r₀.row.kind = .axiomRow →
      ∀ r ∈ y.rows id, r.occ = φ r₀.occ →
      TreePlaced (C.capture r₀.occ (axiomSite x)).cells (C.capture r.occ (axiomSite y)).cells (reloc r₀)
        r₀.row.ty ∧
      RefsPlacedAt φ (reloc r₀) (capAt id C s₀ r₀.occ (axiomSite x)) (capAt id C t₀ r.occ (axiomSite y))
        (TreeDeclOperand (C.capture r₀.occ (axiomSite x)).cells r₀.row.ty)
        (TreeSpelling (C.capture r₀.occ (axiomSite x)).cells r₀.row.ty))
    (reservedSites : ∀ o site, Demanded id C (t₀.push y) o site →
      (Demanded id C t₀ o site ∧ ∀ k ∈ reservedNames,
        (TWorld.chkAt Wt₁ (capAt id C (t₀.push y) o site)).support k =
          (TWorld.chkAt (D.world t₀ ht₀) (capAt id C t₀ o site)).support k) ∨
      (∃ o₀ site₀, Demanded id C (s₀.push x) o₀ site₀ ∧ ∀ k ∈ reservedNames,
        (TWorld.chkAt Wt₁ (capAt id C (t₀.push y) o site)).support k =
          ((TWorld.chkAt (D.world _ hs₁) (capAt id C (s₀.push x) o₀ site₀)).support k).map φ) ∨
      Reserved Wt₁ (TWorld.chkAt Wt₁ (capAt id C (t₀.push y) o site))) :
    CatOKM (t₀.push y) Wt₁ ∧ CutSemM id C (t₀.push y) Wt₁ ∧
      LedgerM C (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) (t₀.push y)
        (TDiagramM.extend_self _ _ _ _) := by
  let keep := WMor.ofPrefix step.2.1 step.2.2.2
  refine ⟨catalogue_transported step catS₁ catT₀
      (place.added_coverage C rowsS catS₀ catS₁ homeB), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ledger_placed place fresh homeB step rowsT ledgerS₀ ledgerS₁ ledgerT₀ params
      reloc rel axiomSites⟩
  · intro wf r hr hs
    rcases List.mem_append.mp hr with old | new
    · exact rowReadsAt_keep keep (cellsT r hr) (semT₀.rows wfT₀ r old hs)
    · obtain ⟨r₀, hr₀, hocc, hsafe, -⟩ := place.pair (nodup_item rowsT) new
      exact rowReadsAt_placed m₁ (rel r₀ hr₀ r new hocc) (params r new) hocc (cellsS r₀ hr₀) (cellsT r hr)
        (refs r₀ hr₀ r new hocc) (semS₁.rows wfS₁ r₀ (List.mem_append_right _ hr₀) (hsafe ▸ hs))
  · exact ctorKind_transported place homeB step catS₀ catS₁ catT₀ rowsT semS₁.ctorKind semT₀.ctorKind
  · exact quotGroups_placed place rowsT keep m₁ semT₀.quotGroups semS₁.quotGroups capPlaced
  · exact quotKind_placed place rowsS homeB step catS₀ catS₁ matchS semT₀.quotKind semS₁.quotKind
      capPlaced
  · intro o site hd
    rcases reservedSites o site hd with ⟨hd₀, hsup⟩ | ⟨o₀, site₀, hd₀, hsup⟩ | direct
    · exact reserved_map keep (fun k hk => by rw [hsup k hk, Option.map_id]; rfl) (semT₀.reserved o site hd₀)
    · exact reserved_map m₁ hsup (semS₁.reserved o₀ site₀ hd₀)
    · exact direct
  · exact propProj_placed step semS₁.propProj semT₀.propProj

end Placed

end Leap.ModuleTheory
