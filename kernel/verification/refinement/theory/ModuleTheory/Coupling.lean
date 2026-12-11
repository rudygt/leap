module

public import ModuleTheory.Capture
public import ModuleTheory.Quotients
public import ModuleTheory.Placement

/-! # Well-formed module cuts and their captured readings -/

@[expose] public section

namespace Leap.ModuleTheory

open Metalean Metalean.Checker.Value Leap.SessionTheory Leap.EndStatement

/-- An operand read while checking a submission or at a public query. Package
sites carry the index of the actual stage and of the operand in that stage. -/
inductive ReadSite (H : Type) where
  | submittedSignature (slot : Nat)
  | submittedValue (slot : Nat)
  | package (stage operand : Nat)
  | installed (field : RowReadSite H)
  | queryOperand (slot : Nat)
  | queryAnswer (slot : Nat)

/-- The distinct read sites of a submitted or retained inductive block. -/
inductive ModuleBlockSite where
  | formerSignature (former : Nat)
  | ctorSignature (former ctor : Nat)
  | ctorFamily (former ctor : Nat)
  | primaryNames
  | discovery
  | discoveryFamily
  | discoveryGuard
  | presentation
  | recursorOwner (member : Nat)
  | recursorSignature (member : Nat)
  | ruleCtor (member rule : Nat)
  | ruleStage (member rule : Nat)
  | ruleCompleted (member rule : Nat)

/-- The history records the exact capture of each block read. The slot graph
relates the tested keys to their public occurrences or private allocation
ordinals. Raw spelling lookup records the guard's name-map observation. -/
structure ModuleBlockSites (H : Type) where
  read : ModuleBlockSite → Placement × ReadSite H
  roleSlot : ModuleBlockSite → H → Option (Placement ⊕ Nat)
  rawSpelling : ModuleBlockSite → Lean.Name → Option H

/-- The name inspected by the quotient display check in the introducing view. -/
structure QuotDisplay (H : Type) where
  input : H
  display : H
  root : Bool
  cells : Cells H

/-- The lookup keys and read sites recorded by one history and source assignment.
Passing to a predecessor restricts the domain of these data. -/
structure CaptureData (H : Type) where
  key : Placement → CapKey
  qualifiedReplay : ReplayBlock H → Bool
  capture : Placement → ReadSite H → Capture H
  captureKey : ∀ o site k row, (capture o site).row k = some row → key row.occurrence = k
  provisional : Placement → Nat → Nat → Placement → Bool
  entryDemand : ModuleCut H → Placement → ReadSite H → Prop
  blockSites : Placement → ModuleBlockSites H
  quotDisplay : Placement → Option (QuotDisplay H)
  quotient : Placement → QuotCapture
  /-- The introducing cut and read site of each inherited axiom row of a base. -/
  baseAxiomSite : ModuleCut H → Placement → ModuleCut H × ReadSite H

variable {H : Type}

/-- Which installed structural fields are read for a row of this kind. -/
def RowReadSite.InRow (d : RowView H) : RowReadSite H → Prop
  | .signature => True
  | .value => match d.kind with | .definition .. => True | _ => False
  | .formerCtor j => match d.kind with | .former _ _ ctors .. => j < ctors.length | _ => False
  | .formerLevel => match d.kind with | .former .. => True | _ => False
  | .owner => match d.kind with | .ctor .. | .recursor .. => True | _ => False
  | .ruleCtor rule | .ruleRhs rule =>
    match d.kind with | .recursor _ _ _ _ rules .. => rule ∈ rules | _ => False

/-- The cut needs installed fields of its retained rows and the entry, package
and query sites assigned to it by the history. -/
noncomputable def Demanded (index : H → Nat) (C : CaptureData H) (h : ModuleCut H)
    (o : Placement) : ReadSite H → Prop
  | .installed site => ∃ r ∈ h.rows index, r.occ = o ∧ RowReadSite.InRow r.row site
  | site => C.entryDemand h o site

theorem Demanded.installed_mono (index : H → Nat) (C : CaptureData H) {s t : ModuleCut H}
    (sub : Sub s t) {o : Placement} {site : RowReadSite H}
    (demanded : Demanded index C s o (.installed site)) : Demanded index C t o (.installed site) := by
  obtain ⟨r, hr, ho, hs⟩ := demanded
  exact ⟨r, sub.rows_subset index hr, ho, hs⟩

noncomputable def inScopeAt (index : H → Nat) (C : CaptureData H) (h : ModuleCut H)
    (o : Placement) (site : ReadSite H) (p : Placement) : Bool :=
  ((h.rows index).map (·.occ)).contains p ||
    match site with
    | .package stage operand => C.provisional o stage operand p
    | _ => false

noncomputable def capAt (index : H → Nat) (C : CaptureData H) (h : ModuleCut H)
    (o : Placement) (site : ReadSite H) : Capture H :=
  (C.capture o site).restrict (inScopeAt index C h o site)

theorem inScopeAt_mono (index : H → Nat) (C : CaptureData H) {s t : ModuleCut H}
    (sub : Sub s t) (o : Placement) (site : ReadSite H) (p : Placement)
    (hp : inScopeAt index C s o site p) : inScopeAt index C t o site p := by
  simp only [inScopeAt, Bool.or_eq_true, List.contains_iff_mem] at hp ⊢
  rcases hp with h | provisional
  · obtain ⟨r, hr, ho⟩ := List.mem_map.mp h
    exact .inl (List.mem_map.mpr ⟨r, sub.rows_subset index hr, ho⟩)
  · exact .inr provisional

theorem capAt_keep (index : H → Nat) (C : CaptureData H) {small large : ModuleCut H}
    (sub : Sub small large) (o : Placement) (site : ReadSite H)
    (operands : List H) (spellings : List Lean.Name)
    (refs : ∀ n ∈ operands, ∀ p, resolveAt (C.capture o site) n = some p →
      inScopeAt index C small o site p)
    (support : ∀ s ∈ spellings, ∀ p, supportAt (C.capture o site) s = some p →
      inScopeAt index C small o site p) :
    (∀ n ∈ operands, resolveAt (capAt index C small o site) n =
      resolveAt (capAt index C large o site) n) ∧
    (∀ s ∈ spellings, supportAt (capAt index C small o site) s =
      supportAt (capAt index C large o site) s) :=
  capture_keep (C.capture o site) _ _ (inScopeAt_mono index C sub o site) operands spellings refs support

def quotCaptureTag : KQuotKind → String
  | .type => "type"
  | .mk => "ctor"
  | .lift => "lift"
  | .ind => "ind"

/-- The quotient capture of every retained quotient row, in cut order. -/
noncomputable def ModuleCut.quotCaptures (index : H → Nat) (C : CaptureData H)
    (h : ModuleCut H) : List QuotCapture :=
  (h.rows index).filterMap fun r =>
    match r.row.kind with
    | .quotient _ => some (C.quotient r.occ)
    | _ => none

theorem ModuleCut.quotCaptures_subset (index : H → Nat) (C : CaptureData H)
    {s t : ModuleCut H} (sub : Sub s t) :
    s.quotCaptures index C ⊆ t.quotCaptures index C := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_filterMap.mp hq
  exact List.mem_filterMap.mpr ⟨r, sub.rows_subset index hr, hq⟩

def QuotUniqueAt (index : H → Nat) (C : CaptureData H) (h : ModuleCut H) : Prop :=
  QuotUnique (h.quotCaptures index C)

theorem QuotUniqueAt.of_sub (index : H → Nat) (C : CaptureData H) {s t : ModuleCut H}
    (sub : Sub s t) (ht : QuotUniqueAt index C t) : QuotUniqueAt index C s := by
  intro c hc d hd o hk hf hf'
  have keep := ModuleCut.quotCaptures_subset index C sub
  exact ht c (keep hc) d (keep hd) o hk hf hf'

/-- The check decodes the recorded display, while the installed single-row
shape keeps the actual key used by the introduction. -/
def QuotDisplayOK (index : H → Nat) (d : QuotDisplay H) (name : H)
    (kind : Export.QuotKind) : Prop :=
  d.input = name ∧ (d.root = false → d.display = name) ∧
    NameDenotes index d.cells.key d.display (quotName kind)

/-- The display check attached to an accepted physical quotient submission. -/
def QuotDisplayAt (index : H → Nat) (C : CaptureData H) (q : RecordView H)
    (sig : SignatureView H) (kind : Export.QuotKind) : Prop :=
  ∃ display, C.quotDisplay ⟨q.epoch, q.eventIdx, 0⟩ = some display ∧
    QuotDisplayOK index display sig.name kind

def ModuleRecordShape (index : H → Nat) (q : RecordView H) : Prop :=
  match q.submittedSafe, q.submitted with
  | true, .quotient sig kind => SingleRowShape index q sig (· = .quotient (quotTag kind))
  | _, _ => RecordShape index q

def ItemLookupKeys (index : H → Nat) (C : CaptureData H) : ModuleItem H → Prop
  | .submitted q => ∀ r ∈ q.placed index, C.key r.occ = .physical r.name
  | .replay b => ∀ raw ∈ b.rows, ∀ r, raw.placed index = some r →
      C.key r.occ = if C.qualifiedReplay b then .qualified raw.address else .physical r.name
  | .placedSubmitted q place => ∀ r ∈ (ModuleItem.placedSubmitted q place).rows index,
      C.key r.occ = .physical r.name

def CutRowsWF (index : H → Nat) (C : CaptureData H) (h : ModuleCut H) : Prop :=
  ((h.rows index).map (·.occ)).Nodup ∧
  ((h.rows index).map fun r => C.key r.occ).Nodup

def QuotCapturesMatch (C : CaptureData H) (rs : List (PlacedRow H)) : Prop :=
  ∀ r ∈ rs, ∀ tag, r.row.kind = .quotient tag →
    (C.quotient r.occ).row = r.occ ∧ quotCaptureTag (C.quotient r.occ).kind = tag

/-- The captures of the installed fields a row reads are in the row's own cells. -/
def InstalledCellsMatch (C : CaptureData H) (r : PlacedRow H) : Prop :=
  ∀ site, RowReadSite.InRow r.row site → (C.capture r.occ (.installed site)).cells = r.cells

/-- `b` agrees with `a` on what a reading below the roots reads in `a`: the node cells below the
term roots, the level cells below the level operands of those nodes, and the level cells below the
level roots, as optional lookups. -/
def CellsAgreeBelow (a b : Cells Nat) (roots levelRoots : List Nat) : Prop :=
  (∀ root ∈ roots, ∀ i, Below a.node NodeView.children root i → b.node i = a.node i) ∧
  (∀ root ∈ roots, ∀ i cell, Below a.node NodeView.children root i → a.node i = some cell →
    ∀ u ∈ NodeView.levels cell, ∀ v, Below a.level LevelView.children u v → b.level v = a.level v) ∧
  (∀ root ∈ levelRoots, ∀ v, Below a.level LevelView.children root v → b.level v = a.level v)

/-- The captures of the installed fields a row reads agree with the row's own cells on what the
row's trees and levels read: every installed site agrees at all roots of the row, the retained body
identity included, not only at the roots that site reads. -/
def InstalledCellsAgree (C : CaptureData Nat) (r : PlacedRow Nat) : Prop :=
  ∀ site, RowReadSite.InRow r.row site →
    CellsAgreeBelow r.cells (C.capture r.occ (.installed site)).cells (RowView.termRoots r.row)
      (RowView.levelRoots r.row)

theorem InstalledCellsMatch.agree {C : CaptureData Nat} {r : PlacedRow Nat}
    (h : InstalledCellsMatch C r) : InstalledCellsAgree C r := by
  intro site hs
  rw [h site hs]
  exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Every quotient-kind row is the row of a safe record: quotient rows are only ever produced
safe. -/
def QuotRowsSafe (rs : List (PlacedRow H)) : Prop :=
  ∀ r ∈ rs, ∀ tag, r.row.kind = .quotient tag → r.safeRecord = true

/-- A well-formed cut over numeric slots read at their own index (`id`): cell agreement follows the
slots themselves, so the cut is stated for identity indexing only. -/
inductive CutWF (C : CaptureData Nat) : ModuleCut Nat → Prop
  | fresh (epoch : Nat) : CutWF C (.fresh epoch)
  /-- A file base: its rows sit at the acquisition's placements in record order, under their
  physical names. That they are the decoded records of the acquired bytes is the refinement's
  equation where the cut is built. Its rows' captures agree with their cells on what the rows read;
  exact equality may be supplied where the producer has it. -/
  | fileBase {epoch acquisition : Nat} {rs : List (PlacedRow Nat)} :
      CutRowsWF id C (.fileBase epoch acquisition rs) →
      (∀ j (hj : j < rs.length), rs[j].occ = ⟨epoch, acquisition, j⟩) →
      (∀ r ∈ rs, C.key r.occ = .physical r.name) →
      QuotCapturesMatch C rs →
      QuotRowsSafe rs →
      (∀ r ∈ rs, InstalledCellsAgree C r) →
      CutWF C (.fileBase epoch acquisition rs)
  /-- A thaw: exactly the rows of its producer's well-formed cut, at the producer's placements. -/
  | thawBase {epoch thaw freeze incarnation : Nat} {rs : List (PlacedRow Nat)} {w : ModuleCut Nat} :
      CutWF C w → w.rows id = rs →
      CutWF C (.thawBase epoch thaw freeze incarnation rs)
  | submitted {h : ModuleCut Nat} {q : RecordView Nat} :
      CutWF C h →
      CutRowsWF id C (h.push (.submitted q)) →
      ItemLookupKeys id C (.submitted q) →
      (q.placed id).length = q.rows.length →
      CellsLe q.before q.after →
      (∀ r ∈ h.rows id, CellsLe r.cells q.before) →
      ModuleRecordShape id q →
      QuotCapturesMatch C (q.placed id) →
      QuotRowsSafe (q.placed id) →
      (∀ r ∈ q.placed id, InstalledCellsMatch C r) →
      CutWF C (h.push (.submitted q))
  /-- A relocated record of a virtual chain: the conditions of a submitted record, on its rows at
  their given placements, with captures agreeing with the rows' cells on what the rows read; exact
  equality may be supplied where the producer has it. -/
  | placedSubmitted {h : ModuleCut Nat} {q : RecordView Nat} {place : Nat → Placement} :
      CutWF C h →
      CutRowsWF id C (h.push (.placedSubmitted q place)) →
      ItemLookupKeys id C (.placedSubmitted q place) →
      (q.placed id).length = q.rows.length →
      CellsLe q.before q.after →
      (∀ r ∈ h.rows id, CellsLe r.cells q.before) →
      ModuleRecordShape id q →
      QuotCapturesMatch C ((ModuleItem.placedSubmitted q place).rows id) →
      QuotRowsSafe ((ModuleItem.placedSubmitted q place).rows id) →
      (∀ r ∈ (ModuleItem.placedSubmitted q place).rows id, InstalledCellsAgree C r) →
      CutWF C (h.push (.placedSubmitted q place))
  /-- A replayed block, with captures agreeing with its rows' cells on what the rows read; exact
  equality may be supplied where the producer has it. -/
  | replay {h : ModuleCut Nat} {b : ReplayBlock Nat} :
      CutWF C h →
      CutRowsWF id C (h.push (.replay b)) →
      ItemLookupKeys id C (.replay b) →
      ((ModuleItem.replay b).rows id).length = b.rows.length →
      QuotCapturesMatch C ((ModuleItem.replay b).rows id) →
      QuotRowsSafe ((ModuleItem.replay b).rows id) →
      (∀ r ∈ (ModuleItem.replay b).rows id, InstalledCellsAgree C r) →
      CutWF C (h.push (.replay b))

def TWorld.logicalAt (W : TWorld) (wf : EnvWF W.E) (c : Capture H)
    (ps : List H) (nd : ps.Nodup) : LogicalWorld H :=
  ⟨W.ζ, W.E, wf, W.pre, TWorld.chkAt W c, c.cells.node, c.cells.level, ps, nd, false, false⟩

noncomputable def RowReadsAt (index : H → Nat) (C : CaptureData H) (h : ModuleCut H)
    (W : TWorld) (wf : EnvWF W.E) (r : PlacedRow H) : Prop :=
  let atField := fun site => capAt index C h r.occ (.installed site)
  let L := TWorld.logicalAt W wf (atField .signature) List.nil .nil
  let field : RowReadSite H → RowFieldWorld L := fun site =>
    let c := atField site
    ⟨TWorld.chkAt W c, c.cells.node, c.cells.level⟩
  RowReadsWith index L field r.row r.occ

structure CutSemM (index : H → Nat) (C : CaptureData H) (h : ModuleCut H) (W : TWorld) : Prop where
  rows : ∀ (wf : EnvWF W.E) (r : PlacedRow H), r ∈ h.rows index → r.safeRecord = true →
    RowReadsAt index C h W wf r
  ctorKind : ∀ (r : PlacedRow H) {ι} (η : Head W.ζ (.inductive ι)) s c, r ∈ h.rows index →
    W.coord r.occ = some (.ctor η s c) → ∃ parent np nf, r.row.kind = .ctor parent np nf
  quotGroups : QuotGroups (h.quotCaptures index C) W
  quotKind : ModuleTheory.quotKind (h.quotCaptures index C) W
  reserved : ∀ o site, Demanded index C h o site → Reserved W (TWorld.chkAt W (capAt index C h o site))
  propProj : PropProjMotiveOKStable W.E W.pre W.indDecor

/-- Every row of a well-formed cut has installed captures agreeing with its own cells on what it
reads. -/
theorem CutWF.cellsAgree {C : CaptureData Nat} {h : ModuleCut Nat}
    (wf : CutWF C h) : ∀ r ∈ h.rows id, InstalledCellsAgree C r := by
  induction wf with
  | fresh => intro r hr; cases hr
  | fileBase _ _ _ _ _ cells => exact cells
  | thawBase _ heq ih => intro r hr; rw [← heq] at hr; exact ih r hr
  | submitted _ _ _ _ _ _ _ _ _ cells ih =>
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact ih r old
    · exact (cells r new).agree
  | placedSubmitted _ _ _ _ _ _ _ _ _ cells ih | replay _ _ _ _ _ _ cells ih =>
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact ih r old
    · exact cells r new

/-- The new role of the quotient member captured at `o` is vacant in the receiver: no placement holds
the role of its kind at the image of its family's head. -/
def MemberVacant (C : CaptureData Nat) (o : Placement) {Ws Wt : TWorld} {φ : Placement → Placement}
    (m : WMor Ws Wt φ) : Prop :=
  ∀ (ηQ : Head Ws.ζ .quot) (family : Placement), (C.quotient o).kind ≠ .type →
    (C.quotient o).family = some family → Ws.coord family = some (.quotTy ηQ) →
    ∀ p, Wt.coord p ≠ some (quotRole (C.quotient o).kind (m.ρ.apply ηQ))

end Leap.ModuleTheory
