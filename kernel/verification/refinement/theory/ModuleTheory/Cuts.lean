module

public import LeapRefinement.EndStatement.ModuleWire
public import SessionTheory.World

/-! # Module cuts and replayed rows -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory Leap.EndStatement.ModuleWire

structure ReplayRow (H : Type) where
  address : RowAddress
  blockIndex : Nat
  memberIndex : Nat
  addressMember : BlockMember
  atReceiver : Placement
  display : H
  key : H
  installed : RowView H
  cells : Cells H

structure ReplayBlock (H : Type) where
  epoch : Nat
  importEvent : Nat
  sectionId : SectionId
  blockIndex : Nat
  groupTag : Fin 5
  rows : List (ReplayRow H)

inductive ModuleItem (H : Type) where
  | submitted (q : RecordView H)
  | replay (b : ReplayBlock H)
  /-- A record of a source presentation relocated into a virtual chain: its rows, each at the
  placement `place i` of its source row ordinal `i`. Only virtual chains have these items. -/
  | placedSubmitted (q : RecordView H) (place : Nat → Placement)

/-- A module cut: a fresh input, a base loaded from a file or thawed from a frozen input (each
carrying its rows: the acquired directory's in record order, or the producer's), and items pushed
above it. -/
inductive ModuleCut (H : Type) where
  | fresh (epoch : Nat)
  | fileBase (epoch acquisition : Nat) (rows : List (PlacedRow H))
  | thawBase (epoch thaw freeze incarnation : Nat) (rows : List (PlacedRow H))
  | push (pred : ModuleCut H) (item : ModuleItem H)

variable {H : Type}

def Cut.toModuleCut : Cut H → ModuleCut H
  | .fresh e => .fresh e
  | .snoc h q => .push (toModuleCut h) (.submitted q)

def ModuleCut.imported (pred : ModuleCut H) (blocks : List (ReplayBlock H)) : ModuleCut H :=
  blocks.foldl (fun cut block => cut.push (.replay block)) pred

/-- An acquisition remembers both the caller's byte argument and its receiver directory. -/
structure Acquisition (H : Type) where
  epoch : Nat
  event : Nat
  moduleIndex : Nat
  sectionId : SectionId
  bytes : WireBytes
  returnedTag : Provenance
  blocks : List (ReplayBlock H)

inductive ModuleHistory (H : Type) where
  | fresh (epoch : Nat)
  | submitted (pred : ModuleHistory H) (q : RecordView H)
  | imported (pred : ModuleHistory H) (a : Acquisition H)

def ModuleHistory.cut : ModuleHistory H → ModuleCut H
  | .fresh e => .fresh e
  | .submitted h q => h.cut.push (.submitted q)
  | .imported h a => h.cut.imported a.blocks

/-- An empty replay leaves the logical cut alone but still adds its acquisition to history. -/
theorem ModuleHistory.cut_imported_empty (h : ModuleHistory H) (a : Acquisition H)
    (empty : a.blocks = []) : (h.imported a).cut = h.cut := by
  simp [ModuleHistory.cut, ModuleCut.imported, empty]

def ModuleHistory.acquisitions : ModuleHistory H → List (Acquisition H)
  | .fresh _ => []
  | .submitted h _ => h.acquisitions
  | .imported h a => h.acquisitions ++ [a]

theorem ModuleHistory.acquisition_at_import (h : ModuleHistory H) (a : Acquisition H) :
    (h.imported a).acquisitions.getLast? = some a := by
  simp [ModuleHistory.acquisitions]

noncomputable def ReplayRow.placed (index : H → Nat) (r : ReplayRow H) : Option (PlacedRow H) :=
  (decodeName index r.cells r.key).map fun key =>
    ⟨key, r.atReceiver, r.installed, r.cells, decide r.installed.Safe⟩

noncomputable def ModuleItem.rows (index : H → Nat) : ModuleItem H → List (PlacedRow H)
  | .submitted q => q.placed index
  | .replay b => b.rows.filterMap (ReplayRow.placed index)
  | .placedSubmitted q place => (q.placed index).map fun r => { r with occ := place r.occ.rowInBlock }

noncomputable def ModuleCut.rows (index : H → Nat) : ModuleCut H → List (PlacedRow H)
  | .fresh _ => []
  | .fileBase _ _ rs => rs
  | .thawBase _ _ _ _ rs => rs
  | .push h x => h.rows index ++ x.rows index

noncomputable def ModuleCut.safeOccs (index : H → Nat) (h : ModuleCut H) : List Placement :=
  ((h.rows index).filter (·.safeRecord)).map (·.occ)

inductive Sub : ModuleCut H → ModuleCut H → Prop where
  | fresh (e : Nat) : Sub (.fresh e) (.fresh e)
  | fileBase (e a : Nat) (rs : List (PlacedRow H)) : Sub (.fileBase e a rs) (.fileBase e a rs)
  | thawBase (e t f i : Nat) (rs : List (PlacedRow H)) :
      Sub (.thawBase e t f i rs) (.thawBase e t f i rs)
  | skip {s t : ModuleCut H} (x : ModuleItem H) : Sub s t → Sub s (t.push x)
  | keep {s t : ModuleCut H} (x : ModuleItem H) : Sub s t → Sub (s.push x) (t.push x)

theorem Sub.rows_subset {s t : ModuleCut H} (h : Sub s t) (index : H → Nat) :
    s.rows index ⊆ t.rows index := by
  intro r hr
  induction h with
  | fresh _ => exact hr
  | fileBase _ _ _ => exact hr
  | thawBase _ _ _ _ _ => exact hr
  | skip _ _ ih => exact List.mem_append_left _ (ih hr)
  | keep _ _ ih =>
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (ih hr)
    · exact List.mem_append_right _ hr

@[simp] theorem toModuleCut_rows (index : H → Nat) (h : Cut H) :
    (Cut.toModuleCut h).rows index = h.rows index := by
  induction h with
  | fresh _ => rfl
  | snoc _ _ ih => simp only [Cut.toModuleCut, ModuleCut.rows, ModuleItem.rows, Cut.rows, ih]

structure Origins (H : Type) where
  OrgRec : Type
  orgRec : ModuleItem H → OrgRec
  home₀ : OrgRec → ModuleCut H
  homeItem : OrgRec → ModuleItem H
  home_self : ∀ κ, orgRec (homeItem κ) = κ
  org : Placement → Placement

def Origins.home₁ (O : Origins H) (κ : O.OrgRec) : ModuleCut H :=
  (O.home₀ κ).push (O.homeItem κ)

def OrgInj (index : H → Nat) (O : Origins H) (h : ModuleCut H) : Prop :=
  Set.InjOn O.org {o | o ∈ (h.rows index).map (·.occ)}

def OriginEmbedding (index : H → Nat) (O : Origins H) (s t : ModuleCut H)
    (φ : Placement → Placement) : Prop :=
  ∀ o ∈ (s.rows index).map (·.occ), φ o ∈ (t.rows index).map (·.occ) ∧ O.org (φ o) = O.org o

theorem OriginEmbedding.of_origins (index : H → Nat) {O : Origins H} {s t : ModuleCut H}
    (covered : ∀ o ∈ (s.rows index).map (·.occ),
      ∃ o' ∈ (t.rows index).map (·.occ), O.org o' = O.org o) :
    ∃ φ, OriginEmbedding index O s t φ := by
  classical
  let φ (o : Placement) := if ho : o ∈ (s.rows index).map (·.occ) then
    Classical.choose (covered o ho) else o
  refine ⟨φ, ?_⟩
  intro o ho
  simpa only [φ, dite_eq_left ho] using Classical.choose_spec (covered o ho)

theorem OriginEmbedding.comp (index : H → Nat) {O : Origins H} {s t u : ModuleCut H}
    {φ ψ : Placement → Placement}
    (g : OriginEmbedding index O t u ψ) (f : OriginEmbedding index O s t φ) :
    OriginEmbedding index O s u (ψ ∘ φ) := by
  intro o ho
  obtain ⟨ht, htOrg⟩ := f o ho
  obtain ⟨hu, huOrg⟩ := g (φ o) ht
  exact ⟨hu, huOrg.trans htOrg⟩

theorem OriginEmbedding.unique (index : H → Nat) {O : Origins H} {s t : ModuleCut H}
    (ht : OrgInj index O t) {φ ψ : Placement → Placement}
    (hφ : OriginEmbedding index O s t φ) (hψ : OriginEmbedding index O s t ψ) :
    ∀ o ∈ (s.rows index).map (·.occ), φ o = ψ o := by
  intro o ho
  obtain ⟨hmφ, heφ⟩ := hφ o ho
  obtain ⟨hmψ, heψ⟩ := hψ o ho
  exact ht hmφ hmψ (heφ.trans heψ.symm)

end Leap.ModuleTheory
