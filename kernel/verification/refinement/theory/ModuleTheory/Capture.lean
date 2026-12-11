module

public import ModuleTheory.Cuts

/-! # Lookup in a captured module view -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory Leap.EndStatement.ModuleWire

inductive CapKey where
  | physical (key : Lean.Name)
  | qualified (address : RowAddress)
  deriving DecidableEq

structure ScopeRow (H : Type) where
  key : H
  occurrence : Placement
  effective : RowView H
  underlying : RowView H

structure Capture (H : Type) where
  cells : Cells H
  operandKey : H → Option CapKey
  designated : Lean.Name → Option CapKey
  row : CapKey → Option (ScopeRow H)
  visible : CapKey → Bool
  permits : Placement → Bool

variable {H : Type}

def available (c : Capture H) (k : CapKey) (o : Placement) : Prop :=
  ∃ r, c.row k = some r ∧ r.occurrence = o ∧ c.visible k ∧ c.permits o

def capturedRow (c : Capture H) (k : CapKey) : Option Placement :=
  (c.row k).bind fun row =>
    if c.visible k && c.permits row.occurrence then some row.occurrence else none

def resolveAt (c : Capture H) (n : H) : Option Placement :=
  (c.operandKey n).bind (capturedRow c)

def supportAt (c : Capture H) (s : Lean.Name) : Option Placement :=
  (c.designated s).bind (capturedRow c)

private theorem capturedRow_graph (c : Capture H) (k : CapKey) (o : Placement) :
    capturedRow c k = some o ↔ available c k o := by
  simp only [capturedRow, available, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨row, hRow, h⟩
    split at h
    · rename_i access
      obtain rfl := Option.some.inj h
      exact ⟨row, hRow, rfl, by simpa only [Bool.and_eq_true] using access⟩
    · cases h
  · rintro ⟨row, hRow, rfl, visible, permitted⟩
    exact ⟨row, hRow, by simp [visible, permitted]⟩

theorem resolveAt_graph (c : Capture H) (n : H) (o : Placement) :
    resolveAt c n = some o ↔ ∃ k, c.operandKey n = some k ∧ available c k o := by
  simp [resolveAt, Option.bind_eq_some_iff, capturedRow_graph]

theorem supportAt_graph (c : Capture H) (s : Lean.Name) (o : Placement) :
    supportAt c s = some o ↔ ∃ k, c.designated s = some k ∧ available c k o := by
  simp [supportAt, Option.bind_eq_some_iff, capturedRow_graph]

def Capture.restrict (c : Capture H) (keep : Placement → Bool) : Capture H :=
  { c with row := fun k => (c.row k).filter fun r => keep r.occurrence }

private theorem capturedRow_restrict (c : Capture H) (keep : Placement → Bool) (k : CapKey) :
    capturedRow (c.restrict keep) k = (capturedRow c k).filter keep := by
  unfold capturedRow Capture.restrict
  cases h : c.row k with
  | none => simp [h]
  | some row =>
    cases hk : keep row.occurrence <;>
      cases hv : c.visible k <;>
      cases hp : c.permits row.occurrence <;>
      simp [h, Option.filter, hk, hp]

theorem resolveAt_restrict (c : Capture H) (keep : Placement → Bool) (n : H) :
    resolveAt (c.restrict keep) n = (resolveAt c n).filter keep := by
  unfold resolveAt
  change (c.operandKey n).bind (capturedRow (c.restrict keep)) = _
  cases c.operandKey n with
  | none => rfl
  | some k => exact capturedRow_restrict c keep k

theorem supportAt_restrict (c : Capture H) (keep : Placement → Bool) (s : Lean.Name) :
    supportAt (c.restrict keep) s = (supportAt c s).filter keep := by
  unfold supportAt
  change (c.designated s).bind (capturedRow (c.restrict keep)) = _
  cases c.designated s with
  | none => rfl
  | some k => exact capturedRow_restrict c keep k

theorem capture_keep (c : Capture H) (small large : Placement → Bool)
    (sub : ∀ o, small o → large o) (operands : List H) (spellings : List Lean.Name)
    (refs : ∀ n ∈ operands, ∀ o, resolveAt c n = some o → small o)
    (support : ∀ s ∈ spellings, ∀ o, supportAt c s = some o → small o) :
    (∀ n ∈ operands, resolveAt (c.restrict small) n = resolveAt (c.restrict large) n) ∧
    (∀ s ∈ spellings, supportAt (c.restrict small) s = supportAt (c.restrict large) s) := by
  constructor
  · intro n hn
    rw [resolveAt_restrict, resolveAt_restrict]
    cases h : resolveAt c n with
    | none => rfl
    | some o =>
      have ho := refs n hn o h
      simp [Option.filter, ho, sub o ho]
  · intro s hs
    rw [supportAt_restrict, supportAt_restrict]
    cases h : supportAt c s with
    | none => rfl
    | some o =>
      have ho := support s hs o h
      simp [Option.filter, ho, sub o ho]

def TWorld.pubAt (W : TWorld) (c : Capture H) : BindingTable H W.E W.pre where
  resolve := resolveAt c
  coord := W.coord
  indDecor := W.indDecor
  coordInj := W.coordInj
  seedPriv := W.seedPriv
  support := supportAt c

def TWorld.chkAt (W : TWorld) (c : Capture H) : BindingTable H W.E W.pre :=
  { TWorld.pubAt W c with
    resolve := fun s => onCoordinates W.coord (resolveAt c s)
    support := fun k => onCoordinates W.coord (supportAt c k) }

end Leap.ModuleTheory
