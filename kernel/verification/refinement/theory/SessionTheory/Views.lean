module

public import Metalean.Export.Flags

/-!
# Pure cell views, submissions, cuts and placements

The finite cell readings of a scope over a slot type `H`, the submitted and installed
declaration views, history cuts, row placements and the catalogue lookups
(`session-interface.md`, "Pure cell views", "Submissions and installed rows", "Cuts, names and
the observer").
-/

@[expose] public section

namespace Leap.SessionTheory

inductive LevelView (H : Type) where
  | zero
  | param (name : H)
  | succ (u : H)
  | max (u v : H)
  | imax (u v : H)

inductive NodeView (H : Type) where
  | bound (index : Nat)
  | free (id : H)
  | sort (level : H)
  | const (name : H) (levels : List H)
  | app (fn arg : H)
  | lam (domain body : H)
  | pi (domain body : H)
  | letE (type value body : H)
  | proj (owner : H) (field : Nat) (subject : H)
  | natLit (value : Nat)
  | strLit (text : String)

inductive KeyView (H : Type) where
  | root
  | str (parent : H) (component : String)
  | num (parent : H) (component : Nat)

structure Cells (H : Type) where
  nameCount : Nat
  levelCount : Nat
  nodeCount : Nat
  key : Nat → Option (KeyView H)
  level : Nat → Option (LevelView H)
  node : Nat → Option (NodeView H)

structure SignatureView (H : Type) where
  name : H
  params : List H
  ty : H

structure RuleView (H : Type) where
  ctor : H
  nfields : Nat
  rhs : H

inductive IdentityView (H : Type) where
  | body (v : H) (theoremTag : Bool)
  | theoremHash (fingerprint : Nat)
  | former (params indices : Nat) (ctors all : List H) (nested : Nat)
      (recursive reflexive unsafeFlag : Bool)
  | ctor (parent : H) (params fields : Nat) (unsafeFlag : Bool)

inductive KindView (H : Type) where
  | axiomRow
  | definition (value : H) (hints : Metalean.Export.Hints)
  | opaqueRow
  | former (params indices : Nat) (ctors : List H) (recursive reflexive : Bool)
      (nested : Nat) (all : List H) (resultLevel indexLevel : H)
  | ctor (parent : H) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List (RuleView H))
      (k : Bool) (parent : H)
  | quotient (tag : String)

structure RowView (H : Type) extends SignatureView H where
  kind : KindView H
  unsafeFlag : Bool
  partialFlag : Bool
  identity : Option (IdentityView H)

structure SubmittedCtor (H : Type) where
  sig : SignatureView H
  fields : Nat
  unsafeFlag : Bool

structure SubmittedFormer (H : Type) where
  sig : SignatureView H
  indices : Nat
  constructors : List (SubmittedCtor H)
  unsafeFlag : Bool

structure SubmittedDef (H : Type) where
  sig : SignatureView H
  value : H
  hints : Metalean.Export.Hints

inductive DeclView (H : Type) where
  | axiomRow (sig : SignatureView H) (unsafeFlag : Bool)
  | definition (d : SubmittedDef H) (safety : Metalean.Export.Safety)
  | theoremRow (sig : SignatureView H) (value : H)
  | opaqueRow (sig : SignatureView H) (value : H) (unsafeFlag : Bool)
  | block (params : Nat) (types : List (SubmittedFormer H))
  | quotient (sig : SignatureView H) (kind : Metalean.Export.QuotKind)
  | mutualDefs (defs : List (SubmittedDef H)) (safety : Metalean.Export.Safety)

structure RecordView (H : Type) where
  epoch : Nat
  eventIdx : Nat
  submitted : DeclView H
  before : Cells H
  expectedNames : List H
  submittedSafe : Bool
  rows : List (H × RowView H)
  removed : List H
  after : Cells H

inductive Cut (H : Type) where
  | fresh (epoch : Nat)
  | snoc (pred : Cut H) (q : RecordView H)

structure Placement where
  epoch : Nat
  eventIdx : Nat
  rowInBlock : Nat
  deriving DecidableEq

structure NamedPlacement where
  name : Lean.Name
  occurrence : Placement
  safe : Bool

def atName (rows : List NamedPlacement) (n : Lean.Name) : Option Placement :=
  (rows.find? (fun r => r.name == n)).map NamedPlacement.occurrence

def resolveAt {H : Type} (rows : List NamedPlacement) (decode : H → Option Lean.Name)
    (slot : H) : Option Placement :=
  (decode slot).bind (atName rows)

def supportAt (rows : List NamedPlacement) (spellings : List Lean.Name)
    (n : Lean.Name) : Option Placement :=
  if n ∈ spellings then atName rows n else none

def onCoordinates {α : Type} (coord : Placement → Option α)
    (o : Option Placement) : Option Placement :=
  o.bind fun p => if (coord p).isSome then some p else none

theorem onCoordinates_bind {α : Type} (coord : Placement → Option α)
    (o : Option Placement) :
    (onCoordinates coord o).bind coord = o.bind coord := by
  cases o with
  | none => rfl
  | some p =>
    cases h : coord p <;> simp [onCoordinates, h]

end Leap.SessionTheory
