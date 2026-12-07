module

public import LeapRefinement.EndStatement.ModuleWire
public import SessionTheory.Views

/-!
# Views of decoded section records

`ideas/kernel-soundness/module-interface.md`, "Source and overlap equations": a decoded section record as the row,
level and node views a source projects (`encRows`), given the handle each wire reference stands for.
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open ModuleWire Leap.SessionTheory

/-- Little-endian base-2^32 natural value of wire limbs. -/
def wireNatVal (limbs : List Nat) : Nat :=
  limbs.foldr (fun d rest => d + 4294967296 * rest) 0

def wireHintView : DefHint → Metalean.Export.Hints
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular p => .regular p

def wireQuotTag : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

def wireLevelView (rN rL : WireRow → Nat) : LevelRec → LevelView Nat
  | .zero => .zero
  | .param r => .param (rN r)
  | .succ r => .succ (rL r)
  | .max a b => .max (rL a) (rL b)
  | .imax a b => .imax (rL a) (rL b)

def wireNodeView (rD rL rT : WireRow → Nat) : TermRec → NodeView Nat
  | .bound n => .bound n
  | .sort u => .sort (rL u)
  | .const c us => .const (rD c) (us.map rL)
  | .app f a => .app (rT f) (rT a)
  | .lam d b => .lam (rT d) (rT b)
  | .pi d b => .pi (rT d) (rT b)
  | .letE t v b => .letE (rT t) (rT v) (rT b)
  | .proj n i s => .proj (rD n) i (rT s)
  | .natLit limbs => .natLit (wireNatVal limbs)
  | .strLit s => .strLit s

def wireRuleView (rD rT : WireRow → Nat) (rule : RuleRec) : RuleView Nat :=
  ⟨rD rule.ctor, rule.fields, rT rule.rhs⟩

def wireKindView (rD rL rT : WireRow → Nat) : KindRec → KindView Nat
  | .axiom => .axiomRow
  | .definition body hint => .definition (rT body) (wireHintView hint)
  | .opaque => .opaqueRow
  | .inductive np ni ctors rec refl nested all res idx =>
    .former np ni (ctors.map rD) rec refl nested (all.map rD) (rL res) (rL idx)
  | .ctor owner np nf => .ctor (rD owner) np nf
  | .recursor np ni nm nn k owner rules =>
    .recursor np ni nm nn (rules.map (wireRuleView rD rT)) k (rD owner)
  | .quotient q => .quotient (wireQuotTag q)

def wireIdentityView (rD rT : WireRow → Nat) : IdentityRec → Option (IdentityView Nat)
  | .absent => none
  | .opaqueBody body => some (.body (rT body) false)
  | .theoremFingerprint fp => some (.theoremHash fp)
  | .former np ni ctors all nested rec refl uns =>
    some (.former np ni (ctors.map rD) (all.map rD) nested rec refl uns)
  | .ctor owner np nf uns =>
    some (.ctor (rD owner) np nf uns)

def wireRowView (declName : Nat) (rN rD rL rT : WireRow → Nat) (rec : PayloadRec) : RowView Nat where
  «name» := declName
  params := rec.params.map rN
  ty := rT rec.ty
  kind := wireKindView rD rL rT rec.kind
  unsafeFlag := rec.unsafeFlag
  partialFlag := rec.partialFlag
  identity := wireIdentityView rD rT rec.identity

end Leap.EndStatement
