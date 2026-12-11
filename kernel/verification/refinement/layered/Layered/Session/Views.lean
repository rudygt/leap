import SessionTheory.Interface
import Layered.Session.Core
import Layered.Nbe.CellViews

/-!
# The concrete instance of the session interface

Captured cells, rows, submitted declarations, records and history cuts project to their views constructor by constructor, over the cell views of `Layered.Nbe.CellViews`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory

namespace Layered.Session

/-- The cells of a capture. -/
def av (a : CapturedArenas) : Cells U32 where
  nameCount := a.nameCount
  levelCount := a.levelCount
  nodeCount := a.nodeCount
  key i := (a.keys i).bind keyV
  level i := (a.levels i).map levelV
  node i := (a.nodes i).map nodeV

def hintsV : env.Hints → Metalean.Export.Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

def safetyV : declaration.Safety → Metalean.Export.Safety
  | .Safe => .safe
  | .Unsafe => .unsafe
  | .Partial => .partial

def quotKindV : declaration.QuotientKind → Metalean.Export.QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

def ruleV (r : env.Rule) : RuleView U32 := ⟨r.ctor, r.nfields.val, r.rhs⟩

def kindV : env.Kind → KindView U32
  | .Axiom => .axiomRow
  | .Definition v h => .definition v (hintsV h)
  | .Opaque => .opaqueRow
  | .Inductive np ni ctors rec refl nst all res idx =>
    .former np.val ni.val ctors.val rec refl nst.val all.val res idx
  | .Constructor p np nf => .ctor p np.val nf.val
  | .Recursor np ni nm nmin rules k parent => .recursor np.val ni.val nm.val nmin.val (rules.val.map ruleV) k parent
  | .Quot s => .quotient s

def identityV : env.Identity → IdentityView U32
  | .Body v th => .body v th
  | .Theorem h => .theoremHash h.val
  | .Inductive np ni ctors all nst rec refl uns => .former np.val ni.val ctors.val all.val nst.val rec refl uns
  | .Constructor p np nf uns => .ctor p np.val nf.val uns

def rowV (d : env.Decl) : RowView U32 where
  «name» := d.«name»
  params := d.params.val
  ty := d.ty
  kind := kindV d.kind
  unsafeFlag := d.unsafe_
  partialFlag := d.«partial»
  identity := d.identity.map identityV

def sigV (s : declaration.Signature) : SignatureView U32 := ⟨s.«name», s.params.val, s.ty⟩

def ctorV (c : declaration.Constructor) : SubmittedCtor U32 := ⟨sigV c.signature, c.fields.val, c.unsafe_⟩

def formerV (t : declaration.Inductive) : SubmittedFormer U32 :=
  ⟨sigV t.signature, t.indices.val, t.constructors.val.map ctorV, t.unsafe_⟩

def defV (d : declaration.MutualDefinition) : SubmittedDef U32 := ⟨sigV d.signature, d.value, hintsV d.hints⟩

def declV : declaration.Declaration → DeclView U32
  | .Axiom sig u => .axiomRow (sigV sig) u
  | .Definition sig v h s => .definition ⟨sigV sig, v, hintsV h⟩ (safetyV s)
  | .Theorem sig v => .theoremRow (sigV sig) v
  | .Opaque sig v u => .opaqueRow (sigV sig) v u
  | .Inductive blk => .block blk.params.val (blk.types.val.map formerV)
  | .Quotient sig k => .quotient (sigV sig) (quotKindV k)
  | .MutualDefinitions defs s => .mutualDefs (defs.val.map defV) (safetyV s)

/-- The view of a submitted record. -/
def qv (q : SubmittedRecord) : RecordView U32 where
  epoch := q.epoch
  eventIdx := q.captured.eventIdx
  submitted := declV q.captured.decl
  before := av q.captured.preArenas
  expectedNames := q.captured.expectedNames
  submittedSafe := q.captured.submittedSafe
  rows := q.rows.rows.map fun x => (x.1, rowV x.2)
  removed := q.rows.removed
  after := av q.rows.postArenas

/-- The view of a history cut. -/
def v : HistoryCut → Cut U32
  | .fresh e => .fresh e
  | .snoc h q => .snoc (v h) (qv q)

theorem v_appendSubmitted (h : HistoryCut) (Q : List SubmittedRecord) :
    v (h.appendSubmitted Q) = Q.foldl (fun c q => .snoc c (qv q)) (v h) := by
  induction Q generalizing h with
  | nil => rfl
  | cons q Q ih =>
    change v ((h.snoc q).appendSubmitted Q) = _
    rw [ih]
    rfl

end Layered.Session
