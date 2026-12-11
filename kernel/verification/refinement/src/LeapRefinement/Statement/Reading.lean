module

public import LeapRefinement.Statement.KernelAPI
public import LeapRefinement.Statement.Realizes

/-!
# Reading handles

What each handle of one input stands for (`Meaning`), how a meaning reads the raw levels, nodes, name keys,
declarations and rows the kernel returns (`Meaning.read*`), and when a builder or inspection call agrees with it
(`BuilderAgrees`, `InspectionAgrees`).
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Leap.EndStatement
open Model (Name ULevel Term Hints Rule QuotKind Kind Row Signature Safety CtorDecl IndDecl
  MutualDef Decl)

/-- What each handle of one input stands for at one point of a transcript. -/
structure Meaning where
  «name» : U32 → Option Name
  level : U32 → Option ULevel
  term : U32 → Option Term

/-- Extension order on `Meaning` (pointwise extension of all three partial maps). -/
def Meaning.le (m₁ m₂ : Meaning) : Prop :=
  (∀ h v, m₁.name h = some v → m₂.name h = some v) ∧
  (∀ h v, m₁.level h = some v → m₂.level h = some v) ∧
  (∀ h v, m₁.term h = some v → m₂.term h = some v)

instance : LE Meaning := ⟨Meaning.le⟩

/-- Decode a raw `Kernel.level_ast.Univ` in meaning `m`. -/
def Meaning.readUniv (m : Meaning) : Kernel.level_ast.Univ → Option ULevel
  | .Zero => some .zero
  | .Param n => (m.name n).map .param
  | .Succ u => (m.level u).map .succ
  | .Max u v => do pure (.max (← m.level u) (← m.level v))
  | .IMax u v => do pure (.imax (← m.level u) (← m.level v))

/-- Decode a raw `Kernel.expr_ast.Node` in meaning `m`. -/
def Meaning.readNode (m : Meaning) : Kernel.expr_ast.Node → Option Term
  | .Bound i => some (.bound i.val)
  | .Free i => some (.free i.val)
  | .«Sort» l => (m.level l).map .sort
  | .Const n us => do
      let nm ← m.name n
      let ls ← (UniverseArgs.toList us).mapM m.level
      pure (.const nm ls)
  | .App f a => do pure (.app (← m.term f) (← m.term a))
  | .Lam d b => do pure (.lam (← m.term d) (← m.term b))
  | .Pi d b => do pure (.pi (← m.term d) (← m.term b))
  | .Let ty v b => do pure (.letE (← m.term ty) (← m.term v) (← m.term b))
  | .Proj owner idx s => do pure (.proj (← m.name owner) idx.val (← m.term s))
  | .Nat k => some (.natLit k.val)
  | .Str s => some (.strLit s)

/-- Decode a raw `Kernel.env.NameKey` in meaning `m`. -/
def Meaning.readNameKey (m : Meaning) : Kernel.env.NameKey → Option Name
  | .Root => some .anonymous
  | .Str pfx s => do
      let p ← m.name pfx
      let str ← strToUTF8? s
      pure (.str p str)
  | .Num pfx k => do
      let p ← m.name pfx
      pure (.num p k.val)

/-- A builder call's returned handle stands for the tree built from its arguments' meanings in `m`
(never satisfied vacuously by `none = none`, §1.2). -/
def BuilderAgrees (m : InputId → Meaning) (ev : Event) (m' : InputId → Meaning) : Prop :=
  match ev.call, ev.ret with
  | .strName iid pfx s, h =>
      ∃ p, (m iid).name pfx = some p ∧ (m' iid).name h = some (.str p s)
  | .numName iid pfx k, h =>
      ∃ p, (m iid).name pfx = some p ∧ (m' iid).name h = some (.num p k.val)
  | .level iid u, h =>
      ∃ l, (m iid).readUniv u = some l ∧ (m' iid).level h = some l
  | .node iid nd, h =>
      ∃ t, (m iid).readNode nd = some t ∧ (m' iid).term h = some t
  | _, _ => True

/-- An inspection of a name, level, or node returns the key/level/node matching the handle's
meaning in `m` (§1.2). -/
def InspectionAgrees (m : InputId → Meaning) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .inspect iid (.nameKey h), nk =>
      ∃ nm, (m iid).readNameKey nk = some nm ∧ (m iid).name h = some nm
  | .inspect iid (.getLevel h), u =>
      ∃ l, (m iid).readUniv u = some l ∧ (m iid).level h = some l
  | .inspect iid (.getNode h), nd =>
      ∃ t, (m iid).readNode nd = some t ∧ (m iid).term h = some t
  | _, _ => True

/-! ### Decoding raw ABI declaration and row structures in a `Meaning` (§1.9) -/

def Meaning.readSig (m : Meaning) (s : Kernel.declaration.Signature) : Option Signature := do
  let nm ← m.name s.«name»
  let params ← s.params.val.mapM m.name
  let type ← m.term s.ty
  pure ⟨nm, params, type⟩

def Meaning.readHints : Kernel.env.Hints → Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

def Meaning.readSafety : Kernel.declaration.Safety → Safety
  | .Safe => .safe
  | .Unsafe => .«unsafe»
  | .Partial => .«partial»

def Meaning.readQuotKind : Kernel.declaration.QuotientKind → QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

def Meaning.readCtorDecl (m : Meaning) (c : Kernel.declaration.Constructor) : Option CtorDecl := do
  let sig ← m.readSig c.signature
  pure { sig, fields := c.fields.val, unsafeFlag := c.unsafe_ }

def Meaning.readIndDecl (m : Meaning) (ind : Kernel.declaration.Inductive) : Option IndDecl := do
  let sig ← m.readSig ind.signature
  let ctors ← ind.constructors.val.mapM m.readCtorDecl
  pure { sig, indices := ind.indices.val, ctors, unsafeFlag := ind.unsafe_ }

def Meaning.readMutualDef (m : Meaning) (md : Kernel.declaration.MutualDefinition) :
    Option MutualDef := do
  let sig ← m.readSig md.signature
  let value ← m.term md.value
  pure { sig, value, hints := Meaning.readHints md.hints }

def Meaning.readDecl (m : Meaning) : Kernel.declaration.Declaration → Option Decl
  | .Axiom s u => do pure (.axiom (← m.readSig s) u)
  | .Definition s v h sf => do
      pure (.definition (← m.readSig s) (← m.term v) (Meaning.readHints h) (Meaning.readSafety sf))
  | .Theorem s v => do pure (.theorem (← m.readSig s) (← m.term v))
  | .Opaque s v u => do pure (.opaque (← m.readSig s) (← m.term v) u)
  | .Inductive blk => do
      let types ← blk.types.val.mapM m.readIndDecl
      pure (.inductive blk.params.val types)
  | .Quotient s qk => do pure (.quotient (← m.readSig s) (Meaning.readQuotKind qk))
  | .MutualDefinitions defs sf => do
      let ds ← defs.val.mapM m.readMutualDef
      pure (.mutualDefs ds (Meaning.readSafety sf))

def Meaning.readRule (m : Meaning) (r : Kernel.env.Rule) : Option Rule := do
  pure { ctor := ← m.name r.ctor, nfields := r.nfields.val, rhs := ← m.term r.rhs }

def Meaning.readQuotStr (s : String) : Option QuotKind :=
  match s with
  | "type" => some .type
  | "ctor" => some .ctor
  | "lift" => some .lift
  | "ind" => some .ind
  | _ => none

/-- Decode a raw `Kernel.env.Kind` in `m`. Note `Kernel.env.Kind.Quot` carries only the quotient
kind string (not family/`Eq` names), so `.quotient qk .anonymous .anonymous` is produced;
`RowMatchesE` matches only `qk`. -/
def Meaning.readKind (m : Meaning) : Kernel.env.Kind → Option Kind
  | .Axiom => some .axiom
  | .Definition v h => do pure (.definition (← m.term v) (Meaning.readHints h))
  | .Opaque => some .opaque
  | .Inductive np ni ctors rec refl nst all res idx => do
      pure (.former np.val ni.val (← ctors.val.mapM m.name) rec refl nst.val
        (← all.val.mapM m.name) (← m.level res) (← m.level idx))
  | .Constructor ind np nf => do pure (.ctor (← m.name ind) np.val nf.val)
  | .Recursor np ni nMot nMin rules kFlag ind => do
      pure (.recursor np.val ni.val nMot.val nMin.val (← rules.val.mapM m.readRule) kFlag
        (← m.name ind))
  | .Quot s => do pure (.quotient (← Meaning.readQuotStr s) .anonymous .anonymous)

def Meaning.readRow (m : Meaning) (d : Kernel.env.Decl) : Option Row := do
  pure ⟨← m.name d.«name», ← d.params.val.mapM m.name, ← m.term d.ty, ← m.readKind d.kind,
    d.unsafe_, d.«partial»⟩

/-- All primary names submitted by a declaration (`Declaration::names`, `declaration.rs:138-163`). -/
def Decl.primaryNames (d : Decl) : List Name :=
  (Decl.sigs d).map (·.name)


end Leap.Statement
