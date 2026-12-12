module

public import SessionTheory.Rows

/-!
# Rows of a cut, theory worlds and well-formed cuts

`session-interface.md` §§1.1–1.3: the rows a cut installed with their names and placements, the
safe axiom ledger, theory worlds with the public and checker tables they compute at a scope, and
the well-formedness of a cut.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

/-! ### Rows of a cut -/

/-- An installed row with the name its key denotes, its placement and the cells at the end of
the call that installed it. -/
structure PlacedRow (H : Type) where
  name : Lean.Name
  occ : Placement
  row : RowView H
  cells : Cells H
  safeRecord : Bool

def RowView.Safe (r : RowView H) : Prop := r.unsafeFlag = false ∧ r.partialFlag = false

instance (r : RowView H) : Decidable r.Safe := inferInstanceAs (Decidable (_ ∧ _))

noncomputable def RecordView.placed (q : RecordView H) : List (PlacedRow H) :=
  q.rows.zipIdx.filterMap fun ((k, r), i) =>
    (decodeName index q.after k).map fun nm =>
      ⟨nm, ⟨q.epoch, q.eventIdx, i⟩, r, q.after, q.submittedSafe⟩

noncomputable def Cut.rows : Cut H → List (PlacedRow H)
  | .fresh _ => []
  | .snoc h q => h.rows ++ q.placed index

noncomputable def Cut.named (h : Cut H) : List NamedPlacement :=
  (h.rows index).map fun r => ⟨r.name, r.occ, decide r.row.Safe⟩

noncomputable def Cut.safeOccs (h : Cut H) : List Placement :=
  ((h.rows index).filter (·.safeRecord)).map (·.occ)

/-- A retained safe axiom row with the cut it was introduced at. -/
structure AxiomRow (H : Type) where
  occ : Placement
  intro : Cut H
  row : RowView H
  cells : Cells H

noncomputable def Cut.safeAxioms : Cut H → List (AxiomRow H)
  | .fresh _ => []
  | .snoc h q => h.safeAxioms ++
      (if q.submittedSafe then
        (q.placed index).filterMap fun r =>
          match r.row.kind with
          | .axiomRow => some ⟨r.occ, h, r.row, r.cells⟩
          | _ => none
      else [])

/-! ### Worlds and tables -/

/-- A theory world: seed and endpoint environments, the role coordinate of each placement and
the decoration of each inductive head. Its tables at a scope are computed from a cut. -/
structure TWorld where
  ζseed : Sigs
  ζ : Sigs
  seedEnv : Env ζseed
  E : Env ζ
  seedFromPUnit : Env.Prefix punitEnv seedEnv
  aboveSeed : Env.Prefix seedEnv E
  coord : Placement → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
      (Env.Prefix.trans seedFromPUnit aboveSeed).sigs).position

abbrev TWorld.pre (W : TWorld) : punitEnv.as ⟶ W.E.as := Env.Prefix.trans W.seedFromPUnit W.aboveSeed

/-- The public table: every installed row resolves, flagged rows included. -/
noncomputable def TWorld.pub (W : TWorld) (h : Cut H) (c : Cells H) : BindingTable H W.E W.pre where
  resolve s := resolveAt (h.named index) (decodeName index c) s
  coord := W.coord
  indDecor := W.indDecor
  coordInj := W.coordInj
  seedPriv := W.seedPriv
  support k := supportAt (h.named index) fixedSpellings k

/-- The checker table: the public table restricted to placements that have a coordinate. -/
noncomputable def TWorld.chk (W : TWorld) (h : Cut H) (c : Cells H) : BindingTable H W.E W.pre :=
  { W.pub index h c with
    resolve := fun s => onCoordinates W.coord ((W.pub index h c).resolve s)
    support := fun k => onCoordinates W.coord ((W.pub index h c).support k) }

/-- The logical world a row or a check reads in. -/
noncomputable def TWorld.logical (W : TWorld) (hE : EnvWF W.E) (h : Cut H) (c : Cells H)
    (ps : List H) (hnd : ps.Nodup) : LogicalWorld H :=
  ⟨W.ζ, W.E, hE, W.pre, W.chk index h c, c.node, c.level, ps, hnd, false, false⟩

/-! ### Well-formed cuts -/

def CellsLe (a b : Cells H) : Prop :=
  (∀ i x, a.node i = some x → b.node i = some x) ∧
  (∀ i x, a.level i = some x → b.level i = some x) ∧
  (∀ i x, a.key i = some x → b.key i = some x)

/-- The stored tag of a submitted quotient kind. -/
def quotTag : Metalean.Export.QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

/-- The name of the quotient primitive of a submitted kind. -/
def quotName : Metalean.Export.QuotKind → Lean.Name
  | .type => `Quot
  | .ctor => `Quot.mk
  | .lift => `Quot.lift
  | .ind => `Quot.ind

/-- What the installed rows of a safe constant or quotient record are, relative to its submitted
signature. -/
def SingleRowShape (q : RecordView H) (sig : SignatureView H) (kindOK : KindView H → Prop) : Prop :=
  ∃ r : RowView H, q.rows = [(sig.name, r)] ∧ r.name = sig.name ∧ r.params = sig.params ∧
    r.ty = sig.ty ∧ r.Safe ∧ kindOK r.kind ∧ ∃ nm, NameDenotes index q.before.key sig.name nm

def RecordShape (q : RecordView H) : Prop :=
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => False
  | false, _ => ∀ p ∈ q.rows, ¬ p.2.Safe
  | true, .axiomRow sig false => SingleRowShape index q sig (· = .axiomRow)
  | true, .definition d .safe =>
    SingleRowShape index q d.sig (fun k => ∃ hints, k = .definition d.value hints)
  | true, .theoremRow sig _ => SingleRowShape index q sig (· = .opaqueRow)
  | true, .opaqueRow sig _ false => SingleRowShape index q sig (· = .opaqueRow)
  | true, .quotient sig kind => SingleRowShape index q sig (· = .quotient (quotTag kind)) ∧
      NameDenotes index q.before.key sig.name (quotName kind)
  | true, .block _ _ => ∀ p ∈ q.rows, p.2.Safe
  | true, _ => False

inductive CutWF : Cut H → Prop
  | fresh (e : Nat) : CutWF (.fresh e)
  | snoc {h : Cut H} {q : RecordView H} :
      CutWF h →
      (((h.snoc q).rows index).map (·.name)).Nodup →
      (((h.snoc q).rows index).map (·.occ)).Nodup →
      (q.placed index).length = q.rows.length →
      CellsLe q.before q.after →
      (∀ r ∈ h.rows index, CellsLe r.cells q.before) →
      RecordShape index q →
      CutWF (h.snoc q)

end Leap.SessionTheory
