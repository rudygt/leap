module

public import SessionTheory.Reading

@[expose] public section

/-!
# Raw trees of cells

The structural decoding of level and node cells into raw universe and expression trees, reading names
by their structural keys.
-/

namespace Leap.SessionTheory

open Metalean Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- Decoding of a level cell into `RawUniv`. -/
inductive RawUnivTreeDenotes (c : Cells H) : H → RawUniv → Prop where
  | zero {l} : c.level (index l) = some .zero → RawUnivTreeDenotes c l .zero
  | param {l p nm} :
      c.level (index l) = some (.param p) →
      NameDenotes index c.key p nm →
      RawUnivTreeDenotes c l (.param nm)
  | succ {l a ua} :
      c.level (index l) = some (.succ a) →
      RawUnivTreeDenotes c a ua →
      RawUnivTreeDenotes c l (.succ ua)
  | max {l a b ua ub} :
      c.level (index l) = some (.max a b) →
      RawUnivTreeDenotes c a ua →
      RawUnivTreeDenotes c b ub →
      RawUnivTreeDenotes c l (.max ua ub)
  | imax {l a b ua ub} :
      c.level (index l) = some (.imax a b) →
      RawUnivTreeDenotes c a ua →
      RawUnivTreeDenotes c b ub →
      RawUnivTreeDenotes c l (.imax ua ub)

/-- Decoding of a node cell into `RawExpr`. -/
inductive RawExprTreeDenotes (c : Cells H) : H → RawExpr → Prop where
  | bound {e i} : c.node (index e) = some (.bound i) → RawExprTreeDenotes c e (.bound i)
  | sort {e l u} :
      c.node (index e) = some (.sort l) →
      RawUnivTreeDenotes index c l u →
      RawExprTreeDenotes c e (.sort u)
  | const {e k us nm rawUs} :
      c.node (index e) = some (.const k us) →
      NameDenotes index c.key k nm →
      List.Forall₂ (RawUnivTreeDenotes index c) us rawUs →
      RawExprTreeDenotes c e (.const nm rawUs)
  | app {e f a rf ra} :
      c.node (index e) = some (.app f a) →
      RawExprTreeDenotes c f rf →
      RawExprTreeDenotes c a ra →
      RawExprTreeDenotes c e (.app rf ra)
  | lam {e t b rt rb} :
      c.node (index e) = some (.lam t b) →
      RawExprTreeDenotes c t rt →
      RawExprTreeDenotes c b rb →
      RawExprTreeDenotes c e (.lam rt rb)
  | pi {e t b rt rb} :
      c.node (index e) = some (.pi t b) →
      RawExprTreeDenotes c t rt →
      RawExprTreeDenotes c b rb →
      RawExprTreeDenotes c e (.pi rt rb)
  | letE {e t v b rt rv rb} :
      c.node (index e) = some (.letE t v b) →
      RawExprTreeDenotes c t rt →
      RawExprTreeDenotes c v rv →
      RawExprTreeDenotes c b rb →
      RawExprTreeDenotes c e (.letE rt rv rb)
  | proj {e o i s nm rs} :
      c.node (index e) = some (.proj o i s) →
      NameDenotes index c.key o nm →
      RawExprTreeDenotes c s rs →
      RawExprTreeDenotes c e (.proj nm i rs)
  | natLit {e k} :
      c.node (index e) = some (.natLit k) →
      RawExprTreeDenotes c e (.natLit k)
  | strLit {e s} :
      c.node (index e) = some (.strLit s) →
      RawExprTreeDenotes c e (.strLit s)

end Leap.SessionTheory
