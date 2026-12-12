module

public import SessionTheory.RawTrees
public import SessionTheory.DExpr

@[expose] public section

/-!
# Decoding cell trees at typed heads

A cell tree decodes to a tree with typed declaration heads, each constant and projection owner read
through a head reading supplied by the instance: structural names in the session, occurrence-resolved
heads in the module milestone.
-/

namespace Leap.SessionTheory

open Metalean Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- Decoding of a closed node cell, reading constants and projection owners through `head`. -/
inductive DExprDenotes {Hd : Type} (head : H → Hd → Prop) (c : Cells H) : H → DExpr Hd → Prop where
  | bound {e i} : c.node (index e) = some (.bound i) → DExprDenotes head c e (.bound i)
  | sort {e l u} : c.node (index e) = some (.sort l) → RawUnivTreeDenotes index c l u →
      DExprDenotes head c e (.sort u)
  | const {e n us hd rus} : c.node (index e) = some (.const n us) → head n hd →
      List.Forall₂ (RawUnivTreeDenotes index c) us rus → DExprDenotes head c e (.const hd rus)
  | app {e f a df da} : c.node (index e) = some (.app f a) → DExprDenotes head c f df →
      DExprDenotes head c a da → DExprDenotes head c e (.app df da)
  | lam {e t b dt db} : c.node (index e) = some (.lam t b) → DExprDenotes head c t dt →
      DExprDenotes head c b db → DExprDenotes head c e (.lam dt db)
  | pi {e t b dt db} : c.node (index e) = some (.pi t b) → DExprDenotes head c t dt →
      DExprDenotes head c b db → DExprDenotes head c e (.pi dt db)
  | letE {e t v b dt dv db} : c.node (index e) = some (.letE t v b) → DExprDenotes head c t dt →
      DExprDenotes head c v dv → DExprDenotes head c b db → DExprDenotes head c e (.letE dt dv db)
  | proj {e o i s hd ds} : c.node (index e) = some (.proj o i s) → head o hd → DExprDenotes head c s ds →
      DExprDenotes head c e (.proj hd i ds)
  | natLit {e k} : c.node (index e) = some (.natLit k) → DExprDenotes head c e (.natLit k)
  | strLit {e s} : c.node (index e) = some (.strLit s) → DExprDenotes head c e (.strLit s)

/-- The decoded trees of a list of handles, when every handle decodes. -/
noncomputable def decodeTrees {Hd : Type} (head : H → Hd → Prop) (c : Cells H) (hs : List H) :
    Option (List (DExpr Hd)) :=
  open Classical in
  if h : ∃ ds, List.Forall₂ (DExprDenotes index head c) hs ds then some h.choose else none

end Leap.SessionTheory
