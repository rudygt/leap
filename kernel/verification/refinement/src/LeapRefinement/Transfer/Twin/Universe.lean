module

public import LeapRefinement.Transfer.Twin.Term

/-! Transfer lemmas for the `universe` sources: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `universe.Terms.level_eq` is `term.Universes.level_eq` on the terms' universe store. -/
theorem universe.Terms.level_eq_src {self : term.Terms} {av bv : U32} (hw : ArenaWF self.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.universe.Terms.level_eq self av bv).eval
      (Leap.Host.Twin.Body.Kernel.universe.Terms.level_eq self av bv).entry q = ok (r, rest)) :
    universe.Terms.level_eq self av bv = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.universe.Terms.level_eq.eq_body] at h
  exact term.Universes.level_eq_src hw hq h

end Leap.Host.Transfer
