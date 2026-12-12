module

public import LeapRefinement.Transfer.Twin.VerifiedUniverse

/-! Transfer lemmas for the `term` sources: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `term.Universes.positive` is the arena normalizer's positivity test; the twin is that test's twin. -/
theorem term.Universes.positive_src {self : term.Universes} {a : U32} (hw : ArenaWF self.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.positive self a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.positive self a).entry q = ok (r, rest)) :
    term.Universes.positive self a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.positive.eq_body] at h
  exact verified_universe.definitely_positive_src hw hq h

/-- `term.Terms.positive` is `term.Universes.positive` on the store's universes; the twin is that test's twin. -/
theorem term.Terms.positive_src {self : term.Terms} {a : U32} (hw : ArenaWF self.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Terms.positive self a).eval
      (Leap.Host.Twin.Body.Kernel.term.Terms.positive self a).entry q = ok (r, rest)) :
    term.Terms.positive self a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Terms.positive.eq_body] at h
  exact term.Universes.positive_src hw hq h

/-- `term.Universes.level_eq` is the arena normalizer's equivalence test. -/
theorem term.Universes.level_eq_src {self : term.Universes} {av bv : U32} (hw : ArenaWF self.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.level_eq self av bv).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.level_eq self av bv).entry q = ok (r, rest)) :
    term.Universes.level_eq self av bv = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.level_eq.eq_body] at h
  exact verified_universe.equivalent_src hw hq h

end Leap.Host.Transfer
