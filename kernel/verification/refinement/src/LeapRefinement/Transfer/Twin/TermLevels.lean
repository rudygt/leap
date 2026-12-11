module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.VerifiedInterner

/-! Transfers for the `term.Terms` level rows. `Terms::level` is a wrapper: it delegates to
`Universes::level` and then rebuilds the `Terms` record, so it is the callee's transfer plus a lifted tail. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- A returning pure run of `term::Terms::level` on a cursor of legal replies gives the source equation.
The twin is the `Universes::level` call (an embedded body) followed by one lifted record rebuild. -/
theorem term.Terms.level_src {self : term.Terms} {n : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (hw : ArenaWF self.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Terms.level self n).eval
      (Leap.Host.Twin.Body.Kernel.term.Terms.level self n).entry q = ok (r, rest)) :
    term.Terms.level self n = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.term.Terms.level at h
  unfold term.Terms.level
  obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
  have hc' : term.Universes.level self.u n = ok a :=
    Leap.Host.Transfer.term.Universes.level_src hw hfm hq hc
  rw [hc', bind_ok]
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hc
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  exact (body_lift_ok h).1

end Leap.Host.Transfer
