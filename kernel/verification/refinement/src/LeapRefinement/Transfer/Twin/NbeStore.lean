module

public import LeapRefinement.Transfer.Twin.VerifiedInterner

/-! Transfers for the `nbe.Store` sources. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- A returning twin run of the default `nbe.Store` is the source's default store. -/
theorem nbe.Store.Insts.CoreDefaultDefault.default_src {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Store}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default).entry q = ok (r, rest)) :
    nbe.Store.Insts.CoreDefaultDefault.default = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default.eq_body] at h
  unfold nbe.Store.Insts.CoreDefaultDefault.default
  obtain ⟨u, mid, hu, h⟩ := body_bind_ok h
  have hu' : term.Universes.Insts.CoreDefaultDefault.default = ok u :=
    Leap.Host.Transfer.term.Universes.Insts.CoreDefaultDefault.default_src hq hu
  rw [hu', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `nbe.Store::clear` is the source's cleared store. -/
theorem nbe.Store.clear_src {own : Option InputId} {self : nbe.Store}
    {q rest : Cursor pureSignature} {r : nbe.Store}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Store.clear self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Store.clear self).entry q = ok (r, rest)) :
    nbe.Store.clear self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Store.clear.eq_body] at h
  unfold nbe.Store.clear
  obtain ⟨u, mid, hu, h⟩ := body_bind_ok h
  have hu' : term.Universes.Insts.CoreDefaultDefault.default = ok u :=
    Leap.Host.Transfer.term.Universes.Insts.CoreDefaultDefault.default_src hq hu
  rw [hu', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
