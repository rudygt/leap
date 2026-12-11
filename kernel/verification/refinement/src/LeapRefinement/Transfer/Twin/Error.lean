module

public import LeapRefinement.Host.Accessors

/-! Transfer lemmas for the `error` sources: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `error.universe_arity` formats a constant's name out of the environment's name arena. -/
theorem error.universe_arity_src {env1 : env.Environment} {n : U32} {expected actual : Usize}
    (hw : ArenaWF env1.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.universe_arity env1 n expected actual).eval
      (Leap.Host.Twin.Body.Kernel.error.universe_arity env1 n expected actual).entry q = ok (r, rest)) :
    error.universe_arity env1 n expected actual = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.universe_arity.eq_body] at h
  unfold error.universe_arity
  obtain ⟨na, hna, h⟩ := body_bind_lift_ok h
  rw [hna, bind_ok]
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  cases Result.ok_injective hna
  obtain ⟨a1, mid, hc, h⟩ := body_bind_ok h
  have hc' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names i = ok a1 :=
    arena_index_transfer .ArcStr hw.base hq hc
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
