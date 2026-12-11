module

public import LeapRefinement.Host.Accessors

/-! Transfers for `parse` sources (section 2), in a file of their own: prover 1e owns `Parse.lean`.
`Input::clique_complete` reads the names arena once through `Arena::index`; its error-message tail is
site-free. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Input::clique_complete` on a cursor of legal replies gives the source equation. -/
theorem parse.Input.clique_complete_src {self : parse.Input} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.clique_complete self).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.clique_complete self).entry q = ok (r, rest)) :
    parse.Input.clique_complete self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.clique_complete.eq_body] at h
  unfold parse.Input.clique_complete
  generalize hcl : self.clique = cl at h ⊢
  cases cl with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some clique =>
    dsimp only at h ⊢
    obtain ⟨next, c1, h⟩ := body_bind_lift_ok h
    rw [c1, bind_ok]
    obtain ⟨a, c2, h⟩ := body_bind_lift_ok h
    rw [c2, bind_ok]
    have hnames : a = self.env.names := by
      unfold env.Environment.impl.names at c2
      exact (Result.ok_injective c2).symm
    subst hnames
    obtain ⟨i1, c3, h⟩ := body_bind_lift_ok h
    rw [c3, bind_ok]
    obtain ⟨args, mid, hidx, h⟩ := body_bind_ok h
    have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names i1 = ok args :=
      arena_index_transfer .ArcStr hw.base hq hidx
    rw [hidx', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of the `ns_lex_order` sort-key closure on a cursor of legal replies gives the source
equation: three lifts, one `Arena::index` of the names arena (which is the closure's own capture), and a site-free
tail. -/
theorem
    parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut_src
    {c : parse.ns_lex_order.closure} {args : Usize × parse.Job} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : (U64 × Str × Usize) × parse.ns_lex_order.closure}
    (hw : ArenaWF c)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut c args).entry q =
      ok (r, rest)) :
    parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut.eq_body] at h
  unfold parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut
  obtain ⟨i, job⟩ := args
  show (do let c1 ← lift (alloc.sync.Arc.deref job.context)
           let d ← lift (alloc.sync.Arc.deref job.decl)
           let i1 ← lift (UScalar.cast .Usize d.name)
           let a ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
             alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c i1
           let s ← lift (alloc.sync.Arc.as_ref a)
           let s1 ← parse.ns_key s
           ok ((c1.generation, s1, i), c)) = ok r
  obtain ⟨a, c1, h⟩ := body_bind_lift_ok h
  rw [c1, bind_ok]
  obtain ⟨a1, c2, h⟩ := body_bind_lift_ok h
  rw [c2, bind_ok]
  obtain ⟨a2, c3, h⟩ := body_bind_lift_ok h
  rw [c3, bind_ok]
  obtain ⟨a3, mid, hidx, h⟩ := body_bind_ok h
  have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c a2 = ok a3 :=
    arena_index_transfer .ArcStr hw.base hq hidx
  rw [hidx', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer

end
