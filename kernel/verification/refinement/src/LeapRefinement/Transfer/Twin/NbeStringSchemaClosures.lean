module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.NbeStringSchema

/-! Transfers for the `nbe.string_schema` closure rows (the 50 `matches_schema.closure_*` /
`supported.closure*` rows). Most are pure delegations: the twin body is a single application of another
twin, so the proof is the callee's transfer with the premises on the projection the closure is defeq to. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- Pure delegation: `closure_2.closure.closure` is defeq to `Syntax` (= `term.Terms`) and its body is
`Syntax.zero`, so this is `Syntax.zero_src` applied to the run. -/
theorem nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_2.closure.closure} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.zero_src hw hq h

/-- `closure_5.closure.closure`: the captured pair is destructed (after a transparent unfold at `h`) so the
source's pair-`let` sees a constructor; then the normal transfer chain. -/
theorem nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_5.closure.closure} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  show (do
    let i1 ← lift (UScalar.cast UScalarTy.Usize tupled_args)
    let u ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord c.1.u.levels i1
    match u with
      | level_ast.Univ.Param p => if p = c.2 then Result.ok true else Result.ok false
      | x => Result.ok false) = Result.ok r
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord c.1.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  simp only [hi, hix', bind_ok]
  exact (body_lift_ok h).1


/-- A returning pure run of `Schema::Syntax::succ`, specialised at
`matches_schema::closure_2::closure::closure`, on a cursor of legal replies gives the source equation:
the cast, one `Arena::index` of the level arena, the `Univ` match, and the closure call in the `Succ`
arm. The two `ArenaWF` premises are the receiver's level arena and the captured closure's own. -/
theorem nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure_src
    {self : nbe.string_schema.Syntax} {l : U32}
    {f : nbe.string_schema.matches_schema.closure_2.closure.closure}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.u.levels) (hf : ArenaWF f.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure self l f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure self l f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.succ
      nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self l f = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure at h
  unfold nbe.string_schema.Syntax.succ
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hix
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  rw [hix', bind_ok]
  cases u with
  | Zero => exact (body_lift_ok h).1
  | Param _ => exact (body_lift_ok h).1
  | Succ a =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f a = ok b :=
      nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src hf hq1 hb
    rw [hb', bind_ok]
    exact (body_lift_ok h).1
  | Max _ _ => exact (body_lift_ok h).1
  | IMax _ _ => exact (body_lift_ok h).1


/-- A returning pure run of `Schema::Syntax::succ`, specialised at
`matches_schema::closure_5::closure::closure` (the captured pair `(t, i)`), on a cursor of legal
replies gives the source equation. Same chain as the `closure_2` instance. -/
theorem nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure_src
    {self : nbe.string_schema.Syntax} {l : U32}
    {f : nbe.string_schema.matches_schema.closure_5.closure.closure}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.u.levels) (hf : ArenaWF f.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure self l f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure self l f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.succ
      nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self l f = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure at h
  unfold nbe.string_schema.Syntax.succ
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hix
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  rw [hix', bind_ok]
  cases u with
  | Zero => exact (body_lift_ok h).1
  | Param _ => exact (body_lift_ok h).1
  | Succ a =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f a = ok b :=
      nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src hf hq1 hb
    rw [hb', bind_ok]
    exact (body_lift_ok h).1
  | Max _ _ => exact (body_lift_ok h).1
  | IMax _ _ => exact (body_lift_ok h).1



/-- A returning pure run of `Schema::Syntax::sort`, specialised at `matches_schema::closure_2::closure`,
on a cursor of legal replies gives the source equation: the `Terms` deref (which is `ok self.scope`),
one `Storage::view_node`, then the `NodeView` match. The two `ArenaWF` premises are `view_node`'s, on
the deref'd store's fields. -/
theorem nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure_src
    {self : nbe.string_schema.Syntax} {e : U32}
    {f : nbe.string_schema.matches_schema.closure_2.closure}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hf : ArenaWF f.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure self e f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure self e f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.sort
      nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self e f = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure at h
  unfold nbe.string_schema.Syntax.sort
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» l =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.Syntax.succ
        nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        f l f = ok b := by
      rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb
      exact nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure_src hf hf hq1 hb
    unfold nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
    rw [hb', bind_ok]
    exact (body_lift_ok h).1
  | Const _ _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1


/-- A returning pure run of `Schema::Syntax::sort`, specialised at `matches_schema::closure_5::closure`,
on a cursor of legal replies gives the source equation. The captured closure is the triple
`(s, t, i)`, so the `Sort` arm's level closure is the pair `(t, i)`: two `ArenaWF` level-arena premises,
for `s` and for `t`. -/
theorem nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure_src
    {self : nbe.string_schema.Syntax} {e : U32}
    {f : nbe.string_schema.matches_schema.closure_5.closure}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hf1 : ArenaWF f.1.u.levels) (hf2 : ArenaWF f.2.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure self e f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure self e f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.sort
      nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self e f = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure at h
  unfold nbe.string_schema.Syntax.sort
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» l =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb
    have hb' : nbe.string_schema.Syntax.succ
        nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        f.1 l (f.2.1, f.2.2) = ok b :=
      nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure_src hf1 hf2 hq1 hb
    have hcs : nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f l
        = nbe.string_schema.Syntax.succ
            nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
            f.1 l (f.2.1, f.2.2) := by
      unfold nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      obtain ⟨s0, t0, i0⟩ := f
      rfl
    rw [hcs, hb', bind_ok]
    exact (body_lift_ok h).1
  | Const _ _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1

end Leap.Host.Transfer
