module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.VerifiedInterner

/-! Transfer lemmas for the `scope_backend` sources: a returning twin run of one of them on a cursor of legal
replies is the source equation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning twin run of `Storage::extra_pair` is the source's read of the extra arena. -/
theorem scope_backend.Storage.extra_pair_src {own : Option InputId} {self : scope_backend.Storage} {idx : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.extra_pair self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair.eq_body] at h
  unfold scope_backend.Storage.extra_pair
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .ArrayU322 hw.base hq h

/-- A returning twin run of `Storage::packed_ref` is the source's read of the packed arena. -/
theorem scope_backend.Storage.packed_ref_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref self e).entry q = ok (r, rest)) :
    scope_backend.Storage.packed_ref self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref.eq_body] at h
  unfold scope_backend.Storage.packed_ref
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .PackedNode hw.base hq h

/-- A returning twin run of the `Storage::view_packed` closure's `call_once` is the source's read of the extra
arena. -/
theorem scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.view_packed.closure} {a : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).entry q = ok (r, rest)) :
    scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body]
    at h
  unfold scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .ArrayU322 hw.base hq h

/-- A returning twin run of `Storage::str_literal_at` is the source's read of the string arena. -/
theorem scope_backend.Storage.str_literal_at_src {own : Option InputId} {self : scope_backend.Storage} {idx : U32}
    {q rest : Cursor pureSignature} {r : Str}
    (hw : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.str_literal_at self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at.eq_body] at h
  unfold scope_backend.Storage.str_literal_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
  have hc' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord self.strs i = ok a :=
    arena_index_transfer .ArcString hw.base hq hc
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `Storage::mask_from_packed` is the source's mask for the node. -/
theorem scope_backend.Storage.mask_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.mask_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed.eq_body] at h
  unfold scope_backend.Storage.mask_from_packed
  obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
  rw [hmt, bind_ok]
  cases mt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact arena_index_transfer .U64 hw.base hq h
  · exact (body_lift_ok h).1

/-- A returning twin run of `Storage::loose_from_packed` is the source's loose bound for the node. -/
theorem scope_backend.Storage.loose_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.loose_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed.eq_body] at h
  unfold scope_backend.Storage.loose_from_packed
  obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
  rw [hmt, bind_ok]
  cases mt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact arena_index_transfer .U64 hw.base hq h

/-- A returning twin run of the `Storage::level_args_at` loop is the source loop's result, for a well-formed level
argument arena. -/
theorem scope_backend.Storage.level_args_at_loop_src {own : Option InputId} {s : scope_backend.Storage}
    {off len : Usize} {out : smallvec.SmallVec (Array U32 4#usize) U32} {i : Usize}
    {q rest : Cursor pureSignature} {w : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at_loop s off len out i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at_loop s off len out i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.level_args_at_loop s off len out i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at_loop.eq_body] at h
  let spec : (i : Unit) →
      (scope_backend.Storage × Usize × Usize × smallvec.SmallVec (Array U32 4#usize) U32 × Usize) →
      Cursor pureSignature → smallvec.SmallVec (Array U32 4#usize) U32 → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.level_args_at_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, off, len, out, i) q w rest h hw hq
  intro _ ⟨s', off', len', out', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.level_args_at_loop]
  by_cases hlt : i' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨o1, ho1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, mid1, hv, hrun⟩ := bind_body_ok hrun
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        U32.Insts.Leap_kernelStoragePageRecord s'.level_args i2 = ok v :=
      arena_index_transfer .U32 hw'.base hq' hv
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨o2, ho2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
    have hrec := hcall () (s', off', len', o2, i4) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
    simp only [ho1, hi2, hv', ho2, hi4, bind_ok]
    exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of `Storage::level_args_at` is the source's pooled level-argument read. -/
theorem scope_backend.Storage.level_args_at_src {own : Option InputId} {self : scope_backend.Storage}
    {off : Usize} {q rest : Cursor pureSignature} {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF self.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at self off).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at self off).entry q = ok (r, rest)) :
    scope_backend.Storage.level_args_at self off = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at.eq_body] at h
  unfold scope_backend.Storage.level_args_at
  obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
  have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      U32.Insts.Leap_kernelStoragePageRecord self.level_args off = ok v :=
    arena_index_transfer .U32 hw.base hq hv
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hv', bind_ok]
  obtain ⟨len, hlen, h⟩ := body_bind_lift_ok h
  rw [hlen, bind_ok]
  obtain ⟨out, hout, h⟩ := body_bind_lift_ok h
  rw [hout, bind_ok]
  exact scope_backend.Storage.level_args_at_loop_src hw hq1 h

/-- A returning twin run of `Storage::mask_at` is the source's mask read for the node. -/
theorem scope_backend.Storage.mask_at_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.packed) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_at self e).entry q = ok (r, rest)) :
    scope_backend.Storage.mask_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_at.eq_body] at h
  unfold scope_backend.Storage.mask_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed i = ok pn :=
    arena_index_transfer .PackedNode hw.base hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.mask_from_packed_src hwm hq1 h

/-- A returning twin run of `Storage::const_universe_args_from_packed` is the source's universe-argument read. -/
theorem scope_backend.Storage.const_universe_args_from_packed_src {own : Option InputId}
    {self : scope_backend.Storage} {p : scope_backend.PackedNode} {q rest : Cursor pureSignature}
    {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF self.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed self p).entry q =
        ok (r, rest)) :
    scope_backend.Storage.const_universe_args_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed.eq_body] at h
  unfold scope_backend.Storage.const_universe_args_from_packed
  obtain ⟨clt, hclt, h⟩ := body_bind_lift_ok h
  rw [hclt, bind_ok]
  cases clt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact scope_backend.Storage.level_args_at_src hw hq h

/-- A returning twin run of `Storage::const_universe_args` is the source's universe-argument read at the node. -/
theorem scope_backend.Storage.const_universe_args_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF self.packed) (hwl : ArenaWF self.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args self e).entry q = ok (r, rest)) :
    scope_backend.Storage.const_universe_args self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args.eq_body] at h
  unfold scope_backend.Storage.const_universe_args
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed i = ok pn :=
    arena_index_transfer .PackedNode hw.base hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.const_universe_args_from_packed_src hwl hq1 h

/-- A returning twin run of `Storage::view_packed` is the source's view of the packed node. -/
theorem scope_backend.Storage.view_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.view_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.eq_body] at h
  simp only [Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i2288779563.LeapRefinement.Host.Twin.Bodies.L001_7]
    at h
  unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
  obtain ⟨pa, pb, pu, kind, flags, rng⟩ := p
  dsimp only at h
  cases kind <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1

/-- A returning twin run of `Storage::view_node` is the source's view of the node. -/
theorem scope_backend.Storage.view_node_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.packed) (hwe : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node self e).entry q = ok (r, rest)) :
    scope_backend.Storage.view_node self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node.eq_body] at h
  unfold scope_backend.Storage.view_node
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed i = ok pn :=
    arena_index_transfer .PackedNode hw.base hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.view_packed_src hwe hq1 h

/-- A returning twin run of `Storage::extra_at_slow` is the source's read of the extra arena. -/
theorem scope_backend.Storage.extra_at_slow_src {own : Option InputId} {self : scope_backend.Storage}
    {idx : U32} {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_at_slow self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_at_slow self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.extra_at_slow self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_at_slow.eq_body] at h
  unfold scope_backend.Storage.extra_at_slow
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .ArrayU322 hw.base hq h

/-- A returning twin run of `Storage::packed_ref_slow` is the source's read of the packed arena. -/
theorem scope_backend.Storage.packed_ref_slow_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref_slow self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref_slow self e).entry q = ok (r, rest)) :
    scope_backend.Storage.packed_ref_slow self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref_slow.eq_body] at h
  unfold scope_backend.Storage.packed_ref_slow
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .PackedNode hw.base hq h

/-- A returning twin run of `Storage::short_bound_at` is the source's loose bound for the node. -/
theorem scope_backend.Storage.short_bound_at_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : U16}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.short_bound_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.short_bound_at self e).entry q = ok (r, rest)) :
    scope_backend.Storage.short_bound_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.short_bound_at.eq_body] at h
  unfold scope_backend.Storage.short_bound_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed i = ok pn :=
    arena_index_transfer .PackedNode hw.base hq hp
  rw [hp', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of the `Storage::unpack_packed` closure's `call_once` is the source's read of the extra
arena. -/
theorem scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.unpack_packed.closure} {a : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).entry q = ok (r, rest)) :
    scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body]
    at h
  unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .ArrayU322 hw.base hq h

/-- A returning twin run of the `Storage::fingerprint_packed` loop is the source loop's hash. -/
theorem scope_backend.Storage.fingerprint_packed_loop0_src {own : Option InputId}
    {s : scope_backend.Storage} {hash : U64} {off len i : Usize}
    {q rest : Cursor pureSignature} {w : U64}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed_loop0 s hash off len i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed_loop0 s hash off len i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed_loop0.eq_body] at h
  let spec : (i : Unit) → (scope_backend.Storage × U64 × Usize × Usize × Usize) →
      Cursor pureSignature → U64 → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.fingerprint_packed_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, hash, off, len, i) q w rest h hw hq
  intro _ ⟨s', hash', off', len', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.fingerprint_packed_loop0]
  by_cases hlt : i' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, mid1, hv, hrun⟩ := bind_body_ok hrun
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        U32.Insts.Leap_kernelStoragePageRecord s'.level_args i2 = ok v :=
      arena_index_transfer .U32 hw'.base hq' hv
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
    obtain ⟨hash1, hmix, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i5, hi5, hrun⟩ := bind_lift_ok hrun
    have hrec := hcall () (s', hash1, off', len', i5) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
    simp only [hi1, hi2, hv', hi4, hmix, hi5, bind_ok]
    exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of the `Storage::nodes_equal` loop is the source loop's result. -/
theorem scope_backend.Storage.nodes_equal_loop_src {own : Option InputId} {s : scope_backend.Storage}
    {oa ob la i : Usize} {q rest : Cursor pureSignature} {w : Unit ⊕ Unit}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nodes_equal_loop s oa ob la i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nodes_equal_loop s oa ob la i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.nodes_equal_loop s oa ob la i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nodes_equal_loop.eq_body] at h
  let spec : (i : Unit) → (scope_backend.Storage × Usize × Usize × Usize × Usize) →
      Cursor pureSignature → Unit ⊕ Unit → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.nodes_equal_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, oa, ob, la, i) q w rest h hw hq
  intro _ ⟨s', oa', ob', la', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.nodes_equal_loop]
  by_cases hlt : i' < la'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v1, mid1, hv1, hrun⟩ := bind_body_ok hrun
    have hv1' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        U32.Insts.Leap_kernelStoragePageRecord s'.level_args i2 = ok v1 :=
      arena_index_transfer .U32 hw'.base hq' hv1
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv1
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i5, hi5, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v2, mid2, hv2, hrun⟩ := bind_body_ok hrun
    have hv2' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        U32.Insts.Leap_kernelStoragePageRecord s'.level_args i5 = ok v2 :=
      arena_index_transfer .U32 hw'.base hq1 hv2
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hv2
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    simp only [hi1, hi2, hv1', hi4, hi5, hv2', bind_ok]
    by_cases hne : (v1 != v2) = true
    · replace hrun := (evalWith_dite_pos hne).symm.trans hrun
      simp only [hne, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hne).symm.trans hrun
      simp only [hne, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨i7, hi7, hrun⟩ := bind_lift_ok hrun
      have hrec := hcall () (s', oa', ob', la', i7) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq2
      simp only [hi7, bind_ok]
      exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of the `Storage::free_bound_lookup_base` loop is the source loop's result. -/
theorem scope_backend.Storage.free_bound_lookup_base_loop_src {own : Option InputId}
    {s : scope_backend.Storage} {e : U32} {lo len : Usize}
    {q rest : Cursor pureSignature} {w : U32 ⊕ Unit}
    (hw : ArenaWF s.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop s e lo len).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop s e lo len).entry q =
        ok (w, rest)) :
    scope_backend.Storage.free_bound_lookup_base_loop s e lo len = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop.eq_body] at h
  let spec : (i : Unit) → (scope_backend.Storage × U32 × Usize × Usize) →
      Cursor pureSignature → U32 ⊕ Unit → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.free_bounds → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.free_bound_lookup_base_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, e, lo, len) q w rest h hw hq
  intro _ ⟨s', e', lo', len'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.free_bound_lookup_base_loop]
  by_cases hlt : lo' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨mid, hmid, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a, mid1, ha, hrun⟩ := bind_body_ok hrun
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        ArrayU322.Insts.Leap_kernelStoragePageRecord s'.free_bounds mid = ok a :=
      arena_index_transfer .ArrayU322 hw'.base hq' ha
    obtain ⟨pre, hpre⟩ := body_prefix _ _ ha
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨id, hid, hrun⟩ := bind_lift_ok hrun
    obtain ⟨bound, hbound, hrun⟩ := bind_lift_ok hrun
    simp only [hi, hi1, hmid, ha', hid, hbound, bind_ok]
    by_cases h1 : id < e'
    · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
      simp only [h1, ↓reduceIte]
      obtain ⟨lo1, hlo1, hrun⟩ := bind_lift_ok hrun
      have hrec := hcall () (s', e', lo1, len') _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
      simp only [hlo1, bind_ok]
      exact hrec
    · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
      simp only [h1, ↓reduceIte]
      by_cases h2 : id > e'
      · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
        simp only [h2, ↓reduceIte]
        exact hcall () (s', e', lo', mid) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
      · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
        simp only [h2, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hrun).1
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of the `Storage::same_packed` loop is the source loop's result. -/
theorem scope_backend.Storage.same_packed_loop_src {own : Option InputId} {s : scope_backend.Storage}
    {pn : scope_backend.PackedNode} {other : expr_ast.Node} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {slice : Slice U32} {off off1 len i : Usize}
    {q rest : Cursor pureSignature} {w : Unit ⊕ Unit}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed_loop s pn other n us slice off off1 len i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed_loop s pn other n us slice off off1 len i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.same_packed_loop s pn other n us slice off off1 len i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed_loop.eq_body] at h
  let spec : (i : Unit) →
      (scope_backend.Storage × scope_backend.PackedNode × expr_ast.Node × U32 ×
        expr_ast.universe_args.UniverseArgs × Slice U32 × Usize × Usize × Usize × Usize) →
      Cursor pureSignature → Unit ⊕ Unit → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.same_packed_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, pn, other, n, us, slice, off, off1, len, i) q w rest h hw hq
  intro _ ⟨s', pn', other', n', us', sl', off', off1', len', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.same_packed_loop]
  by_cases hlt : i' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, mid1, hv, hrun⟩ := bind_body_ok hrun
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        U32.Insts.Leap_kernelStoragePageRecord s'.level_args i2 = ok v :=
      arena_index_transfer .U32 hw'.base hq' hv
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨u, hu, hrun⟩ := bind_lift_ok hrun
    simp only [hi1, hi2, hv', hu, bind_ok]
    by_cases hne : (v != u) = true
    · replace hrun := (evalWith_dite_pos hne).symm.trans hrun
      simp only [hne, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hne).symm.trans hrun
      simp only [hne, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨i5, hi5, hrun⟩ := bind_lift_ok hrun
      have hrec := hcall () (s', pn', other', n', us', sl', off', off1', len', i5) _ _ _
        (MBody.evalWith_call_ok hrun) hw' hq1
      simp only [hi5, bind_ok]
      exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of `Storage::free_bound_lookup_base` is the source's lookup result. -/
theorem scope_backend.Storage.free_bound_lookup_base_src {own : Option InputId}
    {self : scope_backend.Storage} {e : U32} {q rest : Cursor pureSignature} {r : Option U32}
    (hw : ArenaWF self.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base self e).entry q = ok (r, rest)) :
    scope_backend.Storage.free_bound_lookup_base self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base.eq_body] at h
  unfold scope_backend.Storage.free_bound_lookup_base
  obtain ⟨len, hlen, h⟩ := body_bind_lift_ok h
  rw [hlen, bind_ok]
  by_cases hz : len = 0#usize
  · replace h := (body_dite_pos hz).symm.trans h
    simp only [hz, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hz).symm.trans h
    simp only [hz, ↓reduceIte]
    obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
    have hv' : scope_backend.Storage.free_bound_lookup_base_loop self e 0#usize len = ok v :=
      scope_backend.Storage.free_bound_lookup_base_loop_src hw hq hv
    rw [hv', bind_ok]
    cases v with
    | inl i => exact (body_lift_ok h).1
    | inr u => exact (body_lift_ok h).1

/-- A returning twin run of `Storage::unpack_packed` is the source's node read: the decode yields a `NodeView`
whose arm either wraps its payload or reads the nats or strs arena. -/
theorem scope_backend.Storage.unpack_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : expr_ast.Node}
    (hwe : ArenaWF self.extra) (hl : ArenaWF self.level_args)
    (hn : ArenaWF self.nats) (hs : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.unpack_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.eq_body] at h
  obtain ⟨pa, pb, pu, kind, flags, rng⟩ := p
  simp only [Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i3403169984.LeapRefinement.Host.Twin.Bodies.L003_7]
    at h
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view
  cases kind <;> dsimp only at h ⊢
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    obtain ⟨us, mid2, hus, h⟩ := body_bind_ok h
    have hus' : scope_backend.Storage.const_universe_args_from_packed self ⟨pa, pb, pu, scope_backend.PackedKind.Const, flags, rng⟩ = ok us :=
      scope_backend.Storage.const_universe_args_from_packed_src hl hq hus
    rw [hus', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨a, mid1, hc, hdec⟩ := body_bind_ok hdec
    have hc' : scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hwe hq hc
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    obtain ⟨v, hv, hval⟩ := bind_eq_ok hval
    obtain ⟨b, hb, hval⟩ := bind_eq_ok hval
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    simp only [hc', hv, hb, bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨a, mid1, hc, hdec⟩ := body_bind_ok hdec
    have hc' : scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hwe hq hc
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    obtain ⟨n, hnn, hval⟩ := bind_eq_ok hval
    obtain ⟨i, hi, hval⟩ := bind_eq_ok hval
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    simp only [hc', hnn, hi, bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
    obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord self.nats i = ok v :=
      arena_index_transfer .ArcBigUint hn.base hq hv
    simp only [hi, hv', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
    obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord self.strs i = ok v :=
      arena_index_transfer .ArcString hs.base hq hv
    simp only [hi, hv', bind_ok]
    exact (body_lift_ok h).1

/-- A returning twin run of `Storage::unpack` is the source's node read at the handle. -/
theorem scope_backend.Storage.unpack_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : expr_ast.Node}
    (hwp : ArenaWF self.packed) (hwe : ArenaWF self.extra) (hl : ArenaWF self.level_args)
    (hn : ArenaWF self.nats) (hs : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack self e).entry q = ok (r, rest)) :
    scope_backend.Storage.unpack self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack.eq_body] at h
  unfold scope_backend.Storage.unpack
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed i = ok pn :=
    arena_index_transfer .PackedNode hwp.base hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.unpack_packed_src hwe hl hn hs hq1 h

/-- A returning twin run of `StorageView::extra_at` is the source's read: the view's own slice below its length,
the store's arena past it. -/
theorem scope_backend.StorageView.extra_at_src {own : Option InputId} {self : scope_backend.StorageView}
    {idx : U32} {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.extra_at self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.extra_at self idx).entry q = ok (r, rest)) :
    scope_backend.StorageView.extra_at self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.extra_at.eq_body] at h
  unfold scope_backend.StorageView.extra_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  by_cases hlt : i < self.extra.len
  · replace h := (body_dite_pos hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact scope_backend.Storage.extra_at_slow_src hw hq h

/-- A returning twin run of `StorageView::packed_ref` is the source's read: the view's own slice below its length,
the store's arena past it. -/
theorem scope_backend.StorageView.packed_ref_src {own : Option InputId} {self : scope_backend.StorageView}
    {e : U32} {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.storage.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.packed_ref self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.packed_ref self e).entry q = ok (r, rest)) :
    scope_backend.StorageView.packed_ref self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.packed_ref.eq_body] at h
  unfold scope_backend.StorageView.packed_ref
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  by_cases hlt : i < self.packed.len
  · replace h := (body_dite_pos hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact scope_backend.Storage.packed_ref_slow_src hw hq h

/-- A returning twin run of `StorageView::polymorphic_at` is the source's flag test on the node the view reads. -/
theorem scope_backend.StorageView.polymorphic_at_src {own : Option InputId} {self : scope_backend.StorageView}
    {e : U32} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.storage.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at self e).entry q = ok (r, rest)) :
    scope_backend.StorageView.polymorphic_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at.eq_body] at h
  unfold scope_backend.StorageView.polymorphic_at
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.StorageView.packed_ref self e = ok pn :=
    scope_backend.StorageView.packed_ref_src hw hq hp
  rw [hp', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `Storage::free_slow` is the source's saturated free bound: the tail slot when the
handle is past the tail base and its entry is non-zero, else the base's search. -/
theorem scope_backend.Storage.free_slow_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : U32}
    (hw : ArenaWF self.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow self e).entry q = ok (r, rest)) :
    scope_backend.Storage.free_slow self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow.eq_body] at h
  unfold scope_backend.Storage.free_slow
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨off1, hoff, h⟩ := body_bind_lift_ok h
  rw [hoff, bind_ok]
  cases off1 with
  | none =>
    obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.Storage.free_bound_lookup_base self e = ok a :=
      scope_backend.Storage.free_bound_lookup_base_src hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  | some off =>
    dsimp only
    obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
    rw [hb, bind_ok]
    cases b with
    | none =>
      obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
      have hc' : scope_backend.Storage.free_bound_lookup_base self e = ok a :=
        scope_backend.Storage.free_bound_lookup_base_src hw hq hc
      rw [hc', bind_ok]
      exact (body_lift_ok h).1
    | some bound =>
      dsimp only
      by_cases hz : (bound != 0#u32) = true
      · replace h := (body_dite_pos hz).symm.trans h
        simp only [hz, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hz).symm.trans h
        simp only [hz, ↓reduceIte, Bool.false_eq_true]
        obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
        have hc' : scope_backend.Storage.free_bound_lookup_base self e = ok a :=
          scope_backend.Storage.free_bound_lookup_base_src hw hq hc
        rw [hc', bind_ok]
        exact (body_lift_ok h).1

/-- A returning twin run of `Storage::free_bound_lookup` is the source's lookup: a non-free node at the handle is
`none`, and a free node past the tail base reads the tail slot, else the base's search. -/
theorem scope_backend.Storage.free_bound_lookup_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : Option U32}
    (hw : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup self e).entry q = ok (r, rest)) :
    scope_backend.Storage.free_bound_lookup self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup.eq_body] at h
  unfold scope_backend.Storage.free_bound_lookup
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  nth_rewrite 1 [hi]
  rw [bind_ok]
  obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
  have ho' : verified_arena.Arena.try_get
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed i = ok o :=
    arena_try_get_transfer .PackedNode hw.base hq ho
  obtain ⟨pre, hpre⟩ := body_prefix _ _ ho
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [ho', bind_ok]
  cases o with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only
    obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
    rw [ha, bind_ok]
    by_cases hsat : a < scope_backend.FREE_SAT
    · replace h := (body_dite_pos hsat).symm.trans h
      simp only [hsat, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hsat).symm.trans h
      simp only [hsat, ↓reduceIte]
      obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
      rw [hi2, bind_ok]
      obtain ⟨off1, hoff, h⟩ := body_bind_lift_ok h
      rw [hoff, bind_ok]
      cases off1 with
      | none => exact scope_backend.Storage.free_bound_lookup_base_src hwfb hq1 h
      | some offv =>
        dsimp only
        obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
        rw [hb, bind_ok]
        cases b with
        | none => exact scope_backend.Storage.free_bound_lookup_base_src hwfb hq1 h
        | some bound =>
          dsimp only
          by_cases hz : (bound != 0#u32) = true
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte, Bool.false_eq_true]
            exact scope_backend.Storage.free_bound_lookup_base_src hwfb hq1 h

/-- A returning twin run of `Storage::meta_slow` is the source's metadata for the node: the free value is inline or
looked up, and the mask tag either names it or reads the wide-mask arena. -/
theorem scope_backend.Storage.meta_slow_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_slow self e p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_slow self e p).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_slow self e p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_slow.eq_body] at h
  unfold scope_backend.Storage.meta_slow
  obtain ⟨fi, hfi, h⟩ := body_bind_lift_ok h
  rw [hfi, bind_ok]
  by_cases hsat : fi < scope_backend.FREE_SAT
  · rw [dif_pos hsat] at h
    simp only [hsat, ↓reduceIte]
    obtain ⟨fv, hfv, h⟩ := body_bind_lift_ok h
    rw [hfv, bind_ok]
    obtain ⟨pl, hpl, h⟩ := body_bind_lift_ok h
    rw [hpl, bind_ok]
    obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
    rw [hmt, bind_ok]
    cases mt with
    | Inline u => dsimp only at h ⊢; exact (body_lift_ok h).1
    | AllShort => dsimp only at h ⊢; exact (body_lift_ok h).1
    | WideMask idx =>
      dsimp only at h ⊢
      obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
      rw [hi, bind_ok]
      obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
      have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          U64.Insts.Leap_kernelStoragePageRecord self.wide_masks idx = ok v :=
        arena_index_transfer (t := .U64) (a := self.wide_masks) (i := idx) hwm.base hq hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1
    | WideBound idx =>
      dsimp only at h ⊢
      obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
      have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          U64.Insts.Leap_kernelStoragePageRecord self.wide_masks idx = ok v :=
        arena_index_transfer (t := .U64) (a := self.wide_masks) (i := idx) hwm.base hq hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1
  · rw [dif_neg hsat] at h
    simp only [hsat, ↓reduceIte]
    obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
    obtain ⟨o1, midA, hl, hexp⟩ := body_bind_ok ho
    have hl' : scope_backend.Storage.free_bound_lookup self e = ok o1 :=
      scope_backend.Storage.free_bound_lookup_src hwp hwfb hq hl
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hl
    have hq1 : AllReplies (LegalReply pureClosures own) midA := allReplies_suffix (hpre ▸ hq)
    obtain ⟨-, rfl⟩ := body_lift_ok hexp
    rw [hl', bind_ok]
    rw [(body_lift_ok hexp).1, bind_ok]
    obtain ⟨pl, hpl, h⟩ := body_bind_lift_ok h
    rw [hpl, bind_ok]
    obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
    rw [hmt, bind_ok]
    cases mt with
    | Inline u => dsimp only at h ⊢; exact (body_lift_ok h).1
    | AllShort => dsimp only at h ⊢; exact (body_lift_ok h).1
    | WideMask idx =>
      dsimp only at h ⊢
      obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
      rw [hi, bind_ok]
      obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
      have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          U64.Insts.Leap_kernelStoragePageRecord self.wide_masks idx = ok v :=
        arena_index_transfer (t := .U64) (a := self.wide_masks) (i := idx) hwm.base hq1 hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1
    | WideBound idx =>
      dsimp only at h ⊢
      obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
      have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          U64.Insts.Leap_kernelStoragePageRecord self.wide_masks idx = ok v :=
        arena_index_transfer (t := .U64) (a := self.wide_masks) (i := idx) hwm.base hq1 hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1

/-- A returning twin run of `Storage::meta_from_packed` is the source's metadata: an inline mask tag builds the
`Meta` directly, otherwise `meta_slow` decides. -/
theorem scope_backend.Storage.meta_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_from_packed self e p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_from_packed self e p).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_from_packed self e p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_from_packed.eq_body] at h
  unfold scope_backend.Storage.meta_from_packed
  obtain ⟨fi, hfi, h⟩ := body_bind_lift_ok h
  rw [hfi, bind_ok]
  obtain ⟨wb, hwb, h⟩ := body_bind_lift_ok h
  rw [hwb, bind_ok]
  obtain ⟨an, han, h⟩ := body_bind_lift_ok h
  rw [han, bind_ok]
  by_cases hz : an = 0#u32
  · rw [dif_pos hz] at h
    simp only [hz, ↓reduceIte]
    by_cases hsat : fi < scope_backend.FREE_SAT
    · rw [dif_pos hsat] at h
      simp only [hsat, ↓reduceIte]
      exact (body_lift_ok h).1
    · rw [dif_neg hsat] at h
      simp only [hsat, ↓reduceIte]
      exact scope_backend.Storage.meta_slow_src hwp hwfb hwm hq h
  · rw [dif_neg hz] at h
    simp only [hz, ↓reduceIte]
    exact scope_backend.Storage.meta_slow_src hwp hwfb hwm hq h

/-- The `try_view_node` closure's `call_once` is `view_packed`. -/
theorem scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PackedNodeNodeView.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.try_view_node.closure} {p : scope_backend.PackedNode}
    {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF c.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PackedNodeNodeView.call_once
        c p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PackedNodeNodeView.call_once
        c p).entry q = ok (r, rest)) :
    scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PackedNodeNodeView.call_once c p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PackedNodeNodeView.call_once.eq_body]
    at h
  exact scope_backend.Storage.view_packed_src hw hq h

/-- The `try_meta_at` closure's `call_once` is `meta_from_packed` at the closure's own store and handle. -/
theorem scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.try_meta_at.closure} {p : scope_backend.PackedNode}
    {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF c.1.packed) (hwfb : ArenaWF c.1.free_bounds) (hwm : ArenaWF c.1.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once
        c p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once
        c p).entry q = ok (r, rest)) :
    scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once c p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once.eq_body]
    at h
  exact scope_backend.Storage.meta_from_packed_src hwp hwfb hwm hq h

/-- The `decode_view` closure's `call_once` is `StorageView::extra_at`. -/
theorem scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {own : Option InputId} {c : scope_backend.StorageView.decode_view.closure} {idx : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c idx).entry q = ok (r, rest)) :
    scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body]
    at h
  exact scope_backend.StorageView.extra_at_src hw hq h

/-- A returning twin run of `Storage::meta_at` is the source's metadata at the handle. -/
theorem scope_backend.Storage.meta_at_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_at self e).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_at.eq_body] at h
  unfold scope_backend.Storage.meta_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed i = ok pn :=
    arena_index_transfer .PackedNode hwp.base hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.meta_from_packed_src hwp hwfb hwm hq1 h

/-- The `meta_of` closure's `call` is `meta_at`. -/
theorem scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
    {own : Option InputId} {c : scope_backend.Storage.meta_of.closure} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF c.packed) (hwfb : ArenaWF c.free_bounds) (hwm : ArenaWF c.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call
        c e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call
        c e).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call c e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call.eq_body]
    at h
  exact scope_backend.Storage.meta_at_src hwp hwfb hwm hq h

/-- A returning twin run of `Storage::meta_of` is the source's metadata for the node. -/
theorem scope_backend.Storage.meta_of_src {own : Option InputId} {self : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {q rest : Cursor pureSignature} {r : Option scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of self node leaf).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of self node leaf).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_of self node leaf = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.eq_body] at h
  unfold scope_backend.Storage.meta_of
  cases node <;> dsimp only at h ⊢
  all_goals first
    | exact (body_lift_ok h).1
    | (obtain ⟨m1, mid1, hc1, h⟩ := body_bind_ok h
       have hc1' := scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
         hwp hwfb hwm hq hc1
       obtain ⟨p1, hp1⟩ := body_prefix _ _ hc1
       have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
       rw [hc1', bind_ok]
       first
       | exact (body_lift_ok h).1
       | (obtain ⟨m2, mid2, hc2, h⟩ := body_bind_ok h
          have hc2' := scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
            hwp hwfb hwm hq1 hc2
          obtain ⟨p2, hp2⟩ := body_prefix _ _ hc2
          have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp2 ▸ hq1)
          rw [hc2', bind_ok]
          first
          | exact (body_lift_ok h).1
          | (obtain ⟨m3, mid3, hc3, h⟩ := body_bind_ok h
             have hc3' := scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
               hwp hwfb hwm hq2 hc3
             rw [hc3', bind_ok]
             exact (body_lift_ok h).1)))

/-- A returning twin run of `Storage::push_node_slow` is the source's node push. -/
theorem scope_backend.Storage.push_node_slow_src {own : Option InputId} {self : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {q rest : Cursor pureSignature}
    {r : Option U32 × scope_backend.Storage}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow self node leaf).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow self node leaf).entry q = ok (r, rest)) :
    scope_backend.Storage.push_node_slow self node leaf = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow.eq_body] at h
  unfold scope_backend.Storage.push_node_slow
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  have hm' : scope_backend.Storage.meta_of self node leaf = ok m :=
    scope_backend.Storage.meta_of_src hwp hwfb hwm hq hm
  obtain ⟨p, hp⟩ := body_prefix _ _ hm
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hp ▸ hq)
  rw [hm', bind_ok]
  cases m with
  | none => exact (body_lift_ok h).1
  | some val => exact (body_lift_ok h).1

/-- A returning twin run of `StorageView::decode_view` is the source's view of the packed node, at the view's own
store. -/
theorem scope_backend.StorageView.decode_view_src {own : Option InputId} {self : scope_backend.StorageView}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view self p).entry q = ok (r, rest)) :
    scope_backend.StorageView.decode_view self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.eq_body] at h
  simp only [Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i1621744803.LeapRefinement.Host.Twin.Bodies.L003_7]
    at h
  unfold scope_backend.StorageView.decode_view scope_backend.PackedNode.decode_view
  obtain ⟨pa, pb, pu, kind, flags, rng⟩ := p
  cases kind <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1

/-- A returning twin run of `StorageView::view_node` is the source's view of the node: the view's own packed read,
decoded against the same store. -/
theorem scope_backend.StorageView.view_node_src {own : Option InputId} {self : scope_backend.StorageView}
    {e : U32} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.storage.packed) (hwe : ArenaWF self.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.view_node self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.view_node self e).entry q = ok (r, rest)) :
    scope_backend.StorageView.view_node self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.view_node.eq_body] at h
  unfold scope_backend.StorageView.view_node
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.StorageView.packed_ref self e = ok pn :=
    scope_backend.StorageView.packed_ref_src hw hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.StorageView.decode_view_src hwe hq1 h

/-- A returning twin run of `TermHints::insert` is the source's insert: a fresh tag is recorded in the heads interner
and chained from the previous one, and an existing tag is remapped. -/
theorem scope_backend.TermHints.insert_src {self : scope_backend.TermHints} {tag id : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : scope_backend.TermHints}
    (hfmH : ∀ fm, (alloc.sync.Arc.deref self.heads.base).flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmP : ∀ fm, (alloc.sync.Arc.deref self.previous.base).flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert self tag id).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert self tag id).entry q = ok (r, rest)) :
    scope_backend.TermHints.insert self tag id = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert.eq_body] at h
  unfold scope_backend.TermHints.insert
  obtain ⟨mi, hmi, h⟩ := body_bind_lift_ok h
  rw [hmi, bind_ok]
  obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
  have ho' := Leap.Host.Transfer.verified_interner.Interner.get_U32_src
    (self := self.heads) (key := tag) hfmH hq ho
  obtain ⟨p0, hp0⟩ := body_prefix _ _ ho
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hp0 ▸ hq)
  rw [ho', bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    obtain ⟨hd, mid2, hi1, h⟩ := body_bind_ok h
    have hi1' := Leap.Host.Transfer.verified_interner.Interner.insert_U32_src
      (self := self.heads) (key := tag) (value := id) hfmH hq1 hi1
    rw [hi1', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨pv, mid2, hp, h⟩ := body_bind_ok h
    have hp' := Leap.Host.Transfer.verified_interner.Interner.insert_U32_src
      (self := self.previous) (key := id) (value := val) hfmP hq1 hp
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hp
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp1 ▸ hq1)
    rw [hp', bind_ok]
    obtain ⟨hd, mid3, hi2, h⟩ := body_bind_ok h
    have hi2' := Leap.Host.Transfer.verified_interner.Interner.insert_U32_src
      (self := self.heads) (key := tag) (value := id) hfmH hq2 hi2
    rw [hi2', bind_ok]
    exact (body_lift_ok h).1

end Leap.Host.Transfer
