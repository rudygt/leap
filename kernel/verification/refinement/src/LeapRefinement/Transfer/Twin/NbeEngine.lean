module

public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.Term
public import LeapRefinement.Transfer.Twin.VerifiedLevelScope
public import LeapRefinement.Transfer.Twin.NbeView
public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Transfers for the `nbe.Engine` sources, bottom-up by level. `unknown_decl` is
`Environment::unknown_constant` followed by a site-free `Engine::fail`, so it goes on
`env.Environment.unknown_constant_src`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Engine::unknown_decl` on a cursor of legal replies gives the source equation. -/
theorem nbe.Engine.unknown_decl_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Fail × nbe.Engine}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).entry q = ok (r, rest)) :
    nbe.Engine.unknown_decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl.eq_body] at h
  unfold nbe.Engine.unknown_decl
  obtain ⟨e1, mid, he, h⟩ := body_bind_ok h
  have he' : env.Environment.unknown_constant self.env n = ok e1 :=
    env.Environment.unknown_constant_src hw hq he
  rw [he', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Engine::positive_under_loop` on a cursor of legal replies gives the source equation.
The loop carries its whole state in the tuple; its only read is `term.Universes::positive` on the store's universes,
and the recursive call is in tail position. -/
theorem nbe.Engine.positive_under_loop_src {s : nbe.Store} {own : Option InputId}
    {params args : Slice U32} {p : U32} {i : Usize}
    {q rest : Cursor pureSignature} {w : Sum Bool Unit}
    (hw : ArenaWF s.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop params args s p i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop params args s p i).entry q =
      ok (w, rest)) :
    nbe.Engine.positive_under_loop params args s p i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : Slice U32 × Slice U32 × nbe.Store × U32 × Usize)
      (q : Cursor pureSignature) (w : Sum Bool Unit) _ => ArenaWF x.2.2.1.u.levels →
      AllReplies (LegalReply pureClosures own) q →
      nbe.Engine.positive_under_loop x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = ok w)
    _ ?_ () (params, args, s, p, i) q w rest h hw hq
  intro _ ⟨params', args', s', p', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [nbe.Engine.positive_under_loop]
  by_cases hi : i' < Slice.len params'
  · replace hrun := (evalWith_dite_pos hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    obtain ⟨i2, h2, hrun⟩ := bind_lift_ok hrun
    rw [h2, bind_ok]
    by_cases hp : i2 = p'
    · replace hrun := (evalWith_dite_pos hp).symm.trans hrun
      simp only [hp, ↓reduceIte]
      obtain ⟨i3, h3, hrun⟩ := bind_lift_ok hrun
      rw [h3, bind_ok]
      obtain ⟨b, mid2, hpos, hrun⟩ := bind_body_ok hrun
      have hpos' : term.Universes.positive s'.u i3 = ok b :=
        term.Universes.positive_src (self := s'.u) (a := i3) (r := b) hw' hq' hpos
      rw [hpos', bind_ok]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hp).symm.trans hrun
      simp only [hp, ↓reduceIte]
      obtain ⟨i3, h3, hrun⟩ := bind_lift_ok hrun
      rw [h3, bind_ok]
      exact hcall () (params', args', s', p', i3) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq'
  · replace hrun := (evalWith_dite_neg hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `check_constant`'s first closure on a cursor of legal replies gives the source
equation: it destructures its capture, derefs the slice and reads `term::Universes::level_allowed`. -/
theorem
    nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut_src
    {c : nbe.Engine.check_constant.closure} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine.check_constant.closure}
    (hw : ArenaWF c.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut c args).entry q =
      ok (r, rest)) :
    nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut.eq_body] at h
  unfold nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut
  obtain ⟨u, v⟩ := c
  show (do let b ← u.level_allowed args v.deref
           ok (decide ¬b = true, (u, v))) = ok r
  obtain ⟨b, mid, hall, h⟩ := body_bind_ok h
  have hall' : term.Universes.level_allowed u args v.deref = ok b :=
    term.Universes.level_allowed_src hw hq hall
  rw [hall', bind_ok]
  exact (body_lift_ok h).1

/-- The same for `check_constant`'s second closure (`closure_1`), which has the identical shape. -/
theorem
    nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut_src
    {c : nbe.Engine.check_constant.closure_1} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine.check_constant.closure_1}
    (hw : ArenaWF c.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut c args).entry q =
      ok (r, rest)) :
    nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut.eq_body] at h
  unfold nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut
  obtain ⟨u, v⟩ := c
  show (do let b ← u.level_allowed args v.deref
           ok (decide ¬b = true, (u, v))) = ok r
  obtain ⟨b, mid, hall, h⟩ := body_bind_ok h
  have hall' : term.Universes.level_allowed u args v.deref = ok b :=
    term.Universes.level_allowed_src hw hq hall
  rw [hall', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `nbe::mask_slow` on a cursor of legal replies gives the source equation: the twin is the
plain delegation `scope_backend::Storage::mask_at t.scope e`, so it is that transfer. -/
theorem nbe.mask_slow_src {t : term.Terms} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF t.scope.packed) (hwm : ArenaWF t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.mask_slow t e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.mask_slow t e).entry q = ok (r, rest)) :
    nbe.mask_slow t e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.mask_slow.eq_body] at h
  unfold nbe.mask_slow
  exact scope_backend.Storage.mask_at_src hw hwm hq h

/-- A returning pure run of `closure` on a cursor of legal replies gives the source equation: the
`FnMut` closure's run, then a site-free projection of its pair. -/
theorem
    nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once_src
    {c : nbe.Engine.check_constant.closure} {i : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once c i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once c i).entry q = ok (r, rest)) :
    nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once c i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once.eq_body] at h
  unfold nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once
  obtain ⟨a, mid, hcm, h⟩ := body_bind_ok h
  have hcm' : nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut c i = ok a :=
    nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut_src hw hq hcm
  rw [hcm', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `closure_1` on a cursor of legal replies gives the source equation: the
`FnMut` closure's run, then a site-free projection of its pair. -/
theorem
    nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4Shared1U32Bool.call_once_src
    {c : nbe.Engine.check_constant.closure_1} {i : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4Shared1U32Bool.call_once c i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4Shared1U32Bool.call_once c i).entry q = ok (r, rest)) :
    nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4Shared1U32Bool.call_once c i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4Shared1U32Bool.call_once.eq_body] at h
  unfold nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4Shared1U32Bool.call_once
  obtain ⟨a, mid, hcm, h⟩ := body_bind_ok h
  have hcm' : nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut c i = ok a :=
    nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut_src hw hq hcm
  rw [hcm', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Engine::decl` on a cursor of legal replies gives the source equation: `get_opt` on the
decls map, and `unknown_decl` (which reads the names arena) on its `none` branch. -/
theorem nbe.Engine.decl_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result env.Decl nbe.Fail × nbe.Engine}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl self n).entry q = ok (r, rest)) :
    nbe.Engine.decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.decl.eq_body] at h
  unfold nbe.Engine.decl
  obtain ⟨a, mid, hgo, h⟩ := body_bind_ok h
  have hgo' : env.Environment.get_opt self.env n = ok a :=
    env.Environment.get_opt_src hfm hq hgo
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hgo
  have hqm : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
  rw [hgo', bind_ok]
  cases a with
  | none =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hud, h⟩ := body_bind_ok h
    have hud' : nbe.Engine.unknown_decl self n = ok b :=
      nbe.Engine.unknown_decl_src hw hqm hud
    rw [hud', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- A returning pure run of `Engine::subst_root` on a cursor of legal replies gives the source equation: `decl`, then
`View::identity_levels` on the view it carries, with a site-free tail (the `ROOT` case and the table lookups). -/
theorem nbe.Engine.subst_root_src {self : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hv : ∀ u : nbe.Engine, ∀ v : nbe.View, nbe.Engine.view u = ok v → ArenaWF v.s.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root self n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root self n levels).entry q = ok (r, rest)) :
    nbe.Engine.subst_root self n levels = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root.eq_body] at h
  unfold nbe.Engine.subst_root
  obtain ⟨a, mid, hd, h⟩ := body_bind_ok h
  have hd' : nbe.Engine.decl self n = ok a := nbe.Engine.decl_src hfm hw hq hd
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hd
  have hqm : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
  rw [hd', bind_ok]
  obtain ⟨res, eng⟩ := a
  cases res with
  | Err f =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Ok d =>
    first
      | show Std.bind (nbe.Engine.view eng) _ = Result.ok r
      | show Bind.bind (nbe.Engine.view eng) _ = Result.ok r
    obtain ⟨v, h1, h⟩ := body_bind_lift_ok h
    have hview : nbe.Engine.view eng = ok v := h1
    rw [h1]
    first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
    dsimp only
    first
      | show Std.bind (v.identity_levels d.params.deref levels) _ = Result.ok r
      | show Bind.bind (v.identity_levels d.params.deref levels) _ = Result.ok r
    obtain ⟨il, mid2, hil, h⟩ := body_bind_ok h
    have hil' : nbe.View.identity_levels v d.params.deref levels = ok il :=
      Leap.Host.Transfer.nbe.View.identity_levels_src (hv eng v hview) hqm hil
    rw [hil', bind_ok]
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end
