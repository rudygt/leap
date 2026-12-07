import Layered.Session.FormerSite
import Layered.Check.GenerateInnerCalls

/-!
# Runs of the cut at the former check

A returned run of the generated calls reaches the former check in their cut: the cut throws the
arguments of the actual call of `check_formers_and_domains`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Layered.Check

namespace Layered.Session

theorem FormerCut.run_liftR_bind {α β : Type} {y : Result α} {a : α} (hy : y = .ok a) (f : α → FormerCut β) :
    (liftR y >>= f).run = (f a).run := by
  subst hy
  change ExceptT.run (ExceptT.bind (ExceptT.lift (.ok a)) f) = ExceptT.run (f a)
  simp only [ExceptT.run, ExceptT.bind, ExceptT.lift, ExceptT.mk]
  rw [show (Result.ok a : Result α) = pure a from rfl, map_pure, pure_bind]
  rfl

theorem FormerCut.run_throw {β : Type} (a : FormerArgs) : (throw a : FormerCut β).run = .ok (.error a) := rfl

/-- A returned `generate_inner` reached its former check: the cut throws the arguments of that call. -/
theorem generateInnerCut_reached {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {r}
    (run : inductive.generate_inner input inds ctors recnames = .ok (r, out)) :
    ∃ a : FormerArgs, (generateInnerCut input inds ctors).run = .ok (.error a) ∧ a.inds = inds ∧ a.ctors = ctors ∧
      ∃ res, inductive.check_formers_and_domains a.ck inds ctors a.np (alloc.vec.Vec.new U32) = .ok res ∧
        (∀ val, r = .Ok val → ∃ v, res.1 = .Ok v) := by
  unfold inductive.generate_inner at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  obtain ⟨m, hm, run⟩ := bind_eq_ok run
  obtain ⟨names, hn, run⟩ := bind_eq_ok run
  obtain ⟨i1, hi1, run⟩ := bind_eq_ok run
  obtain ⟨paramInd, hParamInd, run⟩ := bind_eq_ok run
  obtain ⟨ps, hps, run⟩ := bind_eq_ok run
  obtain ⟨⟨levels, t⟩, hpl, run⟩ := bind_eq_ok run
  obtain ⟨safetyInd, hSafetyInd, run⟩ := bind_eq_ok run
  obtain ⟨⟨ctx, input1⟩, hctx, run⟩ := bind_eq_ok run
  obtain ⟨c, hc, run⟩ := bind_eq_ok run
  obtain ⟨⟨store, input2⟩, hst, run⟩ := bind_eq_ok run
  obtain ⟨⟨t1, d⟩, ht1, run⟩ := bind_eq_ok run
  obtain ⟨c1, hc1, run⟩ := bind_eq_ok run
  obtain ⟨v, hv, run⟩ := bind_eq_ok run
  obtain ⟨ck, hck, run⟩ := bind_eq_ok run
  obtain ⟨⟨res, ck1, params⟩, hfd, run⟩ := bind_eq_ok run
  refine ⟨⟨ck, inds, ctors, i1.params⟩, ?_, rfl, rfl, (res, ck1, params), hfd, ?_⟩
  · unfold generateInnerCut
    rw [FormerCut.run_liftR_bind hi, FormerCut.run_liftR_bind hm, FormerCut.run_liftR_bind hn,
      FormerCut.run_liftR_bind hi1, FormerCut.run_liftR_bind hParamInd, FormerCut.run_liftR_bind hps,
      FormerCut.run_liftR_bind hpl, FormerCut.run_liftR_bind hSafetyInd,
      FormerCut.run_liftR_bind hctx, FormerCut.run_liftR_bind hc, FormerCut.run_liftR_bind hst,
      FormerCut.run_liftR_bind ht1, FormerCut.run_liftR_bind hc1, FormerCut.run_liftR_bind hv,
      FormerCut.run_liftR_bind hck, FormerCut.run_throw]
  · intro val hr
    subst hr
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases res with
    | Ok v => exact ⟨v, rfl⟩
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1

private theorem map_err_ok {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E}
    {f : O} {y : T} (h : core.result.Result.map_err inst r f = .ok (.Ok y)) : r = .Ok y := by
  cases r with
  | Ok v => cases Result.ok_injective h; rfl
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- A successful `generate` ran a successful `generate_inner`. -/
theorem generate_inner_of_generate {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {val}
    (run : inductive.generate input inds ctors recnames = .ok (.Ok val, out)) :
    ∃ out', inductive.generate_inner input inds ctors recnames = .ok (.Ok val, out') := by
  unfold inductive.generate at run
  obtain ⟨⟨r, input1⟩, h1, run⟩ := bind_eq_ok run
  obtain ⟨r1, hm, run⟩ := bind_eq_ok run
  cases (Prod.mk.inj (Result.ok_injective run)).1
  exact ⟨input1, by rw [h1, map_err_ok hm]⟩

/-- The site's arguments with a successful former check. -/
def SiteReached {α : Type} (x : FormerCut α) : Prop :=
  ∃ a : FormerArgs, x.run = .ok (.error a) ∧
    ∃ v ck ps, inductive.check_formers_and_domains a.ck a.inds a.ctors a.np (alloc.vec.Vec.new U32) =
      .ok (.Ok v, ck, ps)

theorem SiteReached.of_inner {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {val}
    (run : inductive.generate_inner input inds ctors recnames = .ok (.Ok val, out)) :
    SiteReached (generateInnerCut input inds ctors) := by
  obtain ⟨a, hrun, hi, hc, ⟨r, ck, ps⟩, hfd, hok⟩ := generateInnerCut_reached run
  obtain ⟨v, hv⟩ := hok val rfl
  simp only at hv
  subst hv hi hc
  exact ⟨a, hrun, v, ck, ps, hfd⟩

theorem FormerCut.run_bind_error {α β : Type} {x : FormerCut α} {a : FormerArgs} (hx : x.run = .ok (.error a))
    (f : α → FormerCut β) : (x >>= f).run = .ok (.error a) := by
  change ExceptT.run (ExceptT.bind x f) = _
  simp only [ExceptT.run, ExceptT.bind, ExceptT.mk]
  change (x.run >>= ExceptT.bindCont f) = _
  rw [hx, show (Result.ok (Except.error a) : Result (Except FormerArgs α)) = pure (Except.error a) from rfl,
    pure_bind]
  rfl

theorem SiteReached.bind {α β : Type} {x : FormerCut α} (h : SiteReached x) (f : α → FormerCut β) :
    SiteReached (x >>= f) := by
  obtain ⟨a, hrun, rest⟩ := h
  exact ⟨a, FormerCut.run_bind_error hrun f, rest⟩

theorem SiteReached.liftR_bind {α β : Type} {y : Result α} {a : α} (hy : y = .ok a) {f : α → FormerCut β}
    (h : SiteReached (f a)) : SiteReached (liftR y >>= f) := by
  obtain ⟨b, hrun, rest⟩ := h
  exact ⟨b, (FormerCut.run_liftR_bind hy f).trans hrun, rest⟩

/-- A successful saved auxiliary generation reached the former check of the expanded families. -/
theorem SiteReached.of_saved {input out : parse.Input} {nested : inductive.Nested} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {auxrecnames : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)} {val}
    (run : parse.Input.with_saved_decls
      inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic
      input (nested, inds, ctors, auxrecnames, recmap) = .ok (.Ok val, out)) :
    SiteReached (savedAuxiliaryCut input nested) := by
  unfold parse.Input.with_saved_decls at run
  obtain ⟨⟨saved, e⟩, hsave, run⟩ := bind_eq_ok run
  obtain ⟨⟨r, self1⟩, hg, run⟩ := bind_eq_ok run
  have hr : ∃ v, r = .Ok v := by
    cases r with
    | Ok v => exact ⟨v, rfl⟩
    | Err _ =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨v, rfl⟩ := hr
  unfold parse.Input.guarded at hg
  obtain ⟨⟨r', self2⟩, hcall, hg⟩ := bind_eq_ok hg
  cases (Prod.mk.inj (Result.ok_injective hg)).1
  simp only [inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once,
    inductive.generate_auxiliary] at hcall
  obtain ⟨⟨r0, input1⟩, hgen, hcall⟩ := bind_eq_ok hcall
  obtain ⟨r1, hm, hcall⟩ := bind_eq_ok hcall
  have hr1 : ∃ w, r1 = .Ok w := by
    cases r1 with
    | Ok w => exact ⟨w, rfl⟩
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  obtain ⟨w, rfl⟩ := hr1
  rw [map_err_ok hm] at hgen
  obtain ⟨_, hin⟩ := generate_inner_of_generate hgen
  unfold savedAuxiliaryCut
  exact SiteReached.liftR_bind hsave (SiteReached.of_inner hin)

/-- A successful `generate_nested` on generated records reached its former check. -/
theorem SiteReached.of_nested {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {val}
    (run : inductive.generate_nested input inds ctors recnames .Generated = .ok (.Ok val, out)) :
    SiteReached (generateNestedCut input inds ctors recnames) := by
  unfold inductive.generate_nested at run
  obtain ⟨⟨r, input1⟩, hnew, run⟩ := bind_eq_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok nst =>
  obtain ⟨⟨r1, val1, input2⟩, hrep, run⟩ := bind_eq_ok run
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨r2, hgo, run⟩ := bind_eq_ok run
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  simp only [bind_ok] at run
  unfold generateNestedCut
  refine SiteReached.liftR_bind hnew (SiteReached.liftR_bind hrep (SiteReached.liftR_bind hgo ?_))
  dsimp only
  split at run
  · rename_i h0
    simp only [h0, ↓reduceIte]
    obtain ⟨⟨r3, input3⟩, hgen, run⟩ := bind_eq_ok run
    cases r3 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok v2 =>
    obtain ⟨_, hin⟩ := generate_inner_of_generate hgen
    exact (SiteReached.of_inner hin).bind _
  · rename_i h0
    simp only [h0, ↓reduceIte]
    obtain ⟨nested, hset, run⟩ := bind_eq_ok run
    obtain ⟨⟨r3, input3⟩, hrn, run⟩ := bind_eq_ok run
    cases r3 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok v2 =>
    obtain ⟨⟨r4, input4⟩, hsaved, run⟩ := bind_eq_ok run
    cases r4 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok v3 =>
    refine SiteReached.liftR_bind hset (SiteReached.liftR_bind hrn ?_)
    exact (SiteReached.of_saved hsaved).bind _

/-- A successful `check_block` on generated records reached its former check. -/
theorem SiteReached.of_check_block {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (run : inductive.check_block input inds ctors header .Generated = .ok (.Ok (), out)) :
    SiteReached (checkBlockCut input inds ctors header) := by
  unfold inductive.check_block at run
  obtain ⟨input1, hrec, run⟩ := bind_eq_ok run
  obtain ⟨r, hclosed, run⟩ := bind_eq_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨r1, input2⟩, hlit, run⟩ := bind_eq_ok run
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨s4, hs4, run⟩ := bind_eq_ok run
  obtain ⟨s7, hs7, hs4⟩ := bind_eq_ok hs4
  obtain ⟨r2, hres, hs4⟩ := bind_eq_ok hs4
  cases r2 with
  | Err _ =>
    cases Result.ok_injective hs4
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok used =>
  cases Result.ok_injective hs4
  dsimp only at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  obtain ⟨r3, hmeta, run⟩ := bind_eq_ok run
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨r4, hcp, run⟩ := bind_eq_ok run
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨r5, hrej, run⟩ := bind_eq_ok run
  cases r5 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨recnames, input4⟩, hrn, run⟩ := bind_eq_ok run
  obtain ⟨r6, hcrn, run⟩ := bind_eq_ok run
  cases r6 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨r7, input5⟩, hgn, run⟩ := bind_eq_ok run
  cases r7 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok val =>
  unfold checkBlockCut
  refine SiteReached.liftR_bind hrec (SiteReached.liftR_bind hclosed ?_)
  dsimp only
  refine SiteReached.liftR_bind hlit ?_
  dsimp only
  refine SiteReached.liftR_bind hs7 (SiteReached.liftR_bind hres ?_)
  dsimp only
  refine SiteReached.liftR_bind hi (SiteReached.liftR_bind hmeta ?_)
  dsimp only
  refine SiteReached.liftR_bind hcp ?_
  dsimp only
  refine SiteReached.liftR_bind hrej ?_
  dsimp only
  refine SiteReached.liftR_bind hrn (SiteReached.liftR_bind hcrn ?_)
  dsimp only
  exact (SiteReached.of_nested hgn).bind _

/-- The constructor loop of `add_typed` stops early only with a refusal. -/
theorem add_typed_loop0_loop0_stop :
    ∀ iter input i names inds ctors iter1 i1 b nm res,
      inductive.add_typed_loop0_loop0 iter input i names inds ctors iter1 i1 b nm = .ok res →
      ∀ r, res = Sum.inr r → ∃ e, r = .Err e := by
  partial_induct inductive.add_typed_loop0_loop0
  intro loop ih iter input i names inds ctors iter1 i1 b nm res run r hr
  subst hr
  obtain ⟨⟨o, iter2⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none => cases Result.ok_injective run
  | some p =>
  obtain ⟨index, c⟩ := p
  obtain ⟨r0, _, run⟩ := bind_eq_ok run
  obtain ⟨r1, _, run⟩ := bind_eq_ok run
  obtain ⟨s0, hs, run⟩ := bind_eq_ok run
  cases s0 with
  | inl r2 =>
    cases Result.ok_injective run
    cases r1 with
    | Ok val =>
      obtain ⟨r3, _, hs⟩ := bind_eq_ok hs
      cases r3 with
      | Ok val1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Err e => cases Result.ok_injective hs; exact ⟨e, rfl⟩
    | Err e =>
      obtain ⟨e1, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs; exact ⟨e1, rfl⟩
  | inr t =>
    exact ih _ _ _ _ _ _ _ _ _ _ _ run r rfl

/-- A successful loop of `add_typed` reached the former check. -/
theorem SiteReached.of_add_typed_loop (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter inds ctors res, inductive.add_typed_loop0 iter input i names inds ctors = .ok res →
      res.1 = .Ok () → SiteReached (addTypedLoopCut iter input i names inds ctors) := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors res run hres
  obtain ⟨⟨o, iter1⟩, hnext, run⟩ := bind_eq_ok run
  rw [addTypedLoopCut]
  refine SiteReached.liftR_bind hnext ?_
  dsimp only
  cases o with
  | none =>
    dsimp only at run ⊢
    obtain ⟨⟨r, input1⟩, hbh, run⟩ := bind_eq_ok run
    cases r with
    | Err _ => cases Result.ok_injective run; cases hres
    | Ok val =>
    obtain ⟨r1, hoc, run⟩ := bind_eq_ok run
    cases r1 with
    | Err _ => cases Result.ok_injective run; cases hres
    | Ok val1 =>
    refine SiteReached.liftR_bind hbh ?_
    dsimp only
    refine SiteReached.liftR_bind hoc ?_
    dsimp only
    obtain ⟨r, out⟩ := res
    simp only at hres
    subst hres
    exact SiteReached.of_check_block run
  | some i1 =>
    dsimp only at run ⊢
    obtain ⟨i2, hi2, run⟩ := bind_eq_ok run
    obtain ⟨m, hm, run⟩ := bind_eq_ok run
    obtain ⟨cn, hcn, run⟩ := bind_eq_ok run
    obtain ⟨r, hdecl, run⟩ := bind_eq_ok run
    cases r with
    | Err _ => cases Result.ok_injective run; cases hres
    | Ok val =>
    obtain ⟨i3, hi3, run⟩ := bind_eq_ok run
    obtain ⟨i4, hi4, run⟩ := bind_eq_ok run
    obtain ⟨v, hv, run⟩ := bind_eq_ok run
    obtain ⟨inds1, hpush, run⟩ := bind_eq_ok run
    obtain ⟨ii, hii, run⟩ := bind_eq_ok run
    obtain ⟨iter2, hen, run⟩ := bind_eq_ok run
    obtain ⟨s1, hloop, run⟩ := bind_eq_ok run
    refine SiteReached.liftR_bind hi2 (SiteReached.liftR_bind hm (SiteReached.liftR_bind hcn
      (SiteReached.liftR_bind hdecl ?_)))
    dsimp only
    refine SiteReached.liftR_bind hi3 (SiteReached.liftR_bind hi4 (SiteReached.liftR_bind hv
      (SiteReached.liftR_bind hpush (SiteReached.liftR_bind hii (SiteReached.liftR_bind hen
      (SiteReached.liftR_bind hloop ?_))))))
    cases s1 with
    | inl v1 => exact ih _ _ _ _ run hres
    | inr r1 =>
      obtain ⟨e, rfl⟩ := add_typed_loop0_loop0_stop _ _ _ _ _ _ _ _ _ _ _ hloop r1 rfl
      cases Result.ok_injective run; cases hres

/-- A successful `add_typed` reached its former check. -/
theorem SiteReached.of_add_typed {input temp : parse.Input} {block : declaration.InductiveBlock}
    (run : inductive.add_typed input block = .ok (.Ok (), temp)) : SiteReached (formerSite input block) := by
  unfold inductive.add_typed at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  obtain ⟨m, hm, run⟩ := bind_eq_ok run
  obtain ⟨names, hn, run⟩ := bind_eq_ok run
  obtain ⟨iter, hit, run⟩ := bind_eq_ok run
  unfold formerSite
  exact SiteReached.liftR_bind hi (SiteReached.liftR_bind hm (SiteReached.liftR_bind hn
    (SiteReached.liftR_bind hit (SiteReached.of_add_typed_loop _ _ _ _ _ _ _ run rfl))))

/-- A successful block entry reached its former check. -/
theorem BlockEntry.siteReached {fullInd : Bool} {b : BuildIdentity} {A : Call → Prop} (e : BlockEntry fullInd b A)
    (success : e.res = .Ok ()) : SiteReached (formerSite e.inp e.blk) := by
  obtain ⟨temp, h⟩ := e.inner
  rw [success] at h
  exact SiteReached.of_add_typed h

end Layered.Session
