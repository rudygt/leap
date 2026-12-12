import Layered.Session.ValidateMap
import Layered.Session.CheckerRun
import Layered.Check.TermsPrivExt
import Layered.Check.BuiltinsValidateFrame

/-!
# Checker runs grow the three term arenas

Every write a checker makes to its terms appends to the node, metadata or level arena (`TermArenaGrowth`): node
construction, level interning, binding over locals and abstraction. So does `builtins::validate`, on every verdict.
With the store invariants of `TermsPrivExt`, the grown arenas keep every cell of the metadata arena as well as of
the node and level arenas.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

theorem TermArenaGrowth.of_eq {a b : term.Terms} (h : a = b) : TermArenaGrowth a b := h ▸ TermArenaGrowth.refl a

open Lean Elab Tactic Meta in
/-- Close `TermArenaGrowth x y` by chaining the recorded growth facts and term equalities from `x` to `y`. -/
partial def growthChain (fuel : Nat) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "growth_chain: no path"
  let g := (← instantiateMVars (← getMainTarget)).consumeMData
  unless g.isAppOfArity ``TermArenaGrowth 2 do throwError "growth_chain: not a growth goal"
  let x := g.getArg! 0
  let y := g.getArg! 1
  if ← isDefEq x y then
    evalTactic (← `(tactic| exact TermArenaGrowth.refl _))
    return
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let ty := (← instantiateMVars ld.type).consumeMData
    let step? : Option Expr ←
      if ty.isAppOfArity ``TermArenaGrowth 2 then
        if (← isDefEq (ty.getArg! 0) x) && !(← isDefEq (ty.getArg! 1) x) then pure (some ld.toExpr) else pure none
      else if let some (α, a, b) := ty.eq? then
        if α.isConstOf ``term.Terms then
          if (← isDefEq b x) && !(← isDefEq a x) then
            pure (some (← mkAppM ``TermArenaGrowth.of_eq #[← mkEqSymm ld.toExpr]))
          else if (← isDefEq a x) && !(← isDefEq b x) then
            pure (some (← mkAppM ``TermArenaGrowth.of_eq #[ld.toExpr]))
          else pure none
        else pure none
      else pure none
    if let some pf := step? then
      let s ← saveState
      try
        let ps ← Term.exprToSyntax pf
        evalTactic (← `(tactic| refine TermArenaGrowth.trans $ps ?_))
        growthChain (fuel - 1)
        return
      catch _ => s.restore
  throwError "growth_chain: no step from the goal's source"

elab "growth_chain" : tactic => growthChain 64

/-! ### Single writes -/

theorem terms_succ_growth {t t' : term.Terms} {a i : U32} (h : term.Terms.succ t a = Result.ok (i, t')) :
    TermArenaGrowth t t' := by
  unfold term.Terms.succ term.Universes.succ at h
  exact term_level_arena_growth h

theorem terms_constant_growth {t t' : term.Terms} {n i : U32} {us : Slice U32}
    (h : term.Terms.constant t n us = Result.ok (i, t')) : TermArenaGrowth t t' := by
  unfold term.Terms.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact term_node_arena_growth h

theorem terms_app_growth {t t' : term.Terms} {f a i : U32} (h : term.Terms.app t f a = Result.ok (i, t')) :
    TermArenaGrowth t t' := by
  unfold term.Terms.app at h
  exact term_node_arena_growth h

theorem terms_apps_loop_growth :
    ∀ iter (t : term.Terms) f (out : U32 × term.Terms), term.Terms.apps_loop iter t f = Result.ok out →
      TermArenaGrowth t out.2 := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some a =>
    obtain ⟨⟨i, t'⟩, node, call⟩ := bind_eq_ok call
    exact (term_node_arena_growth node).trans (ih next t' i out call)

theorem terms_apps_growth {t t' : term.Terms} {f i : U32} {args : Slice U32}
    (h : term.Terms.apps t f args = Result.ok (i, t')) : TermArenaGrowth t t' := by
  unfold term.Terms.apps at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact terms_apps_loop_growth iter t f (i, t') h

theorem terms_abstract_range_arena_growth {t t' : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t e lo hi = Result.ok (r, t')) : TermArenaGrowth t t' := by
  exact ⟨terms_abstract_range_growth h, by rw [abstract_range_scope h]; exact .refl _⟩

theorem terms_abstract_free_arena_growth {t t' : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t e var depth = Result.ok (r, t')) : TermArenaGrowth t t' := by
  exact ⟨terms_abstract_free_growth h, by rw [abstract_free_scope h]; exact .refl _⟩

theorem named_const_growth {ck ck' : check.Checker} {n : Str} {us : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.named_const ck n us = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold check.Checker.named_const at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact .refl _
  | Ok val =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact .refl _
    | Ok _ =>
      obtain ⟨⟨i, t1⟩, hconst, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact terms_constant_growth hconst

theorem checker_local_growth {ck ck' : check.Checker} {ty r : U32} {val binder : Option U32}
    (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpush, h⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpush
  obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨idx, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨v, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpush)
  cases binder with
  | none =>
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact term_node_arena_growth hnd
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact term_node_arena_growth hnd

theorem bind_loop0_growth {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure}
    {o2 : Option inductive.Gadgets}
    {lambda : Bool} {first last first1 last1 lo : U32} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 o1 b4 fl o2 body lambda first last first1 last1 lo = Result.ok res →
      TermArenaGrowth t res.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body res h
  obtain ⟨⟨o3, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o3 with
  | none => cases Result.ok_injective h; exact .refl _
  | some i5 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨i6, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨ty, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t3, ty1⟩, htyStep, h⟩ := bind_eq_ok h
    have g3 : TermArenaGrowth t t3 := by
      split at htyStep
      · obtain ⟨_, _, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨⟨ty2, t4⟩, habs, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact terms_abstract_range_arena_growth habs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact .refl _
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    exact (g3.trans (term_node_arena_growth hnode)).trans (ih iter1 t4 body1 res h)
theorem bind_loop1_growth {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure}
    {lambda : Bool} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 o1 b4 fl body lambda = Result.ok res →
      TermArenaGrowth t res.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body res h
  obtain ⟨⟨o2, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none => cases Result.ok_injective h; exact .refl _
  | some v5 =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    cases nd with
    | Free i6 =>
      obtain ⟨⟨body1, t3⟩, habs, h⟩ := bind_eq_ok h
      obtain ⟨s2, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨ty, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      exact ((terms_abstract_free_arena_growth habs).trans (term_node_arena_growth hnode)).trans
        (ih iter1 t4 body2 res h)
    | _ => simp at h
theorem checker_bind_growth {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  obtain ⟨t', rfl, -⟩ := checker_bind_scope h
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hInr : ∀ p, sm = Sum.inr p → TermArenaGrowth ck.en.t p.2.en.t := by
    intro p hEq
    cases o with
    | none => rw [hEq] at hsm; cases Result.ok_injective hsm
    | some first =>
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      cases s1 with
      | inl _ => rw [hEq] at hsm; cases Result.ok_injective hsm
      | inr p1 =>
        have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hsm).trans hEq)
        subst hp1
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some last =>
          obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · obtain ⟨lo, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨i, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨body1, t1⟩, habs, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨iter, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨t2, body2⟩, hlp0, hs1⟩ := bind_eq_ok hs1
            cases Sum.inr.inj (Result.ok_injective hs1)
            exact (terms_abstract_range_arena_growth habs).trans (bind_loop0_growth _ t1 body1 _ hlp0)
          · cases Result.ok_injective hs1
  cases sm with
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, body1⟩, hlp1, h⟩ := bind_eq_ok h
    have hck := (Prod.mk.inj (Result.ok_injective h)).2
    rw [← hck]
    exact bind_loop1_growth _ ck.en.t body _ hlp1
  | inr p =>
    have hp := hInr p rfl
    have hck := (Prod.mk.inj (Result.ok_injective h)).2
    rw [← hck]
    exact hp
/-! ### `builtins::validate` -/

set_option maxHeartbeats 3000000 in
-- Unwinding `expected_type` takes more than the default budget: it has a branch per reserved name.
/-- `builtins.expected_type` grows the checker's term arenas on every return. -/
theorem expected_type_growth {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  repeat' (first
    | ite_split h
    | unwind_step h terms_succ_growth term_node_arena_growth named_const_growth checker_local_growth
        checker_bind_growth terms_apps_growth terms_app_growth terms_constant_growth)
  all_goals
    first
      | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); growth_chain)
      | (have := named_const_growth h; growth_chain)

/-- `builtins.check_signature` grows the checker's term arenas on every return. -/
theorem check_signature_growth {ck ck' : check.Checker} {nm : Str} {u ty : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.check_signature ck nm u ty = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.check_signature at h
  obtain ⟨⟨r0, ck1⟩, hexp, h⟩ := bind_eq_ok h
  have hk := expected_type_growth hexp
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact hk
  | Ok val =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact hk
    · iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hk

set_option maxHeartbeats 3000000 in
-- Unwinding `validate` takes more than the default budget: it has a branch per reserved shape.
/-- `builtins.validate` grows the term arenas on every verdict. -/
theorem validate_growth {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : TermArenaGrowth t t' := by
  unfold builtins.validate at h
  repeat' (first
    | ite_split h
    | unwind_step h terms_succ_growth term_level_arena_growth check_signature_growth checker_new_terms
        into_parts_terms mem_take_terms)
  all_goals (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); growth_chain)

/-- Arena growth plus an unpacked level map gives the term backings: growth fixes every arena's base, and `MapKeep`
fixes the level map's. -/
theorem termArenaGrowth_backing {t t' : term.Terms} (hg : TermArenaGrowth t t') (hm : MapKeep t t') :
    TermsBackingKept t t' :=
  ⟨by rw [hg.scope.packed.base], by rw [hg.scope.extra.base], by rw [hg.scope.level_args.base],
   by rw [hg.scope.wide_masks.base], by rw [hg.scope.nats.base], by rw [hg.scope.strs.base],
   by rw [hg.scope.free_bounds.base], by rw [hg.levels.base], hm⟩

/-- `builtins.validate` is a checker run on every verdict. -/
theorem TermsRun.validate (hArc : ArcGetMutLaw) {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : TermsRun t t' := by
  have hx := builtins_validate_priv_ext hok hlw hinst h
  have hmk := validate_mapKeep hArc h
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.nodesExt, hx.levelsExt, hmk,
    termArenaGrowth_backing (validate_growth h) hmk⟩

end Layered.Session
