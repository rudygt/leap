import Layered.Session.MapKeep
import Layered.Check.QuotientSteps
import Layered.Check.Declarations
import Layered.Check.QuotientDeclare
import Layered.Check.NestedRestoreBasics

/-!
# Validation keeps the level map unpacked

`builtins::validate` builds the expected type of a reserved name in a checker: level interning, scope writes, locals and lookups. On every verdict its terms keep the level map's base unpacked.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Layered.Check

namespace Layered.Session

theorem checker_local_mapKeep {ck ck' : check.Checker} {ty h : U32} {val binder : Option U32}
    (hl : check.Checker.local ck ty val binder = Result.ok (h, ck')) : MapKeep ck.en.t ck'.en.t :=
  .of_scopeOnly (checker_local_scope hl)

theorem checker_bind_mapKeep {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t :=
  .of_scopeOnly (checker_bind_scopeOnly h)

theorem terms_constant_mapKeep {t t' : term.Terms} {n i : U32} {us : Slice U32}
    (h : term.Terms.constant t n us = Result.ok (i, t')) : MapKeep t t' :=
  .of_scopeOnly (constant_scope h)

theorem terms_apps_mapKeep {t t' : term.Terms} {f i : U32} {args : Slice U32}
    (h : term.Terms.apps t f args = Result.ok (i, t')) : MapKeep t t' :=
  .of_scopeOnly (apps_scope h)

theorem terms_app_mapKeep {t t' : term.Terms} {f a i : U32} (h : term.Terms.app t f a = Result.ok (i, t')) :
    MapKeep t t' :=
  .of_scopeOnly (app_scope h)

/-- A lookup by name writes at most a constant node; a refusal returns its input. -/
theorem named_const_mapKeep {ck ck' : check.Checker} {n : Str} {us : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.named_const ck n us = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t := by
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
      exact terms_constant_mapKeep hconst

theorem mem_take_terms {x y z : term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault x = Result.ok (y, z)) : y = x := by
  unfold core.mem.take at h
  obtain ⟨d, -, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

open Lean Elab Tactic Meta in
/-- Split the condition of an `if` at the head of `h : e = Result.ok v`, or of the first step of a bind there, by cases on
the condition and rewriting the branch away (no simp traversal of the branches). -/
elab "ite_split " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  let some (_, lhs, _) := ty.eq? | throwError "ite_split: not an equation"
  let lhs := lhs.consumeMData
  let x := if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
      (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    else lhs
  unless x.isAppOfArity ``ite 5 do throwError "ite_split: no if"
  let cs ← Term.exprToSyntax (x.getArg! 1)
  let hc := mkIdent (← mkFreshUserName `hc)
  evalTactic (← `(tactic| by_cases $hc:ident : $cs <;>
    first | rw [ite_eq_left $hc:ident] at $h:ident | rw [ite_eq_right $hc:ident] at $h:ident))

set_option maxHeartbeats 3000000 in
-- Unwinding `expected_type` takes more than the default budget: it has a branch per reserved name.
/-- `builtins.expected_type` keeps the level map unpacked on every return. -/
theorem expected_type_mapKeep (hArc : ArcGetMutLaw) {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t := by
  have succ : ∀ {t t' : term.Terms} {a i : U32}, term.Terms.succ t a = Result.ok (i, t') → MapKeep t t' :=
    fun h => terms_succ_mapKeep hArc h
  unfold builtins.expected_type at h
  repeat' (first
    | ite_split h
    | unwind_step h succ terms_node_mapKeep named_const_mapKeep checker_local_mapKeep checker_bind_mapKeep
        terms_apps_mapKeep terms_app_mapKeep terms_constant_mapKeep)
  all_goals
    first
      | obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      | have := named_const_mapKeep h
    simp only [MapKeep] at *
    grind

theorem into_parts_terms {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    (h : check.Checker.into_parts ck = Result.ok (t, s)) : t = ck.en.t := by
  unfold check.Checker.into_parts nbe.Engine.into_parts at h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- `builtins.check_signature` keeps the level map unpacked on every return. -/
theorem check_signature_mapKeep (hArc : ArcGetMutLaw) {ck ck' : check.Checker} {nm : Str} {u ty : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.check_signature ck nm u ty = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t := by
  unfold builtins.check_signature at h
  obtain ⟨⟨r0, ck1⟩, hexp, h⟩ := bind_eq_ok h
  have hk := expected_type_mapKeep hArc hexp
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
/-- `builtins.validate` keeps the level map unpacked on every verdict. -/
theorem validate_mapKeep (hArc : ArcGetMutLaw) {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : MapKeep t t' := by
  have level : ∀ {t t' : term.Terms} {n : level_ast.Univ} {i : U32}, term.Terms.level t n = Result.ok (i, t') →
      MapKeep t t' := fun h => terms_level_mapKeep hArc h
  have sig : ∀ {ck ck' : check.Checker} {nm : Str} {u ty : U32}
      {r : core.result.Result Unit (error_ast.Error error.Diagnostic)},
      builtins.check_signature ck nm u ty = Result.ok (r, ck') → MapKeep ck.en.t ck'.en.t :=
    fun h => check_signature_mapKeep hArc h
  unfold builtins.validate at h
  repeat' (first
    | ite_split h
    | unwind_step h level sig checker_new_terms into_parts_terms mem_take_terms)
  all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  all_goals simp only [MapKeep] at *
  all_goals grind

end Layered.Session
