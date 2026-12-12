import Kernel.Funs
import Layered.Check.Unwind

open Aeneas Aeneas.Std Result Kernel Layered.Check

set_option autoImplicit false

-- The verdict tail destructures the result of local_context_mut before inspecting its option.
example {T : Type} (en en' : nbe.Engine)
    (r : core.result.Result T (error_ast.Error error.Diagnostic))
    (h : nbe.diagnostic.verdict en (core.result.Result.Err ()) = .ok (r, en')) :
    ∃ f en1, nbe.Engine.take_failure en = .ok (f, en1) ∧
      (en' = en1 ∨ ∃ err, nbe.diagnostic.exception en1 f = .ok (err, en')) := by
  unfold nbe.diagnostic.verdict at h
  peel h as ⟨failureOut, hfailure⟩
  obtain ⟨f, en1⟩ := failureOut
  refine ⟨f, en1, hfailure, ?_⟩
  peel h as ⟨wanted, hwanted⟩
  peel h as ⟨test, htest⟩
  peel h as ⟨branch, hbranch⟩
  case isTrue =>
    rename_i hcond
    exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm
  case isFalse =>
    rename_i hcond
    peel h as ⟨exceptionOut, hexception⟩
    obtain ⟨err, en2⟩ := exceptionOut
    refine .inr ⟨err, ?_⟩
    peel h as ⟨lcOut, hlc⟩
    peel h as ⟨branch, hbranch⟩
    · peel h as ⟨attached, hattach⟩
      exact (Prod.mk.inj (Result.ok_injective h)).2 ▸ hexception
    · peel h as ⟨ctx, hctx⟩
      peel h as ⟨attached, hattach⟩
      exact (Prod.mk.inj (Result.ok_injective h)).2 ▸ hexception

-- Lean's product eliminator is also a leading tuple let, including immediately after a bind.
example (load : Result (Option Nat × Nat)) (read : Nat → Result Nat) (out : Nat)
    (h : (do
      let p ← load
      Prod.rec (motive := fun _ => Result Nat) (fun tag n =>
        match tag with
        | none => do let v ← read n; ok (v + 1)
        | some i => do let v ← read (n + i); ok (v + 1)) p) = .ok out) :
    ∃ x v, read x = .ok v ∧ out = v + 1 := by
  peel h as ⟨p, hp⟩
  peel h as ⟨branch, hbranch⟩
  all_goals
    peel h as ⟨v, hv⟩
    exact ⟨_, v, hv, (Result.ok_injective h).symm⟩

-- The pair let can itself be the bound computation.
example (p : Option Nat × Nat) (read : Nat → Result Nat) (out : Nat)
    (h : (do
      let v ← Prod.rec (motive := fun _ => Result Nat) (fun tag n =>
        match tag with
        | none => read n
        | some i => read (n + i)) p
      ok (v + 1)) = .ok out) :
    ∃ x v, read x = .ok v ∧ out = v + 1 := by
  unwind h
  all_goals
    exact ⟨_, _, by assumption, (Result.ok_injective h).symm⟩
