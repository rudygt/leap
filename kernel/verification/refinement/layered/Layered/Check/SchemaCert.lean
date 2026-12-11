import Layered.Check.VerifierHolds
import Layered.Check.QuoteInv

/-! A successful verifier schema checks its wrapped type and both sides in a single checking scope. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical
open Leap.EndStatement hiding World
open Leap.Refinement.Levels

namespace Layered.Check

def SchemaCert (W : World) (T : LocalTable) (Δ : Ctx) (pi l r : U32) : Prop :=
  (∃ τ u, ∀ Δ', ScopeFrame T Δ Δ' →
    Derives W Δ' (.infer .full CEnv.empty pi τ) ∧ Derives W Δ' (.whnf τ (.sort u))) ∧
  (∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' (.checkValue true CEnv.empty l pi)) ∧
  (r = l ∨
    ((∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' (.checkValue true CEnv.empty r pi)) ∧
     ∃ a b, Replays W T Δ (.eval CEnv.empty l a) ∧ Replays W T Δ (.eval CEnv.empty r b) ∧
       ConvReplays W T Δ a b))

private theorem schema_type {W G Δ en en' pi level} (inv : Inv W G Δ en)
    (call : nbe.Engine.check_decl_type en pi = Result.ok (.Ok level, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ∃ τ u, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
      Derives W Δ' (.infer .full CEnv.empty pi τ) ∧ Derives W Δ' (.whnf τ (.sort u)) := by
  unfold nbe.Engine.check_decl_type at call
  obtain ⟨⟨verdict, next⟩, run, diag⟩ := bind_eq_ok call
  cases verdict with
  | Err err => obtain ⟨_, impossible⟩ := verdict_err (f := err) diag; cases impossible
  | Ok result =>
    obtain ⟨ident, rfl⟩ := verdict_ok diag
    obtain ⟨G', post, evidence, -⟩ := check_telescope_sound W inv run
    obtain ⟨τ, u, _, infers, normalizes⟩ := evidence result rfl
    have allowed : (evalOrigin W Δ G.handles nbe.ROOT pi).Allows Δ :=
      evalOrigin_allows_of_env (by rw [inv.cache.substRootsOrigin.1]; trivial)
    exact ⟨G', post, τ, u, fun frame scope => ⟨ScopedEvidence.replay post.inv.frame.scopeEntry
      infers allowed frame scope, Evidence.replay normalizes allowed frame scope⟩⟩
private theorem schema_value {W G Δ en en' l pi} (inv : Inv W G Δ en)
    (call : nbe.Engine.check_decl_value en l pi = Result.ok (.Ok true, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue true CEnv.empty l pi) := by
  unfold nbe.Engine.check_decl_value at call
  obtain ⟨⟨verdict, next⟩, run, diag⟩ := bind_eq_ok call
  cases verdict with
  | Err err => obtain ⟨_, impossible⟩ := verdict_err (f := err) diag; cases impossible
  | Ok b =>
    obtain ⟨ident, rfl⟩ := verdict_ok diag
    cases ident
    obtain ⟨G', post, checked, -⟩ := check_value_sound W inv run
    exact ⟨G', post, ScopedEvidence.replay post.inv.frame.scopeEntry (checked rfl) rfl⟩
/-- All checks after the builders preserve their terms, with a certificate in the returned local table. -/
theorem holds_certificate {v out : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out)) :
    ∃ built pi l r, native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = Result.ok (built, pi, l, r) ∧
      ∀ W G Δ, Inv W G Δ built.en → ∃ G', EnginePost W G Δ built.en out.en G' ∧
        SchemaCert W G'.locals Δ pi l r := by
  obtain ⟨built, pi, l, r, u, e, e1, wrap, tyCheck, lCheck, tail⟩ := holds_calls call
  refine ⟨built, pi, l, r, wrap, ?_⟩
  intro W G Δ inv
  obtain ⟨Gt, pt, τ, sort, typed⟩ := schema_type inv tyCheck
  obtain ⟨Gl, pl, left⟩ := schema_value pt.inv lCheck
  rcases tail with ⟨same, rfl⟩ | ⟨_, e2, a, e3, b, e4, e5, rCheck, evalL, evalR, agree, rfl⟩
  · exact ⟨Gl, pt.trans pl, ⟨τ, sort, replay_mono_and pl.ghost.locals typed⟩, left, .inl same⟩
  · obtain ⟨Gr, pr, right⟩ := schema_value pl.inv rCheck
    have defeq : check.Checker.defeq ⟨e2, none⟩ l r = Result.ok (.Ok true, ⟨e5, none⟩) := by
      simp only [check.Checker.defeq, evalL, evalR, agree, bind_ok, uncurry_apply_pair]
    obtain ⟨G', x, y, pc, _, evalX, evalY, conv⟩ := checker_defeq_true W pr.inv defeq
    have afterL := pr.trans pc
    have afterT := pl.trans afterL
    exact ⟨G', pt.trans afterT, ⟨τ, sort, replay_mono_and afterT.ghost.locals typed⟩,
      replay_mono afterL.ghost.locals left, .inr ⟨replay_mono pc.ghost.locals right, x, y, evalX, evalY, conv⟩⟩

end Layered.Check
