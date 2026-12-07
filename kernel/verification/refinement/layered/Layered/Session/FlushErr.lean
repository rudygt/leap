import Layered.Session.Flush
import Layered.Check.FinishQueue

/-! What a returned flush keeps on either verdict: the core, and the maps, cache and name cells of the environment. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Check

namespace Layered.Session

/-- A returned submission, on either verdict, keeps the maps, the cache and the name cells of the environment. -/
theorem InputCore.submitEnv (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {sb : Usize} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.submit a sb = Result.ok (r, out)) : EnvKept out.env a.env := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, self1⟩, hfin, h⟩ := bind_eq_ok h
  have k1 := (finish_fields hfin).2
  have c1 := hc.finish hArc hOk hErr hfin
  cases r0 with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact k1
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact k1
    · simp only [core.mem.replace] at h
      obtain ⟨⟨r1, self2⟩, hsj, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hj : EnvKept self2.env self1.env :=
        submit_jobs_env (a := { self1 with transaction_failed := true }) c1.keys.tables.1 c1.keys.tables.2.1
          hArc.base hsj
      exact hj.trans k1

/-- A returned flush, on either verdict, keeps the core and the maps, the cache and the name cells of the
environment. -/
theorem InputCore.flushEnv (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.flush a = Result.ok (r, out)) : EnvKept out.env a.env := by
  have kept := input_flush_preserves (P := fun input => InputCore input rows k ∧ EnvKept input.env a.env)
    (fun ⟨ready, kept⟩ call => ⟨ready.finish hArc hOk hErr call, (finish_fields call).2.trans kept⟩)
    (fun ⟨ready, kept⟩ call => ⟨ready.submit hArc hOk hErr call, (ready.submitEnv hArc hOk hErr call).trans kept⟩)
    (fun ⟨ready, kept⟩ _ => ⟨ready.congr rfl rfl rfl rfl rfl, kept⟩) ⟨hc, EnvKept.refl _⟩ h
  exact kept.2

end Layered.Session
