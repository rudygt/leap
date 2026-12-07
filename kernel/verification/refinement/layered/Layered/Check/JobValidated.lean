import LeapRefinement.Fixpoint
import Kernel.Funs

/-! An accepted worker job passed `builtins::validate` at the batch's environment and the job's context. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- A job the worker accepts was validated first, on the terms it was handed, at the environment it checks against and
in its own context (`check_validated`, `validate_worker_signature`). -/
theorem check_job_validated {t t' : term.Terms} {ev : env.Environment} {s s' : nbe.Store} {job : parse.Job}
    (h : parse.check_job t ev s job = Result.ok (t', s', .Ok ())) :
    ∃ t₁, builtins.validate t ev job.context job.decl = Result.ok (.Ok (), t₁) := by
  unfold parse.check_job at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  unfold parse.check_validated at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨r, t1⟩, hv, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).2
  | Ok u =>
    cases u
    unfold parse.validate_worker_signature at hv
    obtain ⟨_, -, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨res, t2⟩, hval, hv⟩ := bind_eq_ok hv
    iterate 2 obtain ⟨_, -, hv⟩ := bind_eq_ok hv
    split at hv
    · obtain ⟨_, -, hv⟩ := bind_eq_ok hv
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hv)
      exact ⟨t2, hval⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hv)
      exact ⟨t2, hval⟩

end Layered.Check
