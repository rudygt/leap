import Layered.Check.WorkerCalls

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

/-! The checkpoint and store returned by an accepted worker check. -/

namespace Layered.Check
/-- A successful checker returns the store at its original checkpoint or clears its term-dependent caches before rewinding. -/
theorem check_one_checkpoint {t t' ev s s' job base b b'}
    (run : parse.check_one t ev s job base b = Result.ok ((t', s', .Ok ()), b')) :
    ∃ next keep, parse.check_job t ev s job = Result.ok (next, keep, .Ok ()) ∧
      ((t' = next ∧ s' = keep ∧ term.Terms.checkpoint next = Result.ok base) ∨
       (term.Terms.rewind next base = Result.ok t' ∧ (nbe.Store.release_values keep = Result.ok s' ∨ nbe.Store.clear keep = Result.ok s'))) := by
  unfold parse.check_one at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨next, keep, verdict⟩, jobRun, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨action, _⟩, _, run⟩ := bind_eq_ok run
  simp only [lift, bind_ok] at run
  cases verdict with
  | Err err =>
    iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | Ok u =>
    cases u
    refine ⟨next, keep, jobRun, ?_⟩
    cases action with
    | Keep =>
      obtain ⟨actual, checkpoint, run⟩ := bind_eq_ok run
      obtain ⟨ne, cmp, run⟩ := bind_eq_ok run
      have cmp := terms_checkpoint_ne cmp
      split at run
      · obtain ⟨_, clear_, run⟩ := bind_eq_ok run
        obtain ⟨_, rewind, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact .inr ⟨rewind, .inr clear_⟩
      · rename_i h
        have eq : actual = base := Classical.byContradiction fun ne => h (cmp.2 ne)
        cases Result.ok_injective run
        exact .inl ⟨rfl, rfl, eq ▸ checkpoint⟩
    | Clear =>
      obtain ⟨_, clear_, run⟩ := bind_eq_ok run
      obtain ⟨_, rewind, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact .inr ⟨rewind, .inr clear_⟩
    | Release =>
      obtain ⟨_, release, run⟩ := bind_eq_ok run
      obtain ⟨_, rewind, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact .inr ⟨rewind, .inl release⟩

end Layered.Check
