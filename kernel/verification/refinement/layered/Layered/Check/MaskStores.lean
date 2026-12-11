import Layered.Check.KnownResolutions
import Layered.Check.PackageContext
import Layered.Check.PackageVerdicts

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A mask change forces a context refresh: it changes only the context and the generation counter, and the new
context is at a generation above the earlier counter. -/
theorem mask_reset_fields {i out : parse.Input}
    (h : parse.transaction.Input.clear_checking_stores_for_mask i = Result.ok out) :
    out = { i with context := out.context, generations := out.generations } ∧
    i.generations.val < out.context.generation.val := by
  unfold parse.transaction.Input.clear_checking_stores_for_mask at h
  exact ⟨(refresh_context_progress h).1, refresh_context_forced h⟩

end Layered.Check
