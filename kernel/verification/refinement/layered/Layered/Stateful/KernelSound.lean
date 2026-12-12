import Layered.Host.Refinement

/-!
# The session soundness assembly

`kernel_sound_assembled` combines `non_vacuous_of_host` (`Statement/NonVacuous.lean`), `execToConcurrent_trace_sim`
(`Layered.Host.Refinement`) and `kernel_sound_of_trace_sim` (`Statement/AnswerSim.lean`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

/-- End-to-end M5 assembly: combines `non_vacuous_of_host` (`Statement/NonVacuous.lean`),
`execToConcurrent_trace_sim`, and `kernel_sound_of_trace_sim` (`Statement/AnswerSim.lean`) to
prove the conclusion `Layered.Theorem` exports as `kernel_sound`. -/
theorem kernel_sound_assembled (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    NonVacuous (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr := by
  refine ⟨non_vacuous_of_host host, ?_⟩
  rintro tr ⟨pref, hrun, rfl⟩
  obtain ⟨hread, k, tids, hinit, hstep⟩ := execToConcurrent_trace_sim hrun
  exact ⟨_, hread, kernel_sound_of_trace_sim _ _ k tids hinit hstep⟩

end Layered.Stateful
