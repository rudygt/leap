module

public import LeapRefinement.Host.Recorded

/-! Returning factorization for loops that can suspend or consume replies in every iteration. -/

@[expose] public section

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

namespace Leap.Host

variable {σ : Signature} {S R : Type} {call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)}

def repeatSource (step : S → Result (Sum R S)) (state : S) : Result R := do
  let action ← step state
  match action with
  | .inl out => ok out
  | .inr next => repeatSource step next
partial_fixpoint

def repeatCore (step : S → Core σ (Sum R S)) (state : S) (q : Cursor σ) : Result (R × Cursor σ) := do
  let (action, rest) ← step state q
  match action with
  | .inl out => ok (out, rest)
  | .inr next => repeatCore step next rest
partial_fixpoint

theorem repeat_recovers {P : ReplyAt σ → Prop} {step : S → Result (Sum R S)}
    {body : S → Core σ (Sum R S)}
    (hf : ∀ s, RecoversOn P (step s) (body s)) (s : S) :
    RecoversOn P (repeatSource step s) (repeatCore body s) := by
  revert s
  partial_induct repeatCore
  intro loop ih s q out rest h
  obtain ⟨⟨action, mid⟩, taken, h⟩ := bind_eq_ok h
  obtain ⟨first, rfl, recover⟩ := hf s q action mid taken
  cases action with
  | inl v =>
    cases Result.ok_injective h
    exact ⟨first, rfl, fun m => by rw [repeatSource, recover m, bind_ok]⟩
  | inr next =>
    obtain ⟨later, rfl, tailRecover⟩ := ih next mid out rest h
    refine ⟨first ++ later, (List.append_assoc ..).symm, fun m => ?_⟩
    rw [repeatSource, recover (fun r mem => m r (List.mem_append_left _ mem)), bind_ok]
    exact tailRecover (fun r mem => m r (List.mem_append_right _ mem))

end Leap.Host
