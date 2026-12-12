module

public import LeapRefinement.Host.Cells

/-! The process-wide checkpoint counter includes draws by every live input, including a draw whose opening later fails. -/

@[expose] public section

namespace Leap.Host

/-- A chronological projection of the process's checkpoint fetch-updates. Positions index the common resource log. -/
structure CheckpointDraw where
  position : Nat
  reply : Option UInt64

inductive CheckpointDraws : UInt64 → List CheckpointDraw → UInt64 → Prop where
  | nil (n) : CheckpointDraws n [] n
  | cons {n event mid later last} : drawCheckpoint n = (event.reply, mid) →
      CheckpointDraws mid later last → CheckpointDraws n (event :: later) last

namespace CheckpointDraws

/-- Each successful draw is strictly greater than the incoming counter. Exhaustion leaves it unchanged. -/
theorem bounds {n xs last} (run : CheckpointDraws n xs last) :
    n.toNat ≤ last.toNat ∧ ∀ event ∈ xs, ∀ owner, event.reply = some owner →
      n.toNat < owner.toNat ∧ owner.toNat ≤ last.toNat := by
  induction run with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | @cons n event mid later last call _ ih =>
    cases reply : event.reply with
    | none =>
      rw [reply] at call
      unfold drawCheckpoint at call
      split at call
      · cases call
        refine ⟨ih.1, ?_⟩
        intro e mem owner ret
        rcases List.mem_cons.mp mem with rfl | mem
        · simp [reply] at ret
        · exact ih.2 _ mem _ ret
      · cases call
    | some owner =>
      rw [reply] at call
      obtain ⟨rfl, advance⟩ := drawCheckpoint_success call
      have step : n.toNat < owner.toNat := by omega
      refine ⟨Nat.le_trans (Nat.le_of_lt step) ih.1, ?_⟩
      intro e mem id out
      rcases List.mem_cons.mp mem with rfl | mem
      · cases Option.some.inj (reply.symm.trans out)
        exact ⟨step, ih.1⟩
      · obtain ⟨gt, bound⟩ := ih.2 _ mem _ out
        exact ⟨Nat.lt_trans step gt, bound⟩

/-- Successful fetch-updates cannot issue the same raw owner at two different draws. -/
theorem distinct_owners {n xs last} (run : CheckpointDraws n xs last) :
    (xs.filterMap CheckpointDraw.reply).Pairwise (fun a b => a.toNat < b.toNat) := by
  induction run with
  | nil => exact .nil
  | @cons n event mid later last call tail ih =>
    cases reply : event.reply with
    | none => simpa [List.filterMap_cons, reply] using ih
    | some owner =>
      rw [reply] at call
      obtain ⟨rfl, _⟩ := drawCheckpoint_success call
      simp only [List.filterMap_cons, reply, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro b member
      obtain ⟨e, mem, issued⟩ := List.mem_filterMap.mp member
      exact (tail.bounds.2 _ mem _ issued).1

theorem same_draw {n xs last} (run : CheckpointDraws n xs last) {owner : UInt64}
    {a b : CheckpointDraw} (ha : a ∈ xs) (hb : b ∈ xs)
    (left : a.reply = some owner) (right : b.reply = some owner) : a = b := by
  induction run with
  | nil => contradiction
  | @cons n event mid later last call tail ih =>
    rcases List.mem_cons.mp ha with first | inLaterA
    · subst a
      rcases List.mem_cons.mp hb with first | inLaterB
      · exact first.symm
      · rw [left] at call
        obtain ⟨rfl, _⟩ := drawCheckpoint_success call
        exact False.elim ((Nat.lt_irrefl _) (tail.bounds.2 _ inLaterB _ right).1)
    · rcases List.mem_cons.mp hb with first | inLaterB
      · subst b
        rw [right] at call
        obtain ⟨rfl, _⟩ := drawCheckpoint_success call
        exact False.elim ((Nat.lt_irrefl _) (tail.bounds.2 _ inLaterA _ left).1)
      · exact ih inLaterA inLaterB

end CheckpointDraws
end Leap.Host
