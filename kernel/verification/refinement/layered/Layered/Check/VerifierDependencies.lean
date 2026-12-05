import Layered.Check.NativeVerdicts
import Layered.Check.VerifierCalls

/-! Native dependency ranks and receipts at the terms passed to the verifier engine. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical

namespace Layered.Check

def nativeDependencyRank : native.Op → Nat
  | .Add | .Sub | .Beq | .Ble => 0
  | .Mul | .Div | .Mod => 1
  | .Pow | .Gcd | .Land | .Lor | .Xor | .ShiftLeft | .ShiftRight => 2

theorem dependency_rank_lt {op dep : native.Op} {deps : Slice native.Op}
    (call : native.Op.dependencies op = ok deps) (mem : dep ∈ deps.val) :
    nativeDependencyRank dep < nativeDependencyRank op := by
  cases op <;> simp only [native.Op.dependencies] at call <;> cases Result.ok_injective call <;>
    cases dep <;> first | decide | simp [Array.to_slice, Array.make, Std.Array.empty] at mem

/-- All receipts concern the same environment and the same terminal terms, including receipts
obtained before the last recursive authorization. -/
theorem DependencyCalls.receipts {ev ctx closure deps t vs entry after rows kn}
    (calls : DependencyCalls ev ctx closure deps t vs entry after) (vf : VerifierFrame)
    (hk : nbe.Known.new ev ctx = ok kn) (hr : KnownResolutions ev ctx kn)
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs) :
    arenaCell entry.scope.nodes = arenaCell t.scope.nodes ∧ arenaCell entry.u.levels = arenaCell t.u.levels ∧
    StoreOK entry.u.levels entry.scope ∧ LevelArenaWF entry.u.levels ∧ InstOK entry ∧
    EnvOK entry ev ctx rows ∧ DeclsClosed entry ev ∧ VerdictsOK entry ev ctx after ∧
    ∀ dep ∈ deps, ∃ text n, native.Op.spelling dep = ok text ∧ native.Closure.get closure text = ok (some n) ∧
      NativeMatch entry ev ctx n := by
  induction calls with
  | nil => exact ⟨rfl, rfl, hs, hl, hi, he, hc, hv, by simp⟩
  | cons spelling lookup auth _ ih =>
    obtain ⟨hs1, hl1, hi1, he1, hc1, hn1, hu1⟩ := authorization_cells vf hs hl hi he hk hr hc hv auth
    obtain ⟨hv1, match1⟩ := authorized_verdicts vf hs hl hi he hk hr hc hv auth
    obtain ⟨hn, hu, hs', hl', hi', he', hc', hv', rest⟩ := ih hs1 hl1 hi1 he1 hc1 hv1
    refine ⟨hn.trans hn1, hu.trans hu1, hs', hl', hi', he', hc', hv', ?_⟩
    intro dep mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, _, spelling, lookup, NativeMatch.of_equal_cells hn hu (match1 rfl)⟩
    · exact rest dep later

end Layered.Check
