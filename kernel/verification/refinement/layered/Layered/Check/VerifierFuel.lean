import Kernel.Funs
import LeapRefinement.Fixpoint

/-! Calls checked by the shared fuel recursion and the modulo entry. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem verifier_fuel_recursion_calls {v out : native.Verifier} {c : native.Closure} {r : native.Recursion}
    (call : native.Verifier.fuel_recursion v c r = ok (some (), out)) :
    ∃ f l v1 v2 v3 v4 v5,
      native.Verifier.fuel v c = ok (some f) ∧
      native.Verifier.logic v c = ok (some l) ∧
      native.Verifier.fuel_schemas v f = ok (some (), v1) ∧
      native.Verifier.decides_le v1 l f c = ok (some (), v2) ∧
      native.Verifier.fuel_entry_schemas v2 f l r = ok (some (), v3) ∧
      native.Verifier.fuel_entry_branch_schemas v3 f l r = ok (some (), v4) ∧
      native.Verifier.fuel_step_schemas v4 f l r = ok (some (), v5) ∧
      native.Verifier.fuel_step_branch_schemas v5 f l r = ok (some (), out) := by
  unfold native.Verifier.fuel_recursion at call
  obtain ⟨found, hf, call⟩ := bind_eq_ok call
  rcases found with _ | f
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hl, call⟩ := bind_eq_ok call
  rcases found with _ | l
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, v1⟩, hschemas, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, v2⟩, hdecides, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, v3⟩, hentry, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, v4⟩, hbranches, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, v5⟩, hstep, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨f, l, v1, v2, v3, v4, v5, hf, hl, hschemas, hdecides, hentry, hbranches, hstep, call⟩

theorem verifier_modulo_calls {v out : native.Verifier} {c : native.Closure} {op : U32}
    (call : native.Verifier.modulo v op c = ok (some (), out)) :
    ∃ coreName go v1 f l nat v2 v3 v4,
      native.Closure.get c (toStr "Nat.modCore") = ok (some coreName) ∧
      native.Closure.get c (toStr "Nat.modCore.go") = ok (some go) ∧
      native.Verifier.fuel_recursion v c { go, entry := coreName, division := false } = ok (some (), v1) ∧
      native.Verifier.fuel v1 c = ok (some f) ∧
      native.Verifier.logic v1 c = ok (some l) ∧
      native.Verifier.impl.nat v1 = ok (nat, v2) ∧
      native.Verifier.congruence v2 op nat = ok (some (), v3) ∧
      native.Verifier.mod_unfold_schemas v3 f l coreName op = ok (some (), v4) ∧
      native.Verifier.mod_branch_schemas v4 f l coreName = ok (some (), out) := by
  unfold native.Verifier.modulo at call
  obtain ⟨found, hcore, call⟩ := bind_eq_ok call
  rcases found with _ | coreName
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hgo, call⟩ := bind_eq_ok call
  rcases found with _ | go
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, v1⟩, hrec, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hf, call⟩ := bind_eq_ok call
  rcases found with _ | f
  · exact nomatch Result.ok_injective call
  obtain ⟨found, hl, call⟩ := bind_eq_ok call
  rcases found with _ | l
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨nat, v2⟩, hnat, call⟩ := bind_eq_ok call
  obtain ⟨⟨accepted, v3⟩, hcong, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  obtain ⟨⟨accepted, v4⟩, hunfold, call⟩ := bind_eq_ok call
  rcases accepted with _ | ⟨⟩
  · exact nomatch Result.ok_injective call
  exact ⟨coreName, go, v1, f, l, nat, v2, v3, v4, hcore, hgo, hrec, hf, hl, hnat, hcong, hunfold, call⟩

end Layered.Check
