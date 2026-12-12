import Layered.Check.HolderTransport
import Layered.Check.VerifierCalls

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement

namespace Layered.Check

/-- A positive native receipt retains a declaration through each permitted transport. -/
theorem NativeMatch.has_decl {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    ∃ d, lookupDeclInMap ev.decls n = Result.ok (some d) := by
  induction receipt with
  | run =>
    rename_i checker _
    have ⟨_, _, _, d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, found, _⟩ :=
      verify_calls checker
    exact ⟨d, found⟩
  | grow =>
    rename_i rows _ ih
    obtain ⟨d, found⟩ := ih
    obtain ⟨d', found', _⟩ := rows _ _ found
    exact ⟨d', found'⟩
  | shrink => assumption

/-- A positive entry held by a store refers to a declaration in its environment. -/
theorem HolderOK.has_decl {t ev key cache n} (holder : HolderOK t ev key cache)
    (hit : (n, true) ∈ cache.contents.entries) :
    ∃ d, lookupDeclInMap ev.decls n = Result.ok (some d) := by
  obtain ⟨ctx, heads⟩ := exists_headsAt ev key
  exact (holder ctx heads n hit).has_decl

end Layered.Check
