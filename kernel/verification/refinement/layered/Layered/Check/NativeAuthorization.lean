import Layered.Check.GenerateInnerBasics
import Layered.Check.CheckSoundness
import Layered.Check.EnvOKSteps
import Layered.Check.NativeMatches

/-!
# Native Authorization Frames

Transport a verifier receipt through arena growth, name resolution and agreeing declaration tables.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

theorem authorizedMono : AuthorizedMono := by
  intro ctx t t' ev ev' rs rs' n _ _ hE hE' hxN hxL hrs _ hkeep _ hxK hget h
  refine NativeMatch.mono hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends (hkeep hE.namesWF).2)
    (resolve_keep hget _) (fun m d hd => ?_) h
  have hr := hE.table.map m
  rw [hd] at hr
  rw [hE'.table.map m, hrs m d (Result.ok_injective hr).symm]

#print axioms authorizedMono

/-- Native authorization reads the environment only through its declarations and name tables. -/
theorem nativeMatch_env_congr {t : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {n : U32}
    (hd : ∀ m, lookupDeclInMap ev'.decls m = lookupDeclInMap ev.decls m)
    (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map)
    (hk : ev'.name_keys = ev.name_keys) : NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n := by
  have hresolve (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    unfold synthetic.resolve env.Environment.impl.name_map
    rw [hm]
  constructor
  · exact NativeMatch.mono (.refl _) (.refl _) (by rw [hk]; exact .refl _)
      (by rw [hn]; exact .refl _) (fun text _ h => hresolve text ▸ h)
      (fun m _ h => hd m ▸ h)
  · exact NativeMatch.mono (.refl _) (.refl _) (by rw [hk]; exact .refl _)
      (by rw [hn]; exact .refl _) (fun text _ h => (hresolve text).symm ▸ h)
      (fun m _ h => (hd m).symm ▸ h)

theorem authorizedEnvCongr : AuthorizedEnvCongr := fun _ _ _ _ _ hd _ hn hm hk _ => nativeMatch_env_congr hd hn hm hk

#print axioms authorizedEnvCongr

end Layered.Check
