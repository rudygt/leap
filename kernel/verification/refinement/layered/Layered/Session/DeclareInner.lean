import Layered.Session.Mutual

/-!
# The physical core across `declare_inner`

`Input::declare_inner` (`declaration.rs:257-307`) first asks whether the declaration repeats an existing row, which reads the input and writes nothing. A repeat is accepted as it is. Otherwise each constant form builds its row with `Signature::into_decl`, whose kind is the form's own plain kind, and installs it; an inductive block, a quotient and a block of mutual definitions run their own entry points (`Session/Mutual.lean` for the last). Every returned outcome keeps the physical core.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- Installing any declaration keeps the core, given the partial-row side condition for its kind. -/
theorem InputCore.install {inp out : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hpart : d.«partial» = true → plainKind d.kind)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  cases hU : d.unsafe_
  · cases hP : d.«partial»
    · exact InputCore.install_safe hc hU hP h
    · exact InputCore.install_partial hc hpart hU hP h
  · exact InputCore.install_unsafe hc hpart hU h

set_option hygiene false in
/-- Close a returned constant arm of `declare_inner`: a refusal returns the input; an accepted row, whose kind
`Signature::into_decl` sets to the arm's plain kind, is installed. -/
macro "constant_arm_close" : tactic => `(tactic| first
  | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨_, hc⟩)
  | (first | unfold parse.Input.declaration at h | unfold parse.Input.typed_theorem at h
     refine InputCore.install hc (fun _ => ?_) h
     rw [(signature_into_decl_ok (by assumption)).2.2.2.1]
     exact trivial))

/-- `declare_inner` keeps the core on every returned outcome, given that the inductive and quotient entry points
do. -/
theorem InputCore.declare_inner
    (hInd : ∀ {a s1 b : parse.Input} {block : declaration.InductiveBlock}
      {res r : core.result.Result Unit (error_ast.Error error.Diagnostic)},
      inductive.add_typed a block = Result.ok (res, s1) → parse.Input.finish_package s1 res = Result.ok (r, b) →
      CoreReach b a)
    (hQuot : ∀ {a s1 b : parse.Input} {d : env.Decl} {kind : Str}
      {res r : core.result.Result Unit (error_ast.Error error.Diagnostic)},
      quotient.declare a d kind = Result.ok (res, s1) → parse.Input.finish_package s1 res = Result.ok (r, b) →
      CoreReach b a)
    {inp out : parse.Input} {dcl : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (h : declaration.Input.declare_inner inp dcl = Result.ok (r, out)) :
    ∃ rows', InputCore out rows' k := by
  unfold declaration.Input.declare_inner at h
  obtain ⟨ri, -, h⟩ := bind_eq_ok h
  cases ri with
  | Err e => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨_, hc⟩
  | Ok same =>
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases dcl with
      | Inductive block =>
        obtain ⟨⟨res, s1⟩, ha, h⟩ := bind_eq_ok h
        exact hInd ha h rows k hc
      | Quotient sg kind =>
        unwind h
        all_goals first
          | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨_, hc⟩)
          | exact hQuot (by assumption) h rows k hc
      | MutualDefinitions defs safety => exact InputCore.mutual_definition_block hc h
      | _ =>
        unwind h
        all_goals constant_arm_close
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨_, hc⟩

end Layered.Session
