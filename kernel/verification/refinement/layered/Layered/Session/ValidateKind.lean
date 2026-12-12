import Layered.Builtins.Validate
import Layered.Check.InstallFrame
import Layered.Session.Spelling
import Layered.Session.Views

/-!
# Reserved names of constant records

`builtins::validate` (`builtins.rs:68-137`) accepts a declaration with a quotient name only as a quotient, and one with the name of a reserved inductive or constructor only with that shape. An axiom, definition or opaque declaration it accepts therefore carries none of the eleven names `Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `Bool.true`, `Bool.false`, `Eq`, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`: its name text is none of their spellings, and a slot denoting one of them has that spelling as its text.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- The names a constant record may not take. -/
def constReservedNames : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- Their spellings. -/
def constReservedStrings : List String :=
  ["Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.true", "Bool.false", "Eq", "Quot", "Quot.mk", "Quot.lift",
   "Quot.ind"]

theorem constReserved_cases {P : String → Prop} (h1 : P "Nat") (h2 : P "Nat.zero") (h3 : P "Nat.succ")
    (h4 : P "Bool") (h5 : P "Bool.true") (h6 : P "Bool.false") (h7 : P "Eq") (h8 : P "Quot") (h9 : P "Quot.mk")
    (h10 : P "Quot.lift") (h11 : P "Quot.ind") : ∀ s ∈ constReservedStrings, P s := by
  intro s hs
  simp only [constReservedStrings, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem constReserved_short : ∀ s ∈ constReservedStrings, s.length ≤ 1000 :=
  constReserved_cases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

def asciiB (s : String) : Bool := s.toList.all fun c => decide (c.toNat < 128)

theorem constReserved_asciiB : constReservedStrings.all asciiB = true := by decide

theorem constReserved_ascii : ∀ s ∈ constReservedStrings, ∀ c ∈ s.toList, c.toNat < 128 := by
  intro s hs c hc
  have h := List.all_eq_true.mp constReserved_asciiB s hs
  simp only [asciiB, List.all_eq_true, decide_eq_true_eq] at h
  exact h c hc

/-- Captured names read in a view are the names the captured keys denote. -/
theorem nameKeyDenotes_of_view {a : CapturedArenas} {n : U32} {nm : Lean.Name}
    (h : NameDenotes index (av a).key n nm) : NameKeyDenotes a.keys n nm := by
  induction h with
  | root hk =>
    simp only [av, index, Option.bind_eq_some_iff] at hk
    obtain ⟨k, hk, hv⟩ := hk
    cases k <;> simp [keyV] at hv
    exact .root hk
  | str hk _ ih =>
    simp only [av, index, Option.bind_eq_some_iff] at hk
    obtain ⟨k, hk, hv⟩ := hk
    cases k with
    | Str p' s' =>
      simp only [keyV, Option.map_eq_some_iff] at hv
      obtain ⟨str, hstr, he⟩ := hv
      cases he
      exact .str hk hstr ih
    | _ => simp [keyV] at hv
  | num hk _ ih =>
    simp only [av, index, Option.bind_eq_some_iff] at hk
    obtain ⟨k, hk, hv⟩ := hk
    cases k with
    | Num p' k' =>
      simp only [keyV, Option.some.injEq, KeyView.num.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .num hk ih
    | _ => simp [keyV] at hv

theorem bv_inj {x y : Str} (h : bv x = bv y) : x = y := by
  apply Slice.ext
  exact List.map_injective_iff.mpr (fun _ _ hv => UScalar.eq_of_val_eq hv) h

theorem constReserved_plain : constReservedNames.all plainNameB = true := by decide

/-- The text of a slot denoting one of the eleven names is its spelling. -/
theorem constReserved_text {ev : env.Environment} (hnt : NameTablesOK ev) {n : U32} {sp : Lean.Name}
    (hd : NameKeyDenotes (arenaCell ev.name_keys) n sp) (hsp : sp ∈ constReservedNames) {q : Str}
    (hq : arenaCell ev.names n.val = some q) : ∃ s ∈ constReservedStrings, q = toStr s := by
  obtain ⟨hpl, hne⟩ := plainName_of (List.all_eq_true.mp constReserved_plain sp hsp)
  obtain ⟨q', hq', hb⟩ := denotes_display hnt hd hpl hne
  rw [hq] at hq'
  cases Option.some.inj hq'
  have key : ∀ s ∈ constReservedStrings, joinBytes sp = s.toList.map Char.toNat → ∃ s ∈ constReservedStrings, q = toStr s :=
    fun s hs he => ⟨s, hs, bv_inj (by
      rw [hb, he, bv]
      exact (toStr_ascii (lit_fits s (constReserved_short s hs)) (constReserved_ascii s hs)).symm)⟩
  simp only [constReservedNames, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key "Nat" (by decide) (by decide)
  · exact key "Nat.zero" (by decide) (by decide)
  · exact key "Nat.succ" (by decide) (by decide)
  · exact key "Bool" (by decide) (by decide)
  · exact key "Bool.true" (by decide) (by decide)
  · exact key "Bool.false" (by decide) (by decide)
  · exact key "Eq" (by decide) (by decide)
  · exact key "Quot" (by decide) (by decide)
  · exact key "Quot.mk" (by decide) (by decide)
  · exact key "Quot.lift" (by decide) (by decide)
  · exact key "Quot.ind" (by decide) (by decide)

end Layered.Session
