import Layered.Check.StageKnown
import Layered.Check.LitReplays

/-!
# The literal gate between two stages

A later stage's known constants differ from an earlier stage's only where a slot was empty and the later stage
fills it with an added row whose display text is the slot's. When no added row carries a reserved constructor
name, the tables agree outside the literal kinds whose slots changed: the gate excludes `Nat` literals when the
`Nat` slot changed, and string literals when `Nat` or a string slot changed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement (arenaCell)
open Layered.Nbe

namespace Layered.Check

/-- The slots that differ between two known tables. -/
def stageGate (k1 k3 : nbe.Known) : LitGate :=
  ⟨decide (k3.nat ≠ k1.nat),
   decide (k3.nat ≠ k1.nat ∨ k3.string ≠ k1.string ∨ k3.string_of_list ≠ k1.string_of_list ∨ k3.char_ ≠ k1.char_ ∨
     k3.char_of_nat ≠ k1.char_of_nat ∨ k3.list ≠ k1.list ∨ k3.list_nil ≠ k1.list_nil ∨
     k3.list_cons ≠ k1.list_cons)⟩

/-- The reserved constructor names, which no added row of a stage carries. -/
def reservedCtorTexts : List Str :=
  [toStr "Nat.zero", toStr "Nat.succ", toStr "Bool.true", toStr "Bool.false"]

/-- Two stages' known tables agree in both directions outside the gate of the slots that changed. -/
theorem stageGate_agrees {k1 k3 : nbe.Known} {added : List U32} {names : Nat → Option Str}
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ names n.val = some text))
    (hres : ∀ n ∈ added, ∀ text, names n.val = some text → text ∉ reservedCtorTexts)
    (hnatCtors : k3.nat ≠ k1.nat → k3.nat_zero = none ∧ k3.nat_succ = none) :
    KnownAgrees k3 k1 (stageGate k1 k3) ∧ KnownAgrees k1 k3 (stageGate k1 k3) := by
  have hfixed : ∀ (i : Nat) (text : Str), (knownTexts.map toStr)[i]? = some text → text ∈ reservedCtorTexts →
      ∀ o1 o3, (knownOptions k1)[i]? = some o1 → (knownOptions k3)[i]? = some o3 → o3 = o1 := by
    intro i text ht hr o1 o3 h1 h3
    rcases hcls i text o1 o3 ht h1 h3 with h | ⟨-, n, hn, -, hnt⟩
    · exact h
    · exact absurd hr (hres n hn text hnt)
  have hz : k3.nat_zero = k1.nat_zero :=
    hfixed 1 (toStr "Nat.zero") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  have hs : k3.nat_succ = k1.nat_succ :=
    hfixed 2 (toStr "Nat.succ") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  have ht : k3.bool_true = k1.bool_true :=
    hfixed 10 (toStr "Bool.true") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  have hf : k3.bool_false = k1.bool_false :=
    hfixed 11 (toStr "Bool.false") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, hz.symm, hs.symm, ht.symm, hf.symm, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_, fun h => ?_, hz, hs, ht, hf, fun h => ?_⟩⟩
  all_goals simp only [stageGate, decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_not] at h
  · simp only [stageGate, decide_eq_true_eq]; exact .inl h
  · exact h.symm
  · obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm⟩
  · exact hnatCtors h
  · simp only [stageGate, decide_eq_true_eq]; exact .inl h
  · exact h
  · obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨h1, h2⟩ := hnatCtors h
    exact ⟨hz ▸ h1, hs ▸ h2⟩

/-- A slot the gate opens was empty at the earlier stage. -/
theorem stageGate_empty {k1 k3 : nbe.Known} {added : List U32} {names : Nat → Option Str}
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ names n.val = some text)) :
    ((stageGate k1 k3).nat = true → k1.nat = none) ∧
    ((stageGate k1 k3).str = true → k1.nat = none ∨ k1.string = none ∨ k1.string_of_list = none ∨
      k1.char_ = none ∨ k1.char_of_nat = none ∨ k1.list = none ∨ k1.list_nil = none ∨ k1.list_cons = none) := by
  have hslot : ∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k1)[i]? = some o1 → (knownOptions k3)[i]? = some o3 → o3 ≠ o1 → o1 = none := by
    intro i text o1 o3 ht h1 h3 hne
    rcases hcls i text o1 o3 ht h1 h3 with h | ⟨h, -⟩
    · exact absurd h hne
    · exact h
  have s0 := hslot 0 (toStr "Nat") k1.nat k3.nat (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  have s3 := hslot 3 (toStr "String") k1.string k3.string (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  have s4 := hslot 4 (toStr "String.ofList") k1.string_of_list k3.string_of_list (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  have s5 := hslot 5 (toStr "Char") k1.char_ k3.char_ (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  have s6 := hslot 6 (toStr "Char.ofNat") k1.char_of_nat k3.char_of_nat (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  have s7 := hslot 7 (toStr "List") k1.list k3.list (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  have s8 := hslot 8 (toStr "List.nil") k1.list_nil k3.list_nil (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  have s9 := hslot 9 (toStr "List.cons") k1.list_cons k3.list_cons (by simp [knownTexts]) (by simp [knownOptions])
    (by simp [knownOptions])
  refine ⟨fun h => s0 (by simpa [stageGate] using h), fun h => ?_⟩
  simp only [stageGate, decide_eq_true_eq] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact .inl (s0 h)
  · exact .inr (.inl (s3 h))
  · exact .inr (.inr (.inl (s4 h)))
  · exact .inr (.inr (.inr (.inl (s5 h))))
  · exact .inr (.inr (.inr (.inr (.inl (s6 h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (s7 h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (s8 h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (s9 h)))))))

end Layered.Check
