module

public import LeapRefinement.Statement.Soundness

/-! Basic facts about handle meanings and the settled declaration pass. -/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Leap.EndStatement
open Model (Name ULevel Term Hints Rule QuotKind Kind Row Signature Safety CtorDecl IndDecl
  MutualDef Decl)

/-! ### Basic lemmas on `Meaning.le` and `accepted` -/

theorem Meaning.le_refl (m : Meaning) : m ≤ m :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Meaning.le_trans {m₁ m₂ m₃ : Meaning} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) : m₁ ≤ m₃ :=
  ⟨fun h n hn => h₂₃.1 h n (h₁₂.1 h n hn),
   fun h l hl => h₂₃.2.1 h l (h₁₂.2.1 h l hl),
   fun h t ht => h₂₃.2.2 h t (h₁₂.2.2 h t ht)⟩

theorem accepted_nil (ms : Nat → InputId → Meaning) (iid : InputId) :
    accepted List.nil ms iid = [] := rfl

theorem acceptedState_snoc (tr : Transcript) (ev : Event)
    (ms : Nat → InputId → Meaning) (iid : InputId) :
    acceptedState (tr ++ [ev]) ms iid =
      stepAccepted ms iid tr.length ev (acceptedState tr ms iid) := by
  simp [acceptedState, List.zipIdx_append, List.foldl_append]

theorem Readable.meaning_mono {tr : Transcript} {ms : Nat → InputId → Meaning}
    (hr : Readable tr ms) {i₀ i : Nat} {iid : InputId}
    (hle : i₀ ≤ i) (hi : i ≤ tr.length) (hno : NoRollbackBetween tr iid i₀ i) :
    ms i₀ iid ≤ ms i iid := by
  induction i with
  | zero =>
    have : i₀ = 0 := Nat.eq_zero_of_le_zero hle
    subst this
    exact Meaning.le_refl _
  | succ k ih =>
    by_cases heq : i₀ = k + 1
    · subst heq; exact Meaning.le_refl _
    · have hle' : i₀ ≤ k := by omega
      have hk : k < tr.length := Nat.lt_of_succ_le hi
      have hno' : NoRollbackBetween tr iid i₀ k :=
        fun j ev hj1 hj2 hev hin => hno j ev hj1 (Nat.lt_succ_of_lt hj2) hev hin
      have h1 := ih hle' (Nat.le_of_lt hk) hno'
      have hev : tr[k]? = some (tr[k]'hk) := List.getElem?_eq_getElem hk
      have h2 : ms k iid ≤ ms (k + 1) iid := by
        apply hr.kept k (tr[k]'hk) iid hev
        by_cases hin : (tr[k]'hk).input = iid
        · exact Or.inr (hno k (tr[k]'hk) hle' (Nat.lt_succ_self k) hev hin)
        · exact Or.inl hin
      exact Meaning.le_trans h1 h2

end Leap.Statement
