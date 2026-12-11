module

public import SessionTheory.Inductive.Checked

@[expose] public section

/-!
# Readings of open trees

A reading of a cell tree depends only on the open tree at its handle: two handles with the same open
tree read alike. So a `TreeReads` of an open tree holds at every handle of that tree.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} {index : H → Nat}

/-- Two handles with the same open tree read alike. -/
theorem ExprDenotes.treeAt {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {C : Cells H} {ps : List H} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {r : Expr ζ ps.length n}
    (h : ExprDenotes index E K B C.node C.level ps hnd Ξ φ e r) :
    ∀ {t : BlockRaw H} {e' : H}, TreeAt index C e t → TreeAt index C e' t →
      ExprDenotes index E K B C.node C.level ps hnd Ξ φ e' r := by
  induction h with
  | bound hlt hn =>
    intro t e' ht ht'
    cases ht with
    | bound hn2 =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | bound hn3 => exact .bound hlt hn3
    | _ => simp_all
  | free hn hφ =>
    intro t e' ht ht'
    cases ht with
    | free hn2 =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | free hn3 => exact .free hn3 hφ
    | _ => simp_all
  | sort hn hu =>
    intro t e' ht ht'
    cases ht with
    | sort hn2 =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | sort hn3 => exact .sort hn3 hu
    | _ => simp_all
  | const hn hr hc hus ht0 =>
    intro t e' ht ht'
    cases ht with
    | const hn2 =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | const hn3 => exact .const hn3 hr hc hus ht0
    | _ => simp_all
  | app hn _ _ ih1 ih2 =>
    intro t e' ht ht'
    cases ht with
    | app hn2 hF hX =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | app hn3 hF' hX' => exact .app hn3 (ih1 hF hF') (ih2 hX hX')
    | _ => simp_all
  | lam hn _ _ ih1 ih2 =>
    intro t e' ht ht'
    cases ht with
    | lam hn2 hA hB =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | lam hn3 hA' hB' => exact .lam hn3 (ih1 hA hA') (ih2 hB hB')
    | _ => simp_all
  | pi hn _ _ ih1 ih2 =>
    intro t e' ht ht'
    cases ht with
    | pi hn2 hA hB =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | pi hn3 hA' hB' => exact .pi hn3 (ih1 hA hA') (ih2 hB hB')
    | _ => simp_all
  | letE hn _ _ _ ih1 ih2 ih3 =>
    intro t e' ht ht'
    cases ht with
    | letE hn2 hA hV hB =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | letE hn3 hA' hV' hB' => exact .letE hn3 (ih1 hA hA') (ih2 hV hV') (ih3 hB hB')
    | _ => simp_all
  | natLit hn ht0 =>
    intro t e' ht ht'
    cases ht with
    | natLit hn2 =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | natLit hn3 => exact .natLit hn3 ht0
    | _ => simp_all
  | strLit hn ht0 =>
    intro t e' ht ht'
    cases ht with
    | strLit hn2 =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | strLit hn3 => exact .strLit hn3 ht0
    | _ => simp_all
  | proj hn hr hc hd hu hlt hf _ hty hown htp ih =>
    intro t e' ht ht'
    cases ht with
    | proj hn2 hX =>
      rw [hn] at hn2; cases hn2
      cases ht' with
      | proj hn3 hX' => exact .proj hn3 hr hc hd hu hlt hf (ih hX hX') hty hown htp
    | _ => simp_all

/-- A reading of an open tree holds at every handle of that tree. -/
theorem TreeReads.at {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre}
    {C : Cells H} {ps : List H} {hnd : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : H → Option (Var n)} {t : BlockRaw H} {X : Expr ζ ps.length n}
    (h : TreeReads (index := index) E B C ps hnd Ξ φ t X) {e : H} (he : TreeAt index C e t) :
    ExprDenotes index E .all B C.node C.level ps hnd Ξ φ e X := by
  obtain ⟨e₀, h₀, hr⟩ := h
  exact hr.treeAt h₀ he

end Leap.SessionTheory
