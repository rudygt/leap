module

public import SessionTheory.Inductive.Slots

@[expose] public section

/-!
# Readings That Depend Only on Family Slots

An expression of the extension with no constructor or recursor node at the new head
(`Expr.NoSelfCtorRecr`) reads the same behind two slot assignments that agree on family slots up to a
renaming of the slot context (`slotInterp_agree`).
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ₀ : Sigs} {ι : IndSig}

theorem Expr.NoSelfCtorRecr.subst {ζ : Sigs} {ℓ m n : Nat} {σ : Subst (ζ.snoc (.inductive ι)) ℓ m n}
    (hσ : ∀ v, (σ v).NoSelfCtorRecr) {e : Expr (ζ.snoc (.inductive ι)) ℓ m} (h : e.NoSelfCtorRecr) :
    (e.subst σ).NoSelfCtorRecr := by
  induction e generalizing n with
  | var v => exact hσ v
  | sort | const => trivial
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact False.elim h
    | there _ => exact ⟨fun i => ihps i hσ (h.1 i), fun i => ihf i hσ (h.2.1 i), fun i => ihr i hσ (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here => exact False.elim h
    | there _ =>
      exact ⟨fun i => ihps i hσ (h.1 i), fun t => ihms t hσ (h.2.1 t),
        fun t c => ihmins t c hσ (h.2.2.1 t c), fun i => ihis i hσ (h.2.2.2.1 i), ihmaj hσ h.2.2.2.2⟩
  | ind _ _ _ _ _ ihps ihis => exact ⟨fun i => ihps i hσ (h.1 i), fun i => ihis i hσ (h.2 i)⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα hσ h.1, ihr hσ h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα hσ h.1, ihr hσ h.2.1, iha hσ h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα hσ h.1, ihr hσ h.2.1, ihβ hσ h.2.2.1, ihf hσ h.2.2.2.1, ihh hσ h.2.2.2.2.1, iha hσ h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα hσ h.1, ihr hσ h.2.1, ihβ hσ h.2.2.1, ihf hσ h.2.2.2.1, iha hσ h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ hσ h.1, ih₂ hσ h.2⟩
  | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ =>
    refine ⟨ih₁ hσ h.1, ih₂ (fun v => ?_) h.2⟩
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift]; trivial
    · simp only [Subst.lift_castSucc]; exact (hσ w).rename _
  | letE _ _ _ ih₁ ih₂ ih₃ =>
    refine ⟨ih₁ hσ h.1, ih₂ hσ h.2.1, ih₃ (fun v => ?_) h.2.2⟩
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift]; trivial
    · simp only [Subst.lift_castSucc]; exact (hσ w).rename _

/-- A head renaming of the extension that fixes the new head and keeps older heads older. -/
theorem Expr.NoSelfCtorRecr.mapHead_fixHere {ζ₁ ζ₂ : Sigs} {ℓ n : Nat}
    (r : HeadRen (ζ₁.snoc (.inductive ι)) (ζ₂.snoc (.inductive ι)))
    (hthere : ∀ {sig : Sig} (η : Head ζ₁ sig), ∃ η' : Head ζ₂ sig, r.apply (.there η) = .there η')
    {e : Expr (ζ₁.snoc (.inductive ι)) ℓ n} (h : e.NoSelfCtorRecr) : (e.mapHead r).NoSelfCtorRecr := by
  induction e with
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact False.elim h
    | there η' =>
      obtain ⟨η'', hη⟩ := hthere η'
      simp only [Expr.mapHead, hη]
      exact ⟨fun i => ihps i (h.1 i), fun i => ihf i (h.2.1 i), fun i => ihr i (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here => exact False.elim h
    | there η' =>
      obtain ⟨η'', hη⟩ := hthere η'
      simp only [Expr.mapHead, hη]
      exact ⟨fun i => ihps i (h.1 i), fun t => ihms t (h.2.1 t),
        fun t c => ihmins t c (h.2.2.1 t c), fun i => ihis i (h.2.2.2.1 i), ihmaj h.2.2.2.2⟩
  | var | sort | const => trivial
  | ind _ _ _ _ _ ihps ihis => exact ⟨fun i => ihps i (h.1 i), fun i => ihis i (h.2 i)⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα h.1, ihr h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα h.1, ihr h.2.1, iha h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩

section Agree

variable {ℓ' ℓ N₁ N₂ : Nat} (lv : Param ℓ' → Level ℓ)

/-- Rename the slot context and keep the local variables after it. -/
def prefRen (ρ : Ren N₁ N₂) (n : Nat) : Ren (N₁ + n) (N₂ + n) := fun v =>
  if h : v.val < N₁ then ⟨(ρ ⟨v.val, h⟩).val, by have := (ρ ⟨v.val, h⟩).isLt; omega⟩
  else ⟨N₂ + (v.val - N₁), by omega⟩

theorem prefRen_natAdd (ρ : Ren N₁ N₂) {n : Nat} (v : Var n) :
    prefRen ρ n (Fin.natAdd N₁ v) = Fin.natAdd N₂ v := by
  apply Fin.ext
  simp [prefRen]

theorem prefRen_lift (ρ : Ren N₁ N₂) {n : Nat} : prefRen ρ (n + 1) = (prefRen ρ n).lift := by
  funext v
  apply Fin.ext
  simp only [prefRen, Ren.lift]
  by_cases h₁ : v.val < N₁
  · simp [h₁, show v.val < N₁ + n by omega]
  · by_cases h₂ : v.val < N₁ + n
    · simp [h₁, h₂]
    · simp [h₁, h₂]; omega

theorem wkN_rename_prefRen (ρ : Ren N₁ N₂) {n : Nat} (e : Expr ζ₀ ℓ N₁) :
    (e.wkN n).rename (prefRen ρ n) = (e.rename ρ).wkN n := by
  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename]
  congr 1
  funext v
  apply Fin.ext
  simp [prefRen, Ren.comp, Ren.wkN]

/-- Two slot assignments agreeing on family slots up to a renaming of the slot context read an
expression without constructor or recursor nodes at the new head alike, up to that renaming. -/
theorem slotInterp_agree (ρ : Ren N₁ N₂) (sl₁ : Slot ι ℓ → Expr ζ₀ ℓ N₁) (sl₂ : Slot ι ℓ → Expr ζ₀ ℓ N₂)
    (hfam : ∀ s us, sl₂ (.fam s us) = (sl₁ (.fam s us)).rename ρ) {n : Nat}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n} (h : e.NoSelfCtorRecr) :
    slotInterp lv sl₂ e = (slotInterp lv sl₁ e).rename (prefRen ρ n) := by
  induction e with
  | var v => simp [slotInterp, prefRen_natAdd]
  | sort u => simp [slotInterp]
  | const η us =>
    cases η with
    | there η => simp [slotInterp]
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [slotInterp, rename_apps, wkN_rename_prefRen, hfam, ihps _ (h.1 _), ihis _ (h.2 _)]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [slotInterp, ihps _ (h.1 _), ihis _ (h.2 _)]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here => exact False.elim h
    | there η => simp [slotInterp, ihps _ (h.1 _), ihf _ (h.2.1 _), ihr _ (h.2.2 _)]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here => exact False.elim h
    | there η =>
      simp [slotInterp, ihps _ (h.1 _), ihms _ (h.2.1 _), ihmins _ _ (h.2.2.1 _ _), ihis _ (h.2.2.2.1 _),
        ihmaj h.2.2.2.2]
  | quot η l α r ihα ihr =>
    cases η with
    | there η => simp [slotInterp, ihα h.1, ihr h.2]
  | quotMk η l α r a ihα ihr iha =>
    cases η with
    | there η => simp [slotInterp, ihα h.1, ihr h.2.1, iha h.2.2]
  | quotLift η l₁ l₂ α r β f hh a ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η =>
      simp [slotInterp, ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    cases η with
    | there η => simp [slotInterp, ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2]
  | app f a ihf iha => simp [slotInterp, ihf h.1, iha h.2]
  | lam t b iht ihb => simp [slotInterp, iht h.1, ihb h.2, prefRen_lift]
  | forallE t b iht ihb => simp [slotInterp, iht h.1, ihb h.2, prefRen_lift]
  | letE t v b iht ihv ihb => simp [slotInterp, iht h.1, ihv h.2.1, ihb h.2.2, prefRen_lift]

end Agree

end Leap.SessionTheory
