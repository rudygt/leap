module

public import SessionTheory.Inductive.SlotCtx

@[expose] public section

/-!
# Back from the Slot Reading

The reading of an expression behind the slot context of a list of roles, mapped back into the extension
and with every slot variable replaced by its role's head term (`backSubst`), is the expression with every
node at the new head unfolded to its head term (`bridge`), provided every role occurring in it is listed.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value Leap.EndStatement

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

noncomputable local instance : DecidableEq (Slot ι ℓ) := Classical.decEq _

theorem recrSubst_pointwise {ζ ζ' : Sigs} {ℓ' n n' : Nat} {s : ι.SortIdx}
    (F : Expr ζ ℓ n → Expr ζ' ℓ' n') (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n) (is : Fin (ι.allNindices s) → Expr ζ ℓ n)
    (maj : Expr ζ ℓ n) (v : Fin (ι.recrEnd s)) :
    F (Inductive.recrSubst ps ms mins is maj v) =
      Inductive.recrSubst (fun p => F (ps p)) (fun t => F (ms t)) (fun t c => F (mins t c)) (fun i => F (is i))
        (F maj) v := by
  obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
  cases b with
  | param p => rw [Inductive.recrSubst_param, Inductive.recrSubst_param]
  | motive t => rw [Inductive.recrSubst_motive, Inductive.recrSubst_motive]
  | case t c => rw [Inductive.recrSubst_case, Inductive.recrSubst_case]
  | index i => rw [Inductive.recrSubst_index, Inductive.recrSubst_index]
  | major => rw [Inductive.recrSubst_major, Inductive.recrSubst_major]

/-- Each slot variable of the listed roles to its role's head term; the remaining variables to themselves. -/
noncomputable def backSubst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (L : List (Slot ι ℓ)) (n : Nat) :
    Subst (ζ₀.snoc (.inductive ι)) ℓ (L.length + n) n := fun v =>
  if h : v.val < L.length then (slotSpec E₀ I L[v.val]).term.wkClosed
  else .var ⟨v.val - L.length, by omega⟩

theorem backSubst_lift (L : List (Slot ι ℓ)) (n : Nat) :
    (backSubst E₀ I L n).lift = backSubst E₀ I L (n + 1) := by
  funext v
  refine Fin.lastCases ?_ (fun w => ?_) v
  · simp only [Subst.lift, backSubst, Fin.val_last, show ¬ L.length + n < L.length by omega, dite_false]
    simp [Fin.last]
  · simp only [Subst.lift_castSucc, backSubst, Fin.val_castSucc]
    by_cases h : w.val < L.length
    · simp [h, Expr.wkClosed]
    · simp only [h, dite_false]
      simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
      omega

theorem backSubst_slotAt (L : List (Slot ι ℓ)) {x : Slot ι ℓ} (hx : x ∈ L) (n : Nat) :
    (((slotAt L L.length x).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).wkN n).subst
        (backSubst E₀ I L n) = (slotSpec E₀ I x).term.wkClosed := by
  have hlt := List.idxOf_lt_length_of_mem hx
  simp only [slotAt, hlt, dite_true]
  simp [backSubst, hlt, List.getElem_idxOf hlt]

/-- The reading of an expression whose roles are listed, mapped back and with the slot variables replaced by
their head terms, unfolds every node at the new head to its head term. -/
theorem bridge (L : List (Slot ι ℓ)) {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (he : e.SlotsIn (· ∈ L)) :
    ((slotInterp Level.param (slotAt L L.length) e).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).subst
      (backSubst E₀ I L n) = unslot E₀ I e := by
  induction e with
  | var v =>
    simp [slotInterp, backSubst, unslot]
  | sort u => simp [slotInterp, unslot, Level.inst_id]
  | const η us =>
    cases η with
    | there η => simp [slotInterp, unslot, Head.map, fun_instL_param]
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [slotInterp, unslot, fun_instL_param, Expr.map_apps, Expr.subst_apps, Expr.map_wkN]
      rw [show ((slotAt L L.length (.fam s us)).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).wkN _ =
        ((slotAt L L.length (.fam s us)).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).wkN _ from rfl,
        backSubst_slotAt L he.1]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp [ihps p (he.2.1 p)]
      · simp [ihis j (he.2.2 j)]
    | there η =>
      simp [slotInterp, unslot, Head.map, fun_instL_param, ihps _ (he.1 _), ihis _ (he.2 _)]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [slotInterp, unslot, fun_instL_param, Expr.map_apps, Expr.subst_apps, Expr.map_wkN]
      rw [backSubst_slotAt L he.1]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp [ihps p (he.2.1 p)]
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j
        · simp [ihf f (he.2.2.1 f)]
        · simp [ihr r (he.2.2.2 r)]
    | there η =>
      simp [slotInterp, unslot, Head.map, fun_instL_param, ihps _ (he.1 _), ihf _ (he.2.1 _), ihr _ (he.2.2 _)]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [slotInterp, unslot, fun_instL_param, Level.inst_id, Expr.map_apps, Expr.subst_apps, Expr.map_wkN]
      rw [backSubst_slotAt L he.1]
      congr 1
      funext v
      rw [recrSubst_pointwise (fun e => (e.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).subst
        (backSubst E₀ I L _))]
      simp only [ihps _ (he.2.1 _), ihms _ (he.2.2.1 _), ihmins _ _ (he.2.2.2.1 _ _), ihis _ (he.2.2.2.2.1 _),
        ihmaj he.2.2.2.2.2]
    | there η =>
      simp [slotInterp, unslot, Head.map, fun_instL_param, Level.inst_id, ihps _ (he.1 _), ihms _ (he.2.1 _),
        ihmins _ _ (he.2.2.1 _ _), ihis _ (he.2.2.2.1 _), ihmaj he.2.2.2.2]
  | quot η l α r ihα ihr =>
    cases η with
    | there η => simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2]
  | quotMk η l α r a ihα ihr iha =>
    cases η with
    | there η => simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2.1, iha he.2.2]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η =>
      simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2.1, ihβ he.2.2.1, ihf he.2.2.2.1,
        ihh he.2.2.2.2.1, iha he.2.2.2.2.2]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    cases η with
    | there η =>
      simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2.1, ihβ he.2.2.1, ihf he.2.2.2.1,
        iha he.2.2.2.2]
  | app f a ihf iha => simp [slotInterp, unslot, ihf he.1, iha he.2]
  | lam t b iht ihb => simp [slotInterp, unslot, iht he.1, ← ihb he.2, backSubst_lift]
  | forallE t b iht ihb => simp [slotInterp, unslot, iht he.1, ← ihb he.2, backSubst_lift]
  | letE t v b iht ihv ihb =>
    simp [slotInterp, unslot, iht he.1, ihv he.2.1, ← ihb he.2.2, backSubst_lift]

theorem Ctx.SlotsIn.get {P : Slot ι ℓ → Prop} {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (h : Γ.SlotsIn P) (v : Var n) : (Γ.get v).SlotsIn P := by
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ t ih =>
    simp only [Ctx.get]
    split
    · exact h.2.wk
    · exact (ih h.1 _).wk

theorem backSubst_wkLE (L : List (Slot ι ℓ)) {n : Nat} (e : Expr ζ₀ ℓ L.length) :
    ((Expr.wkLE (Nat.le_add_right L.length n) e).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).subst
        (backSubst E₀ I L n) =
      (((e.map (Sigs.Prefix.step (sig := .inductive ι) .refl) : Expr _ ℓ (L.length + 0)).subst
        (backSubst E₀ I L 0)).wkClosed (n := n)) := by
  rw [Expr.wkClosed_eq_rename, Expr.wkLE, Expr.map_rename, Expr.rename_subst, Expr.subst_rename]
  congr 1
  funext v
  simp [Subst.precomp, Subst.rename, backSubst, v.isLt, Expr.wkClosed_eq_rename, Expr.wkClosed]

section Stage

variable {K : HeadRuleSet (ζ₀.snoc (.inductive ι))} (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hK

theorem stage_formation : ∀ k, K.allow .here k → k = .indDF ∨ k = .ctorDF ∨ k = .recrDF := by
  intro k hk
  rcases hK with rfl | rfl | rfl
  · exact .inl hk
  · rcases hk with hk | hk
    · exact .inl hk
    · exact .inr (.inl hk)
  · exact hk

theorem stage_noRec_le : HeadRuleSet.noRec.Le K := by
  intro _ η k hk
  rcases hK with rfl | rfl | rfl
  · exact hk
  · exact noRec_le_stageC η k hk
  · cases η with
    | here => exact .inl hk
    | there _ => trivial

theorem stage_quotRegular : K.QuotRegular := by
  intro η _
  cases η with
  | there _ => rcases hK with rfl | rfl | rfl <;> trivial

theorem stage_recr_ctor : K.allow .here .recrDF → K.allow .here .ctorDF := by
  intro h
  rcases hK with rfl | rfl | rfl
  · exact absurd h (by simp [stageFRules, HeadRuleSet.noRec])
  · exact absurd h (by simp [stageCRules])
  · exact .inr (.inl rfl)

theorem stage_mapsTo : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs .all K := by
  intro _ η _ _
  rcases hK with rfl | rfl | rfl <;> trivial

end Stage

section Back

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

theorem headOK_stage : ∀ x : Slot ι ℓ, Permitted K I x → HeadOK E₀ I K x :=
  headOK_of_permitted hE₀ hI (stage_noRec_le hK) (stage_quotRegular hK) (stage_recr_ctor hK)

/-- A type of the extension well formed at a stage rule set is convertible there to its unfolding, in any
context. -/
theorem unslot_conv_closed {n : Nat} (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) {T : Expr (ζ₀.snoc (.inductive ι)) ℓ 0}
    {u : Level ℓ} (hT : (E₀.snoc (.inductive I))[.nil] ⊢[K] T : .sort u) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] T.wkClosed ≡ (unslot E₀ I T).wkClosed : .sort u := by
  have h := (slots_back (stage_quotRegular hK) (headOK_stage hE₀ hI hK) hT).2
  have hw := DefeqR.substitution (SubstWFR.nil_left (Γ := Γ) (σ := fun v => v.elim0)) h
  rwa [closed_subst_eq_wkClosed, closed_subst_eq_wkClosed, closed_subst_eq_wkClosed, Expr.wkClosed_sort] at hw

/-- Back from behind the slot context of a closed set of permitted roles: the substitution of head terms
for slot variables is well typed into any context well formed at the stage whose roles are listed. -/
theorem backSubst_wf {S : Finset (Slot ι ℓ)} (hSc : ∀ x ∈ S, deps hE₀ hI x ⊆ S) (hSp : ∀ x ∈ S, Permitted K I x)
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok)
    (hΓS : Γ.SlotsIn (· ∈ S)) :
    SubstWFR (E₀.snoc (.inductive I)) K
      ((slotCtx E₀ I (slotList S) (slotList S).length ++
        slotInterpCtx Level.param (slotAt (slotList S) (slotList S).length) Γ).map
          (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs)
      Γ (backSubst E₀ I (slotList S) n) := by
  intro v
  rw [Ctx.get_map]
  by_cases hv : v.val < (slotList S).length
  · obtain ⟨w, rfl⟩ : ∃ w : Fin (slotList S).length, v = w.castLE (Nat.le_add_right _ n) :=
      ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    have hxS : (slotList S)[w.val] ∈ S := getElem_slotList_mem S w.val w.isLt
    have hpos : (slotList S).idxOf (slotList S)[w.val] = w.val := idxOf_slotList_getElem S w.val w.isLt
    have hget : (slotCtx E₀ I (slotList S) (slotList S).length).get w =
        slotInterp Level.param (slotAt (slotList S) (slotList S).length) (headPi E₀ I (slotList S)[w.val]) := by
      have h := slotCtx_get hE₀ hI S hSc hxS (k := (slotList S).length) (by omega)
      convert h using 2
      exact Fin.ext hpos.symm
    rw [Ctx.get_append_wkLE, hget]
    have hb := backSubst_wkLE (E₀ := E₀) (I := I) (slotList S) (n := n)
      (slotInterp Level.param (slotAt (slotList S) (slotList S).length) (headPi E₀ I (slotList S)[w.val]))
    erw [hb, bridge (slotList S)
      ((deps_slotsIn hE₀ hI _).mono fun y hy => (mem_slotList S).mpr (hSc _ hxS hy))]
    have hρ : backSubst E₀ I (slotList S) n (w.castLE (Nat.le_add_right _ n)) =
        (slotSpec E₀ I (slotList S)[w.val]).term.wkClosed := by
      simp [backSubst, w.isLt]
    rw [hρ]
    obtain ⟨htele, ⟨u, hret⟩, hbody⟩ := headOK_stage hE₀ hI hK _ (hSp _ hxS)
    have hterm := lam_typedR (Γ := Γ) _ htele hret hbody
    obtain ⟨l₁, hpi⟩ := Ctx.pi_isTypeR (Γ := (.nil : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 0))
      (by simpa using htele) (by simpa using hret)
    have hconv := unslot_conv_closed hE₀ hI hK Γ (by simpa using hpi)
    exact .defeqDF (by simpa [headPi] using hconv) hterm
  · obtain ⟨w, rfl⟩ : ∃ w : Var n, v = Fin.natAdd (slotList S).length w :=
      ⟨⟨v.val - (slotList S).length, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [slotInterpCtx_get]
    erw [bridge (slotList S) ((Ctx.SlotsIn.get hΓS w).mono fun y hy => (mem_slotList S).mpr hy)]
    have hρ : backSubst E₀ I (slotList S) n (Fin.natAdd (slotList S).length w) = .var w := by
      simp [backSubst]
    rw [hρ]
    obtain ⟨l, hl⟩ := hΓ.get w
    have hrt := (slots_back (stage_quotRegular hK) (headOK_stage hE₀ hI hK) hl).2
    exact .defeqDF hrt (hΓ.var w)

/-- A judgment read behind the slot context of a closed set of permitted roles that lists the roles of its
terms and context comes back as the judgment of the unfoldings at the stage. -/
theorem transfer_back {S : Finset (Slot ι ℓ)} (hSc : ∀ x ∈ S, deps hE₀ hI x ⊆ S)
    (hSp : ∀ x ∈ S, Permitted K I x) {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) (hΓS : Γ.SlotsIn (· ∈ S))
    {a b t : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (ha : a.SlotsIn (· ∈ S)) (hb : b.SlotsIn (· ∈ S))
    (ht : t.SlotsIn (· ∈ S))
    (h : E₀[slotCtx E₀ I (slotList S) (slotList S).length ++
        slotInterpCtx Level.param (slotAt (slotList S) (slotList S).length) Γ] ⊢
      slotInterp Level.param (slotAt (slotList S) (slotList S).length) a ≡
        slotInterp Level.param (slotAt (slotList S) (slotList S).length) b :
        slotInterp Level.param (slotAt (slotList S) (slotList S).length) t) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] unslot E₀ I a ≡ unslot E₀ I b : unslot E₀ I t := by
  have hm := DefeqR.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl) (stage_mapsTo hK) h
  have hs := DefeqR.substitution (backSubst_wf hE₀ hI hK hSc hSp hΓ hΓS) hm
  have mem : ∀ {m : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ m}, e.SlotsIn (· ∈ S) →
      e.SlotsIn (· ∈ slotList S) := fun he => he.mono fun y hy => (mem_slotList S).mpr hy
  erw [bridge _ (mem ha), bridge _ (mem hb), bridge _ (mem ht)] at hs
  exact hs

end Back

end Leap.SessionTheory
