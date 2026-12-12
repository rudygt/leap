module

public import SessionTheory.Inductive.SlotsSound
public import SessionTheory.Inductive.TeleAt

@[expose] public section

/-!
# Nodes at the New Head Unfolded to Their Head Terms (L2)

`unslot` replaces each node at the new head of `E₀.snoc (.inductive I)` by the η-expanded head term of its
role (`slotSpec`) applied to the node's arguments. It is what the slot reading of a term becomes after the
reading is mapped back into the extension and every slot variable is replaced by its head term. Along a
derivation at a rule set allowing only formation rules at the new head, a term is convertible to its unfolding
(`slots_back`).
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)

/-- Unfold every node at the new head to its role's head term applied to the node's arguments. -/
def unslot : {n : Nat} → Expr (ζ₀.snoc (.inductive ι)) ℓ n → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  | _, .var v => .var v
  | _, .sort u => .sort u
  | _, .const η us => .const η us
  | n, .ind .here s us ps is =>
      ((slotSpec E₀ I (.fam s us)).term.wkClosed (n := n)).apps
        (Fin.append (fun p => unslot (ps p)) fun i => unslot (is i))
  | _, .ind (.there η) s us ps is => .ind (.there η) s us (fun p => unslot (ps p)) fun i => unslot (is i)
  | n, .ctor .here s c us ps fds recFds =>
      ((slotSpec E₀ I (.ctor s c us)).term.wkClosed (n := n)).apps
        (Fin.append (fun p => unslot (ps p)) (Fin.append (fun f => unslot (fds f)) fun r => unslot (recFds r)))
  | _, .ctor (.there η) s c us ps fds recFds =>
      .ctor (.there η) s c us (fun p => unslot (ps p)) (fun f => unslot (fds f)) fun r => unslot (recFds r)
  | n, .recr .here s us l ps ms mins is maj =>
      ((slotSpec E₀ I (.recr s us l)).term.wkClosed (n := n)).apps
        (Inductive.recrSubst (fun p => unslot (ps p)) (fun t => unslot (ms t)) (fun t c => unslot (mins t c))
          (fun i => unslot (is i)) (unslot maj))
  | _, .recr (.there η) s us l ps ms mins is maj =>
      .recr (.there η) s us l (fun p => unslot (ps p)) (fun t => unslot (ms t)) (fun t c => unslot (mins t c))
        (fun i => unslot (is i)) (unslot maj)
  | _, .quot η l α r => .quot η l (unslot α) (unslot r)
  | _, .quotMk η l α r a => .quotMk η l (unslot α) (unslot r) (unslot a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
      .quotLift η l₁ l₂ (unslot α) (unslot r) (unslot β) (unslot f) (unslot h) (unslot a)
  | _, .quotInd η l α r β f a => .quotInd η l (unslot α) (unslot r) (unslot β) (unslot f) (unslot a)
  | _, .app f a => .app (unslot f) (unslot a)
  | _, .lam t b => .lam (unslot t) (unslot b)
  | _, .forallE t b => .forallE (unslot t) (unslot b)
  | _, .letE t v b => .letE (unslot t) (unslot v) (unslot b)

theorem rename_apps' {ζ : Sigs} {m n k : Nat} (ρ : Ren m n) (f : Expr ζ ℓ m) (args : Fin k → Expr ζ ℓ m) :
    (f.apps args).rename ρ = (f.rename ρ).apps fun i => (args i).rename ρ := by
  rw [← Expr.subst_vars, Expr.subst_apps]
  simp only [Expr.subst_vars]

theorem unslot_rename {m n : Nat} (ρ : Ren m n) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ m) :
    unslot E₀ I (e.rename ρ) = (unslot E₀ I e).rename ρ := by
  induction e generalizing n with
  | var v => rfl
  | sort u => rfl
  | const η us => rfl
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [Expr.rename, unslot, rename_apps', Expr.wkClosed_rename, ihps, ihis]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [unslot, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [Expr.rename, unslot, rename_apps', Expr.wkClosed_rename, ihps, ihf, ihr]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j <;> simp
    | there η => simp [unslot, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [Expr.rename, unslot, rename_apps', Expr.wkClosed_rename, ihps, ihms, ihmins, ihis, ihmaj]
      congr 1
      have h := Inductive.recrSubst_comp (ps₁ := fun p => unslot E₀ I (ps p))
        (ms₁ := fun t => unslot E₀ I (ms t)) (mins₁ := fun t c => unslot E₀ I (mins t c))
        (is₁ := fun i => unslot E₀ I (is i)) (maj₁ := unslot E₀ I maj) (fun v => Expr.var (ρ v))
      simp only [Expr.subst_vars] at h
      refine h.symm.trans ?_
      funext i
      simp [Subst.comp]
    | there η => simp [unslot, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr => simp [unslot, ihα, ihr]
  | quotMk η l α r a ihα ihr iha => simp [unslot, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha => simp [unslot, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha => simp [unslot, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [unslot, ihf, iha]
  | lam t b iht ihb => simp [unslot, iht, ihb]
  | forallE t b iht ihb => simp [unslot, iht, ihb]
  | letE t v b iht ihv ihb => simp [unslot, iht, ihv, ihb]

theorem unslot_wk {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    unslot E₀ I e.wk = (unslot E₀ I e).wk := by
  simp only [Expr.wk, Expr.wkFrom, unslot_rename]

theorem unslot_subst {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ m) :
    unslot E₀ I (e.subst σ) = (unslot E₀ I e).subst fun v => unslot E₀ I (σ v) := by
  induction e generalizing n with
  | var v => rfl
  | sort u => rfl
  | const η us => rfl
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [Expr.subst, unslot, Expr.subst_apps, Expr.wkClosed_subst, ihps, ihis]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [unslot, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [Expr.subst, unslot, Expr.subst_apps, Expr.wkClosed_subst, ihps, ihf, ihr]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j <;> simp
    | there η => simp [unslot, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [Expr.subst, unslot, Expr.subst_apps, Expr.wkClosed_subst, ihps, ihms, ihmins, ihis, ihmaj]
      congr 1
      have h := Inductive.recrSubst_comp (ps₁ := fun p => unslot E₀ I (ps p))
        (ms₁ := fun t => unslot E₀ I (ms t)) (mins₁ := fun t c => unslot E₀ I (mins t c))
        (is₁ := fun i => unslot E₀ I (is i)) (maj₁ := unslot E₀ I maj) (fun v => unslot E₀ I (σ v))
      refine h.symm.trans ?_
      funext i
      simp [Subst.comp]
    | there η => simp [unslot, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr => simp [unslot, ihα, ihr]
  | quotMk η l α r a ihα ihr iha => simp [unslot, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha => simp [unslot, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha => simp [unslot, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [unslot, ihf, iha]
  | lam t b iht ihb =>
    simp only [Expr.subst, unslot, iht, ihb]
    congr 2
    funext v
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift, unslot]
    · simp [Subst.lift, unslot_wk]
  | forallE t b iht ihb =>
    simp only [Expr.subst, unslot, iht, ihb]
    congr 2
    funext v
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift, unslot]
    · simp [Subst.lift, unslot_wk]
  | letE t v b iht ihv ihb =>
    simp only [Expr.subst, unslot, iht, ihv, ihb]
    congr 2
    funext u
    refine Fin.lastCases ?_ (fun w => ?_) u
    · simp [Subst.lift, unslot]
    · simp [Subst.lift, unslot_wk]

theorem unslot_inst {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)) (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    unslot E₀ I (e.inst a) = (unslot E₀ I e).inst (unslot E₀ I a) := by
  rw [Expr.inst, unslot_subst, Expr.inst]
  congr 1
  funext v
  refine Fin.lastCases ?_ (fun w => ?_) v
  · simp [Subst.extend_last]
  · simp [Subst.extend_castSucc, Subst.id, unslot]

/-- An older expression has no node at the new head. -/
theorem unslot_map {n : Nat} (Y : Expr ζ₀ ℓ n) :
    unslot E₀ I (Y.map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))) = Y.map (.step .refl) := by
  induction Y with
  | var v => rfl
  | sort u => rfl
  | const η us => rfl
  | ind η s us ps is ihps ihis => simp [Expr.map, Head.map, unslot, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr => simp [Expr.map, Head.map, unslot, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    simp [Expr.map, Head.map, unslot, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr => simp [Expr.map, unslot, ihα, ihr]
  | quotMk η l α r a ihα ihr iha => simp [Expr.map, unslot, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha => simp [Expr.map, unslot, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha => simp [Expr.map, unslot, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [Expr.map, unslot, ihf, iha]
  | lam t b iht ihb => simp [Expr.map, unslot, iht, ihb]
  | forallE t b iht ihb => simp [Expr.map, unslot, iht, ihb]
  | letE t v b iht ihv ihb => simp [Expr.map, unslot, iht, ihv, ihb]

/-- An older expression substituted by the extension's terms unfolds to the expression substituted by their
unfoldings. -/
theorem unslot_map_subst {m n : Nat} (Y : Expr ζ₀ ℓ m) (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n) :
    unslot E₀ I ((Y.map (.step .refl)).subst σ) = (Y.map (.step .refl)).subst fun v => unslot E₀ I (σ v) := by
  rw [unslot_subst, unslot_map]

theorem unslot_wkClosed {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ℓ 0) :
    unslot E₀ I (e.wkClosed (n := n)) = (unslot E₀ I e).wkClosed := by
  rw [Expr.wkClosed_eq_rename, Expr.wkClosed_eq_rename, unslot_rename]

theorem unslot_apps {n k : Nat} (f : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (args : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    unslot E₀ I (f.apps args) = (unslot E₀ I f).apps fun i => unslot E₀ I (args i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Expr.apps_last, Expr.apps_last]; simp only [unslot, ih]

theorem unslot_motiveResult {n k : Nat} (m : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    unslot E₀ I (Inductive.motiveResult m is maj) =
      Inductive.motiveResult (unslot E₀ I m) (fun i => unslot E₀ I (is i)) (unslot E₀ I maj) := by
  simp only [Inductive.motiveResult, unslot, unslot_apps]

section OlderBlock

variable {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι')) (ls : Fin ι'.nlevels → Level ℓ) {n : Nat}
  (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))
  (fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)

theorem block_there : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
  Entry.block_map _ _

theorem unslot_ordinaryFieldExpr (f : Fin (ι'.ctors s c).nfields) :
    unslot E₀ I ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinaryFieldExpr ls ps fds f) =
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinaryFieldExpr ls
        (fun q => unslot E₀ I (ps q)) (fun q => unslot E₀ I (fds q)) f := by
  rw [block_there]
  have h : ∀ (ps' : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
      (fds' : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (((E₀.get η₀).block.map (.step .refl)).ctors s c).ordinaryFieldExpr ls ps' fds' f =
        ((((E₀.get η₀).block.ctors s c).ordinaryFieldExpr ls (ctorVars s c) (fieldVars s c) f).map
          (.step .refl)).subst (Fin.append ps' fds') := by
    intro ps' fds'
    rw [Ctor.ordinaryFieldExpr_map, Ctor.ordinaryFieldExpr_subst]
    simp [ctorVars, fieldVars, Inductive.map]
  rw [h, unslot_map_subst, h]
  congr 1
  funext q
  refine Fin.addCases (fun p => ?_) (fun j => ?_) q <;> simp

theorem unslot_recursiveFieldExpr (f : Fin (ι'.ctors s c).nrecFields) :
    unslot E₀ I ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursiveFieldExpr
        ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls ps fds f) =
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursiveFieldExpr
        ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
        (fun q => unslot E₀ I (ps q)) (fun q => unslot E₀ I (fds q)) f := by
  rw [block_there]
  have h : ∀ (ps' : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
      (fds' : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (((E₀.get η₀).block.map (.step .refl)).ctors s c).recursiveFieldExpr ((E₀.get η₀).block.map (.step .refl))
          (.there η₀) ls ps' fds' f =
        ((((E₀.get η₀).block.ctors s c).recursiveFieldExpr (E₀.get η₀).block η₀ ls (ctorVars s c)
          (fieldVars s c) f).map (.step .refl)).subst (Fin.append ps' fds') := by
    intro ps' fds'
    rw [Ctor.recursiveFieldExpr_map, Ctor.recursiveFieldExpr_subst]
    simp [ctorVars, fieldVars, Inductive.map]
    rfl
  rw [h, unslot_map_subst, h]
  congr 1
  funext q
  refine Fin.addCases (fun p => ?_) (fun j => ?_) q <;> simp

theorem unslot_targetIndex (i : Fin (ι'.nindices s)) :
    unslot E₀ I ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls ps fds i) =
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls
        (fun q => unslot E₀ I (ps q)) (fun q => unslot E₀ I (fds q)) i := by
  rw [block_there]
  have h : ∀ (ps' : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
      (fds' : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (((E₀.get η₀).block.map (.step .refl)).ctors s c).targetIndex ls ps' fds' i =
        ((((E₀.get η₀).block.ctors s c).targetIndex ls (ctorVars s c) (fieldVars s c) i).map
          (.step .refl)).subst (Fin.append ps' fds') := by
    intro ps' fds'
    rw [Ctor.targetIndex_map, Ctor.targetIndex_subst]
    simp [ctorVars, fieldVars, Inductive.map]
  rw [h, unslot_map_subst, h]
  congr 1
  funext q
  refine Fin.addCases (fun p => ?_) (fun j => ?_) q <;> simp

end OlderBlock

section HeadBodies

variable (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) {n : Nat}

theorem slotSpec_fam_body_subst (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Expr.subst (m := (slotSpec E₀ I (.fam s ls)).arity) (Fin.append ps is) (slotSpec E₀ I (.fam s ls)).body =
      .ind .here s ls ps is := by
  simp only [slotSpec, indHeadSpec, Expr.subst]
  congr 1 <;> funext i
  · exact Fin.append_left ps is i
  · exact Fin.append_right ps is i

theorem slotSpec_fam_ret_subst (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ (slotSpec E₀ I (.fam s ls)).arity n) :
    Expr.subst σ (slotSpec E₀ I (.fam s ls)).ret = .sort (((E₀.snoc (.inductive I)).get .here).block.level{ls}) := by
  simp [slotSpec, indHeadSpec, Expr.subst]

theorem slotSpec_ctor_body_subst (c : Fin (ι.nctors s)) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Expr.subst (m := (slotSpec E₀ I (.ctor s c ls)).arity) (Fin.append ps (Fin.append fds recFds))
        (slotSpec E₀ I (.ctor s c ls)).body = .ctor .here s c ls ps fds recFds := by
  simp only [slotSpec, canonCtorHeadSpec, ctorHeadSpec, Expr.subst]
  congr 1
  · funext q
    exact Fin.append_left ps _ q
  · funext f
    simp only [Perm.id]
    exact (Fin.append_right ps _ (Fin.castAdd _ f)).trans (Fin.append_left fds recFds f)
  · funext r
    simp only [Perm.id]
    exact (Fin.append_right ps _ (Fin.natAdd _ r)).trans (Fin.append_right fds recFds r)

theorem slotSpec_recr_body_subst (t : ι.SortIdx) (l : Level ℓ) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (u : ι.SortIdx) → Fin (ι.allNctors u) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Expr.subst (m := (slotSpec E₀ I (.recr t ls l)).arity) (Inductive.recrSubst ps ms mins is maj)
        (slotSpec E₀ I (.recr t ls l)).body = .recr .here t ls l ps ms mins is maj := by
  simp only [slotSpec, recrHeadSpec, Expr.subst]
  congr 1
  · funext p; exact Inductive.recrSubst_param ps ms mins is maj p
  · funext u; exact Inductive.recrSubst_motive ps ms mins is maj u
  · funext u c; exact Inductive.recrSubst_case ps ms mins is maj u c
  · funext i; exact Inductive.recrSubst_index ps ms mins is maj i
  · exact Inductive.recrSubst_major ps ms mins is maj

end HeadBodies

section RoundTrip

variable {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}

/-- A role's head specification is well formed at the rule set `K`. -/
def HeadOK (K : HeadRuleSet (ζ₀.snoc (.inductive ι))) (x : Slot ι ℓ) : Prop :=
  (E₀.snoc (.inductive I))[(slotSpec E₀ I x).tele] ⊢[K] ok ∧
  (∃ u, (E₀.snoc (.inductive I))[(slotSpec E₀ I x).tele] ⊢[K] (slotSpec E₀ I x).ret : .sort u) ∧
  (E₀.snoc (.inductive I))[(slotSpec E₀ I x).tele] ⊢[K] (slotSpec E₀ I x).body : (slotSpec E₀ I x).ret

variable {E₀ I}

/-- The body of a well-formed head substituted by arguments typed at its telescope is convertible to its
head term applied to any convertible arguments. -/
theorem head_rt (hQ : K.QuotRegular) {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {x : Slot ι ℓ}
    (hx : HeadOK E₀ I K x) {a d : Subst (ζ₀.snoc (.inductive ι)) ℓ (slotSpec E₀ I x).arity n}
    (had : SubstEqR (E₀.snoc (.inductive I)) K (slotSpec E₀ I x).tele Γ a d) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] (slotSpec E₀ I x).body.subst a ≡
      (slotSpec E₀ I x).term.wkClosed.apps d : (slotSpec E₀ I x).ret.subst a := by
  obtain ⟨htele, ⟨u, hret⟩, hbody⟩ := hx
  exact (lam_apps_betaR hQ _ htele hret hbody had.left).symm.trans
    (pi_apps_congrR hQ _ htele hret (lam_typedR _ htele hret hbody) had)

/-- A judgment comes back from the unfolding of either side. -/
def RT {n : Nat} (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  (E₀.snoc (.inductive I))[Γ] ⊢[K] unslot E₀ I e₁ ≡ e₂ : t ∧
  (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ unslot E₀ I e₂ : t

variable {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}

theorem RT.selfL (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t) (r : RT (E₀ := E₀) (I := I) (K := K) Γ e₁ e₂ t) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ unslot E₀ I e₁ : t :=
  h.trans r.1.symm

theorem RT.ofSides (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t)
    (h₁ : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ unslot E₀ I e₁ : t)
    (h₂ : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₂ ≡ unslot E₀ I e₂ : t) : RT (E₀ := E₀) (I := I) (K := K) Γ e₁ e₂ t :=
  ⟨h₁.symm.trans h, h.trans h₂⟩

theorem RT.ofCong (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t)
    (hu : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ unslot E₀ I e₁ : t)
    (hv : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ unslot E₀ I e₂ : t) : RT (E₀ := E₀) (I := I) (K := K) Γ e₁ e₂ t :=
  ⟨hu.symm.trans h, hv⟩

/-- **L2 (`slots_back`).** Along a derivation at a quotient-regular rule set allowing only formation rules
at the new head, whose permitted heads are well formed there, each side of a judgment comes back from the
unfolding of the other. -/
theorem slots_back (hQ : K.QuotRegular)
    (hHead : ∀ x : Slot ι ℓ, Permitted K I x → HeadOK E₀ I K x)
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t) : RT (E₀ := E₀) (I := I) (K := K) Γ e₁ e₂ t := by
  induction h with
  | var hv _ => exact ⟨.var hv, .var hv⟩
  | symm _ ih => exact ⟨ih.2.symm, ih.1.symm⟩
  | trans h₁ h₂ ih₁ ih₂ => exact ⟨ih₁.1.trans h₂, h₁.trans ih₂.2⟩
  | sortDF => exact ⟨.sortDF, .sortDF⟩
  | constDF ht hr _ => exact ⟨.constDF ht hr, .constDF ht hr⟩
  | defeqDF ht _ _ ihe => exact ⟨.defeqDF ht ihe.1, .defeqDF ht ihe.2⟩
  | proofIrrel hp h₁ h₂ _ ih₁ ih₂ => exact RT.ofSides (.proofIrrel hp h₁ h₂) ih₁.2 ih₂.2
  | beta ht ht' he' he htinst heinst iht iht' ihe' ihe _ iheinst =>
    have hlam : (E₀.snoc (.inductive I))[_] ⊢[K] .lam _ _ ≡ .lam (unslot E₀ I _) (unslot E₀ I _) : .forallE _ _ :=
      .lamDF iht.2 ht' (.snocConv iht.2 ht') ihe'.2 (.snocConv iht.2 ihe'.2)
    exact RT.ofSides (.beta ht ht' he' he htinst heinst)
      (.appDF ht ht' hlam ihe.2 (DefeqR.inst_congr ht' ihe.2 hQ)) iheinst.2
  | zeta ht hv hr hb iht ihv _ ihb =>
    have hv' : (E₀.snoc (.inductive I))[_] ⊢[K] unslot E₀ I _ : unslot E₀ I _ :=
      (TypeEqR.ofDefEq iht.2).conv ihv.2.right
    have hb' := ihb.2.right
    rw [unslot_inst] at hb'
    have hz := DefeqR.zeta iht.2.right hv' hr hb'
    have hback := ihb.2.symm
    rw [unslot_inst] at hback
    exact ⟨hz.trans hback, (DefeqR.zeta ht hv hr hb).trans ihb.2⟩
  | etaStruct hs hps hmaj hre hr _ ihmaj ihre =>
    exact RT.ofSides (.etaStruct hs hps hmaj hre hr) ihre.2 ihmaj.2
  | iota hal hps hms hmins hf hr' ht hl hra hr _ _ _ _ _ _ ihl ihra =>
    exact RT.ofSides (.iota hal hps hms hmins hf hr' ht hl hra hr) ihl.2 ihra.2
  | auxIota hal hps hms hmins hf hr' ht hl hra hr _ _ _ _ _ _ ihl ihra =>
    exact RT.ofSides (.auxIota hal hps hms hmins hf hr' ht hl hra hr) ihl.2 ihra.2
  | quotIota hα hr hβ hf hh ha hl hrhs hK _ _ _ _ _ _ ihl ihrhs =>
    exact RT.ofSides (.quotIota hα hr hβ hf hh ha hl hrhs hK) ihl.2 ihrhs.2
  | delta ht hv hr _ ihv =>
    exact RT.ofSides (.delta ht hv hr) (DefeqR.delta ht hv hr).left ihv.2
  | appDF ht ht' hf ha hr _ _ ihf iha _ =>
    exact RT.ofCong (.appDF ht ht' hf ha hr)
      (.appDF ht ht' (RT.selfL hf ihf) (RT.selfL ha iha) (DefeqR.inst_congr ht' (RT.selfL ha iha) hQ))
      (.appDF ht ht' ihf.2 iha.2 (DefeqR.inst_congr ht' iha.2 hQ))
  | lamDF ht ht' ht₂' he he₂ iht _ _ ihe _ =>
    have hu := RT.selfL ht iht
    exact RT.ofCong (.lamDF ht ht' ht₂' he he₂)
      (.lamDF hu ht' (.snocConv hu ht') (RT.selfL he ihe) (.snocConv hu (RT.selfL he ihe)))
      (.lamDF iht.2 ht' (.snocConv iht.2 ht') ihe.2 (.snocConv iht.2 ihe.2))
  | forallEDF ht h₁ h₂ iht ih₁ _ =>
    have hu := RT.selfL ht iht
    exact RT.ofCong (.forallEDF ht h₁ h₂)
      (.forallEDF hu (RT.selfL h₁ ih₁) (.snocConv hu (RT.selfL h₁ ih₁)))
      (.forallEDF iht.2 ih₁.2 (.snocConv iht.2 ih₁.2))
  | quotDF hα hr hK ihα ihr =>
    exact RT.ofCong (.quotDF hα hr hK) (.quotDF (RT.selfL hα ihα) (RT.selfL hr ihr) hK)
      (.quotDF ihα.2 ihr.2 hK)
  | quotMkDF hα hr ha hK ihα ihr iha =>
    exact RT.ofCong (.quotMkDF hα hr ha hK)
      (.quotMkDF (RT.selfL hα ihα) (RT.selfL hr ihr) (RT.selfL ha iha) hK)
      (.quotMkDF ihα.2 ihr.2 iha.2 hK)
  | quotLiftDF hα hr hβ hf hh ha hK ihα ihr ihβ ihf ihh iha =>
    exact RT.ofCong (.quotLiftDF hα hr hβ hf hh ha hK)
      (.quotLiftDF (RT.selfL hα ihα) (RT.selfL hr ihr) (RT.selfL hβ ihβ) (RT.selfL hf ihf) (RT.selfL hh ihh)
        (RT.selfL ha iha) hK)
      (.quotLiftDF ihα.2 ihr.2 ihβ.2 ihf.2 ihh.2 iha.2 hK)
  | quotIndDF hα hr hβ hf ha hres hK ihα ihr ihβ ihf iha ihres =>
    exact RT.ofCong (.quotIndDF hα hr hβ hf ha hres hK)
      (.quotIndDF (RT.selfL hα ihα) (RT.selfL hr ihr) (RT.selfL hβ ihβ) (RT.selfL hf ihf) (RT.selfL ha iha)
        (RT.selfL hres ihres) hK)
      (.quotIndDF ihα.2 ihr.2 ihβ.2 ihf.2 iha.2 ihres.2 hK)
  | eta ht ht' htw hew he iht _ _ ihew ihe =>
    have hu := RT.selfL ht iht
    have hew' := RT.selfL hew ihew
    rw [unslot_wk] at hew'
    have ⟨_, hπ⟩ := hew.regular hQ
    have ⟨_, _, _, hcod, _⟩ := DefeqR.forallE_ty_inv hπ
    have hvar := DefeqR.var (K := K) (v := Fin.last _) (by rw [Ctx.get_last]; exact htw)
    rw [Ctx.get_last] at hvar
    have hbody := DefeqR.appDF htw hcod hew' hvar (DefeqR.inst_congr hcod hvar hQ)
    rw [Expr.inst_wkFrom_last] at hbody
    have hlam := DefeqR.lamDF hu ht' (.snocConv hu ht') hbody (.snocConv hu hbody)
    exact RT.ofSides (.eta ht ht' htw hew he) (by simpa only [unslot, unslot_wk] using hlam) (RT.selfL he ihe)
  | @indDF n Γ ι' η s ls ps₁ ps₂ is₁ is₂ hps his hr ihps ihis =>
    cases η with
    | here =>
      have hx := hHead (.fam s ls) hr
      have had : ∀ (ps' : Fin ι.nparams → Expr _ ℓ n) (is' : Fin (ι.nindices s) → Expr _ ℓ n),
          (∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₁ p ≡ ps' p :
            ((E₀.snoc (.inductive I)).get .here).block.paramType ls ps₁ p) →
          (∀ i, (E₀.snoc (.inductive I))[Γ] ⊢[K] is₁ i ≡ is' i :
            ((E₀.snoc (.inductive I)).get .here).block.indexType ls s ps₁ is₁ i) →
          SubstEqR (E₀.snoc (.inductive I)) K (slotSpec E₀ I (.fam s ls)).tele Γ
            (Fin.append ps₁ is₁) (Fin.append ps' is') := fun ps' is' hp hi q => by
        erw [slotSpec_fam_get_subst]
        refine Fin.addCases (fun p => ?_) (fun i => ?_) q
        · simp only [Fin.append_left]; exact hp p
        · simp only [Fin.append_right]; exact hi i
      have h₁ := head_rt hQ hx (had _ _ (fun p => RT.selfL (hps p) (ihps p)) (fun i => RT.selfL (his i) (ihis i)))
      have h₂ := head_rt hQ hx (had _ _ (fun p => (ihps p).2) (fun i => (ihis i).2))
      erw [slotSpec_fam_body_subst, slotSpec_fam_ret_subst] at h₁ h₂
      exact ⟨h₁.symm.trans (.indDF hps his hr), h₂⟩
    | there η₀ =>
      exact RT.ofCong (.indDF hps his hr)
        (.indDF (fun p => RT.selfL (hps p) (ihps p)) (fun i => RT.selfL (his i) (ihis i)) hr)
        (.indDF (fun p => (ihps p).2) (fun i => (ihis i).2) hr)
  | @ctorDF n Γ ι' η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hps hf hrf hft hrt ht hr ihps ihf ihrf ihft ihrt
      iht =>
    cases η with
    | here =>
      have hx := hHead (.ctor s c ls) hr
      have had : ∀ (ps' : Fin ι.nparams → Expr _ ℓ n) (fds' : Fin (ι.ctors s c).nfields → Expr _ ℓ n)
          (recFds' : Fin (ι.ctors s c).nrecFields → Expr _ ℓ n),
          (∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₁ p ≡ ps' p :
            ((E₀.snoc (.inductive I)).get .here).block.paramType ls ps₁ p) →
          (∀ f, (E₀.snoc (.inductive I))[Γ] ⊢[K] fds₁ f ≡ fds' f :
            ((((E₀.snoc (.inductive I)).get .here).block.ctors s c).ordinary f).type{ls}.subst
              (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
          (∀ f, (E₀.snoc (.inductive I))[Γ] ⊢[K] recFds₁ f ≡ recFds' f :
            ((((E₀.snoc (.inductive I)).get .here).block.ctors s c).recursive f).instantiatedType
              ((E₀.snoc (.inductive I)).get .here).block .here ls ps₁ (Fin.append ps₁ fds₁)) →
          SubstEqR (E₀.snoc (.inductive I)) K (slotSpec E₀ I (.ctor s c ls)).tele Γ
            (Fin.append ps₁ (Fin.append fds₁ recFds₁)) (Fin.append ps' (Fin.append fds' recFds')) :=
        fun ps' fds' recFds' hp hf' hr' q => by
        erw [slotSpec_ctor_get_subst]
        refine Fin.addCases (m := ι.nparams) (fun p => ?_) (fun j => ?_) q
        · simp only [Fin.append_left]; exact hp p
        · simp only [Fin.append_right]
          refine Fin.addCases (fun f => ?_) (fun r => ?_) j
          · simp only [Fin.append_left]; exact hf' f
          · simp only [Fin.append_right]; exact hr' r
      have h₁ := head_rt hQ hx (had _ _ _ (fun p => RT.selfL (hps p) (ihps p)) (fun f => RT.selfL (hf f) (ihf f))
        (fun f => RT.selfL (hrf f) (ihrf f)))
      have h₂ := head_rt hQ hx (had _ _ _ (fun p => (ihps p).2) (fun f => (ihf f).2) (fun f => (ihrf f).2))
      erw [slotSpec_ctor_body_subst, slotSpec_ctor_ret_subst] at h₁ h₂
      exact ⟨h₁.symm.trans (.ctorDF hps hf hrf hft hrt ht hr), h₂⟩
    | there η₀ =>
      have hft₁ := fun f => by
        have h := RT.selfL (hft f) (ihft f)
        rw [unslot_ordinaryFieldExpr] at h
        exact h
      have hft₂ := fun f => by
        have h := (ihft f).2
        rw [unslot_ordinaryFieldExpr] at h
        exact h
      have hrt₁ := fun f => by
        have h := RT.selfL (hrt f) (ihrt f)
        rw [unslot_recursiveFieldExpr] at h
        exact h
      have hrt₂ := fun f => by
        have h := (ihrt f).2
        rw [unslot_recursiveFieldExpr] at h
        exact h
      have ht₁ := RT.selfL ht iht
      have ht₂ := iht.2
      simp only [unslot, unslot_targetIndex] at ht₁ ht₂
      exact RT.ofCong (.ctorDF hps hf hrf hft hrt ht hr)
        (.ctorDF (fun p => RT.selfL (hps p) (ihps p)) (fun f => RT.selfL (hf f) (ihf f))
          (fun f => RT.selfL (hrf f) (ihrf f)) hft₁ hrt₁ ht₁ hr)
        (.ctorDF (fun p => (ihps p).2) (fun f => (ihf f).2) (fun f => (ihrf f).2) hft₂ hrt₂ ht₂ hr)
  | @recrDF n Γ ι' η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres hr
      ihps ihms ihmins ihis ihmaj ihres =>
    cases η with
    | here =>
      have hx := hHead (.recr s ls l) ⟨hr, (Inductive.recAllowed_map I (.step .refl) ls l).mp hal⟩
      have had : ∀ (ps' : Fin ι.nparams → Expr _ ℓ n) (ms' : ι.SortIdx → Expr _ ℓ n)
          (mins' : (u : ι.SortIdx) → Fin (ι.allNctors u) → Expr _ ℓ n) (is' : Fin (ι.allNindices s) → Expr _ ℓ n)
          (maj' : Expr _ ℓ n),
          (∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₁ p ≡ ps' p :
            ((E₀.snoc (.inductive I)).get .here).block.paramType ls ps₁ p) →
          (∀ u, (E₀.snoc (.inductive I))[Γ] ⊢[K] ms₁ u ≡ ms' u :
            (E₀.snoc (.inductive I)).allMotiveType .here ls ps₁ l u) →
          (∀ u c, (E₀.snoc (.inductive I))[Γ] ⊢[K] mins₁ u c ≡ mins' u c :
            (E₀.snoc (.inductive I)).allCaseFnType .here ls ps₁ ms₁ u c) →
          (∀ i, (E₀.snoc (.inductive I))[Γ] ⊢[K] is₁ i ≡ is' i :
            (E₀.snoc (.inductive I)).allIndexType .here ls s ps₁ is₁ i) →
          (E₀.snoc (.inductive I))[Γ] ⊢[K] maj₁ ≡ maj' :
            ((E₀.snoc (.inductive I)).get .here).block.sortType .here s ls ps₁ is₁ →
          SubstEqR (E₀.snoc (.inductive I)) K (slotSpec E₀ I (.recr s ls l)).tele Γ
            (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁) (Inductive.recrSubst ps' ms' mins' is' maj') :=
        fun ps' ms' mins' is' maj' hp hm hmin hi hmj q => by
        obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective q
        change (E₀.snoc (.inductive I))[Γ] ⊢[K] _ ≡ _ :
          (Ctx.get b.resolve ((E₀.snoc (.inductive I)).allRecrTele .here s ls l)).subst
            (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁)
        rw [Env.allRecrTele_get_subst]
        cases b with
        | param p => rw [Inductive.recrSubst_param, Inductive.recrSubst_param]; exact hp p
        | motive u => rw [Inductive.recrSubst_motive, Inductive.recrSubst_motive]; exact hm u
        | case u c => rw [Inductive.recrSubst_case, Inductive.recrSubst_case]; exact hmin u c
        | index i => rw [Inductive.recrSubst_index, Inductive.recrSubst_index]; exact hi i
        | major => rw [Inductive.recrSubst_major, Inductive.recrSubst_major]; exact hmj
      have hret : ∀ σ : Subst _ ℓ (slotSpec E₀ I (.recr s ls l)).arity n, σ = Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁ →
          Expr.subst σ (slotSpec E₀ I (.recr s ls l)).ret = Inductive.motiveResult (ms₁ s) is₁ maj₁ := by
        rintro _ rfl
        exact IndSig.recrBody_subst ps₁ ms₁ mins₁ is₁ maj₁
      have h₁ := head_rt hQ hx (had _ _ _ _ _ (fun p => RT.selfL (hps p) (ihps p)) (fun u => RT.selfL (hms u) (ihms u))
        (fun u c => RT.selfL (hmins u c) (ihmins u c)) (fun i => RT.selfL (his i) (ihis i)) (RT.selfL hmaj ihmaj))
      have h₂ := head_rt hQ hx (had _ _ _ _ _ (fun p => (ihps p).2) (fun u => (ihms u).2) (fun u c => (ihmins u c).2)
        (fun i => (ihis i).2) ihmaj.2)
      rw [slotSpec_recr_body_subst, hret _ rfl] at h₁ h₂
      exact ⟨h₁.symm.trans (.recrDF hal hps hms hmins his hmaj hres hr), h₂⟩
    | there η₀ =>
      have hres₁ := RT.selfL hres ihres
      have hres₂ := ihres.2
      rw [unslot_motiveResult] at hres₁ hres₂
      exact RT.ofCong (.recrDF hal hps hms hmins his hmaj hres hr)
        (.recrDF hal (fun p => RT.selfL (hps p) (ihps p)) (fun u => RT.selfL (hms u) (ihms u))
          (fun u c => RT.selfL (hmins u c) (ihmins u c)) (fun i => RT.selfL (his i) (ihis i)) (RT.selfL hmaj ihmaj)
          hres₁ hr)
        (.recrDF hal (fun p => (ihps p).2) (fun u => (ihms u).2) (fun u c => (ihmins u c).2) (fun i => (ihis i).2)
          ihmaj.2 hres₂ hr)

end RoundTrip

section HeadsAtStage

variable {K : HeadRuleSet (ζ₀.snoc (.inductive ι))} {E₀ I}

/-- The new block is installed at any quotient-regular rule set containing the family-only rules. -/
theorem inductiveWF_here (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) (hK : HeadRuleSet.noRec.Le K)
    (hQ : K.QuotRegular) : InductiveWF (E₀.snoc (.inductive I)) .here K :=
  ⟨_, E₀, I, .refl, rfl, hE₀, hI, fun η k h => hK η k h, hQ⟩

/-- Every permitted role's head specification is well formed at a quotient-regular rule set containing
the family-only rules and allowing constructors wherever it allows the recursor. -/
theorem headOK_of_permitted (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) (hK : HeadRuleSet.noRec.Le K)
    (hQ : K.QuotRegular) (hRC : K.allow .here .recrDF → K.allow .here .ctorDF) :
    ∀ x : Slot ι ℓ, Permitted K I x → HeadOK E₀ I K x
  | .fam s ls, _ => by
    obtain ⟨htele, hbody⟩ := indHeadSpec_wfR (s := s) (ls := ls) (inductiveWF_here hE₀ hI hK hQ)
    exact ⟨htele, DefeqR.regular hbody hQ, hbody⟩
  | .ctor s c ls, hc => by
    obtain ⟨htele, hbody⟩ := canonCtorHeadSpec_wfR (s := s) (c := c) (ls := ls) (inductiveWF_here hE₀ hI hK hQ) hc
    exact ⟨htele, DefeqR.regular hbody hQ, hbody⟩
  | .recr s ls l, hr => by
    obtain ⟨htele, hbody⟩ := recrHeadSpec_wfR (s := s) (ls := ls) (l := l) (inductiveWF_here hE₀ hI hK hQ)
      (hRC hr.1) hr.1 ((Inductive.recAllowed_map I (.step .refl) ls l).2 hr.2)
    exact ⟨htele, DefeqR.regular hbody hQ, hbody⟩

end HeadsAtStage

end Leap.SessionTheory
