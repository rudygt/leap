/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Context
public import Metalean.Typing.Env.Defs
import Metalean.Typing.InstLevel
import Metalean.Typing.Map
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Syntax.Substitution
import Metalean.Syntax.Inductive.Recursor.Substitution

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {K : HeadRuleSet ζ} {ℓ n m : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
  {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
  {nfields arity : Nat} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {sAll target : ι.SortIdx}
  {csig : CtorSig ι.nsorts ι.nnested} {ctor : Ctor ζ ι s csig}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
  {ms ms₁ ms₂ : ι.SortIdx → Expr ζ ℓ n}
  {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
  {is is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
  {isAll isAll₁ isAll₂ : Fin (ι.allNindices sAll) → Expr ζ ℓ n}
  {σ : Subst ζ ℓ (ι.nparams + nfields) n} {r : Expr ζ ℓ n}

/-! ### Generic Telescope & Context Helpers -/

private theorem ctx_map_comp {a b : Nat} (pre₁ : ζ₁ ⟶ ζ₂) (pre₂ : ζ₂ ⟶ ζ) (Δ : Ctx ζ₁ ℓ a b) :
    (Δ.map pre₁).map pre₂ = Δ.map (pre₁.trans pre₂) :=
  ((Ctx.functor ℓ a b).map_comp_apply pre₁ pre₂ Δ).symm

private theorem defeq_wkN₂ {K : HeadRuleSet ζ} {a b : Nat} {Δ : Ctx ζ ℓ n (n + a + b)} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢[K] e₁ ≡ e₂ : t) :
    E[Γ ++ Δ] ⊢[K] (e₁.wkN a).wkN b ≡ (e₂.wkN a).wkN b : (t.wkN a).wkN b := by
  have hsp : (Tele.split (Nat.le_add_right n a) b Δ).1 ++ (Tele.split (Nat.le_add_right n a) b Δ).2 = Δ :=
    Tele.append_split (Nat.le_add_right n a) Δ
  rw [← hsp, ← Tele.append_assoc]
  exact (h.wkN (Δ := (Tele.split (Nat.le_add_right n a) b Δ).1)).wkN
    (Δ := (Tele.split (Nat.le_add_right n a) b Δ).2)

private theorem append_append_right {a b c : Nat} {α : Type _}
    (f : Fin a → α) (g : Fin b → α) (h : Fin c → α) (j : Fin (b + c)) :
    Fin.append (Fin.append f g) h ⟨a + j.val, by omega⟩ = Fin.append g h j := by
  cases j using Fin.addCases with
  | left j =>
    have heq : (⟨a + (j.castAdd c).val, by omega⟩ : Fin (a + b + c)) =
        (Fin.natAdd a j).castAdd c := by ext; simp
    rw [heq, Fin.append_left, Fin.append_right, Fin.append_left]
  | right j =>
    have heq : (⟨a + (j.natAdd b).val, by omega⟩ : Fin (a + b + c)) =
        Fin.natAdd (a + b) j := by ext; simp; omega
    rw [heq, Fin.append_right, Fin.append_right]

private theorem auxParams_wkN (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (a : Fin ι.nnested)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (k : Nat)
    (q : Fin (I.auxSorts a).containerSig.nparams) :
    (I.auxParams η a ls ps q).wkN k = I.auxParams η a ls (fun p => (ps p).wkN k) q := by
  rw [Expr.wkN_eq_subst, Inductive.auxParams_subst]
  congr 1; funext p; exact (Expr.wkN_eq_subst (ps p) k).symm

theorem TeleWFR.mono {K : HeadRuleSet ζ} {P Q : Level ℓ → Prop}
    (hPQ : ∀ {u}, P u → Q u) (hΔ : TeleWFR E K P Γ Δ) :
    TeleWFR E K Q Γ Δ := by
  induction hΔ with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, hu, ht⟩ := ht
    exact .snoc ih ⟨u, hPQ hu, ht⟩

theorem TeleWF.mono {P Q : Level ℓ → Prop} (hPQ : ∀ {u}, P u → Q u) (hΔ : TeleWF E P Γ Δ) :
    TeleWF E Q Γ Δ :=
  TeleWFR.mono hPQ hΔ

theorem TeleWFR.instLevel {K : HeadRuleSet ζ} {P : Level ℓ → Prop}
    {ℓ' : Nat} {Q : Level ℓ' → Prop} (ls : Param ℓ → Level ℓ')
    (hPQ : ∀ {u}, P u → Q u{ls}) (hΔ : TeleWFR E K P Γ Δ) :
    TeleWFR E K Q Γ{ls} Δ{ls} := by
  induction hΔ with
  | nil => exact .nil
  | @snoc b Δ t _ ht ih =>
    have ⟨u, hu, ht⟩ := ht
    refine .snoc ih ⟨u{ls}, hPQ hu, ?_⟩
    have ht := ht.instLevel ls
    rwa [Ctx.instL_append] at ht

theorem TeleWF.instLevel {P : Level ℓ → Prop}
    {ℓ' : Nat} {Q : Level ℓ' → Prop} (ls : Param ℓ → Level ℓ')
    (hPQ : ∀ {u}, P u → Q u{ls}) (hΔ : TeleWF E P Γ Δ) :
    TeleWF E Q Γ{ls} Δ{ls} :=
  TeleWFR.instLevel ls hPQ hΔ

theorem TeleWFR.castEnd {K : HeadRuleSet ζ} {a b₁ b₂ : Nat} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b₁}
    {P : Level ℓ → Prop} (h : b₁ = b₂) (hΔ : TeleWFR E K P Γ Δ) :
    TeleWFR E K P Γ (Δ.castEnd h) := by
  subst h; exact hΔ

theorem TeleWFR.get_instL_subst_congr {K : HeadRuleSet ζ} (hQ : K.QuotRegular) {ℓ' : Nat} {P : Level ℓ' → Prop}
    {Θ : Ctx ζ ℓ' 0 m} {σ₁ σ₂ : Subst ζ ℓ m n} (hΘ : TeleWFR E K P .nil Θ) (ls : Param ℓ' → Level ℓ)
    (v : Var m) :
    E[Γ] ⊢[K] σ₁ ≡ σ₂ ⊣ Θ{ls} →
    ∃ u : Level ℓ,
    E[Γ] ⊢[K] (Θ.get v){ls}.subst σ₁ ≡
      (Θ.get v){ls}.subst σ₂ : .sort u := by
  intro hσ
  have hΘctx : E[Θ] ⊢[K] ok := by
    simpa using hΘ.appendCtxWF .nil
  have ⟨u, hu⟩ := hΘctx.get v
  have hΘ' : TeleWFR E K (fun _ : Level ℓ => True) .nil Θ{ls} :=
    hΘ.instLevel (Q := fun _ => True) ls fun _ => trivial
  have h := hu.instLevel ls
  exact ⟨_, hΘ'.substitution_congr hQ hσ (by simpa using h)⟩

theorem TeleWFR.pi_instL_substN_congr {K : HeadRuleSet ζ} (hQ : K.QuotRegular) {ℓ' a k : Nat} {P : Level ℓ' → Prop}
    {Γ₀ : Ctx ζ ℓ' 0 a} {Θ : Ctx ζ ℓ' a (a + k)}
    {σ₁ σ₂ : Subst ζ ℓ a n} {e₁ e₂ : Expr ζ ℓ (n + k)} {l : Level ℓ}
    (hΓ₀ : TeleWFR E K P .nil Γ₀) (hΘ : TeleWFR E K P Γ₀ Θ) (ls : Param ℓ' → Level ℓ) :
    E[Γ] ⊢[K] σ₁ ≡ σ₂ ⊣ Γ₀{ls} →
    E[Γ ++ Ctx.substN σ₁ k Θ{ls}] ⊢[K] e₁ ≡ e₂ : .sort l →
    ∃ u : Level ℓ,
    E[Γ] ⊢[K] Ctx.pi e₁ (Ctx.substN σ₁ k Θ{ls}) ≡
      Ctx.pi e₂ (Ctx.substN σ₂ k Θ{ls}) : .sort u := by
  intro hσ he
  induction Θ using Tele.addInduction generalizing l with
  | nil =>
    exact ⟨l, by simpa using he⟩
  | snoc k Θ t ih =>
    have .snoc hΘ ⟨u, _, ht⟩ := hΘ
    have hΘ : TeleWFR E K P Γ₀ Θ := hΘ
    have hclosed : TeleWFR E K P .nil (Γ₀ ++ Θ) :=
      hΓ₀.append (by simpa using hΘ)
    have hclosed' : TeleWFR E K (fun _ : Level ℓ => True) .nil (Γ₀ ++ Θ){ls} :=
      hclosed.instLevel (Q := fun _ => True) ls fun _ => trivial
    have hlevel := ht.instLevel ls
    have hlift : E[Γ ++ Ctx.substN σ₁ k Θ{ls}] ⊢[K] σ₁.liftN k ≡ σ₂.liftN k ⊣
        (Γ₀ ++ Θ){ls} := by
      rw [Ctx.instL_append]
      exact SubstEqR.liftN (hΘ.instLevel (Q := fun _ => True) ls fun _ => trivial) hσ
    have htype := hclosed'.substitution_congr hQ hlift
      (by simpa using hlevel)
    have hbody : E[(Γ ++ Ctx.substN σ₁ k Θ{ls}).snoc
        (t{ls}.subst (σ₁.liftN k))] ⊢[K] e₁ ≡ e₂ : .sort l := by
      simpa [Ctx.substN] using he
    exact ih hΘ (.forallEDF htype hbody (htype.snocConv hbody))

theorem TeleWF.castEnd {a b₁ b₂ : Nat} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b₁}
    {P : Level ℓ → Prop} (h : b₁ = b₂) (hΔ : TeleWF E P Γ Δ) :
    TeleWF E P Γ (Δ.castEnd h) :=
  TeleWFR.castEnd h hΔ

theorem TeleWF.get_instL_subst_congr {ℓ' : Nat} {P : Level ℓ' → Prop}
    {Θ : Ctx ζ ℓ' 0 m} {σ₁ σ₂ : Subst ζ ℓ m n} (hΘ : TeleWF E P .nil Θ) (ls : Param ℓ' → Level ℓ)
    (v : Var m) :
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Θ{ls} →
    ∃ u : Level ℓ,
    E[Γ] ⊢ (Θ.get v){ls}.subst σ₁ ≡
      (Θ.get v){ls}.subst σ₂ : .sort u :=
  TeleWFR.get_instL_subst_congr HeadRuleSet.all_quotRegular hΘ ls v

theorem TeleWF.pi_instL_substN_congr {ℓ' a k : Nat} {P : Level ℓ' → Prop}
    {Γ₀ : Ctx ζ ℓ' 0 a} {Θ : Ctx ζ ℓ' a (a + k)}
    {σ₁ σ₂ : Subst ζ ℓ a n} {e₁ e₂ : Expr ζ ℓ (n + k)} {l : Level ℓ}
    (hΓ₀ : TeleWF E P .nil Γ₀) (hΘ : TeleWF E P Γ₀ Θ) (ls : Param ℓ' → Level ℓ) :
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀{ls} →
    E[Γ ++ Ctx.substN σ₁ k Θ{ls}] ⊢ e₁ ≡ e₂ : .sort l →
    ∃ u : Level ℓ,
    E[Γ] ⊢ Ctx.pi e₁ (Ctx.substN σ₁ k Θ{ls}) ≡
      Ctx.pi e₂ (Ctx.substN σ₂ k Θ{ls}) : .sort u :=
  TeleWFR.pi_instL_substN_congr HeadRuleSet.all_quotRegular hΓ₀ hΘ ls

/-! ### Basic Inductive & Field Helpers -/

theorem Inductive.paramSubstEq {K : HeadRuleSet ζ} :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    E[Γ] ⊢[K] ps₁ ≡ ps₂ ⊣ I.params{ls} := by
  intro hps v
  rw [← Ctx.get_instL, I.paramType_eq_get_subst ls ps₁ v]
  exact hps v

theorem Inductive.IdxWF.instLevel {ℓ' : Nat} (h : I.IdxWF E Γ s ls ps is)
    (ls' : Param ℓ → Level ℓ') :
    I.IdxWF E Γ{ls'} s ls{ls'} ps{ls'} is{ls'} := by
  intro i
  simpa using (h i).instLevel ls'

theorem Inductive.IdxWF.map (pre : E.as ⟶ E₂.as) (h : I.IdxWF E Γ s ls ps is) :
    (I.map pre.sigs).IdxWF E₂ (Γ.map pre.sigs) s ls
      (fun p => (ps p).map pre.sigs) fun i => (is i).map pre.sigs := by
  intro i
  simpa using (h i).map pre

/-- Index typings mapped along a prefix land at any rule set the full rule set maps to. -/
theorem Inductive.IdxWF.mapR {K₂ : HeadRuleSet ζ₂} (pre : E.as ⟶ E₂.as) (h : I.IdxWF E Γ s ls ps is)
    (hK : HeadRuleSet.MapsTo pre.sigs .all K₂) (i : Fin (ι.nindices s)) :
    E₂[Γ.map pre.sigs] ⊢[K₂] (is i).map pre.sigs :
      (I.map pre.sigs).indexType ls s (fun p => (ps p).map pre.sigs) (fun i => (is i).map pre.sigs) i := by
  simpa using DefeqR.map pre hK (h i)

theorem FieldWF.type {Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)} {fd : Field ζ ι nfields} :
    FieldWF E Γ fd →
    E[Γ] ⊢ fd.type typ
  | ⟨htype⟩ => ⟨_, htype⟩

theorem FieldWF.map {Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)} {fd : Field ζ ι nfields}
    (pre : E.as ⟶ E₂.as) :
    FieldWF E Γ fd →
    FieldWF E₂ (Γ.map pre.sigs) (fd.map pre.sigs) := by
  intro ⟨htype⟩
  exact ⟨by simpa [Field.map] using htype.map pre⟩

/-- A field type mapped along a prefix is a type at any rule set the full rule set maps to. -/
theorem FieldWF.mapR {Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)} {fd : Field ζ ι nfields}
    {K₂ : HeadRuleSet ζ₂} (pre : E.as ⟶ E₂.as) (h : FieldWF E Γ fd) (hK : HeadRuleSet.MapsTo pre.sigs .all K₂) :
    E₂[Γ.map pre.sigs] ⊢[K₂] (fd.map pre.sigs).type : .sort (fd.map pre.sigs).level := by
  simpa [Field.map] using DefeqR.map pre hK h.typeExact

theorem Ctor.wfOrdinaryTeleAuxR (count : Nat) (hcount : count ≤ csig.nfields)
    (h : ∀ f : Fin count,
      E[I.params ++ ctor.ordinaryTeleAux f.val (by omega)] ⊢[K] (ctor.ordinary (f.castLE hcount)).type :
        .sort (ctor.ordinary (f.castLE hcount)).level) :
    TeleWFR E K (fun _ => True) I.params (ctor.ordinaryTeleAux count hcount) := by
  induction count with
  | zero => exact .nil
  | succ count ih =>
    exact .snoc (ih (by omega) fun f => h f.castSucc) ⟨_, trivial, h ⟨count, by omega⟩⟩

theorem Ctor.wfOrdinaryTeleAux (count : Nat) (hcount : count ≤ csig.nfields)
    (h : ∀ f : Fin count,
      FieldWF E (I.params ++ ctor.ordinaryTeleAux f.val (by omega))
        (ctor.ordinary (f.castLE hcount))) :
    TeleWF E (fun _ => True) I.params (ctor.ordinaryTeleAux count hcount) :=
  Ctor.wfOrdinaryTeleAuxR count hcount fun f => (h f).typeExact

theorem CtorWF.ordinaryTeleAux (h : CtorWF E I ctor) (count : Nat) (hcount : count ≤ csig.nfields) :
    TeleWF E (fun _ => True) I.params (ctor.ordinaryTeleAux count hcount) :=
  Ctor.wfOrdinaryTeleAux count hcount fun f => h.ordinary (f.castLE hcount)

/-! ### Unpacking Installed `InductiveWF E η` Witnesses -/

namespace InductiveWF

theorem quotRegular (hB : InductiveWF E η K) : K.QuotRegular := by
  rcases hB with ⟨_, _, _, _, _, _, _, _, hQ⟩
  exact hQ

theorem older_mapsTo {ζ₀ : Sigs} {E₀ : Env ζ₀} {I₀ : Inductive ζ₀ ι} {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E.as}
    (hK₀ : HeadRuleSet.MapsTo pre₀.sigs .noRec K) :
    HeadRuleSet.MapsTo ((Env.Prefix.step .refl).trans pre₀).sigs .all K := by
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      ((Env.Prefix.step .refl).trans pre₀).sigs :=
    (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E.as) (.step .refl) pre₀).symm
  rw [← hcomp]
  intro sig η' k hk
  exact HeadRuleSet.MapsTo.comp (p₁ := Sigs.Prefix.step (sig := .inductive ι) .refl) (K₁ := .all)
    (K₂ := .noRec) (fun _ _ _ => by simp [HeadRuleSet.noRec, Head.map]) hK₀ η' k hk

theorem indDF_allow (hB : InductiveWF E η K) : K.allow η .indDF := by
  rcases hB with ⟨_, _, _, pre₀, rfl, _, _, hK₀, _⟩
  exact hK₀ Head.here .indDF rfl

theorem params (hB : InductiveWF E η K) :
    TeleWFR E K (fun _ => True) .nil (E.get η).block.params := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  rw [Env.get_block_eq_map pre₀]
  simpa [Inductive.map] using TeleWFR.map ((Env.Prefix.step .refl).trans pre₀) (older_mapsTo hK₀) hI₀.params

theorem indices (hB : InductiveWF E η K) (s : Fin ι.nsorts) :
    TeleWFR E K (fun _ => True) (E.get η).block.params ((E.get η).block.indices s) := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  rw [Env.get_block_eq_map pre₀]
  simpa [Inductive.map] using TeleWFR.map ((Env.Prefix.step .refl).trans pre₀) (older_mapsTo hK₀) (hI₀.indices s)

theorem ordinary (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nfields) :
    E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTeleAux f.val (by omega)] ⊢[K]
      (((E.get η).block.ctors s c).ordinary f).type : .sort (((E.get η).block.ctors s c).ordinary f).level := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  rw [Env.get_block_eq_map pre₀]
  simpa [Inductive.map, Ctor.map] using
    ((hI₀.ctors s c).ordinary f).mapR ((Env.Prefix.step .refl).trans pre₀) (older_mapsTo hK₀)

theorem targetIndices (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∀ i, E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele] ⊢[K]
      ((E.get η).block.ctors s c).targetIndices i :
        (E.get η).block.indexType Level.param s (fun p => .var ⟨p.val, by omega⟩)
          ((E.get η).block.ctors s c).targetIndices i := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  rw [Env.get_block_eq_map pre₀]
  intro i
  simpa [Inductive.map, Ctor.map] using
    (hI₀.ctors s c).targetIndices.mapR ((Env.Prefix.step .refl).trans pre₀) (older_mapsTo hK₀) i

theorem recField_tele (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    TeleWFR E K (fun _ => True)
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele)
      (((E.get η).block.ctors s c).recursive f).tele := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  rw [Env.get_block_eq_map pre₀]
  simpa [Inductive.map, Ctor.map, RecField.map] using
    TeleWFR.map ((Env.Prefix.step .refl).trans pre₀) (older_mapsTo hK₀) ((hI₀.ctors s c).recursive f).tele

theorem recField_indices (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields)
    (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
    let I := (E.get η).block
    let C := I.ctors s c
    let fd := C.recursive f
    E[I.params ++ C.ordinaryTele ++ fd.tele] ⊢[K]
      (fd.indices i).instSelf η :
      E.allIndexType η Level.param ((ι.ctors s c).recursiveTarget f)
        (fun p => .var ⟨p.val, by omega⟩) (fun j => (fd.indices j).instSelf η) i := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  have hraw := DefeqR.map pre₀ hK₀ (((hI₀.ctors s c).recursive f).indices i)
  rw [Env.allIndexType_map] at hraw
  have hblk := Env.get_block_eq_map pre₀
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      ((Env.Prefix.step .refl).trans pre₀).sigs := by
    exact (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E.as)
      (.step .refl) pre₀).symm
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      let C := I.ctors s c
      let fd := C.recursive f
      E[I.params ++ C.ordinaryTele ++ fd.tele] ⊢[K]
        (fd.indices i).instSelf (Head.here.map pre₀.sigs) :
        E.allIndexType (Head.here.map pre₀.sigs) Level.param ((ι.ctors s c).recursiveTarget f)
          (fun p => .var ⟨p.val, by omega⟩)
          (fun j => (fd.indices j).instSelf (Head.here.map pre₀.sigs)) i from
    this _ hblk
  rintro _ rfl
  have hctx : (((I₀.params ++ (I₀.ctors s c).ordinaryTele) ++
      ((I₀.ctors s c).recursive f).tele).map (.step .refl)).map pre₀.sigs =
      (I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).params ++
        ((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).ctors s c).ordinaryTele ++
        (((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).ctors s c).recursive f).tele := by
    rw [ctx_map_comp, hcomp]
    simp [Inductive.map, Ctor.map, RecField.map]
  have hidx : ∀ j, ((((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).ctors s c).recursive f).indices j).instSelf
      (Head.here.map pre₀.sigs) = (((I₀.ctors s c).recursive f).indices j).map pre₀.sigs := by
    intro j
    dsimp [Inductive.map, Ctor.map, RecField.map]
    rw [← hcomp]
    exact Expr.instSelf_prefix_liftSelf pre₀.sigs _
  dsimp only
  rw [← hctx]
  simp only [hidx]
  simpa using hraw

theorem auxInductiveWF (hB : InductiveWF E η K) (a : Fin ι.nnested) :
    InductiveWF E ((E.get η).block.auxSorts a).head K := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, hE₀, _, hK₀, hQ₀⟩
  have hblk := Env.get_block_eq_map pre₀
  have haux := (hE₀.inductiveWF (I₀.auxSorts a).head).map ((Env.Prefix.step .refl).trans pre₀)
    (older_mapsTo hK₀) hQ₀
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      InductiveWF E (I.auxSorts a).head K from
    this _ hblk
  rintro _ rfl
  exact haux

/-- Auxiliary heads are older than the block, so every head rule is permitted at them. -/
theorem aux_allow (hB : InductiveWF E η K) (a : Fin ι.nnested) (k : HeadRuleKind) :
    K.allow ((E.get η).block.auxSorts a).head k := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, _, hK₀, _⟩
  have hblk := Env.get_block_eq_map pre₀
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      ((Env.Prefix.step .refl).trans pre₀).sigs :=
    (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E.as)
      (.step .refl) pre₀).symm
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      K.allow (I.auxSorts a).head k from
    this _ hblk
  rintro _ rfl
  have hhead : (Head.there (I₀.auxSorts a).head).map pre₀.sigs =
      ((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).head := by
    dsimp [Inductive.map, AuxSort.map]
    rw [← hcomp]
    exact (ConcreteCategory.congr_hom ((Head.functor _).map_comp
      (Sigs.Prefix.step (sig := .inductive ι) .refl) pre₀.sigs) (I₀.auxSorts a).head).symm
  rw [← hhead]
  exact hK₀ _ k trivial

theorem auxRelevance (hB : InductiveWF E η K) (a : Fin ι.nnested) (hne : 0 < ι.auxNctors a) :
    let I := (E.get η).block
    let aux := I.auxSorts a
    I.level ≤ I.level.imax ((E.get aux.head).block.level{aux.levels}) := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  have hrel := (hI₀.auxSorts a).relevance hne
  have hblk := Env.get_block_eq_map pre₀
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      let aux := I.auxSorts a
      I.level ≤ I.level.imax ((E.get aux.head).block.level{aux.levels}) from
    this _ hblk
  rintro _ rfl
  dsimp [Inductive.map, AuxSort.map]
  rw [Env.get_map ((Env.Prefix.step .refl).trans pre₀), Entry.block_map]
  exact hrel

theorem auxParams_raw (hB : InductiveWF E η K) (a : Fin ι.nnested)
    (q : Fin ((E.get η).block.auxSorts a).containerSig.nparams) :
    let I := (E.get η).block
    let aux := I.auxSorts a
    E[I.params] ⊢[K] (aux.params q).instSelf η :
      (E.get aux.head).block.paramType aux.levels (fun r => (aux.params r).instSelf η) q := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  have hblk := Env.get_block_eq_map pre₀
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      ((Env.Prefix.step .refl).trans pre₀).sigs :=
    (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E.as)
      (.step .refl) pre₀).symm
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      ∀ q : Fin (I.auxSorts a).containerSig.nparams,
        let aux := I.auxSorts a
        E[I.params] ⊢[K] (aux.params q).instSelf (Head.here.map pre₀.sigs) :
          (E.get aux.head).block.paramType aux.levels
            (fun r => (aux.params r).instSelf (Head.here.map pre₀.sigs)) q from
    this _ hblk q
  rintro _ rfl q
  have hraw := DefeqR.map pre₀ hK₀ ((hI₀.auxSorts a).params q)
  have hpar : (I₀.params.map (.step .refl)).map pre₀.sigs =
      (I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).params := by
    rw [ctx_map_comp, hcomp]; rfl
  have hp : ∀ r, (((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).params r).instSelf
      (Head.here.map pre₀.sigs) = ((I₀.auxSorts a).params r).map pre₀.sigs := by
    intro r
    dsimp [Inductive.map, AuxSort.map]
    rw [← hcomp]
    exact Expr.instSelf_prefix_liftSelf pre₀.sigs _
  have hhead : (Head.there (I₀.auxSorts a).head).map pre₀.sigs =
      ((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).head := by
    dsimp [Inductive.map, AuxSort.map]
    rw [← hcomp]
    exact (ConcreteCategory.congr_hom ((Head.functor _).map_comp
      (Sigs.Prefix.step (sig := .inductive ι) .refl) pre₀.sigs) (I₀.auxSorts a).head).symm
  dsimp only
  rw [← hpar]
  simp only [hp]
  rw [← hhead]
  dsimp only [Inductive.map, AuxSort.map]
  rw [Env.get_map pre₀ (I₀.auxSorts a).head.there, Entry.block_map]
  have hpm := Inductive.paramType_map
    (I := ((E₀.snoc (Entry.inductive I₀)).get (I₀.auxSorts a).head.there).block)
    (pre := pre₀.sigs) (ls := (I₀.auxSorts a).levels) (ps := (I₀.auxSorts a).params) q
  rw [hpm] at hraw
  exact hraw

theorem auxCtor_ihTele_raw (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (f : Fin (ι.auxCtors a c).nIhs) :
    let I := (E.get η).block
    let Γ_F := I.params ++ E.allFieldTele η Level.param .var (.inr a) c
    TeleWFR E K (fun _ => True) Γ_F ((((I.auxSorts a).ctors c).ihTele f).instSelf η) := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  have hblk := Env.get_block_eq_map pre₀
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      ((Env.Prefix.step .refl).trans pre₀).sigs :=
    (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E.as)
      (.step .refl) pre₀).symm
  have hraw := TeleWFR.map pre₀ hK₀ (((hI₀.auxSorts a).ctors c).ihTele f)
  rw [Ctx.map_append, Env.allFieldTele_map] at hraw
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      let Γ_F := I.params ++ E.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c
      TeleWFR E K (fun _ => True) Γ_F ((((I.auxSorts a).ctors c).ihTele f).instSelf (Head.here.map pre₀.sigs)) from
    this _ hblk
  rintro _ rfl
  have hpar : (I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).map pre₀.sigs =
      (I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).params := by
    rw [ctx_map_comp, hcomp]; rfl
  have hih : ((((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).ctors c).ihTele f).instSelf
      (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihTele f).map pre₀.sigs := by
    dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
    rw [← hcomp]
    exact Ctx.instSelf_prefix_liftSelf pre₀.sigs _
  dsimp only
  rw [← hpar, hih]
  simpa using hraw

theorem auxCtor_ihIndices_raw (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (f : Fin (ι.auxCtors a c).nIhs) (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))) :
    let I := (E.get η).block
    let ac := (I.auxSorts a).ctors c
    let Γ_F := I.params ++ E.allFieldTele η Level.param .var (.inr a) c
    E[Γ_F ++ (ac.ihTele f).instSelf η] ⊢[K]
      (ac.ihIndices f i).instSelf η :
      E.allIndexType η Level.param ((ι.auxCtors a c).ihTarget f)
        (fun p => .var ⟨p.val, by omega⟩) (fun j => (ac.ihIndices f j).instSelf η) i := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  have hblk := Env.get_block_eq_map pre₀
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      ((Env.Prefix.step .refl).trans pre₀).sigs :=
    (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E.as)
      (.step .refl) pre₀).symm
  have hraw := DefeqR.map pre₀ hK₀ (((hI₀.auxSorts a).ctors c).ihIndices f i)
  rw [Ctx.map_append, Ctx.map_append, Env.allFieldTele_map, Env.allIndexType_map] at hraw
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      let ac := (I.auxSorts a).ctors c
      let Γ_F := I.params ++ E.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c
      E[Γ_F ++ (ac.ihTele f).instSelf (Head.here.map pre₀.sigs)] ⊢[K]
        (ac.ihIndices f i).instSelf (Head.here.map pre₀.sigs) :
        E.allIndexType (Head.here.map pre₀.sigs) Level.param ((ι.auxCtors a c).ihTarget f)
          (fun p => .var ⟨p.val, by omega⟩)
          (fun j => (ac.ihIndices f j).instSelf (Head.here.map pre₀.sigs)) i from
    this _ hblk
  rintro _ rfl
  have hpar : (I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).map pre₀.sigs =
      (I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).params := by
    rw [ctx_map_comp, hcomp]; rfl
  have hih : ((((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).ctors c).ihTele f).instSelf
      (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihTele f).map pre₀.sigs := by
    dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
    rw [← hcomp]
    exact Ctx.instSelf_prefix_liftSelf pre₀.sigs _
  have hidx : ∀ j, ((((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).ctors c).ihIndices f j).instSelf
      (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihIndices f j).map pre₀.sigs := by
    intro j
    dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
    rw [← hcomp]
    exact Expr.instSelf_prefix_liftSelf pre₀.sigs _
  dsimp only
  rw [← hpar, hih]
  simp only [hidx]
  simpa using hraw

theorem auxCtor_ihConv_raw (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (f : Fin (ι.auxCtors a c).nIhs) :
    let I := (E.get η).block
    let ac := (I.auxSorts a).ctors c
    let Γ_F := I.params ++ E.allFieldTele η Level.param .var (.inr a) c
    let j := (ι.auxCtors a c).ihFieldPos f
    E[Γ_F] ⊢[K]
      Ctx.get ⟨ι.nparams + j.val, by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ Γ_F ≡
      Ctx.pi (I.sortType η ((ι.auxCtors a c).ihTarget f) Level.param
        (fun p => .var ⟨p.val, by omega⟩) (fun i => (ac.ihIndices f i).instSelf η))
        ((ac.ihTele f).instSelf η) typ := by
  rcases hB with ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, hK₀, hQ₀⟩
  have hblk := Env.get_block_eq_map pre₀
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      ((Env.Prefix.step .refl).trans pre₀).sigs :=
    (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E.as)
      (.step .refl) pre₀).symm
  have hraw := TypeEqR.map pre₀ hK₀ (((hI₀.auxSorts a).ctors c).ihConv f)
  rw [Ctx.map_append, Env.allFieldTele_map, ← Ctx.get_map, Ctx.map_append, Env.allFieldTele_map,
    Ctx.map_pi, Inductive.sortType_map] at hraw
  suffices ∀ (I : Inductive ζ ι), I = I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs →
      let ac := (I.auxSorts a).ctors c
      let Γ_F := I.params ++ E.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c
      let j := (ι.auxCtors a c).ihFieldPos f
      E[Γ_F] ⊢[K]
        Ctx.get ⟨ι.nparams + j.val, by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ Γ_F ≡
        Ctx.pi (I.sortType (Head.here.map pre₀.sigs) ((ι.auxCtors a c).ihTarget f) Level.param
          (fun p => .var ⟨p.val, by omega⟩) (fun i => (ac.ihIndices f i).instSelf (Head.here.map pre₀.sigs)))
          ((ac.ihTele f).instSelf (Head.here.map pre₀.sigs)) typ from
    this _ hblk
  rintro _ rfl
  have hpar : (I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).map pre₀.sigs =
      (I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).params := by
    rw [ctx_map_comp, hcomp]; rfl
  have hblk' : (I₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).map pre₀.sigs =
      I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs := by
    rw [Inductive.map_comp]
    change Inductive.map ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) I₀ = _
    rw [hcomp]
  have hih : ((((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).ctors c).ihTele f).instSelf
      (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihTele f).map pre₀.sigs := by
    dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
    rw [← hcomp]
    exact Ctx.instSelf_prefix_liftSelf pre₀.sigs _
  have hidx : ∀ i, ((((I₀.map ((Env.Prefix.step .refl).trans pre₀).sigs).auxSorts a).ctors c).ihIndices f i).instSelf
      (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihIndices f i).map pre₀.sigs := by
    intro i
    dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
    rw [← hcomp]
    exact Expr.instSelf_prefix_liftSelf pre₀.sigs _
  dsimp only
  rw [← hpar, hih]
  simp only [hidx]
  rw [← hblk']
  simpa [Env.get, Entry.block, Entry.map] using hraw

/-! ### Parameters, Primary Indices, Ordinary Fields, and Target Indices -/

theorem paramClosedWF (hB : InductiveWF E η K) (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls}] ⊢[K] ok := by
  simpa [Ctx.instL] using
    (hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial).appendCtxWF .nil

theorem indexTele (hB : InductiveWF E η K)
    (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) :
    TeleWFR E K (fun _ => True) Γ ((E.get η).block.indexTele ls s ps) :=
  ((hB.indices s).instLevel ls fun _ => trivial).substitution (Inductive.paramSubstEq hps).left

theorem paramType_isType (hB : InductiveWF E η K) (p : Fin ι.nparams) :
    (∀ q : Fin ι.nparams, q < p → E[Γ] ⊢[K] ps q : (E.get η).block.paramType ls ps q) →
    E[Γ] ⊢[K] (E.get η).block.paramType ls ps p typ := by
  intro hps
  have hΘ := hB.params.instLevel (Q := fun _ : Level ℓ => True) ls fun _ => trivial
  simpa [Inductive.paramType] using TeleWFR.entry_isType_nil hΘ p.val p.isLt
    fun q hq => by
      simpa [Inductive.paramType] using
        hps ⟨q, by omega⟩ (by simpa [Fin.lt_def] using hq)

theorem indexType_isType (hB : InductiveWF E η K) (i : Fin (ι.nindices s)) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ j : Fin (ι.nindices s), j < i → E[Γ] ⊢[K] is j : (E.get η).block.indexType ls s ps is j) →
    E[Γ] ⊢[K] (E.get η).block.indexType ls s ps is i typ := by
  intro hΓ hps his
  have hΔ := hB.indexTele (s := s) hps
  have h := TeleWFR.entry_isType hΔ i
    (fun v => by rw [Expr.subst_id]; exact hΓ.var v)
    (by simpa using his)
  simpa using h

theorem paramType_congr (hB : InductiveWF E η K) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢[K] (E.get η).block.paramType ls ps₁ p ≡ (E.get η).block.paramType ls ps₂ p typ := by
  intro hps
  have ⟨u, h⟩ := TeleWFR.get_instL_subst_congr hB.quotRegular hB.params ls p (Inductive.paramSubstEq hps)
  rw [(E.get η).block.paramType_eq_get_subst ls ps₁ p,
    (E.get η).block.paramType_eq_get_subst ls ps₂ p] at h
  exact .ofDefEq h

theorem indexSubstEq (hB : InductiveWF E η K) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] Fin.append ps₁ is₁ ≡ Fin.append ps₂ is₂ ⊣
      ((E.get η).block.params ++ (E.get η).block.indices s){ls} := by
  intro hps his
  have hindices := (hB.indices s).instLevel (Q := fun _ : Level ℓ => True) ls fun _ => trivial
  rw [Ctx.instL_append]
  exact SubstEqR.extendFamily hindices (Inductive.paramSubstEq hps) fun i => by
    simpa [Inductive.indexType, Ctx.proj_eq_entry] using his i

theorem indexType_congr (hB : InductiveWF E η K) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] (E.get η).block.indexType ls s ps₁ is₁ i ≡
      (E.get η).block.indexType ls s ps₂ is₂ i typ := by
  intro hps his
  have hΘ : TeleWFR E K (fun _ : Level ι.nlevels => True) .nil
      ((E.get η).block.params ++ (E.get η).block.indices s) :=
    hB.params.append (by simpa using hB.indices s)
  have ⟨u, h⟩ := TeleWFR.get_instL_subst_congr hB.quotRegular hΘ ls (Fin.natAdd ι.nparams i) (hB.indexSubstEq hps his)
  rw [(E.get η).block.indexType_eq_get_subst ls s ps₁ is₁ i,
    (E.get η).block.indexType_eq_get_subst ls s ps₂ is₂ i] at h
  exact .ofDefEq h

theorem paramType_conv (hB : InductiveWF E η K) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢[K] ps₂ p : (E.get η).block.paramType ls ps₂ p :=
  fun hps => (hB.paramType_congr p hps).conv (hps p).right

theorem indexType_conv (hB : InductiveWF E η K) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] is₂ i : (E.get η).block.indexType ls s ps₂ is₂ i :=
  fun hps his => (hB.indexType_congr i hps his).conv (his i).right

theorem ordinaryTeleAux (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) :
    TeleWFR E K (fun _ => True) (E.get η).block.params
      (((E.get η).block.ctors s c).ordinaryTeleAux count hcount) :=
  Ctor.wfOrdinaryTeleAuxR count hcount fun f => hB.ordinary s c (f.castLE hcount)

theorem ordinaryClosedWF (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) :
    E[((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTeleAux count hcount){ls}] ⊢[K] ok := by
  rw [Ctx.instL_append]
  exact ((hB.ordinaryTeleAux s c count hcount).instLevel (Q := fun _ => True) ls
    fun _ => trivial).appendCtxWF (hB.paramClosedWF ls)

private theorem ordinaryTeleAux_get (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) (f : Fin count) :
    E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTeleAux count hcount] ⊢[K]
      Ctx.get (Fin.natAdd ι.nparams f)
        ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTeleAux count hcount) :
      .sort (((E.get η).block.ctors s c).ordinary (f.castLE hcount)).level := by
  induction f using Fin.lastInduction with
  | last count =>
    rw [Ctor.ordinaryTeleAux, Tele.append_snoc, Fin.natAdd_last, Ctx.get_last]
    exact (hB.ordinary s c ((Fin.last count).castLE hcount)).wk
      ((((E.get η).block.ctors s c).ordinary ⟨count, hcount⟩).type)
  | @cast count f ih =>
    rw [Ctor.ordinaryTeleAux, Tele.append_snoc, Ctx.get_snoc _ _ _ (by simp; omega)]
    exact (ih (by omega)).wk ((((E.get η).block.ctors s c).ordinary ⟨count, hcount⟩).type)

theorem ordinaryTele_get (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nfields) :
    E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele] ⊢[K]
      Ctx.get (Fin.natAdd ι.nparams f)
        ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele) :
      .sort (((E.get η).block.ctors s c).ordinary f).level :=
  hB.ordinaryTeleAux_get s c (ι.ctors s c).nfields le_rfl f

theorem ordinaryFieldExpr (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (f : Fin (ι.ctors s c).nfields) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ f, E[Γ] ⊢[K] fds f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) →
    E[Γ] ⊢[K] ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f :
      .sort (((E.get η).block.ctors s c).ordinary f).level{ls} := by
  intro hps hfields
  have hσ := Ctor.forall_ordinarySubst f.isLt.le hps
    fun prior => hfields (prior.castLE f.isLt.le)
  simpa! [Ctor.ordinaryFieldExpr] using ((hB.ordinary s c f).instLevel ls).substitution hσ

theorem ordinaryFieldExpr_congr (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (f : Fin (ι.ctors s c).nfields)
    (hps : ∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfields : ∀ g : Fin (ι.ctors s c).nfields, g < f → E[Γ] ⊢[K] fds₁ g ≡ fds₂ g :
      ((((E.get η).block.ctors s c).ordinary g).type{ls}).subst
        (Fin.append ps₁ fun previous : Fin g.val =>
          fds₁ (previous.castLE g.isLt.le))) :
    E[Γ] ⊢[K] ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f :
      .sort (((E.get η).block.ctors s c).ordinary f).level{ls} := by
  have hfieldsTele : TeleWFR E K (fun _ => True)
      ((#t[] : Ctx ζ ι.nlevels 0 0) ++ (E.get η).block.params)
      (((E.get η).block.ctors s c).ordinaryTeleAux f.val f.isLt.le) := by
    simpa using hB.ordinaryTeleAux s c f.val f.isLt.le
  simpa! [Ctor.ordinaryFieldExpr] using
    ((hB.params.append hfieldsTele).instLevel (Q := fun _ => True) ls
      fun _ => trivial).substitution_congr hB.quotRegular
        (Ctor.forall_ordinarySubst f.isLt.le hps fun g =>
          hfields (g.castLE f.isLt.le) g.isLt)
        ((hB.ordinary s c f).instLevel ls)

theorem ordinaryFieldTele (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) :
    TeleWFR E K (fun _ => True) Γ (((E.get η).block.ctors s c).ordinaryFieldTele η ls ps) :=
  ((hB.ordinaryTeleAux s c (ι.ctors s c).nfields le_rfl).instLevel ls fun _ => trivial).substitution
    (Inductive.paramSubstEq hps).left

theorem boundOrdinarySubstWF (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps] ⊢[K]
      Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0) ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} := by
  intro hps
  have hσ := (Inductive.paramSubstEq hps).left
  have hfields := (hB.ordinaryTeleAux s c (ι.ctors s c).nfields le_rfl).instLevel
    (Q := fun _ => True) ls fun _ => trivial
  have hσ := SubstWFR.liftN hfields hσ
  simpa [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Subst.liftN_eq_append] using hσ

theorem targetIndex (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (i : Fin (ι.nindices s)) :
    E[Γ] ⊢[K] Fin.append ps fds ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    E[Γ] ⊢[K] ((E.get η).block.ctors s c).targetIndex ls ps fds i :
      (E.get η).block.indexType ls s ps
        (fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i) i := by
  intro hσ
  have hpsEq :
      (fun p : Fin ι.nparams => Fin.append ps fds ⟨p.val, by omega⟩) = ps :=
    funext (Fin.append_left ps fds)
  simpa [Ctor.targetIndex, hpsEq] using
    (((hB.targetIndices s c) i).instLevel ls).substitution hσ

theorem targetIndex_congr (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢[K] fds₁ f ≡ fds₂ f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps₁ fun previous : Fin f.val =>
          fds₁ (previous.castLE f.isLt.le))) →
    E[Γ] ⊢[K] ((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁ i ≡
      ((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂ i :
      (E.get η).block.indexType ls s ps₁
        (fun i => ((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁ i) i := by
  intro hps hfields
  have hfieldsTele : TeleWFR E K (fun _ => True)
      ((#t[] : Ctx ζ ι.nlevels 0 0) ++ (E.get η).block.params)
      ((E.get η).block.ctors s c).ordinaryTele := by
    simpa using hB.ordinaryTeleAux s c (ι.ctors s c).nfields le_rfl
  have hsource := (hB.params.append hfieldsTele).instLevel (Q := fun _ => True) ls fun _ => trivial
  have hσ := Ctor.forall_ordinarySubst le_rfl hps hfields
  have hpsEq :
      (fun p : Fin ι.nparams => Fin.append ps₁ fds₁ ⟨p.val, by omega⟩) = ps₁ :=
    funext (Fin.append_left ps₁ fds₁)
  simpa [Ctor.targetIndex, hpsEq] using
    hsource.substitution_congr hB.quotRegular hσ (((hB.targetIndices s c) i).instLevel ls)

theorem ctorType (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢[K] fds₁ f ≡ fds₂ f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps₁ fun previous : Fin f.val =>
          fds₁ (previous.castLE f.isLt.le))) →
    E[Γ] ⊢[K] .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
      .sort (E.get η).block.level{ls} :=
  fun hps hfields => .indDF hps (hB.targetIndex_congr s c · hps hfields) hB.indDF_allow

/-! ### Lemma 3.3(1): Auxiliary Container Parameters & Unified Indices / Sorts -/

theorem auxParams_congr (hB : InductiveWF E η K) (a : Fin ι.nnested)
    (q : Fin ((E.get η).block.auxSorts a).containerSig.nparams) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢[K] (E.get η).block.auxParams η a ls ps₁ q ≡
      (E.get η).block.auxParams η a ls ps₂ q :
      (E.get ((E.get η).block.auxSorts a).head).block.paramType
        ((E.get η).block.auxLevels a ls)
        ((E.get η).block.auxParams η a ls ps₁) q := by
  intro hps
  have hraw := (hB.auxParams_raw a q).instLevel ls
  have hparams := hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hcongr := hparams.substitution_congr hB.quotRegular (Inductive.paramSubstEq hps) hraw
  unfold Inductive.auxParams Inductive.auxLevels
  simpa [InstLevel.inst_tuple] using hcongr

theorem auxParams_typed (hB : InductiveWF E η K) (a : Fin ι.nnested)
    (q : Fin ((E.get η).block.auxSorts a).containerSig.nparams) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢[K] (E.get η).block.auxParams η a ls ps q :
      (E.get ((E.get η).block.auxSorts a).head).block.paramType
        ((E.get η).block.auxLevels a ls)
        ((E.get η).block.auxParams η a ls ps) q :=
  fun hps => hB.auxParams_congr a q hps

theorem allIndexTele (hB : InductiveWF E η K) (s : ι.SortIdx)
    (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) :
    TeleWFR E K (fun _ => True) Γ (E.allIndexTele η ls s ps) := by
  cases s with
  | inl s₀ => exact hB.indexTele hps
  | inr a =>
    exact ((hB.auxInductiveWF a).indexTele (hB.auxParams_typed a · hps)).castEnd _

theorem allIndexType_isType (hB : InductiveWF E η K) (s : ι.SortIdx)
    {is : Fin (ι.allNindices s) → Expr ζ ℓ n} (i : Fin (ι.allNindices s)) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ j : Fin (ι.allNindices s), j < i → E[Γ] ⊢[K] is j : E.allIndexType η ls s ps is j) →
    E[Γ] ⊢[K] E.allIndexType η ls s ps is i typ := by
  intro hΓ hps his
  cases s with
  | inl s₀ => exact hB.indexType_isType i hΓ hps his
  | inr a =>
    exact (hB.auxInductiveWF a).indexType_isType
      (i.cast ((E.get η).block.auxSorts a).nindices_eq.symm)
      hΓ (hB.auxParams_typed a · hps) fun j hj =>
        his (j.cast ((E.get η).block.auxSorts a).nindices_eq) (by simpa [Fin.lt_def] using hj)

theorem allIndexType_congr (hB : InductiveWF E η K) (s : ι.SortIdx)
    {is₁ is₂ : Fin (ι.allNindices s) → Expr ζ ℓ n} (i : Fin (ι.allNindices s)) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] E.allIndexType η ls s ps₁ is₁ i ≡ E.allIndexType η ls s ps₂ is₂ i typ := by
  intro hps his
  cases s with
  | inl s₀ => exact hB.indexType_congr i hps his
  | inr a =>
    exact (hB.auxInductiveWF a).indexType_congr
      (i.cast ((E.get η).block.auxSorts a).nindices_eq.symm)
      (hB.auxParams_congr a · hps) fun j =>
        his (j.cast ((E.get η).block.auxSorts a).nindices_eq)

theorem allIndexType_conv (hB : InductiveWF E η K) (s : ι.SortIdx)
    {is₁ is₂ : Fin (ι.allNindices s) → Expr ζ ℓ n} (i : Fin (ι.allNindices s)) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] is₂ i : E.allIndexType η ls s ps₂ is₂ i :=
  fun hps his => (hB.allIndexType_congr s i hps his).conv (his i).right

theorem sortType_congr (hB : InductiveWF E η K) (s : ι.SortIdx)
    {is₁ is₂ : Fin (ι.allNindices s) → Expr ζ ℓ n} :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] (E.get η).block.sortType η s ls ps₁ is₁ ≡
      (E.get η).block.sortType η s ls ps₂ is₂ : .sort (E.viewLevel η ls s) := by
  intro hps his
  cases s with
  | inl s₀ => exact .indDF hps his hB.indDF_allow
  | inr a =>
    exact .indDF (hB.auxParams_congr a · hps) (fun j =>
      his (j.cast ((E.get η).block.auxSorts a).nindices_eq)) (hB.aux_allow a .indDF)

/-! ### Recursive Fields & Public Field Telescopes -/

theorem recField_instantiatedIndices (hB : InductiveWF E η K)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσparams : ∀ p, σ (p.castAdd (ι.ctors s c).nfields) = ps p)
    (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
    E[Γ] ⊢[K] σ ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    E[Γ ++ (((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ] ⊢[K]
      (((E.get η).block.ctors s c).recursive f).instantiatedIndices η ls σ i :
      E.allIndexType η ls ((ι.ctors s c).recursiveTarget f)
        (fun p => (ps p).wkN ((ι.ctors s c).recursiveArity f))
        ((((E.get η).block.ctors s c).recursive f).instantiatedIndices η ls σ) i := by
  intro hσ
  have htele := (hB.recField_tele s c f).instLevel (Q := fun _ => True) ls fun _ => trivial
  have hσLift := SubstWFR.liftN htele hσ
  have hi := ((hB.recField_indices s c f i).instLevel ls).substitution (by
    rw [Ctx.instL_append]; exact hσLift)
  have hpsEq :
      (fun p : Fin ι.nparams =>
        σ.liftN ((ι.ctors s c).recursiveArity f) ⟨p.val, by omega⟩) =
        fun p => (ps p).wkN ((ι.ctors s c).recursiveArity f) := by
    funext p
    rw [show (⟨p.val, by omega⟩ :
      Fin (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)) =
        (p.castAdd (ι.ctors s c).nfields).castAdd ((ι.ctors s c).recursiveArity f) by ext; rfl,
      Subst.liftN_castAdd, hσparams]
  unfold RecField.instantiatedIndices RecField.instantiatedTelescope
  simpa [hpsEq] using hi

theorem recField_instantiatedType (hB : InductiveWF E η K)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσparams : ∀ p, σ (p.castAdd (ι.ctors s c).nfields) = ps p) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢[K] σ ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    E[Γ] ⊢[K] (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps σ typ := by
  intro hΓ hps hσ
  have htele' := ((hB.recField_tele s c f).instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσ
  have hΓtele := htele'.appendCtxWF hΓ
  have his := (hB.recField_instantiatedIndices s c f hσparams · hσ)
  have hpsWk p :
      E[Γ ++ (((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ] ⊢[K]
        (ps p).wkN ((ι.ctors s c).recursiveArity f) :
        (E.get η).block.paramType ls (fun p => (ps p).wkN ((ι.ctors s c).recursiveArity f)) p := by
    simpa using (hps p).wkN
  exact Ctx.pi_isTypeR hΓtele (hB.sortType_congr _ hpsWk his)

theorem recField_instantiatedType_congr (hB : InductiveWF E η K)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    {σ₁ σ₂ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hps₁ : ∀ p, σ₁ (p.castAdd (ι.ctors s c).nfields) = ps₁ p)
    (hps₂ : ∀ p, σ₂ (p.castAdd (ι.ctors s c).nfields) = ps₂ p) :
    E[Γ] ⊢[K] σ₁ ≡ σ₂ ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    ∃ u : Level ℓ, E[Γ] ⊢[K]
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps₁ σ₁ ≡
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps₂ σ₂ : .sort u := by
  intro hσ
  let I := (E.get η).block
  let Θ := (I.ctors s c).ordinaryTele
  have hsource : TeleWFR E K (fun _ => True) .nil (I.params ++ Θ) :=
    hB.params.append (by simpa using hB.ordinaryTeleAux s c (ι.ctors s c).nfields le_rfl)
  let psId (p : Fin ι.nparams) : Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields) :=
    .var (p.castAdd (ι.ctors s c).nfields)
  have hΔ : E[I.params ++ Θ] ⊢[K] ok := by simpa using hsource.appendCtxWF .nil
  have hpsCtx : E[I.params] ⊢[K] ok := by simpa using hB.params.appendCtxWF .nil
  have hpsId (p) : E[I.params ++ Θ] ⊢[K] psId p : I.paramType .param psId p := by
    have hp : E[I.params] ⊢[K] (.var p : Expr ζ ι.nlevels ι.nparams) :
        I.paramType .param (fun q => .var q) p := by
      have hp' : E[I.params] ⊢[K] .var p : (I.params.get p).subst .var := by
        change E[I.params] ⊢[K] .var p : (I.params.get p).subst Subst.id
        simpa using hpsCtx.var p
      rw [I.params.get_subst .var p p.val p.isLt rfl] at hp'
      simpa [Inductive.paramType] using hp'
    have hp := hp.wkN (Δ := Θ)
    have hterm : (Expr.var p).wkN (ι.ctors s c).nfields = psId p := by simp [psId]
    have hvars : (fun i => (Expr.var i).wkN (ι.ctors s c).nfields) = psId := by simp [psId]
    rw [hterm, Inductive.paramType_wkN, hvars] at hp
    exact hp
  have hid : E[I.params ++ Θ] ⊢[K] Subst.id ⊣
      (I.params ++ Θ){(Level.param : Param ι.nlevels → Level ι.nlevels)} := fun v => by
    simp only [Ctx.instL_param, Expr.subst_id]
    simpa [Subst.id] using hΔ.var v
  have ⟨u, hraw⟩ := hB.recField_instantiatedType s c f (fun _ => rfl) hΔ hpsId hid
  have hraw := (hsource.instLevel (Q := fun _ => True) ls fun _ => trivial).substitution_congr hB.quotRegular
    hσ (hraw.instLevel ls)
  simp! [hps₁, hps₂] at hraw
  exact ⟨u{ls}, hraw⟩

theorem recursiveFieldExpr (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (f : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ f, E[Γ] ⊢[K] fds f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) →
    E[Γ] ⊢[K] ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps fds f typ :=
  fun hΓ hps hfields =>
    hB.recField_instantiatedType s c f (by simp) hΓ hps
      (Ctor.forall_ordinarySubst le_rfl hps hfields)

theorem recursiveFieldExpr_congr (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (f : Fin (ι.ctors s c).nrecFields) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢[K] fds₁ f ≡ fds₂ f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps₁ fun previous : Fin f.val =>
          fds₁ (previous.castLE f.isLt.le))) →
    ∃ u : Level ℓ, E[Γ] ⊢[K]
      ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps₂ fds₂ f : .sort u :=
  fun hps hfields =>
    hB.recField_instantiatedType_congr s c f (by simp) (by simp)
      (Ctor.forall_ordinarySubst le_rfl hps hfields)

theorem recursiveFieldType (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps] ⊢[K]
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls
        (fun p => (ps p).wkN (ι.ctors s c).nfields)
        (Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
          fun fds => .var ⟨n + fds.val, by omega⟩) typ :=
  fun hΓ hps =>
    have htele := hB.ordinaryFieldTele s c hps
    hB.recField_instantiatedType s c f (by simp)
      (htele.appendCtxWF hΓ)
      (fun p => by simpa using (hps p).wkN)
      (hB.boundOrdinarySubstWF s c hps)

theorem fieldTele (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hΓ : E[Γ] ⊢[K] ok) (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p)
    (stop : Fin ((ι.ctors s c).nrecFields + 1) := ⟨(ι.ctors s c).nrecFields, Nat.lt_succ_self _⟩) :
    TeleWFR E K (fun _ => True) Γ
      (((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps stop) := by
  refine (hB.ordinaryFieldTele s c hps).append ?_
  apply TeleWFR.ofTypes
  intro f
  have ⟨u, ht⟩ := hB.recursiveFieldType s c (f.castLE (Nat.le_of_lt_succ stop.isLt)) hΓ hps
  exact ⟨u, trivial, ht⟩

theorem allFieldTele (hB : InductiveWF E η K) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hΓ : E[Γ] ⊢[K] ok) (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) :
    TeleWFR E K (fun _ => True) Γ (E.allFieldTele η ls ps s c) := by
  cases s with
  | inl s₀ => exact hB.fieldTele s₀ c hΓ hps
  | inr a =>
    exact ((hB.auxInductiveWF a).fieldTele _ _ hΓ (hB.auxParams_typed a · hps)).castEnd _

/-! ### Unified Motives & `motiveResult_congr` (All Sorts) -/

theorem allMotiveTele (hB : InductiveWF E η K) (s : ι.SortIdx)
    (hΓ : E[Γ] ⊢[K] ok) (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) :
    TeleWFR E K (fun _ => True) Γ (E.allMotiveTele η ls ps s) := by
  have hΓindices := (hB.allIndexTele s hps).appendCtxWF hΓ
  constructor
  · exact hB.allIndexTele s hps
  · exact ⟨E.viewLevel η ls s, trivial,
      hB.sortType_congr s
        (fun p => by simpa using (hps p).wkN)
        fun i => by
          have hv := hΓindices.var (Fin.natAdd n i)
          rw [Env.allIndexTele_get] at hv
          simpa [Fin.natAdd] using hv⟩

private theorem primaryMotiveType_congr (hB : InductiveWF E η K) (s₀ : Fin ι.nsorts) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢[K] E.allMotiveType η ls ps₁ l (.inl s₀) ≡ E.allMotiveType η ls ps₂ l (.inl s₀) typ := by
  intro hΓ hps
  have hpsSelf (p) := (hps p).left
  have hΓindices := (hB.indexTele (s := s₀) hpsSelf).appendCtxWF hΓ
  have hind : E[Γ ++ (E.get η).block.indexTele ls s₀ ps₁] ⊢[K]
      .ind η s₀ ls (fun p => (ps₁ p).wkN (ι.nindices s₀)) (fun i => .var (Fin.natAdd n i)) ≡
      .ind η s₀ ls (fun p => (ps₂ p).wkN (ι.nindices s₀)) (fun i => .var (Fin.natAdd n i)) :
      .sort (E.get η).block.level{ls} :=
    DefeqR.indDF (hK := hB.indDF_allow) (fun p => by simpa using (hps p).wkN) fun i => by
      have hv := hΓindices.var (Fin.natAdd n i)
      rw [Inductive.indexTele_get] at hv
      exact hv
  have hsort : E[(Γ ++ (E.get η).block.indexTele ls s₀ ps₁).snoc
      (.ind η s₀ ls (fun p => (ps₁ p).wkN (ι.nindices s₀)) fun i => .var (Fin.natAdd n i))] ⊢[K]
      Expr.sort l ≡ .sort l : .sort l.succ := .sortDF
  have hforall := DefeqR.forallEDF hind hsort (hind.snocConv hsort)
  have ⟨u, hpi⟩ := TeleWFR.pi_instL_substN_congr hB.quotRegular hB.params (hB.indices s₀) ls
    (Inductive.paramSubstEq hps) hforall
  exact .ofDefEq hpi

theorem allMotiveType_congr (hB : InductiveWF E η K) (s : ι.SortIdx) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢[K] E.allMotiveType η ls ps₁ l s ≡ E.allMotiveType η ls ps₂ l s typ := by
  intro hΓ hps
  cases s with
  | inl s₀ => exact hB.primaryMotiveType_congr s₀ hΓ hps
  | inr a =>
    have hcongr := (hB.auxInductiveWF a).primaryMotiveType_congr (l := l)
      ((E.get η).block.auxSorts a).sort hΓ (hB.auxParams_congr a · hps)
    have heq : ∀ ps : Fin ι.nparams → Expr ζ ℓ n,
        E.allMotiveType η ls ps l (.inr a) =
        E.allMotiveType ((E.get η).block.auxSorts a).head
          ((E.get η).block.auxLevels a ls)
          ((E.get η).block.auxParams η a ls ps) l
          (.inl ((E.get η).block.auxSorts a).sort) := by
      intro ps
      unfold Env.allMotiveType Env.allMotiveTele Env.allIndexTele
      simp only [Inductive.sortType, Ctx.pi, Tele.foldr, IndSig.allNindices]
      have haux := ((E.get η).block.auxSorts a).nindices_eq
      have hcore : ∀ {na : Nat}
          (h : ((E.get η).block.auxSorts a).containerSig.nindices
            ((E.get η).block.auxSorts a).sort = na),
          Tele.foldr (fun {d} => Expr.forallE)
            ((Expr.ind ((E.get η).block.auxSorts a).head ((E.get η).block.auxSorts a).sort
                ((E.get η).block.auxLevels a ls)
                ((E.get η).block.auxParams η a ls fun i => (ps i).wkN na)
                fun i => Expr.var (Fin.natAdd n (i.cast h))).forallE (.sort l))
            (Tele.castEnd (congrArg (n + ·) h)
              ((E.get ((E.get η).block.auxSorts a).head).block.indexTele
                ((E.get η).block.auxLevels a ls) ((E.get η).block.auxSorts a).sort
                ((E.get η).block.auxParams η a ls ps))) =
          Tele.foldr (fun {d} => Expr.forallE)
            ((Expr.ind ((E.get η).block.auxSorts a).head ((E.get η).block.auxSorts a).sort
                ((E.get η).block.auxLevels a ls)
                (fun i => ((E.get η).block.auxParams η a ls ps i).wkN
                  (((E.get η).block.auxSorts a).containerSig.nindices
                    ((E.get η).block.auxSorts a).sort))
                fun i => Expr.var (Fin.natAdd n i)).forallE (.sort l))
            ((E.get ((E.get η).block.auxSorts a).head).block.indexTele
              ((E.get η).block.auxLevels a ls) ((E.get η).block.auxSorts a).sort
              ((E.get η).block.auxParams η a ls ps)) := by
        rintro _ rfl
        rw [Tele.castEnd_rfl]
        congr 2; congr 1
        funext q; exact (auxParams_wkN _ _ _ _ _ _ _).symm
      exact hcore haux
    rw [heq ps₁, heq ps₂]
    exact hcongr

theorem motiveResult_congr (hB : InductiveWF E η K) (s : ι.SortIdx)
    {m₁ m₂ : Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.allNindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n} :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢[K] m₁ ≡ m₂ : E.allMotiveType η ls ps₁ l s →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] maj₁ ≡ maj₂ : (E.get η).block.sortType η s ls ps₁ is₁ →
    E[Γ] ⊢[K] Inductive.motiveResult m₁ is₁ maj₁ ≡
      Inductive.motiveResult m₂ is₂ maj₂ : .sort l := by
  intro hΓ hps hmotive his hmaj
  have hpsSelf := fun p => (hps p).left
  have htele := hB.allMotiveTele s hΓ hpsSelf
  have .snoc hisTele ⟨_, _, hind⟩ := htele
  change E[Γ] ⊢[K] m₁ ≡ m₂ :
    Ctx.pi (.forallE
      ((E.get η).block.sortType η s ls
        (fun p => (ps₁ p).wkN (ι.allNindices s))
        fun i => .var (Fin.natAdd n i))
      (.sort l))
      (E.allIndexTele η ls s ps₁) at hmotive
  have hcodomain : E[Γ ++ E.allIndexTele η ls s ps₁] ⊢[K] .forallE
      ((E.get η).block.sortType η s ls
        (fun p => (ps₁ p).wkN (ι.allNindices s))
        fun i => .var (Fin.natAdd n i))
      (.sort l) typ :=
    ⟨_, .forallEDF hind .sortDF .sortDF⟩
  have hisPhase (i : Fin (ι.allNindices s)) : E[Γ] ⊢[K] is₁ i ≡ is₂ i :
      ((E.allIndexTele η ls s ps₁).entry (by omega) (by omega)).subst
        (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous =>
          is₁ (previous.castLE i.isLt.le)) := by
    cases s with
    | inl s₀ => simpa using his i
    | inr a =>
      have haux := ((E.get η).block.auxSorts a).nindices_eq
      have : ∀ {na : Nat} (h : ((E.get η).block.auxSorts a).containerSig.nindices
            ((E.get η).block.auxSorts a).sort = na) (is₁ is₂ : Fin na → Expr ζ ℓ n) (i : Fin na),
          E[Γ] ⊢[K] is₁ i ≡ is₂ i :
            ((E.get ((E.get η).block.auxSorts a).head).block.indexType
              ((E.get η).block.auxLevels a ls) ((E.get η).block.auxSorts a).sort
              ((E.get η).block.auxParams η a ls ps₁)
              (fun j => is₁ (j.cast h)) (i.cast h.symm)) →
          E[Γ] ⊢[K] is₁ i ≡ is₂ i :
            (Ctx.entry (Tele.castEnd (congrArg (n + ·) h)
              ((E.get ((E.get η).block.auxSorts a).head).block.indexTele
                ((E.get η).block.auxLevels a ls) ((E.get η).block.auxSorts a).sort
                ((E.get η).block.auxParams η a ls ps₁))) (by omega) (by omega)).subst
              (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous =>
                is₁ (previous.castLE i.isLt.le)) := by
        rintro _ rfl is₁ is₂ i hi
        rw [Tele.castEnd_rfl]
        simpa using hi
      exact this haux is₁ is₂ i (his i)
  have hfun := Ctx.pi_applyFamilyR hB.quotRegular hΓ hisTele hcodomain hisPhase hmotive
  have ⟨_, hmajType⟩ := hmaj.regular hB.quotRegular
  simpa [Inductive.motiveResult] using .appDF
    hmajType .sortDF
    (by simpa! using hfun) hmaj
    (by simpa! using .sortDF)

/-! ### Weakening Helpers for Parameters, Motives, Minors -/

theorem paramsWkN {Θ : Ctx ζ ℓ n (n + arity)}
    (hps : ∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) (p) :
    E[Γ ++ Θ] ⊢[K] (ps₁ p).wkN arity ≡ (ps₂ p).wkN arity :
      (E.get η).block.paramType ls (fun p => (ps₁ p).wkN arity) p := by
  simpa using (hps p).wkN

theorem allMotivesWkN {Θ : Ctx ζ ℓ n (n + arity)}
    (hms : ∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) (t) :
    E[Γ ++ Θ] ⊢[K] (ms₁ t).wkN arity ≡ (ms₂ t).wkN arity :
      E.allMotiveType η ls (fun p => (ps₁ p).wkN arity) l t := by
  simpa using (hms t).wkN

theorem allCasesWkN {Θ : Ctx ζ ℓ n (n + arity)}
    (hmins : ∀ t c, E[Γ] ⊢[K] mins t c : E.allCaseFnType η ls ps ms t c) (t c) :
    E[Γ ++ Θ] ⊢[K] (mins t c).wkN arity :
      E.allCaseFnType η ls (fun p => (ps p).wkN arity)
        (fun t => (ms t).wkN arity) t c := by
  simpa using (hmins t c).wkN

/-! ### Primary Recursive-Field IH Typing, Congruence, and Iota IH -/

theorem recField_ihType (hB : InductiveWF E η K)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσparams : ∀ p, σ (p.castAdd (ι.ctors s c).nfields) = ps p) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    E[Γ] ⊢[K] σ ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    E[Γ] ⊢[K] r : (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps σ →
    E[Γ] ⊢[K] (((E.get η).block.ctors s c).recursive f).ihType η ls ms σ r typ := by
  intro hΓ hps hms hσ hr
  have hΓtele := (((hB.recField_tele s c f).instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσ).appendCtxWF hΓ
  have his := (hB.recField_instantiatedIndices s c f hσparams · hσ)
  have hpsWk := paramsWkN (Θ := (((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ) hps
  have hmsWk := allMotivesWkN (Θ := (((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ) hms
  exact Ctx.pi_isTypeR hΓtele
    (hB.motiveResult_congr ((ι.ctors s c).recursiveTarget f) hΓtele
      (fun p => (hpsWk p).left)
      (hmsWk _).left
      (fun i => (his i).left)
      (Ctx.pi_applyBoundR hΓtele (hB.sortType_congr _ hpsWk his) hr).left)

theorem recField_ihType_congr (hB : InductiveWF E η K)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    {σ₁ σ₂ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσparams : ∀ p, σ₁ (p.castAdd (ι.ctors s c).nfields) = ps₁ p) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    E[Γ] ⊢[K] σ₁ ≡ σ₂ ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    E[Γ] ⊢[K] r : (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps₁ σ₁ →
    ∃ u : Level ℓ,
    E[Γ] ⊢[K] (((E.get η).block.ctors s c).recursive f).ihType η ls ms₁ σ₁ r ≡
      (((E.get η).block.ctors s c).recursive f).ihType η ls ms₂ σ₂ r : .sort u := by
  intro hΓ hps hms hσ hr
  let fd := ((E.get η).block.ctors s c).recursive f
  have hΔ : TeleWFR E K (fun _ => True) .nil
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele) :=
    hB.params.append (by simpa using hB.ordinaryTeleAux s c (ι.ctors s c).nfields le_rfl)
  have htele := hB.recField_tele s c f
  have hteleL := htele.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓtele := (hteleL.substitution hσ.left).appendCtxWF hΓ
  have hsource : TeleWFR E K (fun _ => True) .nil
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele ++ fd.tele) :=
    hΔ.append (by simpa using htele)
  have hsourceL := hsource.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hlift : E[Γ ++ fd.instantiatedTelescope ls σ₁] ⊢[K]
      σ₁.liftN ((ι.ctors s c).recursiveArity f) ≡ σ₂.liftN ((ι.ctors s c).recursiveArity f) ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele ++ fd.tele){ls} := by
    simpa [RecField.instantiatedTelescope] using SubstEqR.liftN hteleL hσ
  have hpsEq :
      (fun p : Fin ι.nparams =>
        σ₁.liftN ((ι.ctors s c).recursiveArity f) ⟨p.val, by omega⟩) =
        fun p => (ps₁ p).wkN ((ι.ctors s c).recursiveArity f) := by
    funext p
    rw [show (⟨p.val, by omega⟩ :
      Fin (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)) =
        (p.castAdd (ι.ctors s c).nfields).castAdd ((ι.ctors s c).recursiveArity f) by ext; rfl,
      Subst.liftN_castAdd, hσparams]
  have hpsWk := paramsWkN (Θ := fd.instantiatedTelescope ls σ₁) hps
  have hisWk (i) : E[Γ ++ fd.instantiatedTelescope ls σ₁] ⊢[K]
      fd.instantiatedIndices η ls σ₁ i ≡ fd.instantiatedIndices η ls σ₂ i :
      E.allIndexType η ls ((ι.ctors s c).recursiveTarget f)
        (fun p => (ps₁ p).wkN ((ι.ctors s c).recursiveArity f))
        (fd.instantiatedIndices η ls σ₁) i := by
    unfold RecField.instantiatedIndices
    simpa [hpsEq] using
      hsourceL.substitution_congr hB.quotRegular hlift ((hB.recField_indices s c f i).instLevel ls)
  have hind := hB.sortType_congr _ (fun p => (hpsWk p).left) (fun i => (hisWk i).left)
  have hmsWk := allMotivesWkN (Θ := fd.instantiatedTelescope ls σ₁) hms
  exact TeleWFR.pi_instL_substN_congr hB.quotRegular hΔ htele ls hσ
    (hB.motiveResult_congr ((ι.ctors s c).recursiveTarget f) hΓtele hpsWk (hmsWk _) hisWk
      (Ctx.pi_applyBoundR hΓtele hind hr))

theorem recField_iotaIH (hB : InductiveWF E η K)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    (hallowed : (E.get η).block.RecAllowed ls l)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσparams : ∀ p, σ (p.castAdd (ι.ctors s c).nfields) = ps p) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    E[Γ] ⊢[K] σ ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    E[Γ] ⊢[K] r : (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps σ →
    (hrK : K.allow η .recrDF := by trivial) →
    E[Γ] ⊢[K] (((E.get η).block.ctors s c).recursive f).iotaIH η ls l ps ms mins σ r :
      (((E.get η).block.ctors s c).recursive f).ihType η ls ms σ r := by
  intro hΓ hps hms hmins hσ hr hrK
  have hΓtele := (((hB.recField_tele s c f).instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσ).appendCtxWF hΓ
  have his := (hB.recField_instantiatedIndices s c f hσparams · hσ)
  have hpsWk := paramsWkN (Θ := (((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ) hps
  have hind := hB.sortType_congr _ hpsWk his
  rw [RecField.instantiatedType] at hr
  have hmaj := Ctx.pi_applyBoundR hΓtele hind hr
  have hmsWk := allMotivesWkN (Θ := (((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ) hms
  have hminsWk := allCasesWkN (Θ := (((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ) hmins
  have hresult := hB.motiveResult_congr ((ι.ctors s c).recursiveTarget f) hΓtele
    (fun p => (hpsWk p).left) (hmsWk _).left (fun i => (his i).left) hmaj.left
  exact Ctx.lam_congrR hB.quotRegular hΓtele (.recrDF (hK := hrK) hallowed hpsWk hmsWk hminsWk his hmaj hresult)

/-! ### Primary Field Variables & Primary IH Telescope -/

theorem primaryFieldParams (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps₁] ⊢[K]
      (ι.ctors s c).fieldParams ps₁ p ≡ (ι.ctors s c).fieldParams ps₂ p :
      (E.get η).block.paramType ls ((ι.ctors s c).fieldParams ps₁) p := by
  intro hps
  have hp := ((hps p).wkN (Δ := ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps₁)).wkN
    (Δ := ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
      (fun p => (ps₁ p).wkN (ι.ctors s c).nfields) (Expr.boundVars n (ι.ctors s c).nfields 0))
  change E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps₁] ⊢[K]
    ((ps₁ p).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields ≡
    ((ps₂ p).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields :
    (E.get η).block.paramType ls
      (fun p => ((ps₁ p).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields) p
  simpa [Tele.append_assoc, Ctor.fieldTele] using hp

theorem primaryFieldMotive (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (t : ι.SortIdx) :
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps l t) →
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps] ⊢[K]
      ((ms₁ t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields ≡
      ((ms₂ t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields :
      E.allMotiveType η ls ((ι.ctors s c).fieldParams ps) l t := by
  intro hms
  change E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps] ⊢[K]
    ((ms₁ t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields ≡
    ((ms₂ t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields :
    E.allMotiveType η ls
      (fun p => ((ps p).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields) l t
  simpa [Tele.append_assoc, Ctor.fieldTele] using (hms t).wkN.wkN

theorem primaryFieldOrdinary (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nfields) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps] ⊢[K]
      (ι.ctors s c).fieldOrdinary f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ((ι.ctors s c).fieldParams ps) fun previous : Fin f.val =>
          (ι.ctors s c).fieldOrdinary (previous.castLE f.isLt.le)) := by
  intro hps
  have hl := hB.boundOrdinarySubstWF s c hps (Fin.natAdd ι.nparams f)
  rw [Ctx.get_subst _ _ _ _ (by omega) rfl, ← Ctx.entry_instL] at hl
  have hb : ι.nparams ≤ (Fin.natAdd ι.nparams f).val := by simp
  rw [(E.get η).block.params.entry_append_right _ (by omega) hb (by omega)] at hl
  have hl : E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps] ⊢[K]
      Expr.boundVars n (ι.ctors s c).nfields 0 f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
          fun previous => Expr.boundVars n (ι.ctors s c).nfields 0 (previous.castLE f.isLt.le)) := by
    simpa using hl
  unfold CtorSig.fieldParams CtorSig.fieldOrdinary
  have hl := hl.wkN (Δ := ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
      (fun p => (ps p).wkN (ι.ctors s c).nfields) (Expr.boundVars n (ι.ctors s c).nfields 0))
  simpa [Tele.append_assoc, Expr.boundVars, Ctor.fieldTele] using hl

theorem primaryFieldTargetSubst (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps] ⊢[K]
      Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} :=
  fun hps =>
    Ctor.forall_ordinarySubst le_rfl (primaryFieldParams s c · hps) (hB.primaryFieldOrdinary s c · hps)

theorem primaryFieldRecursive (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps] ⊢[K]
      (ι.ctors s c).fieldRecursive f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls
        ((ι.ctors s c).fieldParams ps)
        (Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary) := by
  intro hΓ hps
  have hΓfield := (hB.fieldTele s c hΓ hps).appendCtxWF hΓ
  unfold Ctor.fieldTele
  rw [← Tele.append_assoc]
  have hl := hΓfield.var (Fin.natAdd (n + (ι.ctors s c).nfields) f)
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hl
  rw [Ctor.recursiveFieldTeleAux,
    Ctx.get_append_ofTypes (Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps) _ f] at hl
  rw [RecField.instantiatedType_wkN] at hl
  have hpsEq :
      (fun p => ((ps p).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields) =
        (ι.ctors s c).fieldParams ps := rfl
  have hsubstEq :
      (fun v => (Fin.append (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0) v).wkN (ι.ctors s c).nrecFields) =
        Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary := by
    rw [CtorSig.targetSubst_fields]
    funext v
    exact Expr.wkN_eq_rename _ _
  rw [hpsEq, hsubstEq] at hl
  simpa [CtorSig.fieldRecursive, Ctor.recursiveFieldTeleAux] using hl

theorem primaryIhTele (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hΓ : E[Γ] ⊢[K] ok)
    (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) :
    TeleWFR E K (fun _ => True)
      (Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps)
      (((E.get η).block.ctors s c).ihTele η ls ps ms) := by
  apply TeleWFR.ofTypes
  intro f
  have ⟨u, ht⟩ := hB.recField_ihType s c f (by simp)
    ((hB.fieldTele s c hΓ hps).appendCtxWF hΓ)
    (primaryFieldParams s c · hps)
    (primaryFieldMotive s c · hms)
    (hB.primaryFieldTargetSubst s c hps)
    (hB.primaryFieldRecursive s c f hΓ hps)
  exact ⟨u, trivial, ht⟩

theorem primaryIhType_congr (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    ∃ u : Level ℓ,
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps₁] ⊢[K]
      ((E.get η).block.ctors s c).ihType η ls ps₁ ms₁ f ≡
      ((E.get η).block.ctors s c).ihType η ls ps₂ ms₂ f : .sort u := by
  intro hΓ hps hms
  have hpsSelf (p) := (hps p).left
  have hΓfield := (hB.fieldTele s c hΓ hpsSelf).appendCtxWF hΓ
  have ⟨u, hih⟩ := hB.recField_ihType_congr s c f (by simp) hΓfield
    (primaryFieldParams s c · hps)
    (primaryFieldMotive s c · hms)
    (Ctor.forall_ordinarySubst le_rfl
      (primaryFieldParams s c · hps)
      (hB.primaryFieldOrdinary s c · hpsSelf))
    (hB.primaryFieldRecursive s c f hΓ hpsSelf)
  exact ⟨u, by simpa [Ctor.ihType, Ctor.ihTypeWith] using hih⟩

/-! ### Auxiliary Constructor Field Substitutions, IH Typing, Congruence, and Iota IH -/

private theorem auxFieldSubstEq (hB : InductiveWF E η K)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds₁ fds₂ : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfields : ∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] fds₁ f ≡ fds₂ f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps₁) fun previous : Fin f.val =>
            fds₁ (previous.castLE f.isLt.le)))
    (hrecFields : ∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] recFds₁ f ≡ recFds₂ f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps₁)
          (Fin.append (I.auxParams η a ls ps₁) fun g => fds₁ (g.cast (aux.ctorArity_eq c).1))) :
    E[Γ] ⊢[K] Fin.append (Fin.append ps₁ fds₁) recFds₁ ≡
      Fin.append (Fin.append ps₂ fds₂) recFds₂ ⊣
      ((E.get η).block.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls} := by
  let I := (E.get η).block
  let aux := I.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let h := aux.ctorArity_eq c
  have hB_a := hB.auxInductiveWF a
  have hΓp : E[I.params{ls}] ⊢[K] ok := hB.paramClosedWF ls
  have hvarp : ∀ p, E[I.params{ls}] ⊢[K] (.var p : Expr ζ ℓ ι.nparams) : I.paramType ls .var p := by
    intro p; simpa using hΓp.var p
  have htele_a : TeleWFR E K (fun _ => True) I.params{ls}
      ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
        (I.auxParams η a ls .var)) :=
    hB_a.fieldTele aux.sort c' hΓp (hB.auxParams_typed a · hvarp)
  have hauxParamVar : ∀ q, ((I.auxParams η a Level.param .var q){ls}) =
      I.auxParams η a ls .var q := by
    intro q; simp [InstLevel.inst_tuple]
  have htele_all : ((I.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls}) =
      I.params{ls} ++ E.allFieldTele η ls .var (.inr a) c := by
    rw [Ctx.instL_append, Env.allFieldTele_instL]; rfl
  rw [htele_all]
  have hpsEq := Inductive.paramSubstEq hps
  have haux_ord_tele := (hB_a.ordinaryFieldTele aux.sort c' (hB.auxParams_typed a · hvarp))
  -- Prove directly via `SubstEqR.extendFamily` by unpacking the `castEnd` equality
  have hcore : ∀ {no nr : Nat} (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
      (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (fds₁ fds₂ : Fin no → Expr ζ ℓ n) (recFds₁ recFds₂ : Fin nr → Expr ζ ℓ n),
      (∀ f : Fin no, E[Γ] ⊢[K] fds₁ f ≡ fds₂ f :
        ((I_a.ctors aux.sort c').ordinary (f.cast ho.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps₁) fun previous : Fin f.val =>
            fds₁ (previous.castLE f.isLt.le))) →
      (∀ f : Fin nr, E[Γ] ⊢[K] recFds₁ f ≡ recFds₂ f :
        ((I_a.ctors aux.sort c').recursive (f.cast hr.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps₁)
          (Fin.append (I.auxParams η a ls ps₁) fun g => fds₁ (g.cast ho))) →
      E[Γ] ⊢[K] Fin.append (Fin.append ps₁ fds₁) recFds₁ ≡
        Fin.append (Fin.append ps₂ fds₂) recFds₂ ⊣
        I.params{ls} ++ Tele.castEnd (by dsimp only; omega)
          ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls .var)) := by
    rintro _ _ rfl rfl fds₁ fds₂ recFds₁ recFds₂ hf hrf
    rw [Tele.castEnd_rfl, Ctor.fieldTele, ← Tele.append_assoc]
    have h1 : E[Γ] ⊢[K] Fin.append ps₁ fds₁ ≡ Fin.append ps₂ fds₂ ⊣
        I.params{ls} ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls .var) := by
      refine SubstEqR.extendFamily haux_ord_tele hpsEq fun f => ?_
      rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
        Ctx.entry_substN _ _ _ f.val (by omega) (by omega) (by omega) (by omega),
        ← Ctx.entry_instL]
      have hcomp_aux : Subst.comp (fun x => (E.get η).block.auxParams η a ls .var x) ps₁ =
          (E.get η).block.auxParams η a ls ps₁ := by
        funext q; simp [Subst.comp, Inductive.auxParams_subst]
      simpa [hcomp_aux, Expr.subst_subst] using hf f
    have hrec_tele : TeleWFR E K (fun _ => True)
        (I.params{ls} ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls .var))
        ((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
          (fun p => (I.auxParams η a ls .var p).wkN _)
          (Expr.boundVars ι.nparams _ 0)) :=
      (TeleWFR.of_append (by simpa [Ctor.fieldTele] using htele_a)).2
    refine SubstEqR.extendFamily hrec_tele h1 fun f => ?_
    rw [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
      Expr.wkN_subst_append, RecField.instantiatedType_subst]
    simpa [Expr.boundVars, Inductive.auxParams_subst, Fin.append_comp] using hrf f
  exact hcore h.1 h.2 fds₁ fds₂ recFds₁ recFds₂ hfields hrecFields

theorem auxCtor_ihTypeWith (hB : InductiveWF E η K)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (f : Fin (ι.auxCtors a c).nIhs) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] fds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
            fds (previous.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] recFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
          (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) →
    E[Γ] ⊢[K] (((E.get η).block.auxSorts a).ctors c).ihTypeWith η ls ps ms fds recFds f typ := by
  intro hΓ hps hms hfields hrecFields
  let I := (E.get η).block
  let ac := (I.auxSorts a).ctors c
  let σ_all : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) n :=
    Fin.append (Fin.append ps fds) recFds
  have hσ := hB.auxFieldSubstEq a c hps hfields hrecFields
  have htele := ((hB.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls
    fun _ => trivial).substitution hσ.left
  have hΓtele := htele.appendCtxWF hΓ
  have hσLift := SubstWFR.liftN ((hB.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls
    fun _ => trivial) hσ.left
  have hpsEq :
      (fun p : Fin ι.nparams =>
        Subst.liftN (Fin.append (Fin.append ps fds) recFds) ((ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
        fun p => (ps p).wkN ((ι.auxCtors a c).ihArity f) := by
    funext p
    rw [show (⟨p.val, by omega⟩ :
      Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
        (ι.auxCtors a c).ihArity f)) =
        ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
          ((ι.auxCtors a c).ihArity f) by ext; rfl,
      Subst.liftN_castAdd]
    simp
  have his (i) : E[Γ ++ ac.instantiatedIhTele η ls σ_all f] ⊢[K]
      ac.instantiatedIhIndices η ls σ_all f i :
      E.allIndexType η ls ((ι.auxCtors a c).ihTarget f)
        (fun p => (ps p).wkN ((ι.auxCtors a c).ihArity f))
        (ac.instantiatedIhIndices η ls σ_all f) i := by
    have hi := ((hB.auxCtor_ihIndices_raw a c f i).instLevel ls).substitution (by
      rw [Ctx.instL_append]; exact hσLift)
    unfold AuxCtor.instantiatedIhIndices AuxCtor.instantiatedIhTele
    simpa [σ_all, hpsEq] using hi
  have hconv := ((hB.auxCtor_ihConv_raw a c f).instLevel ls).substitution hσ.left
  have hvar_j := hσ.left ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val,
    by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
  have hvar_val : σ_all ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by omega⟩ =
      Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos f) :=
    append_append_right ps fds recFds ((ι.auxCtors a c).ihFieldPos f)
  have hrf : E[Γ] ⊢[K] Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos f) :
      Ctx.pi (I.sortType η ((ι.auxCtors a c).ihTarget f) ls
        (fun p => (ps p).wkN ((ι.auxCtors a c).ihArity f))
        (ac.instantiatedIhIndices η ls σ_all f))
        (ac.instantiatedIhTele η ls σ_all f) := by
    rw [← hvar_val]
    have h := hconv.conv (by simpa [Ctx.get_instL] using hvar_j)
    unfold AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
    simpa [σ_all, hpsEq] using h
  have hpsWk := paramsWkN (Θ := ac.instantiatedIhTele η ls σ_all f) hps
  have hmsWk := allMotivesWkN (Θ := ac.instantiatedIhTele η ls σ_all f) hms
  have hmaj := Ctx.pi_applyBoundR hΓtele (hB.sortType_congr _ hpsWk his) hrf
  exact Ctx.pi_isTypeR hΓtele
    (hB.motiveResult_congr ((ι.auxCtors a c).ihTarget f) hΓtele (fun p => (hpsWk p).left) (hmsWk _).left
      (fun i => (his i).left) hmaj.left)

theorem auxCtor_ihTypeWith_congr (hB : InductiveWF E η K)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds₁ fds₂ : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (f : Fin (ι.auxCtors a c).nIhs) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] fds₁ f ≡ fds₂ f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps₁) fun previous : Fin f.val =>
            fds₁ (previous.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] recFds₁ f ≡ recFds₂ f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps₁)
          (Fin.append (I.auxParams η a ls ps₁) fun g => fds₁ (g.cast (aux.ctorArity_eq c).1))) →
    ∃ u : Level ℓ, E[Γ] ⊢[K]
      (((E.get η).block.auxSorts a).ctors c).ihTypeWith η ls ps₁ ms₁ fds₁ recFds₁ f ≡
      (((E.get η).block.auxSorts a).ctors c).ihTypeWith η ls ps₂ ms₂ fds₂ recFds₂ f : .sort u := by
  intro hΓ hps hms hfields hrecFields
  let I := (E.get η).block
  let ac := (I.auxSorts a).ctors c
  let σ₁ : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) n :=
    Fin.append (Fin.append ps₁ fds₁) recFds₁
  let σ₂ : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) n :=
    Fin.append (Fin.append ps₂ fds₂) recFds₂
  have hσ := hB.auxFieldSubstEq a c hps hfields hrecFields
  have hΓp : E[I.params] ⊢[K] ok := by simpa using hB.params.appendCtxWF .nil
  have hvarp : ∀ p, E[I.params] ⊢[K] (.var p : Expr ζ ι.nlevels ι.nparams) : I.paramType .param .var p := by
    intro p
    rw [← I.paramType_eq_get_subst, Expr.instL_param]
    change E[I.params] ⊢[K] .var p : (I.params.get p).subst Subst.id
    simpa using hΓp.var p
  have hΔ : TeleWFR E K (fun _ => True) .nil
      (I.params ++ E.allFieldTele η Level.param .var (.inr a) c) :=
    hB.params.append (by simpa using hB.allFieldTele (.inr a) c hΓp hvarp)
  have htele := hB.auxCtor_ihTele_raw a c f
  have hteleL := htele.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓtele := (hteleL.substitution hσ.left).appendCtxWF hΓ
  have hsource : TeleWFR E K (fun _ => True) .nil
      (I.params ++ E.allFieldTele η Level.param .var (.inr a) c ++ (ac.ihTele f).instSelf η) :=
    hΔ.append (by simpa using htele)
  have hsourceL := hsource.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hlift : E[Γ ++ ac.instantiatedIhTele η ls σ₁ f] ⊢[K]
      σ₁.liftN ((ι.auxCtors a c).ihArity f) ≡ σ₂.liftN ((ι.auxCtors a c).ihArity f) ⊣
      (I.params ++ E.allFieldTele η Level.param .var (.inr a) c ++ (ac.ihTele f).instSelf η){ls} := by
    simpa [AuxCtor.instantiatedIhTele] using SubstEqR.liftN hteleL hσ
  have hpsEq :
      (fun p : Fin ι.nparams =>
        Subst.liftN (Fin.append (Fin.append ps₁ fds₁) recFds₁) ((ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
        fun p => (ps₁ p).wkN ((ι.auxCtors a c).ihArity f) := by
    funext p
    rw [show (⟨p.val, by omega⟩ :
      Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
        (ι.auxCtors a c).ihArity f)) =
        ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
          ((ι.auxCtors a c).ihArity f) by ext; rfl,
      Subst.liftN_castAdd]
    simp
  have hpsWk := paramsWkN (Θ := ac.instantiatedIhTele η ls σ₁ f) hps
  have hisWk (i) : E[Γ ++ ac.instantiatedIhTele η ls σ₁ f] ⊢[K]
      ac.instantiatedIhIndices η ls σ₁ f i ≡ ac.instantiatedIhIndices η ls σ₂ f i :
      E.allIndexType η ls ((ι.auxCtors a c).ihTarget f)
        (fun p => (ps₁ p).wkN ((ι.auxCtors a c).ihArity f))
        (ac.instantiatedIhIndices η ls σ₁ f) i := by
    unfold AuxCtor.instantiatedIhIndices
    simpa [σ₁, σ₂, hpsEq] using
      hsourceL.substitution_congr hB.quotRegular hlift ((hB.auxCtor_ihIndices_raw a c f i).instLevel ls)
  have hconv := ((hB.auxCtor_ihConv_raw a c f).instLevel ls).substitution hσ.left
  have hvar_j := hσ ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val,
    by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
  have hvar_val : ∀ (ps : Fin ι.nparams → Expr ζ ℓ n)
      (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n)
      (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n),
      Fin.append (Fin.append ps fds) recFds
        ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by omega⟩ =
        Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos f) :=
    fun ps fds recFds => append_append_right ps fds recFds ((ι.auxCtors a c).ihFieldPos f)
  have hrf : E[Γ] ⊢[K] Fin.append fds₁ recFds₁ ((ι.auxCtors a c).ihFieldPos f) ≡
      Fin.append fds₂ recFds₂ ((ι.auxCtors a c).ihFieldPos f) :
      Ctx.pi (I.sortType η ((ι.auxCtors a c).ihTarget f) ls
        (fun p => (ps₁ p).wkN ((ι.auxCtors a c).ihArity f))
        (ac.instantiatedIhIndices η ls σ₁ f))
        (ac.instantiatedIhTele η ls σ₁ f) := by
    rw [← hvar_val ps₁ fds₁ recFds₁, ← hvar_val ps₂ fds₂ recFds₂]
    have h := hconv.conv (by simpa [Ctx.get_instL] using hvar_j)
    unfold AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
    simpa [σ₁, hpsEq] using h
  have hmaj_eq : E[Γ ++ ac.instantiatedIhTele η ls σ₁ f] ⊢[K]
      (Fin.append fds₁ recFds₁ ((ι.auxCtors a c).ihFieldPos f)).applyBound ((ι.auxCtors a c).ihArity f) ≡
      (Fin.append fds₂ recFds₂ ((ι.auxCtors a c).ihFieldPos f)).applyBound ((ι.auxCtors a c).ihArity f) :
      I.sortType η ((ι.auxCtors a c).ihTarget f) ls
        (fun p => (ps₁ p).wkN ((ι.auxCtors a c).ihArity f))
        (ac.instantiatedIhIndices η ls σ₁ f) := by
    have hpi_congr : ∀ {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {f₁ f₂ : Expr ζ ℓ n} {t : Expr ζ ℓ (n + k)}
        {u : Level ℓ},
        E[Γ ++ Δ] ⊢[K] ok → E[Γ ++ Δ] ⊢[K] t : .sort u → E[Γ] ⊢[K] f₁ ≡ f₂ : Δ.pi t →
        E[Γ ++ Δ] ⊢[K] f₁.applyBound k ≡ f₂.applyBound k : t := by
      intro k Δ f₁ f₂ t u hΓΔ ht hf
      induction Δ using Tele.addInduction generalizing u with
      | nil => exact hf
      | snoc k Δ t₁ ih =>
        have .snoc (hΓΔ : E[Γ ++ Δ] ⊢[K] ok) ⟨v, (ht₁ : E[Γ ++ Δ] ⊢[K] t₁ : .sort v)⟩ := hΓΔ
        simpa! [Expr.inst_wkFrom_last] using
          DefeqR.appDF (ht₁.wk t₁) (ht.wkFrom (Γ ++ Δ) #t[t₁] t₁)
            (by simpa [Expr.wk] using (ih hΓΔ (.forallEDF ht₁ ht ht) hf).wk t₁)
            (by simpa using CtxWFR.var (Fin.last (n + k)) (hΓΔ.snoc ⟨v, ht₁⟩))
            (show E[(Γ ++ Δ).snoc t₁] ⊢[K] (t.wkFrom (n + k)).inst (.var (Fin.last (n + k))) : .sort u by
              simpa [Expr.inst_wkFrom_last])
    exact hpi_congr hΓtele (hB.sortType_congr _ (fun p => (hpsWk p).left) (fun i => (hisWk i).left)) hrf
  have hmsWk := allMotivesWkN (Θ := ac.instantiatedIhTele η ls σ₁ f) hms
  exact TeleWFR.pi_instL_substN_congr hB.quotRegular hΔ htele ls hσ
    (hB.motiveResult_congr ((ι.auxCtors a c).ihTarget f) hΓtele hpsWk (hmsWk _) hisWk hmaj_eq)

theorem auxCtor_iotaIH (hB : InductiveWF E η K)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (hallowed : (E.get η).block.RecAllowed ls l)
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (f : Fin (ι.auxCtors a c).nIhs) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] fds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
            fds (previous.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] recFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
          (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) →
    (hrK : K.allow η .recrDF := by trivial) →
    E[Γ] ⊢[K] (((E.get η).block.auxSorts a).ctors c).iotaIH η ls l ps ms mins fds recFds f :
      (((E.get η).block.auxSorts a).ctors c).ihTypeWith η ls ps ms fds recFds f := by
  intro hΓ hps hms hmins hfields hrecFields hrK
  let I := (E.get η).block
  let ac := (I.auxSorts a).ctors c
  let σ_all : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) n :=
    Fin.append (Fin.append ps fds) recFds
  have hσ := hB.auxFieldSubstEq a c hps hfields hrecFields
  have htele := ((hB.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls
    fun _ => trivial).substitution hσ.left
  have hΓtele := htele.appendCtxWF hΓ
  have hσLift := SubstWFR.liftN ((hB.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls
    fun _ => trivial) hσ.left
  have hpsEq :
      (fun p : Fin ι.nparams =>
        Subst.liftN (Fin.append (Fin.append ps fds) recFds) ((ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
        fun p => (ps p).wkN ((ι.auxCtors a c).ihArity f) := by
    funext p
    rw [show (⟨p.val, by omega⟩ :
      Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
        (ι.auxCtors a c).ihArity f)) =
        ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
          ((ι.auxCtors a c).ihArity f) by ext; rfl,
      Subst.liftN_castAdd]
    simp
  have his (i) : E[Γ ++ ac.instantiatedIhTele η ls σ_all f] ⊢[K]
      ac.instantiatedIhIndices η ls σ_all f i :
      E.allIndexType η ls ((ι.auxCtors a c).ihTarget f)
        (fun p => (ps p).wkN ((ι.auxCtors a c).ihArity f))
        (ac.instantiatedIhIndices η ls σ_all f) i := by
    have hi := ((hB.auxCtor_ihIndices_raw a c f i).instLevel ls).substitution (by
      rw [Ctx.instL_append]; exact hσLift)
    unfold AuxCtor.instantiatedIhIndices AuxCtor.instantiatedIhTele
    simpa [σ_all, hpsEq] using hi
  have hconv := ((hB.auxCtor_ihConv_raw a c f).instLevel ls).substitution hσ.left
  have hvar_j := hσ.left ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val,
    by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
  have hvar_val : σ_all ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by omega⟩ =
      Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos f) :=
    append_append_right ps fds recFds ((ι.auxCtors a c).ihFieldPos f)
  have hrf : E[Γ] ⊢[K] Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos f) :
      Ctx.pi (I.sortType η ((ι.auxCtors a c).ihTarget f) ls
        (fun p => (ps p).wkN ((ι.auxCtors a c).ihArity f))
        (ac.instantiatedIhIndices η ls σ_all f))
        (ac.instantiatedIhTele η ls σ_all f) := by
    rw [← hvar_val]
    have h := hconv.conv (by simpa [Ctx.get_instL] using hvar_j)
    unfold AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
    simpa [σ_all, hpsEq] using h
  have hpsWk := paramsWkN (Θ := ac.instantiatedIhTele η ls σ_all f) hps
  have hmsWk := allMotivesWkN (Θ := ac.instantiatedIhTele η ls σ_all f) hms
  have hminsWk := allCasesWkN (Θ := ac.instantiatedIhTele η ls σ_all f) hmins
  have hmaj := Ctx.pi_applyBoundR hΓtele (hB.sortType_congr _ hpsWk his) hrf
  have hresult := hB.motiveResult_congr ((ι.auxCtors a c).ihTarget f) hΓtele
    (fun p => (hpsWk p).left) (hmsWk _).left (fun i => (his i).left) hmaj.left
  exact Ctx.lam_congrR hB.quotRegular hΓtele (.recrDF (hK := hrK) hallowed hpsWk hmsWk hminsWk his hmaj hresult)

/-! ### Auxiliary Field Variables & Unified IH/Case Telescopes -/

theorem auxFieldParams (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ ++ E.allFieldTele η ls ps₁ (.inr a) c] ⊢[K]
      (ι.auxCtors a c).fieldParams ps₁ p ≡ (ι.auxCtors a c).fieldParams ps₂ p :
      (E.get η).block.paramType ls ((ι.auxCtors a c).fieldParams ps₁) p := by
  intro hps
  have hp := defeq_wkN₂ (Δ := E.allFieldTele η ls ps₁ (.inr a) c) (hps p)
  unfold AuxCtorSig.fieldParams
  simpa using hp

theorem auxFieldMotive (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (t : ι.SortIdx) :
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps l t) →
    E[Γ ++ E.allFieldTele η ls ps (.inr a) c] ⊢[K]
      ((ms₁ t).wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields ≡
      ((ms₂ t).wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields :
      E.allMotiveType η ls ((ι.auxCtors a c).fieldParams ps) l t := by
  intro hms
  have hm := defeq_wkN₂ (Δ := E.allFieldTele η ls ps (.inr a) c) (hms t)
  unfold AuxCtorSig.fieldParams
  simpa using hm

theorem auxFieldOrdinary (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (f : Fin (ι.auxCtors a c).ctorNfields) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ E.allFieldTele η ls ps (.inr a) c] ⊢[K] (ι.auxCtors a c).fieldOrdinary f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
        (Fin.append (I.auxParams η a ls ((ι.auxCtors a c).fieldParams ps)) fun previous : Fin f.val =>
          (ι.auxCtors a c).fieldOrdinary (previous.castLE f.isLt.le)) := by
  intro hps
  let I := (E.get η).block
  let aux := I.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  have hB_a := hB.auxInductiveWF a
  have haux := aux.ctorArity_eq c
  have hcore : ∀ {no nr : Nat}
      (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
      (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (f : Fin no),
      E[Γ ++ Tele.castEnd (by dsimp only; omega)
        ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps))] ⊢[K]
        (Expr.var (Fin.natAdd n f)).wkN nr :
        ((I_a.ctors aux.sort c').ordinary (f.cast ho.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls (fun p => ((ps p).wkN no).wkN nr))
            fun previous : Fin f.val => (Expr.var (Fin.natAdd n (previous.castLE f.isLt.le))).wkN nr) := by
    rintro _ _ rfl rfl f
    rw [Tele.castEnd_rfl]
    have h := hB_a.primaryFieldOrdinary aux.sort c' f (hB.auxParams_typed a · hps)
    have hpar : (aux.containerSig.ctors aux.sort c').fieldParams (I.auxParams η a ls ps) =
        I.auxParams η a ls (fun p => ((ps p).wkN _).wkN _) := by
      funext q
      dsimp only [CtorSig.fieldParams]
      rw [auxParams_wkN, auxParams_wkN]
    rw [hpar] at h
    simpa [CtorSig.fieldOrdinary, Expr.boundVars] using h
  dsimp only [Env.allFieldTele, AuxCtorSig.fieldParams, AuxCtorSig.fieldOrdinary]
  exact hcore haux.1 haux.2 f

theorem auxFieldRecursive (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (f : Fin (ι.auxCtors a c).ctorNrecFields) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ E.allFieldTele η ls ps (.inr a) c] ⊢[K] (ι.auxCtors a c).fieldRecursive f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
        I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
        (Fin.append (I.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
          fun g => (ι.auxCtors a c).fieldOrdinary (g.cast (aux.ctorArity_eq c).1)) := by
  intro hΓ hps
  let I := (E.get η).block
  let aux := I.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  have hB_a := hB.auxInductiveWF a
  have haux := aux.ctorArity_eq c
  have hcore : ∀ {no nr : Nat}
      (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
      (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (f : Fin nr),
      E[Γ ++ Tele.castEnd (by dsimp only; omega)
        ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps))] ⊢[K]
        Expr.var (Fin.natAdd (n + no) f) :
        ((I_a.ctors aux.sort c').recursive (f.cast hr.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls (fun p => ((ps p).wkN no).wkN nr))
          (Fin.append (I.auxParams η a ls (fun p => ((ps p).wkN no).wkN nr))
            fun g => (Expr.var (Fin.natAdd n (g.cast ho))).wkN nr) := by
    rintro _ _ rfl rfl f
    rw [Tele.castEnd_rfl]
    have h := hB_a.primaryFieldRecursive aux.sort c' f hΓ (hB.auxParams_typed a · hps)
    have hpar : (aux.containerSig.ctors aux.sort c').fieldParams (I.auxParams η a ls ps) =
        I.auxParams η a ls (fun p => ((ps p).wkN _).wkN _) := by
      funext q
      dsimp only [CtorSig.fieldParams]
      rw [auxParams_wkN, auxParams_wkN]
    rw [hpar] at h
    unfold CtorSig.fieldOrdinary CtorSig.fieldRecursive at h
    simpa [Expr.boundVars] using h
  dsimp only [Env.allFieldTele, AuxCtorSig.fieldParams, AuxCtorSig.fieldOrdinary,
    AuxCtorSig.fieldRecursive]
  exact hcore haux.1 haux.2 f

theorem auxIhTele (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (hΓ : E[Γ] ⊢[K] ok)
    (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) :
    TeleWFR E K (fun _ => True)
      (Γ ++ E.allFieldTele η ls ps (.inr a) c)
      ((((E.get η).block.auxSorts a).ctors c).ihTypesTele η ls ps ms) := by
  apply TeleWFR.ofTypes
  intro f
  have ⟨u, ht⟩ := hB.auxCtor_ihTypeWith a c f
    ((hB.allFieldTele (.inr a) c hΓ hps).appendCtxWF hΓ)
    (auxFieldParams a c · hps)
    (auxFieldMotive a c · hms)
    (hB.auxFieldOrdinary a c · hps)
    (hB.auxFieldRecursive a c · hΓ hps)
  exact ⟨u, trivial, ht⟩

theorem auxIhType_congr (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (f : Fin (ι.auxCtors a c).nIhs) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    ∃ u : Level ℓ,
    E[Γ ++ E.allFieldTele η ls ps₁ (.inr a) c] ⊢[K]
      (((E.get η).block.auxSorts a).ctors c).ihType η ls ps₁ ms₁ f ≡
      (((E.get η).block.auxSorts a).ctors c).ihType η ls ps₂ ms₂ f : .sort u := by
  intro hΓ hps hms
  have hpsSelf (p) := (hps p).left
  have hΓfield := (hB.allFieldTele (.inr a) c hΓ hpsSelf).appendCtxWF hΓ
  exact hB.auxCtor_ihTypeWith_congr a c f hΓfield
    (auxFieldParams a c · hps)
    (auxFieldMotive a c · hms)
    (hB.auxFieldOrdinary a c · hpsSelf)
    (hB.auxFieldRecursive a c · hΓ hpsSelf)

theorem allIhTele (hB : InductiveWF E η K) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hΓ : E[Γ] ⊢[K] ok)
    (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) :
    TeleWFR E K (fun _ => True) (Γ ++ E.allFieldTele η ls ps s c) (E.allIhTele η ls ps ms s c) := by
  cases s with
  | inl s₀ => exact hB.primaryIhTele s₀ c hΓ hps hms
  | inr a => exact hB.auxIhTele a c hΓ hps hms

theorem allCaseTele (hB : InductiveWF E η K) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hΓ : E[Γ] ⊢[K] ok)
    (hps : ∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) :
    TeleWFR E K (fun _ => True) Γ (E.allCaseTele η ls ps ms s c) :=
  (hB.allFieldTele s c hΓ hps).append (hB.allIhTele s c hΓ hps hms)

/-! ### Case Type & Case Function Type Congruence (Primary & Auxiliary) -/

theorem caseParams_congr (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ ++ (E.get η).block.caseTele η ls ps₁ ms s c] ⊢[K] (ι.ctors s c).caseParams ps₁ p ≡
      (ι.ctors s c).caseParams ps₂ p :
      (E.get η).block.paramType ls ((ι.ctors s c).caseParams ps₁) p := by
  intro hps
  have hp := ((primaryFieldParams s c p hps).wkN
    (Δ := ((E.get η).block.ctors s c).ihTele η ls ps₁ ms))
  unfold CtorSig.caseParams
  simpa [Tele.append_assoc, Inductive.caseTele] using hp

theorem caseMotives_congr (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (t : ι.SortIdx) :
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps l t) →
    E[Γ ++ (E.get η).block.caseTele η ls ps ms₁ s c] ⊢[K]
      (((ms₁ t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields ≡
      (((ms₂ t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields :
      E.allMotiveType η ls ((ι.ctors s c).caseParams ps) l t := by
  intro hms
  have hm := ((primaryFieldMotive s c t hms).wkN
    (Δ := ((E.get η).block.ctors s c).ihTele η ls ps ms₁))
  unfold CtorSig.caseParams
  simpa [Tele.append_assoc, Inductive.caseTele] using hm

theorem caseOrdinary_typed (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nfields) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢[K] (ι.ctors s c).caseOrdinary f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ((ι.ctors s c).caseParams ps) fun previous : Fin f.val =>
          (ι.ctors s c).caseOrdinary (previous.castLE f.isLt.le)) := by
  intro hps
  unfold CtorSig.caseOrdinary CtorSig.caseParams
  simpa [Inductive.caseTele, Tele.append_assoc] using
    (hB.primaryFieldOrdinary s c f hps).wkN (Δ := ((E.get η).block.ctors s c).ihTele η ls ps ms)

theorem caseRecursive_typed (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢[K] (ι.ctors s c).caseRecursive f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls
        ((ι.ctors s c).caseParams ps)
        (Fin.append ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary) := by
  intro hΓ hps
  have hv := (hB.primaryFieldRecursive s c f hΓ hps).wkN
    (Δ := ((E.get η).block.ctors s c).ihTele η ls ps ms)
  rw [RecField.instantiatedType_wkN] at hv
  have hpsEq :
      (fun p => ((ι.ctors s c).fieldParams ps p).wkN (ι.ctors s c).nrecFields) =
        (ι.ctors s c).caseParams ps := rfl
  have hsubstEq :
      (fun v => (Fin.append ((ι.ctors s c).fieldParams ps)
        (ι.ctors s c).fieldOrdinary v).wkN (ι.ctors s c).nrecFields) =
        Fin.append ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary := by
    funext v
    cases v using Fin.addCases with
    | left p => simp [CtorSig.caseParams]
    | right fds => simp [CtorSig.caseOrdinary]
  rw [hpsEq, hsubstEq] at hv
  simpa [Tele.append_assoc, Inductive.caseTele, CtorSig.caseRecursive] using hv

theorem primaryCaseType_congr (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {Γcase : Ctx ζ ℓ 0
      (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)} :
    E[Γcase] ⊢[K] ok →
    (∀ p, E[Γcase] ⊢[K] (ι.ctors s c).caseParams ps₁ p ≡ (ι.ctors s c).caseParams ps₂ p :
      (E.get η).block.paramType ls ((ι.ctors s c).caseParams ps₁) p) →
    E[Γcase] ⊢[K]
      (((ms₁ (.inl s)).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields ≡
      (((ms₂ (.inl s)).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields :
      E.allMotiveType η ls ((ι.ctors s c).caseParams ps₁) l (.inl s) →
    (∀ f, E[Γcase] ⊢[K] (ι.ctors s c).caseOrdinary f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ((ι.ctors s c).caseParams ps₁) fun previous : Fin f.val =>
          (ι.ctors s c).caseOrdinary (previous.castLE f.isLt.le))) →
    (∀ f, E[Γcase] ⊢[K] (ι.ctors s c).caseRecursive f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls
        ((ι.ctors s c).caseParams ps₁)
        (Fin.append ((ι.ctors s c).caseParams ps₁) (ι.ctors s c).caseOrdinary)) →
    (hcK : K.allow η .ctorDF := by trivial) →
    E[Γcase] ⊢[K] (E.get η).block.caseType η ls ps₁ ms₁ s c ≡
      (E.get η).block.caseType η ls ps₂ ms₂ s c : .sort l := by
  intro hΓcase hps hms hfields hrecFields hcK
  have his := fun i => hB.targetIndex_congr s c i hps hfields
  have htarget := DefeqR.indDF (hK := hB.indDF_allow) hps his
  have hordinary := fun f => hB.ordinaryFieldExpr_congr s c f hps (fun g _ => hfields g)
  have hrecursive := fun f => hB.recursiveFieldExpr_congr s c f hps hfields
  have hmaj := DefeqR.ctorDF (hK := hcK) hps hfields hrecFields
    hordinary (fun f => (hrecursive f).choose_spec) htarget
  simpa [Inductive.caseType] using
    hB.motiveResult_congr (.inl s) hΓcase hps hms his hmaj

theorem auxCaseType_congr (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K]
      E.allCaseType η ls ps₁ ms₁ (.inr a) c ≡ E.allCaseType η ls ps₂ ms₂ (.inr a) c : .sort l := by
  intro hΓ hps hms
  have hpsSelf (p) := (hps p).left
  have hmsSelf (t) := (hms t).left
  have hΓcase := (hB.allCaseTele (.inr a) c hΓ hpsSelf hmsSelf).appendCtxWF hΓ
  let asig := ι.auxCtors a c
  have hcasePs (p) : E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K]
      asig.caseParams ps₁ p ≡ asig.caseParams ps₂ p :
      (E.get η).block.paramType ls (asig.caseParams ps₁) p := by
    have h := (auxFieldParams a c p hps).wkN (Δ := E.allIhTele η ls ps₁ ms₁ (.inr a) c)
    unfold AuxCtorSig.caseParams
    simpa [Env.allCaseTele, Tele.append_assoc] using h
  have hcaseMs : E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K]
      (((ms₁ (.inr a)).wkN asig.ctorNfields).wkN asig.ctorNrecFields).wkN asig.nIhs ≡
      (((ms₂ (.inr a)).wkN asig.ctorNfields).wkN asig.ctorNrecFields).wkN asig.nIhs :
      E.allMotiveType η ls (asig.caseParams ps₁) l (.inr a) := by
    have h := (auxFieldMotive a c (.inr a) hms).wkN (Δ := E.allIhTele η ls ps₁ ms₁ (.inr a) c)
    unfold AuxCtorSig.caseParams
    simpa [Env.allCaseTele, Tele.append_assoc] using h
  have hcaseOrd (f) : E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K] asig.caseOrdinary f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
        (Fin.append (I.auxParams η a ls (asig.caseParams ps₁)) fun previous : Fin f.val =>
          asig.caseOrdinary (previous.castLE f.isLt.le)) := by
    have h := (hB.auxFieldOrdinary a c f hpsSelf).wkN (Δ := E.allIhTele η ls ps₁ ms₁ (.inr a) c)
    dsimp only [IndSig.allCtorNIhs] at h
    rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst] at h
    have hsub : Subst.comp
        (Fin.append ((E.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps₁))
          fun previous : Fin f.val => (ι.auxCtors a c).fieldOrdinary (previous.castLE f.isLt.le))
        (fun v => Expr.var (Ren.wkN asig.nIhs v)) =
        Fin.append ((E.get η).block.auxParams η a ls (asig.caseParams ps₁))
          fun previous : Fin f.val => asig.caseOrdinary (previous.castLE f.isLt.le) := by
      funext v
      cases v using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Fin.append_left]
        rw [← Expr.wkN_eq_subst]; exact auxParams_wkN _ _ _ _ _ _ _
      | right prev =>
        simp only [Subst.comp, Fin.append_right]
        rw [← Expr.wkN_eq_subst]; rfl
    rw [hsub] at h
    simpa [Env.allCaseTele, Tele.append_assoc, AuxCtorSig.caseOrdinary, Expr.wkN_eq_subst] using h
  have hcaseRec (f) : E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K] asig.caseRecursive f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
        I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls (asig.caseParams ps₁))
        (Fin.append (I.auxParams η a ls (asig.caseParams ps₁))
          fun g => asig.caseOrdinary (g.cast (aux.ctorArity_eq c).1)) := by
    have h := (hB.auxFieldRecursive a c f hΓ hpsSelf).wkN (Δ := E.allIhTele η ls ps₁ ms₁ (.inr a) c)
    dsimp only [IndSig.allCtorNIhs] at h
    have hpar : (fun q => ((E.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps₁) q).wkN asig.nIhs) =
        (E.get η).block.auxParams η a ls (asig.caseParams ps₁) := by
      funext q; exact auxParams_wkN _ _ _ _ _ _ _
    have hsub : (fun v => (Fin.append ((E.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps₁))
          (fun g => (ι.auxCtors a c).fieldOrdinary (g.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1)) v).wkN
            asig.nIhs) =
        Fin.append ((E.get η).block.auxParams η a ls (asig.caseParams ps₁))
          fun g => asig.caseOrdinary (g.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1) := by
      funext v
      cases v using Fin.addCases with
      | left q => simp only [Fin.append_left]; exact auxParams_wkN _ _ _ _ _ _ _
      | right g => simp only [Fin.append_right]; rfl
    rw [RecField.instantiatedType_wkN, hpar, hsub] at h
    simpa [Env.allCaseTele, Tele.append_assoc, AuxCtorSig.caseRecursive] using h
  have hB_a := hB.auxInductiveWF a
  have hauxPs := fun q => hB.auxParams_congr a q hcasePs
  have hauxOrd := fun f => hcaseOrd (Fin.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1 f)
  have hauxRec := fun f => hcaseRec (Fin.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2 f)
  have hcastOrd (g) : E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K]
      asig.caseOrdinary (Fin.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1 g) :
      ((((E.get ((E.get η).block.auxSorts a).head).block.ctors ((E.get η).block.auxSorts a).sort
            (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).ordinary g).type{(E.get η).block.auxLevels a ls}).subst
        (Fin.append ((E.get η).block.auxParams η a ls (asig.caseParams ps₁)) fun previous : Fin g.val =>
          asig.caseOrdinary (Fin.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1 (previous.castLE g.isLt.le))) := by
    have h := hauxOrd g
    have heq : (fun previous : Fin g.val =>
        asig.caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := n)
          (Fin.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1 (previous.castLE g.isLt.le))) =
        (fun previous : Fin g.val =>
        asig.caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := n)
          (previous.castLE (Fin.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1 g).isLt.le)) := by
      funext p
      exact congrArg (asig.caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := n)) (Fin.ext rfl)
    simpa [heq] using h
  have his : ∀ i, E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K]
      E.allTargetIndex η ls (asig.caseParams ps₁) (.inr a) c asig.caseOrdinary i ≡
      E.allTargetIndex η ls (asig.caseParams ps₂) (.inr a) c asig.caseOrdinary i :
      E.allIndexType η ls (.inr a) (asig.caseParams ps₁)
        (E.allTargetIndex η ls (asig.caseParams ps₁) (.inr a) c asig.caseOrdinary) i := by
    intro i
    simpa [Env.allTargetIndex, Env.allIndexType] using
      hB_a.targetIndex_congr ((E.get η).block.auxSorts a).sort
        (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)
        (i.cast ((E.get η).block.auxSorts a).nindices_eq.symm)
        hauxPs hcastOrd
  have htarget := DefeqR.indDF (hK := hB.aux_allow a .indDF) hauxPs fun i => by
    simpa [Env.allTargetIndex, Env.allIndexType] using
      his (i.cast ((E.get η).block.auxSorts a).nindices_eq)
  have hordTy := fun f =>
    hB_a.ordinaryFieldExpr_congr ((E.get η).block.auxSorts a).sort
      (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) f hauxPs
      (fun g _ => hcastOrd g)
  have hrecTy := fun f =>
    hB_a.recursiveFieldExpr_congr ((E.get η).block.auxSorts a).sort
      (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) f hauxPs hcastOrd
  have hmaj : E[Γ ++ E.allCaseTele η ls ps₁ ms₁ (.inr a) c] ⊢[K]
      (E.get η).block.auxCtorTerm η ls (asig.caseParams ps₁) a c asig.caseOrdinary asig.caseRecursive ≡
      (E.get η).block.auxCtorTerm η ls (asig.caseParams ps₂) a c asig.caseOrdinary asig.caseRecursive :
      (E.get η).block.sortType η (.inr a) ls (asig.caseParams ps₁)
        (E.allTargetIndex η ls (asig.caseParams ps₁) (.inr a) c asig.caseOrdinary) := by
    simpa [Inductive.auxCtorTerm, Inductive.sortType, Env.allTargetIndex] using
      DefeqR.ctorDF (hK := hB.aux_allow a .ctorDF) hauxPs hcastOrd
        (fun f => by simpa using hauxRec f)
        hordTy (fun f => (hrecTy f).choose_spec) htarget
  exact hB.motiveResult_congr (.inr a) hΓcase hcasePs hcaseMs his hmaj

theorem allCaseFnType_congr (hB : InductiveWF E η K) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    (hcK : K.allow η .ctorDF := by trivial) →
    E[Γ] ⊢[K] E.allCaseFnType η ls ps₁ ms₁ s c ≡ E.allCaseFnType η ls ps₂ ms₂ s c typ := by
  intro hΓ hps hms hcK
  have hpsSelf (p) := (hps p).left
  have hmsSelf (t) := (hms t).left
  cases s with
  | inl s₀ =>
    have hΓcase := (hB.allCaseTele (.inl s₀) c hΓ hpsSelf hmsSelf).appendCtxWF hΓ
    have hcaseType := hB.primaryCaseType_congr s₀ c hΓcase
      (fun p => caseParams_congr s₀ c p hps)
      (caseMotives_congr s₀ c (.inl s₀) hms)
      (hB.caseOrdinary_typed s₀ c · hpsSelf)
      (hB.caseRecursive_typed s₀ c · hΓ hpsSelf) hcK
    dsimp only [Env.allCaseTele, Env.allFieldTele, Env.allIhTele] at hcaseType
    rw [← Tele.append_assoc] at hcaseType
    have ⟨u, hihs⟩ := Ctx.pi_ofTypes_congrR
      (fun f => hB.primaryIhType_congr s₀ c f hΓ hps hms) hcaseType
    have hpsWk (p) : E[Γ ++ ((E.get η).block.ctors s₀ c).ordinaryFieldTele η ls ps₁] ⊢[K]
        (ps₁ p).wkN (ι.ctors s₀ c).nfields ≡ (ps₂ p).wkN (ι.ctors s₀ c).nfields :
        (E.get η).block.paramType ls (fun i => (ps₁ i).wkN (ι.ctors s₀ c).nfields) p := by
      simpa using (hps p).wkN (Δ := ((E.get η).block.ctors s₀ c).ordinaryFieldTele η ls ps₁)
    have hfields (f) : E[Γ ++ ((E.get η).block.ctors s₀ c).ordinaryFieldTele η ls ps₁] ⊢[K]
        Expr.boundVars n (ι.ctors s₀ c).nfields 0 f :
        ((((E.get η).block.ctors s₀ c).ordinary f).type{ls}).subst
          (Fin.append (fun p => (ps₁ p).wkN (ι.ctors s₀ c).nfields)
            fun previous => Expr.boundVars n (ι.ctors s₀ c).nfields 0 (previous.castLE f.isLt.le)) := by
      have hv := hB.boundOrdinarySubstWF s₀ c hpsSelf (Fin.natAdd ι.nparams f)
      rw [Ctx.get_subst _ _ _ _ (by omega) rfl, ← Ctx.entry_instL] at hv
      have hb : ι.nparams ≤ (Fin.natAdd ι.nparams f).val := by simp
      rw [Ctx.entry_append_right (E.get η).block.params _ (by omega) hb (by omega)] at hv
      simpa using hv
    rw [Ctor.fieldTele, ← Tele.append_assoc] at hihs
    have ⟨v, hrec⟩ := Ctx.pi_ofTypes_congrR
      (fun f => hB.recursiveFieldExpr_congr s₀ c f hpsWk hfields) hihs
    have ⟨_, hpi⟩ := TeleWFR.pi_instL_substN_congr hB.quotRegular hB.params
      (hB.ordinaryTeleAux s₀ c (ι.ctors s₀ c).nfields le_rfl)
      ls (Inductive.paramSubstEq hps) hrec
    exact TypeEqR.ofDefEq <| by
      simpa [Env.allCaseFnType, Inductive.caseFnType, Inductive.caseTele, Ctor.fieldTele,
        Ctx.pi, Tele.foldr_append]
  | inr a =>
    have hcaseType := hB.auxCaseType_congr a c hΓ hps hms
    rw [Env.allCaseTele, ← Tele.append_assoc] at hcaseType
    have ⟨u, hihs⟩ := Ctx.pi_ofTypes_congrR
      (fun f => hB.auxIhType_congr a c f hΓ hps hms) hcaseType
    -- Now fold the container's field telescope (`ordinary ++ recursive`) by unpacking `castEnd`
    let I := (E.get η).block
    let aux := I.auxSorts a
    let I_a := (E.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    have hB_a := hB.auxInductiveWF a
    have haux := aux.ctorArity_eq c
    have hauxPs := fun q => hB.auxParams_congr a q hps
    have hfold : ∀ {no nr : Nat}
        (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
        (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
        (body₁ body₂ : Expr ζ ℓ (n + no + nr)),
        E[Γ ++ Tele.castEnd (by dsimp only; omega)
          ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps₁))] ⊢[K] body₁ ≡ body₂ : .sort u →
        E[Γ] ⊢[K] Ctx.pi body₁ (Tele.castEnd (by dsimp only; omega)
            ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
              (I.auxParams η a ls ps₁))) ≡
          Ctx.pi body₂ (Tele.castEnd (by dsimp only; omega)
            ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
              (I.auxParams η a ls ps₂))) typ := by
      rintro _ _ rfl rfl body₁ body₂ hbody
      rw [Tele.castEnd_rfl] at hbody
      rw [Tele.castEnd_rfl, Tele.castEnd_rfl]
      have hpsWk (q) : E[Γ ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls ps₁)] ⊢[K]
          (I.auxParams η a ls ps₁ q).wkN _ ≡ (I.auxParams η a ls ps₂ q).wkN _ :
          I_a.paramType (I.auxLevels a ls) (fun i => (I.auxParams η a ls ps₁ i).wkN _) q := by
        simpa using (hauxPs q).wkN (Δ := (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls ps₁))
      have hfields (f) : E[Γ ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls ps₁)] ⊢[K]
          Expr.boundVars n _ 0 f :
          (((I_a.ctors aux.sort c').ordinary f).type{I.auxLevels a ls}).subst
            (Fin.append (fun q => (I.auxParams η a ls ps₁ q).wkN _)
              fun previous => Expr.boundVars n _ 0 (previous.castLE f.isLt.le)) := by
        have hv := hB_a.boundOrdinarySubstWF aux.sort c' (fun q => (hauxPs q).left)
          (Fin.natAdd aux.containerSig.nparams f)
        rw [Ctx.get_subst _ _ _ _ (by simp [aux, I]) rfl, ← Ctx.entry_instL] at hv
        have hb : aux.containerSig.nparams ≤ (Fin.natAdd aux.containerSig.nparams f).val := by simp
        rw [Ctx.entry_append_right I_a.params _ (by omega) hb (by simp [aux, I])] at hv
        dsimp only [aux, I, I_a] at hv ⊢
        simpa using hv
      rw [Ctor.fieldTele, ← Tele.append_assoc] at hbody
      have ⟨v, hrec⟩ := Ctx.pi_ofTypes_congrR
        (fun f => hB_a.recursiveFieldExpr_congr aux.sort c' f hpsWk hfields) hbody
      have ⟨_, hpi⟩ := TeleWFR.pi_instL_substN_congr hB.quotRegular hB_a.params
        (hB_a.ordinaryTeleAux aux.sort c' _ le_rfl)
        (I.auxLevels a ls) (Inductive.paramSubstEq hauxPs) hrec
      exact TypeEqR.ofDefEq <| by
        simpa [Ctor.fieldTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
          Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux,
          Ctor.recursiveFieldExpr, Ctx.pi, Tele.foldr_append] using hpi
    unfold Env.allCaseFnType Env.allCaseTele Env.allFieldTele Env.allIhTele Ctx.pi
    dsimp only
    rw [Tele.foldr_append, Tele.foldr_append]
    exact hfold haux.1 haux.2 _ _ hihs

theorem allCaseFnType_conv (hB : InductiveWF E η K) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    {mins₁ mins₂ : Expr ζ ℓ n} :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    E[Γ] ⊢[K] mins₁ ≡ mins₂ : E.allCaseFnType η ls ps₁ ms₁ s c →
    (hcK : K.allow η .ctorDF := by trivial) →
    E[Γ] ⊢[K] mins₂ : E.allCaseFnType η ls ps₂ ms₂ s c :=
  fun hΓ hps hms hmin hcK => (hB.allCaseFnType_congr s c hΓ hps hms hcK).conv hmin.right

/-! ### Unified Recursor Telescope `allRecrTele` -/

theorem allRecrTele (hB : InductiveWF E η K) (s : ι.SortIdx) (hcK : K.allow η .ctorDF := by trivial) :
    TeleWFR E K (fun _ => True) .nil (E.allRecrTele η s ls l) := by
  have hpsTele : TeleWFR E K (fun _ => True) .nil (E.get η).block.params{ls} := by
    simpa using hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓparams : E[(E.get η).block.params{ls}] ⊢[K] ok := by
    simpa using hpsTele.appendCtxWF .nil
  have hparamVars (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls}] ⊢[K] Expr.var p :
        (E.get η).block.paramType ls Expr.var p := by
    simpa using hΓparams.var p
  have hms₁ : TeleWFR E K (fun _ => True) (E.get η).block.params{ls}
      (E.primaryMotiveBinders η ls l) := by
    apply TeleWFR.ofTypes
    intro s₀
    have ⟨v, ht⟩ := Ctx.pi_isTypeR ((hB.allMotiveTele (.inl s₀) hΓparams hparamVars).appendCtxWF hΓparams)
      (DefeqR.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓms₁ := hms₁.appendCtxWF hΓparams
  have hparamMs₁ (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l] ⊢[K]
        Expr.var (p.castAdd ι.nsorts) :
        (E.get η).block.paramType ls (fun p => Expr.var (p.castAdd ι.nsorts)) p := by
    simpa using (hparamVars p).wkN (Δ := E.primaryMotiveBinders η ls l)
  have hms₂ : TeleWFR E K (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l)
      (E.auxMotiveBinders η ls l) := by
    apply TeleWFR.ofTypes
    intro a
    have ⟨v, ht⟩ := Ctx.pi_isTypeR ((hB.allMotiveTele (.inr a) hΓms₁ hparamMs₁).appendCtxWF hΓms₁)
      (DefeqR.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓmotives := hms₂.appendCtxWF hΓms₁
  have hparamMotives (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢[K]
        Expr.var ((p.castAdd ι.nsorts).castAdd ι.nnested) :
        (E.get η).block.paramType ls
          (fun p => Expr.var ((p.castAdd ι.nsorts).castAdd ι.nnested)) p := by
    simpa using (hparamMs₁ p).wkN (Δ := E.auxMotiveBinders η ls l)
  have hmotiveVars (t : ι.SortIdx) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢[K]
        (match t with
          | .inl s₀ => Expr.var ((s₀.natAdd ι.nparams).castAdd ι.nnested)
          | .inr a => Expr.var (a.natAdd (ι.nparams + ι.nsorts))) :
        E.allMotiveType η ls (fun p => Expr.var ((p.castAdd ι.nsorts).castAdd ι.nnested)) l t := by
    cases t with
    | inl s₀ =>
      have hv := (hΓms₁.var (Fin.natAdd ι.nparams s₀)).wkN (Δ := E.auxMotiveBinders η ls l)
      simpa [Env.primaryMotiveBinders] using hv
    | inr a =>
      have hv := hΓmotives.var (Fin.natAdd (ι.nparams + ι.nsorts) a)
      simpa [Env.auxMotiveBinders] using hv
  have hmins₁ : TeleWFR E K (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l)
      (E.primaryCaseBinders η ls) := by
    apply TeleWFR.ofTypes
    intro tag
    obtain ⟨⟨s₀, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.nctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    have ⟨v, ht⟩ := (hB.allCaseFnType_congr (.inl s₀) c hΓmotives hparamMotives hmotiveVars hcK).left
    rw [Fin.decodeSigma_encodeSigma]
    exact ⟨v, trivial, ht⟩
  have hΓcases₁ := hmins₁.appendCtxWF hΓmotives
  have hparamCases₁ (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ E.primaryCaseBinders η ls] ⊢[K]
        Expr.var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)) :
        (E.get η).block.paramType ls
          (fun p => Expr.var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) p := by
    simpa using (hparamMotives p).wkN (Δ := E.primaryCaseBinders η ls)
  have hmotiveCases₁ (t : ι.SortIdx) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ E.primaryCaseBinders η ls] ⊢[K]
        (match t with
          | .inl s₀ => Expr.var (((s₀.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
          | .inr a => Expr.var ((a.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors))) :
        E.allMotiveType η ls
          (fun p => Expr.var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) l t := by
    have h := (hmotiveVars t).wkN (Δ := E.primaryCaseBinders η ls)
    cases t <;> simpa using h
  have hmins₂ : TeleWFR E K (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ E.primaryCaseBinders η ls)
      (E.auxCaseBinders η ls) := by
    apply TeleWFR.ofTypes
    intro tag
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.auxNctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    have ⟨v, ht⟩ := (hB.allCaseFnType_congr (.inr a) c hΓcases₁ hparamCases₁ hmotiveCases₁ hcK).left
    rw [Fin.decodeSigma_encodeSigma]
    exact ⟨v, trivial, ht⟩
  have hΓcases := hmins₂.appendCtxWF hΓcases₁
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  have hparamCases (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ E.primaryCaseBinders η ls ++ E.auxCaseBinders η ls] ⊢[K]
        ps p : (E.get η).block.paramType ls ps p := by
    simpa [ps, Fin.castAdd, Fin.castLE] using (hparamCases₁ p).wkN (Δ := E.auxCaseBinders η ls)
  have his := hB.allIndexTele s hparamCases
  have hΓindices := his.appendCtxWF hΓcases
  have hparamIndices (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ E.primaryCaseBinders η ls ++ E.auxCaseBinders η ls ++
          E.allIndexTele η ls s ps] ⊢[K] (ps p).wkN (ι.allNindices s) :
        (E.get η).block.paramType ls (fun p => (ps p).wkN (ι.allNindices s)) p := by
    simpa using (hparamCases p).wkN
  have hindexVars (i : Fin (ι.allNindices s)) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ E.primaryCaseBinders η ls ++ E.auxCaseBinders η ls ++
          E.allIndexTele η ls s ps] ⊢[K] Expr.var ⟨ι.casesEnd + i.val, by omega⟩ :
        E.allIndexType η ls s (fun p => (ps p).wkN (ι.allNindices s))
          (fun i => Expr.var ⟨ι.casesEnd + i.val, by omega⟩) i := by
    have hv := hΓindices.var (Fin.natAdd ι.casesEnd i)
    rw [Env.allIndexTele_get] at hv
    simpa [Fin.natAdd] using hv
  have hmaj := hB.sortType_congr s hparamIndices hindexVars
  have h1 := hpsTele.append (by simpa using hms₁)
  have h2 := h1.append (by simpa using hms₂)
  have h3 := h2.append (by simpa using hmins₁)
  have h4 := h3.append (by simpa using hmins₂)
  have h5 := h4.append (by simpa using his)
  exact .snoc h5 ⟨E.viewLevel η ls s, trivial, by simpa [ps] using hmaj⟩

/-! ### Primary `iota` Formation (Lemma 3.3(3)) -/

theorem iotaLhs_hasType (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hallowed : (E.get η).block.RecAllowed ls l) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    (∀ f, E[Γ] ⊢[K] fds f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢[K] recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps
        (Fin.append ps fds)) →
    E[Γ] ⊢[K] Fin.append ps fds ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} →
    E[Γ] ⊢[K] (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort l →
    (hcK : K.allow η .ctorDF := by trivial) → (hrK : K.allow η .recrDF := by trivial) →
    E[Γ] ⊢[K] (E.get η).block.iotaLhs η ls l ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds := by
  intro hΓ hps hms hmins hfields hrecFields hσ hresult hcK hrK
  have his := fun i => hB.targetIndex s c i hσ
  have hmaj := DefeqR.ctorDF (hK := hcK) hps hfields hrecFields
    (fun f => hB.ordinaryFieldExpr s c f hps hfields)
    (fun f => (hB.recursiveFieldExpr s c f hΓ hps hfields).choose_spec)
    (DefeqR.indDF (hK := hB.indDF_allow) hps his)
  exact .recrDF (hK := hrK) hallowed hps hms hmins his hmaj hresult

theorem iotaRhs_hasType (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hallowed : (E.get η).block.RecAllowed ls l) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    (∀ f, E[Γ] ⊢[K] fds f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢[K] recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps
        (Fin.append ps fds)) →
    (hcK : K.allow η .ctorDF := by trivial) → (hrK : K.allow η .recrDF := by trivial) →
    E[Γ] ⊢[K] (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds := by
  intro hΓ hps hms hmins hfields hrecFields hcK hrK
  have hfn : E.allCaseFnType η ls ps ms (.inl s) c =
      Ctx.pi (Ctx.pi (Ctx.pi ((E.get η).block.caseType η ls ps ms s c)
          (((E.get η).block.ctors s c).ihTele η ls ps ms))
        (((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0)))
        (((E.get η).block.ctors s c).ordinaryFieldTele η ls ps) := by
    unfold Env.allCaseFnType Env.allCaseTele Env.allFieldTele Env.allIhTele Env.allCaseType
      Ctor.fieldTele Ctx.pi
    rw [Tele.foldr_append, Tele.foldr_append]
  have hΔord := hB.ordinaryFieldTele s c hps
  have hΓord := hΔord.appendCtxWF hΓ
  have hΔrec : TeleWFR E K (fun _ => True)
      (Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps)
      (((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
        (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0)) :=
    TeleWFR.ofTypes fun f =>
      let ⟨u, ht⟩ := hB.recursiveFieldType s c f hΓ hps
      ⟨u, trivial, ht⟩
  have hΓrec := hΔrec.appendCtxWF hΓord
  have hΔih : TeleWFR E K (fun _ => True)
      (Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps ++
        ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0))
      (((E.get η).block.ctors s c).ihTele η ls ps ms) := by
    have h := hB.primaryIhTele s c hΓ hps hms
    rwa [show Γ ++ ((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps =
      Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps ++
        ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) from (Tele.append_assoc _ _ _).symm] at h
  have hΓcase := hΔih.appendCtxWF hΓrec
  have hcaseType : E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps ++
        ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) ++
        ((E.get η).block.ctors s c).ihTele η ls ps ms] ⊢[K]
      (E.get η).block.caseType η ls ps ms s c : .sort l := by
    have h := hB.primaryCaseType_congr s c ((hB.allCaseTele (.inl s) c hΓ hps hms).appendCtxWF hΓ)
      (caseParams_congr s c · hps) (caseMotives_congr s c (.inl s) hms)
      (hB.caseOrdinary_typed s c · hps) (hB.caseRecursive_typed s c · hΓ hps) hcK
    rwa [show Γ ++ E.allCaseTele η ls ps ms (.inl s) c =
      Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps ++
        ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) ++
        ((E.get η).block.ctors s c).ihTele η ls ps ms by
      unfold Env.allCaseTele Env.allFieldTele Env.allIhTele Ctor.fieldTele
      simp [Tele.append_assoc]] at h
  have htA : E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps] ⊢[K]
      Ctx.pi (Ctx.pi ((E.get η).block.caseType η ls ps ms s c)
          (((E.get η).block.ctors s c).ihTele η ls ps ms))
        (((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0)) typ := by
    have h := Ctx.pi_isTypeR
      (Δ := ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
        (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0) ++
          ((E.get η).block.ctors s c).ihTele η ls ps ms)
      (by rw [← Tele.append_assoc]; exact hΓcase)
      (by rw [← Tele.append_assoc]; exact hcaseType)
    unfold Ctx.pi at h ⊢
    rwa [Tele.foldr_append] at h
  have hxsA : ∀ p : Fin (ι.ctors s c).nfields, E[Γ] ⊢[K] fds p :
      ((((E.get η).block.ctors s c).ordinaryFieldTele η ls ps).entry
        (by omega) (by omega)).subst
        (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous =>
          fds (previous.castLE p.isLt.le)) := by
    intro p
    rw [Ctor.ordinaryFieldTele]
    simpa [Expr.boundVars] using hfields p
  have hA := Ctx.pi_applyFamilyR hB.quotRegular (P := fun _ => True) hΓ hΔord htA hxsA (hfn ▸ hmins (.inl s) c)
  have hΔrecSubst : Ctx.substN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields
      (((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
        (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0)) =
      ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls ps fds := by
    simp [Expr.boundVars]
  rw [Ctx.pi_subst, hΔrecSubst] at hA
  have hσA : E[Γ] ⊢[K] Fin.append Subst.id fds ⊣
      Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps :=
    SubstWFR.append (fun v => by rw [Expr.subst_id]; exact hΓ.var v) hxsA
  have hΔrecWF : TeleWFR E K (fun _ => True) Γ
      (((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls ps fds) := by
    have h := hΔrec.substitution hσA; rwa [hΔrecSubst] at h
  have hσAlift : E[Γ ++ ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls ps fds] ⊢[K]
      Subst.liftN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields ⊣
      Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps ++
        ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) := by
    have h := SubstWFR.liftN hΔrec hσA; rwa [hΔrecSubst] at h
  have htB : E[Γ ++ ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls ps fds] ⊢[K]
      (Ctx.pi ((E.get η).block.caseType η ls ps ms s c)
        (((E.get η).block.ctors s c).ihTele η ls ps ms)).subst
        (Subst.liftN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields) typ :=
    have ⟨u, h⟩ := Ctx.pi_isTypeR hΓcase hcaseType
    ⟨u, h.substitution hσAlift⟩
  have hxsB : ∀ f : Fin (ι.ctors s c).nrecFields, E[Γ] ⊢[K] recFds f :
      ((((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls ps fds).entry
        (by omega) (by omega)).subst
        (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous =>
          recFds (previous.castLE f.isLt.le)) := by
    intro f
    rw [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
      Expr.wkN_subst_append, Expr.subst_id]
    exact hrecFields f
  have hB' := Ctx.pi_applyFamilyR hB.quotRegular (P := fun _ => True) hΓ hΔrecWF htB hxsB hA
  rw [Expr.subst_subst, Subst.liftN_comp_append, Subst.comp_id, Ctx.pi_subst] at hB'
  have hxsB' : ∀ f : Fin (ι.ctors s c).nrecFields, E[Γ] ⊢[K] recFds f :
      ((((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
        (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0)).entry
        (by omega) (by omega)).subst
        (Fin.append (Fin.append Subst.id fds) fun previous =>
          recFds (previous.castLE f.isLt.le)) := by
    intro f
    rw [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
      Expr.wkN_subst_append]
    simpa [Expr.boundVars] using hrecFields f
  have hσAB : E[Γ] ⊢[K] Fin.append (Fin.append Subst.id fds) recFds ⊣
      Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps ++
        ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) :=
    SubstWFR.append hσA hxsB'
  have hxsC : ∀ f : Fin (ι.ctors s c).nrecFields, E[Γ] ⊢[K]
      (E.get η).block.iotaIHs η ls l ps ms mins s c fds recFds f :
      ((Ctx.substN (Fin.append (Fin.append Subst.id fds) recFds) (ι.ctors s c).nrecFields
            (((E.get η).block.ctors s c).ihTele η ls ps ms)).entry
        (by omega) (by omega)).subst
        (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous =>
          (E.get η).block.iotaIHs η ls l ps ms mins s c fds recFds
            (previous.castLE f.isLt.le)) := by
    intro f
    rw [Ctx.entry_substN _ _ _ f.val (by omega) (by omega) (by omega) (by omega), Ctor.ihTele,
      Ctx.entry_ofTypes, Ctor.ihType]
    simpa [Inductive.iotaIHs, Ctor.iotaIH, Ctor.ihTypeWith, CtorSig.fieldParams,
      CtorSig.fieldOrdinary, CtorSig.fieldRecursive] using
      hB.recField_iotaIH s c f hallowed (by simp) hΓ hps hms hmins
        (Ctor.forall_ordinarySubst le_rfl hps hfields) (hrecFields f) hrK
  have hC := Ctx.pi_applyFamilyR hB.quotRegular (P := fun _ => True) hΓ (hΔih.substitution hσAB)
    ⟨l, hcaseType.substitution (SubstWFR.liftN hΔih hσAB)⟩ hxsC hB'
  simp at hC
  change E[Γ] ⊢[K] (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds :
    ((E.get η).block.caseType η ls ps ms s c).subst
      ((ι.ctors s c).caseSubst fds recFds
        ((E.get η).block.iotaIHs η ls l ps ms mins s c fds recFds)) at hC
  simpa! [Inductive.caseType, Inductive.iotaType] using hC

/-! ### Auxiliary `auxIota` Formation (Lemma 3.3(3)) -/

theorem auxIotaType_isType (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n} :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢[K] ms (.inr a) : E.allMotiveType η ls ps l (.inr a) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] fds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
            fds (previous.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] recFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
          (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) →
    E[Γ] ⊢[K] E.auxIotaType η ls ps ms a c fds recFds : .sort l := by
  intro hΓ hps hm hfields hrecFields
  have hB_a := hB.auxInductiveWF a
  let I := (E.get η).block
  let aux := I.auxSorts a
  let c' := c.cast aux.nctors_eq.symm
  have hauxPs := (hB.auxParams_typed a · hps)
  have hauxOrd := fun f => hfields (Fin.cast (aux.ctorArity_eq c).1 f)
  have hauxRec := fun f => hrecFields (Fin.cast (aux.ctorArity_eq c).2 f)
  have his : ∀ i, E[Γ] ⊢[K] E.allTargetIndex η ls ps (.inr a) c fds i :
      E.allIndexType η ls (.inr a) ps (E.allTargetIndex η ls ps (.inr a) c fds) i := by
    intro i
    simpa [Env.allTargetIndex, Env.allIndexType] using
      hB_a.targetIndex_congr aux.sort c' (i.cast aux.nindices_eq.symm)
        hauxPs (fun f => by simpa using hauxOrd f)
  have htarget := DefeqR.indDF (hK := hB.aux_allow a .indDF) hauxPs fun i => by
    simpa [Env.allTargetIndex, Env.allIndexType] using his (i.cast aux.nindices_eq)
  have hmaj : E[Γ] ⊢[K] I.auxCtorTerm η ls ps a c fds recFds :
      I.sortType η (.inr a) ls ps (E.allTargetIndex η ls ps (.inr a) c fds) := by
    simpa [Inductive.auxCtorTerm, Inductive.sortType, Env.allTargetIndex] using
      DefeqR.ctorDF (hK := hB.aux_allow a .ctorDF) hauxPs (fun f => by simpa using hauxOrd f)
        (fun f => by simpa using hauxRec f)
        (fun f => hB_a.ordinaryFieldExpr aux.sort c' f hauxPs (fun g => by simpa using hauxOrd g))
        (fun f => (hB_a.recursiveFieldExpr aux.sort c' f hΓ hauxPs (fun g => by simpa using hauxOrd g)).choose_spec)
        htarget
  exact hB.motiveResult_congr (.inr a) hΓ hps hm his hmaj

theorem auxIotaLhs_hasType (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (hallowed : (E.get η).block.RecAllowed ls l) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] fds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
            fds (previous.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] recFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
          (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) →
    (hrK : K.allow η .recrDF := by trivial) →
    E[Γ] ⊢[K] E.auxIotaLhs η ls l ps ms mins a c fds recFds :
      E.auxIotaType η ls ps ms a c fds recFds := by
  intro hΓ hps hms hmins hfields hrecFields hrK
  have hB_a := hB.auxInductiveWF a
  let I := (E.get η).block
  let aux := I.auxSorts a
  let c' := c.cast aux.nctors_eq.symm
  have hauxPs := (hB.auxParams_typed a · hps)
  have hauxOrd := fun f => hfields (Fin.cast (aux.ctorArity_eq c).1 f)
  have hauxRec := fun f => hrecFields (Fin.cast (aux.ctorArity_eq c).2 f)
  have his : ∀ i, E[Γ] ⊢[K] E.allTargetIndex η ls ps (.inr a) c fds i :
      E.allIndexType η ls (.inr a) ps (E.allTargetIndex η ls ps (.inr a) c fds) i := by
    intro i
    simpa [Env.allTargetIndex, Env.allIndexType] using
      hB_a.targetIndex_congr aux.sort c' (i.cast aux.nindices_eq.symm)
        hauxPs (fun f => by simpa using hauxOrd f)
  have htarget := DefeqR.indDF (hK := hB.aux_allow a .indDF) hauxPs fun i => by
    simpa [Env.allTargetIndex, Env.allIndexType] using his (i.cast aux.nindices_eq)
  have hmaj : E[Γ] ⊢[K] I.auxCtorTerm η ls ps a c fds recFds :
      I.sortType η (.inr a) ls ps (E.allTargetIndex η ls ps (.inr a) c fds) := by
    simpa [Inductive.auxCtorTerm, Inductive.sortType, Env.allTargetIndex] using
      DefeqR.ctorDF (hK := hB.aux_allow a .ctorDF) hauxPs (fun f => by simpa using hauxOrd f)
        (fun f => by simpa using hauxRec f)
        (fun f => hB_a.ordinaryFieldExpr aux.sort c' f hauxPs (fun g => by simpa using hauxOrd g))
        (fun f => (hB_a.recursiveFieldExpr aux.sort c' f hΓ hauxPs (fun g => by simpa using hauxOrd g)).choose_spec)
        htarget
  exact .recrDF (hK := hrK) hallowed hps hms hmins his hmaj
    (hB.auxIotaType_isType a c hΓ hps (hms (.inr a)) hfields hrecFields)

theorem auxIotaRhs_hasType (hB : InductiveWF E η K) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (hallowed : (E.get η).block.RecAllowed ls l) :
    E[Γ] ⊢[K] ok →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps l t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] fds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
            fds (previous.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E[Γ] ⊢[K] recFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
          (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) →
    (hrK : K.allow η .recrDF := by trivial) →
    E[Γ] ⊢[K] (E.get η).block.auxIotaRhs η ls l ps ms mins a c fds recFds :
      E.auxIotaType η ls ps ms a c fds recFds := by
  intro hΓ hps hms hmins hfields hrecFields hrK
  let I := (E.get η).block
  let aux := I.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let asig := ι.auxCtors a c
  have hB_a := hB.auxInductiveWF a
  have haux := aux.ctorArity_eq c
  have hcaseType : E[Γ ++ E.allFieldTele η ls ps (.inr a) c ++
      ((I.auxSorts a).ctors c).ihTypesTele η ls ps ms] ⊢[K]
      E.allCaseType η ls ps ms (.inr a) c : .sort l := by
    have h := hB.auxCaseType_congr a c hΓ hps hms
    rwa [Env.allCaseTele, ← Tele.append_assoc] at h
  have hΔih : TeleWFR E K (fun _ => True)
      (Γ ++ E.allFieldTele η ls ps (.inr a) c)
      (((I.auxSorts a).ctors c).ihTypesTele η ls ps ms) :=
    hB.auxIhTele a c hΓ hps hms
  have hΓih := hΔih.appendCtxWF ((hB.allFieldTele (.inr a) c hΓ hps).appendCtxWF hΓ)
  -- Apply `mins (.inr a) c` across the field telescope (unpacking `castEnd`) and then across `ihTypesTele`
  have hB' : E[Γ] ⊢[K] ((mins (.inr a) c).apps fds).apps recFds :
      (Ctx.pi (E.allCaseType η ls ps ms (.inr a) c)
        (((I.auxSorts a).ctors c).ihTypesTele η ls ps ms)).subst
        (Fin.append (Fin.append Subst.id fds) recFds) ∧
      E[Γ] ⊢[K] Fin.append (Fin.append Subst.id fds) recFds ⊣
        Γ ++ E.allFieldTele η ls ps (.inr a) c := by
    have hauxPs := (hB.auxParams_typed a · hps)
    have hstep : ∀ {no nr : Nat}
        (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
        (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
        (fds : Fin no → Expr ζ ℓ n) (recFds : Fin nr → Expr ζ ℓ n)
        (body : Expr ζ ℓ (n + no + nr)),
        (∀ f : Fin no, E[Γ] ⊢[K] fds f :
          ((I_a.ctors aux.sort c').ordinary (f.cast ho.symm)).type{I.auxLevels a ls}.subst
            (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
              fds (previous.castLE f.isLt.le))) →
        (∀ f : Fin nr, E[Γ] ⊢[K] recFds f :
          ((I_a.ctors aux.sort c').recursive (f.cast hr.symm)).instantiatedType
            I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
            (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast ho))) →
        E[Γ ++ Tele.castEnd (by dsimp only; omega)
          ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps))] ⊢[K] body typ →
        E[Γ] ⊢[K] mins (.inr a) c :
          Ctx.pi body (Tele.castEnd (by dsimp only; omega)
            ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
              (I.auxParams η a ls ps))) →
        E[Γ] ⊢[K] ((mins (.inr a) c).apps fds).apps recFds :
            body.subst (Fin.append (Fin.append Subst.id fds) recFds) ∧
          E[Γ] ⊢[K] Fin.append (Fin.append Subst.id fds) recFds ⊣
            Γ ++ Tele.castEnd (by dsimp only; omega)
              ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
                (I.auxParams η a ls ps)) := by
      rintro _ _ rfl rfl fds recFds body hf hrf hbody hmin
      rw [Tele.castEnd_rfl] at hbody hmin ⊢
      have hΔord := hB_a.ordinaryFieldTele aux.sort c' hauxPs
      have hΔrec : TeleWFR E K (fun _ => True)
          (Γ ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps))
          ((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (fun i => (I.auxParams η a ls ps i).wkN _)
            (Expr.boundVars n _ 0)) :=
        TeleWFR.ofTypes fun f =>
          let ⟨u, ht⟩ := hB_a.recursiveFieldType aux.sort c' f hΓ hauxPs
          ⟨u, trivial, ht⟩
      have hΓrec := hΔrec.appendCtxWF (hΔord.appendCtxWF hΓ)
      have hxsA : ∀ p, E[Γ] ⊢[K] fds p :
          (((I_a.ctors aux.sort c').ordinaryFieldTele aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps)).entry (by omega) (by omega)).subst
            (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous => fds (previous.castLE p.isLt.le)) := by
        intro p
        rw [Ctor.ordinaryFieldTele]
        simpa [Expr.boundVars] using hf p
      have htA : E[Γ ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps)] ⊢[K]
          Ctx.pi body ((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (fun i => (I.auxParams η a ls ps i).wkN _) (Expr.boundVars n _ 0)) typ := by
        have ⟨u, hbu⟩ := hbody
        exact Ctx.pi_isTypeR hΓrec (by rwa [Ctor.fieldTele, ← Tele.append_assoc] at hbu)
      have hmin' : E[Γ] ⊢[K] mins (.inr a) c :
          Ctx.pi (Ctx.pi body ((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head
              (I.auxLevels a ls) (fun i => (I.auxParams η a ls ps i).wkN _) (Expr.boundVars n _ 0)))
            ((I_a.ctors aux.sort c').ordinaryFieldTele aux.head (I.auxLevels a ls)
              (I.auxParams η a ls ps)) := by
        simpa [Ctor.fieldTele, Ctx.pi, Tele.foldr_append] using hmin
      have hA := Ctx.pi_applyFamilyR hB.quotRegular (P := fun _ => True) hΓ hΔord htA hxsA hmin'
      have hΔrecSubst : Ctx.substN (Fin.append Subst.id fds) _
          ((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (fun i => (I.auxParams η a ls ps i).wkN _) (Expr.boundVars n _ 0)) =
          (I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps) fds := by
        simp [Ctor.recursiveFieldTele, Expr.boundVars]
        rfl
      rw [Ctx.pi_subst, hΔrecSubst] at hA
      have hσA : E[Γ] ⊢[K] Fin.append Subst.id fds ⊣
          Γ ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps) :=
        SubstWFR.append (fun v => by rw [Expr.subst_id]; exact hΓ.var v) hxsA
      have hΔrecWF : TeleWFR E K (fun _ => True) Γ
          ((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps) fds) := by
        have h := hΔrec.substitution hσA; rwa [hΔrecSubst] at h
      have hσAlift : E[Γ ++ (I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps) fds] ⊢[K]
          Subst.liftN (Fin.append Subst.id fds) _ ⊣
          Γ ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps) ++
          (I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (fun i => (I.auxParams η a ls ps i).wkN _) (Expr.boundVars n _ 0) := by
        have h := SubstWFR.liftN hΔrec hσA; rwa [hΔrecSubst] at h
      have htB : E[Γ ++ (I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps) fds] ⊢[K]
          body.subst (Subst.liftN (Fin.append Subst.id fds) _) typ := by
        have ⟨u, hbu⟩ := hbody
        rw [Ctor.fieldTele, ← Tele.append_assoc] at hbu
        exact ⟨u, hbu.substitution hσAlift⟩
      have hxsB : ∀ f, E[Γ] ⊢[K] recFds f :
          (((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps) fds).entry (by omega) (by omega)).subst
            (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous => recFds (previous.castLE f.isLt.le)) := by
        intro f
        rw [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
          Expr.wkN_subst_append, Expr.subst_id]
        exact hrf f
      have hB1 := Ctx.pi_applyFamilyR hB.quotRegular (P := fun _ => True) hΓ hΔrecWF htB hxsB hA
      rw [Expr.subst_subst, Subst.liftN_comp_append, Subst.comp_id] at hB1
      have hxsB' : ∀ f, E[Γ] ⊢[K] recFds f :
          (((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
            (fun i => (I.auxParams η a ls ps i).wkN _) (Expr.boundVars n _ 0)).entry
            (by omega) (by omega)).subst
            (Fin.append (Fin.append Subst.id fds) fun previous => recFds (previous.castLE f.isLt.le)) := by
        intro f
        rw [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
          Expr.wkN_subst_append]
        simpa [Expr.boundVars] using hrf f
      refine ⟨hB1, ?_⟩
      rw [Ctor.fieldTele, ← Tele.append_assoc]
      exact SubstWFR.append hσA hxsB'
    have hbodyTy : E[Γ ++ E.allFieldTele η ls ps (.inr a) c] ⊢[K]
        Ctx.pi (E.allCaseType η ls ps ms (.inr a) c)
          (((I.auxSorts a).ctors c).ihTypesTele η ls ps ms) typ :=
      Ctx.pi_isTypeR hΓih hcaseType
    have hmin' : E[Γ] ⊢[K] mins (.inr a) c :
        Ctx.pi (Ctx.pi (E.allCaseType η ls ps ms (.inr a) c)
          (((I.auxSorts a).ctors c).ihTypesTele η ls ps ms))
          (E.allFieldTele η ls ps (.inr a) c) := by
      simpa [Env.allCaseFnType, Env.allCaseTele, Env.allIhTele, Ctx.pi, Tele.foldr_append] using
        hmins (.inr a) c
    exact hstep haux.1 haux.2 fds recFds _ hfields hrecFields hbodyTy hmin'
  have ⟨hB1, hσAB⟩ := hB'
  rw [Ctx.pi_subst] at hB1
  have hxsC : ∀ f : Fin asig.nIhs, E[Γ] ⊢[K]
      I.auxIotaIHs η ls l ps ms mins a c fds recFds f :
      ((Ctx.substN (Fin.append (Fin.append Subst.id fds) recFds) asig.nIhs
            (((I.auxSorts a).ctors c).ihTypesTele η ls ps ms)).entry
        (by omega) (by omega)).subst
        (Fin.append (Subst.id : Subst ζ ℓ n n) fun previous =>
          I.auxIotaIHs η ls l ps ms mins a c fds recFds (previous.castLE f.isLt.le)) := by
    intro f
    rw [Ctx.entry_substN _ _ _ f.val (by omega) (by omega) (by omega) (by omega),
      AuxCtor.ihTypesTele, Ctx.entry_ofTypes, AuxCtor.ihType]
    simpa [Inductive.auxIotaIHs, AuxCtor.ihTypeWith_subst, AuxCtorSig.fieldParams,
      AuxCtorSig.fieldOrdinary, AuxCtorSig.fieldRecursive, Expr.wkN_subst_append] using
      hB.auxCtor_iotaIH a c hallowed f hΓ hps hms hmins hfields hrecFields hrK
  have hC := Ctx.pi_applyFamilyR hB.quotRegular (P := fun _ => True) hΓ (hΔih.substitution hσAB)
    ⟨l, hcaseType.substitution (SubstWFR.liftN hΔih hσAB)⟩ hxsC hB1
  simp at hC
  let σ_case : Subst ζ ℓ (n + asig.ctorNfields + asig.ctorNrecFields + asig.nIhs) n :=
    asig.caseSubst fds recFds (I.auxIotaIHs η ls l ps ms mins a c fds recFds)
  have hwk_case (e : Expr ζ ℓ n) :
      (((e.wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields).wkN
        (ι.auxCtors a c).nIhs).subst σ_case = e := by
    dsimp only [σ_case, AuxCtorSig.caseSubst, asig]
    rw [Expr.wkN_subst_append, Expr.wkN_subst_append, Expr.wkN_subst_append, Expr.subst_id]
  have hord_case (f : Fin (ι.auxCtors a c).ctorNfields) :
      ((ι.auxCtors a c).caseOrdinary f).subst σ_case = fds f := by
    dsimp only [σ_case, AuxCtorSig.caseSubst, AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary,
      Expr.boundVars, asig]
    rw [Expr.wkN_subst_append, Expr.wkN_subst_append]
    change (Fin.append Subst.id fds) (Fin.natAdd n f) = fds f
    rw [Fin.append_right]
  have hrec_case (f : Fin (ι.auxCtors a c).ctorNrecFields) :
      ((ι.auxCtors a c).caseRecursive f).subst σ_case = recFds f := by
    dsimp only [σ_case, AuxCtorSig.caseSubst, AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive,
      Expr.boundVars, asig]
    rw [Expr.wkN_subst_append]
    change (Fin.append (Fin.append Subst.id fds) recFds) (Fin.natAdd (n + _) f) = recFds f
    rw [Fin.append_right]
  change E[Γ] ⊢[K] I.auxIotaRhs η ls l ps ms mins a c fds recFds :
    (E.allCaseType η ls ps ms (.inr a) c).subst σ_case at hC
  have hty_eq : (E.allCaseType η ls ps ms (.inr a) c).subst σ_case =
      E.auxIotaType η ls ps ms a c fds recFds := by
    dsimp only [Env.allCaseType, Env.auxIotaType]
    simp only [Inductive.motiveResult_subst, Env.allTargetIndex_subst, Inductive.auxCtorTerm_subst,
      AuxCtorSig.caseParams, AuxCtorSig.fieldParams, hwk_case, hord_case, hrec_case]
  rw [hty_eq] at hC
  exact hC

end InductiveWF

/-! ### `ctorTypeFn`, Pure `InductiveBlockWF` Helpers & `DefeqR.nullaryCtor` -/

def Inductive.ctorTypeFn (I : Inductive ζ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Expr ζ ι.nlevels 0 :=
  I.params.lam ((I.ctors s c).ordinaryTele.pi (.sort I.level))

@[simp] theorem Inductive.ctorTypeFn_map (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.ctorTypeFn s c).map pre = (I.map pre).ctorTypeFn s c := by
  simp! [ctorTypeFn, map]

theorem InductiveWF.ctorTypeFn (hB : InductiveWF E η K) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ u, E[(#t[] : Ctx ζ ι.nlevels 0 0)] ⊢[K]
      (E.get η).block.ctorTypeFn s c : (E.get η).block.params.pi (.sort u) := by
  have hparams : E[(#t[] : Ctx ζ ι.nlevels 0 0) ++ (E.get η).block.params] ⊢[K] ok :=
    hB.params.appendCtxWF .nil
  have hfields :=
    (hB.ordinaryTeleAux s c _ le_rfl).appendCtxWF (by simpa using hparams)
  have ⟨u, ht⟩ := Ctx.pi_isTypeR hfields (.sortDF (l := (E.get η).block.level))
  exact ⟨u, Ctx.lam_congrR hB.quotRegular hparams (by simpa only [Tele.nil_append] using ht)⟩

theorem InductiveBlockWF.ctorTypeFn {I : Inductive ζ ι} (hI : InductiveBlockWF E I)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ u, E[(#t[] : Ctx ζ ι.nlevels 0 0)] ⊢ I.ctorTypeFn s c : I.params.pi (.sort u) :=
  have hparams : E[(#t[] : Ctx ζ ι.nlevels 0 0) ++ I.params] ⊢ ok :=
    hI.params.appendCtxWF .nil
  have hfields :=
    ((hI.ctors s c).ordinaryTeleAux _ le_rfl).appendCtxWF (by simpa using hparams)
  have ⟨u, ht⟩ := Ctx.pi_isType hfields (.sortDF (l := I.level))
  ⟨u, Ctx.lam_congr hparams (by simpa only [Tele.nil_append] using ht)⟩

theorem DefeqR.nullaryCtor {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hB : InductiveWF E η K) (hf : IsEmpty (Fin (ι.ctors s c).nfields))
    (hr : IsEmpty (Fin (ι.ctors s c).nrecFields)) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (hcK : K.allow η .ctorDF := by trivial) →
    E[Γ] ⊢[K] .ctor η s c ls ps fds recFds :
      .ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i := by
  intro hps hcK
  have hσ := Ctor.forall_ordinarySubst le_rfl (ctor := (E.get η).block.ctors s c)
    (fds₁ := fds) (fds₂ := fds) hps fun f => hf.elim f
  exact .ctorDF (hK := hcK) (fieldLevels := hf.elim) (recFieldLevels := hr.elim)
    hps hf.elim hr.elim hf.elim hr.elim
    (.indDF (hK := hB.indDF_allow) hps fun i => hB.targetIndex s c i hσ)

end Metalean
