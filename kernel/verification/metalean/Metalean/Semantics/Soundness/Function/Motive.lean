/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Soundness.Telescope.Application
public import Metalean.Semantics.Soundness.Rules.Inductive
public import Metalean.Semantics.Soundness.Telescope.Transport
import Metalean.Typing.InstLevel
import Metalean.Semantics.Soundness.Rules.Core
import Metalean.Semantics.Soundness.Rules.Function

@[expose] public section

namespace Metalean

open CategoryTheory Presheaf CoherentShape CodeAssignment

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {pre : E₁.as ⟶ E₂.as} {ℓ : Nat}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {s : ι.SortIdx} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {Γ₁ Γ₂ : CtxCat E₂ ℓ} {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ₁.as.len}
  {is : Fin (ι.allNindices s) → Expr ζ₂ ℓ Γ₁.as.len} {maj m : Expr ζ₂ ℓ Γ₁.as.len}

namespace CoherentShape

private theorem allIndexTele_get_subst {n : Nat} (E₂ : Env ζ₂)
    (Γ : Ctx ζ₂ ℓ 0 n) (η : Head ζ₂ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₂ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ₂ ℓ n) (i : Fin (ι.allNindices s)) :
    (Ctx.get (Fin.natAdd n i) (Γ ++ E₂.allIndexTele η ls s ps)).subst (Fin.append Subst.id is) =
      E₂.allIndexType η ls s ps is i := by
  cases s with
  | inl s₀ => simp
  | inr a =>
    unfold Env.allIndexTele Env.allIndexType
    dsimp only
    have haux := ((E₂.get η).block.auxSorts a).nindices_eq
    have : ∀ {na : Nat} (h : ((E₂.get η).block.auxSorts a).containerSig.nindices
          ((E₂.get η).block.auxSorts a).sort = na)
        (is : Fin na → Expr ζ₂ ℓ n) (i : Fin na),
        (Ctx.get (Fin.natAdd n i) (Γ ++ Tele.castEnd (congrArg (n + ·) h)
          ((E₂.get ((E₂.get η).block.auxSorts a).head).block.indexTele
            ((E₂.get η).block.auxLevels a ls) ((E₂.get η).block.auxSorts a).sort
            ((E₂.get η).block.auxParams η a ls ps)))).subst (Fin.append Subst.id is) =
          (E₂.get ((E₂.get η).block.auxSorts a).head).block.indexType
            ((E₂.get η).block.auxLevels a ls) ((E₂.get η).block.auxSorts a).sort
            ((E₂.get η).block.auxParams η a ls ps)
            (fun j => is (j.cast h)) (i.cast h.symm) := by
      rintro _ rfl is i
      rw [Tele.castEnd_rfl]
      simp
    exact this haux is i

theorem RawTyped.motiveSpine (ht' : InductiveWF E₂ η)
    (hps : ∀ p, E₂[Γ₁.as.ctx] ⊢ ps p : (E₂.get η).block.paramType ls ps p)
    (his : ∀ i, E₂[Γ₁.as.ctx] ⊢ is i : E₂.allIndexType η ls s ps is i)
    (hm : E₂[Γ₁.as.ctx] ⊢ m : E₂.allMotiveType η ls ps l s)
    (pΔ : RawTeleProperties E₂ Γ₁.as.ctx (E₂.allMotiveTele η ls ps s))
    (pm : RawInterpretationProperties Γ₁ m) (fm : HasFixedness Γ₁ m (E₂.allMotiveType η ls ps l s))
    (pis : ∀ i, RawInterpretationProperties Γ₁ (is i))
    (fis : ∀ i, HasFixedness Γ₁ (is i) (E₂.allIndexType η ls s ps is i)) :
    RawTyped Γ₁ (m.apps is) (.forallE ((E₂.get η).block.sortType η s ls ps is) (.sort l)) ∧
      RawInterpretationProperties Γ₁ ((E₂.get η).block.sortType η s ls ps is) := by
  let Δ := E₂.allIndexTele η ls s ps
  have hΔ := ht'.allIndexTele s hps
  let T := CtxCat.extendTele Γ₁ Δ hΔ
  let t : Expr ζ₂ ℓ T.as.len := (E₂.get η).block.sortType η s ls
    (fun p => (ps p).wkN (ι.allNindices s))
    fun i => .var (Fin.natAdd Γ₁.as.len i)
  let u := (ht'.allMotiveTele s Γ₁.as.wf hps).last.choose
  have ht : E₂[T.as.ctx] ⊢ t : .sort u :=
    (ht'.allMotiveTele s Γ₁.as.wf hps).last.choose_spec.2
  have pt : RawInterpretationProperties T t := pΔ.last T.as.wf
  let t' := Expr.forallE t (.sort l)
  have hcode : E₂[T.as.ctx] ⊢ t' : .sort (.imax u (.succ l)) :=
    .forallEDF ht .sortDF .sortDF
  have pcode : RawInterpretationProperties T t' :=
    .forallE ht .sortDF pt (RawInterpretationProperties.sort (T.extension ht) l)
  let σ₁ : Γ₁.as ⟶ T.as := ⟨Fin.append Subst.id is, by
    apply SubstWF.append (SubstWF.id Γ₁.as.wf)
    intro i
    cases s with
    | inl s₀ => simpa [Δ] using his i
    | inr a =>
      have haux := ((E₂.get η).block.auxSorts a).nindices_eq
      have hcore : ∀ {na : Nat} (h : ((E₂.get η).block.auxSorts a).containerSig.nindices
            ((E₂.get η).block.auxSorts a).sort = na) (is : Fin na → Expr ζ₂ ℓ Γ₁.as.len) (i : Fin na),
          E₂[Γ₁.as.ctx] ⊢ is i :
            ((E₂.get ((E₂.get η).block.auxSorts a).head).block.indexType
              ((E₂.get η).block.auxLevels a ls) ((E₂.get η).block.auxSorts a).sort
              ((E₂.get η).block.auxParams η a ls ps)
              (fun j => is (j.cast h)) (i.cast h.symm)) →
          E₂[Γ₁.as.ctx] ⊢ is i :
            (Ctx.entry (Tele.castEnd (congrArg (Γ₁.as.len + ·) h)
              ((E₂.get ((E₂.get η).block.auxSorts a).head).block.indexTele
                ((E₂.get η).block.auxLevels a ls) ((E₂.get η).block.auxSorts a).sort
                ((E₂.get η).block.auxParams η a ls ps))) (by omega) (by omega)).subst
              (Fin.append (Subst.id : Subst ζ₂ ℓ Γ₁.as.len Γ₁.as.len) fun previous =>
                is (previous.castLE i.isLt.le)) := by
        rintro _ rfl is i hi
        rw [Tele.castEnd_rfl]
        simpa using hi
      exact hcore haux is i (his i)⟩
  have hover : σ₁ ≫ RawCtx.Hom.teleProjection (Γ := Γ₁.as) hΔ = 𝟙 Γ₁.as :=
    RawCtx.Hom.ext (funext fun _ => Fin.append_left _ _ _)
  have pσ₁ (i) : RawInterpretationProperties Γ₁ (σ₁.subst (Fin.natAdd Γ₁.as.len i)) := by
    simpa [σ₁] using pis i
  have fσ₁ (i) : HasFixedness Γ₁ (σ₁.subst (Fin.natAdd Γ₁.as.len i))
      ((Ctx.get (Fin.natAdd Γ₁.as.len i) (Γ₁.as.ctx ++ Δ)).subst σ₁.subst) := by
    rw [allIndexTele_get_subst]
    simpa [σ₁] using fis i
  have hσ₁ := SemanticHom.extendTele rfl hΔ pΔ.init σ₁
    (by rw [hover]; exact .id Γ₁) pσ₁ fσ₁
  have hbound := RawTyped.applyBound hΔ pΔ.init hcode pcode
    ⟨hm, .pi _ hΔ pΔ.init _ hcode pcode, pm, fm⟩
  have papp := hσ₁.typed hbound
  have pc := hσ₁.props pt
  have htsub : t.subst σ₁.subst = (E₂.get η).block.sortType η s ls ps is := by
    simp only [t, Inductive.sortType_subst, σ₁, Expr.wkN_eq_subst, Expr.subst_subst]
    congr 1
    · funext p
      have hcomp : Subst.comp (fun v : Fin Γ₁.as.len => Expr.var (Ren.wkN (ι.allNindices s) v))
          (Fin.append Subst.id is) = Subst.id := by
        funext v; simp [Subst.comp, Ren.wkN, Fin.append_left, Subst.id]
      rw [hcomp, Expr.subst_id]
    · funext i; simp [Fin.append_right]
  rw [htsub] at pc
  refine ⟨?_, pc⟩
  simpa [σ₁, t', htsub, Expr.applyBound_eq_apps] using papp

variable (hB : InductiveWF E₂ η)
  (hps : ∀ p, E₂[Γ₁.as.ctx] ⊢ ps p : (E₂.get η).block.paramType ls ps p)
  (his : ∀ i, E₂[Γ₁.as.ctx] ⊢ is i : E₂.allIndexType η ls s ps is i)
  (hmaj : E₂[Γ₁.as.ctx] ⊢ maj : (E₂.get η).block.sortType η s ls ps is)
  (hm : E₂[Γ₁.as.ctx] ⊢ m : E₂.allMotiveType η ls ps l s)
  (pΔ : RawTeleProperties E₂ Γ₁.as.ctx (E₂.allMotiveTele η ls ps s))
  (pm : RawInterpretationProperties Γ₁ m)
  (fm : HasFixedness Γ₁ m (E₂.allMotiveType η ls ps l s))
  (pis : ∀ i, RawInterpretationProperties Γ₁ (is i))
  (fis : ∀ i, HasFixedness Γ₁ (is i) (E₂.allIndexType η ls s ps is i))
  (pmaj : RawInterpretationProperties Γ₁ maj)

include hB hps his hm pΔ pm fm pis fis hmaj pmaj

theorem RawInterpretationProperties.motiveResult :
    RawInterpretationProperties Γ₁ (Inductive.motiveResult m is maj) := by
  have ⟨papp, pc⟩ := RawTyped.motiveSpine hB hps his hm pΔ pm fm pis fis
  exact (RawInterpretationProperties.app (hB.sortType_congr s hps his) .sortDF pc.ideal
    (HasIdeality.sort _ l) papp pmaj hmaj).1

theorem RawTyped.motiveResult (fmaj : HasFixedness Γ₁ maj ((E₂.get η).block.sortType η s ls ps is)) :
    RawTyped Γ₁ (Inductive.motiveResult m is maj) (.sort l) := by
  have ⟨papp, pc⟩ := RawTyped.motiveSpine hB hps his hm pΔ pm fm pis fis
  exact (papp.app (hB.sortType_congr s hps his) .sortDF (.sort _ l)
    ⟨hmaj, pc, pmaj, fmaj⟩ (.sort _ l)).1

end CoherentShape

theorem RawSound.motiveTeleProperties (hsound : RawSound E₂ ℓ pre) (hB : InductiveBlockWF E₁ I)
    (hblock : (E₂.get η).block = I.map pre.sigs) (hI : InductiveWF E₂ η)
    (hps : ∀ p, E₂[Γ₁.as.ctx] ⊢ ps p : (E₂.get η).block.paramType ls ps p)
    (pps : ∀ p, RawInterpretationProperties Γ₁ (ps p))
    (fps : ∀ p, HasFixedness Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (s : Fin ι.nsorts) :
    RawTeleProperties E₂ Γ₁.as.ctx ((E₂.get η).block.motiveTele η ls ps s) := by
  let Src : CtxCat E₂ ℓ := ⟨(E₂.get η).block.params{ls}, hI.paramClosedWF ls⟩
  have pctx : RawTeleProperties E₂ .nil Src.as.ctx := by
    simpa using hsound.paramTeleProperties hB hblock ls
  have hindices := (hI.indices s).instLevel (Q := fun _ => True) ls fun _ => trivial
  have hp₁ : E₁[I.params{ls}] ⊢ ok := by
    simpa [Ctx.instL] using (hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial).appendCtxWF .nil
  have pindices : RawTeleProperties E₂ Src.as.ctx ((E₂.get η).block.indices s){ls} := by
    simpa [Src, hblock, Inductive.map] using hsound.teleProperties hp₁
      ((hB.indices s).instLevel (Q := fun _ => True) ls fun _ => trivial)
  let σ : Γ₁.as ⟶ Src.as := ⟨ps, (Inductive.paramSubstEq hps).left⟩
  have pf (v : Fin ι.nparams) :
      HasFixedness Γ₁ (σ.subst v) ((Src.as.ctx.get v).subst σ.subst) := by
    rw [← Ctx.get_instL, Inductive.paramType_eq_get_subst]
    exact fps v
  have hΔ := hI.indexTele (s := s) hps
  let T := CtxCat.extendTele Γ₁ ((E₂.get η).block.indexTele ls s ps) hΔ
  have ht : IndTyping T η s ls (fun p => (ps p).wkN (ι.nindices s))
      fun i => .var (Fin.natAdd Γ₁.as.len i) :=
    IndTyping.ofTyping hI
      (hI.allMotiveTele (.inl s) Γ₁.as.wf hps).last.choose_spec.2
  have pfn (c : Fin (ι.nctors s)) := hsound.ctorTypeFnProperties η hB hblock s c ls
  refine .snoc ((SemanticHom.ofImages Src.as.wf pctx σ pps pf).tele hindices pindices) ?_
  intro wf
  exact {
    ideal := HasIdeality.ind ht hI (fun c => (pfn c).ideal) fun p =>
      ((pps p).wkN _ hΔ).ideal
    subst := HasSubstitution.ind ht hI fun p =>
      ((pps p).wkN _ hΔ).subst }

theorem RawSoundR.auxContainer {ζ₀ : Sigs} {E₀ : Env ζ₀} {I₀ : Inductive ζ₀ ι}
    {pre : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
    (hsoundF : RawSoundR E₂ ℓ .noRec pre) (hE₀ : EnvWF E₀)
    (hη : η = Head.here.map pre.sigs) (a : Fin ι.nnested) :
    ∃ (ζ_a : Sigs) (E_a : Env ζ_a)
      (I_a : Inductive ζ_a ((E₂.get η).block.auxSorts a).containerSig)
      (pre_a : (E_a.snoc (.inductive I_a)).as ⟶ E₂.as),
      ((E₂.get η).block.auxSorts a).head = Head.here.map pre_a.sigs ∧
      EnvWF E_a ∧ InductiveBlockWF E_a I_a ∧
      RawSoundR E₂ ℓ .noRec pre_a ∧
      RawSound E₂ ℓ ((Env.Prefix.step Env.Prefix.refl :
        E_a.as ⟶ (E_a.snoc (.inductive I_a)).as) ≫ pre_a) := by
  let step₀ : E₀.as ⟶ (E₀.snoc (.inductive I₀)).as := Env.Prefix.step Env.Prefix.refl
  have hblock : (E₂.get η).block = I₀.map (step₀ ≫ pre).sigs := by
    rw [hη, Env.get_block_eq_map pre]; rfl
  suffices ∀ (I' : Inductive ζ₂ ι), I' = I₀.map (step₀ ≫ pre).sigs →
      ∃ (ζ_a : Sigs) (E_a : Env ζ_a)
        (I_a : Inductive ζ_a (I'.auxSorts a).containerSig)
        (pre_a : (E_a.snoc (.inductive I_a)).as ⟶ E₂.as),
        (I'.auxSorts a).head = Head.here.map pre_a.sigs ∧
        EnvWF E_a ∧ InductiveBlockWF E_a I_a ∧
        RawSoundR E₂ ℓ .noRec pre_a ∧
        RawSound E₂ ℓ ((Env.Prefix.step Env.Prefix.refl :
          E_a.as ⟶ (E_a.snoc (.inductive I_a)).as) ≫ pre_a) from
    this (E₂.get η).block hblock
  rintro _ rfl
  obtain ⟨ζ_a, E_a, I_a, pre_a, hhead_a, hE_a, hI_a, -, -⟩ := hE₀.inductiveWF (I₀.auxSorts a).head
  have hfull : RawSound E₂ ℓ (pre_a ≫ step₀ ≫ pre) :=
    RawSoundR.comap pre_a (fun _ _ _ => trivial) (hsoundF.pred)
  have hhead : ((I₀.map (step₀ ≫ pre).sigs).auxSorts a).head =
      Head.here.map (pre_a ≫ step₀ ≫ pre).sigs := by
    change (I₀.auxSorts a).head.map (step₀ ≫ pre).sigs = _
    rw [hhead_a]
    have hsigs := Env.forget.map_comp pre_a (step₀ ≫ pre)
    have hmap := ConcreteCategory.congr_hom
      ((Head.functor _).map_comp pre_a.sigs (step₀ ≫ pre).sigs) Head.here
    dsimp at hsigs hmap
    rw [hsigs, hmap]
  exact ⟨ζ_a, E_a, I_a, pre_a ≫ step₀ ≫ pre, hhead, hE_a, hI_a,
    hfull.mono (HeadRuleSet.Le.all_right _),
    RawSoundR.comap (Env.Prefix.step Env.Prefix.refl : E_a.as ⟶ (E_a.snoc (.inductive I_a)).as)
      (fun _ _ _ => trivial) hfull⟩

theorem RawSoundR.auxParamsProperties {ζ₀ : Sigs} {E₀ : Env ζ₀} {I₀ : Inductive ζ₀ ι}
    {pre : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
    (hsoundF : RawSoundR E₂ ℓ .noRec pre) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre.sigs) (hB : InductiveWF E₂ η)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (a : Fin ι.nnested) (q : Fin ((E₂.get η).block.auxSorts a).containerSig.nparams) :
    let aux := (E₂.get η).block.auxSorts a
    RawTyped Γ₁ ((E₂.get η).block.auxParams η a ls ps q)
      ((E₂.get aux.head).block.paramType ((E₂.get η).block.auxLevels a ls)
        ((E₂.get η).block.auxParams η a ls ps) q) := by
  subst hη
  let step₀ : E₀.as ⟶ (E₀.snoc (.inductive I₀)).as := Env.Prefix.step Env.Prefix.refl
  have hblock : (E₂.get (Head.here.map pre.sigs)).block = I₀.map (step₀ ≫ pre).sigs := by
    rw [Env.get_block_eq_map pre]
    rfl
  let Src : CtxCat E₂ ℓ := ⟨(E₂.get (Head.here.map pre.sigs)).block.params{ls}, hB.paramClosedWF ls⟩
  have pctx : RawTeleProperties E₂ .nil Src.as.ctx :=
    RawSound.paramTeleProperties hsoundF.pred hI₀ hblock ls
  have hcomp : ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre.sigs) =
      (step₀ ≫ pre).sigs :=
    (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E₂.as)
      step₀ pre).symm
  have hpar_eq : ((I₀.params.map (.step .refl)){ls}).map pre.sigs = Src.as.ctx := by
    rw [Ctx.map_instL]
    have hmc : (I₀.params.map (.step .refl)).map pre.sigs = I₀.params.map (step₀ ≫ pre).sigs := by
      rw [← hcomp]; exact ((Ctx.functor _ _ _).map_comp_apply _ _ _).symm
    rw [hmc]
    simp [Src, hblock, Inductive.map]
  have hraw : ∀ (I' : Inductive ζ₂ ι), I' = I₀.map (step₀ ≫ pre).sigs →
      ∀ q' : Fin (I'.auxSorts a).containerSig.nparams,
        RawTyped Src (((I'.auxSorts a).params q').instSelf (Head.here.map pre.sigs)){ls}
          ((E₂.get (I'.auxSorts a).head).block.paramType (I'.auxLevels a ls)
            (fun r => (((I'.auxSorts a).params r).instSelf (Head.here.map pre.sigs)){ls}) q') := by
    rintro _ rfl q'
    change Fin (I₀.auxSorts a).containerSig.nparams at q'
    have hd := ((hI₀.auxSorts a).params q').instLevel ls
    have hp (r : Fin (I₀.auxSorts a).containerSig.nparams) :
        (((I₀.map (step₀ ≫ pre).sigs).auxSorts a).params r).instSelf (Head.here.map pre.sigs) =
          ((I₀.auxSorts a).params r).map pre.sigs := by
      dsimp [Inductive.map, AuxSort.map]
      rw [← hcomp]
      exact Expr.instSelf_prefix_liftSelf pre.sigs _
    have hhead : (Head.there (I₀.auxSorts a).head).map pre.sigs =
        ((I₀.map (step₀ ≫ pre).sigs).auxSorts a).head := by
      dsimp [Inductive.map, AuxSort.map]
      rw [← hcomp]
      exact (ConcreteCategory.congr_hom ((Head.functor _).map_comp
        (Sigs.Prefix.step (sig := .inductive ι) .refl) pre.sigs) (I₀.auxSorts a).head).symm
    have hty_eq : (((E₀.snoc (.inductive I₀)).get (I₀.auxSorts a).head.there).block.paramType
        (I₀.auxSorts a).levels (I₀.auxSorts a).params q'){ls}.map pre.sigs =
        (E₂.get ((I₀.map (step₀ ≫ pre).sigs).auxSorts a).head).block.paramType
          ((I₀.map (step₀ ≫ pre).sigs).auxLevels a ls)
          (fun r => ((((I₀.map (step₀ ≫ pre).sigs).auxSorts a).params r).instSelf
            (Head.here.map pre.sigs)){ls}) q' := by
      rw [Expr.map_instL, Inductive.paramType_map]
      simp only [Inductive.map, AuxSort.map] at hhead ⊢
      rw [← hhead, Env.get_map pre (I₀.auxSorts a).head.there, Entry.block_map]
      rw [Inductive.paramType_instL]
      congr 1
      funext r
      change (((I₀.auxSorts a).params r).map pre.sigs){ls} = _
      rw [← hp r]
      rfl
    have hj : RawTyped Src ((((I₀.auxSorts a).params q'){ls}).map pre.sigs)
        (((((E₀.snoc (.inductive I₀)).get (I₀.auxSorts a).head.there).block.paramType
          (I₀.auxSorts a).levels (I₀.auxSorts a).params q'){ls}).map pre.sigs) := by
      have hwf := Src.as.wf
      have hp' := pctx
      change RawTyped ⟨Src.as.ctx, hwf⟩ _ _
      revert hwf hp'
      rw [← hpar_eq]
      intro hwf hp'
      exact (hsoundF hd hwf hp').toRawTyped
    rw [Expr.map_instL, ← hp q', hty_eq] at hj
    exact hj
  have hps (p) := (pps p).typed
  let σ : Γ₁.as ⟶ Src.as := ⟨ps, (Inductive.paramSubstEq hps).left⟩
  have pf (v : Fin ι.nparams) :
      HasFixedness Γ₁ (σ.subst v) ((Src.as.ctx.get v).subst σ.subst) := by
    rw [← Ctx.get_instL, Inductive.paramType_eq_get_subst]
    exact (pps v).fixed
  have hσ := SemanticHom.ofImages Src.as.wf pctx σ (fun p => (pps p).term) pf
  have hstep := hσ.typed (hraw (E₂.get (Head.here.map pre.sigs)).block hblock q)
  rw [Inductive.paramType_subst] at hstep
  exact hstep

theorem RawSoundR.allMotiveTeleProperties {ζ₀ : Sigs} {E₀ : Env ζ₀} {I₀ : Inductive ζ₀ ι}
    {pre : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
    (hsoundF : RawSoundR E₂ ℓ .noRec pre) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre.sigs) (hB : InductiveWF E₂ η)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (s : ι.SortIdx) :
    RawTeleProperties E₂ Γ₁.as.ctx (E₂.allMotiveTele η ls ps s) := by
  let step₀ : E₀.as ⟶ (E₀.snoc (.inductive I₀)).as := Env.Prefix.step Env.Prefix.refl
  have hblock : (E₂.get η).block = I₀.map (step₀ ≫ pre).sigs := by
    rw [hη, Env.get_block_eq_map pre]; rfl
  cases s with
  | inl s₀ =>
    exact RawSound.motiveTeleProperties hsoundF.pred hI₀ hblock hB (fun p => (pps p).typed)
      (fun p => (pps p).term) (fun p => (pps p).fixed) s₀
  | inr a =>
    have paux (q) := hsoundF.auxParamsProperties hI₀ hη hB pps a q
    obtain ⟨ζ_a, E_a, I_a, pre_a, hhead_eq, _, hI_a, _, hsound_a⟩ :=
      hsoundF.auxContainer hE₀ hη a
    let step_a : E_a.as ⟶ (E_a.snoc (.inductive I_a)).as := Env.Prefix.step Env.Prefix.refl
    have hblock_a : (E₂.get ((E₂.get η).block.auxSorts a).head).block =
        I_a.map (step_a ≫ pre_a).sigs := by
      rw [hhead_eq, Env.get_block_eq_map pre_a]; rfl
    have pm_a := RawSound.motiveTeleProperties hsound_a hI_a hblock_a (hB.auxInductiveWF a)
      (fun q => (paux q).typed) (fun q => (paux q).term) (fun q => (paux q).fixed)
      ((E₂.get η).block.auxSorts a).sort
    have hΔ := hB.allIndexTele (.inr a) (fun p => (pps p).typed)
    let T := CtxCat.extendTele Γ₁ (E₂.allIndexTele η ls (.inr a) ps) hΔ
    have hwk (q) : (E₂.get η).block.auxParams η a ls (fun p => (ps p).wkN (ι.allNindices (.inr a))) q =
        ((E₂.get η).block.auxParams η a ls ps q).wkN (ι.allNindices (.inr a)) := by
      rw [Expr.wkN_eq_subst, Inductive.auxParams_subst]
      congr 1; funext p; exact Expr.wkN_eq_subst (ps p) _
    have ht : IndTyping T ((E₂.get η).block.auxSorts a).head ((E₂.get η).block.auxSorts a).sort
        ((E₂.get η).block.auxLevels a ls)
        ((E₂.get η).block.auxParams η a ls (fun p => (ps p).wkN (ι.allNindices (.inr a))))
        (fun j => .var ⟨Γ₁.as.len + (j.cast ((E₂.get η).block.auxSorts a).nindices_eq).val,
          by have := ((E₂.get η).block.auxSorts a).nindices_eq; dsimp [T, IndSig.allNindices]; omega⟩) :=
      IndTyping.ofTyping (hB.auxInductiveWF a)
        (hB.allMotiveTele (.inr a) Γ₁.as.wf (fun p => (pps p).typed)).last.choose_spec.2
    have pfn (c : Fin (((E₂.get η).block.auxSorts a).containerSig.nctors ((E₂.get η).block.auxSorts a).sort)) :=
      RawSound.ctorTypeFnProperties ((E₂.get η).block.auxSorts a).head hsound_a hI_a hblock_a
        ((E₂.get η).block.auxSorts a).sort c ((E₂.get η).block.auxLevels a ls)
    refine .snoc (RawTeleProperties.castEnd _ pm_a.init) ?_
    intro wf
    exact {
      ideal := HasIdeality.ind ht (hB.auxInductiveWF a) (fun c => (pfn c).ideal) fun q => by
        rw [hwk q]; exact ((paux q).term.wkN _ hΔ).ideal
      subst := HasSubstitution.ind ht (hB.auxInductiveWF a) fun q => by
        rw [hwk q]; exact ((paux q).term.wkN _ hΔ).subst }

end Metalean
