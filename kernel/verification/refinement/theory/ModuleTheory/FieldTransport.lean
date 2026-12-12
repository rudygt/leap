module

public import ModuleTheory.HeadTransport
public import SessionTheory.Rows

/-! # Transport of positional and written constructor field judgments -/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Metalean Leap.EndStatement

namespace Layered.Check

private theorem mapFieldVariable {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (ρ : HeadRen ζ₁ ζ₂)
    (p : Prop) [Decidable p] (x : p → Var n) (y : ¬ p → Var n) :
    (if h : p then Expr.var (ζ := ζ₁) (ℓ := ℓ) (x h) else .var (y h)).mapHead ρ =
      (if h : p then Expr.var (ζ := ζ₂) (ℓ := ℓ) (x h) else .var (y h)) := by
  by_cases hp : p <;> simp [hp, Expr.mapHead]

theorem stageCRules_liftSelf {ζ₁ ζ₂ : Sigs} {ι : IndSig} (r : HeadRen ζ₁ ζ₂) :
    MapsToHeadRen (stageCRules (ζ₀ := ζ₁)) (r.liftSelf (.inductive ι)) (stageCRules (ζ₀ := ζ₂)) := by
  intro sig η k h
  cases η with
  | here => exact h
  | there _ => trivial

theorem stageR0Rules_liftSelf {ζ₁ ζ₂ : Sigs} {ι : IndSig} (r : HeadRen ζ₁ ζ₂) :
    MapsToHeadRen (stageR0Rules (ζ₀ := ζ₁)) (r.liftSelf (.inductive ι)) (stageR0Rules (ζ₀ := ζ₂)) := by
  intro sig η k h
  cases η with
  | here => exact h
  | there _ => trivial

theorem typedFieldExchange_mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ρ : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ ρ)
    {ι : IndSig} {I : Inductive ζ₁ ι}
    {d : IndBlockDecor (E₁.snoc (.inductive I)) .here}
    {s : ι.SortIdx} {c : Fin (ι.allNctors s)}
    (h : TypedFieldExchange E₁ I d s c) :
    TypedFieldExchange E₂ (inductiveMapHead ρ I)
      (indBlockDecorMapHead (ρ.liftSelf (.inductive ι)) d) s c := by
  let r := ρ.liftSelf (.inductive ι)
  have hHere : r.apply (Head.here : Head (ζ₁.snoc (.inductive ι)) (.inductive ι)) = .here := rfl
  have he : EnvMap (E₁.snoc (.inductive I))
      (E₂.snoc (.inductive (inductiveMapHead ρ I))) r :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead ρ I)) hE rfl
  have hk : MapsToHeadRen stageFRules r stageFRules := MapsToHeadRen.noRec_liftSelf ρ
  have hs : r.comp (Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen =
      (Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen.comp ρ := by
    ext _ _
    rfl
  have hp : (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).mapHead r =
      (inductiveMapHead ρ I).params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
    simp only [Ctx.map_eq_mapHead, Ctx.mapHead_comp, hs, inductiveMapHead]
  unfold TypedFieldExchange at h ⊢
  dsimp only at h ⊢
  obtain ⟨pub, pos, toPub, toPos, invPub, invPos, types, indices, ihTypes, order⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, order⟩
  · simpa only [Ctx.mapHead_append, hp, indBlockDecorMapHead] using ctxWFR_mapHead he hk pub
  · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
      hHere, Expr.mapHead] using ctxWFR_mapHead he hk pos
  · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
      hHere, Expr.mapHead, indBlockDecorMapHead, mapFieldVariable] using
      substWFR_mapHead he hk toPub
  · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
      hHere, Expr.mapHead, indBlockDecorMapHead, mapFieldVariable] using
      substWFR_mapHead he hk toPos
  · intro v
    simpa only [Expr.mapHead_subst, mapFieldVariable, Expr.mapHead, indBlockDecorMapHead] using
      congrArg (Expr.mapHead r) (invPub v)
  · intro v
    simpa only [Expr.mapHead_subst, mapFieldVariable, Expr.mapHead, indBlockDecorMapHead] using
      congrArg (Expr.mapHead r) (invPos v)
  · intro f
    constructor
    · simpa only [← ctx_get_mapHead, Ctx.mapHead_append, hp, ctx_castEnd_mapHead,
        env_allFieldTele_mapHead he, hHere, Expr.mapHead, indBlockDecorMapHead,
        Expr.mapHead_subst, mapFieldVariable] using typeEqR_mapHead he hk (types f).1
    · simpa only [← ctx_get_mapHead, Ctx.mapHead_append, hp, ctx_castEnd_mapHead,
        env_allFieldTele_mapHead he, hHere, Expr.mapHead, indBlockDecorMapHead,
        Expr.mapHead_subst, mapFieldVariable] using typeEqR_mapHead he hk (types f).2
  · intro k
    obtain ⟨⟨tPub, hPub⟩, ⟨tPos, hPos⟩⟩ := indices k
    refine ⟨⟨tPub.mapHead r, ?_⟩, ⟨tPos.mapHead r, ?_⟩⟩
    · simpa only [Ctx.mapHead_append, hp, indBlockDecorMapHead, Expr.mapHead_subst,
        env_allTargetIndex_mapHead he, hHere, Expr.mapHead, mapFieldVariable] using
        defeqR_mapHead he hk hPub
    · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
        Expr.mapHead_subst, env_allTargetIndex_mapHead he, hHere, Expr.mapHead,
        indBlockDecorMapHead, mapFieldVariable] using
        defeqR_mapHead he hk hPos
  · intro q
    have field := typeEqR_mapHead he hk (ihTypes q)
    simp only [← ctx_get_mapHead, Ctx.mapHead_append, hp, ctx_castEnd_mapHead,
      env_allFieldTele_mapHead he, hHere, Expr.mapHead, indBlockDecorMapHead,
      publicIhCoreIdx, publicIhOrder, Expr.mapHead_subst, mapFieldVariable, r] at field ⊢
    exact field

/-- A completed constructor's field exchange is preserved by a head renaming. -/
theorem rowFieldExchange_mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {r : HeadRen ζ₁ ζ₂} (he : EnvMap E₁ E₂ r) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {d : IndBlockDecor E₁ η} {s : ι.SortIdx} {c : Fin (ι.allNctors s)}
    (h : Leap.SessionTheory.RowFieldExchange E₁ η d s c) :
    Leap.SessionTheory.RowFieldExchange E₂ (r.apply η) (indBlockDecorMapHead r d) s c := by
  have hk : MapsToHeadRen .all r .all := MapsToHeadRen.all_right .all r
  have hp : ((E₁.get η).block.params).mapHead r = (E₂.get (r.apply η)).block.params := by
    rw [EnvMap.get_block he η]
    rfl
  unfold Leap.SessionTheory.RowFieldExchange Leap.SessionTheory.posFields at h ⊢
  dsimp only at h ⊢
  obtain ⟨pub, pos, toPub, toPos, invPub, invPos, types, indices, ihTypes, order⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, order⟩
  · simpa only [Ctx.mapHead_append, hp, indBlockDecorMapHead] using ctxWFR_mapHead he hk pub
  · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
      Expr.mapHead] using ctxWFR_mapHead he hk pos
  · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
      Expr.mapHead, indBlockDecorMapHead, mapFieldVariable] using
      substWFR_mapHead he hk toPub
  · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
      Expr.mapHead, indBlockDecorMapHead, mapFieldVariable] using
      substWFR_mapHead he hk toPos
  · intro v
    simpa only [Expr.mapHead_subst, mapFieldVariable, Expr.mapHead, indBlockDecorMapHead] using
      congrArg (Expr.mapHead r) (invPub v)
  · intro v
    simpa only [Expr.mapHead_subst, mapFieldVariable, Expr.mapHead, indBlockDecorMapHead] using
      congrArg (Expr.mapHead r) (invPos v)
  · intro f
    constructor
    · simpa only [← ctx_get_mapHead, Ctx.mapHead_append, hp, ctx_castEnd_mapHead,
        env_allFieldTele_mapHead he, Expr.mapHead, indBlockDecorMapHead,
        Expr.mapHead_subst, mapFieldVariable] using typeEqR_mapHead he hk (types f).1
    · simpa only [← ctx_get_mapHead, Ctx.mapHead_append, hp, ctx_castEnd_mapHead,
        env_allFieldTele_mapHead he, Expr.mapHead, indBlockDecorMapHead,
        Expr.mapHead_subst, mapFieldVariable] using typeEqR_mapHead he hk (types f).2
  · intro k
    obtain ⟨⟨tPub, hPub⟩, ⟨tPos, hPos⟩⟩ := indices k
    refine ⟨⟨tPub.mapHead r, ?_⟩, ⟨tPos.mapHead r, ?_⟩⟩
    · simpa only [Ctx.mapHead_append, hp, indBlockDecorMapHead, Expr.mapHead_subst,
        env_allTargetIndex_mapHead he, Expr.mapHead, mapFieldVariable] using
        defeqR_mapHead he hk hPub
    · simpa only [Ctx.mapHead_append, hp, ctx_castEnd_mapHead, env_allFieldTele_mapHead he,
        Expr.mapHead_subst, env_allTargetIndex_mapHead he, Expr.mapHead,
        indBlockDecorMapHead, mapFieldVariable] using
        defeqR_mapHead he hk hPos
  · intro q
    have field := typeEqR_mapHead he hk (ihTypes q)
    simp only [← ctx_get_mapHead, Ctx.mapHead_append, hp, ctx_castEnd_mapHead,
      env_allFieldTele_mapHead he, Expr.mapHead, indBlockDecorMapHead,
      publicIhCoreIdx, publicIhOrder, Expr.mapHead_subst, mapFieldVariable] at field ⊢
    exact field

end Layered.Check
