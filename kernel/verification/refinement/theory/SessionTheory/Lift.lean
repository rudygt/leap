module

public import SessionTheory.Tables

/-!
# Row readings along a table extension

`rowReads_lift` (theory paper §3): a row's reading in a logical world moves along an
environment prefix with a table extension, to larger cells, when the target's decorations of
old heads are the mapped old ones.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### Raw cell trees along larger cells -/

section Raw

variable {index} {nodes₀ nodes₁ : Nat → Option (NodeView H)}
  (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
include hnd

theorem piBodyAt_mono {e : H} {k : Nat} {b : H} (h : PiBodyAt index nodes₀ e k b) :
    PiBodyAt index nodes₁ e k b := by
  induction h with
  | zero hc => exact .zero (hnd _ _ hc)
  | succ hc _ ih => exact .succ (hnd _ _ hc) ih

theorem piDomainAt_mono {e : H} {k : Nat} {d : H} (h : PiDomainAt index nodes₀ e k d) :
    PiDomainAt index nodes₁ e k d := by
  induction h with
  | zero hc => exact .zero (hnd _ _ hc)
  | succ hc _ ih => exact .succ (hnd _ _ hc) ih

theorem nodesAvoids_mono {e : H} {i : Nat} (h : NodesAvoids index nodes₀ e i) :
    NodesAvoids index nodes₁ e i := by
  induction h with
  | bound hc hne => exact .bound (hnd _ _ hc) hne
  | free hc => exact .free (hnd _ _ hc)
  | sort hc => exact .sort (hnd _ _ hc)
  | const hc => exact .const (hnd _ _ hc)
  | nat hc => exact .nat (hnd _ _ hc)
  | str hc => exact .str (hnd _ _ hc)
  | app hc _ _ ih₁ ih₂ => exact .app (hnd _ _ hc) ih₁ ih₂
  | lam hc _ _ ih₁ ih₂ => exact .lam (hnd _ _ hc) ih₁ ih₂
  | pi hc _ _ ih₁ ih₂ => exact .pi (hnd _ _ hc) ih₁ ih₂
  | letE hc _ _ _ ih₁ ih₂ ih₃ => exact .letE (hnd _ _ hc) ih₁ ih₂ ih₃
  | proj hc _ ih => exact .proj (hnd _ _ hc) ih

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre}

theorem nodesAvoids_back {ℓ n : Nat} {e : H} {e' : Expr ζ ℓ n}
    (hpt : ProjTeleOK index E B nodes₀ e e') :
    ∀ {k : Nat}, NodesAvoids index nodes₁ e k → NodesAvoids index nodes₀ e k := by
  induction hpt with
  | bound hc =>
    intro k hav; cases hav with
    | bound hc1 hne => have := hnd _ _ hc; rw [hc1] at this; cases this; exact .bound hc hne
    | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | free hc => intro _ _; exact .free hc
  | sort hc => intro _ _; exact .sort hc
  | const hc => intro _ _; exact .const hc
  | natLit hc => intro _ _; exact .nat hc
  | strLit hc => intro _ _; exact .str hc
  | app hc _ _ ih1 ih2 =>
    intro k hav; cases hav with
    | app hc1 h1 h2 => have := hnd _ _ hc; rw [hc1] at this; cases this; exact .app hc (ih1 h1) (ih2 h2)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | lam hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | lam hc _ _ ih1 ih2 =>
    intro k hav; cases hav with
    | lam hc1 h1 h2 => have := hnd _ _ hc; rw [hc1] at this; cases this; exact .lam hc (ih1 h1) (ih2 h2)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | pi hc _ _ ih1 ih2 =>
    intro k hav; cases hav with
    | pi hc1 h1 h2 => have := hnd _ _ hc; rw [hc1] at this; cases this; exact .pi hc (ih1 h1) (ih2 h2)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro k hav; cases hav with
    | letE hc1 h1 h2 h3 =>
      have := hnd _ _ hc; rw [hc1] at this; cases this; exact .letE hc (ih1 h1) (ih2 h2) (ih3 h3)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | pi hc1 _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | proj hc _ _ _ _ _ _ _ _ ih =>
    intro k hav; cases hav with
    | proj hc1 h1 => have := hnd _ _ hc; rw [hc1] at this; cases this; exact .proj hc (ih h1)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this

theorem piBodyAt_back {ℓ : Nat} {e b : H} : ∀ {n k : Nat} {d : Expr ζ ℓ n},
    ProjTeleOK index E B nodes₀ e d → PiBodyAt index nodes₁ e k b →
    PiBodyAt index nodes₀ e k b ∧ ∃ (n' : Nat) (b' : Expr ζ ℓ n'), ProjTeleOK index E B nodes₀ b b'
  | _, 0, _, hpt, .zero hc => by
    cases hpt with
    | pi hc0 _ hptb => have heq := hnd _ _ hc0; rw [hc] at heq; cases heq; exact ⟨.zero hc0, _, _, hptb⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
  | _, k + 1, _, hpt, .succ hc hb => by
    cases hpt with
    | pi hc0 _ hptb =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
      obtain ⟨hpb0, n', b', hpt'⟩ := piBodyAt_back hptb hb
      exact ⟨.succ hc0 hpb0, n', b', hpt'⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq

theorem piDomainAt_back {ℓ : Nat} {e d : H} : ∀ {n k : Nat} {t : Expr ζ ℓ n},
    ProjTeleOK index E B nodes₀ e t → PiDomainAt index nodes₁ e k d →
    PiDomainAt index nodes₀ e k d ∧ ∃ (n' : Nat) (d' : Expr ζ ℓ n'), ProjTeleOK index E B nodes₀ d d'
  | _, 0, _, hpt, .zero hc => by
    cases hpt with
    | pi hc0 hptd _ => have heq := hnd _ _ hc0; rw [hc] at heq; cases heq; exact ⟨.zero hc0, _, _, hptd⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
  | _, k + 1, _, hpt, .succ hc hb => by
    cases hpt with
    | pi hc0 _ hptb =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
      obtain ⟨hpd0, n', d', hpt'⟩ := piDomainAt_back hptb hb
      exact ⟨.succ hc0 hpd0, n', d', hpt'⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq

theorem rawUses_iff {ℓ n : Nat} {t : H} {ty : Expr ζ ℓ n}
    (hpt : ProjTeleOK index E B nodes₀ t ty) (np f : Nat) :
    RawUses index nodes₁ t np f ↔ RawUses index nodes₀ t np f := by
  constructor
  · rintro ⟨b, hb, hna⟩
    obtain ⟨hb₀, -, -, -⟩ := piBodyAt_back hnd hpt hb
    exact ⟨b, hb₀, fun h => hna (nodesAvoids_mono hnd h)⟩
  · rintro ⟨b, hb, hna⟩
    obtain ⟨-, _, _, hptb⟩ := piBodyAt_back hnd hpt (piBodyAt_mono hnd hb)
    exact ⟨b, piBodyAt_mono hnd hb, fun h => hna (nodesAvoids_back hnd hptb h)⟩

theorem rawSupport_iff {ℓ n : Nat} {t : H} {ty : Expr ζ ℓ n}
    (hpt : ProjTeleOK index E B nodes₀ t ty) (np g j : Nat) :
    RawSupport index nodes₁ t np g j ↔ RawSupport index nodes₀ t np g j := by
  constructor
  · intro h
    induction h with
    | direct hj hd hna =>
      obtain ⟨hd₀, _, _, hptd⟩ := piDomainAt_back hnd hpt hd
      exact .direct hj hd₀ (fun h => hna (nodesAvoids_mono hnd h))
    | trans _ hj hd hna ih =>
      obtain ⟨hd₀, _, _, hptd⟩ := piDomainAt_back hnd hpt hd
      exact .trans ih hj hd₀ (fun h => hna (nodesAvoids_mono hnd h))
  · intro h
    induction h with
    | direct hj hd hna =>
      obtain ⟨-, _, _, hptd⟩ := piDomainAt_back hnd hpt (piDomainAt_mono hnd hd)
      exact .direct hj (piDomainAt_mono hnd hd) (fun h => hna (nodesAvoids_back hnd hptd h))
    | trans _ hj hd hna ih =>
      obtain ⟨-, _, _, hptd⟩ := piDomainAt_back hnd hpt (piDomainAt_mono hnd hd)
      exact .trans ih hj (piDomainAt_mono hnd hd) (fun h => hna (nodesAvoids_back hnd hptd h))

end Raw

theorem rawUnivEval_mono {src₀ src₁ : Nat → Option (LevelView H)}
    (hlev : ∀ l u, src₀ l = some u → src₁ l = some u) {l : H} {u : Lvl H}
    (h : RawUnivEval index src₀ l u) : RawUnivEval index src₁ l u := by
  induction h with
  | zero hc => exact .zero (hlev _ _ hc)
  | param hc => exact .param (hlev _ _ hc)
  | succ hc _ ih => exact .succ (hlev _ _ hc) ih
  | max hc _ _ ih1 ih2 => exact .max (hlev _ _ hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (hlev _ _ hc) ih1 ih2

/-! ### Semantic pieces along a prefix -/

section Map

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : E₀.as ⟶ E₁.as)

theorem ctxEquiv_map {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ₀ ℓ 0 n} (h : CtxEquiv E₀ Γ₁ Γ₂) :
    CtxEquiv E₁ (Γ₁.map ext.sigs) (Γ₂.map ext.sigs) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (TypeEqR.map ext (HeadRuleSet.MapsTo.all_right _ _) ht)

theorem srcFieldMentioned_map_iff {ι : IndSig} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    (W : Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c)) (f : Nat) :
    SrcFieldMentioned (W.map ext.sigs) f ↔ SrcFieldMentioned W f := by
  constructor <;> rintro ⟨k, hk, hfk, hm⟩
  · exact ⟨k, hk, hfk, by rwa [tele_entry_map, Expr.mentions_map] at hm⟩
  · exact ⟨k, hk, hfk, by rwa [tele_entry_map, Expr.mentions_map]⟩

theorem block_map {ι : IndSig} (η : Head ζ₀ (.inductive ι)) :
    (E₁.get (η.map ext.sigs)).block = (E₀.get η).block.map ext.sigs := by
  rw [Env.get_map ext]; cases E₀.get η; rfl

theorem posFields_map {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (s : ι.SortIdx)
    (c : Fin (ι.allNctors s)) :
    posFields E₁ (η.map ext.sigs) s c = (posFields E₀ η s c).map ext.sigs := by
  simp only [posFields, Ctx.map, Tele.map_castEnd]
  congr 1
  rw [← Ctx.map, Env.allFieldTele_map]
  rfl

theorem ren_toSubst_map {ℓ m n : Nat} (ρ : Ren m n) (e : Expr ζ₀ ℓ m) :
    (e.subst (Ren.toSubst ρ)).map ext.sigs = (e.map ext.sigs).subst (Ren.toSubst ρ) := by
  rw [Expr.map_subst]; rfl

end Map


theorem ctx_split_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ a b : Nat} (hab : a ≤ b) (k : Nat) :
    ∀ (Δ : Ctx ζ₁ ℓ a (b + k)),
      Tele.split hab k (Δ.map pre) =
        (Ctx.map pre (Tele.split hab k Δ).1, Ctx.map pre (Tele.split hab k Δ).2) := by
  induction k with
  | zero => intro Δ; rfl
  | succ k ih =>
    intro Δ
    cases Δ with
    | nil => omega
    | snoc Δ t =>
      change Tele.split hab (k + 1) ((Ctx.map pre Δ).snoc (t.map pre)) = _
      simp only [Tele.split]
      rw [ih Δ]
      rfl

@[simp] theorem decor_map_srcFields {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (d.map pre).srcFields s c = (d.srcFields s c).map pre.sigs := rfl

@[simp] theorem decor_map_ctorPerm {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η) :
    (d.map pre).ctorPerm = d.ctorPerm := rfl

@[simp] theorem subst_map_apply {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ m n : Nat}
    (σ : Subst ζ₁ ℓ m n) : Subst.map pre σ = fun v => (σ v).map pre := rfl

section MapRow

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : E₀.as ⟶ E₁.as)

theorem params_map {ι : IndSig} (η : Head ζ₀ (.inductive ι)) :
    (E₁.get (η.map ext.sigs)).block.params = (E₀.get η).block.params.map ext.sigs := by
  rw [block_map ext]; rfl

/-- The completed field exchange moves along a prefix. -/
theorem rowFieldExchange_map {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {dec : IndBlockDecor E₀ η}
    {s : ι.SortIdx} {c : Fin (ι.allNctors s)} (h : RowFieldExchange E₀ η dec s c) :
    RowFieldExchange E₁ (η.map ext.sigs) (dec.map ext) s c := by
  have hK : HeadRuleSet.MapsTo ext.sigs (.all : HeadRuleSet ζ₀) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold RowFieldExchange
  simp only [params_map ext, posFields_map ext, decor_map_srcFields, decor_map_ctorPerm,
    publicIhCoreIdx_map, ← Ctx.map_append]
  refine ⟨CtxWFR.map ext hK h1, CtxWFR.map ext hK h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h10⟩
  · intro v
    simpa only [← Ctx.map_append, Ctx.get_map, Expr.map_subst, subst_map_apply,
      apply_dite (Expr.map _), Expr.map] using DefeqR.map ext hK (h3 v)
  · intro v
    simpa only [← Ctx.map_append, Ctx.get_map, Expr.map_subst, subst_map_apply,
      apply_dite (Expr.map _), Expr.map] using DefeqR.map ext hK (h4 v)
  · intro v
    simpa only [Expr.map_subst, subst_map_apply, apply_dite (Expr.map _), Expr.map]
      using congrArg (Expr.map ext.sigs) (h5 v)
  · intro v
    simpa only [Expr.map_subst, subst_map_apply, apply_dite (Expr.map _), Expr.map]
      using congrArg (Expr.map ext.sigs) (h6 v)
  · intro f
    obtain ⟨a, b⟩ := h7 f
    exact ⟨by simpa only [← Ctx.map_append, Ctx.get_map, Expr.map_subst, subst_map_apply,
        apply_dite (Expr.map _), Expr.map] using TypeEqR.map ext hK a,
      by simpa only [← Ctx.map_append, Ctx.get_map, Expr.map_subst, subst_map_apply,
        apply_dite (Expr.map _), Expr.map] using TypeEqR.map ext hK b⟩
  · intro k
    obtain ⟨⟨t₁, a⟩, ⟨t₂, b⟩⟩ := h8 k
    exact ⟨⟨t₁.map ext.sigs, by simpa only [← Ctx.map_append, Env.allTargetIndex_map, Expr.map_subst,
        subst_map_apply, apply_dite (Expr.map _), Expr.map] using DefeqR.map ext hK a⟩,
      ⟨t₂.map ext.sigs, by simpa only [← Ctx.map_append, Env.allTargetIndex_map, Expr.map_subst,
        subst_map_apply, apply_dite (Expr.map _), Expr.map] using DefeqR.map ext hK b⟩⟩
  · intro q
    simpa only [← Ctx.map_append, Ctx.get_map, Expr.map_subst, subst_map_apply,
      apply_dite (Expr.map _), Expr.map] using TypeEqR.map ext hK (h9 q)

end MapRow


section MapCtor

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {ext : E₀.as ⟶ E₁.as}
  {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
  {B₀ : BindingTable H E₀ pre₀} {B₁ : BindingTable H E₁ pre₁}

/-- The support conversion moves along a prefix and to larger cells. -/
theorem supportConv_lift {nodes₀ nodes₁ : Nat → Option (NodeView H)}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd) {t : H}
    {ℓ n : Nat} {ty' : Expr ζ₀ ℓ n} (hpt : ProjTeleOK index E₀ B₀ nodes₀ t ty')
    {nl np k : Nat} {PW posCtx : Ctx ζ₀ nl 0 (np + k)} {p : Perm k} {nf : Nat} {g : Fin k}
    (h : SupportConv index E₀ nodes₀ t PW posCtx p nf g) :
    SupportConv index E₁ nodes₁ t (PW.map ext.sigs) (posCtx.map ext.sigs) p nf g := by
  have hK : HeadRuleSet.MapsTo ext.sigs (.all : HeadRuleSet ζ₀) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  obtain ⟨m, ΓS, incl, A, τ, hpar, hmono, hS, hent, hA, hτp, hτm, hconv⟩ := h
  refine ⟨m, ΓS.map ext.sigs, incl, A.map ext.sigs, Subst.map ext.sigs τ, hpar, hmono,
    fun j hj => (rawSupport_iff hnd hpt _ _ _).trans (hS j hj), ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [Ctx.get_map, ← ren_toSubst_map ext, hent v]
    have hc : (PW.map ext.sigs).castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega) =
        Ctx.map ext.sigs (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega)) := by
      simp only [Ctx.map, Tele.map_castEnd]
    rw [hc, ctx_split_map, Ctx.get_map]
  · rw [← ren_toSubst_map ext, hA, Ctx.entry_map]
  · intro v hv
    simp [Subst.map, hτp v hv]
  · intro q' hq' hqf hmen
    rw [← Ctx.entry_map, Expr.mentions_map] at hmen
    obtain ⟨hlt, hsup, huse, v, hv, hτ⟩ := hτm q' hq' hqf hmen
    exact ⟨hlt, (rawSupport_iff hnd hpt _ _ _).mpr hsup, (rawUses_iff hnd hpt _ _).mpr huse,
      v, hv, by simp [Subst.map, hτ]⟩
  · have := TypeEqR.map ext hK hconv
    simpa [Ctx.entry_map, Expr.map_subst] using this

/-- The written constructor telescope moves along a table extension and to larger cells. -/
theorem writtenCtorTele_lift (hext : TableExt B₀ B₁ ext) {nodes₀ nodes₁ : Nat → Option (NodeView H)}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {dec : IndBlockDecor E₀ η} {t : H}
    {ℓ n : Nat} {ty' : Expr ζ₀ ℓ n} (hpt : ProjTeleOK index E₀ B₀ nodes₀ t ty')
    {ty : Expr ζ₀ ι.nlevels 0}
    (h : WrittenCtorTele index E₀ η B₀ nodes₀ t sSort c hi dec ty) :
    WrittenCtorTele index E₁ (η.map ext.sigs) B₁ nodes₁ t sSort c hi (dec.map ext)
      (ty.map ext.sigs) := by
  have hK : HeadRuleSet.MapsTo ext.sigs (.all : HeadRuleSet ζ₀) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩ := h
  have hP := params_map ext η
  have hF := posFields_map ext η (.inl sSort) c
  refine ⟨Pw.map ext.sigs, w.map ext.sigs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hty, Ctx.map_pi, Ctx.map_append]; rfl
  · rw [hP]; exact ctxEquiv_map ext hPw
  · rw [hP, decor_map_srcFields, ← Ctx.map_append]; exact CtxWF.map ext hok₁
  · rw [decor_map_srcFields, ← Ctx.map_append]; exact CtxWF.map ext hok₂
  · have := TypeEqR.map ext hK hw
    rw [decor_map_srcFields, ← Ctx.map_append]
    simp only [Expr.map] at this
    convert this using 3
  · refine ⟨hd.map ext.sigs, ?_, ?_⟩
    · simpa [RoleCoord.map] using denoteCoord_map hext (rc := .ind η sSort) hhd
    · rw [hwhd, Expr.map_apps, Expr.map_wkClosed]; rfl
  · intro f hf
    rw [rawUses_iff hnd hpt]
    exact (huses f hf).trans (srcFieldMentioned_map_iff ext _ f).symm
  · intro g
    have := supportConv_lift index hnd hpt (ext := ext) (hsupp g)
    rw [Ctx.map_append, Ctx.map_append, ← hP, ← hF] at this
    exact this

end MapCtor

/-- `rowReads_lift`: a row's reading moves along an environment prefix with a table extension,
to larger cells, when the target decorates old heads only by mapped old decorations. -/
theorem rowReads_lift {L₀ L₁ : LogicalWorld H} (ext : L₀.E.as ⟶ L₁.E.as)
    (hext : TableExt L₀.B L₁.B ext)
    (hnd : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd)
    (hlev : ∀ l u, L₀.srcLevels l = some u → L₁.srcLevels l = some u)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι)) (dec₁ : IndBlockDecor L₁.E (η.map ext.sigs)),
      L₁.B.indDecor (η.map ext.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map ext)
    {d : RowView H} {occ : Placement}
    (hr : RowReads index L₀ d occ) :
    RowReads index L₁ d occ := by
  obtain ⟨rc, hndp, ty₀, u, hco, htyD, htyP, htyTy, hdenAll, hdef, hind, hctor, hrec, hquot⟩ := hr
  refine ⟨rc.map ext.sigs, hndp, ty₀.map ext.sigs, u,
    hext.coord_mono occ rc hco,
    reads_map index hext hnd hlev htyD,
    projTeleOK_map index hext hnd htyP,
    by simpa using htyTy.map ext,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    obtain ⟨t, hdt, hty⟩ := hdenAll ls hlen
    refine ⟨t.map ext.sigs, denoteCoord_map hext hdt, ?_⟩
    have hty' := hty.map ext
    rwa [Expr.map_instL] at hty'
  · intro val hints hk hs₁ hs₂
    obtain ⟨v₀, hvD, hvP, hvTy, hunf⟩ := hdef val hints hk hs₁ hs₂
    refine ⟨v₀.map ext.sigs, reads_map index hext hnd hlev hvD,
      projTeleOK_map index hext hnd hvP, by simpa using hvTy.map ext, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    intro hdt
    obtain ⟨t₀, hdt₀, _⟩ := hdenAll ls hlen
    have hdt₁ := denoteCoord_map hext hdt₀
    rw [hdt] at hdt₁; cases hdt₁
    have hEq := (hunf ls hlen t₀ hdt₀).map ext
    rwa [Expr.map_instL, Expr.map_instL] at hEq
  · intro np ni ctors rec refl nst all res idx hk
    obtain ⟨ι, η, sSort, dec, rfl, hdec, hnp, hni, hall, ⟨hct, hctors⟩, hnorec, hfx, hnonprop,
      ⟨u_res, hEq, hraw, hlvD⟩⟩ := hind np ni ctors rec refl nst all res idx hk
    have hblk := block_map ext η
    refine ⟨ι, η.map ext.sigs, sSort, dec.map ext, rfl,
      hext.indDecor_mono η dec hdec, hnp, hni, hall, ⟨hct, ?_⟩, hnorec,
      fun c => rowFieldExchange_map ext (hfx c), ?_,
      ⟨u_res, hEq, rawUnivEval_mono index hlev hraw, by simpa [hblk, Inductive.map] using hlvD⟩⟩
    · intro j hj
      obtain ⟨occC, hresC, hcoC⟩ := hctors j hj
      exact ⟨occC, hext.resolve_mono _ _ hresC, hext.coord_mono _ _ hcoC⟩
    · intro hne0
      have hne0' : (L₀.E.get η).block.level ≠ .zero := by simpa [hblk, Inductive.map] using hne0
      obtain ⟨hord, hrecf⟩ := hnonprop hne0'
      refine ⟨fun s' c f => by simpa [hblk, Inductive.map, Ctor.map, Field.map] using hord s' c f,
        fun s' c r => ?_⟩
      obtain ⟨u_r, hty_r, hle_r⟩ := hrecf s' c r
      have hty_r' := hty_r.map ext
      refine ⟨u_r, ?_, by simpa [hblk, Inductive.map] using hle_r⟩
      rw [recFieldBaseType_map ext] at hty_r'
      simpa [hblk, Inductive.map, Ctor.map, Ctor.ordinaryTele_map, Ctx.map_append] using hty_r'
  · intro ind np nf hk
    obtain ⟨ι, η, sSort, c, occInd, rfl, hresInd, hcoInd, hnp, hnf, hprop⟩ := hctor ind np nf hk
    have hblk := block_map ext η
    refine ⟨ι, η.map ext.sigs, sSort, c, occInd, rfl,
      hext.resolve_mono _ _ hresInd, hext.coord_mono _ _ hcoInd, hnp, hnf, ?_⟩
    intro hl0 huniq hi dec₁ hdec₁
    obtain ⟨dec₀, hdec₀, rfl⟩ := hdecInj η dec₁ hdec₁
    obtain ⟨hEq, hw⟩ := hprop (by simpa [hblk, Inductive.map] using hl0) huniq hi dec₀ hdec₀
    refine ⟨hEq, ?_⟩
    have hcast : ∀ {nl : Nat} (hE : ι.nlevels = nl) (e : Expr L₀.ζ nl 0),
        (hE ▸ e.map ext.sigs : Expr L₁.ζ ι.nlevels 0) = (hE ▸ e : Expr L₀.ζ ι.nlevels 0).map ext.sigs := by
      intro nl hE e; subst hE; rfl
    have := writtenCtorTele_lift index hext hnd htyP hw
    rw [← hcast hEq ty₀] at this
    exact this
  · intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, rfl, hdec, hresInd, hcoInd, hnp, hni, hnm, hnmin,
      hkProp, hrules⟩ := hrec np ni nm nmin rules k ind hk
    have hblk := block_map ext η
    refine ⟨ι, η.map ext.sigs, sSort, dec.map ext, occInd, hpsLen, rfl,
      hext.indDecor_mono η dec hdec, hext.resolve_mono _ _ hresInd, ?_, hnp, hni, hnm, hnmin,
      by simpa [hblk, Inductive.map] using hkProp, ?_⟩
    · cases sSort with
      | inl s => exact hext.coord_mono _ _ hcoInd
      | inr a =>
        have hco' := hext.coord_mono _ _ hcoInd
        change L₁.B.coord occInd = some (.ind ((L₁.E.get (η.map ext.sigs)).block.auxSorts a).head
          ((L₁.E.get (η.map ext.sigs)).block.auxSorts a).sort)
        rw [hblk]; exact hco'
    · dsimp only
      intro r hr_mem
      obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hrhsEq⟩ := hrules r hr_mem
      refine ⟨c, occC, rhs₀.map ext.sigs, hnf, hext.resolve_mono _ _ hresC, ?_,
        reads_map index hext hnd hlev hrhsD,
        projTeleOK_map index hext hnd hrhsP, ?_, ?_⟩
      · cases sSort with
        | inl s => exact hext.coord_mono _ _ hcoC
        | inr a =>
          obtain ⟨hcoC1, haux⟩ := hcoC
          have hcoC1' := hext.coord_mono _ _ hcoC1
          have hAuxLift : ∀ (B₁ : Inductive L₁.ζ ι),
              B₁ = (L₀.E.get η).block.map ext.sigs →
              let aux := B₁.auxSorts a
              let c_aux := c.cast aux.nctors_eq.symm
              L₁.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
              ∀ dec_aux, L₁.B.indDecor aux.head = some dec_aux →
                (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                  (((dec.map ext).ctorPerm (.inr a) c).toMeta j).val =
                    ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                      have hj := j.isLt; have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                      omega⟩).val) ∧
                ((dec.map ext).srcFields (.inr a) c =
                  (Ctx.substN (B₁.auxParams (η.map ext.sigs) a Level.param .var)
                    (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                    ((dec_aux.srcFields (.inl aux.sort) c_aux){B₁.auxLevels a Level.param})).castEnd
                    (by
                      have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                      omega)) := by
            intro B₁ hB₁; subst hB₁
            refine ⟨hcoC1', fun dec_aux₁ hdec_aux₁ => ?_⟩
            obtain ⟨dec_aux₀, hdec_aux₀, rfl⟩ := hdecInj ((L₀.E.get η).block.auxSorts a).head dec_aux₁ hdec_aux₁
            obtain ⟨hperm, hsrc⟩ := haux dec_aux₀ hdec_aux₀
            refine ⟨fun j => hperm j, ?_⟩
            simp only [IndBlockDecor.map, hsrc]
            rw [Ctx.map, Tele.map_castEnd]
            congr 1
            change (Ctx.substN _ _ _).map ext.sigs = _
            rw [ctx_map_substN, Ctx.map_instL]
            simp only [Inductive.auxParams_map]
            rfl
          exact hAuxLift (L₁.E.get (η.map ext.sigs)).block hblk
      · have hty' := hrhsTy.map ext
        rwa [publicRuleRedexPiType_map_env ext] at hty'
      · have hEq' := hrhsEq.map ext
        rw [publicRuleRedexCtx_map_env ext, publicRuleRedexRet_map_env ext,
          publicRuleSaturatedRedex_map_env ext, Expr.map_apps, Expr.map_wkClosed] at hEq'
        exact hEq'
  · intro q hk
    obtain ⟨η, h1, h2, h3, h4⟩ := hquot q hk
    exact ⟨η.map ext.sigs, fun h => by rw [h1 h]; rfl, fun h => by rw [h2 h]; rfl,
      fun h => by rw [h3 h]; rfl, fun h => by rw [h4 h]; rfl⟩

end Leap.SessionTheory
