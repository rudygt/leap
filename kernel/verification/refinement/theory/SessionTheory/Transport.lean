module

public import SessionTheory.Reading
public import SessionTheory.HeadsMap
public import SessionTheory.SigsEmb

/-!
# Readings along a table extension

`TableExt B₀ B₁ ext`: `B₁` extends `B₀` along an environment prefix, keeping every resolution,
coordinate, supported spelling and decoration. Coordinates, named literals, readings and
projection companions move along it (theory paper §3: `TableExt`, `denoteCoord_map`,
`litC_map`, `litN_map`, `reads_map`, `projTeleOK_map`).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-- `B₁` extends `B₀` along `ext`. -/
structure TableExt {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (B₀ : BindingTable H E₀ pre₀) (B₁ : BindingTable H E₁ pre₁)
    (ext : E₀.as ⟶ E₁.as) : Prop where
  pre_sigs : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs ext.sigs
  resolve_mono : ∀ n occ, B₀.resolve n = some occ → B₁.resolve n = some occ
  coord_mono : ∀ occ rc₀, B₀.coord occ = some rc₀ → B₁.coord occ = some (rc₀.map ext.sigs)
  support_mono : ∀ sp occ, B₀.support sp = some occ → B₁.support sp = some occ
  indDecor_mono : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (d : IndBlockDecor E₀ η),
    B₀.indDecor η = some d → B₁.indDecor (η.map ext.sigs) = some (d.map ext)

section Map

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
  {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
  {B₀ : BindingTable H E₀ pre₀} {B₁ : BindingTable H E₁ pre₁}
  {ext : E₀.as ⟶ E₁.as}

theorem denoteCoord_map (hext : TableExt B₀ B₁ ext)
    {ℓ : Nat} {rc : RoleCoord (ζ := ζ₀)} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (hden : denoteCoord E₀ B₀ rc us = some t) :
    denoteCoord E₁ B₁ (rc.map ext.sigs) us = some (t.map ext.sigs) := by
  cases rc with
  | const ck nl η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    exact ⟨ls, hls, rfl⟩
  | ind η s =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    refine ⟨ls, hls, ?_⟩
    rw [← HeadSpec.term_map, indHeadSpec_map ext]
  | ctor η s c =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hden ⊢
    obtain ⟨d, hd, ls, hls, rfl⟩ := hden
    refine ⟨d.map ext, hext.indDecor_mono η d hd, ls, hls, ?_⟩
    rw [← HeadSpec.term_map, ctorHeadSpec_map ext, Ctx.map_instL]
    rfl
  | @recr ι η s =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff] at hden ⊢
    obtain ⟨d, hd, hrest⟩ := hden
    refine ⟨d.map ext, hext.indDecor_mono η d hd, ?_⟩
    change (if d.onlyProp then _ else _) = _ at hrest ⊢
    split at hrest
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrest ⊢
      obtain ⟨ls, hls, rfl⟩ := hrest
      refine ⟨ls, hls, ?_⟩
      rw [← HeadSpec.term_map, recrHeadSpecWithPerm_map ext]
    · rename_i hop
      have hfalse : d.onlyProp = false := by cases h : d.onlyProp <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      cases us with
      | nil => cases hrest
      | cons l rest =>
        cases hls : listToFinFun rest ι.nlevels with
        | none => simp [hls] at hrest
        | some ls =>
          simp only [hls, Option.bind_some, pure, Option.some.injEq] at hrest ⊢
          rw [← hrest, ← HeadSpec.term_map, recrHeadSpecWithPerm_map ext]
  | quotTy η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .type us hH, HeadSpec.term_map _ _⟩
  | quotMk η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .mk us hH, HeadSpec.term_map _ _⟩
  | quotLift η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .lift us hH, HeadSpec.term_map _ _⟩
  | quotInd η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .ind us hH, HeadSpec.term_map _ _⟩

theorem litC_map (hext : TableExt B₀ B₁ ext)
    {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (h : litC E₀ B₀ k us = some t) :
    litC E₁ B₁ k us = some (t.map ext.sigs) := by
  unfold litC at h ⊢
  cases h1 : B₀.support k with
  | none => simp [h1] at h
  | some occ =>
    cases h2 : B₀.coord occ with
    | none => simp [h1, h2] at h
    | some rc =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at h
      simp only [hext.support_mono k occ h1, hext.coord_mono occ rc h2, Option.bind_eq_bind,
        Option.bind_some]
      exact denoteCoord_map hext h

theorem litN_map (hext : TableExt B₀ B₁ ext)
    {ℓ : Nat} : ∀ (k : Nat) {t : Expr ζ₀ ℓ 0},
      litN E₀ B₀ k = some t → litN E₁ B₁ k = some (t.map ext.sigs)
  | 0, _, h => litC_map hext h
  | k + 1, _, h => by
    simp only [litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨s.map ext.sigs, litC_map hext hs, n.map ext.sigs, litN_map hext k hn, rfl⟩

theorem litL_map (hext : TableExt B₀ B₁ ext)
    {ℓ : Nat} : ∀ (cs : List Char) {t : Expr ζ₀ ℓ 0},
      litL E₀ B₀ cs = some t → litL E₁ B₁ cs = some (t.map ext.sigs)
  | [], _, h => by
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    exact ⟨nil_.map ext.sigs, litC_map hext hnil, ch.map ext.sigs, litC_map hext hch, rfl⟩
  | c :: cs, _, h => by
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h
    exact ⟨cons_.map ext.sigs, litC_map hext hcons, ch.map ext.sigs, litC_map hext hch,
      ofN.map ext.sigs, litC_map hext hofN, n.map ext.sigs, litN_map hext c.toNat hn,
      tl.map ext.sigs, litL_map hext cs htl, rfl⟩

theorem litS_map (hext : TableExt B₀ B₁ ext)
    {ℓ : Nat} {s : String} {t : Expr ζ₀ ℓ 0}
    (h : litS E₀ B₀ s = some t) :
    litS E₁ B₁ s = some (t.map ext.sigs) := by
  simp only [litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  exact ⟨ofL.map ext.sigs, litC_map hext hofL, l.map ext.sigs, litL_map hext s.toList hl, rfl⟩

end Map

theorem srcFieldUsed_map_iff {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    (ext : E₀.as ⟶ E₁.as) {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    (dec : IndBlockDecor E₀ η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (j : Nat) :
    SrcFieldUsed (dec.map ext) sSort c j ↔ SrcFieldUsed dec sSort c j := by
  constructor <;> rintro ⟨k, hk, hjk, hm⟩
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map] at hm
    rwa [tele_entry_map, Expr.mentions_map] at hm
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map]
    rwa [tele_entry_map, Expr.mentions_map]

theorem propProjTelescopeOK_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (ext : E₀.as ⟶ E₁.as) (hpre : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs ext.sigs)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ℓ : Nat} {ls : Fin ι.nlevels → Level ℓ} {dec : IndBlockDecor E₀ η} {field : Nat}
    (hok : PropProjTelescopeOK E₀ (pre := pre₀) η sSort c hi ls dec field) :
    PropProjTelescopeOK E₁ (pre := pre₁) (η.map ext.sigs) sSort c hi ls (dec.map ext) field := by
  intro j hjf hjt hused
  obtain ⟨vj, hgp⟩ := hok j hjf hjt ((srcFieldUsed_map_iff ext dec sSort c j).mp hused)
  refine ⟨vj, ?_⟩
  have hgp' := hgp.map ext
  rw [head_map_trans, ← hpre] at hgp'
  exact hgp'

theorem univDenotes_mono {levels₀ levels₁ : Nat → Option (LevelView H)}
    (hlev : ∀ l u, levels₀ l = some u → levels₁ l = some u)
    {ps : List H} {hnodup : ps.Nodup} {l : H} {u : Level ps.length}
    (h : UnivDenotes index levels₀ ps hnodup l u) :
    UnivDenotes index levels₁ ps hnodup l u := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, ?_, rfl⟩
  induction hr with
  | zero hc => exact .zero (hlev _ _ hc)
  | succ hc _ ih => exact .succ (hlev _ _ hc) ih
  | max hc _ _ ih1 ih2 => exact .max (hlev _ _ hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (hlev _ _ hc) ih1 ih2
  | param hc hi => exact .param (hlev _ _ hc) hi

/-- `reads_map`: a reading moves along a table extension and to larger cells. -/
theorem reads_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable H E₀ pre₀} {B₁ : BindingTable H E₁ pre₁}
    {ext : E₀.as ⟶ E₁.as} (hext : TableExt B₀ B₁ ext)
    {nodes₀ nodes₁ : Nat → Option (NodeView H)}
    {levels₀ levels₁ : Nat → Option (LevelView H)}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    (hlev : ∀ l u, levels₀ l = some u → levels₁ l = some u)
    {ps : List H} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele ζ₀ ps.length n m} {φ : H → Option (Var n)}
    {e : H} {e' : Expr ζ₀ ps.length n}
    (hden : ExprDenotes index E₀ .all B₀ nodes₀ levels₀ ps hnodup Ξ φ e e') :
    ExprDenotes index E₁ .all B₁ nodes₁ levels₁ ps hnodup (localTeleMap ext.sigs Ξ) φ e
      (e'.map ext.sigs) := by
  induction hden with
  | bound hlt hc => exact .bound hlt (hnd _ _ hc)
  | free hc hfv => exact .free (hnd _ _ hc) hfv
  | sort hc hu => exact .sort (hnd _ _ hc) (univDenotes_mono index hlev hu)
  | const hc hres hco hls hdt =>
    rw [Expr.map_wkClosed]
    exact .const (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hls.imp fun _ _ h => univDenotes_mono index hlev h) (denoteCoord_map hext hdt)
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | natLit hc hlit =>
    rw [Expr.map_wkClosed]
    exact .natLit (hnd _ _ hc) (litN_map hext _ hlit)
  | strLit hc hlit =>
    rw [Expr.map_wkClosed]
    exact .strLit (hnd _ _ hc) (litS_map hext hlit)
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty _ hgp ihs =>
    rw [canonicalProjTerm_map ext, head_map_trans, ← hext.pre_sigs]
    have hsty' := hsty.map (K₂ := .all) ext (fun _ _ _ => trivial)
    rw [← localTeleMap_toCtx ext.sigs Ξ] at hsty'
    have hsubEq : (s'.subst Ξ.letSubst).map ext.sigs =
        (s'.map ext.sigs).subst (localTeleMap ext.sigs Ξ).letSubst := by
      rw [Expr.map_subst, localTeleMap_letSubst]; rfl
    have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim).map ext.sigs =
        .ind (η.map ext.sigs) sSort ls
          (fun p => ((ps_raw p).map ext.sigs).subst (localTeleMap ext.sigs Ξ).letSubst) hi.elim := by
      simp only [Expr.map]
      congr 1
      · funext p; rw [Expr.map_subst, localTeleMap_letSubst]; rfl
      · funext i; exact hi.elim i
    rw [hsubEq, hpsEq] at hsty'
    have hgp' := hgp.1.map ext
    rw [head_map_trans, ← hext.pre_sigs] at hgp'
    exact .proj (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs hsty' (fun _ => trivial)
      ⟨hgp', propProjTelescopeOK_map ext hext.pre_sigs hgp.2⟩

/-- `projTeleOK_map`: the projection companion moves like the reading. -/
theorem projTeleOK_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable H E₀ pre₀} {B₁ : BindingTable H E₁ pre₁}
    {ext : E₀.as ⟶ E₁.as} (hext : TableExt B₀ B₁ ext)
    {nodes₀ nodes₁ : Nat → Option (NodeView H)}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ℓ n : Nat} {e : H} {e' : Expr ζ₀ ℓ n}
    (hpt : ProjTeleOK index E₀ B₀ nodes₀ e e') :
    ProjTeleOK index E₁ B₁ nodes₁ e (e'.map ext.sigs) := by
  induction hpt with
  | bound hc => exact .bound (hnd _ _ hc)
  | free hc => exact .free (hnd _ _ hc)
  | sort hc => exact .sort (hnd _ _ hc)
  | const hc => exact .const (hnd _ _ hc)
  | natLit hc => exact .natLit (hnd _ _ hc)
  | strLit hc => exact .strLit (hnd _ _ hc)
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | @proj ι η ℓ n e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hok ihs =>
    rw [canonicalProjTerm_map ext, head_map_trans, ← hext.pre_sigs]
    exact .proj (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs
      (propProjTelescopeOK_map ext hext.pre_sigs hok)

end Leap.SessionTheory
