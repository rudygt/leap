module

public import SessionTheory.Inductive.Certified
public import SessionTheory.Discover
public import ModuleTheory.HeadTransport
public import ModuleTheory.Placement
public import ModuleTheory.ReadingCoherence
public import ModuleTheory.RuleWitnesses
import Mathlib.Tactic.FinCases

/-! # Transport of readings at relocated operands -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement
open Leap.SessionTheory (BindingTable Cells NodeView DExpr DExprReadsIn ExprDenotes ExprDenotesC UnivDenotes denoteCoord litC litN litL litS)

variable {H : Type} {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as} {ℓ : Nat}

def DecorPlaced (B₁ : BindingTable H E₁ pre₁) (B₂ : BindingTable H E₂ pre₂)
    (r : HeadRen ζ₁ ζ₂) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (d : IndBlockDecor E₁ η),
    B₁.indDecor η = some d → B₂.indDecor (r.apply η) = some (indBlockDecorMapHead r d)

def SupportPlaced (B₁ : BindingTable H E₁ pre₁) (B₂ : BindingTable H E₂ pre₂)
    (r : HeadRen ζ₁ ζ₂) (spellings : List Lean.Name) : Prop :=
  ∀ k ∈ spellings, ∀ o rc, B₁.support k = some o → B₁.coord o = some rc →
    ∃ o', B₂.support k = some o' ∧ B₂.coord o' = some (roleCoordMapHead r rc)

theorem denoteCoord_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {B₁ : BindingTable H E₁ pre₁} {B₂ : BindingTable H E₂ pre₂}
    (hDecor : DecorPlaced B₁ B₂ r)
    {rc : RoleCoord (ζ := ζ₁)} {us : List (Level ℓ)} {t : Expr ζ₁ ℓ 0}
    (h : denoteCoord E₁ B₁ rc us = some t) :
    denoteCoord E₂ B₂ (roleCoordMapHead r rc) us = some (t.mapHead r) := by
  cases rc with
  | const k nl η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨ls, hls, rfl⟩ := h
    exact ⟨ls, hls, rfl⟩
  | ind η s =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨ls, hls, rfl⟩ := h
    refine ⟨ls, hls, ?_⟩
    symm
    apply headSpec_term_mapHead r _ _ rfl
    · simp only [indHeadSpec, Ctx.mapHead_instL, Inductive.argTele, Ctx.mapHead_append,
        hE.get_block η, inductiveMapHead, Tele.castEnd]
    · simp [indHeadSpec]; rfl
  | ctor η s c =>
    simp only [denoteCoord, roleCoordMapHead, bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨d, hd, ls, hls, rfl⟩ := h
    refine ⟨indBlockDecorMapHead r d, hDecor η d hd, ls, hls, ?_⟩
    symm
    apply headSpec_term_mapHead r _ _ rfl
    · simp only [ctorHeadSpec, Ctx.mapHead_append, Ctx.mapHead_instL, hE.get_block η,
        inductiveMapHead, indBlockDecorMapHead, Tele.castEnd]
    · simp [ctorHeadSpec, indBlockDecorMapHead]; rfl
  | recr η s =>
    simp only [denoteCoord, roleCoordMapHead, bind, Option.bind_eq_some_iff,
      Option.pure_def] at h ⊢
    obtain ⟨d, hd, hrest⟩ := h
    refine ⟨indBlockDecorMapHead r d, hDecor η d hd, ?_⟩
    have hrecTerm : ∀ (ls : Fin _ → Level ℓ) (l : Level ℓ),
        (recrHeadSpecWithPerm E₁ η s ls l d).term.mapHead r =
          (recrHeadSpecWithPerm E₂ (r.apply η) s ls l (indBlockDecorMapHead r d)).term := by
      intro ls l
      apply headSpec_term_mapHead r _ _ rfl
      · simpa [recrHeadSpecWithPerm, Tele.castEnd] using publicRecrTele_mapHead hE η s ls l d
      · simp only [recrHeadSpecWithPerm, Expr.mapHead]
        congr 1
        funext t c
        simp only [ctx_lam_mapHead, env_allCaseTele_mapHead hE, expr_apps_mapHead, Expr.mapHead]
        rfl
    change (if d.onlyProp = true then _ else _) = _ at hrest ⊢
    split at hrest
    · next hop =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hrest ⊢
      obtain ⟨ls, hls, rfl⟩ := hrest
      exact ⟨ls, hls, (hrecTerm ls .zero).symm⟩
    · next hop =>
      rw [ite_eq_right hop]
      cases us with
      | nil => cases hrest
      | cons l rest =>
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hrest ⊢
        obtain ⟨ls, hls, rfl⟩ := hrest
        exact ⟨ls, hls, (hrecTerm ls l).symm⟩
  | quotTy η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        exact ⟨_, rfl, by simp [HeadSpec.term, Quot.relType]⟩
  | quotMk η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        exact ⟨_, rfl, by simp [HeadSpec.term, Quot.relType]⟩
  | quotLift η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | nil => cases hH
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => cases hH
        | nil =>
          simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          refine ⟨_, rfl, ?_⟩
          simp [HeadSpec.term, Quot.relType, Quot.compatType, hE.get_eqHead η]
          constructor <;> (funext i; fin_cases i <;> rfl)
  | quotInd η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        exact ⟨_, rfl, by simp [HeadSpec.term, Quot.relType, Quot.motiveType, Quot.minorType]⟩

def natLitNames : List Lean.Name := [`Nat, `Nat.zero, `Nat.succ]

def strLitNames : List Lean.Name :=
  [`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons] ++ natLitNames

section LiteralTransport

variable {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
  {B₁ : BindingTable H E₁ pre₁} {B₂ : BindingTable H E₂ pre₂} (hDecor : DecorPlaced B₁ B₂ r)

include hE hDecor

theorem litC_mapHead {names : List Lean.Name} (support : SupportPlaced B₁ B₂ r names)
    {k : Lean.Name} (hk : k ∈ names)
    {us : List (Level ℓ)} {t : Expr ζ₁ ℓ 0} (h : litC E₁ B₁ k us = some t) :
    litC E₂ B₂ k us = some (t.mapHead r) := by
  simp only [litC, bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨rc, ⟨o, hs, hc⟩, hd⟩ := h
  obtain ⟨o', hs', hc'⟩ := support k hk o rc hs hc
  exact ⟨roleCoordMapHead r rc, ⟨o', hs', hc'⟩, denoteCoord_mapHead hE hDecor hd⟩

theorem litN_mapHead (support : SupportPlaced B₁ B₂ r natLitNames)
    {k : Nat} {t : Expr ζ₁ ℓ 0} (h : litN E₁ B₁ k = some t) :
    litN E₂ B₂ k = some (t.mapHead r) := by
  induction k generalizing t with
  | zero => exact litC_mapHead hE hDecor support (by simp [natLitNames]) h
  | succ k ih =>
    simp only [litN, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨s.mapHead r, litC_mapHead hE hDecor support (by simp [natLitNames]) hs,
      n.mapHead r, ih hn, rfl⟩

theorem litL_mapHead (support : SupportPlaced B₁ B₂ r strLitNames)
    {cs : List Char} {t : Expr ζ₁ ℓ 0} (h : litL E₁ B₁ cs = some t) :
    litL E₂ B₂ cs = some (t.mapHead r) := by
  have nat : SupportPlaced B₁ B₂ r natLitNames :=
    fun k hk => support k (List.mem_append_right _ hk)
  induction cs generalizing t with
  | nil =>
    simp only [litL, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hn, ch, hc, rfl⟩ := h
    exact ⟨nil_.mapHead r, litC_mapHead hE hDecor support (by simp [strLitNames]) hn,
      ch.mapHead r, litC_mapHead hE hDecor support (by simp [strLitNames]) hc, rfl⟩
  | cons c cs ih =>
    simp only [litL, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofNat, hof, n, hn, tl, htl, rfl⟩ := h
    exact ⟨cons_.mapHead r, litC_mapHead hE hDecor support (by simp [strLitNames]) hcons,
      ch.mapHead r, litC_mapHead hE hDecor support (by simp [strLitNames]) hch,
      ofNat.mapHead r, litC_mapHead hE hDecor support (by simp [strLitNames]) hof,
      n.mapHead r, litN_mapHead hE hDecor nat hn, tl.mapHead r, ih htl, rfl⟩

theorem litS_mapHead (support : SupportPlaced B₁ B₂ r strLitNames)
    {s : String} {t : Expr ζ₁ ℓ 0} (h : litS E₁ B₁ s = some t) :
    litS E₂ B₂ s = some (t.mapHead r) := by
  simp only [litS, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hof, l, hl, rfl⟩ := h
  exact ⟨ofL.mapHead r, litC_mapHead hE hDecor support (by simp [strLitNames]) hof,
    l.mapHead r, litL_mapHead hE hDecor support hl, rfl⟩

end LiteralTransport

def NodeView.declarations : NodeView Nat → List Nat
  | .const n _ | .proj n _ _ => [n]
  | _ => []

def NodeView.spellings : NodeView Nat → List Lean.Name
  | .natLit _ => natLitNames
  | .strLit _ => strLitNames
  | _ => []

structure TreeBindingsPlaced (a : Cells Nat) (ρ : Reloc) (root : Nat)
    (B₁ : BindingTable Nat E₁ pre₁) (B₂ : BindingTable Nat E₂ pre₂)
    (r : HeadRen ζ₁ ζ₂) : Prop where
  seed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
    (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs
  decor : DecorPlaced B₁ B₂ r
  decl : ∀ {i cell}, Below a.node NodeView.children root i → a.node i = some cell →
    ∀ n ∈ NodeView.declarations cell, ∀ o rc, B₁.resolve n = some o → B₁.coord o = some rc →
      ∃ o', B₂.resolve (ρ.decl n) = some o' ∧ B₂.coord o' = some (roleCoordMapHead r rc)
  support : ∀ {i cell}, Below a.node NodeView.children root i → a.node i = some cell →
    SupportPlaced B₁ B₂ r (NodeView.spellings cell)

private theorem propProjTelescopeOK_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (seed : r.apply (Head.here.map pre₁.sigs) = Head.here.map pre₂.sigs)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))} {ls : Fin ι.nlevels → Level ℓ}
    {d : IndBlockDecor E₁ η} {field : Nat}
    (proj : Leap.SessionTheory.PropProjTelescopeOK E₁ (pre := pre₁) η s c hi ls d field) :
    Leap.SessionTheory.PropProjTelescopeOK E₂ (pre := pre₂) (r.apply η) s c hi ls
      (indBlockDecorMapHead r d) field := by
  intro j hj hArity used
  obtain ⟨k, hk, hjk, useField⟩ := used
  have source : Leap.SessionTheory.SrcFieldUsed d s c j := by
    refine ⟨k, hk, hjk, ?_⟩
    simp only [indBlockDecorMapHead, ctx_entry_mapHead, expr_mentions_mapHead] at useField
    exact useField
  obtain ⟨v, hProj⟩ := proj j hj hArity source
  refine ⟨v, ?_⟩
  rw [← seed]
  exact genericProjOK_mapHead hE hProj

/-- The companion projection certificates follow the same cells and declaration placements. -/
theorem projTeleOK_placed {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {B₁ : BindingTable Nat E₁ pre₁} {B₂ : BindingTable Nat E₂ pre₂}
    (placed : TreePlaced a b ρ root) (bindings : TreeBindingsPlaced a ρ root B₁ B₂ r)
    {n e : Nat} {t : Expr ζ₁ ℓ n}
    (h : Leap.SessionTheory.ProjTeleOK id E₁ B₁ a.node e t)
    (below : Below a.node NodeView.children root e) :
    Leap.SessionTheory.ProjTeleOK id E₂ B₂ b.node (ρ.node e) (t.mapHead r) := by
  induction h with
  | bound hn => exact .bound (placed.node below hn)
  | free hn => exact .free (placed.node below hn)
  | sort hn => exact .sort (placed.node below hn)
  | const hn => exact .const (placed.node below hn)
  | natLit hn => exact .natLit (placed.node below hn)
  | strLit hn => exact .strLit (placed.node below hn)
  | app hn _ _ ihf iha =>
    exact .app (placed.node below hn)
      (ihf (.child below hn (by simp [NodeView.children])))
      (iha (.child below hn (by simp [NodeView.children])))
  | lam hn _ _ iht ihb =>
    exact .lam (placed.node below hn)
      (iht (.child below hn (by simp [NodeView.children])))
      (ihb (.child below hn (by simp [NodeView.children])))
  | pi hn _ _ iht ihb =>
    exact .pi (placed.node below hn)
      (iht (.child below hn (by simp [NodeView.children])))
      (ihb (.child below hn (by simp [NodeView.children])))
  | letE hn _ _ _ iht ihv ihb =>
    exact .letE (placed.node below hn)
      (iht (.child below hn (by simp [NodeView.children])))
      (ihv (.child below hn (by simp [NodeView.children])))
      (ihb (.child below hn (by simp [NodeView.children])))
  | @proj ι η ℓ n e owner idx subj tSubj occ s c hi ls l psRaw fieldIdx d
      hn hres hc hd hUnique hlt hfi _ hProj ih =>
    obtain ⟨_, hres', hc'⟩ := bindings.decl below hn _ (by simp [NodeView.declarations]) _ _ hres hc
    have hCert := propProjTelescopeOK_mapHead hE bindings.seed hProj
    have hTerm := canonicalProjTerm_mapHead hE η (Head.here.map pre₁.sigs) hi ls l psRaw fieldIdx tSubj
    rw [hTerm, bindings.seed]
    exact .proj (placed.node below hn) hres' hc' (bindings.decor η d hd) hUnique hlt hfi
      (ih (.child below hn (by simp [NodeView.children]))) hCert

def arityExpr {ζ : Sigs} {u v n : Nat} (h : u = v) (e : Expr ζ u n) : Expr ζ v n :=
  h ▸ e

def arityTele {ζ : Sigs} {u v n m : Nat} (h : u = v) (Ξ : LocalTele ζ u n m) :
    LocalTele ζ v n m :=
  h ▸ Ξ

section Arity

variable {ζ : Sigs} {u v n m : Nat} (h : u = v)

@[simp] private theorem arityExpr_var (i : Var n) :
    arityExpr h (Expr.var (ζ := ζ) i) = .var i := by cases h; rfl

@[simp] private theorem arityExpr_sort (l : Level u) :
    arityExpr h (Expr.sort (ζ := ζ) (n := n) l) = .sort (cast (congrArg Level h) l) := by
  cases h
  rfl

@[simp] private theorem arityExpr_app (f a : Expr ζ u n) :
    arityExpr h (.app f a) = .app (arityExpr h f) (arityExpr h a) := by cases h; rfl

@[simp] private theorem arityExpr_lam (d : Expr ζ u n) (b : Expr ζ u (n + 1)) :
    arityExpr h (.lam d b) = .lam (arityExpr h d) (arityExpr h b) := by cases h; rfl

@[simp] private theorem arityExpr_pi (d : Expr ζ u n) (b : Expr ζ u (n + 1)) :
    arityExpr h (.forallE d b) = .forallE (arityExpr h d) (arityExpr h b) := by cases h; rfl

@[simp] private theorem arityExpr_let (t value : Expr ζ u n) (b : Expr ζ u (n + 1)) :
    arityExpr h (.letE t value b) = .letE (arityExpr h t) (arityExpr h value) (arityExpr h b) := by
  cases h
  rfl

@[simp] private theorem arityExpr_wkClosed (e : Expr ζ u 0) :
    arityExpr h (e.wkClosed (n := n)) = (arityExpr h e).wkClosed := by cases h; rfl

@[simp] private theorem arityTele_snocVar (Ξ : LocalTele ζ u n m) (t : Expr ζ u n) :
    arityTele h (Ξ.snocVar t) = (arityTele h Ξ).snocVar (arityExpr h t) := by cases h; rfl

@[simp] private theorem arityTele_snocLet (Ξ : LocalTele ζ u n m) (t value : Expr ζ u n) :
    arityTele h (Ξ.snocLet t value) = (arityTele h Ξ).snocLet (arityExpr h t) (arityExpr h value) := by
  cases h
  rfl

private theorem denoteCoord_arity {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {rc : RoleCoord (ζ := ζ)} {us : List (Level u)} {t : Expr ζ u 0}
    (read : denoteCoord E B rc us = some t) :
    denoteCoord E B rc (us.map (cast (congrArg Level h))) = some (arityExpr h t) := by
  cases h
  have hCast : (cast (congrArg Level (rfl : u = u)) : Level u → Level u) = id := rfl
  simpa only [arityExpr, hCast, List.map_id] using read

private theorem litN_arity {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {k : Nat} {t : Expr ζ u 0} (read : litN E B k = some t) :
    litN E B k = some (arityExpr h t) := by
  cases h
  exact read

private theorem litS_arity {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {s : String} {t : Expr ζ u 0} (read : litS E B s = some t) :
    litS E B s = some (arityExpr h t) := by
  cases h
  exact read

end Arity

private theorem univList_placed {a b : Cells Nat} {ρ : Reloc} {root i : Nat} {cell : NodeView Nat}
    (placed : TreePlaced a b ρ root) (below : Below a.node NodeView.children root i)
    (cellAt : a.node i = some cell)
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {xs : List Nat} {ys : List (Level ps.length)}
    (read : List.Forall₂ (UnivDenotes id a.level ps hn) xs ys)
    (levels : ∀ x ∈ xs, x ∈ NodeView.levels cell) :
    List.Forall₂ (UnivDenotes id b.level (ps.map ρ.name) hm) (xs.map ρ.level)
      (ys.map (cast (congrArg Level (List.length_map _).symm))) := by
  induction read with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (univDenotes_placed placed below cellAt (levels _ (by simp)) hm h)
      (ih fun x hx => levels x (List.mem_cons_of_mem _ hx))

private theorem stageSubject_arity {ζ : Sigs} {u v n m : Nat} (h : u = v)
    {E : Env ζ} {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level u} {Γ : LocalTele ζ u n m} {t : Expr ζ u n}
    {ps : Fin ι.nparams → Expr ζ u n} {hi : IsEmpty (Fin (ι.nindices s))}
    (typed : DefeqR E K Γ.toCtx (t.subst Γ.letSubst) (t.subst Γ.letSubst)
      (.ind η s ls (fun j => (ps j).subst Γ.letSubst) hi.elim)) :
    let Γ' := arityTele h Γ
    let t' := arityExpr h t
    DefeqR E K Γ'.toCtx (t'.subst Γ'.letSubst) (t'.subst Γ'.letSubst)
      (.ind η s (fun j => cast (congrArg Level h) (ls j))
        (fun j => (arityExpr h (ps j)).subst Γ'.letSubst) hi.elim) := by
  cases h
  exact typed

private theorem telescopeProjOK_arity {ζ : Sigs} {u v : Nat} (h : u = v)
    {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {seed : Head ζ (.inductive PUnit.sig)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))} {ls : Fin ι.nlevels → Level u} {l : Level u}
    {p : Perm (ι.allCtorArity (.inl s) c)} {Δ : Metalean.Ctx ζ ι.nlevels ι.nparams
      (ι.nparams + ι.allCtorArity (.inl s) c)} {idx : Fin (ι.allCtorArity (.inl s) c)}
    (proj : TelescopeProjOK E η seed s c hi ls l p Δ idx) :
    TelescopeProjOK E η seed s c hi (fun j => cast (congrArg Level h) (ls j))
      (cast (congrArg Level h) l) p Δ idx := by
  cases h
  exact proj

private theorem canonicalProjTerm_arity {ζ : Sigs} {u v n : Nat} (h : u = v)
    {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {seed : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level u} {l : Level u}
    {ps : Fin ι.nparams → Expr ζ u n}
    {field : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields} {t : Expr ζ u n} :
    arityExpr h (canonicalProjTerm E η seed s c hi ls l ps field t) =
      canonicalProjTerm E η seed s c hi (fun j => cast (congrArg Level h) (ls j))
        (cast (congrArg Level h) l) (fun j => arityExpr h (ps j)) field (arityExpr h t) := by
  cases h
  rfl

/-- A reading follows the relocated cells and the head map at every operand it reaches. -/
theorem reads_placed {r : HeadRen ζ₁ ζ₂} {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂}
    (hE : EnvMap E₁ E₂ r) (hK : MapsToHeadRen K₁ r K₂)
    {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {B₁ : BindingTable Nat E₁ pre₁} {B₂ : BindingTable Nat E₂ pre₂}
    (placed : TreePlaced a b ρ root) (bindings : TreeBindingsPlaced a ρ root B₁ B₂ r)
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {n m : Nat} {Ξ : LocalTele ζ₁ ps.length n m} {free : Nat → Option (Var n)}
    {e : Nat} {t : Expr ζ₁ ps.length n}
    (read : ExprDenotes id E₁ K₁ B₁ a.node a.level ps hn Ξ free e t)
    (below : Below a.node NodeView.children root e) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    ExprDenotes id E₂ K₂ B₂ b.node b.level (ps.map ρ.name) hm
      (arityTele hlen (localTeleMapHead r Ξ)) free (ρ.node e) (arityExpr hlen (t.mapHead r)) := by
  dsimp only
  let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
  induction read with
  | bound hlt hn =>
    simp only [Expr.mapHead, arityExpr_var]
    exact .bound hlt (placed.node below hn)
  | free hn hf =>
    simp only [Expr.mapHead, arityExpr_var]
    exact .free (placed.node below hn) hf
  | sort hn hu =>
    simp only [Expr.mapHead, arityExpr_sort]
    exact .sort (placed.node below hn)
      (univDenotes_placed placed below hn (by simp [NodeView.levels]) hm hu)
  | const hn hres hc hus hden =>
    obtain ⟨_, hres', hc'⟩ := bindings.decl below hn _ (by simp [NodeView.declarations]) _ _ hres hc
    rw [expr_wkClosed_mapHead, arityExpr_wkClosed]
    exact .const (placed.node below hn) hres' hc'
      (univList_placed placed below hn hm hus (fun _ hx => hx))
      (denoteCoord_arity hlen (denoteCoord_mapHead hE bindings.decor hden))
  | app hn _ _ ihf iha =>
    simp only [Expr.mapHead, arityExpr_app]
    exact .app (placed.node below hn) (ihf (.child below hn (by simp [NodeView.children])))
      (iha (.child below hn (by simp [NodeView.children])))
  | lam hn _ _ iht ihb =>
    simp only [Expr.mapHead, arityExpr_lam]
    exact .lam (placed.node below hn) (iht (.child below hn (by simp [NodeView.children])))
      (by simpa only [localTeleMapHead, arityTele_snocVar] using
        ihb (.child below hn (by simp [NodeView.children])))
  | pi hn _ _ iht ihb =>
    simp only [Expr.mapHead, arityExpr_pi]
    exact .pi (placed.node below hn) (iht (.child below hn (by simp [NodeView.children])))
      (by simpa only [localTeleMapHead, arityTele_snocVar] using
        ihb (.child below hn (by simp [NodeView.children])))
  | letE hn _ _ _ iht ihv ihb =>
    simp only [Expr.mapHead, arityExpr_let]
    exact .letE (placed.node below hn) (iht (.child below hn (by simp [NodeView.children])))
      (ihv (.child below hn (by simp [NodeView.children])))
      (by simpa only [localTeleMapHead, arityTele_snocLet] using
        ihb (.child below hn (by simp [NodeView.children])))
  | natLit hn hlit =>
    rw [expr_wkClosed_mapHead, arityExpr_wkClosed]
    exact .natLit (placed.node below hn)
      (litN_arity hlen (litN_mapHead hE bindings.decor (bindings.support below hn) hlit))
  | strLit hn hlit =>
    rw [expr_wkClosed_mapHead, arityExpr_wkClosed]
    exact .strLit (placed.node below hn)
      (litS_arity hlen (litS_mapHead hE bindings.decor (bindings.support below hn) hlit))
  | @proj ι η n m Ξ free e owner idx subj tSubj occ s c hi ls l psRaw fieldIdx d
      hn hres hc hd hUnique hlt hfi _ hty hStage hProj ih =>
    obtain ⟨_, hres', hc'⟩ := bindings.decl below hn _ (by simp [NodeView.declarations]) _ _ hres hc
    have hd' := bindings.decor η d hd
    have hMapped := defeqR_mapHead hE hK hty
    rw [← localTeleMapHead_toCtx r Ξ] at hMapped
    simp only [Expr.mapHead_subst, Expr.mapHead, ← localTeleMapHead_letSubst r Ξ] at hMapped
    have noIndices : (fun i => (hi.elim i : Expr ζ₁ ps.length m).mapHead r) = hi.elim :=
      funext fun i => hi.elim i
    rw [noIndices] at hMapped
    have hProj' := telescopeProjOK_mapHead hE hProj
    rw [bindings.seed] at hProj'
    have hTerm := canonicalProjTerm_mapHead hE η (Head.here.map pre₁.sigs) hi ls l psRaw fieldIdx tSubj
    rw [hTerm, bindings.seed, canonicalProjTerm_arity]
    exact .proj (placed.node below hn) hres' hc' hd' hUnique hlt hfi
      (ih (.child below hn (by simp [NodeView.children]))) (stageSubject_arity hlen hMapped)
      (fun k => hK η k (hStage k)) (telescopeProjOK_arity hlen hProj')

private theorem genericProjOK_arity {ζ : Sigs} {u v : Nat} (h : u = v)
    {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {seed : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level u} {l : Level u}
    {field : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (proj : GenericProjOK E η seed s c hi ls l field) :
    GenericProjOK E η seed s c hi (fun j => cast (congrArg Level h) (ls j))
      (cast (congrArg Level h) l) field := by
  cases h
  exact proj

/-- A staged reading transports its selected projection certificates from
the predecessor as well as its reading in the extended environment. -/
theorem certifiedReads_placed {r : HeadRen ζ₁ ζ₂} {ιB : IndSig}
    {I : Inductive ζ₁ ιB} {J : Inductive ζ₂ ιB}
    (hBase : EnvMap E₁ E₂ r)
    (baseSeed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs)
    {K₁ : HeadRuleSet (ζ₁.snoc (.inductive ιB))} {K₂ : HeadRuleSet (ζ₂.snoc (.inductive ιB))}
    (hE : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive J)) (r.liftSelf (.inductive ιB)))
    (hK : MapsToHeadRen K₁ (r.liftSelf (.inductive ιB)) K₂)
    {next₁ : punitEnv.as ⟶ (E₁.snoc (.inductive I)).as}
    {next₂ : punitEnv.as ⟶ (E₂.snoc (.inductive J)).as}
    {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {B₁ : BindingTable Nat (E₁.snoc (.inductive I)) next₁}
    {B₂ : BindingTable Nat (E₂.snoc (.inductive J)) next₂}
    (placed : TreePlaced a b ρ root)
    (bindings : TreeBindingsPlaced a ρ root B₁ B₂ (r.liftSelf (.inductive ιB)))
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {n m : Nat} {Ξ : LocalTele (ζ₁.snoc (.inductive ιB)) ps.length n m} {free : Nat → Option (Var n)}
    {e : Nat} {t : Expr (ζ₁.snoc (.inductive ιB)) ps.length n}
    (read : ExprDenotesC id E₁ pre₁ I K₁ B₁ a.node a.level ps hn Ξ free e t)
    (below : Below a.node NodeView.children root e) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := r.liftSelf (.inductive ιB)
    ExprDenotesC id E₂ pre₂ J K₂ B₂ b.node b.level (ps.map ρ.name) hm
      (arityTele hlen (localTeleMapHead extended Ξ)) free (ρ.node e)
      (arityExpr hlen (t.mapHead extended)) := by
  dsimp only
  let extended := r.liftSelf (.inductive ιB)
  let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
  induction read with
  | bound hlt hn =>
    simp only [Expr.mapHead, arityExpr_var]
    exact .bound hlt (placed.node below hn)
  | free hn hf =>
    simp only [Expr.mapHead, arityExpr_var]
    exact .free (placed.node below hn) hf
  | sort hn hu =>
    simp only [Expr.mapHead, arityExpr_sort]
    exact .sort (placed.node below hn)
      (univDenotes_placed placed below hn (by simp [NodeView.levels]) hm hu)
  | const hn hres hc hus hden =>
    obtain ⟨_, hres', hc'⟩ := bindings.decl below hn _ (by simp [NodeView.declarations]) _ _ hres hc
    rw [expr_wkClosed_mapHead, arityExpr_wkClosed]
    exact .const (placed.node below hn) hres' hc'
      (univList_placed placed below hn hm hus (fun _ hx => hx))
      (denoteCoord_arity hlen (denoteCoord_mapHead hE bindings.decor hden))
  | app hn _ _ ihf iha =>
    simp only [Expr.mapHead, arityExpr_app]
    exact .app (placed.node below hn) (ihf (.child below hn (by simp [NodeView.children])))
      (iha (.child below hn (by simp [NodeView.children])))
  | lam hn _ _ iht ihb =>
    simp only [Expr.mapHead, arityExpr_lam]
    exact .lam (placed.node below hn) (iht (.child below hn (by simp [NodeView.children])))
      (by simpa only [localTeleMapHead, arityTele_snocVar] using
        ihb (.child below hn (by simp [NodeView.children])))
  | pi hn _ _ iht ihb =>
    simp only [Expr.mapHead, arityExpr_pi]
    exact .pi (placed.node below hn) (iht (.child below hn (by simp [NodeView.children])))
      (by simpa only [localTeleMapHead, arityTele_snocVar] using
        ihb (.child below hn (by simp [NodeView.children])))
  | letE hn _ _ _ iht ihv ihb =>
    simp only [Expr.mapHead, arityExpr_let]
    exact .letE (placed.node below hn) (iht (.child below hn (by simp [NodeView.children])))
      (ihv (.child below hn (by simp [NodeView.children])))
      (by simpa only [localTeleMapHead, arityTele_snocLet] using
        ihb (.child below hn (by simp [NodeView.children])))
  | natLit hn hlit =>
    rw [expr_wkClosed_mapHead, arityExpr_wkClosed]
    exact .natLit (placed.node below hn)
      (litN_arity hlen (litN_mapHead hE bindings.decor (bindings.support below hn) hlit))
  | strLit hn hlit =>
    rw [expr_wkClosed_mapHead, arityExpr_wkClosed]
    exact .strLit (placed.node below hn)
      (litS_arity hlen (litS_mapHead hE bindings.decor (bindings.support below hn) hlit))
  | @proj ι η₀ n m Ξ free e owner idx subj tSubj occ s c hi ls l psRaw fieldIdx d
      hn hres hc hd hUnique hlt hfi _ hty hStage hProj hGeneric ih =>
    obtain ⟨_, hres', hc'⟩ := bindings.decl below hn _ (by simp [NodeView.declarations]) _ _ hres hc
    have hd' := bindings.decor η₀.there d hd
    have hMapped := defeqR_mapHead hE hK hty
    rw [← localTeleMapHead_toCtx extended Ξ] at hMapped
    simp only [Expr.mapHead_subst, Expr.mapHead, ← localTeleMapHead_letSubst (r.liftSelf (.inductive ιB)) Ξ] at hMapped
    have noIndices : (fun i => (hi.elim i : Expr (ζ₁.snoc (.inductive ιB)) ps.length m).mapHead extended) = hi.elim :=
      funext fun i => hi.elim i
    rw [noIndices] at hMapped
    have hProj' := telescopeProjOK_mapHead hE hProj
    rw [bindings.seed] at hProj'
    have hTerm := canonicalProjTerm_mapHead hE η₀.there (Head.here.map next₁.sigs) hi ls l psRaw fieldIdx tSubj
    rw [hTerm, bindings.seed, canonicalProjTerm_arity]
    refine .proj (placed.node below hn) hres' hc' hd' hUnique hlt hfi
      (ih (.child below hn (by simp [NodeView.children]))) (stageSubject_arity hlen hMapped)
      (fun k => hK η₀.there k (hStage k)) (telescopeProjOK_arity hlen hProj') ?_
    have selector := genericProjOK_mapHead hBase hGeneric
    rw [baseSeed] at selector
    exact genericProjOK_arity hlen selector

/-- The auxiliary registry's decoded parameter trees read at their placed
heads. Their structural universe parameter names are unchanged. -/
theorem dExprReadsIn_mapHead {r : HeadRen ζ₁ ζ₂} {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂}
    (hE : EnvMap E₁ E₂ r) (hK : MapsToHeadRen K₁ r K₂)
    {B₁ : BindingTable H E₁ pre₁} {B₂ : BindingTable H E₂ pre₂}
    (seed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs)
    (decor : DecorPlaced B₁ B₂ r)
    {Hd He : Type} {f : Hd → He} {head : Hd → Leap.SessionTheory.Placement → Prop}
    {head' : He → Leap.SessionTheory.Placement → Prop}
    (roles : ∀ h o rc, head h o → B₁.coord o = some rc →
      ∃ o', head' (f h) o' ∧ B₂.coord o' = some (roleCoordMapHead r rc))
    (natSupport : SupportPlaced B₁ B₂ r natLitNames)
    (strSupport : SupportPlaced B₁ B₂ r strLitNames)
    {ps : List Lean.Name} {n m : Nat} {Ξ : LocalTele ζ₁ ps.length n m}
    {raw : DExpr Hd} {term : Expr ζ₁ ps.length n}
    (read : DExprReadsIn E₁ K₁ B₁ head ps Ξ raw term) :
    DExprReadsIn E₂ K₂ B₂ head' ps (localTeleMapHead r Ξ) (raw.mapHead f) (term.mapHead r) := by
  induction read with
  | bound within => exact .bound within
  | sort level => exact .sort level
  | const hAt coord levels reference =>
    obtain ⟨_, targetHead, targetCoord⟩ := roles _ _ _ hAt coord
    rw [expr_wkClosed_mapHead]
    exact .const targetHead targetCoord levels (denoteCoord_mapHead hE decor reference)
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | pi _ _ iht ihb => exact .pi iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | natLit literal =>
    rw [expr_wkClosed_mapHead]
    exact .natLit (litN_mapHead hE decor natSupport literal)
  | strLit literal =>
    rw [expr_wkClosed_mapHead]
    exact .strLit (litS_mapHead hE decor strSupport literal)
  | @proj ι η n m Ξ owner idx receiver occ sort ctor hi ls level psRaw field d subject
      hAt coordinate dec unique within fieldAt _ typed stage cert ih =>
    obtain ⟨_, targetHead, targetCoord⟩ := roles _ _ _ hAt coordinate
    have mappedType := defeqR_mapHead hE hK typed
    rw [← localTeleMapHead_toCtx r Ξ] at mappedType
    simp only [Expr.mapHead_subst, Expr.mapHead, ← localTeleMapHead_letSubst r Ξ] at mappedType
    have noIndices : (fun i => (hi.elim i : Expr ζ₁ ps.length m).mapHead r) = hi.elim :=
      funext fun i => hi.elim i
    rw [noIndices] at mappedType
    have mappedCert := telescopeProjOK_mapHead hE cert
    rw [seed] at mappedCert
    rw [canonicalProjTerm_mapHead hE η (Head.here.map pre₁.sigs) hi ls level psRaw field subject, seed]
    exact .proj targetHead targetCoord (decor η d dec) unique within fieldAt ih mappedType
      (fun k => hK η k (stage k)) mappedCert

private theorem reading_typing_arity {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {u v n m : Nat} (hlen : u = v) {Ξ : LocalTele ζ u n m} {t : Expr ζ u n} {T : Expr ζ u m}
    (ht : DefeqR E K Ξ.toCtx (t.subst Ξ.letSubst) (t.subst Ξ.letSubst) T) :
    let Ξ' := arityTele hlen Ξ
    let t' := arityExpr hlen t
    DefeqR E K Ξ'.toCtx (t'.subst Ξ'.letSubst) (t'.subst Ξ'.letSubst) (arityExpr hlen T) := by
  cases hlen
  exact ht

private theorem reading_ctx_arity {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {u v n m : Nat}
    (hlen : u = v) {Ξ : LocalTele ζ u n m} (hΓ : CtxWFR E K Ξ.toCtx) :
    CtxWFR E K (arityTele hlen Ξ).toCtx := by
  cases hlen
  exact hΓ

/-- At a restricted rule set, the chosen staged reading, its typing, and its
context transport along the same lifted head map. -/
theorem certifiedReadTyping_placed {r : HeadRen ζ₁ ζ₂} {ιB : IndSig}
    {I : Inductive ζ₁ ιB} {J : Inductive ζ₂ ιB}
    (hBase : EnvMap E₁ E₂ r)
    (baseSeed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs)
    {K₁ : HeadRuleSet (ζ₁.snoc (.inductive ιB))} {K₂ : HeadRuleSet (ζ₂.snoc (.inductive ιB))}
    (hE : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive J)) (r.liftSelf (.inductive ιB)))
    (hK : MapsToHeadRen K₁ (r.liftSelf (.inductive ιB)) K₂)
    {next₁ : punitEnv.as ⟶ (E₁.snoc (.inductive I)).as}
    {next₂ : punitEnv.as ⟶ (E₂.snoc (.inductive J)).as}
    {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {B₁ : BindingTable Nat (E₁.snoc (.inductive I)) next₁}
    {B₂ : BindingTable Nat (E₂.snoc (.inductive J)) next₂}
    (placed : TreePlaced a b ρ root)
    (bindings : TreeBindingsPlaced a ρ root B₁ B₂ (r.liftSelf (.inductive ιB)))
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {n m : Nat} {Ξ : LocalTele (ζ₁.snoc (.inductive ιB)) ps.length n m}
    {free : Nat → Option (Var n)}
    {t : Expr (ζ₁.snoc (.inductive ιB)) ps.length n}
    {T : Expr (ζ₁.snoc (.inductive ιB)) ps.length m}
    (ctx : CtxWFR (E₁.snoc (.inductive I)) K₁ Ξ.toCtx)
    (read : Leap.SessionTheory.TypedReadC id E₁ pre₁ I K₁ B₁ a.node a.level ps hn Ξ free root t T) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := r.liftSelf (.inductive ιB)
    let Ξ' := arityTele hlen (localTeleMapHead extended Ξ)
    let t' := arityExpr hlen (t.mapHead extended)
    ExprDenotesC id E₂ pre₂ J K₂ B₂ b.node b.level (ps.map ρ.name) hm Ξ' free (ρ.node root) t' ∧
      DefeqR (E₂.snoc (.inductive J)) K₂ Ξ'.toCtx
        (t'.subst Ξ'.letSubst) (t'.subst Ξ'.letSubst) (arityExpr hlen (T.mapHead extended)) ∧
      CtxWFR (E₂.snoc (.inductive J)) K₂ Ξ'.toCtx := by
  dsimp only
  have mappedTyping := defeqR_mapHead hE hK read.2.2.1
  simp only [← localTeleMapHead_toCtx, Expr.mapHead_subst, ← localTeleMapHead_letSubst] at mappedTyping
  have mappedCtx := ctxWFR_mapHead hE hK ctx
  rw [← localTeleMapHead_toCtx] at mappedCtx
  exact ⟨certifiedReads_placed hBase baseSeed hE hK placed bindings hm read.1 .root,
    reading_typing_arity (List.length_map _).symm mappedTyping,
    reading_ctx_arity (List.length_map _).symm mappedCtx⟩

/-- A typed reading in the full rule set follows the relocated cells and head map. -/
theorem typedRead_placed {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) (wf : EnvWF E₂)
    {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {B₁ : BindingTable Nat E₁ pre₁} {B₂ : BindingTable Nat E₂ pre₂}
    (placed : TreePlaced a b ρ root) (bindings : TreeBindingsPlaced a ρ root B₁ B₂ r)
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {n m : Nat} {Ξ : LocalTele ζ₁ ps.length n m} {free : Nat → Option (Var n)}
    {t : Expr ζ₁ ps.length n} {T : Expr ζ₁ ps.length m}
    (ctx : E₁[Ξ.toCtx] ⊢ ok)
    (read : Leap.SessionTheory.TypedRead id E₁ .all B₁ a.node a.level ps hn Ξ free root t T) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    Leap.SessionTheory.TypedRead id E₂ .all B₂ b.node b.level (ps.map ρ.name) hm
      (arityTele hlen (localTeleMapHead r Ξ)) free (ρ.node root)
      (arityExpr hlen (t.mapHead r)) (arityExpr hlen (T.mapHead r)) := by
  dsimp only
  let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
  let world : Leap.SessionTheory.LogicalWorld Nat :=
    ⟨ζ₂, E₂, wf, pre₂, B₂, b.node, b.level, ps.map ρ.name, hm, false, false⟩
  have mappedRead := reads_placed hE (MapsToHeadRen.all_right .all r) placed bindings hm read.1 .root
  have mappedCtx := ctxWF_mapHead hE ctx
  rw [← localTeleMapHead_toCtx] at mappedCtx
  have mappedTyping := defeqR_mapHead hE (MapsToHeadRen.all_right .all r) read.2.1
  simp only [← localTeleMapHead_toCtx, Expr.mapHead_subst, ← localTeleMapHead_letSubst] at mappedTyping
  have ht := reading_typing_arity hlen mappedTyping
  exact ⟨mappedRead, ht, fun _ other =>
    reading_coherent (L := world) id (reading_ctx_arity hlen mappedCtx) mappedRead other ht⟩

end Leap.ModuleTheory
