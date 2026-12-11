module

public import SessionTheory.Block

@[expose] public section

/-!
# Certified stage readings and family-stage tables at a read site

A certified reading is a reading over the block's extension whose every projection has an older
owner and the predecessor's generic selector certificate at its levels, certificate level and field.
A family-stage table extends a read site's predecessor table by the submitted families at their role
placements, with a family test supplied by the site.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The reading of the cell tree at `e` over the block's extension `E₀.snoc (.inductive I)` in which
every projection has an older owner `.there η₀` and the predecessor's generic selector certificate. -/
inductive ExprDenotesC {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre₀ : punitEnv.as ⟶ E₀.as) {ιI : IndSig}
    (I : Inductive ζ₀ ιI) (K : HeadRuleSet (ζ₀.snoc (.inductive ιI)))
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} (B : BindingTable H (E₀.snoc (.inductive I)) pre)
    (nodes : Nat → Option (NodeView H)) (levels : Nat → Option (LevelView H))
    (ps : List H) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m → (H → Option (Var n)) →
    H → Expr (ζ₀.snoc (.inductive ιI)) ps.length n → Prop where
  | bound {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e} {idx : Nat} (hlt : idx < n) :
      nodes (index e) = some (.bound idx) →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e (.var ⟨n - 1 - idx, by omega⟩)
  | free {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e fv v} :
      nodes (index e) = some (.free fv) → φ fv = some v →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e (.var v)
  | sort {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e l u} :
      nodes (index e) = some (.sort l) → UnivDenotes index levels ps hnodup l u →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e (.sort u)
  | const {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e cname us ls occ rc t} :
      nodes (index e) = some (.const cname us) →
      B.resolve cname = some occ → B.coord occ = some rc →
      List.Forall₂ (UnivDenotes index levels ps hnodup) us ls →
      denoteCoord (E₀.snoc (.inductive I)) B rc ls = some t →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | app {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e f a f' a'} :
      nodes (index e) = some (.app f a) →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ f f' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ a a' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e (.app f' a')
  | lam {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e t b t' b'} :
      nodes (index e) = some (.lam t b) →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e (.lam t' b')
  | pi {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e t b t' b'} :
      nodes (index e) = some (.pi t b) →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e (.forallE t' b')
  | letE {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e t v b t' v' b'} :
      nodes (index e) = some (.letE t v b) →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ v v' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup (Ξ.snocLet t' v') (liftFree φ) b b' →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e (.letE t' v' b')
  | natLit {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e k t} :
      nodes (index e) = some (.natLit k) → litN (E₀.snoc (.inductive I)) B k = some t →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | strLit {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e s t} :
      nodes (index e) = some (.strLit s) → litS (E₀.snoc (.inductive I)) B s = some t →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | proj {ι : IndSig} {η₀ : Head ζ₀ (.inductive ι)} {n m : Nat}
      {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ e owner idx s s' occ sSort c hi ls v ps_raw
        fieldIdx d} :
      nodes (index e) = some (.proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η₀.there sSort) →
      B.indDecor η₀.there = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ s s' →
      (E₀.snoc (.inductive I))[Ξ.toCtx] ⊢[K] s'.subst Ξ.letSubst :
        .ind η₀.there sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η₀.there →
      TelescopeProjOK (E₀.snoc (.inductive I)) η₀.there (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩ →
      GenericProjOK E₀ η₀ (Head.here.map pre₀.sigs) sSort c hi ls v fieldIdx →
      ExprDenotesC E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e
        (canonicalProjTerm (E₀.snoc (.inductive I)) η₀.there (Head.here.map pre.sigs) sSort c hi ls v ps_raw
          fieldIdx s')

/-- Forgetting the certificates gives the plain reading. -/
theorem ExprDenotesC.forget {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} {ιI : IndSig}
    {I : Inductive ζ₀ ιI} {K : HeadRuleSet (ζ₀.snoc (.inductive ιI))}
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {B : BindingTable H (E₀.snoc (.inductive I)) pre}
    {nodes : Nat → Option (NodeView H)} {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ : H → Option (Var n)} {e : H}
    {r : Expr (ζ₀.snoc (.inductive ιI)) ps.length n}
    (h : ExprDenotesC index E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e r) :
    ExprDenotes index (E₀.snoc (.inductive I)) K B nodes levels ps hnodup Ξ φ e r := by
  induction h with
  | bound hlt hn => exact .bound hlt hn
  | free hn hφ => exact .free hn hφ
  | sort hn hu => exact .sort hn hu
  | const hn hr hc hus ht => exact .const hn hr hc hus ht
  | app hn _ _ ih1 ih2 => exact .app hn ih1 ih2
  | lam hn _ _ ih1 ih2 => exact .lam hn ih1 ih2
  | pi hn _ _ ih1 ih2 => exact .pi hn ih1 ih2
  | letE hn _ _ _ ih1 ih2 ih3 => exact .letE hn ih1 ih2 ih3
  | natLit hn ht => exact .natLit hn ht
  | strLit hn ht => exact .strLit hn ht
  | proj hn hr hc hd hu hlt hf _ hty hown htp _ ih => exact .proj hn hr hc hd hu hlt hf ih hty hown htp

/-- The certified typed reading: a certified reading typed at `T`, convertible to every plain
reading. -/
def TypedReadC {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre₀ : punitEnv.as ⟶ E₀.as) {ιI : IndSig}
    (I : Inductive ζ₀ ιI) (K : HeadRuleSet (ζ₀.snoc (.inductive ιI)))
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} (B : BindingTable H (E₀.snoc (.inductive I)) pre)
    (nodes : Nat → Option (NodeView H)) (levels : Nat → Option (LevelView H)) (ps : List H) (hnodup : ps.Nodup)
    {n m : Nat} (Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m) (φ : H → Option (Var n))
    (e : H) (r : Expr (ζ₀.snoc (.inductive ιI)) ps.length n) (T : Expr (ζ₀.snoc (.inductive ιI)) ps.length m) :
    Prop :=
  ExprDenotesC index E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e r ∧
    TypedRead index (E₀.snoc (.inductive I)) K B nodes levels ps hnodup Ξ φ e r T

theorem TypedReadC.forget {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} {ιI : IndSig}
    {I : Inductive ζ₀ ιI} {K : HeadRuleSet (ζ₀.snoc (.inductive ιI))}
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {B : BindingTable H (E₀.snoc (.inductive I)) pre}
    {nodes : Nat → Option (NodeView H)} {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ιI)) ps.length n m} {φ : H → Option (Var n)} {e : H}
    {r : Expr (ζ₀.snoc (.inductive ιI)) ps.length n} {T : Expr (ζ₀.snoc (.inductive ιI)) ps.length m}
    (h : TypedReadC index E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e r T) :
    TypedRead index (E₀.snoc (.inductive I)) K B nodes levels ps hnodup Ξ φ e r T :=
  h.2

/-- The stage-`F` table of a read site: its predecessor table `B₀` extended only by the submitted
primary families at their role placements `occ`, where `isFam slot s` is the site's test that a name
slot is the family `s` and `famSpelling k s` that a fixed spelling names it. -/
def FamilyStageTableAt {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here) (occ : Nat → Placement)
    (isFam : H → Fin ι.nsorts → Prop) (famSpelling : Lean.Name → Fin ι.nsorts → Prop)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))) :
    Prop :=
  let stepPre : E₀.as ⟶ (E₀.snoc (.inductive I)).as := Env.Prefix.step .refl
  B_F.indDecor .here = some decor ∧
  (∀ {ι'} (η' : Head ζ₀ (.inductive ι')),
    B_F.indDecor (.there η') = (B₀.indDecor η').map (IndBlockDecor.map stepPre)) ∧
  (∀ o rc, B_F.coord o = some rc ↔
    (∃ s : Fin ι.nsorts, o = occ s.val ∧ rc = .ind .here s) ∨
    (∃ rc₀, B₀.coord o = some rc₀ ∧ rc = rc₀.map stepPre.sigs)) ∧
  (∀ slot o, B_F.resolve slot = some o ↔
    (∃ s : Fin ι.nsorts, isFam slot s ∧ o = occ s.val) ∨
    ((¬ ∃ s : Fin ι.nsorts, isFam slot s) ∧ B₀.resolve slot = some o)) ∧
  (∀ k o, B_F.support k = some o ↔
    k ∈ fixedSpellings ∧
    ((∃ s : Fin ι.nsorts, famSpelling k s ∧ o = occ s.val) ∨
     ((¬ ∃ s : Fin ι.nsorts, famSpelling k s) ∧ B₀.support k = some o)))

/-- The signed family-stage table is the family-stage table at the record's family placements, with
the structural family test. -/
theorem familyStageTable_iff {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι) (types : List (SubmittedFormer H))
    (hns : ι.nsorts = types.length) (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (epoch eventIdx : Nat) (before : Cells H)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))) :
    FamilyStageTable index B₀ I types hns decor epoch eventIdx before B_F ↔
      FamilyStageTableAt B₀ I decor (fun i => ⟨epoch, eventIdx, i⟩)
        (fun slot s => NameHandleEq index before.key before.key slot (types[s.val]'(by omega)).sig.name)
        (fun k s => NameDenotes index before.key (types[s.val]'(by omega)).sig.name k) B_F :=
  Iff.rfl

/-- A family-stage table is determined by its site's predecessor table, decoration, placements and
family tests. -/
theorem FamilyStageTableAt.unique {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {B₀ : BindingTable H E₀ pre₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here} {occ : Nat → Placement}
    {isFam : H → Fin ι.nsorts → Prop} {famSpelling : Lean.Name → Fin ι.nsorts → Prop}
    {B B' : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))}
    (h : FamilyStageTableAt B₀ I decor occ isFam famSpelling B)
    (h' : FamilyStageTableAt B₀ I decor occ isFam famSpelling B') : B = B' := by
  obtain ⟨hd, hth, hc, hr, hs⟩ := h
  obtain ⟨hd', hth', hc', hr', hs'⟩ := h'
  have optExt : ∀ {α β : Type} (f g : α → Option β), (∀ a b, f a = some b ↔ g a = some b) → f = g := by
    intro α β f g hfg
    funext a
    cases hfa : f a with
    | none => cases hga : g a with
      | none => rfl
      | some b => exact absurd ((hfg a b).2 hga) (by simp [hfa])
    | some b => exact ((hfg a b).1 hfa).symm
  have ecoord : B.coord = B'.coord := optExt _ _ fun o rc => (hc o rc).trans (hc' o rc).symm
  have eres : B.resolve = B'.resolve := optExt _ _ fun s o => (hr s o).trans (hr' s o).symm
  have esup : B.support = B'.support := optExt _ _ fun k o => (hs k o).trans (hs' k o).symm
  have edec : @B.indDecor = @B'.indDecor := by
    funext ι' η
    cases η with
    | here => rw [hd, hd']
    | there η' => rw [hth η', hth' η']
  cases B; cases B'
  simp only at ecoord eres esup edec
  subst ecoord eres esup edec
  rfl

end Leap.SessionTheory
