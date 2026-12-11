module

public import SessionTheory.Heads
public import SessionTheory.Views

/-!
# Reading cells into Metalean

Names, binding tables, level and expression readings over the cell views of
`SessionTheory.Views`: the signed end statement's reading judgments with the physical arenas
replaced by `Cells H` and a slot's numeric index given by `index : H → Nat`.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

/-! ### Names -/

inductive NameDenotes (keys : Nat → Option (KeyView H)) : H → Lean.Name → Prop where
  | root {n} : keys (index n) = some .root → NameDenotes keys n .anonymous
  | str {n p s nm} : keys (index n) = some (.str p s) → NameDenotes keys p nm →
      NameDenotes keys n (.str nm s)
  | num {n p k nm} : keys (index n) = some (.num p k) → NameDenotes keys p nm →
      NameDenotes keys n (.num nm k)

/-- The name a key slot denotes in `c`, when its finite derivation exists. -/
noncomputable def decodeName (c : Cells H) (s : H) : Option Lean.Name :=
  open Classical in if h : ∃ nm, NameDenotes index c.key s nm then some h.choose else none

/-! ### Binding tables -/

/-- A binding table over slots `H`: the signed `BindingTable` with placements for
occurrences. -/
structure BindingTable (H : Type) {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  resolve : H → Option Placement
  coord : Placement → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position
  support : Lean.Name → Option Placement

/-! ### Levels -/

/-- Raw ordered universe-tree reading under a duplicate-free parameter vector `ps`. -/
inductive RawUnivDenotes (levels : Nat → Option (LevelView H)) (ps : List H)
    (hnodup : ps.Nodup) : H → RawLevel ps.length → Prop where
  | zero {l} :
      levels (index l) = some .zero → RawUnivDenotes levels ps hnodup l .zero
  | param {l p} {i : Fin ps.length} :
      levels (index l) = some (.param p) → ps[i] = p →
      RawUnivDenotes levels ps hnodup l (.param i)
  | succ {l a u} :
      levels (index l) = some (.succ a) → RawUnivDenotes levels ps hnodup a u →
      RawUnivDenotes levels ps hnodup l (.succ u)
  | max {l a b u v} :
      levels (index l) = some (.max a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.max u v)
  | imax {l a b u v} :
      levels (index l) = some (.imax a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.imax u v)

/-- Calculus universe reading: the raw tree projected into `Level ps.length`. -/
def UnivDenotes (levels : Nat → Option (LevelView H)) (ps : List H) (hnodup : ps.Nodup)
    (l : H) (u : Level ps.length) : Prop :=
  ∃ r, RawUnivDenotes index levels ps hnodup l r ∧ u = ⟦r⟧

/-! ### Coordinates and named literals -/

/-- Denotation of a `RoleCoord` at universe arguments `us`; `none` on a missing decoration or a
wrong level arity. -/
noncomputable def denoteCoord {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) {ℓ : Nat}
    (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  match rc with
  | .const _ nl η =>
    (listToFinFun us nl).map (.const η)
  | .ind (ι := ι) η s =>
    (listToFinFun us ι.nlevels).map fun ls => (indHeadSpec E η s ls).term
  | .ctor (ι := ι) η s c => do
    let d ← B.indDecor η
    let ls ← listToFinFun us ι.nlevels
    pure (ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term
  | .recr (ι := ι) η s => do
    let d ← B.indDecor η
    if d.onlyProp then
      let ls ← listToFinFun us ι.nlevels
      pure (recrHeadSpecWithPerm E η s ls .zero d).term
    else
      match us with
      | l :: rest =>
        let ls ← listToFinFun rest ι.nlevels
        pure (recrHeadSpecWithPerm E η s ls l d).term
      | [] => none
  | .quotTy η => (quotHeadSpec E η .type us).map HeadSpec.term
  | .quotMk η => (quotHeadSpec E η .mk us).map HeadSpec.term
  | .quotLift η => (quotHeadSpec E η .lift us).map HeadSpec.term
  | .quotInd η => (quotHeadSpec E η .ind us).map HeadSpec.term

/-- `C(k, us)`: designated support-name head expansion. -/
noncomputable def litC {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) {ℓ : Nat} (k : Lean.Name) (us : List (Level ℓ)) :
    Option (Expr ζ ℓ 0) :=
  B.support k >>= B.coord >>= fun rc => denoteCoord E B rc us

/-- `N(k)`: named Peano expansion of natural literal `k`. -/
noncomputable def litN {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) {ℓ : Nat} : Nat → Option (Expr ζ ℓ 0)
  | 0 => litC E B `Nat.zero List.nil
  | k + 1 => do
    let s ← litC E B `Nat.succ List.nil
    let n ← litN E B k
    pure (.app s n)

/-- `L(cs)`: named `List Char` expansion of a Unicode scalar list. -/
noncomputable def litL {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) {ℓ : Nat} : List Char → Option (Expr ζ ℓ 0)
  | [] => do
    let nil_ ← litC E B `List.nil ([Level.zero])
    let ch ← litC E B `Char List.nil
    pure (.app nil_ ch)
  | c :: cs => do
    let cons_ ← litC E B `List.cons ([Level.zero])
    let ch ← litC E B `Char List.nil
    let ofNat ← litC E B `Char.ofNat List.nil
    let n ← litN E B c.toNat
    let tl ← litL E B cs
    pure (.app (.app (.app cons_ ch) (.app ofNat n)) tl)

/-- `S(text)`: named `String.ofList (L(text.toList))` expansion of a string literal. -/
noncomputable def litS {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) {ℓ : Nat} (text : String) : Option (Expr ζ ℓ 0) := do
  let ofL ← litC E B `String.ofList List.nil
  let l ← litL E B text.toList
  pure (.app ofL l)

/-- Lift a query free-variable map under one more local binder. -/
def liftFree {n : Nat} (φ : H → Option (Var n)) : H → Option (Var (n + 1)) :=
  fun f => (φ f).map Fin.castSucc

/-! ### Expressions -/

/-- Structural reading of the cell tree at slot `e` under duplicate-free universe parameters
`ps`, a let-bearing local telescope `Ξ` and a free-variable map `φ`. -/
inductive ExprDenotes {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre)
    (nodes : Nat → Option (NodeView H))
    (levels : Nat → Option (LevelView H))
    (ps : List H) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → (H → Option (Var n)) →
    H → Expr ζ ps.length n → Prop where
  | bound {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e} {idx : Nat} (hlt : idx < n) :
      nodes (index e) = some (.bound idx) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var ⟨n - 1 - idx, by omega⟩)
  | free {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e fv v} :
      nodes (index e) = some (.free fv) → φ fv = some v →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var v)
  | sort {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e l u} :
      nodes (index e) = some (.sort l) → UnivDenotes index levels ps hnodup l u →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.sort u)
  | const {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e cname us ls occ rc t} :
      nodes (index e) = some (.const cname us) →
      B.resolve cname = some occ → B.coord occ = some rc →
      List.Forall₂ (UnivDenotes index levels ps hnodup) us ls →
      denoteCoord E B rc ls = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | app {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e f a f' a'} :
      nodes (index e) = some (.app f a) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ f f' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ a a' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.app f' a')
  | lam {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e t b t' b'} :
      nodes (index e) = some (.lam t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.lam t' b')
  | pi {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e t b t' b'} :
      nodes (index e) = some (.pi t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.forallE t' b')
  | letE {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e t v b t' v' b'} :
      nodes (index e) = some (.letE t v b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ v v' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocLet t' v') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.letE t' v' b')
  | natLit {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e k t} :
      nodes (index e) = some (.natLit k) → litN E B k = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | strLit {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e s t} :
      nodes (index e) = some (.strLit s) → litS E B s = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m : Nat}
      {Ξ : LocalTele ζ ps.length n m} {φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d} :
      nodes (index e) = some (.proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ s s' →
      E[Ξ.toCtx] ⊢[K] s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩ →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')

/-- The typed reading: `e` reads as `r`, `r[σ]` has type `T`, and every reading of `e` is
convertible to it at `T`. -/
def TypedRead {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre)
    (nodes : Nat → Option (NodeView H))
    (levels : Nat → Option (LevelView H))
    (ps : List H) (hnodup : ps.Nodup)
    {n m : Nat} (Ξ : LocalTele ζ ps.length n m) (φ : H → Option (Var n))
    (e : H) (r : Expr ζ ps.length n) (T : Expr ζ ps.length m) : Prop :=
  let R := ExprDenotes index E K B nodes levels ps hnodup Ξ φ
  let σ := Ξ.letSubst
  R e r ∧ (E[Ξ.toCtx] ⊢[K] r.subst σ : T) ∧
    ∀ r', R e r' → (E[Ξ.toCtx] ⊢[K] r.subst σ ≡ r'.subst σ : T)

/-! ### Projection companion -/

/-- Public field `j` is mentioned by a later public field of `dec.srcFields (.inl sSort) c`. -/
def SrcFieldUsed {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (j : Nat) : Prop :=
  ∃ (k : Nat) (_hk : k < ι.allCtorArity (.inl sSort) c) (_hjk : j < k),
    ((dec.srcFields (.inl sSort) c).entry (p := ι.nparams + k) (by omega) (by omega)).mentions
      ⟨ι.nparams + j, by omega⟩ = true

/-- Every earlier public field mentioned by a later field admits `GenericProjOK`. -/
def PropProjTelescopeOK {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    {ι : IndSig} (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (dec : IndBlockDecor E η) (field : Nat) : Prop :=
  ∀ (j : Nat) (_hjf : j < field) (hjt : j < ι.allCtorArity (.inl sSort) c),
    SrcFieldUsed dec sSort c j →
    ∃ v_j : Level ℓ,
      GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls v_j
        (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨j, hjt⟩))

/-- Companion to `ExprDenotes` requiring `PropProjTelescopeOK` at every projection node. -/
inductive ProjTeleOK {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) (nodes : Nat → Option (NodeView H)) :
    {ℓ n : Nat} → H → Expr ζ ℓ n → Prop where
  | bound {ℓ n e idx v} :
      nodes (index e) = some (.bound idx) → ProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | free {ℓ n e fv v} :
      nodes (index e) = some (.free fv) → ProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | sort {ℓ n e l u} :
      nodes (index e) = some (.sort l) →
      ProjTeleOK E B nodes e (.sort (ζ := ζ) (ℓ := ℓ) (n := n) u)
  | const {ℓ n e cname us t} :
      nodes (index e) = some (.const cname us) → ProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | natLit {ℓ n e k t} :
      nodes (index e) = some (.natLit k) → ProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | strLit {ℓ n e s t} :
      nodes (index e) = some (.strLit s) → ProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | app {ℓ n e f a f' a'} :
      nodes (index e) = some (.app f a) →
      ProjTeleOK E B nodes f f' →
      ProjTeleOK E B nodes a a' →
      ProjTeleOK E B nodes e (.app (ℓ := ℓ) (n := n) f' a')
  | lam {ℓ n e t b t' b'} :
      nodes (index e) = some (.lam t b) →
      ProjTeleOK E B nodes t t' →
      ProjTeleOK E B nodes b b' →
      ProjTeleOK E B nodes e (.lam (ℓ := ℓ) (n := n) t' b')
  | pi {ℓ n e t b t' b'} :
      nodes (index e) = some (.pi t b) →
      ProjTeleOK E B nodes t t' →
      ProjTeleOK E B nodes b b' →
      ProjTeleOK E B nodes e (.forallE (ℓ := ℓ) (n := n) t' b')
  | letE {ℓ n e t v b t' v' b'} :
      nodes (index e) = some (.letE t v b) →
      ProjTeleOK E B nodes t t' →
      ProjTeleOK E B nodes v v' →
      ProjTeleOK E B nodes b b' →
      ProjTeleOK E B nodes e (.letE (ℓ := ℓ) (n := n) t' v' b')
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n e owner idx s s' occ sSort c hi ls v
      ps_raw fieldIdx dec} :
      nodes (index e) = some (.proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some dec → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) →
      ProjTeleOK E B nodes s s' →
      PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx →
      ProjTeleOK E B nodes e
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx
          (ℓ := ℓ) (n := n) s')

end Leap.SessionTheory
