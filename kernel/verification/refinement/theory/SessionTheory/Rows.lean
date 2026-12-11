module

public import SessionTheory.Reading
public import SessionTheory.SigsEmb

/-!
# Row readings and the projection-motive invariant

The logical world a row or check reads in, the reading `RowReads` of an installed row
(`session-interface.md` §1.4: the common reading and typing, definition, quotient and recursor
clauses, the former's completed field exchange `RowFieldExchange` and the written constructor
telescope), and the projection-motive invariant indexed by the block decoration,
`PropProjMotiveOKStable`.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-- A logical world over slots `H`: environment, seed prefix, binding table, cells, ambient
universe parameters and the job's safety flags. -/
structure LogicalWorld (H : Type) where
  ζ : Sigs
  E : Env ζ
  hE : EnvWF E
  pre : punitEnv.as ⟶ E.as
  B : BindingTable H E pre
  nodes : Nat → Option (NodeView H)
  srcLevels : Nat → Option (LevelView H)
  ps : List H
  hnodup : ps.Nodup
  unsafe_ : Bool
  partial_ : Bool

/-! ### Raw cell trees -/

/-- The body of the `k`-th leading Π node of the tree at `e`. -/
inductive PiBodyAt (nodes : Nat → Option (NodeView H)) : H → Nat → H → Prop where
  | zero {e d b} : nodes (index e) = some (.pi d b) → PiBodyAt nodes e 0 b
  | succ {e d b k r} : nodes (index e) = some (.pi d b) → PiBodyAt nodes b k r →
      PiBodyAt nodes e (k + 1) r

/-- The domain of the `k`-th leading Π node of the tree at `e`. -/
inductive PiDomainAt (nodes : Nat → Option (NodeView H)) : H → Nat → H → Prop where
  | zero {e d b} : nodes (index e) = some (.pi d b) → PiDomainAt nodes e 0 d
  | succ {e d b k r} : nodes (index e) = some (.pi d b) → PiDomainAt nodes b k r →
      PiDomainAt nodes e (k + 1) r

/-- The tree at `e` does not mention the bound variable of de Bruijn index `i`. -/
inductive NodesAvoids (nodes : Nat → Option (NodeView H)) : H → Nat → Prop where
  | bound {e j i} : nodes (index e) = some (.bound j) → j ≠ i → NodesAvoids nodes e i
  | free {e x i} : nodes (index e) = some (.free x) → NodesAvoids nodes e i
  | sort {e l i} : nodes (index e) = some (.sort l) → NodesAvoids nodes e i
  | const {e n us i} : nodes (index e) = some (.const n us) → NodesAvoids nodes e i
  | nat {e k i} : nodes (index e) = some (.natLit k) → NodesAvoids nodes e i
  | str {e s i} : nodes (index e) = some (.strLit s) → NodesAvoids nodes e i
  | app {e f a i} : nodes (index e) = some (.app f a) →
      NodesAvoids nodes f i → NodesAvoids nodes a i → NodesAvoids nodes e i
  | lam {e d b i} : nodes (index e) = some (.lam d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | pi {e d b i} : nodes (index e) = some (.pi d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | letE {e t v b i} : nodes (index e) = some (.letE t v b) →
      NodesAvoids nodes t i → NodesAvoids nodes v i → NodesAvoids nodes b (i + 1) →
      NodesAvoids nodes e i
  | proj {e n f s i} : nodes (index e) = some (.proj n f s) →
      NodesAvoids nodes s i → NodesAvoids nodes e i

/-- Field `f` of a constructor type at `t` with `np` parameters is used by the rest of the
type: the body after its binder mentions it. -/
def RawUses (nodes : Nat → Option (NodeView H)) (t : H) (np f : Nat) : Prop :=
  ∃ b, PiBodyAt index nodes t (np + f) b ∧ ¬ NodesAvoids index nodes b 0

/-- The strict prefix support of written field `g` of the constructor type at `t`: the earlier
fields its domain mentions, closed under the fields their domains mention. -/
inductive RawSupport (nodes : Nat → Option (NodeView H)) (t : H) (np : Nat) (g : Nat) :
    Nat → Prop where
  | direct {j d} : j < g → PiDomainAt index nodes t (np + g) d →
      ¬ NodesAvoids index nodes d (g - 1 - j) → RawSupport nodes t np g j
  | trans {j j' d} : RawSupport nodes t np g j' → j < j' → PiDomainAt index nodes t (np + j') d →
      ¬ NodesAvoids index nodes d (j' - 1 - j) → RawSupport nodes t np g j

/-! ### Semantic levels -/

/-- A universe level by its value at every assignment of naturals to parameter slots. -/
abbrev Lvl (H : Type) := (H → Nat) → Nat

/-- Direct semantic evaluation of a level cell. -/
inductive RawUnivEval (srcLevels : Nat → Option (LevelView H)) : H → Lvl H → Prop where
  | zero {l} : srcLevels (index l) = some .zero → RawUnivEval srcLevels l (fun _ => 0)
  | param {l p} : srcLevels (index l) = some (.param p) → RawUnivEval srcLevels l (fun φ => φ p)
  | succ {l a u} : srcLevels (index l) = some (.succ a) → RawUnivEval srcLevels a u →
      RawUnivEval srcLevels l (fun φ => u φ + 1)
  | max {l a b u v} : srcLevels (index l) = some (.max a b) →
      RawUnivEval srcLevels a u → RawUnivEval srcLevels b v →
      RawUnivEval srcLevels l (fun φ => Nat.max (u φ) (v φ))
  | imax {l a b u v} : srcLevels (index l) = some (.imax a b) →
      RawUnivEval srcLevels a u → RawUnivEval srcLevels b v →
      RawUnivEval srcLevels l (fun φ => if v φ = 0 then 0 else Nat.max (u φ) (v φ))

/-- `u` denotes `lv` under the parameter list `ps`. -/
def LvlDenotes (ps : List H) (u : Lvl H) (lv : Level ps.length) : Prop :=
  ∀ (ν : Param ps.length → Nat) (φ : H → Nat), (∀ i : Param ps.length, φ ps[i] = ν i) →
    u φ = lv.eval ν

/-! ### Contexts -/

/-- Entrywise convertible contexts of the same length. -/
inductive CtxEquiv {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxEquiv E .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxEquiv E Γ₁ Γ₂ → (E[Γ₁] ⊢ t₁ ≡ t₂ typ) → CtxEquiv E (Γ₁.snoc t₁) (Γ₂.snoc t₂)

/-- The renaming of a variable inclusion, as a substitution. -/
def Ren.toSubst {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) : Subst ζ ℓ m n := fun v => .var (ρ v)

/-! ### Constructor telescopes -/

section Ctor

variable {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))

/-- The positional field telescope of constructor `(s, c)` of the block at `η` over the block
parameters. -/
def posFields (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity s c) :=
  (E.allFieldTele η Level.param (fun q => .var ⟨q.val, by have := q.isLt; omega⟩) s c).castEnd
    (by dsimp [IndSig.allCtorArity]; omega)

/-- The completed field exchange of constructor `(s, c)` of the block at `η`: `TypedFieldExchange`
at `E`, `η` with all head rules and the block's own parameters. -/
def RowFieldExchange (dec : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Prop :=
  let K : HeadRuleSet ζ := .all
  let arity := ι.allCtorArity s c
  let p := dec.ctorPerm s c
  let paramsCtx := (E.get η).block.params
  let pubCtx : Ctx ζ ι.nlevels 0 (ι.nparams + arity) := paramsCtx ++ dec.srcFields s c
  let posCtx : Ctx ζ ι.nlevels 0 (ι.nparams + arity) := paramsCtx ++ posFields E η s c
  let toPubSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pos : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩
  let toPosSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pub : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toMeta pub).val, by have := (p.toMeta pub).isLt; omega⟩
  let psPub : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPub : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let psPos : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPos : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
  CtxWFR E K pubCtx ∧
  CtxWFR E K posCtx ∧
  SubstWFR E K posCtx pubCtx toPubSubst ∧
  SubstWFR E K pubCtx posCtx toPosSubst ∧
  (∀ v : Var (ι.nparams + arity), (toPubSubst v).subst toPosSubst = .var v) ∧
  (∀ v : Var (ι.nparams + arity), (toPosSubst v).subst toPubSubst = .var v) ∧
  (∀ f : Fin arity,
    TypeEqR E K pubCtx
      (pubCtx.get ⟨ι.nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩)
      ((posCtx.get ⟨ι.nparams + f.val, by have := f.isLt; omega⟩).subst toPubSubst) ∧
    TypeEqR E K posCtx
      (posCtx.get ⟨ι.nparams + f.val, by have := f.isLt; omega⟩)
      ((pubCtx.get ⟨ι.nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩).subst toPosSubst)) ∧
  (∀ k : Fin (ι.allNindices s),
    (∃ tyPub, DefeqR E K pubCtx
      (E.allTargetIndex η Level.param psPub s c fdsPub k)
      ((E.allTargetIndex η Level.param psPos s c fdsPos k).subst toPubSubst) tyPub) ∧
    (∃ tyPos, DefeqR E K posCtx
      (E.allTargetIndex η Level.param psPos s c fdsPos k)
      ((E.allTargetIndex η Level.param psPub s c fdsPub k).subst toPosSubst) tyPos)) ∧
  (∀ (q : Fin (ι.allCtorNIhs s c)),
    let coreIdx := publicIhCoreIdx dec s c q
    let posField := ι.allCtorIhFieldPos s c coreIdx
    let pubField := p.toLean posField
    TypeEqR E K pubCtx
      (pubCtx.get ⟨ι.nparams + pubField.val, by have := pubField.isLt; omega⟩)
      ((posCtx.get ⟨ι.nparams + posField.val, by have := posField.isLt; omega⟩).subst toPubSubst)) ∧
  (∀ (q₁ q₂ : Fin (ι.allCtorNIhs s c)),
    q₁.val < q₂.val →
    let f₁ := publicIhCoreIdx dec s c q₁
    let f₂ := publicIhCoreIdx dec s c q₂
    (p.toLean (ι.allCtorIhFieldPos s c f₁)).val < (p.toLean (ι.allCtorIhFieldPos s c f₂)).val)

/-- The domain of written field `g` converts to its positional domain over the block parameters
and the written fields of its strict prefix support: `ΓS` is that sub-telescope of `P ++ W`, with
its order-preserving inclusion `incl` into the written prefix `Wg` of length `np + g`; `A` is the
chosen domain of `g` over `ΓS`, and `τ` sends the parameters to themselves and each ordinary
positional variable the positional domain mentions to the `ΓS` variable of its written field. -/
def SupportConv (nodes : Nat → Option (NodeView H)) (t : H) {nl np k : Nat}
    (PW : Ctx ζ nl 0 (np + k)) (posCtx : Ctx ζ nl 0 (np + k)) (p : Perm k) (nf : Nat)
    (g : Fin k) : Prop :=
  ∃ (m : Nat) (ΓS : Ctx ζ nl 0 (np + m)) (incl : Ren (np + m) (np + g))
    (A : Expr ζ nl (np + m)) (τ : Subst ζ nl (np + (p.toMeta g).val) (np + m)),
    (∀ (v : Var (np + m)) (_ : v.val < np), (incl v).val = v.val) ∧
    (∀ v₁ v₂ : Var (np + m), v₁ < v₂ → incl v₁ < incl v₂) ∧
    (∀ (j : Nat) (_ : j < g.val), RawSupport index nodes t np g.val j ↔ ∃ v, (incl v).val = np + j) ∧
    (∀ v : Var (np + m), (ΓS.get v).subst (Ren.toSubst incl) =
      Ctx.get (incl v) (Tele.split (Nat.zero_le _) (k - g.val)
        (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega))).1) ∧
    A.subst (Ren.toSubst incl) = PW.entry (Nat.zero_le _) (by have := g.isLt; omega) ∧
    (∀ (v : Var (np + (p.toMeta g).val)) (hv : v.val < np), τ v = .var ⟨v.val, by omega⟩) ∧
    (∀ (q' : Nat) (hq' : q' < (p.toMeta g).val), q' < nf →
      (posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
        (by have := (p.toMeta g).isLt; omega)).mentions ⟨np + q', by omega⟩ = true →
      (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val < g.val ∧
      RawSupport index nodes t np g.val (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
      RawUses index nodes t np (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
      ∃ v, (incl v).val = np + (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
        τ ⟨np + q', by omega⟩ = .var v) ∧
    (E[ΓS] ⊢ A ≡ (posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
        (by have := (p.toMeta g).isLt; omega)).subst τ typ)

/-- The written constructor telescope of a level-zero, index-free, single-constructor member:
the chosen reading `ty` of the stored type at `t` is the written parameters `Pw` and the
decoration's written fields over a terminal `w`, which is this former's head term at the
row's universe parameters applied to exactly the parameter variables and converts to the
saturated former; raw uses of a field are exactly the mentions in the written fields; and
each written domain converts, over the block parameters and the written fields of its strict
prefix support, to its positional domain. -/
def WrittenCtorTele {pre : punitEnv.as ⟶ E.as} (B : BindingTable H E pre)
    (nodes : Nat → Option (NodeView H))
    (t : H) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
    (dec : IndBlockDecor E η) (ty : Expr ζ ι.nlevels 0) : Prop :=
  ∃ (Pw : Ctx ζ ι.nlevels 0 ι.nparams)
    (w : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl sSort) c)),
    ty = (Pw ++ dec.srcFields (.inl sSort) c).pi w ∧
    CtxEquiv E Pw (E.get η).block.params ∧
    (E[(E.get η).block.params ++ dec.srcFields (.inl sSort) c] ⊢ ok) ∧
    (E[Pw ++ dec.srcFields (.inl sSort) c] ⊢ ok) ∧
    (E[Pw ++ dec.srcFields (.inl sSort) c] ⊢ w ≡
      .ind η sSort Level.param (fun q : Fin ι.nparams => .var ⟨q.val, by omega⟩) hi.elim typ) ∧
    (∃ hd : Expr ζ ι.nlevels 0,
      denoteCoord E B (.ind η sSort) ((List.finRange ι.nlevels).map Level.param) = some hd ∧
      w = hd.wkClosed.apps (fun q : Fin ι.nparams => .var ⟨q.val, by omega⟩)) ∧
    (∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c),
      RawUses index nodes t ι.nparams f ↔ SrcFieldMentioned (dec.srcFields (.inl sSort) c) f) ∧
    ∀ g : Fin (ι.allCtorArity (.inl sSort) c),
      SupportConv index E nodes t ((E.get η).block.params ++ dec.srcFields (.inl sSort) c)
        ((E.get η).block.params ++ posFields E η (.inl sSort) c)
        (dec.ctorPerm (.inl sSort) c) (ι.allCtorNfields (.inl sSort) c) g

end Ctor

/-! ### Row readings -/

/-- Structural reads of an installed row. A replay uses the capture of the
corresponding field at its selected source. -/
inductive RowReadSite (H : Type) where
  | signature
  | value
  | formerCtor (position : Nat)
  | formerLevel
  | owner
  | ruleCtor (rule : RuleView H)
  | ruleRhs (rule : RuleView H)

structure RowFieldWorld (L : LogicalWorld H) where
  table : BindingTable H L.E L.pre
  nodes : Nat → Option (NodeView H)
  levels : Nat → Option (LevelView H)

/-- The reading of an installed row `d` at placement `occ` in `L`: type, definition body,
former, constructor, recursor and quotient coordinates. -/
def RowReadsWith (L : LogicalWorld H) (field : RowReadSite H → RowFieldWorld L)
    (d : RowView H) (occ : Placement) : Prop :=
  let sig := field .signature
  ∃ (rc : RoleCoord (ζ := L.ζ)) (hnd : d.params.Nodup)
    (ty₀ : Expr L.ζ d.params.length 0) (u : Level d.params.length),
    L.B.coord occ = some rc ∧
    ExprDenotes index L.E .all sig.table sig.nodes sig.levels d.params hnd .nil (fun _ => none) d.ty ty₀ ∧
    ProjTeleOK index L.E sig.table sig.nodes d.ty ty₀ ∧
    (L.E[.nil] ⊢ ty₀ : .sort u) ∧
    (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
      ∃ t : Expr L.ζ ℓ 0,
        denoteCoord L.E sig.table rc ls = some t ∧ (L.E[.nil] ⊢ t : ty₀{lsFun})) ∧
    (∀ val hints, d.kind = .definition val hints → d.unsafeFlag = false → d.partialFlag = false →
      let body := field .value
      ∃ v₀ : Expr L.ζ d.params.length 0,
        ExprDenotes index L.E .all body.table body.nodes body.levels d.params hnd .nil (fun _ => none) val v₀ ∧
        ProjTeleOK index L.E body.table body.nodes val v₀ ∧
        (L.E[.nil] ⊢ v₀ : ty₀) ∧
        ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length)
          (t : Expr L.ζ ℓ 0),
          let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
          denoteCoord L.E sig.table rc ls = some t → (L.E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun})) ∧
    (∀ np ni ctors rec refl nst all res idx,
      d.kind = .former np ni ctors rec refl nst all res idx →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (dec : IndBlockDecor L.E η),
        rc = .ind η sSort ∧ L.B.indDecor η = some dec ∧
        np = ι.nparams ∧ ni = ι.nindices sSort ∧
        all.length = ι.nsorts ∧
        (∃ hct : ctors.length = ι.nctors sSort,
          ∀ (j : Nat) (hj : j < ctors.length),
            ∃ occC, (field (.formerCtor j)).table.resolve (ctors[j]'hj) = some occC ∧
              L.B.coord occC = some (.ctor η sSort ⟨j, hct ▸ hj⟩)) ∧
        (rec = false →
          ι.nnested = 0 ∧
          ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (∀ c : Fin (ι.nctors sSort), RowFieldExchange L.E η dec (.inl sSort) c) ∧
        ((L.E.get η).block.level ≠ .zero →
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
            (((L.E.get η).block.ctors s' c).ordinary f).level ≤ (L.E.get η).block.level) ∧
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
            ∃ u_r : Level ι.nlevels,
              (L.E[(L.E.get η).block.params ++ ((L.E.get η).block.ctors s' c).ordinaryTele] ⊢
                recFieldBaseType L.E η s' c r : .sort u_r) ∧
              u_r ≤ (L.E.get η).block.level)) ∧
        (∃ (u_res : Lvl H) (hEq : ι.nlevels = d.params.length),
          RawUnivEval index (field .formerLevel).levels res u_res ∧
          LvlDenotes d.params u_res (hEq ▸ (L.E.get η).block.level))) ∧
    (∀ ind np nf, d.kind = .ctor ind np nf →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (c : Fin (ι.nctors sSort)) (occInd : Placement),
        rc = .ctor η sSort c ∧ (field .owner).table.resolve ind = some occInd ∧
        L.B.coord occInd = some (.ind η sSort) ∧
        np = ι.nparams ∧ nf = ι.allCtorArity (.inl sSort) c ∧
        ((L.E.get η).block.level = .zero →
          (∀ c' : Fin (ι.nctors sSort), c' = c) →
          (hi : IsEmpty (Fin (ι.nindices sSort))) →
          ∀ dec, L.B.indDecor η = some dec →
            ∃ (hEq : ι.nlevels = d.params.length),
              WrittenCtorTele index L.E η sig.table sig.nodes d.ty sSort c hi dec (hEq ▸ ty₀))) ∧
    (∀ np ni nm nmin rules k ind, d.kind = .recursor np ni nm nmin rules k ind →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : ι.SortIdx)
        (dec : IndBlockDecor L.E η) (occInd : Placement)
        (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
        rc = .recr η sSort ∧ L.B.indDecor η = some dec ∧
        (field .owner).table.resolve ind = some occInd ∧
        (match sSort with
         | .inl s => L.B.coord occInd = some (.ind η s)
         | .inr a =>
           let aux := (L.E.get η).block.auxSorts a
           L.B.coord occInd = some (.ind aux.head aux.sort)) ∧
        np = ι.nparams ∧ ni = ι.allNindices sSort ∧
        nm = ι.nsorts + ι.nnested ∧
        nmin = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        (k = true →
          (∀ ν, (L.E.get η).block.level.eval ν = 0) ∧
          ι.nsorts = 1 ∧ ι.nnested = 0 ∧
          ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
            ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0) ∧
        let ls : Fin ι.nlevels → Level d.params.length := fun j =>
          if hop : dec.onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        let l : Level d.params.length :=
          if hop : dec.onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩
        ∀ r ∈ rules,
          ∃ (c : Fin (ι.allNctors sSort)) (occC : Placement)
            (rhs₀ : Expr L.ζ d.params.length 0),
            r.nfields = ι.allCtorArity sSort c ∧
            (field (.ruleCtor r)).table.resolve r.ctor = some occC ∧
            (match sSort, c with
             | .inl s, c => L.B.coord occC = some (.ctor η s c)
             | .inr a, c =>
               let aux := (L.E.get η).block.auxSorts a
               let c_aux := c.cast aux.nctors_eq.symm
               L.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
               ∀ dec_aux, L.B.indDecor aux.head = some dec_aux →
                 (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                   ((dec.ctorPerm (.inr a) c).toMeta j).val =
                     ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                       have hj := j.isLt; have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                       omega⟩).val) ∧
                 (dec.srcFields (.inr a) c =
                   (Ctx.substN ((L.E.get η).block.auxParams η a Level.param .var)
                     (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                     ((dec_aux.srcFields (.inl aux.sort) c_aux){(L.E.get η).block.auxLevels a Level.param})).castEnd
                     (by
                       have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                       omega))) ∧
            (let rhs := field (.ruleRhs r)
             ExprDenotes index L.E .all rhs.table rhs.nodes rhs.levels d.params hnd .nil
               (fun _ => none) r.rhs rhs₀) ∧
            (let rhs := field (.ruleRhs r)
             ProjTeleOK index L.E rhs.table rhs.nodes r.rhs rhs₀) ∧
            (L.E[.nil] ⊢ rhs₀ : publicRuleRedexPiType L.E η ls l dec sSort c) ∧
            (L.E[publicRuleRedexCtx L.E η ls l dec sSort c] ⊢
              rhs₀.wkClosed.apps (fun v => .var v) ≡
                publicRuleSaturatedRedex L.E η ls l dec sSort c :
              publicRuleRedexRet L.E η ls dec sSort c)) ∧
    (∀ q, d.kind = .quotient q →
      ∃ (η : Head L.ζ .quot),
        (q = "type" → rc = .quotTy η) ∧ (q = "ctor" → rc = .quotMk η) ∧
        (q = "lift" → rc = .quotLift η) ∧ (q = "ind" → rc = .quotInd η))

/-- Session rows read every installed field with the same cells and table. -/
def RowReads (L : LogicalWorld H) (d : RowView H) (occ : Placement) : Prop :=
  RowReadsWith index L (fun _ => ⟨L.B, L.nodes, L.srcLevels⟩) d occ

/-! ### Projection motives indexed by the block decoration -/

/-- A block decoration along a head renaming: the same permutations, mapped written fields. -/
def _root_.Leap.EndStatement.IndBlockDecor.mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (r : HeadRen ζ₁ ζ₂)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η) :
    IndBlockDecor E₂ (r.apply η) where
  ctorPerm := d.ctorPerm
  srcFields := fun s c => (d.srcFields s c).mapHead r
  onlyProp := d.onlyProp

/-- The projection motive of every written field of a level-zero, index-free, single-constructor
member of the block at `η` with decoration `dec` is typed at its positional field's sort, given
`GenericProjOK` at every earlier written ordinary field that a later written field mentions. -/
def PropProjMotiveOKForDecor {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (dec : IndBlockDecor E η) : Prop :=
  ∀ (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (g : Fin (ι.allCtorArity (.inl sSort) c)),
    (E.get η).block.level = .zero →
    (∀ c' : Fin (ι.nctors sSort), c' = c) →
    let p := dec.ctorPerm (.inl sSort) c
    let Wc := dec.srcFields (.inl sSort) c
    let earlier : Prop :=
      ∀ (j : Nat) (hjg : j < g.val) (f : Fin (ι.ctors sSort c).nfields),
        splitFields (p.toMeta ⟨j, by omega⟩) = .inl f →
        SrcFieldMentioned Wc j →
        GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls
          ((((E.get η).block.ctors sSort c).ordinary f).level{ls}) (.inl f)
    match splitFields (p.toMeta g) with
    | .inl f =>
      earlier →
      E[(E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
        canonicalProjMotive E η (Head.here.map pre.sigs) sSort c hi ls Subst.id (.inl f) :
        .sort ((((E.get η).block.ctors sSort c).ordinary f).level{ls})
    | .inr r =>
      earlier →
      ∃ u_r : Level ℓ,
        E[(E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
          canonicalProjMotive E η (Head.here.map pre.sigs) sSort c hi ls Subst.id (.inr r) :
          .sort u_r

/-- The decorated motive clause in every well-formed target of a seed-preserving environment
map, at the mapped decoration. -/
def PropProjMotiveOKMapStable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (dec : IndBlockDecor E η) : Prop :=
  ∀ {ζ₁ : Sigs} {E₁ : Env ζ₁}, EnvWF E₁ → ∀ (pre₁ : punitEnv.as ⟶ E₁.as) (r : HeadRen ζ ζ₁),
    EnvMap E E₁ r →
    r.apply (Head.here.map pre.sigs) = Head.here.map pre₁.sigs →
    PropProjMotiveOKForDecor E₁ pre₁ (r.apply η) (dec.mapHead (E₂ := E₁) r)

/-- The projection-motive invariant: every decorated head satisfies the map-stable decorated
motive clause. -/
def PropProjMotiveOKStable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    (indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (dec : IndBlockDecor E η),
    indDecor η = some dec → PropProjMotiveOKMapStable E pre η dec

end Leap.SessionTheory
