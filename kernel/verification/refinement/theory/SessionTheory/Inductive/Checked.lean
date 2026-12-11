module

public import SessionTheory.Inductive.Tables
public import SessionTheory.Inductive.Evidence
public import SessionTheory.Interface

@[expose] public section

/-!
# The checked block

The semantic evidence of a checked block over a predecessor world: the former, entry and constructor
evidence of §12 with their dimensions tied to the block syntax, and the elimination decision.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} [DecidableEq H] {index : H → Nat} {h : Cut H} {q : RecordView H} {np : Nat}
  {types : List (SubmittedFormer H)}

/-- Field `g` of constructor `c` of member `j` is a return index: its local occurs in the opened index
suffix of the return spine. -/
def BlockSyntax.Fixed (syn : BlockSyntax index h q np types) (j : Fin (memberCount types syn.registry))
    (c : Fin (ctorsOf syn.outss j.val)) (g : Fin (syn.fields j c).length) : Prop :=
  BlockRaw.free ((syn.fields j c)[g]).1 ∈ (spine (syn.ret j c)).2.drop np

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ : Nat}

/-- The elimination evidence: unless the block eliminates only into `Prop`, a mutual block lives above
`Prop`, and a single member does, or has no constructors, or has one constructor each of whose fields
is a return index or lives in `Prop`. -/
def BlockSyntax.EliminationEv (syn : BlockSyntax index h q np types)
    (fe : FormerEv E₀ ℓ₀ (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (syn.fields j c).length) : Prop :=
  syn.onlyProp = false →
    (1 < memberCount types syn.registry → Level.one ≤ fe.level) ∧
    (memberCount types syn.registry = 1 → Level.one ≤ fe.level ∨
      (∀ j : Fin (memberCount types syn.registry), ctorsOf syn.outss j.val = 0) ∨
      ∃ (j : Fin (memberCount types syn.registry)) (c : Fin (ctorsOf syn.outss j.val)),
        ctorsOf syn.outss j.val = 1 ∧
        ∀ g : Fin (syn.fields j c).length,
          syn.Fixed j c g ∨ (ctor j c).u ⟨g.val, by rw [dims]; exact g.isLt⟩ = .zero)


/-- The named placement of each primary former, decoded at the submission cells. -/
noncomputable def primaryPlacements (syn : BlockSyntax index h q np types) : Fin types.length → NamedPlacement :=
  fun s => ⟨syn.primaryNames[s.val]'(by
      have := syn.primaryNames_dec.length_eq; simp only [List.length_map] at this; omega),
    ⟨q.epoch, q.eventIdx, s.val⟩, true⟩

/-- The named placement of every expanded member: primaries at their rows, private families past every
row of the record. -/
noncomputable def memberPlacements (syn : BlockSyntax index h q np types) :
    Fin (types.length + syn.registry.length) → NamedPlacement :=
  fun j => if hs : j.val < types.length then primaryPlacements syn ⟨j.val, hs⟩ else
    ⟨syn.priv (j.val - types.length), ⟨q.epoch, q.eventIdx, q.rows.length + (j.val - types.length)⟩, true⟩

/-- The readings of the formers in the predecessor and of the constructor roots in the public and
expanded family-axiom worlds, at the ordered universe parameters of the block. -/
def RootReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j)
    (pubCtor : (s : Fin types.length) → Fin ((types[s]).constructors.length) → PubCtorEv fe s) : Prop :=
  (∀ j, ExprDenotes index W.E .all (W.pub index h q.after) q.after.node q.after.level syn.universes
      syn.universes_nodup .nil (fun _ => none) (syn.former j).1 (fe.A j)) ∧
  UnivDenotes index q.after.level syn.universes syn.universes_nodup syn.resultLevel fe.level ∧
  (let A := fun s : Fin types.length => fe.A (Fin.castAdd syn.registry.length s)
   let V := axWorld W A (primaryPlacements syn) types.length (Nat.le_refl _)
   ∀ s c, ∃ X, ExprDenotes index V.1.E .all (axiomTable index W h q.before A (primaryPlacements syn))
      q.before.node q.before.level syn.universes syn.universes_nodup .nil (fun _ => none)
      (syn.pubRoot s c).1 X ∧ HEq X (pubCtor s c).ty) ∧
  (let V := axWorld W fe.A (memberPlacements syn) (types.length + syn.registry.length) (Nat.le_refl _)
   ∀ j c, ∃ X, ExprDenotes index V.1.E .all (axiomTable index W h q.after fe.A (memberPlacements syn))
      q.after.node q.after.level syn.universes syn.universes_nodup .nil (fun _ => none)
      (syn.expandedRoot j c).1 X ∧ HEq X (ctor j c).ty)


/-- An open tree reads as `X` through some handle that decodes to it. -/
def TreeReads {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as} (B : BindingTable H E pre) (C : Cells H)
    (ps : List H) (hnd : ps.Nodup) {n m : Nat} (Ξ : LocalTele ζ ps.length n m) (φ : H → Option (Var n))
    (t : BlockRaw H) (X : Expr ζ ps.length n) : Prop :=
  ∃ e, TreeAt index C e t ∧ ExprDenotes index E .all B C.node C.level ps hnd Ξ φ e X

/-- The free map of the opened locals `xs`: the `i`-th local is variable `i`. -/
def localMap (xs : List H) (n : Nat) : H → Option (Var n) :=
  fun x => match xs.idxOf? x with
    | some i => if h : i < n then some ⟨i, h⟩ else none
    | none => none

/-- The readings of each expanded constructor's fields in the expanded family-axiom world: written
domains as `Φw`, unannotated domains as the telescope `Φ`, and return indices as `is`, each over the
parameters and the preceding fields. -/
def FieldReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (syn.fields j c).length) : Prop :=
  let V := axWorld W fe.A (memberPlacements syn) (types.length + syn.registry.length) (Nat.le_refl _)
  let B := axiomTable index W h q.after fe.A (memberPlacements syn)
  ∀ j c (g : Fin (syn.fields j c).length),
    let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
    let xs := syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst
    (∃ Γ X, HEq Γ (fe.paramsUp (types.length + syn.registry.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le) ∧
      TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
        (localMap xs (fe.np + g.val)) ((syn.fields j c)[g]).2 X ∧ HEq X ((ctor j c).Φw gc)) ∧
    (∃ (hu : g.val < (syn.unannotated j c).length), ∃ Γ X,
      HEq Γ (fe.paramsUp (types.length + syn.registry.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le) ∧
      TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
        (localMap xs (fe.np + g.val)) ((syn.unannotated j c)[g.val]) X ∧ HEq X (teleAt (ctor j c).Φ gc))


/-- The readings of each field exit in the expanded family-axiom world: an ordinary exit's reclosed
tail as `O`; a recursive exit's argument domains as `Δ`, its target as `t` and its indices as `κ`. -/
def ExitReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (syn.fields j c).length) : Prop :=
  let V := axWorld W fe.A (memberPlacements syn) (types.length + syn.registry.length) (Nat.le_refl _)
  let B := axiomTable index W h q.after fe.A (memberPlacements syn)
  ∀ j c (g : Fin (syn.fields j c).length),
    let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
    let xs := syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst
    let args := syn.args j c g
    match syn.exits j c g, (ctor j c).exit gc with
    | .ordinary, .ordinary O _ => ∃ Γ X,
        HEq Γ (fe.paramsUp (types.length + syn.registry.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le) ∧
        TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
          (localMap xs (fe.np + g.val)) (bindRaw false args (syn.tails j c g)) X ∧ HEq X O
    | .recursive t idx, .recursive arity Δ t' κ _ _ =>
        args.length = arity ∧ (FieldExit.recursive t idx).targetNum = some t'.val ∧
        (∀ (i : Fin arity) (hi : i.val < args.length), ∃ Γ X,
          HEq Γ (fe.paramsUp (types.length + syn.registry.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le ++
            teleTake Δ i.val i.isLt.le) ∧
          TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
            (localMap (xs ++ (args.take i.val).map Prod.fst) (fe.np + g.val + i.val)) (args[i.val]).2 X ∧
          HEq X (teleAt Δ i)) ∧
        (∀ (i : Fin (fe.nidx t')) (hi : i.val < idx.length), ∃ Γ X,
          HEq Γ (fe.paramsUp (types.length + syn.registry.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le ++ Δ) ∧
          TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
            (localMap (xs ++ args.map Prod.fst) (fe.np + g.val + arity)) (idx[i.val]) X ∧ HEq X (κ i))
    | _, _ => False

/-- The readings of each expanded constructor's return indices over the parameters and all its fields. -/
def ReturnReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j) : Prop :=
  let V := axWorld W fe.A (memberPlacements syn) (types.length + syn.registry.length) (Nat.le_refl _)
  let B := axiomTable index W h q.after fe.A (memberPlacements syn)
  ∀ j c (i : Fin (fe.nidx j)), ∃ (hi : i.val < ((spine (syn.ret j c)).2.drop np).length), ∃ Γ X,
    HEq Γ (fe.paramsUp (types.length + syn.registry.length) ++ (ctor j c).Φ) ∧
    TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
      (localMap (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) (fe.np + (ctor j c).nf))
      (((spine (syn.ret j c)).2.drop np)[i.val]) X ∧ HEq X ((ctor j c).is i)


/-- The literal Π domains of the first `n` binders of a closed tree. -/
def blockPiDoms : Nat → BlockRaw H → Option (List (BlockRaw H))
  | 0, _ => some List.nil
  | n + 1, .pi A B => (blockPiDoms n B).map (A :: ·)
  | _ + 1, _ => none

/-- The readings of each public constructor's unannotated local types in the public family-axiom world,
over the parameters and the preceding unannotated fields. -/
def PublicReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (pubCtor : (s : Fin types.length) → Fin ((types[s]).constructors.length) → PubCtorEv fe s) : Prop :=
  let A := fun s : Fin types.length => fe.A (Fin.castAdd syn.registry.length s)
  let V := axWorld W A (primaryPlacements syn) types.length (Nat.le_refl _)
  let B := axiomTable index W h q.before A (primaryPlacements syn)
  ∀ s c, ∃ doms, blockPiDoms (np + (pubCtor s c).nf) (syn.pubRoot s c).2.1 = some doms ∧
    ∀ (g : Fin (pubCtor s c).nf), ∃ (hg : np + g.val < doms.length), ∃ u,
      ∃ (Γ : Ctx V.1.ζ syn.universes.length 0 (fe.np + g.val)) (X : Expr V.1.ζ syn.universes.length (fe.np + g.val)),
      Unannotates syn.unary syn.binary (doms[np + g.val]) u ∧
      HEq Γ (fe.paramsUp types.length ++ teleTake (pubCtor s c).Wu g g.isLt.le) ∧
      TreeReads (index := index) V.1.E B q.before syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
        (fun _ => none) u X ∧ HEq X (teleAt (pubCtor s c).Wu g)

/-- The readings of each registry entry: its container occurrence carries the entry's older head and
sort, and the saved application's level and parameter arguments read as `us` and `d` over the
parameters. -/
def EntryReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (entry : (a : Fin syn.registry.length) → EntryEv fe a) : Prop :=
  let A := fun s : Fin types.length => fe.A (Fin.castAdd syn.registry.length s)
  let V := axWorld W A (primaryPlacements syn) types.length (Nat.le_refl _)
  let B := axiomTable index W h q.after A (primaryPlacements syn)
  ∀ a, ∃ t n us args, syn.template (syn.privFam a) = some t ∧ spine t = (.const n us, args) ∧
    W.coord (syn.registry[a]).key.containerOcc = some (.ind (entry a).η (entry a).sort) ∧
    (∃ hus : us.length = (entry a).J.nlevels, ∀ i : Fin (entry a).J.nlevels,
      UnivDenotes index q.after.level syn.universes syn.universes_nodup (us[i.val]'(by rw [hus]; exact i.isLt))
        ((entry a).us i)) ∧
    ∃ hargs : args.length = (entry a).J.nparams, ∀ i : Fin (entry a).J.nparams, ∃ Γ X,
      HEq Γ (fe.paramsUp types.length) ∧
      TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
        (localMap (syn.P.map Prod.fst) fe.np) (args[i.val]'(by rw [hargs]; exact i.isLt)) X ∧
      HEq X ((entry a).d i)


/-- The readings of the former telescopes in the predecessor: each parameter binder of the generator
and each index binder of member `j` reads as a type convertible to the corresponding entry of
`fe.params` and `fe.indices j` over the earlier binders. -/
def FormerReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length)) : Prop :=
  (∃ hP : syn.genP.length = fe.np, ∀ i : Fin fe.np, ∃ D u,
    TreeReads (index := index) W.E (W.pub index h q.after) q.after syn.universes syn.universes_nodup
      (LocalTele.ofCtx (teleTake (closedTele fe.params) i i.isLt.le))
      (localMap ((syn.genP.take i.val).map Prod.fst) (0 + i.val)) (syn.genP[i.val]'(by rw [hP]; exact i.isLt)).2 D ∧
    W.E[teleTake (closedTele fe.params) i i.isLt.le] ⊢ D ≡ teleAt (closedTele fe.params) i : .sort u) ∧
  ∀ j, ∃ hI : (syn.genSorts j).indices.length = fe.nidx j, ∀ i : Fin (fe.nidx j), ∃ D u,
    TreeReads (index := index) W.E (W.pub index h q.after) q.after syn.universes syn.universes_nodup
      (LocalTele.ofCtx (fe.params ++ teleTake (fe.indices j) i i.isLt.le))
      (localMap (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take i.val).map Prod.fst) (fe.np + i.val))
      ((syn.genSorts j).indices[i.val]'(by rw [hI]; exact i.isLt)).2 D ∧
    W.E[fe.params ++ teleTake (fe.indices j) i i.isLt.le] ⊢ D ≡ teleAt (fe.indices j) i : .sort u


/-- The support of field `g` of a public constructor as earlier fields. -/
def supportFins (fields : List (OpenBinder H)) (g : Nat) : List (Fin g) :=
  (supportOf fields g).filterMap fun j => if hj : j < g then some ⟨j, hj⟩ else none

/-- The expanded constructor of a primary member at a public constructor ordinal. -/
def BlockSyntax.pubToExp (syn : BlockSyntax index h q np types) (s : Fin types.length)
    (c : Fin ((types[s]).constructors.length)) : Fin (ctorsOf syn.outss (Fin.castAdd syn.registry.length s).val) :=
  ⟨c.val, by
    have hc := BlockSyntaxCore.ctorsOf_primary index syn.toBlockSyntaxCore s
    simp only [Fin.val_castAdd]
    rw [hc]; exact c.isLt⟩

/-- The readings of the support items of qualifying constructors: each field's expanded and public
written domains read, over the parameters and the field's own support, as its support item. -/
def SupportReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j)
    (pubCtor : (s : Fin types.length) → Fin ((types[s]).constructors.length) → PubCtorEv fe s)
    (nf_eq : ∀ s c, (pubCtor s c).nf = (ctor (Fin.castAdd syn.registry.length s) (syn.pubToExp s c)).nf)
    (support : ∀ s c, Qualifies fe (fun s => (types[s]).constructors.length) s →
      ∀ g, SupportEv fe (ctor (Fin.castAdd syn.registry.length s) (syn.pubToExp s c)) (pubCtor s c) (nf_eq s c)
        (fun g => supportFins (syn.pubFields s c) g.val) g)
    (inc : ∀ s c (_ : Qualifies fe (fun s => (types[s]).constructors.length) s)
      (g : Fin (ctor (Fin.castAdd syn.registry.length s) (syn.pubToExp s c)).nf)
      (i : Fin (supportFins (syn.pubFields s c) g.val).length),
      Fin (fe.np + (supportFins (syn.pubFields s c)
        (supportField fe g ((supportFins (syn.pubFields s c) g.val).get i)).val).length) → Fin (fe.np + i)) :
    Prop :=
  let A := fun s : Fin types.length => fe.A (Fin.castAdd syn.registry.length s)
  let V₀ := axWorld W A (primaryPlacements syn) types.length (Nat.le_refl _)
  let B₀ := axiomTable index W h q.after A (primaryPlacements syn)
  let V := axWorld W fe.A (memberPlacements syn) (types.length + syn.registry.length) (Nat.le_refl _)
  let B := axiomTable index W h q.after fe.A (memberPlacements syn)
  ∀ s c hq g,
    let j := Fin.castAdd syn.registry.length s
    let L := supportFins (syn.pubFields s c) g.val
    let expIds := L.filterMap fun i => ((syn.fields j (syn.pubToExp s c))[i.val]?).map Prod.fst
    let pubIds := L.filterMap fun i => ((syn.pubFields s c)[i.val]?).map Prod.fst
    (∃ x dom Γ X, (syn.fields j (syn.pubToExp s c))[g.val]? = some (x, dom) ∧
      HEq Γ (fe.paramsUp (types.length + syn.registry.length) ++ supportTele fe (support s c hq) (inc s c hq) g) ∧
      TreeReads (index := index) V.1.E B q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
        (localMap (syn.P.map Prod.fst ++ expIds) (fe.np + L.length)) dom X ∧ HEq X (support s c hq g).dom) ∧
    ∃ x dom Γ X, (syn.pubFields s c)[g.val]? = some (x, dom) ∧
      HEq Γ (fe.paramsUp types.length ++ supportTeleW fe (support s c hq) (inc s c hq) g) ∧
      TreeReads (index := index) V₀.1.E B₀ q.after syn.universes syn.universes_nodup (LocalTele.ofCtx Γ)
        (localMap (syn.P.map Prod.fst ++ pubIds) (fe.np + L.length)) dom X ∧ HEq X (support s c hq g).domW

/-- The checked evidence of a block over a predecessor world: former, entry and constructor evidence
with dimensions tied to the syntax, the support items of qualifying constructors, the chosen readings
and the elimination decision. -/
structure CheckedBlock (syn : BlockSyntax index h q np types) (W : TWorld) where
  catalogue : ContainerCatalogueAt index (W.pub index h q.before) (sessionHdAt index h) (rowsAt index h)
    (sessionRowKey index h) (fun r => sessionHead index r.cells) syn.containers
  fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length)
  np_eq : fe.np = np
  entry : (a : Fin syn.registry.length) → EntryEv fe a
  ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j
  pubCtor : (s : Fin types.length) → Fin ((types[s]).constructors.length) → PubCtorEv fe s
  dims_idx : ∀ j, fe.nidx j = syn.arity j.val
  dims_ctor : ∀ j c, (ctor j c).nf = (syn.fields j c).length
  dims_pub : ∀ s c, (pubCtor s c).nf = (syn.pubFields s c).length
  nf_eq : ∀ s c, (pubCtor s c).nf = (ctor (Fin.castAdd syn.registry.length s) (syn.pubToExp s c)).nf
  support : ∀ s c, Qualifies fe (fun s => (types[s]).constructors.length) s →
    ∀ g, SupportEv fe (ctor (Fin.castAdd syn.registry.length s) (syn.pubToExp s c)) (pubCtor s c) (nf_eq s c)
      (fun g => supportFins (syn.pubFields s c) g.val) g
  inc : ∀ s c (_ : Qualifies fe (fun s => (types[s]).constructors.length) s)
    (g : Fin (ctor (Fin.castAdd syn.registry.length s) (syn.pubToExp s c)).nf)
    (i : Fin (supportFins (syn.pubFields s c) g.val).length),
    Fin (fe.np + (supportFins (syn.pubFields s c)
      (supportField fe g ((supportFins (syn.pubFields s c) g.val).get i)).val).length) → Fin (fe.np + i)
  inc_eq : ∀ s c hq g i v,
    (supportThin (np := fe.np) (supportFins (syn.pubFields s c) g.val) i.val i.isLt.le (inc s c hq g i v)).val =
      (supportThin (np := fe.np) (supportFins (syn.pubFields s c)
        (supportField fe g ((supportFins (syn.pubFields s c) g.val).get i)).val)
        _ (Nat.le_refl _) v).val
  supported : ∀ s c hq g, SupportTyped fe (support s c hq) (inc s c hq) g
  reads : RootReadings syn W fe ctor pubCtor ∧ FieldReadings syn W fe ctor dims_ctor ∧
    ExitReadings syn W fe ctor dims_ctor ∧ ReturnReadings syn W fe ctor ∧ PublicReadings syn W fe pubCtor ∧
    EntryReadings syn W fe entry ∧ FormerReadings syn W fe
  restrictedReads : SupportReadings syn W fe ctor pubCtor nf_eq support inc
  elimination : syn.EliminationEv fe ctor dims_ctor


variable (index) in
/-- The evidence a successful, safe inductive block record supplies after a cut: its submission and
fresh placement, its syntax, and for every coupled predecessor world its checked evidence. -/
structure BlockEvidence (h : Cut H) (q : RecordView H) where
  np : Nat
  types : List (SubmittedFormer H)
  submission : q.submitted = .block np types
  safe : q.submittedSafe = true
  fresh : CutWF index (h.snoc q)
  nonempty : types ≠ List.nil
  syn : BlockSyntax index h q np types
  checked : ∀ W : TWorld, EnvWF W.E → CatOK index h W → CutSem index h W → Nonempty (CheckedBlock syn W)

end Leap.SessionTheory
