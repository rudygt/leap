module

public import SessionTheory.World
public import SessionTheory.Decoded
public import SessionTheory.DiscoverRun

@[expose] public section

/-!
# Nested discovery of a block at its read sites

The predecessor container catalogue keyed by the typed head and matching each container's constructors
in order, the reading of the registry's parameter trees, and nested discovery of a block on its run,
with the session's readings: structural names in the cut and private families by allocation ordinal.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

/-! ### Readings at typed heads -/

variable {H : Type} (index : H → Nat)

/-- Reading of a decoded tree abstracted over the block parameters, each head resolved to a placement
by `HdAt`. -/
inductive DExprReadsIn {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable H E pre) {Hd : Type} (HdAt : Hd → Placement → Prop)
    (psNames : List Lean.Name) :
    {n m : Nat} → LocalTele ζ psNames.length n m → DExpr Hd → Expr ζ psNames.length n → Prop where
  | bound {n m} {Ξ : LocalTele ζ psNames.length n m} {idx : Nat} (h : idx < n) :
      DExprReadsIn E K B HdAt psNames Ξ (.bound idx) (.var ⟨n - 1 - idx, by omega⟩)
  | sort {n m} {Ξ : LocalTele ζ psNames.length n m} {ru l} :
      rawUnivToLevel psNames ru = some l →
      DExprReadsIn E K B HdAt psNames Ξ (.sort ru) (.sort l)
  | const {n m} {Ξ : LocalTele ζ psNames.length n m} {hd rus occ rc ls e} :
      HdAt hd occ → B.coord occ = some rc →
      rus.mapM (rawUnivToLevel psNames) = some ls →
      denoteCoord E B rc ls = some e →
      DExprReadsIn E K B HdAt psNames Ξ (.const hd rus) e.wkClosed
  | app {n m} {Ξ : LocalTele ζ psNames.length n m} {rf ra ef ea} :
      DExprReadsIn E K B HdAt psNames Ξ rf ef → DExprReadsIn E K B HdAt psNames Ξ ra ea →
      DExprReadsIn E K B HdAt psNames Ξ (.app rf ra) (.app ef ea)
  | lam {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rb et eb} :
      DExprReadsIn E K B HdAt psNames Ξ rt et → DExprReadsIn E K B HdAt psNames (Ξ.snocVar et) rb eb →
      DExprReadsIn E K B HdAt psNames Ξ (.lam rt rb) (.lam et eb)
  | pi {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rb et eb} :
      DExprReadsIn E K B HdAt psNames Ξ rt et → DExprReadsIn E K B HdAt psNames (Ξ.snocVar et) rb eb →
      DExprReadsIn E K B HdAt psNames Ξ (.pi rt rb) (.forallE et eb)
  | letE {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rv rb et ev eb} :
      DExprReadsIn E K B HdAt psNames Ξ rt et → DExprReadsIn E K B HdAt psNames Ξ rv ev →
      DExprReadsIn E K B HdAt psNames (Ξ.snocLet et ev) rb eb →
      DExprReadsIn E K B HdAt psNames Ξ (.letE rt rv rb) (.letE et ev eb)
  | natLit {n m} {Ξ : LocalTele ζ psNames.length n m} {k t} :
      litN E B k = some t → DExprReadsIn E K B HdAt psNames Ξ (.natLit k) t.wkClosed
  | strLit {n m} {Ξ : LocalTele ζ psNames.length n m} {s t} :
      litS E B s = some t → DExprReadsIn E K B HdAt psNames Ξ (.strLit s) t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m}
      {Ξ : LocalTele ζ psNames.length n m}
      {o idx rs occ sSort ct hi ls v ps_raw fieldIdx d es} :
      HdAt o occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = ct) →
      (hlt : idx < ι.allCtorArity (.inl sSort) ct) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) ct).toMeta ⟨idx, hlt⟩) →
      DExprReadsIn E K B HdAt psNames Ξ rs es →
      E[Ξ.toCtx] ⊢[K] es.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort ct hi ls v
        (d.ctorPerm (.inl sSort) ct) (d.srcFields (.inl sSort) ct) ⟨idx, hlt⟩ →
      DExprReadsIn E K B HdAt psNames Ξ (.proj o idx rs)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort ct hi ls v ps_raw fieldIdx es)

/-- The predecessor container catalogue keyed by the typed head: a head is a container when the
placement it resolves to (`hdAt`) is a former in `B₀`, whose sibling formers are the rows `rowAt` gives
at their placements; each sibling's constructors are matched in order, the `k`-th constructor key of
the former row resolving at that row's capture, as its `k`-th constructor read (`rowKey`), to the row of the `k`-th constructor, whose
type decodes at that row's head reading to the catalogue's `k`-th constructor tree. -/
def ContainerCatalogueAt {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable H E₀ pre₀)
    {Hd : Type} (hdAt : Hd → Placement → Prop) (rowAt : Placement → Option (PlacedRow H))
    (rowKey : PlacedRow H → Nat → H → Placement → Prop) (rowHead : PlacedRow H → H → Hd → Prop)
    (containers : Hd → Option (ContainerAt Hd Placement)) : Prop :=
  ∀ hd,
    match containers hd with
    | some ci =>
      ∃ (ι_c : IndSig) (η_c : Head ζ₀ (.inductive ι_c)) (s_c : Fin ι_c.nsorts)
        (hso : ci.siblingOccs.length = ι_c.nsorts) (hsc : ci.siblingCtors.length = ι_c.nsorts),
        hdAt hd ci.occ ∧ B₀.coord ci.occ = some (.ind η_c s_c) ∧
        ci.sortIdx = s_c.val ∧ ci.nsorts = ι_c.nsorts ∧ ci.nlevels = ι_c.nlevels ∧ ci.nparams = ι_c.nparams ∧
        ci.levelParams.length = ι_c.nlevels ∧
        ∀ j : Fin ι_c.nsorts,
          let sibOcc := ci.siblingOccs[j.val]'(by omega)
          let ctorTrees := ci.siblingCtors[j.val]'(by omega)
          B₀.coord sibOcc = some (.ind η_c j) ∧
          ∃ (sib : PlacedRow H) (pSz iSz : Nat) (ctorsV : List H) (recF reflF : Bool) (nSz : Nat)
            (allV : List H) (resL idxL : H),
            rowAt sibOcc = some sib ∧
            sib.row.kind = .former pSz iSz ctorsV recF reflF nSz allV resL idxL ∧
            pSz = ι_c.nparams ∧
            List.Forall₂ (NameDenotes index sib.cells.key) sib.row.params ci.levelParams ∧
            ∃ (hcn : ctorsV.length = ι_c.nctors j) (hct : ctorTrees.length = ctorsV.length),
            ∀ (k : Nat) (hk : k < ctorsV.length),
              ∃ (o : Placement) (r : PlacedRow H),
                rowKey sib k (ctorsV[k]'hk) o ∧ rowAt o = some r ∧
                B₀.coord o = some (.ctor η_c j ⟨k, by omega⟩) ∧
                DExprDenotes index (rowHead r) r.cells r.row.ty (ctorTrees[k]'(by omega))
    | none =>
      ∀ o (ι_c : IndSig) (η_c : Head ζ₀ (.inductive ι_c)) (s_c : Fin ι_c.nsorts),
        hdAt hd o → B₀.coord o ≠ some (.ind η_c s_c)

/-- Nested discovery of a block at typed heads, on the run `w`: the decoded universe names; the primary
family heads read by `famHead`; the container catalogue; each submitted constructor body below the
parameters, decoded at its own site's head reading `seedHead s c`; the run of replacement from those
seeds to the final registry and expanded bodies, at the block's levels, the private families `privAt`
and the guard's literal observation `litSupport`; and per auxiliary sort its container coordinate, sort, levels and parameter trees, read at
the discovery stage table `B_F` with a primary family head at its role placement `occ s`. -/
def AuxDiscoveryAt {ζ₀ : Sigs} (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (occ : Nat → Placement) (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (ps : List H) (hnl : ι.nlevels = ps.length) {Hd : Type} (w : DiscoveryAt Hd Placement)
    (hdAt : Hd → Placement → Prop) (famHead : H → Hd → Prop) (seedHead : Nat → Nat → H → Hd → Prop)
    (privAt : Nat → Hd) (litSupport : Bool → Hd → Prop) (rowAt : Placement → Option (PlacedRow H))
    (rowKey : PlacedRow H → Nat → H → Placement → Prop) (rowHead : PlacedRow H → H → Hd → Prop) : Prop :=
  ∃ (psNames : List Lean.Name) (hpsNames : List.Forall₂ (NameDenotes index before.key) ps psNames)
    (hlen : w.registry.length = ι.nnested),
    List.Forall₂ famHead (types.map fun ty => ty.sig.name) w.primary ∧
    ContainerCatalogueAt index B₀ hdAt rowAt rowKey rowHead w.containers ∧
    w.seeds.length = types.length ∧
    (∀ (s : Nat) (hs : s < types.length) (hs' : s < w.seeds.length),
      (w.seeds[s]'hs').length = (types[s]'hs).constructors.length ∧
      ∀ (c : Nat) (hc : c < (types[s]'hs).constructors.length) (hc' : c < (w.seeds[s]'hs').length),
        ∃ d, DExprDenotes index (seedHead s c) before ((types[s]'hs).constructors[c]'hc).sig.ty d ∧
          d.peelPis params = some ((w.seeds[s]'hs')[c]'hc')) ∧
    ReplaceQueueAt w.containers w.primary privAt litSupport params (psNames.map .param) List.nil w.seeds w.outss
      w.registry ∧
    ∀ (a : Fin ι.nnested),
      let k := (w.registry[a.val]'(by omega)).key
      let aux := I.auxSorts a
      let hpsEq : ι.nlevels = psNames.length := by
        have := List.Forall₂.length_eq hpsNames; omega
      B₀.coord k.containerOcc = some (.ind aux.head aux.sort) ∧
      k.containerSort = aux.sort.val ∧
      (∃ (hrl : k.rawLevels.length = aux.containerSig.nlevels),
        ∀ (j : Fin aux.containerSig.nlevels),
          rawUnivToLevel psNames (k.rawLevels[j.val]'(by omega)) =
            some (hpsEq ▸ aux.levels j)) ∧
      (∃ (hap : k.abstractedParams.length = aux.containerSig.nparams),
        ∀ (q : Fin aux.containerSig.nparams),
          ∃ eParam,
            DExprReadsIn (E₀.snoc (.inductive I)) stageFRules B_F
              (fun hd o => (∃ s : Nat, w.primary[s]? = some hd ∧ o = occ s) ∨
                ((∀ s : Nat, w.primary[s]? ≠ some hd) ∧ hdAt hd o)) psNames
              (LocalTele.ofCtx (hpsEq ▸ (I.params.map (.step .refl))))
              (k.abstractedParams[q.val]'(by omega)) eParam ∧
            HEq eParam (aux.params q))

/-! ### The session's readings -/

/-- The session reads a name slot of `C` as its structural name. -/
def sessionHead (C : Cells H) (slot : H) (hd : SessionHead) : Prop :=
  ∃ n, NameDenotes index C.key slot n ∧ hd = .name n

/-- The rows of a cut by placement. -/
noncomputable def rowsAt (h : Cut H) (o : Placement) : Option (PlacedRow H) :=
  (h.rows index).find? (·.occ = o)

theorem rowsAt_some {h : Cut H} {o : Placement} {r : PlacedRow H} (hr : rowsAt index h o = some r) :
    r ∈ h.rows index ∧ r.occ = o :=
  ⟨List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩

/-- The session resolves a name head by its structural name in the cut; a private family resolves to
no predecessor placement. -/
noncomputable def sessionHdAt (h : Cut H) : SessionHead → Placement → Prop
  | .name n, o => atName (h.named index) n = some o
  | .priv _, _ => False

/-- The session resolves a key of a predecessor row by its structural name in the cut. -/
noncomputable def sessionRowKey (h : Cut H) (r : PlacedRow H) (_k : Nat) (key : H) (o : Placement) : Prop :=
  resolveAt (h.named index) (decodeName index r.cells) key = some o

end Leap.SessionTheory
