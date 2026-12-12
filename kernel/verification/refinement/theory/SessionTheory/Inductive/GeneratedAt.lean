module

public import SessionTheory.Inductive.PresentedRule
public import SessionTheory.Inductive.Certified

@[expose] public section

/-!
# The generated and positional correspondences at read sites

The generated package and positional correspondences with the tables of their recursor rows and rules
given per read site, the stage readings certified, and each generated rule bound to the block's source
presentation through the head and recursor readings of its site. At one table and structural heads
they give the signed correspondences.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The read sites of the installed recursor rows: the owner and the signature of member `m`'s
recursor, and the constructor label, the staged and the completed right-hand side of its rule `c`. -/
inductive RecSite where
  | owner (m : Nat)
  | sig (m : Nat)
  | ctor (m c : Nat)
  | rhsStage (m c : Nat)
  | rhsAll (m c : Nat)

/-- The generated package correspondence at read sites: each field of a recursor row and of its rules is
read at its own table `Bsite`, the stage readings certified, and a primary owner and rule constructor
label resolve to their roles; each rule
binds the block's source presentation to the lists its inspection selects, with the head reading and
the recursor reading of its site, and keeps the structural rule clause. -/
structure GeneratedRecCorrespAt {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre₀ : punitEnv.as ⟶ E₀.as) {ι : IndSig}
    (I : Inductive ζ₀ ι) {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (Bsite : RecSite → BindingTable H (E₀.snoc (.inductive I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (installed : List (H × RowView H)) (after : Cells H)
    {Hd : Type} (head : Nat → Nat → H → Hd → Prop) (recHead : Nat → Nat → H → Nat → Prop)
    (pres : SourcePresentation Hd) : Prop where
  roleCountEq :
    installed.length = ι.nsorts + ctorCount types + ι.nsorts + ι.nnested
  nsortsEq : ι.nsorts = types.length
  recursorsMatch :
    ∃ (recNameFor : ι.SortIdx → H),
      (∀ (s : Fin ι.nsorts),
        ∃ recDecl, installed[recrOrd types s.val]? = some (recNameFor (.inl s), recDecl)) ∧
      (∀ (a : Fin ι.nnested),
        ∃ recDecl, installed[auxRecrOrd types a.val]? = some (recNameFor (.inr a), recDecl)) ∧
      ∀ (idx : ι.SortIdx),
        let rowPos := match idx with
          | .inl s => recrOrd types s.val
          | .inr a => auxRecrOrd types a.val
        ∃ (recDecl : RowView H)
          (nParams nIndices nMotives nMinors : Nat) (rules : List (RuleView H))
          (kFlag : Bool) (indName : H)
          (psRec : List H) (hnodup : psRec.Nodup) (psNames : List Lean.Name)
          (hpsLen : psRec.length = (if decor.onlyProp then ι.nlevels else ι.nlevels + 1))
          (hrulesLen : rules.length = ι.allNctors idx),
          installed[rowPos]? = some (recNameFor idx, recDecl) ∧
          recDecl.Safe ∧
          recDecl.params = psRec ∧ List.Forall₂ (NameDenotes index after.key) psRec psNames ∧
          recDecl.kind = .recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
          nParams = ι.nparams ∧
          nIndices = ι.allNindices idx ∧
          nMotives = ι.nsorts + ι.nnested ∧
          nMinors = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
          (kFlag = true ↔
            ι.nsorts = 1 ∧ ι.nnested = 0 ∧ (∀ ν, I.level.eval ν = 0) ∧
            ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
              ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0) ∧
          (match idx with
           | .inl s =>
             let ind := types[s.val]'(by omega)
             NameHandleEq index before.key after.key ind.sig.name indName ∧
             ∃ o, (Bsite (.owner s.val)).resolve indName = some o ∧
               (Bsite (.owner s.val)).coord o = some (.ind .here s)
           | .inr a =>
             ∃ auxOcc,
               (Bsite (.owner (sortMember ι idx))).resolve indName = some auxOcc ∧
               (Bsite (.owner (sortMember ι idx))).coord auxOcc =
                 some (.ind (I.auxSorts a).head.there (I.auxSorts a).sort)) ∧
          let ls : Fin ι.nlevels → Level psRec.length := fun j =>
            if hop : decor.onlyProp then
              .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
            else
              .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          let l : Level psRec.length :=
            if hop : decor.onlyProp then .zero
            else .param ⟨0, by simp [hop] at hpsLen; omega⟩
          (∃ (R_ty : Expr (ζ₀.snoc (.inductive ι)) psRec.length 0) (uR : Level psRec.length),
            TypedReadC index E₀ pre₀ I stageCRules (Bsite (.sig (sortMember ι idx))) after.node
              after.level psRec hnodup .nil (fun _ => none)
              recDecl.ty R_ty (.sort uR) ∧
            TypeEqR (E₀.snoc (.inductive I)) stageCRules .nil R_ty
              (recrHeadSpecWithPerm (E₀.snoc (.inductive I)) .here idx ls l decor).type ∧
            (E₀.snoc (.inductive I))[.nil] ⊢ R_ty ≡
              (recrHeadSpecWithPerm (E₀.snoc (.inductive I)) .here idx ls l decor).type typ) ∧
          ∀ (c : Fin (ι.allNctors idx)),
            let rule := rules[c.val]'(by omega)
            rule.nfields = ι.allCtorArity idx c ∧
            pres.nIhs (sortMember ι idx) c.val = ι.allCtorNIhs idx c ∧
            (∀ q : Fin (ι.allCtorNIhs idx c), pres.targets (sortMember ι idx) c.val q.val =
              sortMember ι (ι.allCtorIhTarget idx c (publicIhCoreIdx decor idx c q))) ∧
            (match idx, c with
             | .inl s, c =>
               let ind := types[s.val]'(by omega)
               ∃ hc : c.val < ind.constructors.length,
                 NameHandleEq index before.key after.key
                   (ind.constructors[c.val]'hc).sig.name rule.ctor ∧
                 ∃ o, (Bsite (.ctor s.val c.val)).resolve rule.ctor = some o ∧
                   (Bsite (.ctor s.val c.val)).coord o = some (.ctor .here s c)
             | .inr a, c =>
               ∃ ctorOcc,
                 (Bsite (.ctor (sortMember ι idx) c.val)).resolve rule.ctor = some ctorOcc ∧
                 (Bsite (.ctor (sortMember ι idx) c.val)).coord ctorOcc =
                   some (.ctor (I.auxSorts a).head.there (I.auxSorts a).sort
                     (c.cast (I.auxSorts a).nctors_eq.symm))) ∧
            PresentedRuleRhs index decor after (head (sortMember ι idx) c.val) pres psNames
              (fun t n => recHead (sortMember ι idx) c.val n (sortMember ι t)) psRec idx c rule.rhs ∧
            (∃ ihSpecs,
              (∀ q : Fin (ι.allCtorNIhs idx c),
                let coreIdx := publicIhCoreIdx decor idx c q
                (ihSpecs q).1.length = ι.allCtorIhArity idx c coreIdx ∧
                (ihSpecs q).2.length = ι.allNindices (ι.allCtorIhTarget idx c coreIdx)) ∧
              OrientedRuleRhs index decor after recNameFor psRec idx c ihSpecs rule.rhs) ∧
            let redexPi := publicRuleRedexPiType (E₀.snoc (.inductive I)) .here ls l decor idx c
            let redexCtx := publicRuleRedexCtx (E₀.snoc (.inductive I)) .here ls l decor idx c
            let redexRet := publicRuleRedexRet (E₀.snoc (.inductive I)) .here ls decor idx c
            let satRedex := publicRuleSaturatedRedex (E₀.snoc (.inductive I)) .here ls l decor idx c
            ∃ (rhsExpr : Expr (ζ₀.snoc (.inductive ι)) psRec.length 0),
              TypedReadC index E₀ pre₀ I stageR0Rules (Bsite (.rhsStage (sortMember ι idx) c.val)) after.node
                after.level psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              TypedRead index (E₀.snoc (.inductive I)) .all (Bsite (.rhsAll (sortMember ι idx) c.val)) after.node
                after.level psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              let allVars : Fin (ι.casesEnd + ι.allCtorArity idx c) →
                  Expr (ζ₀.snoc (.inductive ι)) psRec.length (ι.casesEnd + ι.allCtorArity idx c) :=
                fun v => .var v
              (E₀.snoc (.inductive I))[redexCtx] ⊢
                (rhsExpr.wkClosed.apps allVars) ≡ satRedex : redexRet

/-- The installed row position of the recursor of expanded member `t`. -/
def recRowPos (types : List (SubmittedFormer H)) (t : Nat) : Nat :=
  if t < types.length then recrOrd types t else auxRecrOrd types (t - types.length)

theorem recRowPos_sortMember {ι : IndSig} {types : List (SubmittedFormer H)} (hns : ι.nsorts = types.length) :
    ∀ t : ι.SortIdx, recRowPos types (sortMember ι t) =
      match t with
      | .inl s => recrOrd types s.val
      | .inr a => auxRecrOrd types a.val
  | .inl s => by simp [recRowPos, sortMember, ← hns, s.isLt]
  | .inr a => by simp [recRowPos, sortMember, ← hns]

/-- The session's recursor reading at a rule: the inspected head names the installed recursor row of
the target member. -/
def sessionRecHead (after : Cells H) (installed : List (H × RowView H)) (types : List (SubmittedFormer H))
    (_m _c : Nat) (n : H) (t : Nat) : Prop :=
  ∃ k row, installed[recRowPos types t]? = some (k, row) ∧ NameHandleEq index after.key after.key n k

/-- The generated correspondence at one table, structural heads and the session's recursor reading gives
the signed generated correspondence. -/
theorem GeneratedRecCorrespAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} {ι : IndSig}
    {I : Inductive ζ₀ ι} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable H (E₀.snoc (.inductive I)) pre₁} {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here}
    {params : Nat} {types : List (SubmittedFormer H)} {before : Cells H} {installed : List (H × RowView H)}
    {after : Cells H} {pres : SourcePresentation SessionHead}
    (hg : GeneratedRecCorrespAt index E₀ pre₀ I (fun _ => B₁) decor params types before installed after
      (fun _ _ => sessionHead index after) (sessionRecHead index after installed types) pres) :
    GeneratedRecCorresp index E₀ I B₁ decor params types before installed after
      (sessionHead index after) pres := by
  obtain ⟨hrc, hns, recNameFor, hprim, haux, hidx⟩ := hg
  have hrow : ∀ t : ι.SortIdx, ∃ recDecl, installed[recRowPos types (sortMember ι t)]? = some (recNameFor t, recDecl) := by
    intro t
    rw [recRowPos_sortMember hns t]
    cases t with
    | inl s => exact hprim s
    | inr a => exact haux a
  refine ⟨hrc, hns, recNameFor, hprim, haux, fun idx => ?_⟩
  obtain ⟨recDecl, nParams, nIndices, nMotives, nMinors, rules, kFlag, indName, psRec, hnodup, psNames, hpsLen,
    hrulesLen, hrw, hsafe, hparams, hpsn, hkind, h1, h2, h3, h4, hk, hind, ⟨R_ty, uR, hR, hReq, hRdf⟩, hrules⟩ :=
    hidx idx
  refine ⟨recDecl, nParams, nIndices, nMotives, nMinors, rules, kFlag, indName, psRec, hnodup, psNames, hpsLen,
    hrulesLen, hrw, hsafe, hparams, hpsn, hkind, h1, h2, h3, h4, hk, ?_, ⟨R_ty, uR, hR.forget index, hReq, hRdf⟩,
    fun c => ?_⟩
  · revert hind
    cases idx with
    | inl s => exact fun h => h.1
    | inr a => exact id
  obtain ⟨hnf, hcount, htgt, hctor, hpres, -, rhsExpr, hR0, hAll, hdf⟩ := hrules c
  refine ⟨hnf, hcount, htgt, ?_, ?_, rhsExpr, hR0.forget index, hAll, hdf⟩
  · revert hctor
    cases idx with
    | inl s => exact fun ⟨hc, h, _⟩ => ⟨hc, h⟩
    | inr a => exact id
  refine PresentedRuleRhs.erase (fun n hd ⟨nm, h, _⟩ => ⟨nm, h⟩) (fun t n ⟨k, row, hk, hnk⟩ => ?_) hpres
  obtain ⟨recDecl', hrt⟩ := hrow t
  rw [hrt] at hk
  cases hk
  exact hnk

/-- The positional correspondence at read sites: each recursor signature and rule right-hand side is read
at its own table `Bsite`. -/
structure PositionalIndCorrespAt {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (Bsite : RecSite → BindingTable H (E₀.snoc (.inductive I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (installed : List (H × RowView H)) (after : Cells H) : Prop where
  wf : InductiveBlockWF E₀ I
  nsortsEq : ι.nsorts = types.length
  nparamsEq : ι.nparams = params
  roleCountEq :
    installed.length = ι.nsorts + ctorCount types + ι.nsorts + ι.nnested
  kIndDenotes :
    ∃ (kI : KInductive)
      (hctSz : kI.ctors.size = types.length)
      (hidxSz : kI.indices.size = types.length),
      KInductive.Denotes (E₀.snoc (.inductive I)) .here kI
        ((E₀.snoc (.inductive I)).get .here).block ∧
      kI.nlevels = ι.nlevels ∧
      kI.params.size = params ∧
      kI.auxSorts.size = ι.nnested ∧
      (∀ (s : Fin ι.nsorts),
        let ind := types[s.val]'(by omega)
        (kI.indices[s.val]'(by omega)).size = ind.indices ∧
        (kI.ctors[s.val]'(by omega)).size = ind.constructors.length)
  recursorRulesTyped :
    ∀ (idx : ι.SortIdx),
      let rowPos := match idx with
        | .inl s => recrOrd types s.val
        | .inr a => auxRecrOrd types a.val
      ∃ (recName : H) (recDecl : RowView H)
        (nParams nIndices nMotives nMinors : Nat) (rules : List (RuleView H))
        (kFlag : Bool) (indName : H) (psRec : List H) (hnodup : psRec.Nodup)
        (onlyProp : Bool)
        (hpsLen : psRec.length = (if onlyProp then ι.nlevels else ι.nlevels + 1))
        (hrulesLen : rules.length = ι.allNctors idx),
        installed[rowPos]? = some (recName, recDecl) ∧
        recDecl.Safe ∧
        recDecl.params = psRec ∧
        recDecl.kind = .recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
        nParams = ι.nparams ∧
        nIndices = ι.allNindices idx ∧
        nMotives = ι.nsorts + ι.nnested ∧
        nMinors = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        (∃ R_ty uR,
          TypedRead index (E₀.snoc (.inductive I)) .all (Bsite (.sig (sortMember ι idx))) after.node
            after.level psRec hnodup .nil (fun _ => none)
            recDecl.ty R_ty (.sort uR)) ∧
        let ls : Fin ι.nlevels → Level psRec.length := fun j =>
          if hop : onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        let l : Level psRec.length :=
          if hop : onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩
        ∀ (c : Fin (ι.allNctors idx)),
          let rule := rules[c.val]'(by omega)
          let redexPi := publicRuleRedexPiType (E₀.snoc (.inductive I)) .here ls l decor idx c
          rule.nfields = ι.allCtorArity idx c ∧
          ∃ rhsExpr,
            TypedRead index (E₀.snoc (.inductive I)) .all (Bsite (.rhsAll (sortMember ι idx) c.val)) after.node
              after.level psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr redexPi

/-- The positional correspondence at one table is the signed positional correspondence. -/
theorem PositionalIndCorrespAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {B₁ : BindingTable H (E₀.snoc (.inductive I)) pre₁}
    {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here} {params : Nat} {types : List (SubmittedFormer H)}
    {before : Cells H} {installed : List (H × RowView H)} {after : Cells H}
    (hp : PositionalIndCorrespAt index E₀ I (fun _ => B₁) decor params types before installed after) :
    PositionalIndCorresp index E₀ I B₁ decor params types before installed after :=
  ⟨hp.wf, hp.nsortsEq, hp.nparamsEq, hp.roleCountEq, hp.kIndDenotes, hp.recursorRulesTyped⟩

end Leap.SessionTheory
