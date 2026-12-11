module

public import SessionTheory.World
public import SessionTheory.Discover

/-!
# Inductive block correspondences over views

The signed inductive correspondences (`FamilyStageTable`, nested discovery `AuxDiscoverySpec`,
`SubmittedIndCorresp`, `OrientedRuleRhs`, `GeneratedRecCorresp`, `PositionalIndCorresp`) with
the block argument replaced by its parameter count and family list, the installation delta by
the installed rows and the cells after the call, and the field `exactRoles` dropped
(`session-interface.md` §2.2).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

/-! ### Raw structure of submitted families -/

/-- The number of constructors of a list of submitted families. -/
def ctorCount (types : List (SubmittedFormer H)) : Nat :=
  types.foldl (fun acc t => acc + t.constructors.length) 0

/-- Public role ordinal of primary recursor `s`: `m + C + s`. -/
def recrOrd (types : List (SubmittedFormer H)) (s : Nat) : Nat :=
  types.length + ctorCount types + s

/-- Public role ordinal of auxiliary recursor `a`: `m + C + m + a`. -/
def auxRecrOrd (types : List (SubmittedFormer H)) (a : Nat) : Nat :=
  types.length + ctorCount types + types.length + a

/-- Two name slots in possibly distinct cells denote the same name. -/
def NameHandleEq (keys₁ keys₂ : Nat → Option (KeyView H)) (n₁ n₂ : H) : Prop :=
  ∃ nm : Lean.Name, NameDenotes index keys₁ n₁ nm ∧ NameDenotes index keys₂ n₂ nm

/-- Raw ordered universe-tree comparison across cells, comparing parameter names. -/
inductive UnivTreeEq (a₁ a₂ : Cells H) : H → H → Prop where
  | zero {l₁ l₂} :
      a₁.level (index l₁) = some .zero → a₂.level (index l₂) = some .zero →
      UnivTreeEq a₁ a₂ l₁ l₂
  | param {l₁ l₂ p₁ p₂} :
      a₁.level (index l₁) = some (.param p₁) → a₂.level (index l₂) = some (.param p₂) →
      NameHandleEq index a₁.key a₂.key p₁ p₂ →
      UnivTreeEq a₁ a₂ l₁ l₂
  | succ {l₁ l₂ x₁ x₂} :
      a₁.level (index l₁) = some (.succ x₁) → a₂.level (index l₂) = some (.succ x₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | max {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.level (index l₁) = some (.max x₁ y₁) → a₂.level (index l₂) = some (.max x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | imax {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.level (index l₁) = some (.imax x₁ y₁) → a₂.level (index l₂) = some (.imax x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂

/-- Raw structural expression-tree comparison across cells. -/
inductive ExprTreeEq (a₁ a₂ : Cells H) : H → H → Prop where
  | bound {e₁ e₂ idx} :
      a₁.node (index e₁) = some (.bound idx) → a₂.node (index e₂) = some (.bound idx) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | free {e₁ e₂ fv} :
      a₁.node (index e₁) = some (.free fv) → a₂.node (index e₂) = some (.free fv) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | sort {e₁ e₂ l₁ l₂} :
      a₁.node (index e₁) = some (.sort l₁) → a₂.node (index e₂) = some (.sort l₂) →
      UnivTreeEq index a₁ a₂ l₁ l₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | const {e₁ e₂ c₁ c₂ us₁ us₂} :
      a₁.node (index e₁) = some (.const c₁ us₁) → a₂.node (index e₂) = some (.const c₂ us₂) →
      NameHandleEq index a₁.key a₂.key c₁ c₂ →
      List.Forall₂ (UnivTreeEq index a₁ a₂) us₁ us₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | app {e₁ e₂ f₁ a₁' f₂ a₂'} :
      a₁.node (index e₁) = some (.app f₁ a₁') → a₂.node (index e₂) = some (.app f₂ a₂') →
      ExprTreeEq a₁ a₂ f₁ f₂ → ExprTreeEq a₁ a₂ a₁' a₂' → ExprTreeEq a₁ a₂ e₁ e₂
  | lam {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.node (index e₁) = some (.lam t₁ b₁) → a₂.node (index e₂) = some (.lam t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | pi {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.node (index e₁) = some (.pi t₁ b₁) → a₂.node (index e₂) = some (.pi t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | letE {e₁ e₂ t₁ v₁ b₁ t₂ v₂ b₂} :
      a₁.node (index e₁) = some (.letE t₁ v₁ b₁) → a₂.node (index e₂) = some (.letE t₂ v₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ v₁ v₂ → ExprTreeEq a₁ a₂ b₁ b₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | proj {e₁ e₂ o₁ o₂ idx s₁ s₂} :
      a₁.node (index e₁) = some (.proj o₁ idx s₁) → a₂.node (index e₂) = some (.proj o₂ idx s₂) →
      NameHandleEq index a₁.key a₂.key o₁ o₂ → ExprTreeEq a₁ a₂ s₁ s₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | natLit {e₁ e₂ k} :
      a₁.node (index e₁) = some (.natLit k) → a₂.node (index e₂) = some (.natLit k) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | strLit {e₁ e₂ s} :
      a₁.node (index e₁) = some (.strLit s) → a₂.node (index e₂) = some (.strLit s) →
      ExprTreeEq a₁ a₂ e₁ e₂

/-! ### Family stage -/

/-- The stage-`F` binding table `B_F`: `B₀` extended only by the submitted primary families at
their role ordinals `0 .. m-1`. -/
def FamilyStageTable {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (types : List (SubmittedFormer H))
    (hns : ι.nsorts = types.length)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (epoch eventIdx : Nat) (before : Cells H)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))) :
    Prop :=
  let famOcc (s : Fin ι.nsorts) : Placement := ⟨epoch, eventIdx, s.val⟩
  let stepPre : E₀.as ⟶ (E₀.snoc (.inductive I)).as := Env.Prefix.step .refl
  B_F.indDecor .here = some decor ∧
  (∀ {ι'} (η' : Head ζ₀ (.inductive ι')),
    B_F.indDecor (.there η') = (B₀.indDecor η').map (IndBlockDecor.map stepPre)) ∧
  (∀ o rc, B_F.coord o = some rc ↔
    (∃ s : Fin ι.nsorts, o = famOcc s ∧ rc = .ind .here s) ∨
    (∃ rc₀, B₀.coord o = some rc₀ ∧ rc = rc₀.map stepPre.sigs)) ∧
  (∀ slot occ, B_F.resolve slot = some occ ↔
    (∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameHandleEq index before.key before.key slot ind.sig.name ∧ occ = famOcc s) ∨
    (¬ (∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameHandleEq index before.key before.key slot ind.sig.name) ∧
      B₀.resolve slot = some occ)) ∧
  (∀ k occ, B_F.support k = some occ ↔
    k ∈ fixedSpellings ∧
    ((∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameDenotes index before.key ind.sig.name k ∧ occ = famOcc s) ∨
     (¬ (∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameDenotes index before.key ind.sig.name k) ∧
      B₀.support k = some occ)))

/-! ### Nested discovery -/

/-- Nested discovery of a submitted block on the run `w` at the session's heads: a head resolves by
its structural name in the cut, a private family is its allocation ordinal, every tree is decoded by
structural names at its cells, a primary family head has its role placement at the record, and each
older constructor key resolves by its name at its row. -/
def AuxDiscoverySpec {ζ₀ : Sigs} (h : Cut H) (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (epoch eventIdx : Nat) (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (ps : List H) (hnl : ι.nlevels = ps.length) (w : DiscoveryAt SessionHead Placement) : Prop :=
  AuxDiscoveryAt index E₀ B₀ I B_F (fun i => ⟨epoch, eventIdx, i⟩) params types before ps hnl w
    (sessionHdAt index h) (sessionHead index before) (fun _ _ => sessionHead index before) SessionHead.priv
    sessionLitSupport (rowsAt index h) (sessionRowKey index h) (fun r => sessionHead index r.cells)

/-- Maximal raw application spine, bounded by `fuel`. -/
def rawAppSpine (nodes : Nat → Option (NodeView H)) : Nat → H → H × List H
  | 0, e => (e, [])
  | fuel + 1, e =>
    match nodes (index e) with
    | some (.app f a) =>
      let (hd, args) := rawAppSpine nodes fuel f
      (hd, args ++ [a])
    | _ => (e, [])

/-- Peel exactly `k` raw λ binders, returning their domains and the body. -/
def peelRawLamsWithDoms (nodes : Nat → Option (NodeView H)) : Nat → H → Option (List H × H)
  | 0, e => some ([], e)
  | k + 1, e =>
    match nodes (index e) with
    | some (.lam d b) =>
      (peelRawLamsWithDoms nodes k b).map fun (ds, body) => (d :: ds, body)
    | _ => none

/-! ### The submitted, generated and positional correspondences -/

/-- Submitted inductive block correspondence. -/
structure SubmittedIndCorresp {ζ₀ : Sigs} (h : Cut H) (E₀ : Env ζ₀)
    {pre₀ : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (epoch eventIdx : Nat)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H) (w : DiscoveryAt SessionHead Placement) : Prop where
  nsortsEq : ι.nsorts = types.length
  nparamsEq : ι.nparams = params
  levelsExist : ∃ (ps : List H) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length)
      (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))),
    FamilyStageTable index B₀ I types nsortsEq decor epoch eventIdx before B_F ∧
    AuxDiscoverySpec index h E₀ B₀ I B_F epoch eventIdx params types before ps hnl w ∧
    ∀ (s : Fin ι.nsorts),
      let ind := types[s.val]'(by omega)
      ind.sig.params = ps ∧
      ι.nindices s = ind.indices ∧
      ∃ (hnc : ι.nctors s = ind.constructors.length),
        (∃ (A : Expr ζ₀ ps.length 0) (u : Level ps.length),
          TypedRead index E₀ .all B₀ before.node before.level ps hnodup .nil (fun _ => none)
            ind.sig.ty A (.sort u) ∧
          E₀[.nil] ⊢ (hnl.symm ▸ A) ≡ (I.argTele s).pi (.sort I.level) typ) ∧
        ∀ (c : Fin (ι.nctors s)),
          let ctor := ind.constructors[c.val]'(by omega)
          ctor.sig.params = ps ∧
          ι.allCtorArity (.inl s) c = ctor.fields ∧
          ∃ (C_ty : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels 0) (uC : Level ι.nlevels),
            TypedRead index (E₀.snoc (.inductive I)) stageFRules B_F before.node before.level
              ps hnodup .nil (fun _ => none) ctor.sig.ty
              (hnl ▸ C_ty) (.sort (hnl ▸ uC)) ∧
            TypeEqR (E₀.snoc (.inductive I)) stageFRules .nil C_ty
              (ctorHeadSpec (E₀.snoc (.inductive I)) .here s c Level.param
                (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type
  fieldExchanges : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)),
    TypedFieldExchange E₀ I decor s c

/-- Inspect an oriented rule and check the actual IH domains, index slices and
recursor operands selected by that inspection. -/
def OrientedRuleRhsWith {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (c₁ : Cells H)
    (psRec : List H)
    (idx : ι.SortIdx) (c : Fin (ι.allNctors idx))
    (domains indices : Fin (ι.allCtorNIhs idx c) → List H → Prop)
    (recHead : ι.SortIdx → H → Prop)
    (rhs : H) : Prop :=
  let nMotives := ι.nsorts + ι.nnested
  let nMinors := Fin.sum ι.nctors + Fin.sum ι.auxNctors
  let arity := ι.allCtorArity idx c
  let nIhs := ι.allCtorNIhs idx c
  let nBinders := ι.nparams + nMotives + nMinors + arity
  let mi := globalMinorIdx idx c
  let minorDeBruijn := arity + (nMinors - 1 - mi)
  ∃ outerDoms body,
    peelRawLamsWithDoms index c₁.node nBinders rhs = some (outerDoms, body) ∧
    let (hd, args) := rawAppSpine index c₁.node c₁.nodeCount body
    (∃ idxVal, c₁.node (index hd) = some (.bound idxVal) ∧ idxVal = minorDeBruijn) ∧
    args.length = arity + nIhs ∧
    (∀ k : Fin arity,
      ∃ aVal idxVal,
        args[k.val]? = some aVal ∧
        c₁.node (index aVal) = some (.bound idxVal) ∧
        idxVal = arity - 1 - k.val) ∧
    (∀ q : Fin nIhs,
      let coreIdx := publicIhCoreIdx decor idx c q
      let ihArity := ι.allCtorIhArity idx c coreIdx
      let target := ι.allCtorIhTarget idx c coreIdx
      let pubFieldIdx := ((decor.ctorPerm idx c).toLean (ι.allCtorIhFieldPos idx c coreIdx)).val
      ∃ ihNode ihDoms ihBody,
        args[arity + q.val]? = some ihNode ∧
        peelRawLamsWithDoms index c₁.node ihArity ihNode = some (ihDoms, ihBody) ∧
        domains q ihDoms ∧
        let (rHd, rArgs) := rawAppSpine index c₁.node c₁.nodeCount ihBody
        (∃ rName us,
          c₁.node (index rHd) = some (.const rName us) ∧
          recHead target rName ∧
          us.length = psRec.length ∧
          (∀ j : Fin psRec.length,
            ∃ lHandle pName,
              us[j.val]? = some lHandle ∧
              c₁.level (index lHandle) = some (.param pName) ∧
              NameHandleEq index c₁.key c₁.key pName psRec[j])) ∧
        rArgs.length = ι.nparams + nMotives + nMinors + ι.allNindices target + 1 ∧
        (∀ b : Fin (ι.nparams + nMotives + nMinors),
          ∃ argNode idxVal,
            rArgs[b.val]? = some argNode ∧
            c₁.node (index argNode) = some (.bound idxVal) ∧
            idxVal = ihArity + arity + (ι.nparams + nMotives + nMinors - 1 - b.val)) ∧
        indices q ((rArgs.drop (ι.nparams + nMotives + nMinors)).take (ι.allNindices target)) ∧
        (∃ majNode,
          rArgs[ι.nparams + nMotives + nMinors + ι.allNindices target]? = some majNode ∧
          let (mHd, mArgs) := rawAppSpine index c₁.node c₁.nodeCount majNode
          (∃ idxVal, c₁.node (index mHd) = some (.bound idxVal) ∧
            idxVal = ihArity + (arity - 1 - pubFieldIdx)) ∧
          mArgs.length = ihArity ∧
          ∀ x : Fin ihArity,
            ∃ xNode idxVal,
              mArgs[x.val]? = some xNode ∧
              c₁.node (index xNode) = some (.bound idxVal) ∧
              idxVal = ihArity - 1 - x.val))

/-- Pre-conversion oriented recursor rule right-hand side with the structural
comparisons to its recorded IH witnesses. -/
def OrientedRuleRhs {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here) (c₁ : Cells H)
    (recNameFor : ι.SortIdx → H) (psRec : List H) (idx : ι.SortIdx) (c : Fin (ι.allNctors idx))
    (ihSpecs : Fin (ι.allCtorNIhs idx c) → List H × List H) (rhs : H) : Prop :=
  OrientedRuleRhsWith index decor c₁ psRec idx c
    (fun q ds => List.Forall₂ (ExprTreeEq index c₁ c₁) ds (ihSpecs q).1)
    (fun q args => List.Forall₂ (ExprTreeEq index c₁ c₁) args (ihSpecs q).2)
    (fun target name => NameHandleEq index c₁.key c₁.key name (recNameFor target)) rhs

/-- The rule clause over a source presentation: the binder domains and the index slice of the recursor
spine that the inspection selects at each induction hypothesis decode through `head` at the rule cells
and agree with the presentation over the rule's ordered universe parameters `psNames`, and the
inspected recursor head satisfies `recHead` at its target. -/
def PresentedRuleRhs {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here) (c₁ : Cells H)
    {Hd : Type} (head : H → Hd → Prop) (pres : SourcePresentation Hd) (psNames : List Lean.Name)
    (recHead : ι.SortIdx → H → Prop) (psRec : List H) (idx : ι.SortIdx) (c : Fin (ι.allNctors idx))
    (rhs : H) : Prop :=
  OrientedRuleRhsWith index decor c₁ psRec idx c
    (fun q ds => TreesAtLevelsEq psNames (decodeTrees index head c₁ ds)
      (pres.domains (sortMember ι idx) c.val q.val))
    (fun q args => TreesAtLevelsEq psNames (decodeTrees index head c₁ args)
      (pres.indices (sortMember ι idx) c.val q.val))
    recHead rhs

/-- Generated package correspondence: role counts, recursor rows, their signatures and rules. The IH
domain and index trees of each rule decode through `head` and agree with the block's source
presentation `pres` over the rule's ordered universe parameters. -/
structure GeneratedRecCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable H (E₀.snoc (.inductive I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (installed : List (H × RowView H)) (after : Cells H)
    {Hd : Type} (head : H → Hd → Prop) (pres : SourcePresentation Hd) : Prop where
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
             NameHandleEq index before.key after.key ind.sig.name indName
           | .inr a =>
             ∃ auxOcc,
               B₁.resolve indName = some auxOcc ∧
               B₁.coord auxOcc = some (.ind (I.auxSorts a).head.there (I.auxSorts a).sort)) ∧
          let ls : Fin ι.nlevels → Level psRec.length := fun j =>
            if hop : decor.onlyProp then
              .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
            else
              .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          let l : Level psRec.length :=
            if hop : decor.onlyProp then .zero
            else .param ⟨0, by simp [hop] at hpsLen; omega⟩
          (∃ (R_ty : Expr (ζ₀.snoc (.inductive ι)) psRec.length 0) (uR : Level psRec.length),
            TypedRead index (E₀.snoc (.inductive I)) stageCRules B₁ after.node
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
                   (ind.constructors[c.val]'hc).sig.name rule.ctor
             | .inr a, c =>
               ∃ ctorOcc,
                 B₁.resolve rule.ctor = some ctorOcc ∧
                 B₁.coord ctorOcc =
                   some (.ctor (I.auxSorts a).head.there (I.auxSorts a).sort
                     (c.cast (I.auxSorts a).nctors_eq.symm))) ∧
            (∃ ihSpecs,
              (∀ q : Fin (ι.allCtorNIhs idx c),
                let coreIdx := publicIhCoreIdx decor idx c q
                (ihSpecs q).1.length = ι.allCtorIhArity idx c coreIdx ∧
                (ihSpecs q).2.length = ι.allNindices (ι.allCtorIhTarget idx c coreIdx) ∧
                TreesAtLevelsEq psNames (decodeTrees index head after (ihSpecs q).1)
                  (pres.domains (sortMember ι idx) c.val q.val) ∧
                TreesAtLevelsEq psNames (decodeTrees index head after (ihSpecs q).2)
                  (pres.indices (sortMember ι idx) c.val q.val)) ∧
              OrientedRuleRhs index decor after recNameFor psRec idx c ihSpecs rule.rhs) ∧
            let redexPi := publicRuleRedexPiType (E₀.snoc (.inductive I)) .here ls l decor idx c
            let redexCtx := publicRuleRedexCtx (E₀.snoc (.inductive I)) .here ls l decor idx c
            let redexRet := publicRuleRedexRet (E₀.snoc (.inductive I)) .here ls decor idx c
            let satRedex := publicRuleSaturatedRedex (E₀.snoc (.inductive I)) .here ls l decor idx c
            ∃ (rhsExpr : Expr (ζ₀.snoc (.inductive ι)) psRec.length 0),
              TypedRead index (E₀.snoc (.inductive I)) stageR0Rules B₁ after.node
                after.level psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              TypedRead index (E₀.snoc (.inductive I)) .all B₁ after.node
                after.level psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              let allVars : Fin (ι.casesEnd + ι.allCtorArity idx c) →
                  Expr (ζ₀.snoc (.inductive ι)) psRec.length (ι.casesEnd + ι.allCtorArity idx c) :=
                fun v => .var v
              (E₀.snoc (.inductive I))[redexCtx] ⊢
                (rhsExpr.wkClosed.apps allVars) ≡ satRedex : redexRet

/-- The weaker positional inductive clause. -/
structure PositionalIndCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable H (E₀.snoc (.inductive I)) pre₁)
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
          TypedRead index (E₀.snoc (.inductive I)) .all B₁ after.node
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
            TypedRead index (E₀.snoc (.inductive I)) .all B₁ after.node
              after.level psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr redexPi

end Leap.SessionTheory
