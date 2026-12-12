module

public import ModuleTheory.StepTransport
public import ModuleTheory.InductiveDenotes
public import ModuleTheory.StagedReading
public import ModuleTheory.RuleWitnesses

/-! # Transport of certified block correspondence -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

set_option autoImplicit false

theorem ctorCount_reloc (ρ : Reloc) (types : List (SubmittedFormer Nat)) :
    ctorCount (types.map (SubmittedFormer.reloc ρ)) = ctorCount types := by
  have count (start : Nat) :
      (types.map (SubmittedFormer.reloc ρ)).foldl (fun k a => k + a.constructors.length) start =
        types.foldl (fun k a => k + a.constructors.length) start := by
    induction types generalizing start with
    | nil => rfl
    | cons hd tail ih =>
      simp only [List.map_cons, List.foldl_cons, SubmittedFormer.reloc, List.length_map]
      exact ih _
  exact count 0

def recursorOrdinal {ι : IndSig} (types : List (SubmittedFormer Nat)) (sort : ι.SortIdx) : Nat :=
  match sort with
  | .inl s => recrOrd types s.val
  | .inr a => auxRecrOrd types a.val

theorem recursorOrdinal_reloc (ρ : Reloc) {ι : IndSig} (types : List (SubmittedFormer Nat))
    (sort : ι.SortIdx) :
    recursorOrdinal (types.map (SubmittedFormer.reloc ρ)) sort = recursorOrdinal types sort := by
  cases sort <;> simp only [recursorOrdinal, recrOrd, auxRecrOrd, List.length_map, ctorCount_reloc]

theorem blockRoles_reloc {ζs ζt : Sigs} {ι : IndSig} (r : HeadRen ζs ζt)
    (η : Head ζs (.inductive ι)) (occ : Nat → Placement) (φ : Placement → Placement)
    (types : List (SubmittedFormer Nat)) (ρ : Reloc) :
    (blockRoles η occ types).map (fun p => (φ p.1, roleCoordMapHead r p.2)) =
      blockRoles (r.apply η) (φ ∘ occ) (types.map (SubmittedFormer.reloc ρ)) := by
  simp only [blockRoles, List.map_append, List.map_map, List.map_flatMap, List.length_map,
    ctorCount_reloc, ← List.map_take, Function.comp_def, roleCoordMapHead]

private theorem aritySort {ζ : Sigs} {u v n : Nat} (h : u = v) (l : Level u) :
    arityExpr h (.sort l : Expr ζ u n) = .sort (arityLevel h l) := by
  cases h
  rfl

private theorem arityParam {u v i : Nat} (h : u = v) (hi : i < u) :
    arityLevel h (.param ⟨i, hi⟩) = .param ⟨i, h ▸ hi⟩ := by
  cases h
  rfl

private theorem arityZero {u v : Nat} (h : u = v) :
    arityLevel h (.zero : Level u) = .zero := by
  cases h
  rfl

private theorem ruleTypeArity {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {u v : Nat} (h : u = v)
    (ls : Fin ι.nlevels → Level u) (l : Level u) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    arityExpr h (publicRuleRedexPiType E η ls l d s c) =
      publicRuleRedexPiType E η (fun i => arityLevel h (ls i)) (arityLevel h l) d s c := by
  cases h
  rfl

/-- The positional correspondence uses the actual recursor rows and their
signature and rule tables. The auxiliary catalogue is carried by the
renumbered structural denotation of the block. -/
theorem positionalCorresp_placed {ζs ζt : Sigs} {Es : Env ζs} {Et : Env ζt}
    {r : HeadRen ζs ζt} (env : EnvMap Es Et r) (wf : EnvWF Et)
    {ι : IndSig} {I : Inductive ζs ι}
    {preS : punitEnv.as ⟶ (Es.snoc (.inductive I)).as}
    {preT : punitEnv.as ⟶ (Et.snoc (.inductive (inductiveMapHead r I))).as}
    {BS : RecSite → BindingTable Nat (Es.snoc (.inductive I)) preS}
    {BT : RecSite → BindingTable Nat (Et.snoc (.inductive (inductiveMapHead r I))) preT}
    {decor : IndBlockDecor (Es.snoc (.inductive I)) .here}
    {ρ : Reloc} {params : Nat} {types : List (SubmittedFormer Nat)}
    {beforeS beforeT afterS afterT : Cells Nat} {rowsS rowsT : List (Nat × RowView Nat)}
    (rowCount : rowsT.length = rowsS.length)
    (placed : ∀ (i key : Nat) row, rowsS[i]? = some (key, row) →
      ∃ (targetKey : Nat) (target : RowView Nat),
        rowsT[i]? = some (targetKey, target) ∧ RowPlaced afterS afterT ρ row target ∧
        (row.params.map ρ.name).Nodup)
    (signature : ∀ (s : ι.SortIdx) key row, rowsS[recursorOrdinal types s]? = some (key, row) →
      TreeBindingsPlaced afterS ρ row.ty (BS (.sig (sortMember ι s))) (BT (.sig (sortMember ι s)))
        (r.liftSelf (.inductive ι)))
    (ruleBindings : ∀ (s : ι.SortIdx) key row np ni nm nn rules flag owner,
      rowsS[recursorOrdinal types s]? = some (key, row) →
      row.kind = .recursor np ni nm nn rules flag owner →
      ∀ (c : Nat) rule, rules[c]? = some rule →
        TreeBindingsPlaced afterS ρ rule.rhs (BS (.rhsAll (sortMember ι s) c)) (BT (.rhsAll (sortMember ι s) c))
          (r.liftSelf (.inductive ι)))
    (src : PositionalIndCorrespAt id Es I BS decor params types beforeS rowsS afterS) :
    PositionalIndCorrespAt id Et (inductiveMapHead r I) BT
      (indBlockDecorMapHead (r.liftSelf (.inductive ι)) decor)
      params (types.map (SubmittedFormer.reloc ρ)) beforeT rowsT afterT := by
  let J := inductiveMapHead r I
  let extended := r.liftSelf (.inductive ι)
  have mapped : EnvMap (Es.snoc (.inductive I)) (Et.snoc (.inductive J)) extended :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive J) env rfl
  have targetWF := inductiveBlockWF_mapHead env src.wf
  have targetEnvWF : EnvWF (Et.snoc (.inductive J)) := .snoc wf (.inductive targetWF)
  refine ⟨targetWF, by simpa only [List.length_map] using src.nsortsEq, src.nparamsEq,
    by simpa only [rowCount, ctorCount_reloc] using src.roleCountEq, ?_, ?_⟩
  · obtain ⟨k, ctorSize, indexSize, denotes, levels, paramCount, auxCount, sorts⟩ := src.kIndDenotes
    have moved := kInductive_renumbered mapped denotes
    rw [← mapped.get_block] at moved
    refine ⟨k.renumber extended.pos, by simpa only [KInductive.renumber, Array.size_map, List.length_map] using ctorSize,
      by simpa only [KInductive.renumber, Array.size_map, List.length_map] using indexSize,
      moved, levels, by simpa only [KInductive.renumber, Array.size_map] using paramCount,
      by simpa only [KInductive.renumber, Array.size_map] using auxCount, ?_⟩
    intro s
    simpa only [KInductive.renumber, Array.getElem_map, Array.size_map, List.getElem_map,
      SubmittedFormer.reloc, List.length_map] using sorts s
  · intro s
    obtain ⟨name, row, np, ni, nm, nn, rules, flag, owner, ps, nd, onlyProp, len, ruleLen, found,
      safe, rowParams, kind, nParams, nIndices, nMotives, nMinors, sigRead, rhsRead⟩ := src.recursorRulesTyped s
    have foundAt : rowsS[recursorOrdinal types s]? = some (name, row) := found
    obtain ⟨targetName, target, targetAt, rowPlaced, targetNd⟩ := placed _ _ _ foundAt
    rw [rowParams] at targetNd
    let ps' := ps.map ρ.name
    let hlen : ps.length = ps'.length := (List.length_map _).symm
    have len' : ps'.length = (if onlyProp then ι.nlevels else ι.nlevels + 1) := hlen.symm.trans len
    have found' : rowsT[recursorOrdinal (types.map (SubmittedFormer.reloc ρ)) s]? = some (targetName, target) :=
      recursorOrdinal_reloc ρ types s ▸ targetAt
    have safe' : target.Safe := by
      simpa only [RowView.Safe, rowPlaced.unsafeFlag, rowPlaced.partialFlag] using safe
    have kind' : target.kind = .recursor np ni nm nn (rules.map (RuleView.reloc ρ)) flag (ρ.decl owner) := by
      rw [rowPlaced.kind, kind]
      rfl
    refine ⟨targetName, target, np, ni, nm, nn, rules.map (RuleView.reloc ρ), flag, ρ.decl owner, ps',
      targetNd, onlyProp, len', by simpa only [List.length_map] using ruleLen,
      found', safe', rowPlaced.params.trans (congrArg (List.map ρ.name) rowParams),
      kind', nParams, nIndices, nMotives, nMinors, ?_, ?_⟩
    · obtain ⟨type, level, read⟩ := sigRead
      have tree := rowPlaced.trees row.ty (by simp [RowView.termRoots])
      have typed := typedRead_placed mapped targetEnvWF (Ξ := .nil) tree (signature s name row foundAt)
        targetNd (by constructor) read
      refine ⟨arityExpr hlen (type.mapHead extended), arityLevel hlen level, ?_⟩
      simpa only [localTeleMapHead, arityTele_nil, Expr.mapHead, aritySort, rowPlaced.ty] using typed
    · dsimp only at rhsRead ⊢
      intro c
      let rule := rules[c.val]'(by omega)
      have ruleAt : rules[c.val]? = some rule := List.getElem?_eq_getElem _
      have root : rule.rhs ∈ RowView.termRoots row := by
        simp only [RowView.termRoots, kind, List.mem_cons, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨rule, List.getElem_mem _, rfl⟩)
      obtain ⟨fields, rhs, read⟩ := rhsRead c
      refine ⟨by simpa only [List.getElem_map, RuleView.reloc] using fields,
        arityExpr hlen (rhs.mapHead extended), ?_⟩
      have typed := typedRead_placed mapped targetEnvWF (Ξ := .nil) (rowPlaced.trees rule.rhs root)
        (ruleBindings s name row _ _ _ _ _ _ _ foundAt kind c.val rule ruleAt) targetNd (by constructor) read
      simp only [localTeleMapHead, arityTele_nil, publicRuleRedexPiType_mapHead mapped, ruleTypeArity,
        List.getElem_map, RuleView.reloc] at typed ⊢
      dsimp only [extended, J, HeadRen.liftSelf] at typed ⊢
      by_cases h : onlyProp = true <;>
        simp only [h, Bool.false_eq_true, dite_true, dite_false, arityZero, arityParam, rule, ps'] at typed ⊢
      all_goals exact typed

private theorem nameReads_map {a b : Cells Nat} {f : Nat → Nat}
    (moved : ∀ {n nm}, NameDenotes id a.key n nm → NameDenotes id b.key (f n) nm)
    {ps : List Nat} {ns : List Lean.Name} (reads : List.Forall₂ (NameDenotes id a.key) ps ns) :
    List.Forall₂ (NameDenotes id b.key) (ps.map f) ns := by
  induction reads with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (moved hd) ih

/-- The placed generated package uses the same recursor and constructor
ordinals, with each operand read in its own mapped table. -/
theorem generatedCorresp_placed {ζs ζt : Sigs} {Es : Env ζs} {Et : Env ζt}
    {r : HeadRen ζs ζt} (env : EnvMap Es Et r) (wf : EnvWF Et)
    {ι : IndSig} {I : Inductive ζs ι} (blockWF : InductiveBlockWF Es I)
    {baseS : punitEnv.as ⟶ Es.as} {baseT : punitEnv.as ⟶ Et.as}
    (seed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map baseS.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map baseT.sigs)
    {preS : punitEnv.as ⟶ (Es.snoc (.inductive I)).as}
    {preT : punitEnv.as ⟶ (Et.snoc (.inductive (inductiveMapHead r I))).as}
    {BS : RecSite → BindingTable Nat (Es.snoc (.inductive I)) preS}
    {BT : RecSite → BindingTable Nat (Et.snoc (.inductive (inductiveMapHead r I))) preT}
    {decor : IndBlockDecor (Es.snoc (.inductive I)) .here}
    {φ : Placement → Placement} {ρ : Reloc} {params : Nat} {types : List (SubmittedFormer Nat)}
    {beforeS beforeT afterS afterT : Cells Nat} {rowsS rowsT : List (Nat × RowView Nat)}
    {headS headT : Nat → Nat → Nat → ResolvedHead → Prop}
    {recS recT : Nat → Nat → Nat → Nat → Prop} {pres : SourcePresentation ResolvedHead}
    (rowCount : rowsT.length = rowsS.length)
    (placed : ∀ (i key : Nat) row, rowsS[i]? = some (key, row) →
      ∃ target, rowsT[i]? = some (ρ.decl key, target) ∧ RowPlaced afterS afterT ρ row target ∧
        (row.params.map ρ.name).Nodup)
    (beforeName : ∀ {n nm}, NameDenotes id beforeS.key n nm → NameDenotes id beforeT.key (ρ.decl n) nm)
    (afterName : ∀ {n nm}, NameDenotes id afterS.key n nm → NameDenotes id afterT.key (ρ.decl n) nm)
    (levelName : ∀ {n nm}, NameDenotes id afterS.key n nm → NameDenotes id afterT.key (ρ.name n) nm)
    (ownerBinding : ∀ (s : ι.SortIdx) key row np ni nm nn rules flag owner o rc,
      rowsS[recursorOrdinal types s]? = some (key, row) →
      row.kind = .recursor np ni nm nn rules flag owner →
      (BS (.owner (sortMember ι s))).resolve owner = some o →
      (BS (.owner (sortMember ι s))).coord o = some rc →
      (BT (.owner (sortMember ι s))).resolve (ρ.decl owner) = some (φ o) ∧
        (BT (.owner (sortMember ι s))).coord (φ o) = some (roleCoordMapHead (r.liftSelf (.inductive ι)) rc))
    (ctorBinding : ∀ (s : ι.SortIdx) key row np ni nm nn rules flag owner,
      rowsS[recursorOrdinal types s]? = some (key, row) →
      row.kind = .recursor np ni nm nn rules flag owner →
      ∀ (c : Nat) rule o rc, rules[c]? = some rule →
      (BS (.ctor (sortMember ι s) c)).resolve rule.ctor = some o →
      (BS (.ctor (sortMember ι s) c)).coord o = some rc →
      (BT (.ctor (sortMember ι s) c)).resolve (ρ.decl rule.ctor) = some (φ o) ∧
        (BT (.ctor (sortMember ι s) c)).coord (φ o) = some (roleCoordMapHead (r.liftSelf (.inductive ι)) rc))
    (signature : ∀ (s : ι.SortIdx) key row, rowsS[recursorOrdinal types s]? = some (key, row) →
      TreeBindingsPlaced afterS ρ row.ty (BS (.sig (sortMember ι s))) (BT (.sig (sortMember ι s)))
        (r.liftSelf (.inductive ι)))
    (ruleBindings : ∀ (s : ι.SortIdx) key row np ni nm nn rules flag owner,
      rowsS[recursorOrdinal types s]? = some (key, row) →
      row.kind = .recursor np ni nm nn rules flag owner →
      ∀ (c : Nat) rule, rules[c]? = some rule →
        TreeBindingsPlaced afterS ρ rule.rhs (BS (.rhsStage (sortMember ι s) c)) (BT (.rhsStage (sortMember ι s) c))
          (r.liftSelf (.inductive ι)) ∧
        TreeBindingsPlaced afterS ρ rule.rhs (BS (.rhsAll (sortMember ι s) c)) (BT (.rhsAll (sortMember ι s) c))
          (r.liftSelf (.inductive ι)))
    (ruleShape : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)) key row np ni nm nn rules flag owner
      (rule : RuleView Nat) ps names,
      rowsS[recursorOrdinal types s]? = some (key, row) →
      row.kind = .recursor np ni nm nn rules flag owner →
      rules[c.val]? = some rule → row.params = ps →
      TreePlaced afterS afterT ρ rule.rhs →
      PresentedRuleRhs id decor afterS (headS (sortMember ι s) c.val) pres names
        (fun t n => recS (sortMember ι s) c.val n (sortMember ι t)) ps s c rule.rhs →
      PresentedRuleRhs id (E₀ := Et) (I := inductiveMapHead r I)
        (indBlockDecorMapHead (r.liftSelf (.inductive ι)) decor)
        afterT (headT (sortMember ι s) c.val) (pres.mapHead (ResolvedHead.map φ)) names
        (fun t n => recT (sortMember ι s) c.val n (sortMember ι t)) (ps.map ρ.name) s c (ρ.node rule.rhs))
    (eraseHead : ∀ s c n hd, headT s c n hd → ∃ nm, NameDenotes id afterT.key n nm)
    (eraseRec : ∀ m c n (t : ι.SortIdx) key row, recT m c n (sortMember ι t) →
      rowsT[recursorOrdinal (types.map (SubmittedFormer.reloc ρ)) t]? = some (key, row) →
      NameHandleEq id afterT.key afterT.key n key)
    (src : GeneratedRecCorrespAt id Es baseS I BS decor params types beforeS rowsS afterS headS recS pres) :
    GeneratedRecCorrespAt id Et baseT (inductiveMapHead r I) BT
      (indBlockDecorMapHead (r.liftSelf (.inductive ι)) decor)
      params (types.map (SubmittedFormer.reloc ρ)) beforeT rowsT afterT headT recT
      (pres.mapHead (ResolvedHead.map φ)) := by
  let extended := r.liftSelf (.inductive ι)
  let target := Et.snoc (.inductive (inductiveMapHead r I))
  let d : IndBlockDecor target .here := indBlockDecorMapHead extended decor
  refine ⟨by simpa only [rowCount, ctorCount_reloc] using src.roleCountEq,
    by simpa only [List.length_map] using src.nsortsEq, ?_⟩
  obtain ⟨recName, primary, auxiliary, recursors⟩ := src.recursorsMatch
  have rowAt (s : ι.SortIdx) : ∃ row,
      rowsT[recursorOrdinal (types.map (SubmittedFormer.reloc ρ)) s]? = some (ρ.decl (recName s), row) := by
    have old : ∃ row, rowsS[recursorOrdinal types s]? = some (recName s, row) := by
      cases s with
      | inl s => exact primary s
      | inr s => exact auxiliary s
    obtain ⟨row, found⟩ := old
    obtain ⟨new, atTarget, _⟩ := placed _ _ _ found
    exact ⟨new, recursorOrdinal_reloc ρ types s ▸ atTarget⟩
  refine ⟨ρ.decl ∘ recName, fun s => rowAt (.inl s), fun a => rowAt (.inr a), ?_⟩
  intro s
  obtain ⟨row, np, ni, nm, nn, rules, flag, owner, ps, nd, names, len, ruleLen, found, safe, rowParams,
    psNames, kind, nParams, nIndices, nMotives, nMinors, kFlag, ownerRead, rest⟩ := recursors s
  have foundAt : rowsS[recursorOrdinal types s]? = some (recName s, row) := found
  obtain ⟨row', atTarget, moved, targetNd⟩ := placed _ _ _ foundAt
  have found' : rowsT[recursorOrdinal (types.map (SubmittedFormer.reloc ρ)) s]? =
      some (ρ.decl (recName s), row') := recursorOrdinal_reloc ρ types s ▸ atTarget
  rw [rowParams] at targetNd
  let ps' := ps.map ρ.name
  let hlen : ps.length = ps'.length := (List.length_map _).symm
  have len' : ps'.length = (if d.onlyProp then ι.nlevels else ι.nlevels + 1) := hlen.symm.trans len
  have psNames' : List.Forall₂ (NameDenotes id afterT.key) ps' names :=
    nameReads_map levelName psNames
  have safe' : row'.Safe := by simpa only [RowView.Safe, moved.unsafeFlag, moved.partialFlag] using safe
  have kind' : row'.kind = .recursor np ni nm nn (rules.map (RuleView.reloc ρ)) flag (ρ.decl owner) := by
    rw [moved.kind, kind]
    rfl
  have propLevel : (∀ ν, I.level.eval ν = 0) ↔ (∀ ν, (inductiveMapHead r I).level.eval ν = 0) := Iff.rfl
  refine ⟨row', np, ni, nm, nn, rules.map (RuleView.reloc ρ), flag, ρ.decl owner, ps', targetNd, names,
    len', by simpa only [List.length_map] using ruleLen,
    found', safe', moved.params.trans (congrArg (List.map ρ.name) rowParams), psNames', kind',
    nParams, nIndices, nMotives, nMinors, ?_, ?_, ?_⟩
  · simpa only [← propLevel] using kFlag
  · cases s with
    | inl s =>
      obtain ⟨⟨nm, n₁, n₂⟩, o, resolve, coord⟩ := ownerRead
      refine ⟨⟨nm, ?_, afterName n₂⟩, φ o, ownerBinding _ _ _ _ _ _ _ _ _ _ _ _ foundAt kind resolve coord⟩
      simpa only [List.getElem_map, SubmittedFormer.reloc, SignatureView.reloc] using beforeName n₁
    | inr a =>
      obtain ⟨o, resolve, coord⟩ := ownerRead
      exact ⟨φ o, ownerBinding _ _ _ _ _ _ _ _ _ _ _ _ foundAt kind resolve coord⟩
  · dsimp only at rest ⊢
    obtain ⟨⟨R, u, typed, stageEq, fullEq⟩, rhss⟩ := rest
    refine ⟨⟨arityExpr hlen (R.mapHead extended), arityLevel hlen u, ?_⟩, ?_⟩
    · have tree := moved.trees row.ty (by simp [RowView.termRoots])
      have h := generatedSignature_placed env seed wf blockWF tree (signature s _ row foundAt) targetNd
        typed stageEq fullEq
      by_cases hProp : decor.onlyProp = true <;>
        simpa only [hProp, Bool.false_eq_true, dite_true, dite_false, arityZero, arityParam, moved.ty,
          indBlockDecorMapHead] using h
    · intro c
      let rule := rules[c.val]'(by omega)
      have ruleAt : rules[c.val]? = some rule := List.getElem?_eq_getElem _
      have root : rule.rhs ∈ RowView.termRoots row := by
        simp only [RowView.termRoots, kind, List.mem_cons, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨rule, List.getElem_mem _, rfl⟩)
      have tree := moved.trees rule.rhs root
      obtain ⟨fields, nIhs, targets, ctorRead, shape, _, rhs, staged, completed, reduces⟩ := rhss c
      have shape' := ruleShape s c _ row _ _ _ _ rules flag owner rule ps names foundAt kind ruleAt rowParams tree shape
      obtain ⟨ihSpecs, lengths, oriented⟩ := shape'.erase (eraseHead _ _)
        (fun t n read => by
          obtain ⟨rowT, foundT⟩ := rowAt t
          exact eraseRec _ _ n t _ _ read foundT)
      refine ⟨by simpa only [List.getElem_map, RuleView.reloc] using fields, nIhs, ?_, ?_, ?_, ?_, ?_⟩
      · exact targets
      · simp only [List.getElem_map, RuleView.reloc]
        cases s with
        | inl s =>
          obtain ⟨hc, ⟨nm, n₁, n₂⟩, o, resolve, coord⟩ := ctorRead
          refine ⟨by simpa only [List.getElem_map, SubmittedFormer.reloc, List.length_map] using hc,
            ⟨nm, ?_, afterName n₂⟩, φ o, ctorBinding _ _ _ _ _ _ _ _ _ _ foundAt kind c.val rule _ _ ruleAt resolve coord⟩
          simpa only [List.getElem_map, SubmittedFormer.reloc, SubmittedCtor.reloc, SignatureView.reloc]
            using beforeName n₁
        | inr a =>
          obtain ⟨o, resolve, coord⟩ := ctorRead
          exact ⟨φ o, ctorBinding _ _ _ _ _ _ _ _ _ _ foundAt kind c.val rule _ _ ruleAt resolve coord⟩
      · simpa only [List.getElem_map, RuleView.reloc] using shape'
      · refine ⟨ihSpecs, fun q => ⟨(lengths q).1, (lengths q).2.1⟩, ?_⟩
        simpa only [List.getElem_map, RuleView.reloc, rule, ps', Function.comp_def] using oriented
      · obtain ⟨bs, ba⟩ := ruleBindings s _ row _ _ _ _ rules flag owner foundAt kind c.val rule ruleAt
        have h := generatedRuleTyping_placed env seed wf blockWF tree bs ba targetNd staged completed reduces
        refine ⟨arityExpr hlen (rhs.mapHead extended), ?_⟩
        by_cases hProp : decor.onlyProp = true <;>
          simpa only [hProp, Bool.false_eq_true, dite_true, dite_false, arityZero, arityParam,
            List.getElem_map, RuleView.reloc, indBlockDecorMapHead] using h

/-- The presented rule is read at the caller's staged capture. The IH
target is selected by its own recursor ordinal in the placed block. -/
theorem modulePresentedRule_placed {C : CaptureData Nat} {s₀ s₁ t₀ t₁ : ModuleCut Nat}
    {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement}
    {occ : Nat → Placement} {types : List (SubmittedFormer Nat)} {params : Nat}
    {beforeS beforeT afterS afterT : Cells Nat} {ρ : Reloc}
    {ι : IndSig} {I : Inductive Ws₀.ζ ι} {J : Inductive Wt₀.ζ ι}
    {ds : IndBlockDecor (Ws₀.E.snoc (.inductive I)) .here}
    {dt : IndBlockDecor (Wt₀.E.snoc (.inductive J)) .here}
    {idx : ι.SortIdx} {c : Fin (ι.allNctors idx)} {rhs : Nat}
    {ps : List Nat} {psNames : List Lean.Name} {pres : SourcePresentation ResolvedHead}
    {sourceRank targetRank : Nat → Nat}
    (perm : dt.ctorPerm = ds.ctorPerm) (placed : TreePlaced afterS afterT ρ rhs)
    (occupied : ∀ {i}, Below afterS.node NodeView.children rhs i → (afterS.node i).isSome)
    (sourceEarlier : ∀ {i fn x}, afterS.node i = some (.app fn x) →
      sourceRank fn < sourceRank i ∧ (afterS.node fn).isSome)
    (targetEarlier : ∀ {i fn x}, afterT.node i = some (.app fn x) → targetRank fn < targetRank i)
    (sourceBound : ∀ {i}, Below afterS.node NodeView.children rhs i → sourceRank i < afterS.nodeCount)
    (targetBound : ∀ {i}, Below afterS.node NodeView.children rhs i → targetRank (ρ.node i) < afterT.nodeCount)
    (param : ∀ {n nm}, NameDenotes id afterS.key n nm → NameDenotes id afterT.key (ρ.name n) nm)
    (refs :
      let site := ModuleBlockSite.ruleStage (sortMember ι idx) c.val
      RefsPlacedAt φ ρ (blockCapture C s₁ (occ 0) site) (blockCapture C t₁ (φ (occ 0)) site)
        (TreeDeclOperand afterS rhs) (TreeSpelling afterS rhs))
    (privateRole :
      let site := ModuleBlockSite.ruleStage (sortMember ι idx) c.val
      ∀ n, TreeDeclOperand afterS rhs n →
        privateFamilyAt (C.blockSites (φ (occ 0))) site (ρ.decl n) =
          privateFamilyAt (C.blockSites (occ 0)) site n) :
    let rs := moduleBlockReads C s₀ s₁ occ beforeS params types Ws₀ Ws₁
    let rt := moduleBlockReads C t₀ t₁ (φ ∘ occ) beforeT params (types.map (SubmittedFormer.reloc ρ)) Wt₀ Wt₁
    PresentedRuleRhs id ds afterS (rs.head (sortMember ι idx) c.val) pres psNames
      (fun t n => rs.recHead (sortMember ι idx) c.val n (sortMember ι t)) ps idx c rhs →
    PresentedRuleRhs id dt afterT (rt.head (sortMember ι idx) c.val) (pres.mapHead (ResolvedHead.map φ)) psNames
      (fun t n => rt.recHead (sortMember ι idx) c.val n (sortMember ι t)) (ps.map ρ.name) idx c (ρ.node rhs) := by
  dsimp only [moduleBlockReads, Function.comp_apply]
  intro source
  let letSite := ModuleBlockSite.ruleStage (sortMember ι idx) c.val
  have moveHead {n hd} (operand : TreeDeclOperand afterS rhs n)
      (read : blockHeadAt C s₁ (occ 0) letSite n = some hd) :
      blockHeadAt C t₁ (φ (occ 0)) letSite (ρ.decl n) = some (hd.map φ) :=
    blockHeadAt_placed (privateRole n operand) (fun _ => refs.resolve operand) read
  apply presentedRuleRhs_placed perm placed occupied sourceEarlier targetEarlier sourceBound targetBound
    (fun h₁ h₂ => Option.some.inj (h₁.symm.trans h₂))
    (fun h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)) ?_ ?_ (fun _ _ _ _ _ => param) (fun _ => param) ?_ source
  · intro j n us hd below cell read
    exact moveHead ⟨j, _, below, cell, by simp [NodeView.declarations]⟩ read
  · intro j n field x hd below cell read
    exact moveHead ⟨j, _, below, cell, by simp [NodeView.declarations]⟩ read
  · intro t j n us below cell read
    have operand : TreeDeclOperand afterS rhs n := ⟨j, _, below, cell, by simp [NodeView.declarations]⟩
    simpa only [List.length_map, ctorCount_reloc] using refs.resolve operand read

/-- The placed discovery run carries the same seed and output vectors and
registry order. Its catalogue also describes the receiver's other formers. -/
def placeDiscovery (φ : Placement → Placement) (w : DiscoveryAt ResolvedHead Placement)
    (containers : ResolvedHead → Option (ContainerAt ResolvedHead Placement)) :
    DiscoveryAt ResolvedHead Placement where
  primary := w.primary.map (ResolvedHead.map φ)
  containers := containers
  seeds := w.seeds.map (List.map (DExpr.mapHead (ResolvedHead.map φ)))
  registry := w.registry.map (AuxEntryAt.mapHead φ (ResolvedHead.map φ))
  outss := w.outss.map (List.map (DExpr.mapHead (ResolvedHead.map φ)))

private theorem localTeleMapHead_ofCtx {ζs ζt : Sigs} {u k : Nat} (r : HeadRen ζs ζt)
    (ctx : Ctx ζs u 0 k) : localTeleMapHead r (LocalTele.ofCtx ctx) = LocalTele.ofCtx (ctx.mapHead r) := by
  induction ctx with
  | nil => rfl
  | snoc pre ty ih => simp only [LocalTele.ofCtx, localTeleMapHead, Ctx.mapHead, Tele.map, ih]

/-- Discovery at a placed block follows the relocated seed queue. Each
registry entry still names the same container role and parameters in the
mapped family-stage context. -/
theorem auxDiscovery_placed {ζs ζt : Sigs} {Es : Env ζs} {Et : Env ζt}
    {r : HeadRen ζs ζt} (env : EnvMap Es Et r)
    {ι : IndSig} {I : Inductive ζs ι} {preS : punitEnv.as ⟶ Es.as} {preT : punitEnv.as ⟶ Et.as}
    {BS : BindingTable Nat Es preS} {BT : BindingTable Nat Et preT}
    {FS : BindingTable Nat (Es.snoc (.inductive I)) (Env.Prefix.trans preS (Env.Prefix.step .refl))}
    {FT : BindingTable Nat (Et.snoc (.inductive (inductiveMapHead r I)))
      (Env.Prefix.trans preT (Env.Prefix.step .refl))}
    {φ : Placement → Placement} {occ : Nat → Placement} {params : Nat} {ρ : Reloc}
    {types : List (SubmittedFormer Nat)} {beforeS beforeT : Cells Nat}
    {ps : List Nat} (hLevels : ι.nlevels = ps.length) {w : DiscoveryAt ResolvedHead Placement}
    {hdAtS hdAtT : ResolvedHead → Placement → Prop} {famS famT : Nat → ResolvedHead → Prop}
    {seedS seedT : Nat → Nat → Nat → ResolvedHead → Prop}
    {privS privT : Nat → ResolvedHead} {litS litT : Bool → ResolvedHead → Prop}
    {rowS rowT : Placement → Option (PlacedRow Nat)}
    {rowKeyS rowKeyT : PlacedRow Nat → Nat → Nat → Placement → Prop}
    {rowHeadS rowHeadT : PlacedRow Nat → Nat → ResolvedHead → Prop}
    {containers : ResolvedHead → Option (ContainerAt ResolvedHead Placement)}
    (catalogue : ContainerCatalogueAt id BT hdAtT rowT rowKeyT rowHeadT containers)
    (family : ∀ {n hd}, famS n hd → famT (ρ.decl n) (hd.map φ))
    (seeds : ∀ {s c f d tree}, types[s]? = some f → f.constructors[c]? = some d →
      DExprDenotes id (seedS s c) beforeS d.sig.ty tree →
      DExprDenotes id (seedT s c) beforeT (ρ.node d.sig.ty) (tree.mapHead (ResolvedHead.map φ)))
    (universes : ∀ {n nm}, NameDenotes id beforeS.key n nm → NameDenotes id beforeT.key (ρ.name n) nm)
    (tests : ReplacementTests φ (ResolvedHead.map φ) w.containers containers w.primary
      (w.primary.map (ResolvedHead.map φ)) privS privT litS litT params w.seeds w.registry)
    (coord : ∀ o rc, BS.coord o = some rc → BT.coord (φ o) = some (roleCoordMapHead r rc))
    (seed : (r.liftSelf (.inductive ι)).apply
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
          (Env.Prefix.trans preS (Env.Prefix.step (entry := .inductive I) .refl)).sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map
        (Env.Prefix.trans preT (Env.Prefix.step (entry := .inductive (inductiveMapHead r I)) .refl)).sigs)
    (decor : DecorPlaced FS FT (r.liftSelf (.inductive ι)))
    (natSupport : SupportPlaced FS FT (r.liftSelf (.inductive ι)) natLitNames)
    (strSupport : SupportPlaced FS FT (r.liftSelf (.inductive ι)) strLitNames)
    (roles : ∀ hd o rc,
      ((∃ (s : Nat), w.primary[s]? = some hd ∧ o = occ s) ∨
        ((∀ (s : Nat), w.primary[s]? ≠ some hd) ∧ hdAtS hd o)) →
      FS.coord o = some rc →
      ((∃ (s : Nat), (w.primary.map (ResolvedHead.map φ))[s]? = some (hd.map φ) ∧ φ o = φ (occ s)) ∨
        ((∀ (s : Nat), (w.primary.map (ResolvedHead.map φ))[s]? ≠ some (hd.map φ)) ∧ hdAtT (hd.map φ) (φ o))) ∧
      FT.coord (φ o) = some (roleCoordMapHead (r.liftSelf (.inductive ι)) rc))
    (src : AuxDiscoveryAt id Es BS I FS occ params types beforeS ps hLevels w hdAtS famS seedS
      privS litS rowS rowKeyS rowHeadS) :
    AuxDiscoveryAt id Et BT (inductiveMapHead r I) FT (φ ∘ occ) params (types.map (SubmittedFormer.reloc ρ))
      beforeT (ps.map ρ.name) (by simpa only [List.length_map] using hLevels) (placeDiscovery φ w containers)
      hdAtT famT seedT privT litT rowT rowKeyT rowHeadT := by
  let extended := r.liftSelf (.inductive ι)
  have mapped : EnvMap (Es.snoc (.inductive I)) (Et.snoc (.inductive (inductiveMapHead r I))) extended :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) env rfl
  obtain ⟨names, psNames, registryLen, primary, _, seedsLen, seedReads, replaced, registry⟩ := src
  refine ⟨names, nameReads_map universes psNames, by simpa only [placeDiscovery, List.length_map] using registryLen,
    ?_, catalogue, by simpa only [placeDiscovery, List.length_map] using seedsLen, ?_, ?_, ?_⟩
  · have go {xs : List Nat} {ys : List ResolvedHead} (read : List.Forall₂ famS xs ys) :
        List.Forall₂ famT (xs.map ρ.decl) (ys.map (ResolvedHead.map φ)) := by
      induction read with
      | nil => exact .nil
      | cons hd _ ih => exact .cons (family hd) ih
    simpa only [placeDiscovery, List.map_map, Function.comp_def, SubmittedFormer.reloc, SignatureView.reloc]
      using go primary
  · intro s hs hs'
    have h₁ : s < types.length := by simpa only [List.length_map] using hs
    have h₂ : s < w.seeds.length := by simpa only [placeDiscovery, List.length_map] using hs'
    obtain ⟨len, entries⟩ := seedReads s h₁ h₂
    refine ⟨by simpa only [placeDiscovery, List.getElem_map, List.length_map, SubmittedFormer.reloc] using len,
      fun c hc hc' => ?_⟩
    have h₃ : c < types[s].constructors.length := by
      simpa only [List.getElem_map, List.length_map, SubmittedFormer.reloc] using hc
    have h₄ : c < w.seeds[s].length := by simpa only [placeDiscovery, List.getElem_map, List.length_map] using hc'
    obtain ⟨tree, decoded, peel⟩ := entries c h₃ h₄
    refine ⟨tree.mapHead (ResolvedHead.map φ), ?_, ?_⟩
    · simpa only [List.getElem_map, SubmittedFormer.reloc, SubmittedCtor.reloc, SignatureView.reloc] using
        seeds (List.getElem?_eq_getElem h₁) (List.getElem?_eq_getElem h₃) decoded
    · simpa only [placeDiscovery, List.getElem_map, DExpr.peelPis_mapHead, peel, Option.map_some]
  · exact replaceQueue_mapHead tests replaced (List.prefix_refl _) (fun _ hx _ he => .seed hx he)
  · intro a
    have reg := registry a
    dsimp only at reg ⊢
    obtain ⟨atContainer, containerSort, ⟨rawLen, levels⟩, ⟨paramLen, reads⟩⟩ := reg
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [placeDiscovery, List.getElem_map, AuxEntryAt.mapHead, AuxKeyAt.mapHead,
        roleCoordMapHead, inductiveMapHead, auxSortMapHead] using coord _ _ atContainer
    · simpa only [placeDiscovery, List.getElem_map, AuxEntryAt.mapHead, AuxKeyAt.mapHead,
        inductiveMapHead, auxSortMapHead] using containerSort
    · refine ⟨by simpa only [placeDiscovery, List.getElem_map, AuxEntryAt.mapHead, AuxKeyAt.mapHead,
        inductiveMapHead, auxSortMapHead] using rawLen, ?_⟩
      intro j
      simpa only [placeDiscovery, List.getElem_map, AuxEntryAt.mapHead, AuxKeyAt.mapHead,
        inductiveMapHead, auxSortMapHead] using levels j
    · refine ⟨by simpa only [placeDiscovery, List.getElem_map, AuxEntryAt.mapHead, AuxKeyAt.mapHead,
        List.length_map, inductiveMapHead, auxSortMapHead] using paramLen, ?_⟩
      intro q
      obtain ⟨term, read, corresponds⟩ := reads q
      have moved := dExprReadsIn_mapHead (K₂ := stageFRules) mapped (MapsToHeadRen.noRec_liftSelf r) seed decor
        (f := ResolvedHead.map φ) (head' := fun hd o =>
          (∃ (s : Nat), (w.primary.map (ResolvedHead.map φ))[s]? = some hd ∧ o = φ (occ s)) ∨
            ((∀ (s : Nat), (w.primary.map (ResolvedHead.map φ))[s]? ≠ some hd) ∧ hdAtT hd o))
        (fun hd o rc head occupied => ⟨φ o, roles hd o rc head occupied⟩) natSupport strSupport read
      have ctx : ((I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl))).mapHead extended =
          (inductiveMapHead r I).params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
        have square : extended.comp (Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen =
            (Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen.comp r := by
          ext _ _
          rfl
        simp only [Ctx.map_eq_mapHead, Ctx.mapHead_comp, square, inductiveMapHead]
      have castCtx {u v n : Nat} (h : u = v) (ctx : Ctx (ζs.snoc (.inductive ι)) u 0 n) :
          (h ▸ ctx : Ctx (ζs.snoc (.inductive ι)) v 0 n).mapHead extended =
            (h ▸ ctx.mapHead extended : Ctx (ζt.snoc (.inductive ι)) v 0 n) := by
        cases h
        rfl
      refine ⟨term.mapHead extended, ?_, ?_⟩
      · simpa only [localTeleMapHead_ofCtx, castCtx, ctx, placeDiscovery, List.getElem_map,
          AuxEntryAt.mapHead, AuxKeyAt.mapHead, Function.comp_apply] using moved
      · have carry {u v n : Nat} {e : Expr (ζs.snoc (.inductive ι)) u n}
            {e' : Expr (ζs.snoc (.inductive ι)) v n} (same : u = v) (h : HEq e e') :
            HEq (e.mapHead extended) (e'.mapHead extended) := by
          subst v
          cases eq_of_heq h
          rfl
        exact carry (hLevels.trans psNames.length_eq).symm corresponds

private theorem arity_map_cast {ζs ζt : Sigs} {u v w n : Nat} {ρ : HeadRen ζs ζt}
    (h : u = v) (h' : v = w) (t : Expr ζs u n) :
    arityExpr h' ((arityExpr h t).mapHead ρ) = arityExpr (h.trans h') (t.mapHead ρ) := by
  subst v w
  rfl

private theorem arity_map_cancel {ζs ζt : Sigs} {u v w n : Nat} {ρ : HeadRen ζs ζt}
    (h : u = v) (h' : v = w) (t : Expr ζs v n) :
    arityExpr (h.trans h').symm (arityExpr h' (t.mapHead ρ)) = (arityExpr h.symm t).mapHead ρ := by
  subst v w
  rfl

private theorem levelArity_trans {u v w : Nat} (h : u = v) (h' : v = w) (l : Level u) :
    arityLevel h' (arityLevel h l) = arityLevel (h.trans h') l := by
  subst v w
  rfl

/-- Transport the submitted signatures and field exchanges at the
predecessor and family tables used by the relocated block. -/
theorem submittedCorresp_placed {Ws Wt Ws₁ Wt₁ : TWorld} {φ : Placement → Placement}
    (m : WMor Ws Wt φ) (wf : EnvWF Wt.E) {ι : IndSig} {I : Inductive Ws.ζ ι}
    (blockWF : InductiveBlockWF Ws.E I)
    {decor : IndBlockDecor (Ws.E.snoc (.inductive I)) .here}
    {ρ : Reloc} {params : Nat} {types : List (SubmittedFormer Nat)} {beforeS beforeT : Cells Nat}
    {RS : BlockReads Nat Ws Ws₁ ResolvedHead} {RT : BlockReads Nat Wt Wt₁ ResolvedHead}
    {wS wT : DiscoveryAt ResolvedHead Placement}
    (paramsNd : ∀ ps, ps.Nodup → (∀ f ∈ types, f.sig.params = ps) → (ps.map ρ.name).Nodup)
    (former : ∀ (s : Nat) f, types[s]? = some f →
      TreePlaced beforeS beforeT ρ f.sig.ty ∧
        TreeBindingsPlaced beforeS ρ f.sig.ty (RS.formerB s) (RT.formerB s) m.ρ)
    (ctor : ∀ (s c : Nat) f d, types[s]? = some f → f.constructors[c]? = some d →
      TreePlaced beforeS beforeT ρ d.sig.ty)
    {targetCtor : Nat → Nat → BindingTable Nat (Wt.E.snoc (.inductive (inductiveMapHead m.ρ I)))
      (Env.Prefix.trans Wt.pre (Env.Prefix.step .refl))}
    {targetDisc : BindingTable Nat (Wt.E.snoc (.inductive (inductiveMapHead m.ρ I)))
      (Env.Prefix.trans Wt.pre (Env.Prefix.step .refl))}
    (targetCtorAt : ∀ s c, FamilyStageTableAt (RT.ctorB s c) (inductiveMapHead m.ρ I)
      (indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor) RT.occ
      (fun slot t => RT.ctorFam s c slot t.val) (fun k t => RT.ctorSpell s c k t.val) (targetCtor s c))
    (targetDiscAt : FamilyStageTableAt RT.discB (inductiveMapHead m.ρ I)
      (indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor) RT.occ
      (fun slot t => RT.discFam slot t.val) (fun k t => RT.discSpell k t.val) targetDisc)
    (ctorBinding : ∀ (s c : Nat) f d
      (BS : BindingTable Nat (Ws.E.snoc (.inductive I)) (Env.Prefix.trans Ws.pre (Env.Prefix.step .refl))),
      types[s]? = some f → f.constructors[c]? = some d →
      FamilyStageTableAt (RS.ctorB s c) I decor RS.occ (fun slot t => RS.ctorFam s c slot t.val)
        (fun k t => RS.ctorSpell s c k t.val) BS →
      TreeBindingsPlaced beforeS ρ d.sig.ty BS (targetCtor s c) (m.ρ.liftSelf (.inductive ι)))
    (discovery : ∀ ps (hLevels : ι.nlevels = ps.length)
      (DS : BindingTable Nat (Ws.E.snoc (.inductive I)) (Env.Prefix.trans Ws.pre (Env.Prefix.step .refl))),
      FamilyStageTableAt RS.discB I decor RS.occ (fun slot t => RS.discFam slot t.val)
        (fun k t => RS.discSpell k t.val) DS →
      AuxDiscoveryAt id Ws.E RS.discB I DS RS.occ params types beforeS ps hLevels wS RS.hdAt RS.famHead
        RS.seedHead RS.privAt RS.litSupport RS.rowAt RS.rowKey RS.rowHead →
      AuxDiscoveryAt id Wt.E RT.discB (inductiveMapHead m.ρ I) targetDisc RT.occ params
        (types.map (SubmittedFormer.reloc ρ)) beforeT (ps.map ρ.name)
        (by simpa only [List.length_map] using hLevels) wT RT.hdAt RT.famHead RT.seedHead RT.privAt
        RT.litSupport RT.rowAt RT.rowKey RT.rowHead)
    (src : SubmittedIndCorrespAt id Ws.E Ws.pre I decor RS.occ params types beforeS RS.formerB RS.ctorB
      RS.ctorFam RS.ctorSpell RS.discB RS.discFam RS.discSpell wS RS.hdAt RS.famHead RS.seedHead RS.privAt
      RS.litSupport RS.rowAt RS.rowKey RS.rowHead) :
    SubmittedIndCorrespAt id Wt.E Wt.pre (inductiveMapHead m.ρ I)
      (indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor) RT.occ params
      (types.map (SubmittedFormer.reloc ρ)) beforeT RT.formerB RT.ctorB RT.ctorFam RT.ctorSpell RT.discB
      RT.discFam RT.discSpell wT RT.hdAt RT.famHead RT.seedHead RT.privAt RT.litSupport RT.rowAt
      RT.rowKey RT.rowHead := by
  let extended := m.ρ.liftSelf (.inductive ι)
  let J := inductiveMapHead m.ρ I
  have mapped : EnvMap (Ws.E.snoc (.inductive I)) (Wt.E.snoc (.inductive J)) extended :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive J) m.env rfl
  have targetWF := inductiveBlockWF_mapHead m.env blockWF
  obtain ⟨sorts, nparams, ⟨ps, nd, nlevels, ctorF, discF, ctorFAt, discFAt, aux, signatures⟩, exchanges⟩ := src
  have nd' : (ps.map ρ.name).Nodup := by
    refine paramsNd ps nd ?_
    intro f member
    obtain ⟨s, found⟩ := List.getElem?_of_mem member
    have inRange : s < ι.nsorts := by rw [sorts]; exact (List.getElem?_eq_some_iff.mp found).1
    have eq : types[s]'(by omega) = f := (List.getElem?_eq_some_iff.mp found).2
    exact eq ▸ (signatures ⟨s, inRange⟩).1
  let ps' := ps.map ρ.name
  let len : ps.length = ps'.length := (List.length_map _).symm
  let nlevels' : ι.nlevels = ps'.length := nlevels.trans len
  refine ⟨by simpa only [List.length_map] using sorts, nparams,
    ⟨ps', nd', nlevels', targetCtor, targetDisc, targetCtorAt, targetDiscAt,
      discovery ps nlevels discF discFAt aux, ?_⟩,
    fun s c => typedFieldExchange_mapHead m.env (exchanges s c)⟩
  intro s
  let f := types[s.val]'(by have := s.isLt; omega)
  have fAt : types[s.val]? = some f := List.getElem?_eq_getElem _
  obtain ⟨fParams, fIndices, count, ⟨A, u, fRead, fType⟩, constructors⟩ := signatures s
  have count' : ι.nctors s = ((types.map (SubmittedFormer.reloc ρ))[s.val]'(by
      simp only [List.length_map]; have := s.isLt; omega)).constructors.length := by
    simpa only [List.getElem_map, SubmittedFormer.reloc, List.length_map] using count
  refine ⟨by simpa only [List.getElem_map, SubmittedFormer.reloc, SignatureView.reloc, fParams, ps'],
    by simpa only [List.getElem_map, SubmittedFormer.reloc] using fIndices,
    count', ⟨arityExpr len (A.mapHead m.ρ), arityLevel len u, ?_, ?_⟩, ?_⟩
  · obtain ⟨tree, bindings⟩ := former s.val f fAt
    have moved := typedRead_placed m.env wf (Ξ := .nil) tree bindings nd' (by constructor) fRead
    simpa only [localTeleMapHead, arityTele_nil, Expr.mapHead, aritySort, List.getElem_map, SubmittedFormer.reloc,
      SignatureView.reloc, f, ps'] using moved
  · have moved := typeEqR_mapHead m.env (MapsToHeadRen.all_right .all m.ρ) fType
    simp only [ctx_pi_mapHead, Inductive.argTele, Ctx.mapHead_append, Expr.mapHead] at moved
    have eq : arityExpr nlevels'.symm (arityExpr len (A.mapHead m.ρ)) =
        (arityExpr nlevels.symm A).mapHead m.ρ := arity_map_cancel nlevels len A
    change TypeEqR _ .all .nil (arityExpr nlevels'.symm (arityExpr len (A.mapHead m.ρ))) _
    rw [eq]
    exact moved
  · intro c
    have within : c.val < f.constructors.length := count ▸ c.isLt
    let d := f.constructors[c.val]'within
    have dAt : f.constructors[c.val]? = some d := List.getElem?_eq_getElem _
    obtain ⟨p, arity, C, uC, CRead, CType⟩ := constructors c
    have tree := ctor s.val c.val f d fAt dAt
    have cb := ctorBinding s.val c.val f d (ctorF s.val c.val) fAt dAt (ctorFAt _ _)
    change TypedReadC id Ws.E Ws.pre I stageFRules (ctorF s.val c.val) beforeS.node beforeS.level
      ps nd .nil (fun _ => none) d.sig.ty (arityExpr nlevels C) (.sort (arityLevel nlevels uC)) at CRead
    have moved := certifiedTypedRead_placed m.env m.seed wf targetWF mapped (.inl rfl)
      (MapsToHeadRen.noRec_liftSelf m.ρ) tree cb nd' (by constructor) CRead
    refine ⟨by simpa only [List.getElem_map, SubmittedFormer.reloc, SubmittedCtor.reloc, SignatureView.reloc, p, ps'],
      by simpa only [List.getElem_map, SubmittedFormer.reloc, SubmittedCtor.reloc] using arity,
      C.mapHead extended, uC, ?_, submittedCtorType_placed m.env CType⟩
    simp only [List.getElem_map, SubmittedFormer.reloc, SubmittedCtor.reloc, SignatureView.reloc]
    change TypedReadC id Wt.E Wt.pre J stageFRules (targetCtor s.val c.val) beforeT.node beforeT.level
      ps' nd' .nil (fun _ => none) (ρ.node d.sig.ty) (arityExpr nlevels' (C.mapHead extended))
      (.sort (arityLevel nlevels' uC))
    have cast (t : Expr (Ws.ζ.snoc (.inductive ι)) ι.nlevels 0) :
        arityExpr len ((arityExpr nlevels t).mapHead (m.ρ.liftSelf (.inductive ι))) =
          arityExpr nlevels' (t.mapHead extended) := arity_map_cast nlevels len t
    have lev (l : Level ι.nlevels) : arityLevel len (arityLevel nlevels l) = arityLevel nlevels' l :=
      levelArity_trans nlevels len l
    simpa only [localTeleMapHead, arityTele_nil, Expr.mapHead, aritySort, cast, lev, List.getElem_map,
      SubmittedFormer.reloc, SubmittedCtor.reloc, SignatureView.reloc, f, d, ps'] using moved

/-- The extension square and coverage of the target's new head force
the extended morphism to be the lifting of the predecessor morphism. -/
theorem ExtAt.snocHeadRen {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement}
    {m : WMor Ws₀ Wt₀ φ} {m₁ : WMor Ws₁ Wt₁ φ}
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {extt : Wt₀.E.as ⟶ Wt₁.E.as} {added}
    (moved : ExtAt m exts added Wt₁ extt m₁) {sig : Sig} {e : Entry Ws₀.ζ sig}
    (sourceSig : Ws₁.ζ = Ws₀.ζ.snoc sig) (sourceEnv : HEq Ws₁.E (Ws₀.E.snoc e))
    (targetSig : Wt₁.ζ = Wt₀.ζ.snoc sig)
    (targetEnv : HEq Wt₁.E (Wt₀.E.snoc (entryMapHead m.ρ e))) :
    HEq m₁.ρ (m.ρ.liftSelf sig) := by
  obtain ⟨seedS, ζs, baseS, es, fromS, aboveS, coordsS, decorS, injS, privS⟩ := Ws₁
  obtain ⟨seedT, ζt, baseT, et, fromT, aboveT, coordsT, decorT, injT, privT⟩ := Wt₁
  dsimp only at sourceSig targetSig sourceEnv targetEnv
  subst ζs ζt
  have esAt := eq_of_heq sourceEnv
  have etAt := eq_of_heq targetEnv
  subst es et
  have sourceStep : exts = Env.Prefix.step .refl := envPrefix_eq _ _
  have targetStep : extt = Env.Prefix.step .refl := envPrefix_eq _ _
  subst exts extt
  have old {k : Sig} (η : Head Ws₀.ζ k) :
      m₁.ρ.apply (.there η) = .there (m.ρ.apply η) := moved.1 η
  have new : m₁.ρ.apply (Head.here : Head (Ws₀.ζ.snoc sig) sig) = .here := by
    rcases moved.2.2.1 (Head.here : Head (Wt₀.ζ.snoc sig) sig) with ⟨η, absent⟩ | ⟨η, seen, _⟩
    · cases absent
    · cases η with
      | here => exact seen.symm
      | there η =>
        have distinct : (Head.here : Head (Wt₀.ζ.snoc sig) sig) ≠ .there (m.ρ.apply η) := by
          intro impossible
          cases impossible
        exact (distinct (seen.trans (old η))).elim
  apply heq_of_eq
  ext _ η
  cases η with
  | here => exact new
  | there η => exact old η

private theorem apply_cast_here {ζs ζt ζs' ζt' : Sigs} {sig : Sig}
    {r : HeadRen ζs ζt} {r' : HeadRen ζs' ζt'}
    (source : ζs' = ζs.snoc sig) (target : ζt' = ζt.snoc sig) (lifted : HEq r' (r.liftSelf sig)) :
    r'.apply (source ▸ Head.here : Head ζs' sig) = (target ▸ Head.here : Head ζt' sig) := by
  subst ζs' ζt'
  cases lifted
  rfl

/-- Extending the receiver for a block creates the mapped entry and installs
the relocated public block roles in the receiver's binding table. -/
theorem blockExtension_placed {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement}
    (m : WMor Ws₀ Wt₀ φ) {ι : IndSig} {I : Inductive Ws₀.ζ ι}
    (sourceSig : Ws₁.ζ = Ws₀.ζ.snoc (.inductive ι))
    (sourceEnv : HEq Ws₁.E (Ws₀.E.snoc (.inductive I)))
    {occ : Nat → Placement} {types : List (SubmittedFormer Nat)} (ρ : Reloc)
    {exts ext : Ws₀.E.as ⟶ Ws₁.E.as} {added : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (sourceBinds : BindingsExtendT Ws₀ Ws₁ ext (blockRoles (sourceSig ▸ Head.here) occ types))
    (binds : BindingsExtendT Ws₀ Ws₁ exts added)
    (reflect : ∀ {i} (η : Head Ws₀.ζ (.inductive i)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : ∀ p ∈ added, Wt₀.coord (φ p.1) = none)
    (places : ∀ {p q : Placement × RoleCoord (ζ := Ws₁.ζ)}, p ∈ added → q ∈ added →
      φ p.1 = φ q.1 → p.1 = q.1)
    (wf : EnvWF Wt₀.E) (blockWF : InductiveBlockWF Ws₀.E I) :
    ∃ Wt₁, EnvWF Wt₁.E ∧
      ∃ (targetSig : Wt₁.ζ = Wt₀.ζ.snoc (.inductive ι))
        (_ : HEq Wt₁.E (Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I))))
        (extt : Wt₀.E.as ⟶ Wt₁.E.as) (m₁ : WMor Ws₁ Wt₁ φ),
        ExtAt m exts added Wt₁ extt m₁ ∧
        BindingsExtendT Wt₀ Wt₁ extt
          (blockRoles (targetSig ▸ Head.here) (φ ∘ occ) (types.map (SubmittedFormer.reloc ρ))) := by
  have same := bindings_members binds sourceBinds
  obtain ⟨Wt₁, ⟨extt, m₁, moved⟩, hWF, targetSig, targetEnv⟩ :=
    ext_exists_snoc m sourceSig sourceEnv binds
      (fun p hp => (blockRoles_entryIndex ((same p).mp hp)).trans (cast_here_position sourceSig))
      reflect vacant places wf (.inductive blockWF)
  have headAt := apply_cast_here sourceSig targetSig (moved.snocHeadRen sourceSig sourceEnv targetSig targetEnv)
  have mapped := moved.2.1
  have sameMap : ∀ p, p ∈ added.map (fun q => (φ q.1, roleCoordMapHead m₁.ρ q.2)) ↔
      p ∈ (blockRoles (sourceSig ▸ Head.here) occ types).map (fun q => (φ q.1, roleCoordMapHead m₁.ρ q.2)) := by
    intro p
    simp only [List.mem_map, same]
  have targetRoles := bindingsExtend_congr sameMap mapped
  rw [blockRoles_reloc, headAt] at targetRoles
  exact ⟨Wt₁, hWF, targetSig, targetEnv, extt, m₁, moved, targetRoles⟩

private def withPrefix {ζ : Sigs} {E : Env ζ} {p : punitEnv.as ⟶ E.as}
    (B : BindingTable Nat E p) (q : punitEnv.as ⟶ E.as) : BindingTable Nat E q where
  resolve := B.resolve
  coord := B.coord
  indDecor := B.indDecor
  coordInj := B.coordInj
  seedPriv := by rw [← envPrefix_eq p q]; exact B.seedPriv
  support := B.support

private theorem withPrefix_heq {ζ : Sigs} {E : Env ζ} {p : punitEnv.as ⟶ E.as}
    (B : BindingTable Nat E p) (q : punitEnv.as ⟶ E.as) : HEq B (withPrefix B q) := by
  obtain rfl := envPrefix_eq p q
  cases B
  exact HEq.rfl

/-- At each completed recursor site the table is the actual public capture
table, with the canonical block prefix. Its operands move along the square. -/
theorem blockTables_placed {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement}
    (m : WMor Ws₀ Wt₀ φ) (m₁ : WMor Ws₁ Wt₁ φ)
    {ι : IndSig} {I : Inductive Ws₀.ζ ι}
    (sourceSig : Ws₁.ζ = Ws₀.ζ.snoc (.inductive ι))
    (sourceEnv : HEq Ws₁.E (Ws₀.E.snoc (.inductive I)))
    (targetSig : Wt₁.ζ = Wt₀.ζ.snoc (.inductive ι))
    (targetEnv : HEq Wt₁.E (Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I))))
    (lifted : HEq m₁.ρ (m.ρ.liftSelf (.inductive ι)))
    {decor : IndBlockDecor (Ws₀.E.snoc (.inductive I)) .here}
    (cs ct : RecSite → Capture Nat)
    {BS : RecSite → BindingTable Nat (Ws₀.E.snoc (.inductive I)) (Env.Prefix.trans Ws₀.pre (Env.Prefix.step .refl))}
    (sites : ∀ site, HEq (TWorld.pubAt Ws₁ (cs site)) (BS site) ∧ (BS site).indDecor .here = some decor) :
    ∃ BT : RecSite → BindingTable Nat (Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I)))
        (Env.Prefix.trans Wt₀.pre (Env.Prefix.step .refl)),
      (∀ site, HEq (TWorld.pubAt Wt₁ (ct site)) (BT site) ∧
        (BT site).indDecor .here = some (indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor)) ∧
      (∀ site (ρ : Reloc) n o rc, (BS site).resolve n = some o → (BS site).coord o = some rc →
        (∀ p, resolveAt (cs site) n = some p → resolveAt (ct site) (ρ.decl n) = some (φ p)) →
        (BT site).resolve (ρ.decl n) = some (φ o) ∧
          (BT site).coord (φ o) = some (roleCoordMapHead (m.ρ.liftSelf (.inductive ι)) rc)) ∧
      (∀ site a ρ root, RefsPlacedAt φ ρ (cs site) (ct site) (TreeDeclOperand a root) (TreeSpelling a root) →
        TreeBindingsPlaced a ρ root (BS site) (BT site) (m.ρ.liftSelf (.inductive ι))) := by
  obtain ⟨seedS, ζs, baseS, es, fromS, aboveS, coordsS, decorS, injS, privS⟩ := Ws₁
  obtain ⟨seedT, ζt, baseT, et, fromT, aboveT, coordsT, decorT, injT, privT⟩ := Wt₁
  dsimp only at sourceSig targetSig sourceEnv targetEnv
  subst ζs ζt
  have esAt := eq_of_heq sourceEnv
  have etAt := eq_of_heq targetEnv
  subst es et
  have ren : m₁.ρ = m.ρ.liftSelf (.inductive ι) := eq_of_heq lifted
  let source : TWorld := ⟨seedS, _, baseS, Ws₀.E.snoc (.inductive I), fromS, aboveS, coordsS, decorS, injS, privS⟩
  let target : TWorld := ⟨seedT, _, baseT, Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I)),
    fromT, aboveT, coordsT, decorT, injT, privT⟩
  let BS' := fun site => withPrefix (TWorld.pubAt source (cs site)) (Env.Prefix.trans Ws₀.pre (Env.Prefix.step .refl))
  let BT := fun site => withPrefix (TWorld.pubAt target (ct site)) (Env.Prefix.trans Wt₀.pre (Env.Prefix.step .refl))
  have sourceAt (site : RecSite) : BS site = BS' site := by
    exact eq_of_heq ((sites site).1.symm.trans (withPrefix_heq _ _))
  have sourceDecor (site : RecSite) : decorS .here = some decor := by
    have d := (sites site).2
    rw [sourceAt site] at d
    exact d
  have mapDecor : ∀ {i} (η : Head (Ws₀.ζ.snoc (.inductive ι)) (.inductive i)),
      decorT ((m.ρ.liftSelf (.inductive ι)).apply η) =
        (decorS η).map (indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι))) := by
    intro i η
    have same := m₁.decor η
    rw [ren] at same
    exact same
  have mapCoord : ∀ o rc, coordsS o = some rc →
      coordsT (φ o) = some (roleCoordMapHead (m.ρ.liftSelf (.inductive ι)) rc) := by
    intro o rc read
    have same := m₁.coord o rc read
    rw [ren] at same
    exact same
  have mappedSeed :
      (m.ρ.liftSelf (.inductive ι)).apply
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
          (Env.Prefix.trans Ws₀.pre (Env.Prefix.step (entry := .inductive I) .refl)).sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map
        (Env.Prefix.trans Wt₀.pre (Env.Prefix.step (entry := .inductive (inductiveMapHead m.ρ I)) .refl)).sigs := by
    exact congrArg Head.there m.seed
  have operand (site : RecSite) (ρ : Reloc) n o rc (read : (BS site).resolve n = some o)
      (role : (BS site).coord o = some rc)
      (moves : ∀ p, resolveAt (cs site) n = some p → resolveAt (ct site) (ρ.decl n) = some (φ p)) :
      (BT site).resolve (ρ.decl n) = some (φ o) ∧
        (BT site).coord (φ o) = some (roleCoordMapHead (m.ρ.liftSelf (.inductive ι)) rc) := by
    rw [sourceAt site] at read role
    exact ⟨moves o read, mapCoord o rc role⟩
  refine ⟨BT, ?_, operand, ?_⟩
  · intro site
    refine ⟨withPrefix_heq _ _, ?_⟩
    have moved := mapDecor (Head.here : Head (Ws₀.ζ.snoc (.inductive ι)) (.inductive ι))
    rw [sourceDecor site] at moved
    exact moved
  · intro site a ρ root refs
    rw [sourceAt site]
    refine ⟨mappedSeed, ?_, ?_, ?_⟩
    · intro i η dec read
      change decorT _ = _
      rw [mapDecor, show decorS η = some dec from read]
      rfl
    · intro i cell below atCell n mem o rc read role
      exact ⟨φ o, refs.resolve ⟨i, cell, below, atCell, mem⟩ read, mapCoord o rc role⟩
    · intro i cell below atCell k mem o rc read role
      exact ⟨φ o, refs.support ⟨i, cell, below, atCell, mem⟩ read, mapCoord o rc role⟩

private theorem blockFormer_binding {W W' : TWorld} {ι : IndSig} {η : Head W'.ζ (.inductive ι)}
    {ext : W.E.as ⟶ W'.E.as} {occ : Nat → Placement} {types : List (SubmittedFormer Nat)}
    (binds : BindingsExtendT W W' ext (blockRoles η occ types)) (j : Fin ι.nsorts) :
    W.coord (occ j.val) = none ∧ W'.coord (occ j.val) = some (.ind η j) := by
  apply (bindingsExtend_mem_iff binds).mp
  unfold blockRoles
  simp only [List.mem_append]
  exact .inl (.inl (.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))

/-- The placed block's former bindings supply the fresh, distinct positions
used to construct all constructor and discovery stage tables. -/
theorem moduleFamilyTables_exist {C : CaptureData Nat} {s t : ModuleCut Nat} {W W' : TWorld}
    {occ : Nat → Placement} {before : Cells Nat} {params : Nat} {types : List (SubmittedFormer Nat)}
    {ι : IndSig} {I : Inductive W.ζ ι} (decor : IndBlockDecor (W.E.snoc (.inductive I)) .here)
    {η : Head W'.ζ (.inductive ι)} {ext : W.E.as ⟶ W'.E.as}
    (added : BindingsExtendT W W' ext (blockRoles η occ types)) :
    let R := moduleBlockReads C s t occ before params types W W'
    ∃ (ctor : Nat → Nat → BindingTable Nat (W.E.snoc (.inductive I))
        (Env.Prefix.trans W.pre (Env.Prefix.step .refl)))
      (disc : BindingTable Nat (W.E.snoc (.inductive I)) (Env.Prefix.trans W.pre (Env.Prefix.step .refl))),
      (∀ s c, FamilyStageTableAt (R.ctorB s c) I decor occ (fun slot j => R.ctorFam s c slot j.val)
        (fun k j => R.ctorSpell s c k j.val) (ctor s c)) ∧
      FamilyStageTableAt R.discB I decor occ (fun slot j => R.discFam slot j.val)
        (fun k j => R.discSpell k j.val) disc := by
  dsimp only [moduleBlockReads]
  have atFormer := blockFormer_binding added
  have distinct : Function.Injective fun j : Fin ι.nsorts => occ j.val := by
    intro x y same
    have h := (atFormer y).2
    change occ x.val = occ y.val at same
    rw [← same, (atFormer x).2] at h
    cases Option.some.inj h
    rfl
  have one (base family : ModuleBlockSite) :
      ∃ B, FamilyStageTableAt (TWorld.pubAt W (blockCapture C s (occ 0) base)) I decor occ
        (fun n (j : Fin ι.nsorts) => j.val < types.length ∧
          resolveAt (blockCapture C s (occ 0) family) n = some (occ j.val))
        (fun k (j : Fin ι.nsorts) => j.val < types.length ∧
          supportAt (blockCapture C s (occ 0) family) k = some (occ j.val)) B := by
    exact familyStageTableAt_exists _ I decor occ _ _ distinct (fun j => (atFormer j).1)
      (fun _ _ _ a b => distinct (Option.some.inj (a.2.symm.trans b.2)))
      (fun _ _ _ a b => distinct (Option.some.inj (a.2.symm.trans b.2)))
  have ctors (s c : Nat) := one (.ctorSignature s c) (.ctorFamily s c)
  choose ctor ctorAt using ctors
  obtain ⟨disc, discAt⟩ := one .discovery .discoveryFamily
  exact ⟨ctor, disc, ctorAt, discAt⟩

/-- The placed recursor rows and their field-specific reference readings. -/
structure BlockRecursorsPlaced (C : CaptureData Nat) (s t : ModuleCut Nat)
    (φ : Placement → Placement) (ρ : Reloc) (site : Placement)
    (afterS afterT : Cells Nat) (rowsS rowsT : List (Nat × RowView Nat))
    (types : List (SubmittedFormer Nat)) : Prop where
  rowCount : rowsT.length = rowsS.length
  rows : ∀ (i : Nat) key row, rowsS[i]? = some (key, row) →
    ∃ target, rowsT[i]? = some (ρ.decl key, target) ∧ RowPlaced afterS afterT ρ row target ∧
      (row.params.map ρ.name).Nodup
  signature : ∀ m key row, rowsS[types.length + ctorCount types + m]? = some (key, row) →
    RefsPlacedAt φ ρ (blockCapture C s site (.recursorSignature m))
      (blockCapture C t (φ site) (.recursorSignature m))
      (TreeDeclOperand afterS row.ty) (TreeSpelling afterS row.ty)
  owner : ∀ m key row np ni nm nn rules flag owner, rowsS[types.length + ctorCount types + m]? = some (key, row) →
    row.kind = .recursor np ni nm nn rules flag owner →
    ∀ o, resolveAt (blockCapture C s site (.recursorOwner m)) owner = some o →
      resolveAt (blockCapture C t (φ site) (.recursorOwner m)) (ρ.decl owner) = some (φ o)
  ctor : ∀ m key row np ni nm nn rules flag owner, rowsS[types.length + ctorCount types + m]? = some (key, row) →
    row.kind = .recursor np ni nm nn rules flag owner →
    ∀ c rule, rules[c]? = some rule →
    ∀ o, resolveAt (blockCapture C s site (.ruleCtor m c)) rule.ctor = some o →
      resolveAt (blockCapture C t (φ site) (.ruleCtor m c)) (ρ.decl rule.ctor) = some (φ o)
  rhsStage : ∀ m key row np ni nm nn rules flag owner, rowsS[types.length + ctorCount types + m]? = some (key, row) →
    row.kind = .recursor np ni nm nn rules flag owner →
    ∀ c rule, rules[c]? = some rule →
    RefsPlacedAt φ ρ (blockCapture C s site (.ruleStage m c))
      (blockCapture C t (φ site) (.ruleStage m c))
      (TreeDeclOperand afterS rule.rhs) (TreeSpelling afterS rule.rhs)
  rhsAll : ∀ m key row np ni nm nn rules flag owner, rowsS[types.length + ctorCount types + m]? = some (key, row) →
    row.kind = .recursor np ni nm nn rules flag owner →
    ∀ c rule, rules[c]? = some rule →
    RefsPlacedAt φ ρ (blockCapture C s site (.ruleCompleted m c))
      (blockCapture C t (φ site) (.ruleCompleted m c))
      (TreeDeclOperand afterS rule.rhs) (TreeSpelling afterS rule.rhs)

theorem recursorOrdinal_member {ι : IndSig} {types : List (SubmittedFormer Nat)}
    (sorts : ι.nsorts = types.length) (s : ι.SortIdx) :
    recursorOrdinal types s = types.length + ctorCount types + sortMember ι s := by
  cases s <;> simp only [recursorOrdinal, recrOrd, auxRecrOrd, sortMember, sorts, Nat.add_assoc]

/-- At each parsed rule root the physical arenas bound the head-spine walk. -/
structure RuleSpinesPlaced (a b : Cells Nat) (ρ : Reloc)
    (rankA rankB : Nat → Nat) (root : Nat) : Prop where
  occupied : ∀ {i}, Below a.node NodeView.children root i → (a.node i).isSome
  earlierA : ∀ {i fn x}, a.node i = some (.app fn x) → rankA fn < rankA i ∧ (a.node fn).isSome
  earlierB : ∀ {i fn x}, b.node i = some (.app fn x) → rankB fn < rankB i
  boundA : ∀ {i}, Below a.node NodeView.children root i → rankA i < a.nodeCount
  boundB : ∀ {i}, Below a.node NodeView.children root i → rankB (ρ.node i) < b.nodeCount

/-- Name operands used in structural comparison follow their own relocation. -/
structure BlockNamesPlaced (beforeS beforeT afterS afterT : Cells Nat) (ρ : Reloc) : Prop where
  beforeDecl : ∀ {n nm}, NameDenotes id beforeS.key n nm → NameDenotes id beforeT.key (ρ.decl n) nm
  afterDecl : ∀ {n nm}, NameDenotes id afterS.key n nm → NameDenotes id afterT.key (ρ.decl n) nm
  beforeParam : ∀ {n nm}, NameDenotes id beforeS.key n nm → NameDenotes id beforeT.key (ρ.name n) nm
  afterParam : ∀ {n nm}, NameDenotes id afterS.key n nm → NameDenotes id afterT.key (ρ.name n) nm

/-- The extra capture facts consumed by the oriented RHS inspection in the
full block arm. The rank bounds start at the actual rule RHS, and the final
two fields certify structural erasure in the same completed arena. -/
structure RuleInspectionPlaced (C : CaptureData Nat) (s t : ModuleCut Nat)
    (φ : Placement → Placement) (ρ : Reloc) (occ : Nat → Placement)
    (afterS afterT : Cells Nat) (rowsS rowsT : List (Nat × RowView Nat))
    (types : List (SubmittedFormer Nat)) (rankA rankB : Nat → Nat) : Prop where
  spine : ∀ m key row np ni nm nn rules flag owner, rowsS[types.length + ctorCount types + m]? = some (key, row) →
    row.kind = .recursor np ni nm nn rules flag owner →
    ∀ c rule, rules[c]? = some rule →
    RuleSpinesPlaced afterS afterT ρ rankA rankB rule.rhs ∧
    ∀ n, TreeDeclOperand afterS rule.rhs n →
      privateFamilyAt (C.blockSites (φ (occ 0))) (.ruleStage m c) (ρ.decl n) =
        privateFamilyAt (C.blockSites (occ 0)) (.ruleStage m c) n
  headName : ∀ m c n hd, blockHeadAt C t (φ (occ 0)) (.ruleStage m c) n = some hd →
    ∃ nm, NameDenotes id afterT.key n nm
  recName : ∀ m c n target key row,
    resolveAt (blockCapture C t (φ (occ 0)) (.ruleStage m c)) n =
      some (φ (occ (types.length + ctorCount types + target))) →
    rowsT[types.length + ctorCount types + target]? = some (key, row) →
    NameHandleEq id afterT.key afterT.key n key

/-- Assemble the generated correspondence using the actual public tables of
the recursor fields and rule stages of the placed block. -/
theorem moduleGeneratedCorresp_placed {C : CaptureData Nat} {s₀ s₁ t₀ t₁ : ModuleCut Nat}
    {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ)
    (wf : EnvWF Wt₀.E) (m₁ : WMor Ws₁ Wt₁ φ)
    {ι : IndSig} {I : Inductive Ws₀.ζ ι}
    (sourceSig : Ws₁.ζ = Ws₀.ζ.snoc (.inductive ι))
    (sourceEnv : HEq Ws₁.E (Ws₀.E.snoc (.inductive I)))
    (targetSig : Wt₁.ζ = Wt₀.ζ.snoc (.inductive ι))
    (targetEnv : HEq Wt₁.E (Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I))))
    (lifted : HEq m₁.ρ (m.ρ.liftSelf (.inductive ι))) (blockWF : InductiveBlockWF Ws₀.E I)
    {decor : IndBlockDecor (Ws₀.E.snoc (.inductive I)) .here}
    {BS : RecSite → BindingTable Nat (Ws₀.E.snoc (.inductive I)) (Env.Prefix.trans Ws₀.pre (.step .refl))}
    {occ : Nat → Placement} {ρ : Reloc} {params : Nat} {types : List (SubmittedFormer Nat)}
    {beforeS beforeT afterS afterT : Cells Nat} {rowsS rowsT : List (Nat × RowView Nat)}
    {pres : SourcePresentation ResolvedHead} {rankA rankB : Nat → Nat}
    (rows : BlockRecursorsPlaced C s₁ t₁ φ ρ (occ 0) afterS afterT rowsS rowsT types)
    (names : BlockNamesPlaced beforeS beforeT afterS afterT ρ)
    (inspected : RuleInspectionPlaced C s₁ t₁ φ ρ occ afterS afterT rowsS rowsT types rankA rankB)
    (sites : ∀ k, HEq ((moduleBlockReads C s₀ s₁ occ beforeS params types Ws₀ Ws₁).outAt k) (BS k) ∧
      (BS k).indDecor .here = some decor)
    (src : let R := moduleBlockReads C s₀ s₁ occ beforeS params types Ws₀ Ws₁
      GeneratedRecCorrespAt id Ws₀.E Ws₀.pre I BS decor params types beforeS rowsS afterS R.head R.recHead pres) :
    let R := moduleBlockReads C t₀ t₁ (φ ∘ occ) beforeT params (types.map (SubmittedFormer.reloc ρ)) Wt₀ Wt₁
    let d := indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor
    ∃ BT : RecSite → BindingTable Nat (Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I)))
        (Env.Prefix.trans Wt₀.pre (.step .refl)),
      (∀ k, HEq (R.outAt k) (BT k) ∧ (BT k).indDecor .here = some d) ∧
      GeneratedRecCorrespAt id Wt₀.E Wt₀.pre (inductiveMapHead m.ρ I) BT d params
        (types.map (SubmittedFormer.reloc ρ)) beforeT rowsT afterT R.head R.recHead
        (pres.mapHead (ResolvedHead.map φ)) := by
  let cs := fun k => blockCapture C s₁ (occ 0) (ModuleBlockSite.ofRecSite k)
  let ct := fun k => blockCapture C t₁ (φ (occ 0)) (ModuleBlockSite.ofRecSite k)
  obtain ⟨BT, bt, operand, refs⟩ :=
    blockTables_placed m m₁ sourceSig sourceEnv targetSig targetEnv lifted cs ct sites
  refine ⟨BT, bt, ?_⟩
  have ordinal := recursorOrdinal_member src.nsortsEq
  apply generatedCorresp_placed m.env wf blockWF m.seed rows.rowCount rows.rows
    names.beforeDecl names.afterDecl names.afterParam ?_ ?_ ?_ ?_ ?_ ?_ ?_ src
  · intro s key row np ni nm nn rules flag owner o rc found kind read role
    rw [ordinal s] at found
    exact operand (.owner (sortMember ι s)) ρ _ _ _ read role (rows.owner _ _ _ _ _ _ _ _ _ _ found kind)
  · intro s key row np ni nm nn rules flag owner found kind c rule o rc atRule read role
    rw [ordinal s] at found
    exact operand (.ctor (sortMember ι s) c) ρ _ _ _ read role
      (rows.ctor _ _ _ _ _ _ _ _ _ _ found kind c rule atRule)
  · intro s key row found
    rw [ordinal s] at found
    exact refs (.sig (sortMember ι s)) afterS ρ row.ty (rows.signature _ _ _ found)
  · intro s key row np ni nm nn rules flag owner found kind c rule atRule
    rw [ordinal s] at found
    exact ⟨refs (.rhsStage (sortMember ι s) c) afterS ρ rule.rhs
      (rows.rhsStage _ _ _ _ _ _ _ _ _ _ found kind c rule atRule),
      refs (.rhsAll (sortMember ι s) c) afterS ρ rule.rhs
      (rows.rhsAll _ _ _ _ _ _ _ _ _ _ found kind c rule atRule)⟩
  · intro s c key row np ni nm nn rules flag owner rule ps ns found kind atRule _ tree shape
    rw [ordinal s] at found
    obtain ⟨spine, privateRoles⟩ := inspected.spine _ _ _ _ _ _ _ _ _ _ found kind c.val rule atRule
    exact modulePresentedRule_placed (C := C) (s₀ := s₀) (s₁ := s₁) (t₀ := t₀) (t₁ := t₁)
      (Ws₀ := Ws₀) (Ws₁ := Ws₁) (Wt₀ := Wt₀) (Wt₁ := Wt₁) (beforeS := beforeS) (beforeT := beforeT)
      (params := params) (types := types) (occ := occ) (φ := φ) rfl tree spine.occupied
      spine.earlierA spine.earlierB spine.boundA spine.boundB names.afterParam
      (rows.rhsStage _ _ _ _ _ _ _ _ _ _ found kind c.val rule atRule) privateRoles shape
  · exact inspected.headName
  · intro m c n t key row read found
    rw [recursorOrdinal_reloc, ordinal t] at found
    exact inspected.recName m c n (sortMember ι t) key row
      (by simpa only [moduleBlockReads, Function.comp_apply, List.length_map, ctorCount_reloc] using read) found

/-- For a tested declaration slot or support spelling the family-stage site
tests the same designated family, including when both tests miss. -/
structure FamilyTestsPlaced (C : CaptureData Nat) (s t : ModuleCut Nat) (φ : Placement → Placement)
    (ρ : Reloc) (occ : Nat → Placement) (site : ModuleBlockSite) (types : List (SubmittedFormer Nat))
    (operands : Nat → Prop) (spellings : Lean.Name → Prop) : Prop where
  decl : ∀ n, operands n → ∀ j, j < types.length →
    (resolveAt (blockCapture C t (φ (occ 0)) site) (ρ.decl n) = some (φ (occ j)) ↔
      resolveAt (blockCapture C s (occ 0) site) n = some (occ j))
  support : ∀ k, spellings k → ∀ j, j < types.length →
    (supportAt (blockCapture C t (φ (occ 0)) site) k = some (φ (occ j)) ↔
      supportAt (blockCapture C s (occ 0) site) k = some (occ j))

/-- The placed submitted signatures and the readings at their recorded sites. -/
structure BlockSubmissionPlaced (C : CaptureData Nat) (s t : ModuleCut Nat)
    (φ : Placement → Placement) (ρ : Reloc) (occ : Nat → Placement)
    (beforeS beforeT : Cells Nat) (types : List (SubmittedFormer Nat)) : Prop where
  params : ∀ ps, ps.Nodup → (∀ f ∈ types, f.sig.params = ps) → (ps.map ρ.name).Nodup
  former : ∀ (i : Nat) f, types[i]? = some f →
    TreePlaced beforeS beforeT ρ f.sig.ty ∧
    RefsPlacedAt φ ρ (blockCapture C s (occ 0) (.formerSignature i))
      (blockCapture C t (φ (occ 0)) (.formerSignature i))
      (TreeDeclOperand beforeS f.sig.ty) (TreeSpelling beforeS f.sig.ty)
  ctor : ∀ (i c : Nat) f d, types[i]? = some f → f.constructors[c]? = some d →
    TreePlaced beforeS beforeT ρ d.sig.ty ∧
    RefsPlacedAt φ ρ (blockCapture C s (occ 0) (.ctorSignature i c))
      (blockCapture C t (φ (occ 0)) (.ctorSignature i c))
      (TreeDeclOperand beforeS d.sig.ty) (TreeSpelling beforeS d.sig.ty) ∧
    FamilyTestsPlaced C s t φ ρ occ (.ctorFamily i c) types
      (TreeDeclOperand beforeS d.sig.ty) (TreeSpelling beforeS d.sig.ty)
  seed : ∀ (i c : Nat) f d, types[i]? = some f → f.constructors[c]? = some d →
    (∀ n, TreeDeclOperand beforeS d.sig.ty n → ∀ o,
      resolveAt (blockCapture C s (occ 0) (.ctorFamily i c)) n = some o →
      resolveAt (blockCapture C t (φ (occ 0)) (.ctorFamily i c)) (ρ.decl n) = some (φ o)) ∧
    (∀ n, TreeDeclOperand beforeS d.sig.ty n →
      privateFamilyAt (C.blockSites (φ (occ 0))) (.ctorFamily i c) (ρ.decl n) =
        privateFamilyAt (C.blockSites (occ 0)) (.ctorFamily i c) n)
  primary : ∀ n hd, blockHeadAt C s (occ 0) .primaryNames n = some hd →
    blockHeadAt C t (φ (occ 0)) .primaryNames (ρ.decl n) = some (hd.map φ)

private theorem BlockSubmissionPlaced.seedReading {C : CaptureData Nat} {s t : ModuleCut Nat}
    {φ : Placement → Placement} {ρ : Reloc} {occ : Nat → Placement}
    {beforeS beforeT : Cells Nat} {types : List (SubmittedFormer Nat)}
    (placed : BlockSubmissionPlaced C s t φ ρ occ beforeS beforeT types)
    (param : ∀ {n nm}, NameDenotes id beforeS.key n nm → NameDenotes id beforeT.key (ρ.name n) nm)
    {i c f d tree} (former : types[i]? = some f) (ctor : f.constructors[c]? = some d)
    (read : DExprDenotes id (fun n hd => blockHeadAt C s (occ 0) (.ctorFamily i c) n = some hd)
      beforeS d.sig.ty tree) :
    DExprDenotes id (fun n hd => blockHeadAt C t (φ (occ 0)) (.ctorFamily i c) n = some hd)
      beforeT (ρ.node d.sig.ty) (tree.mapHead (ResolvedHead.map φ)) := by
  obtain ⟨resolve, roles⟩ := placed.seed i c f d former ctor
  have move {n hd} (operand : TreeDeclOperand beforeS d.sig.ty n)
      (head : blockHeadAt C s (occ 0) (.ctorFamily i c) n = some hd) :
      blockHeadAt C t (φ (occ 0)) (.ctorFamily i c) (ρ.decl n) = some (hd.map φ) :=
    blockHeadAt_placed (roles n operand) (resolve n operand) head
  apply dExprDenotes_placed ((placed.ctor i c f d former ctor).1) ?_ ?_ (fun _ _ _ _ _ => param) read .root
  · intro j n us hd below cell head
    exact move ⟨j, _, below, cell, by simp [NodeView.declarations]⟩ head
  · intro j n field child hd below cell head
    exact move ⟨j, _, below, cell, by simp [NodeView.declarations]⟩ head

/-- The placed discovery observations, including the receiver catalogue of
older formers and both success and failure of a replacement test. -/
structure ModuleDiscoveryPlaced (C : CaptureData Nat) (s t : ModuleCut Nat)
    (Wt : TWorld) (φ : Placement → Placement) (ρ : Reloc) (occ : Nat → Placement)
    (params : Nat) (types : List (SubmittedFormer Nat)) (w : DiscoveryAt ResolvedHead Placement)
    (containers : ResolvedHead → Option (ContainerAt ResolvedHead Placement))
    (scope : Set ResolvedHead) : Prop where
  catalogue :
    let rs := moduleBlockReads C t t (φ ∘ occ) (blockCapture C t (φ (occ 0)) .discovery).cells params
      (types.map (SubmittedFormer.reloc ρ)) Wt Wt
    ContainerCatalogueAt id rs.discB rs.hdAt rs.rowAt rs.rowKey rs.rowHead containers
  replacement : ReplacementTests φ (ResolvedHead.map φ) w.containers containers w.primary
    (w.primary.map (ResolvedHead.map φ)) ResolvedHead.privateFamily ResolvedHead.privateFamily
    (fun b hd => hd ∈ blockLiteralHeads C (occ 0) .discoveryGuard b)
    (fun b hd => hd ∈ blockLiteralHeads C (φ (occ 0)) .discoveryGuard b) params w.seeds w.registry
  literalFamily : FamilyTestsPlaced C s t φ ρ occ .discoveryFamily types (fun _ => False)
    (fun k => k ∈ natLitNames ∨ k ∈ strLitNames)
  literalFallback : ∀ k, k ∈ natLitNames ∨ k ∈ strLitNames → ∀ o,
    supportAt (blockCapture C s (occ 0) .discovery) k = some o →
    supportAt (blockCapture C t (φ (occ 0)) .discovery) k = some (φ o)
  primarySlot : ∀ j, j < types.length → w.primary[j]? = some (.occurrence (occ j))
  tests : HeadTestsMatch (moduleHeadTests C s (occ 0) w)
    (moduleHeadTests C t (φ (occ 0)) (placeDiscovery φ w containers)) (ResolvedHead.map φ) scope
  definitions : ∀ h ∈ scope, ∀ {ps body}, (moduleHeadTests C s (occ 0) w).defs h = some (ps, body) →
    HeadsWithin scope body
  heads : ∀ xs ∈ w.outss, ∀ tree ∈ xs, HeadsWithin scope tree

private theorem refPlaced_forall₂ {beforeS beforeT : Cells Nat} {ρ : Reloc}
    (read : ∀ {n nm}, NameDenotes id beforeS.key n nm → NameDenotes id beforeT.key (ρ.name n) nm)
    (xs : List Nat) :
    List.Forall₂ (fun x y => ∀ u, NameDenotes id beforeS.key x u → NameDenotes id beforeT.key y u)
      xs (xs.map ρ.name) := by
  induction xs with
  | nil => exact .nil
  | cons n xs ih => exact .cons (fun _ => read) ih

/-- The submitted signatures and the rule presentations use a single placed
discovery witness. -/
theorem moduleSubmittedCorresp_placed {C : CaptureData Nat} {s₀ s₁ t₀ t₁ : ModuleCut Nat}
    {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E)
    {ι : IndSig} {I : Inductive Ws₀.ζ ι} (blockWF : InductiveBlockWF Ws₀.E I)
    {decor : IndBlockDecor (Ws₀.E.snoc (.inductive I)) .here}
    {targetSig : Wt₁.ζ = Wt₀.ζ.snoc (.inductive ι)} {ext : Wt₀.E.as ⟶ Wt₁.E.as}
    {occ : Nat → Placement} {ρ : Reloc} {params : Nat} {types : List (SubmittedFormer Nat)}
    {beforeS beforeT afterS afterT : Cells Nat}
    {w : DiscoveryAt ResolvedHead Placement} {pres : SourcePresentation ResolvedHead}
    {containers : ResolvedHead → Option (ContainerAt ResolvedHead Placement)} {scope : Set ResolvedHead}
    (binds : BindingsExtendT Wt₀ Wt₁ ext
      (blockRoles (targetSig ▸ Head.here) (φ ∘ occ) (types.map (SubmittedFormer.reloc ρ))))
    (submission : BlockSubmissionPlaced C s₀ t₀ φ ρ occ beforeS beforeT types)
    (names : BlockNamesPlaced beforeS beforeT afterS afterT ρ)
    (discover : ModuleDiscoveryPlaced C s₀ t₀ Wt₀ φ ρ occ params types w containers scope)
    (src : let R := moduleBlockReads C s₀ s₁ occ beforeS params types Ws₀ Ws₁
      R.presented w (memberArity ι) (memberFields ι) pres ∧
      SubmittedIndCorrespAt id Ws₀.E Ws₀.pre I decor R.occ params types beforeS R.formerB R.ctorB
        R.ctorFam R.ctorSpell R.discB R.discFam R.discSpell w R.hdAt R.famHead R.seedHead R.privAt
        R.litSupport R.rowAt R.rowKey R.rowHead) :
    let types' := types.map (SubmittedFormer.reloc ρ)
    let R := moduleBlockReads C t₀ t₁ (φ ∘ occ) beforeT params types' Wt₀ Wt₁
    let w' := placeDiscovery φ w containers
    let d := indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor
    R.presented w' (memberArity ι) (memberFields ι) (pres.mapHead (ResolvedHead.map φ)) ∧
      SubmittedIndCorrespAt id Wt₀.E Wt₀.pre (inductiveMapHead m.ρ I) d R.occ params types' beforeT
        R.formerB R.ctorB R.ctorFam R.ctorSpell R.discB R.discFam R.discSpell w' R.hdAt R.famHead
        R.seedHead R.privAt R.litSupport R.rowAt R.rowKey R.rowHead := by
  let types' := types.map (SubmittedFormer.reloc ρ)
  let RS := moduleBlockReads C s₀ s₁ occ beforeS params types Ws₀ Ws₁
  let RT := moduleBlockReads C t₀ t₁ (φ ∘ occ) beforeT params types' Wt₀ Wt₁
  let w' := placeDiscovery φ w containers
  let d : IndBlockDecor (Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I))) .here :=
    indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor
  obtain ⟨ctor, disc, ctorAt, discAt⟩ :=
    moduleFamilyTables_exist (C := C) (s := t₀) (t := t₁) (params := params) (before := beforeT) d binds
  refine ⟨?_, ?_⟩
  · apply modulePresentation_placed (ws := w) (wt := w') (domain := scope)
      ?_ rfl discover.tests discover.definitions discover.heads src.1
    intro f member
    obtain ⟨g, read, rfl⟩ := List.mem_map.mp member
    exact ⟨g, read, refPlaced_forall₂ names.beforeParam g.sig.params⟩
  have nsorts := src.2.nsortsEq
  apply submittedCorresp_placed m wf blockWF (RS := RS) (RT := RT) (wS := w) (wT := w')
    submission.params ?_ (fun _ _ _ _ f c => (submission.ctor _ _ _ _ f c).1) ctorAt discAt ?_ ?_ src.2
  · intro j f selected
    obtain ⟨tree, refs⟩ := submission.former j f selected
    exact ⟨tree, RefsPlacedAt.pub m refs⟩
  · intro j c f e B former selected family
    obtain ⟨_, refs, tests⟩ := submission.ctor j c f e former selected
    apply RefsPlacedAt.family m refs (fun _ => rfl) rfl family (ctorAt j c)
    · intro n read i
      have within : i.val < types.length := nsorts ▸ i.isLt
      simpa only [RS, RT, moduleBlockReads, Function.comp_apply, List.length_map, within, true_and] using
        tests.decl n read i.val within
    · intro k read i
      have within : i.val < types.length := nsorts ▸ i.isLt
      simpa only [RS, RT, moduleBlockReads, Function.comp_apply, List.length_map, within, true_and] using
        tests.support k read i.val within
  · intro ps nlevels DS dsAt aux
    obtain ⟨coord, mapDecor, support⟩ := familyStageTables_placed m (fun _ => rfl) rfl dsAt discAt
    have supp : ∀ ks : List Lean.Name, (∀ k ∈ ks, k ∈ natLitNames ∨ k ∈ strLitNames) →
        SupportPlaced DS disc (m.ρ.liftSelf (.inductive ι)) ks := by
      intro ks subset k mem o rc read role
      have spell := subset k mem
      refine ⟨φ o, support k o (fun j => ?_) (discover.literalFallback k spell) read, coord o rc role⟩
      have within : j.val < types.length := nsorts ▸ j.isLt
      simpa only [RS, RT, moduleBlockReads, Function.comp_apply, List.length_map, within, true_and] using
        discover.literalFamily.support k spell j.val within
    apply auxDiscovery_placed (preS := Ws₀.pre) (BS := RS.discB) (BT := RT.discB) (FS := DS) (FT := disc)
      m.env nlevels discover.catalogue (fun h => submission.primary _ _ h)
      (submission.seedReading names.beforeParam) names.beforeParam discover.replacement m.coord
      (congrArg Head.there m.seed) mapDecor (supp _ fun _ h => .inl h) (supp _ fun _ h => .inr h) ?_ aux
    intro hd o rc select role
    refine ⟨?_, coord o rc role⟩
    rcases select with ⟨j, head, rfl⟩ | ⟨miss, rfl⟩
    · exact .inl ⟨j, by simp only [List.getElem?_map, head, Option.map_some], rfl⟩
    · refine .inr ⟨?_, rfl⟩
      intro j mapped
      have lengths : w.primary.length = types.length := by
        obtain ⟨_, _, _, read, _⟩ := aux
        simpa only [List.length_map] using read.length_eq.symm
      have within : j < types.length := by
        have hj := (List.getElem?_eq_some_iff.mp mapped).1
        simpa only [List.length_map, lengths] using hj
      have selected := discover.primarySlot j within
      have same : φ (occ j) = φ o := by
        rw [List.getElem?_map, selected, Option.map_some] at mapped
        exact ResolvedHead.occurrence.inj (Option.some.inj mapped)
      rcases (dsAt.2.2.1 o rc).mp role with ⟨i, rfl, _⟩ | ⟨old, oldAt, _⟩
      · exact miss i.val (discover.primarySlot i.val (nsorts ▸ i.isLt))
      · let i : Fin ι.nsorts := ⟨j, by rwa [nsorts]⟩
        have fresh := (blockFormer_binding binds i).1
        change Wt₀.coord (φ (occ j)) = none at fresh
        rw [same, m.coord _ _ oldAt] at fresh
        cases fresh

/-- X2 for a placed block. The physical inputs identify submitted and installed
operands at their captures, the replacement tests on its run, and the rule
spines. The receiver's world and all staged typings follow from the source
step and the predecessor morphism. -/
theorem block_transported {C : CaptureData Nat} {s₀ s₁ t₀ t₁ : ModuleCut Nat}
    {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E)
    {fullInd : Bool} {occ : Nat → Placement} {ρ : Reloc} {params : Nat} {types : List (SubmittedFormer Nat)}
    {beforeS beforeT afterS afterT : Cells Nat} {rowsS rowsT : List (Nat × RowView Nat)}
    {rankA rankB : Nat → Nat}
    (rows : BlockRecursorsPlaced C s₁ t₁ φ ρ (occ 0) afterS afterT rowsS rowsT types)
    (full : fullInd = true →
      BlockSubmissionPlaced C s₀ t₀ φ ρ occ beforeS beforeT types ∧
      BlockNamesPlaced beforeS beforeT afterS afterT ρ ∧
      RuleInspectionPlaced C s₁ t₁ φ ρ occ afterS afterT rowsS rowsT types rankA rankB)
    (discovery : fullInd = true → ∀ w : DiscoveryAt ResolvedHead Placement,
      (let R := moduleBlockReads C s₀ s₁ occ beforeS params types Ws₀ Ws₁
       ContainerCatalogueAt id R.discB R.hdAt R.rowAt R.rowKey R.rowHead w.containers ∧
       ∃ levels, ReplaceQueueAt w.containers w.primary R.privAt R.litSupport params levels
         List.nil w.seeds w.outss w.registry) →
      ∃ containers scope, ModuleDiscoveryPlaced C s₀ t₀ Wt₀ φ ρ occ params types w containers scope)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {added : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (binds : BindingsExtendT Ws₀ Ws₁ exts added)
    (reflect : ∀ {i} (η : Head Ws₀.ζ (.inductive i)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : ∀ p ∈ added, Wt₀.coord (φ p.1) = none)
    (places : ∀ {p q : Placement × RoleCoord (ζ := Ws₁.ζ)}, p ∈ added → q ∈ added →
      φ p.1 = φ q.1 → p.1 = q.1)
    (source : StepBlockC id fullInd (moduleBlockReads C s₀ s₁ occ beforeS params types Ws₀ Ws₁)
      beforeS afterS rowsS params types) :
    ∃ Wt₁, Ext m exts added Wt₁ ∧ EnvWF Wt₁.E ∧
      StepBlockC id fullInd
        (moduleBlockReads C t₀ t₁ (φ ∘ occ) beforeT params (types.map (SubmittedFormer.reloc ρ)) Wt₀ Wt₁)
        beforeT afterT rowsT params (types.map (SubmittedFormer.reloc ρ)) := by
  obtain ⟨ι, I, sourceSig, sourceEnv, d, ext, blockWF, _, srcBinds, BS, sites, arm⟩ := source
  obtain ⟨Wt₁, wf₁, targetSig, targetEnv, extt, m₁, placed, targetRoles⟩ :=
    blockExtension_placed m sourceSig sourceEnv ρ srcBinds binds reflect vacant places wf blockWF
  let J := inductiveMapHead m.ρ I
  let targetDecor : IndBlockDecor (Wt₀.E.snoc (.inductive J)) .here :=
    indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) d
  have typed := inductiveBlockWF_mapHead m.env blockWF
  have targetStep : HEq (Env.Prefix.step (E₁ := Wt₀.E) (entry := .inductive J) .refl) extt := by
    obtain ⟨_, ζ, _, e, _, _, _, _, _, _⟩ := Wt₁
    dsimp only at targetSig targetEnv
    subst ζ
    have eq := eq_of_heq targetEnv
    subst e
    exact heq_of_eq (envPrefix_eq _ _)
  have lifted := placed.snocHeadRen sourceSig sourceEnv targetSig targetEnv
  refine ⟨Wt₁, ⟨extt, m₁, placed⟩, wf₁, ι, J, targetSig, targetEnv, targetDecor, extt,
    typed, targetStep, targetRoles, ?_⟩
  cases fullInd with
  | false =>
    let cs := fun k => blockCapture C s₁ (occ 0) (ModuleBlockSite.ofRecSite k)
    let ct := fun k => blockCapture C t₁ (φ (occ 0)) (ModuleBlockSite.ofRecSite k)
    obtain ⟨BT, bt, _, refs⟩ :=
      blockTables_placed m m₁ sourceSig sourceEnv targetSig targetEnv lifted cs ct sites
    refine ⟨BT, bt, ?_⟩
    change PositionalIndCorrespAt id Ws₀.E I BS d params types beforeS rowsS afterS at arm
    have ordinal := recursorOrdinal_member arm.nsortsEq
    apply positionalCorresp_placed m.env wf rows.rowCount ?_ ?_ ?_ arm
    · intro i key row found
      obtain ⟨target, atTarget, data⟩ := rows.rows i key row found
      exact ⟨ρ.decl key, target, atTarget, data⟩
    · intro s key row found
      rw [ordinal s] at found
      exact refs (.sig (sortMember ι s)) afterS ρ row.ty (rows.signature _ _ _ found)
    · intro s key row np ni nm nn rules flag owner found kind c rule atRule
      rw [ordinal s] at found
      exact refs (.rhsAll (sortMember ι s) c) afterS ρ rule.rhs
        (rows.rhsAll _ _ _ _ _ _ _ _ _ _ found kind c rule atRule)
  | true =>
    obtain ⟨submission, names, rules⟩ := full rfl
    obtain ⟨w, pres, present, submitted, generated⟩ := arm
    have execution : ∃ containers scope, ModuleDiscoveryPlaced C s₀ t₀ Wt₀ φ ρ occ params types w containers scope := by
      obtain ⟨ps, _, nlevels, ctorF, discF, ctorAt, discAt, aux, _⟩ := submitted.levelsExist
      obtain ⟨psNames, _, _, _, catalogue, _, _, run, _⟩ := aux
      exact discovery rfl w ⟨catalogue, psNames.map .param, run⟩
    obtain ⟨containers, scope, discover⟩ := execution
    obtain ⟨BT, bt, gen⟩ := moduleGeneratedCorresp_placed m wf m₁ sourceSig sourceEnv targetSig targetEnv lifted
      blockWF rows names rules sites generated
    obtain ⟨pres', sub'⟩ := moduleSubmittedCorresp_placed m wf blockWF (Ws₁ := Ws₁)
      (s₁ := s₁) (t₁ := t₁) (targetSig := targetSig) targetRoles submission names discover ⟨present, submitted⟩
    exact ⟨BT, bt, placeDiscovery φ w containers, pres.mapHead (ResolvedHead.map φ), pres', sub', gen⟩

end Leap.ModuleTheory
