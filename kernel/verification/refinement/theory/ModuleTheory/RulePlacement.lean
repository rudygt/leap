module

public import ModuleTheory.Placement
public import SessionTheory.Block

/-! # The binder and application paths of a relocated recursor rule -/

@[expose] public section

namespace Leap.ModuleTheory

open Metalean Leap.EndStatement Leap.SessionTheory

theorem peelLams_placed {a b : Cells Nat} {ρ : Reloc} {root : Nat} (placed : TreePlaced a b ρ root)
    {e n : Nat} {domains : List Nat} {body : Nat}
    (below : Below a.node NodeView.children root e)
    (read : peelRawLamsWithDoms id a.node n e = some (domains, body)) :
    peelRawLamsWithDoms id b.node n (ρ.node e) = some (domains.map ρ.node, ρ.node body) ∧
      Below a.node NodeView.children root body ∧
      ∀ d ∈ domains, Below a.node NodeView.children root d := by
  induction n generalizing e body domains with
  | zero =>
    simp only [peelRawLamsWithDoms, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨rfl, below, by simp⟩
  | succ n ih =>
    simp only [peelRawLamsWithDoms, id_eq] at read
    split at read
    · rename_i d sub hCell
      obtain ⟨⟨tail, last⟩, hTail, pair⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      have subBelow : Below a.node NodeView.children root sub :=
        .child below hCell (by simp [NodeView.children])
      obtain ⟨next, lastBelow, tailBelow⟩ := ih subBelow hTail
      refine ⟨?_, lastBelow, ?_⟩
      · have placedCell := placed.node below hCell
        simp only [NodeView.reloc] at placedCell
        simp only [peelRawLamsWithDoms, id_eq, placedCell, next, Option.map_some, List.map_cons]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .child below hCell (by simp [NodeView.children])
        · exact tailBelow x hx
    · cases read

/-- A maximal application spine ending at a concrete non-application cell. -/
inductive AppSpineAt (nodes : Nat → Option (NodeView Nat)) : Nat → Nat → List Nat → Prop where
  | head {e : Nat} {cell : NodeView Nat} : nodes e = some cell →
      (∀ f a, cell ≠ .app f a) → AppSpineAt nodes e e List.nil
  | app {e f a head : Nat} {args : List Nat} : nodes e = some (.app f a) →
      AppSpineAt nodes f head args → AppSpineAt nodes e head (args ++ [a])

theorem AppSpineAt.placed {a b : Cells Nat} {ρ : Reloc} {root : Nat} (placement : TreePlaced a b ρ root)
    {e head : Nat} {args : List Nat} (source : AppSpineAt a.node e head args)
    (below : Below a.node NodeView.children root e) :
    AppSpineAt b.node (ρ.node e) (ρ.node head) (args.map ρ.node) ∧
      Below a.node NodeView.children root head ∧
      ∀ arg ∈ args, Below a.node NodeView.children root arg := by
  induction source with
  | @head _ cell atCell notApp =>
    refine ⟨.head (placement.node below atCell) ?_, below, by simp⟩
    intro f a equal
    cases cell <;> simp_all [NodeView.reloc]
  | app atCell _ ih =>
    obtain ⟨target, headBelow, argsBelow⟩ := ih (.child below atCell (by simp [NodeView.children]))
    rw [List.map_append]
    refine ⟨.app (placement.node below atCell) target, headBelow, ?_⟩
    intro arg takes
    rcases List.mem_append.mp takes with earlier | last
    · exact argsBelow arg earlier
    · obtain rfl := List.mem_singleton.mp last
      exact .child below atCell (by simp [NodeView.children])

theorem AppSpineAt.rawAppSpine {nodes : Nat → Option (NodeView Nat)}
    {e head : Nat} {args : List Nat} (spine : AppSpineAt nodes e head args)
    (fuel : Nat) (enough : args.length < fuel) :
    rawAppSpine id nodes fuel e = (head, args) := by
  induction spine generalizing fuel with
  | head atCell notApp =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [Leap.SessionTheory.rawAppSpine, id_eq, atCell]
      split
      · rename_i f a h
        exact (notApp f a (Option.some.inj h)).elim
      · rfl
  | app atCell _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have prior := ih fuel (by simp only [List.length_append, List.length_singleton] at enough; omega)
      simp [Leap.SessionTheory.rawAppSpine, atCell, prior]

theorem AppSpineAt.length_le {nodes : Nat → Option (NodeView Nat)} {rank : Nat → Nat}
    {e head : Nat} {args : List Nat} (spine : AppSpineAt nodes e head args)
    (earlier : ∀ {i f x}, nodes i = some (.app f x) → rank f < rank i) :
    args.length ≤ rank e := by
  induction spine with
  | head => simp
  | app atCell _ ih =>
    have child := earlier atCell
    simp only [List.length_append, List.length_singleton]
    omega

/-- An occupied node whose function operands are occupied and have smaller ranks has a full application spine. -/
theorem appSpineAt_of_earlier {nodes : Nat → Option (NodeView Nat)} {rank : Nat → Nat}
    (earlier : ∀ {i f x}, nodes i = some (.app f x) → rank f < rank i ∧ (nodes f).isSome)
    {e : Nat} (occupied : (nodes e).isSome) :
    ∃ head args, AppSpineAt nodes e head args := by
  induction e using (measure rank).wf.induction with
  | h e ih =>
    obtain ⟨cell, atCell⟩ := Option.isSome_iff_exists.mp occupied
    by_cases isApp : ∃ f x, cell = .app f x
    · obtain ⟨f, x, rfl⟩ := isApp
      obtain ⟨lt, hf⟩ := earlier atCell
      obtain ⟨head, args, spine⟩ := ih f lt hf
      exact ⟨head, args ++ [x], .app atCell spine⟩
    · exact ⟨e, [], .head atCell (fun f x same => isApp ⟨f, x, same⟩)⟩

theorem rawAppSpine_placed {a b : Cells Nat} {ρ : Reloc} {root e head : Nat}
    {sourceRank targetRank : Nat → Nat} {args : List Nat} (placed : TreePlaced a b ρ root)
    (below : Below a.node NodeView.children root e)
    (occupied : (a.node e).isSome)
    (sourceEarlier : ∀ {i f x}, a.node i = some (.app f x) → sourceRank f < sourceRank i ∧ (a.node f).isSome)
    (targetEarlier : ∀ {i f x}, b.node i = some (.app f x) → targetRank f < targetRank i)
    (sourceBound : sourceRank e < a.nodeCount) (targetBound : targetRank (ρ.node e) < b.nodeCount)
    (read : rawAppSpine id a.node a.nodeCount e = (head, args)) :
    rawAppSpine id b.node b.nodeCount (ρ.node e) = (ρ.node head, args.map ρ.node) ∧
      Below a.node NodeView.children root head ∧
      ∀ arg ∈ args, Below a.node NodeView.children root arg := by
  obtain ⟨_, _, spine⟩ := appSpineAt_of_earlier sourceEarlier occupied
  have sourceSize := spine.length_le (fun h => (sourceEarlier h).1)
  have same := (spine.rawAppSpine a.nodeCount (sourceSize.trans_lt sourceBound)).symm.trans read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨target, headBelow, argsBelow⟩ := spine.placed placed below
  have targetSize := target.length_le targetEarlier
  exact ⟨target.rawAppSpine b.nodeCount (targetSize.trans_lt targetBound), headBelow, argsBelow⟩

/-- Transport the successful inspection along the rule's cell relocation. The
three supplied judgments are transported only at operands inspected by the rule. -/
theorem orientedRuleRhsWith_placed {ζs ζt : Sigs} {Es : Env ζs} {Et : Env ζt}
    {ι : IndSig} {Is : Inductive ζs ι} {It : Inductive ζt ι}
    {ds : IndBlockDecor (Es.snoc (.inductive Is)) .here}
    {dt : IndBlockDecor (Et.snoc (.inductive It)) .here}
    {a b : Cells Nat} {ρ : Reloc} {rhs : Nat} {ps : List Nat}
    {idx : ι.SortIdx} {ctor : Fin (ι.allNctors idx)}
    {domainsS indicesS domainsT indicesT : Fin (ι.allCtorNIhs idx ctor) → List Nat → Prop}
    {recS recT : ι.SortIdx → Nat → Prop}
    {sourceRank targetRank : Nat → Nat}
    (perm : dt.ctorPerm = ds.ctorPerm) (placed : TreePlaced a b ρ rhs)
    (occupied : ∀ {i}, Below a.node NodeView.children rhs i → (a.node i).isSome)
    (sourceEarlier : ∀ {i f x}, a.node i = some (.app f x) → sourceRank f < sourceRank i ∧ (a.node f).isSome)
    (targetEarlier : ∀ {i f x}, b.node i = some (.app f x) → targetRank f < targetRank i)
    (sourceBound : ∀ {i}, Below a.node NodeView.children rhs i → sourceRank i < a.nodeCount)
    (targetBound : ∀ {i}, Below a.node NodeView.children rhs i → targetRank (ρ.node i) < b.nodeCount)
    (domains : ∀ q roots, (∀ i ∈ roots, Below a.node NodeView.children rhs i) →
      domainsS q roots → domainsT q (roots.map ρ.node))
    (indices : ∀ q roots, (∀ i ∈ roots, Below a.node NodeView.children rhs i) →
      indicesS q roots → indicesT q (roots.map ρ.node))
    (recHead : ∀ target {i n us}, Below a.node NodeView.children rhs i → a.node i = some (.const n us) →
      recS target n → recT target (ρ.decl n))
    (paramName : ∀ {i n us l p p'}, Below a.node NodeView.children rhs i → a.node i = some (.const n us) →
      l ∈ us → a.level l = some (.param p) → p' ∈ ps → NameHandleEq id a.key a.key p p' →
      NameHandleEq id b.key b.key (ρ.name p) (ρ.name p'))
    (source : OrientedRuleRhsWith id ds a ps idx ctor domainsS indicesS recS rhs) :
    OrientedRuleRhsWith id dt b (ps.map ρ.name) idx ctor domainsT indicesT recT (ρ.node rhs) := by
  have spine {e head args} (below : Below a.node NodeView.children rhs e)
      (read : rawAppSpine id a.node a.nodeCount e = (head, args)) :=
    rawAppSpine_placed placed below (occupied below) sourceEarlier targetEarlier
      (sourceBound below) (targetBound below) read
  have mapIndex {xs : List Nat} {j x : Nat} (f : Nat → Nat) (atIndex : xs[j]? = some x) :
      (xs.map f)[j]? = some (f x) := by
    rw [List.getElem?_map, atIndex]
    rfl
  have mappedBound {i k} (below : Below a.node NodeView.children rhs i) (cell : a.node i = some (.bound k)) :
      b.node (ρ.node i) = some (.bound k) := placed.node below cell
  have sameIh (q : Fin (ι.allCtorNIhs idx ctor)) :
      publicIhCoreIdx dt idx ctor q = publicIhCoreIdx ds idx ctor q := by
    simp only [publicIhCoreIdx, publicIhOrder, perm]
  unfold OrientedRuleRhsWith at source ⊢
  dsimp only at source ⊢
  obtain ⟨outerDoms, body, peel, checked⟩ := source
  obtain ⟨peelT, bodyBelow, _⟩ := peelLams_placed placed .root peel
  refine ⟨outerDoms.map ρ.node, ρ.node body, peelT, ?_⟩
  generalize bodySpine : rawAppSpine id a.node a.nodeCount body = bs at checked
  obtain ⟨head, args⟩ := bs
  obtain ⟨spineT, headBelow, argsBelow⟩ := spine bodyBelow bodySpine
  rw [spineT]
  dsimp only at checked ⊢
  obtain ⟨⟨idxVal, minorCell, minorIndex⟩, argsLen, fields, ihs⟩ := checked
  refine ⟨⟨idxVal, mappedBound headBelow minorCell, minorIndex⟩, by simpa using argsLen, ?_, ?_⟩
  · intro k
    obtain ⟨field, deBruijn, selected, hField, hIdx⟩ := fields k
    exact ⟨ρ.node field, deBruijn, mapIndex ρ.node selected,
      mappedBound (argsBelow field (List.mem_of_getElem? selected)) hField, hIdx⟩
  · intro q
    have ih := ihs q
    rw [sameIh q, perm]
    obtain ⟨ihNode, ihDoms, ihBody, ihSelected, ihPeel, hDoms, ihRest⟩ := ih
    have ihBelow := argsBelow ihNode (List.mem_of_getElem? ihSelected)
    obtain ⟨ihPeelT, ihBodyBelow, ihDomsBelow⟩ := peelLams_placed placed ihBelow ihPeel
    refine ⟨ρ.node ihNode, ihDoms.map ρ.node, ρ.node ihBody, mapIndex ρ.node ihSelected, ihPeelT,
      domains q ihDoms ihDomsBelow hDoms, ?_⟩
    generalize ihSpine : rawAppSpine id a.node a.nodeCount ihBody = rs at ihRest
    obtain ⟨rHead, rArgs⟩ := rs
    obtain ⟨rSpineT, rHeadBelow, rArgsBelow⟩ := spine ihBodyBelow ihSpine
    rw [rSpineT]
    dsimp only at ihRest ⊢
    obtain ⟨⟨rName, us, rCell, rIsRec, usLen, hLevels⟩, rArgsLen, rFixed, hIndices, hMajor⟩ := ihRest
    refine ⟨⟨ρ.decl rName, us.map ρ.level, placed.node rHeadBelow rCell,
      recHead _ rHeadBelow rCell rIsRec, by simpa using usLen, ?_⟩,
      by simpa using rArgsLen, ?_, ?_, ?_⟩
    · intro j
      let j' : Fin ps.length := j.cast (List.length_map _)
      obtain ⟨level, parameter, hLevel, hParam, hName⟩ := hLevels j'
      have memLevel := List.mem_of_getElem? hLevel
      have levelT := placed.level rHeadBelow rCell
        (show level ∈ NodeView.levels (.const rName us) from memLevel) .root hParam
      have paramT := paramName rHeadBelow rCell memLevel hParam (List.getElem_mem (n := j'.val) j'.isLt) hName
      exact ⟨ρ.level level, ρ.name parameter, mapIndex ρ.level hLevel, levelT, by simpa [j'] using paramT⟩
    · intro j
      obtain ⟨arg, deBruijn, hArg, hBound, hIdx⟩ := rFixed j
      exact ⟨ρ.node arg, deBruijn, mapIndex ρ.node hArg,
        mappedBound (rArgsBelow arg (List.mem_of_getElem? hArg)) hBound, hIdx⟩
    · rw [← List.map_drop, ← List.map_take]
      apply indices q _ _ hIndices
      intro i hi
      exact rArgsBelow i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
    · obtain ⟨major, hMajorArg, hMajorSpine⟩ := hMajor
      have majorBelow := rArgsBelow major (List.mem_of_getElem? hMajorArg)
      refine ⟨ρ.node major, mapIndex ρ.node hMajorArg, ?_⟩
      generalize majSpine : rawAppSpine id a.node a.nodeCount major = ms at hMajorSpine
      obtain ⟨mHead, mArgs⟩ := ms
      obtain ⟨mSpineT, mHeadBelow, mArgsBelow⟩ := spine majorBelow majSpine
      rw [mSpineT]
      dsimp only at hMajorSpine ⊢
      obtain ⟨⟨deBruijn, mCell, mIdx⟩, mLen, mFields⟩ := hMajorSpine
      refine ⟨⟨deBruijn, mappedBound mHeadBelow mCell, mIdx⟩, by simpa using mLen, ?_⟩
      intro x
      obtain ⟨arg, value, hArg, hCell, atBound⟩ := mFields x
      exact ⟨ρ.node arg, value, mapIndex ρ.node hArg,
        mappedBound (mArgsBelow arg (List.mem_of_getElem? hArg)) hCell, atBound⟩

private theorem univTreeEq_refl_of_earlier {a : Cells Nat} {rank : Nat → Nat}
    (earlier : ∀ {i cell}, a.level i = some cell → ∀ j ∈ LevelView.children cell,
      rank j < rank i ∧ (a.level j).isSome)
    (paramName : ∀ {i p}, a.level i = some (.param p) → ∃ nm, NameDenotes id a.key p nm)
    {i : Nat} (occupied : (a.level i).isSome) : UnivTreeEq id a a i i := by
  induction i using (measure rank).wf.induction with
  | h i ih =>
    obtain ⟨cell, atCell⟩ := Option.isSome_iff_exists.mp occupied
    have children : ∀ j ∈ LevelView.children cell, UnivTreeEq id a a j j := fun j hj =>
      let ⟨lt, hasCell⟩ := earlier atCell j hj
      ih j lt hasCell
    cases cell with
    | zero => exact .zero atCell atCell
    | param p =>
      obtain ⟨nm, name⟩ := paramName atCell
      exact .param atCell atCell ⟨nm, name, name⟩
    | succ x => exact .succ atCell atCell (children x (by simp [LevelView.children]))
    | max x y =>
      exact .max atCell atCell (children x (by simp [LevelView.children]))
        (children y (by simp [LevelView.children]))
    | imax x y =>
      exact .imax atCell atCell (children x (by simp [LevelView.children]))
        (children y (by simp [LevelView.children]))

theorem exprTreeEq_refl_of_earlier {a : Cells Nat} {nodeRank levelRank : Nat → Nat}
    (earlier : ∀ {i cell}, a.node i = some cell → ∀ j ∈ NodeView.children cell,
      nodeRank j < nodeRank i ∧ (a.node j).isSome)
    (levelEarlier : ∀ {i cell}, a.level i = some cell → ∀ j ∈ LevelView.children cell,
      levelRank j < levelRank i ∧ (a.level j).isSome)
    (levelOperand : ∀ {i cell}, a.node i = some cell → ∀ l ∈ NodeView.levels cell, (a.level l).isSome)
    (paramName : ∀ {i p}, a.level i = some (.param p) → ∃ nm, NameDenotes id a.key p nm)
    (constName : ∀ {i name ls}, a.node i = some (.const name ls) → ∃ nm, NameDenotes id a.key name nm)
    (projName : ∀ {i name field subject}, a.node i = some (.proj name field subject) →
      ∃ nm, NameDenotes id a.key name nm)
    {i : Nat} (occupied : (a.node i).isSome) : ExprTreeEq id a a i i := by
  induction i using (measure nodeRank).wf.induction with
  | h i ih =>
    obtain ⟨cell, atCell⟩ := Option.isSome_iff_exists.mp occupied
    have children : ∀ j ∈ NodeView.children cell, ExprTreeEq id a a j j := fun j hj =>
      let ⟨lt, hasCell⟩ := earlier atCell j hj
      ih j lt hasCell
    have levels : ∀ l ∈ NodeView.levels cell, UnivTreeEq id a a l l := fun l hl =>
      univTreeEq_refl_of_earlier levelEarlier paramName (levelOperand atCell l hl)
    cases cell with
    | bound n => exact .bound atCell atCell
    | free n => exact .free atCell atCell
    | sort l => exact .sort atCell atCell (levels l (by simp [NodeView.levels]))
    | const h ls =>
      obtain ⟨nm, name⟩ := constName atCell
      exact .const atCell atCell ⟨nm, name, name⟩ (List.forall₂_same.mpr levels)
    | app f x =>
      exact .app atCell atCell (children f (by simp [NodeView.children]))
        (children x (by simp [NodeView.children]))
    | lam d b =>
      exact .lam atCell atCell (children d (by simp [NodeView.children]))
        (children b (by simp [NodeView.children]))
    | pi d b =>
      exact .pi atCell atCell (children d (by simp [NodeView.children]))
        (children b (by simp [NodeView.children]))
    | letE t v b =>
      exact .letE atCell atCell (children t (by simp [NodeView.children]))
        (children v (by simp [NodeView.children])) (children b (by simp [NodeView.children]))
    | proj h j x =>
      obtain ⟨nm, name⟩ := projName atCell
      exact .proj atCell atCell ⟨nm, name, name⟩ (children x (by simp [NodeView.children]))
    | natLit n => exact .natLit atCell atCell
    | strLit s => exact .strLit atCell atCell

end Leap.ModuleTheory
