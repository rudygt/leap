module

public import ModuleTheory.RulePlacement
public import ModuleTheory.RuleTrees
public import SessionTheory.Decoded

/-! # Placement of typed declaration heads in decoded rule trees -/

@[expose] public section

namespace Leap.SessionTheory

open Leap.EndStatement

variable {H Hd He : Type} {index : H → Nat}

/-- Transport declaration labels with structural levels preserved. -/
def DExpr.mapHead (f : Hd → He) : DExpr Hd → DExpr He
  | .bound i => .bound i
  | .sort u => .sort u
  | .const h us => .const (f h) us
  | .app t a => .app (t.mapHead f) (a.mapHead f)
  | .lam t b => .lam (t.mapHead f) (b.mapHead f)
  | .pi t b => .pi (t.mapHead f) (b.mapHead f)
  | .letE t v b => .letE (t.mapHead f) (v.mapHead f) (b.mapHead f)
  | .proj o i s => .proj (f o) i (s.mapHead f)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

theorem DExpr.mapHead_lift (f : Hd → He) (amount cutoff : Nat) (e : DExpr Hd) :
    (e.lift amount cutoff).mapHead f = (e.mapHead f).lift amount cutoff := by
  induction e generalizing cutoff <;> simp [DExpr.lift, DExpr.mapHead, *]

theorem DExpr.mapHead_instAt (f : Hd → He) (v e : DExpr Hd) (i : Nat) :
    (DExpr.instAt v i e).mapHead f = DExpr.instAt (v.mapHead f) i (e.mapHead f) := by
  induction e generalizing i with
  | bound j =>
    by_cases earlier : j < i
    · simp [DExpr.instAt, DExpr.mapHead, earlier]
    · by_cases same : j = i
      · simp [DExpr.instAt, DExpr.mapHead, same, DExpr.mapHead_lift]
      · simp [DExpr.instAt, DExpr.mapHead, earlier, same]
  | _ => simp [DExpr.instAt, DExpr.mapHead, *]

theorem DExpr.mapHead_instLevels (f : Hd → He) (ps : List Lean.Name) (us : List RawUniv) (e : DExpr Hd) :
    (e.instLevels ps us).mapHead f = (e.mapHead f).instLevels ps us := by
  induction e <;> simp [DExpr.instLevels, DExpr.mapHead, *]

theorem DExpr.spine_mapHead (f : Hd → He) (e : DExpr Hd) :
    (e.mapHead f).spine = (e.spine.1.mapHead f, e.spine.2.map (DExpr.mapHead f)) := by
  induction e with
  | app fn arg ih _ =>
    simp only [DExpr.mapHead, DExpr.spine, ih]
    cases fn.spine with
    | mk head args => simp [List.map_append]
  | _ => rfl

theorem DExpr.mapHead_foldl_app (f : Hd → He) (xs : List (DExpr Hd)) (head : DExpr Hd) :
    (xs.foldl DExpr.app head).mapHead f = (xs.map (DExpr.mapHead f)).foldl DExpr.app (head.mapHead f) := by
  induction xs generalizing head with
  | nil => rfl
  | cons arg rest ih => exact ih (.app head arg)

theorem DExpr.refs_mapHead (f : Hd → He) (test : Nat → Bool) (e : DExpr Hd) (i : Nat) :
    (e.mapHead f).refs test i = e.refs test i := by
  induction e generalizing i <;> simp [DExpr.refs, DExpr.mapHead, *]

theorem DExpr.piDomains_mapHead (f : Hd → He) (n : Nat) (e : DExpr Hd) :
    (e.mapHead f).piDomains n = (e.piDomains n).map (List.map (DExpr.mapHead f)) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => cases e <;> simp [DExpr.piDomains, DExpr.mapHead, ih, Function.comp_def]

theorem DExprDenotes.deterministic {head : H → Hd → Prop} {a : Cells H} {slot : H}
    {t u : DExpr Hd} (unique : ∀ {i x y}, head i x → head i y → x = y)
    (r₁ : DExprDenotes index head a slot t) (r₂ : DExprDenotes index head a slot u) : t = u := by
  have levels : ∀ {ks us vs}, List.Forall₂ (RawUnivTreeDenotes index a) ks us →
      List.Forall₂ (RawUnivTreeDenotes index a) ks vs → us = vs :=
    forall₂_right_eq (R := RawUnivTreeDenotes index a) (fun h₁ h₂ => rawUnivTreeDenotes_det h₁ h₂)
  induction r₁ generalizing u <;> cases r₂ <;> grind only [rawUnivTreeDenotes_det]

theorem decodeTrees_eq_some_iff {head : H → Hd → Prop} {a : Cells H} {hs : List H} {trees : List (DExpr Hd)}
    (unique : ∀ {i x y}, head i x → head i y → x = y) :
    decodeTrees index head a hs = some trees ↔ List.Forall₂ (DExprDenotes index head a) hs trees := by
  classical
  unfold decodeTrees
  split
  · rename_i found
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact found.choose_spec
    · intro h
      exact congrArg some (forall₂_right_eq (R := DExprDenotes index head a) (DExprDenotes.deterministic unique) found.choose_spec h)
  · rename_i missing
    constructor
    · intro h
      cases h
    · intro h
      exact (missing ⟨trees, h⟩).elim

theorem DExprAtLevels.mapHead {ps : List Lean.Name} {x y : DExpr Hd}
    (h : DExprAtLevels ps x y) (f : Hd → He) : DExprAtLevels ps (x.mapHead f) (y.mapHead f) := by
  induction h with
  | bound => exact .bound
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE ih₁ ih₂ ih₃
  | proj _ ih => exact .proj ih
  | natLit => exact .natLit
  | strLit => exact .strLit

end Leap.SessionTheory

namespace Leap.ModuleTheory

open Metalean Leap.EndStatement Leap.SessionTheory

variable {Hd He : Type}

/-- Relocating occupied cells transports their resolved head reading. -/
theorem dExprDenotes_placed {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {f : Hd → He} {sourceHead : Nat → Hd → Prop} {targetHead : Nat → He → Prop}
    (placement : TreePlaced a b ρ root)
    (constName : ∀ {i p us n}, Below a.node NodeView.children root i → a.node i = some (.const p us) →
      sourceHead p n → targetHead (ρ.decl p) (f n))
    (projName : ∀ {i p field arg n}, Below a.node NodeView.children root i → a.node i = some (.proj p field arg) →
      sourceHead p n → targetHead (ρ.decl p) (f n))
    (paramName : ∀ {i cell l j p n}, Below a.node NodeView.children root i → a.node i = some cell →
      l ∈ NodeView.levels cell → Below a.level LevelView.children l j → a.level j = some (.param p) →
      NameDenotes id a.key p n → NameDenotes id b.key (ρ.name p) n)
    {i : Nat} {raw : DExpr Hd} (read : DExprDenotes id sourceHead a i raw)
    (below : Below a.node NodeView.children root i) :
    DExprDenotes id targetHead b (ρ.node i) (raw.mapHead f) := by
  have level {i cell l u} (below : Below a.node NodeView.children root i)
      (atCell : a.node i = some cell) (mem : l ∈ NodeView.levels cell)
      (read : RawUnivTreeDenotes id a l u) : RawUnivTreeDenotes id b (ρ.level l) u :=
    rawUnivTreeDenotes_placed (placement.level below atCell mem)
      (paramName below atCell mem) read .root
  induction read with
  | bound cell => exact .bound (index := id) (placement.node below cell)
  | sort cell read =>
    exact .sort (index := id) (placement.node below cell) (level below cell (by simp [NodeView.levels]) read)
  | @const _ _ ls _ _ cell name read =>
    refine .const (index := id) (placement.node below cell) (constName below cell name) ?_
    have each : ∀ l ∈ ls, ∀ {u}, RawUnivTreeDenotes id a l u → RawUnivTreeDenotes id b (ρ.level l) u :=
      fun l mem {_} read => level below cell (show l ∈ NodeView.levels (.const _ ls) from mem) read
    clear cell name below
    induction read with
    | nil => exact .nil
    | cons rel _ ih =>
      exact .cons (each _ (List.mem_cons_self ..) rel) (ih fun l mem => each l (List.mem_cons_of_mem _ mem))
  | app cell _ _ ih₁ ih₂ =>
    exact .app (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
  | lam cell _ _ ih₁ ih₂ =>
    exact .lam (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
  | pi cell _ _ ih₁ ih₂ =>
    exact .pi (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
  | letE cell _ _ _ ih₁ ih₂ ih₃ =>
    exact .letE (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
      (ih₃ (.child below cell (by simp [NodeView.children])))
  | proj cell name _ ih =>
    exact .proj (index := id) (placement.node below cell) (projName below cell name)
      (ih (.child below cell (by simp [NodeView.children])))
  | natLit cell => exact .natLit (index := id) (placement.node below cell)
  | strLit cell => exact .strLit (index := id) (placement.node below cell)


/-- The selected target handles realize the relocated presentation when their
resolved heads relocate and their structural universe parameters are preserved. -/
theorem treesAtLevelsEq_placed {a b : Cells Nat} {ρ : Reloc} {hs : List Nat}
    {ps : List Lean.Name} {expected : List (DExpr Hd)} {f : Hd → He}
    {sourceHead : Nat → Hd → Prop} {targetHead : Nat → He → Prop}
    (sourceUnique : ∀ {i x y}, sourceHead i x → sourceHead i y → x = y)
    (targetUnique : ∀ {i x y}, targetHead i x → targetHead i y → x = y)
    (place : ∀ i ∈ hs, ∀ {tree}, DExprDenotes id sourceHead a i tree →
      DExprDenotes id targetHead b (ρ.node i) (tree.mapHead f))
    (reads : TreesAtLevelsEq ps (decodeTrees id sourceHead a hs) expected) :
    TreesAtLevelsEq ps (decodeTrees id targetHead b (hs.map ρ.node)) (expected.map (DExpr.mapHead f)) := by
  obtain ⟨decoded, hDecoded, hAgrees⟩ := reads
  have mapped : List.Forall₂ (DExprDenotes id targetHead b) (hs.map ρ.node) (decoded.map (DExpr.mapHead f)) := by
    have read := (decodeTrees_eq_some_iff (head := sourceHead) sourceUnique).mp hDecoded
    clear hDecoded hAgrees
    induction read with
    | nil => exact .nil
    | cons hRead _ ih =>
      exact .cons (place _ (List.mem_cons_self ..) hRead) (ih fun i hi => place i (List.mem_cons_of_mem _ hi))
  refine ⟨decoded.map (DExpr.mapHead f), (decodeTrees_eq_some_iff (head := targetHead) targetUnique).mpr mapped, ?_⟩
  clear hDecoded mapped
  induction hAgrees with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mapHead f) ih

/-- Transport the presentation fixed by the source-field run, independently of
which cell handles are used by any rule. -/
def _root_.Leap.SessionTheory.SourcePresentation.mapHead (f : Hd → He) (pres : SourcePresentation Hd) :
    SourcePresentation He where
  nIhs := pres.nIhs
  targets := pres.targets
  domains j c q := (pres.domains j c q).map (DExpr.mapHead f)
  indices j c q := (pres.indices j c q).map (DExpr.mapHead f)

/-- The placed rule reads its own inspected IH lists against the transported
source presentation and resolves the recursive call at the chosen rule site. -/
theorem presentedRuleRhs_placed {ζs ζt : Sigs} {Es : Env ζs} {Et : Env ζt}
    {ι : IndSig} {Is : Inductive ζs ι} {It : Inductive ζt ι}
    {ds : IndBlockDecor (Es.snoc (.inductive Is)) .here}
    {dt : IndBlockDecor (Et.snoc (.inductive It)) .here}
    {a b : Cells Nat} {ρ : Reloc} {rhs : Nat} {ps : List Nat} {psNames : List Lean.Name}
    {idx : ι.SortIdx} {ctor : Fin (ι.allNctors idx)} {pres : SourcePresentation Hd} {f : Hd → He}
    {sourceHead : Nat → Hd → Prop} {targetHead : Nat → He → Prop} {recS recT : ι.SortIdx → Nat → Prop}
    {sourceRank targetRank : Nat → Nat}
    (perm : dt.ctorPerm = ds.ctorPerm) (placed : TreePlaced a b ρ rhs)
    (occupied : ∀ {i}, Below a.node NodeView.children rhs i → (a.node i).isSome)
    (sourceEarlier : ∀ {i fn x}, a.node i = some (.app fn x) → sourceRank fn < sourceRank i ∧ (a.node fn).isSome)
    (targetEarlier : ∀ {i fn x}, b.node i = some (.app fn x) → targetRank fn < targetRank i)
    (sourceBound : ∀ {i}, Below a.node NodeView.children rhs i → sourceRank i < a.nodeCount)
    (targetBound : ∀ {i}, Below a.node NodeView.children rhs i → targetRank (ρ.node i) < b.nodeCount)
    (sourceUnique : ∀ {i x y}, sourceHead i x → sourceHead i y → x = y)
    (targetUnique : ∀ {i x y}, targetHead i x → targetHead i y → x = y)
    (constHead : ∀ {i n us hd}, Below a.node NodeView.children rhs i → a.node i = some (.const n us) →
      sourceHead n hd → targetHead (ρ.decl n) (f hd))
    (projHead : ∀ {i n field x hd}, Below a.node NodeView.children rhs i → a.node i = some (.proj n field x) →
      sourceHead n hd → targetHead (ρ.decl n) (f hd))
    (paramTree : ∀ {i cell l j p n}, Below a.node NodeView.children rhs i → a.node i = some cell →
      l ∈ NodeView.levels cell → Below a.level LevelView.children l j → a.level j = some (.param p) →
      NameDenotes id a.key p n → NameDenotes id b.key (ρ.name p) n)
    (paramList : ∀ {p n}, p ∈ ps → NameDenotes id a.key p n → NameDenotes id b.key (ρ.name p) n)
    (recHead : ∀ target {i n us}, Below a.node NodeView.children rhs i → a.node i = some (.const n us) →
      recS target n → recT target (ρ.decl n))
    (source : PresentedRuleRhs id ds a sourceHead pres psNames recS ps idx ctor rhs) :
    PresentedRuleRhs id dt b targetHead (pres.mapHead f) psNames recT (ps.map ρ.name) idx ctor (ρ.node rhs) := by
  have trees {roots : List Nat} {expected : List (DExpr Hd)}
      (below : ∀ i ∈ roots, Below a.node NodeView.children rhs i)
      (reads : TreesAtLevelsEq psNames (decodeTrees id sourceHead a roots) expected) :
      TreesAtLevelsEq psNames (decodeTrees id targetHead b (roots.map ρ.node)) (expected.map (DExpr.mapHead f)) :=
    treesAtLevelsEq_placed (sourceHead := sourceHead) (targetHead := targetHead) sourceUnique targetUnique
      (fun i hi {_} read => dExprDenotes_placed (sourceHead := sourceHead) (targetHead := targetHead)
        (f := f) placed constHead projHead paramTree read (below i hi)) reads
  exact orientedRuleRhsWith_placed perm placed occupied sourceEarlier targetEarlier sourceBound targetBound
    (fun _ _ below reads => trees below reads) (fun _ _ below reads => trees below reads) recHead
    (fun below cell mem param inList ⟨nm, hn, hn'⟩ =>
      ⟨nm, paramTree below cell mem .root param hn, paramList inList hn'⟩) source

end Leap.ModuleTheory
