module

public import SessionTheory.Reading

/-! # Relocating the cells reachable from a section operand -/

@[expose] public section

namespace Leap.ModuleTheory

open Metalean Leap.SessionTheory

/-- Declaration references follow installed occurrences. Structural names follow interning. -/
structure Reloc where
  decl : Nat → Nat
  name : Nat → Nat
  node : Nat → Nat
  level : Nat → Nat

def LevelView.reloc (ρ : Reloc) : LevelView Nat → LevelView Nat
  | .zero => .zero
  | .param n => .param (ρ.name n)
  | .succ u => .succ (ρ.level u)
  | .max u v => .max (ρ.level u) (ρ.level v)
  | .imax u v => .imax (ρ.level u) (ρ.level v)

def NodeView.reloc (ρ : Reloc) : NodeView Nat → NodeView Nat
  | .bound i => .bound i
  | .free f => .free f
  | .sort u => .sort (ρ.level u)
  | .const n us => .const (ρ.decl n) (us.map ρ.level)
  | .app f a => .app (ρ.node f) (ρ.node a)
  | .lam d b => .lam (ρ.node d) (ρ.node b)
  | .pi d b => .pi (ρ.node d) (ρ.node b)
  | .letE t v b => .letE (ρ.node t) (ρ.node v) (ρ.node b)
  | .proj n i s => .proj (ρ.decl n) i (ρ.node s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def LevelView.children : LevelView Nat → List Nat
  | .zero | .param _ => []
  | .succ u => [u]
  | .max u v | .imax u v => [u, v]

def NodeView.children : NodeView Nat → List Nat
  | .app f a => [f, a]
  | .lam d b | .pi d b => [d, b]
  | .letE t v b => [t, v, b]
  | .proj _ _ s => [s]
  | _ => []

def NodeView.levels : NodeView Nat → List Nat
  | .sort l => [l]
  | .const _ us => us
  | _ => []

inductive Below {α : Type} (cells : Nat → Option α) (children : α → List Nat) (root : Nat) :
    Nat → Prop where
  | root : Below cells children root root
  | child {i j : Nat} {cell : α} : Below cells children root i →
      cells i = some cell → j ∈ children cell → Below cells children root j

structure TreePlaced (a b : Cells Nat) (ρ : Reloc) (root : Nat) : Prop where
  node : ∀ {i cell}, Below a.node NodeView.children root i → a.node i = some cell →
    b.node (ρ.node i) = some (NodeView.reloc ρ cell)
  level : ∀ {i cell u v lv}, Below a.node NodeView.children root i → a.node i = some cell →
    u ∈ NodeView.levels cell → Below a.level LevelView.children u v → a.level v = some lv →
    b.level (ρ.level v) = some (LevelView.reloc ρ lv)

def RuleView.reloc (ρ : Reloc) (rule : RuleView Nat) : RuleView Nat :=
  ⟨ρ.decl rule.ctor, rule.nfields, ρ.node rule.rhs⟩

def KindView.reloc (ρ : Reloc) : KindView Nat → KindView Nat
  | .axiomRow => .axiomRow
  | .definition value hints => .definition (ρ.node value) hints
  | .opaqueRow => .opaqueRow
  | .former params indices ctors recursive reflexive nested all result index =>
      .former params indices (ctors.map ρ.decl) recursive reflexive nested (all.map ρ.decl)
        (ρ.level result) (ρ.level index)
  | .ctor parent params fields => .ctor (ρ.decl parent) params fields
  | .recursor params indices motives minors rules k parent =>
      .recursor params indices motives minors (rules.map (RuleView.reloc ρ)) k (ρ.decl parent)
  | .quotient tag => .quotient tag

def IdentityView.reloc (ρ : Reloc) : IdentityView Nat → IdentityView Nat
  | .body v tag => .body (ρ.node v) tag
  | .theoremHash fingerprint => .theoremHash fingerprint
  | .former params indices ctors all nested recursive reflexive unsafeFlag =>
      .former params indices (ctors.map ρ.decl) (all.map ρ.decl) nested recursive reflexive unsafeFlag
  | .ctor parent params fields unsafeFlag => .ctor (ρ.decl parent) params fields unsafeFlag

def RowView.termRoots (row : RowView Nat) : List Nat :=
  let kindRoots := match row.kind with
    | .definition value _ => [value]
    | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
    | _ => []
  let identityRoots := match row.identity with
    | some (.body v _) => [v]
    | _ => []
  row.ty :: kindRoots ++ identityRoots

/-- The level roots a row stores outside its term trees: a former's result and index levels. -/
def RowView.levelRoots (row : RowView Nat) : List Nat :=
  match row.kind with
  | .former _ _ _ _ _ _ _ result index => [result, index]
  | _ => []

/-- The level tree under `root` is placed constructor by constructor. -/
def LevelsPlaced (a b : Cells Nat) (ρ : Reloc) (root : Nat) : Prop :=
  ∀ v lv, Below a.level LevelView.children root v → a.level v = some lv →
    b.level (ρ.level v) = some (LevelView.reloc ρ lv)

structure RowPlaced (a b : Cells Nat) (ρ : Reloc) (source target : RowView Nat) : Prop where
  name : target.name = ρ.decl source.name
  params : target.params = source.params.map ρ.name
  ty : target.ty = ρ.node source.ty
  kind : target.kind = KindView.reloc ρ source.kind
  unsafeFlag : target.unsafeFlag = source.unsafeFlag
  partialFlag : target.partialFlag = source.partialFlag
  identity : target.identity = source.identity.map (IdentityView.reloc ρ)
  trees : ∀ root ∈ RowView.termRoots source, TreePlaced a b ρ root
  levels : ∀ root ∈ RowView.levelRoots source, LevelsPlaced a b ρ root

private def castRawLevel {n m : Nat} (h : n = m) (u : RawLevel n) : RawLevel m :=
  h ▸ u

@[simp] private theorem castRawLevel_zero {n m : Nat} (h : n = m) :
    castRawLevel h .zero = .zero := by cases h; rfl

@[simp] private theorem castRawLevel_param {n m : Nat} (h : n = m) (i : Fin n) :
    castRawLevel h (.param i) = .param (i.cast h) := by cases h; rfl

@[simp] private theorem castRawLevel_succ {n m : Nat} (h : n = m) (u : RawLevel n) :
    castRawLevel h (.succ u) = .succ (castRawLevel h u) := by cases h; rfl

@[simp] private theorem castRawLevel_max {n m : Nat} (h : n = m) (u v : RawLevel n) :
    castRawLevel h (.max u v) = .max (castRawLevel h u) (castRawLevel h v) := by cases h; rfl

@[simp] private theorem castRawLevel_imax {n m : Nat} (h : n = m) (u v : RawLevel n) :
    castRawLevel h (.imax u v) = .imax (castRawLevel h u) (castRawLevel h v) := by cases h; rfl

private theorem castLevel_quot {n m : Nat} (h : n = m) (u : RawLevel n) :
    cast (congrArg Level h) ⟦u⟧ = ⟦castRawLevel h u⟧ := by cases h; rfl

private theorem rawUnivDenotes_placed {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    (hCells : ∀ {l lv}, Below a.level LevelView.children root l → a.level l = some lv →
      b.level (ρ.level l) = some (LevelView.reloc ρ lv))
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {l : Nat} {u : RawLevel ps.length}
    (h : RawUnivDenotes id a.level ps hn l u) (hBelow : Below a.level LevelView.children root l) :
    RawUnivDenotes id b.level (ps.map ρ.name) hm (ρ.level l)
      (castRawLevel (List.length_map _).symm u) := by
  induction h with
  | zero cell =>
    rw [castRawLevel_zero]
    exact .zero (hCells hBelow cell)
  | param cell value =>
    rw [castRawLevel_param]
    exact .param (hCells hBelow cell)
      (by simpa only [Fin.getElem_fin, List.getElem_map, Fin.val_cast] using congrArg ρ.name value)
  | succ cell _ ih =>
    rw [castRawLevel_succ]
    exact .succ (hCells hBelow cell) (ih (.child hBelow cell (by simp [LevelView.children])))
  | max cell _ _ ihL ihR =>
    rw [castRawLevel_max]
    exact .max (hCells hBelow cell)
      (ihL (.child hBelow cell (by simp [LevelView.children])))
      (ihR (.child hBelow cell (by simp [LevelView.children])))
  | imax cell _ _ ihL ihR =>
    rw [castRawLevel_imax]
    exact .imax (hCells hBelow cell)
      (ihL (.child hBelow cell (by simp [LevelView.children])))
      (ihR (.child hBelow cell (by simp [LevelView.children])))

theorem univDenotes_placed {a b : Cells Nat} {ρ : Reloc} {root i : Nat} {cell : NodeView Nat}
    (placed : TreePlaced a b ρ root) (below : Below a.node NodeView.children root i)
    (read : a.node i = some cell) {l : Nat} (mem : l ∈ NodeView.levels cell)
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {u : Level ps.length} (h : UnivDenotes id a.level ps hn l u) :
    UnivDenotes id b.level (ps.map ρ.name) hm (ρ.level l)
      (cast (congrArg Level (List.length_map _).symm) u) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨_, rawUnivDenotes_placed (placed.level below read mem) hm hr .root, castLevel_quot _ _⟩

end Leap.ModuleTheory
