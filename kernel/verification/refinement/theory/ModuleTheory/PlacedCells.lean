module

public import ModuleTheory.Placement

/-!
# Composing placements and paths through agreeing cells

Relocations compose, and so do tree and level placements. A path through cells that agree with
another table along its own paths is a path through that table, and conversely.
-/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

/-- `σ` after `ρ`. -/
def Reloc.comp (σ ρ : Reloc) : Reloc :=
  ⟨σ.decl ∘ ρ.decl, σ.name ∘ ρ.name, σ.node ∘ ρ.node, σ.level ∘ ρ.level⟩

theorem LevelView.reloc_comp (σ ρ : Reloc) (lv : LevelView Nat) :
    LevelView.reloc (σ.comp ρ) lv = LevelView.reloc σ (LevelView.reloc ρ lv) := by
  cases lv <;> rfl

theorem NodeView.reloc_comp (σ ρ : Reloc) (cell : NodeView Nat) :
    NodeView.reloc (σ.comp ρ) cell = NodeView.reloc σ (NodeView.reloc ρ cell) := by
  cases cell <;> simp [NodeView.reloc, Reloc.comp, List.map_map]

theorem NodeView.children_reloc (ρ : Reloc) (cell : NodeView Nat) :
    NodeView.children (NodeView.reloc ρ cell) = (NodeView.children cell).map ρ.node := by
  cases cell <;> rfl

theorem NodeView.levels_reloc (ρ : Reloc) (cell : NodeView Nat) :
    NodeView.levels (NodeView.reloc ρ cell) = (NodeView.levels cell).map ρ.level := by
  cases cell <;> rfl

theorem LevelView.children_reloc (ρ : Reloc) (lv : LevelView Nat) :
    LevelView.children (LevelView.reloc ρ lv) = (LevelView.children lv).map ρ.level := by
  cases lv <;> rfl

/-- A level tree placed node by node is reached along the placed paths. -/
theorem LevelsPlaced.below {a b : Cells Nat} {ρ : Reloc} {u : Nat}
    (h : ∀ v lv, Below a.level LevelView.children u v → a.level v = some lv →
      b.level (ρ.level v) = some (LevelView.reloc ρ lv))
    {v : Nat} (hv : Below a.level LevelView.children u v) :
    Below b.level LevelView.children (ρ.level u) (ρ.level v) := by
  induction hv with
  | root => exact .root
  | @child i j lv hi hlv hj ih =>
    refine .child ih (h i lv hi hlv) ?_
    rw [LevelView.children_reloc]
    exact List.mem_map_of_mem hj

/-- A placed term tree is reached along the placed paths. -/
theorem TreePlaced.below {a b : Cells Nat} {ρ : Reloc} {root : Nat} (p : TreePlaced a b ρ root)
    {i : Nat} (hi : Below a.node NodeView.children root i) :
    Below b.node NodeView.children (ρ.node root) (ρ.node i) := by
  induction hi with
  | root => exact .root
  | @child i j cell hi hcell hj ih =>
    refine .child ih (p.node hi hcell) ?_
    rw [NodeView.children_reloc]
    exact List.mem_map_of_mem hj

theorem TreePlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {root : Nat}
    (p : TreePlaced a b ρ root) (q : TreePlaced b c σ (ρ.node root)) :
    TreePlaced a c (σ.comp ρ) root where
  node hi hcell := by
    rw [NodeView.reloc_comp]
    exact q.node (p.below hi) (p.node hi hcell)
  level {i cell u v lv} hi hcell hu hv hlv := by
    rw [LevelView.reloc_comp]
    have hu' : ρ.level u ∈ NodeView.levels (NodeView.reloc ρ cell) := by
      rw [NodeView.levels_reloc]; exact List.mem_map_of_mem hu
    have hv' := LevelsPlaced.below (fun v lv hv hlv => p.level hi hcell hu hv hlv) hv
    exact q.level (p.below hi) (p.node hi hcell) hu' hv' (p.level hi hcell hu hv hlv)

theorem LevelsPlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {root : Nat}
    (p : LevelsPlaced a b ρ root) (q : LevelsPlaced b c σ (ρ.level root)) :
    LevelsPlaced a c (σ.comp ρ) root := by
  intro v lv hv hlv
  rw [LevelView.reloc_comp]
  exact q _ _ (LevelsPlaced.below p hv) (p v lv hv hlv)

/-- The term roots of a placed row are the placed term roots of its source. -/
theorem RowPlaced.termRoots {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) : RowView.termRoots t = (RowView.termRoots s).map ρ.node := by
  unfold RowView.termRoots
  rw [p.ty, p.kind, p.identity]
  rcases s with ⟨_, kind, _, _, identity⟩
  cases kind <;> rcases identity with _ | ⟨_ | _ | _ | _⟩ <;>
    simp [KindView.reloc, IdentityView.reloc, RuleView.reloc, List.map_map, Function.comp_def]

/-- The level roots of a placed row are the placed level roots of its source. -/
theorem RowPlaced.levelRoots {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) : RowView.levelRoots t = (RowView.levelRoots s).map ρ.level := by
  unfold RowView.levelRoots
  rw [p.kind]
  cases s.kind <;> simp [KindView.reloc]

/-- A path through cells that agree with `c` along `c`'s paths is a path through `c`. -/
theorem Below.transfer {α : Type} {c c' : Nat → Option α} {ch : α → List Nat} {root : Nat}
    (agree : ∀ j, Below c ch root j → c' j = c j) {i : Nat} (h : Below c' ch root i) :
    Below c ch root i := by
  induction h with
  | root => exact .root
  | @child i j cell _ hc hj ih => exact .child ih (by rw [← agree i ih]; exact hc) hj

/-- A path through `c` along which `c'` agrees with `c` is a path through `c'`. -/
theorem Below.transfer_fwd {α : Type} {c c' : Nat → Option α} {ch : α → List Nat} {root : Nat}
    (agree : ∀ j, Below c ch root j → c' j = c j) {i : Nat} (h : Below c ch root i) :
    Below c' ch root i := by
  induction h with
  | root => exact .root
  | @child i j cell hb hc hj ih => exact .child ih (by rw [agree i hb]; exact hc) hj

end Leap.ModuleTheory
