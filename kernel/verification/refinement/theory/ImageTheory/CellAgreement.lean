module

public import ImageTheory.CutExt

/-!
# Read agreement of cells: instances

Theory-level instances of `CellsAgreeBelow`, the agreement of an installed capture with a row's cells
on what the row reads. A virtual row's cells encoded from a prefix that lacks a later node agree with
the acquisition's whole tables below a root that does not reach that node, though the two tables
differ (the separating instance of two histories of one acquisition, stated here at the level of the
theory, not as an exhibited startup execution). These are table-level witnesses; the decoder's and
the encoding's evidence for actual cuts is owed. A capture differing at a node the row reads does not
agree, and a node under a retained body identity is read, so a capture-only slot there must agree.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory

/-- From a leaf, paths go nowhere. -/
theorem below_leaf {α : Type} {c : Nat → Option α} {ch : α → List Nat} {root : Nat} {cell : α}
    (h0 : c root = some cell) (hch : ch cell = []) {i : Nat} (h : Below c ch root i) : i = root := by
  induction h with
  | root => rfl
  | @child i j cell' _ hc hj ih =>
    subst ih
    rw [h0] at hc
    cases hc
    rw [hch] at hj
    cases hj

/-- The acquisition's tables: a sort over level `0` at slot `0`, and a later node at slot `1`. -/
def fileCells : Cells Nat :=
  ⟨0, 1, 2, fun _ => none, fun v => if v = 0 then some .zero else none,
    fun i => if i = 0 then some (.sort 0) else if i = 1 then some (.bound 0) else none⟩

/-- A virtual row's cells encoded from a prefix without the later node. -/
def prefixCells : Cells Nat :=
  ⟨0, 1, 1, fun _ => none, fun v => if v = 0 then some .zero else none,
    fun i => if i = 0 then some (.sort 0) else none⟩

/-- `fileCells` with a different node at slot `0`. -/
def wrongCells : Cells Nat :=
  ⟨0, 1, 2, fun _ => none, fun v => if v = 0 then some .zero else none,
    fun i => if i = 0 then some (.bound 0) else if i = 1 then some (.bound 0) else none⟩

/-- An opaque row whose type is at slot `0` and whose retained body identity is at slot `1`. -/
def bodyRow : RowView Nat := ⟨⟨0, [], 0⟩, .opaqueRow, false, false, some (.body 1 false)⟩

theorem prefix_agrees_file :
    CellsAgreeBelow prefixCells fileCells ([0] : List Nat) ([] : List Nat) := by
  refine ⟨fun root hroot i hi => ?_, fun root hroot i cell hi hc u hu v hv => ?_, fun _ h => by cases h⟩
  · simp only [List.mem_singleton] at hroot
    subst hroot
    rw [below_leaf (c := prefixCells.node) (ch := NodeView.children) (cell := NodeView.sort 0) rfl rfl hi]
    rfl
  · simp only [List.mem_singleton] at hroot
    subst hroot
    obtain rfl := below_leaf (c := prefixCells.node) (ch := NodeView.children) (cell := NodeView.sort 0)
      rfl rfl hi
    simp only [prefixCells, ↓reduceIte, Option.some.injEq] at hc
    subst hc
    simp only [NodeView.levels, List.mem_singleton] at hu
    subst hu
    rw [below_leaf (c := prefixCells.level) (ch := LevelView.children) (cell := LevelView.zero) rfl rfl hv]
    rfl

/-- The two tables differ, at the later node. -/
theorem prefix_ne_file : prefixCells ≠ fileCells := fun h => by
  have := congrArg (fun c : Cells Nat => c.node 1) h
  simp [prefixCells, fileCells] at this

/-- A capture differing at a node the row reads does not agree. -/
theorem wrong_disagrees :
    ¬ CellsAgreeBelow fileCells wrongCells ([0] : List Nat) ([] : List Nat) := fun h => by
  have := h.1 0 (List.mem_singleton_self 0) 0 .root
  simp [fileCells, wrongCells] at this

/-- A retained body identity is a root the row reads. -/
theorem bodyRow_roots : RowView.termRoots bodyRow = [0, 1] := rfl

/-- A capture missing the node under a retained body identity does not agree. -/
theorem body_slot_required :
    ¬ CellsAgreeBelow fileCells prefixCells (RowView.termRoots bodyRow) ([] : List Nat) :=
  fun h => by
    have := h.1 1 (by rw [bodyRow_roots]; simp) 1 .root
    simp [fileCells, prefixCells] at this

/-- Agreement follows the numeric slots themselves: the two tables agree below the root `0`, yet a
reading through an index that swaps `0` and `1` would see different cells at the root. This is why
well-formed cuts are stated for identity indexing. -/
theorem swapped_index_differs :
    CellsAgreeBelow prefixCells fileCells ([0] : List Nat) ([] : List Nat) ∧
      prefixCells.node (if (0 : Nat) = 0 then 1 else 0) ≠ fileCells.node (if (0 : Nat) = 0 then 1 else 0) :=
  ⟨prefix_agrees_file, by simp [prefixCells, fileCells]⟩

end Leap.ImageTheory
