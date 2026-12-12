import Layered.Check.RawReaders

/-!
# Literal Support of the Monotonic Dependency Walk (`parse.rs`)

The monotonic walk marks a node in the stream memo when it pushes it, and checks a popped node's literal: a natural
literal's support names are spelled, a string literal's string package is found. So once nothing is pending, a node
the walk marks has its literals' support spelled below it, provided the nodes it found marked already had.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The literal support names a node needs spelled. -/
def LitSpelled (ev : env.Environment) : expr_ast.Node → Prop
  | .Nat _ => ∀ nm ∈ natLitNames, Spelled ev nm
  | .Str _ => ∀ nm ∈ strLitNames, Spelled ev nm
  | _ => True

/-- A node with no children that is not a literal. -/
def QuietLeaf (nodes : Nat → Option expr_ast.Node) (e : U32) : Prop :=
  ∃ x, nodes e.val = some x ∧ nodeChildren x = ([]) ∧ (∀ k, x ≠ .Nat k) ∧ (∀ s, x ≠ .Str s) ∧ nodeConsts x = ([])

/-- The literal receipts of a monotonic walk over the worklist `todo`: each node the stream memo marks is marked by
`M0`, still pending in `todo`, or has its literal support spelled and all its children marked. -/
def ForPending (ev : env.Environment) (nodes : Nat → Option expr_ast.Node) (M0 : U32 → Prop) (a : parse.Input)
    (todo : List U32) : Prop :=
  (a.string_package = true → ∀ nm ∈ strLitNames, Spelled ev nm) ∧
  ∀ u, MarkedS a.stream_memo u → M0 u ∨ u ∈ todo ∨ ∃ x, nodes u.val = some x ∧ LitSpelled ev x ∧
    ∀ c ∈ nodeChildren x, MarkedS a.stream_memo c

theorem walk_lit {a b : parse.Input} {x : expr_ast.Node} (tables : NameTablesOK a.env)
    (cached : a.string_package = true → ∀ nm ∈ strLitNames, Spelled a.env nm) (step : WalkLiteral a b x) :
    LitSpelled a.env x ∧ (b.string_package = true → ∀ nm ∈ strLitNames, Spelled a.env nm) := by
  cases x with
  | Nat _ => exact ⟨nat_dependencies_spelled tables step.2, fun h => cached (step.1 ▸ h)⟩
  | Str _ =>
    obtain ⟨c, call, flag⟩ := step
    have result := string_support_spelled tables cached call
    exact ⟨result, fun _ => result⟩
  | _ => exact ⟨trivial, fun h => cached (step ▸ h)⟩

/-- The monotonic walk (`parse.rs`) keeps its literal receipts and leaves nothing pending. -/
theorem dep_mono_loop_literals {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (s0 : parse.Input) (hnt : NameTablesOK s0.env) (M0 : U32 → Prop)
    (todo : alloc.vec.Vec U32) (self : parse.Input)
    (h : parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok out) (hok : out.1 = .Ok ())
    (hwf : TermStoreWF self.t.scope) (ht : self.t = s0.t) (he : self.env = s0.env)
    (hp : ForPending s0.env (termCell s0.t.scope) M0 self todo.val) :
    ForPending s0.env (termCell s0.t.scope) M0 out.2.1 ([]) := by
  sorry

/-- With nothing pending, a literal below a marked node has its support spelled, given the same for the nodes
marked by `M0`. -/
theorem ForPending.memo {ev : env.Environment} {nodes : Nat → Option expr_ast.Node} {M0 : U32 → Prop}
    {a : parse.Input} (hp : ForPending ev nodes M0 a ([]))
    (hold : ∀ m nm, M0 m → LiteralAt nodes m nm → Spelled ev nm) {r : U32} {nm : Lean.Name}
    (hm : MarkedS a.stream_memo r) (hl : LiteralAt nodes r nm) : Spelled ev nm := by
  sorry

/-- A quiet leaf has no literal below it. -/
theorem QuietLeaf.no_literal {nodes : Nat → Option expr_ast.Node} {r : U32} (hq : QuietLeaf nodes r) (nm : Lean.Name) :
    ¬ LiteralAt nodes r nm := by
  rintro ⟨e, below, needs⟩
  obtain ⟨y, hy, hch, hn, hs, -⟩ := hq
  have he : e = r := by
    clear needs
    induction below with
    | root => rfl
    | child _ cell mem ih =>
      subst ih
      rw [cell] at hy; cases hy; rw [hch] at mem; cases mem
  subst he
  rcases needs with ⟨⟨k, cell⟩, -⟩ | ⟨⟨s, cell⟩, -⟩
  · rw [cell] at hy; cases hy; exact hn k rfl
  · rw [cell] at hy; cases hy; exact hs s rfl

/-- `check_dependencies_monotonic` (`parse.rs`): when it accepts in recording mode, the stream memo's marks keep their
literal support and every literal below the root has its support spelled. -/
theorem dep_mono_literals {self self' : parse.Input} {root : U32}
    (hrec : self.recording_deps = true) (hnt : NameTablesOK self.env) (hwf : TermStoreWF self.t.scope)
    (hdc : DepClosed self) (hlit : LiteralAdmission self)
    (h : parse.Input.check_dependencies_monotonic self root = Result.ok (.Ok (), self')) :
    LiteralAdmission self' ∧ ∀ nm, LiteralAt (termCell self.t.scope) root nm → Spelled self.env nm := by
  sorry

end Layered.Check
