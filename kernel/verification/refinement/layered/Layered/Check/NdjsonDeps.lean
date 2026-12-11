import Layered.Check.MapJournal
import Layered.Check.HasOcc
import Layered.Check.Unwind
import Layered.Check.NodeMemo

/-!
# Install-Time Dependency Checks (`parse.rs:2352-2476`)

While reading a stream, `install` checks that every constant a declaration's type and value mention is
declared and visible: `check_dependencies` walks the term, marks each node it has checked (in the
stream memo's `deps_ok` bits when recording, in the plain `dependencies` table otherwise), and stops at
nodes already marked. A marked node's constants, and those of every node below it, are declared. This
is the footprint property the stream's assembly needs: each row mentions only rows installed before it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- A constant the input declares and its views make visible, as `get_dependency` checks. -/
def Declared (inp : parse.Input) (n : U32) : Prop :=
  ∃ d, parse.views.Input.get_dependency inp n = Result.ok (.Ok d)

/-- A walk from the worklist `todo` that turns the marks `M` into `M'` marks only nodes inside every set
that contains the worklist and is closed under children. -/
def MarksBound (nodes : Nat → Option expr_ast.Node) (M M' : U32 → Prop) (todo : List U32) : Prop :=
  ∀ P : U32 → Prop, (∀ u x, P u → nodes u.val = some x → ∀ c ∈ nodeChildren x, P c) → (∀ u ∈ todo, P u) →
    ∀ u, M' u → M u ∨ P u

theorem declared_congr {inp inp' : parse.Input} (hv : inp'.views = inp.views) (he : inp'.env = inp.env)
    {n : U32} : Declared inp' n ↔ Declared inp n := by
  unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
  rw [hv, he]

theorem string_literal_support_package {self self1 : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self1)) :
    ∃ b, self1 = { self with string_package := b } := by
  unfold parse.Input.string_literal_support at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨true, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩

private theorem push_val {v v' : alloc.vec.Vec U32} {x : U32}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-! ### Without job recording -/

/-- A node the plain dependency walk has reached. -/
def MarkedB (deps : node_memo.NodeMemo Bool) (u : U32) : Prop := memoFlag deps u.val = true

/-- Every reached node is pending in the worklist, or is a node of the arena that names only declared
constants and has all its children reached. -/
structure ClosedB (declared : U32 → Prop) (nodes : Nat → Option expr_ast.Node) (deps : node_memo.NodeMemo Bool)
    (todo : List U32) : Prop where
  closed : ∀ u x, MarkedB deps u → nodes u.val = some x →
    u ∈ todo ∨ ((∀ n ∈ nodeConsts x, declared n) ∧ ∀ c ∈ nodeChildren x, MarkedB deps c)
  present : ∀ u, MarkedB deps u → u ∈ todo ∨ ∃ x, nodes u.val = some x
  tail : MemoTailClear deps

/-- With nothing pending, a reached node names only declared constants at and below it. -/
theorem ClosedB.reach {declared : U32 → Prop} {nodes : Nat → Option expr_ast.Node} {deps : node_memo.NodeMemo Bool}
    (h : ClosedB declared nodes deps ([] : List _)) {u n : U32} (hr : ConstReach nodes u n) :
    MarkedB deps u → declared n := by
  induction hr with
  | here hx hn =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact hm'.1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact ih (hm'.2 _ hc)

#print axioms ClosedB.reach

/-- A marking step keeps every reached node reached and pushes each newly reached node onto the
worklist. -/
def MarkStep (deps : node_memo.NodeMemo Bool) (todo : List U32) (deps' : node_memo.NodeMemo Bool) (todo' : List U32) :
    Prop :=
  (∀ u, MarkedB deps u → MarkedB deps' u) ∧ (∀ u, MarkedB deps' u → MarkedB deps u ∨ u ∈ todo') ∧
    (∀ u ∈ todo, u ∈ todo') ∧ (MemoTailClear deps → MemoTailClear deps')

theorem MarkStep.refl (deps : node_memo.NodeMemo Bool) (todo : List U32) : MarkStep deps todo deps todo :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => h, id⟩

theorem MarkStep.trans {d1 d2 d3 : node_memo.NodeMemo Bool} {t1 t2 t3 : List U32} (h1 : MarkStep d1 t1 d2 t2)
    (h2 : MarkStep d2 t2 d3 t3) : MarkStep d1 t1 d3 t3 :=
  ⟨fun u h => h2.1 u (h1.1 u h), fun u h => (h2.2.1 u h).elim (fun h => (h1.2.1 u h).imp id (h2.2.2.1 u)) .inr,
    fun u h => h2.2.2.1 u (h1.2.2.1 u h), h2.2.2.2 ∘ h1.2.2.2⟩

/-- Setting a node's flag in the plain walk's table reaches it and keeps every other reached node. -/
theorem bool_mark {deps after : node_memo.NodeMemo Bool} {c : U32} {old : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = Result.ok (old, after)) :
    memoFlag deps c.val = old ∧ ∀ u, MarkedB after u ↔ u = c ∨ MarkedB deps u := by
  obtain ⟨hOld, _, hMark⟩ := memo_replace_flag hm
  rw [U32.cast_Usize_val_eq] at hOld hMark
  refine ⟨hOld.symm, fun u => ?_⟩
  unfold MarkedB
  rw [hMark]
  by_cases hu : u = c
  · subst u; simp
  · have hne : u.val ≠ c.val := fun he => hu (UScalar.eq_of_val_eq he)
    simp [hne, hu]

/-- Marking the child `c` (`parse.rs:1700-1712`): set its flag, record it for undo in a transaction,
and push it onto the worklist when it was not reached before; then continue with `K`. -/
theorem mark_tail {α : Type} {deps after : node_memo.NodeMemo Bool} {c : U32} {b1 : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = Result.ok (b1, after))
    {tr : Bool} {undo : alloc.vec.Vec Usize} {todo : alloc.vec.Vec U32}
    {K : node_memo.NodeMemo Bool → alloc.vec.Vec Usize → alloc.vec.Vec U32 → Result α} {r : α}
    (h : (if b1 then K after undo todo else do
        let v3 ← if tr then do
            let i2 ← lift (UScalar.cast .Usize c)
            alloc.vec.Vec.push undo i2
          else Result.ok undo
        let todo4 ← alloc.vec.Vec.push todo c
        K after v3 todo4) = Result.ok r) :
    ∃ v v1 todo', MarkStep deps todo.val v todo'.val ∧ (∀ u ∈ todo'.val, u ∈ todo.val ∨ u = c) ∧
      MarkedB v c ∧ K v v1 todo' = Result.ok r := by
  obtain ⟨hget, hmk⟩ := bool_mark hm
  have hmono : ∀ u, MarkedB deps u → MarkedB after u := fun u hu => (hmk u).mpr (.inr hu)
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    refine ⟨_, undo, todo, ⟨hmono, fun u hu => .inl ?_, fun _ h => h, memo_replace_tail hm⟩,
      fun _ h => .inl h, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact hget
    · exact hu
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨v3, _, h⟩ := bind_eq_ok h
    obtain ⟨todo4, hp, h⟩ := bind_eq_ok h
    refine ⟨_, v3, todo4, ⟨hmono, fun u hu => ?_, fun u hu => by rw [push_val hp]; simp [hu], memo_replace_tail hm⟩,
      fun u hu => by rw [push_val hp] at hu; simpa using hu, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact .inr (by rw [push_val hp]; simp)
    · exact .inl hu

/-- One step of the plain walk keeps `ClosedB`: the popped node's constants are declared and its
children are reached. -/
theorem closedB_step {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node}
    {deps deps' : node_memo.NodeMemo Bool} {todo1 todo' : List U32} {e : U32} {x : expr_ast.Node}
    (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (hcb : ClosedB (Declared inp) nodes deps (todo1 ++ [e]))
    (hx : nodes e.val = some x) (hms : MarkStep deps todo1 deps' todo')
    (hcon : ∀ n ∈ nodeConsts x, Declared inp n) (hch : ∀ c ∈ nodeChildren x, MarkedB deps' c) :
    ClosedB (Declared inp') nodes deps' todo' := by
  refine ⟨fun u y hm hy => ?_, fun u hm => ?_, hms.2.2.2 hcb.tail⟩
  swap
  · rcases hms.2.1 u hm with hm0 | ht
    · rcases hcb.2 u hm0 with hin | hc
      · rcases List.mem_append.mp hin with hin | hin
        · exact .inl (hms.2.2.1 u hin)
        · simp only [List.mem_singleton] at hin
          subst hin
          exact .inr ⟨x, hx⟩
      · exact .inr hc
    · exact .inl ht
  rcases hms.2.1 u hm with hm0 | ht
  · rcases hcb.1 u y hm0 hy with hin | ⟨h1, h2⟩
    · rcases List.mem_append.mp hin with hin | hin
      · exact .inl (hms.2.2.1 u hin)
      · simp only [List.mem_singleton] at hin
        subst hin
        rw [hx] at hy
        cases hy
        exact .inr ⟨fun n hn => (hdecl n).mpr (hcon n hn), hch⟩
    · exact .inr ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => hms.1 c (h2 c hc)⟩
  · exact .inl ht

#print axioms mark_tail
#print axioms closedB_step

/-- The literal check made when the plain dependency walk pops a node. Checking a string can also set the package cache. -/
def WalkLiteral (a b : parse.Input) : expr_ast.Node → Prop
  | .Nat _ => b.string_package = a.string_package ∧
      parse.Input.literal_dependencies a (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok ())
  | .Str _ => ∃ c, parse.Input.string_literal_support a = Result.ok (.Ok (), c) ∧ b.string_package = c.string_package
  | _ => b.string_package = a.string_package

/-- Induction over the nodes actually popped by a successful plain dependency walk. Each step supplies its literal check, declared constants and the marks made on its children. -/
theorem depB_loop_induct {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (P : parse.Input → List U32 → Prop)
    (done_ : ∀ a, out.2.1 = a → P a ([] : List _))
    (step : ∀ (a b : parse.Input) (tail next : List U32) (e : U32) (nd : expr_ast.Node),
      termCell a.t.scope e.val = some nd →
      b.t = a.t → b.env = a.env → b.views = a.views → b.recording_deps = a.recording_deps → b.base_verdicts = a.base_verdicts →
      WalkLiteral a b nd → MarkStep a.dependencies tail b.dependencies next →
      (∀ u ∈ next, u ∈ tail ∨ u ∈ nodeChildren nd) →
      (∀ n ∈ nodeConsts nd, Declared a n) → (∀ c ∈ nodeChildren nd, MarkedB b.dependencies c) →
      P b next → P a (tail ++ [e])) :
    ∀ todo self, parse.Input.check_dependencies_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope → P self todo.val := by
  sorry

/-- `check_dependencies`' worklist loop (`parse.rs:2430-2476`): when it succeeds, every reached node
names only declared constants at and below it, and the nodes reached before stay reached. -/
theorem depB_loop_ok :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope →
      ∀ G : List U32, ClosedB (Declared self) (termCell self.t.scope) self.dependencies todo.val →
      (∀ g ∈ G, MarkedB self.dependencies g) →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ ClosedB (Declared out.2.1) (termCell self.t.scope) out.2.1.dependencies ([] : List _) ∧
        (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
        MarksBound (termCell self.t.scope) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies) todo.val := by
  intro todo self out run accepted wf
  let P := fun (self : parse.Input) (todo : List U32) => ∀ G : List U32, ClosedB (Declared self) (termCell self.t.scope) self.dependencies todo →
      (∀ g ∈ G, MarkedB self.dependencies g) →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ ClosedB (Declared out.2.1) (termCell self.t.scope) out.2.1.dependencies ([] : List _) ∧
        (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
        MarksBound (termCell self.t.scope) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies) todo
  apply depB_loop_induct (out := out) P _ _ todo self run accepted wf
  · intro a eq G hcb hG
    rw [eq]
    exact ⟨rfl, rfl, rfl, rfl, hcb, hG, fun _ _ _ _ hu => .inl hu⟩
  · intro self self' tail next e nd hcell ht he hv hrd _ _ hms htq hcon hch ih G hcb hG
    have hcb' := closedB_step (inp' := self') (fun n => declared_congr hv he) hcb hcell hms hcon hch
    obtain ⟨h1, h2, h3, h0, h4, h5, hb⟩ := ih G
      (by rw [ht]; exact hcb') (fun g hg => hms.1 g (hG g hg))
    refine ⟨h1.trans ht, h2.trans he, h3.trans hv, h0.trans hrd, by rw [ht] at h4; exact h4, h5, ?_⟩
    intro P hcl htP u hu
    rw [ht] at hb
    have heP : P e := htP e (List.mem_append_right _ (List.mem_singleton_self e))
    have htd2 : ∀ c ∈ next, P c := fun c hc => by
      rcases htq c hc with hc | hc
      · exact htP c (List.mem_append_left _ hc)
      · exact hcl e nd heP hcell c hc
    rcases hb P hcl htd2 u hu with hm | hm
    · rcases hms.2.1 u hm with hm | hm
      · exact .inl hm
      · exact .inr (htd2 u hm)
    · exact .inr hm

#print axioms depB_loop_ok

theorem mark_dependency_ok {self self1 : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self1)) :
    self1.t = self.t ∧ self1.env = self.env ∧ self1.views = self.views ∧
      self1.recording_deps = self.recording_deps ∧ memoFlag self.dependencies e.val = b ∧
      (∀ u, MarkedB self1.dependencies u ↔ u = e ∨ MarkedB self.dependencies u) ∧
      (MemoTailClear self.dependencies → MemoTailClear self1.dependencies) := by
  unfold parse.Input.mark_dependency at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨⟨b1, back⟩, hm, h⟩ := bind_eq_ok h
  obtain ⟨hget, hmk⟩ := bool_mark hm
  cases b1 with
  | true =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩
  | false =>
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩

theorem ClosedB.congr {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node} {deps : node_memo.NodeMemo Bool}
    {todo : List U32} (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (h : ClosedB (Declared inp) nodes deps todo) :
    ClosedB (Declared inp') nodes deps todo :=
  ⟨fun u x hm hx => (h.closed u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => (hdecl n).mpr (h1 n hn), h2⟩,
    h.present, h.tail⟩

theorem string_literal_support_deps {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : self'.dependencies = self.dependencies := by
  obtain ⟨b, rfl⟩ := string_literal_support_package h
  rfl

/-! ### Recording mode -/

/-- A node the recording walk has checked: its bit in the stream memo's `deps_ok` table is set. -/
def MarkedS (sm : parse.StreamMemo) (u : U32) : Prop :=
  ∃ w, sm.deps_ok.val[u.val / 64]? = some w ∧ w.val.testBit (u.val % 64) = true

/-- Every checked node is pending in the worklist, or is a node of the arena that names only declared
constants and has all its children checked. -/
structure ClosedS (declared : U32 → Prop) (nodes : Nat → Option expr_ast.Node) (sm : parse.StreamMemo)
    (todo : List U32) : Prop where
  closed : ∀ u x, MarkedS sm u → nodes u.val = some x →
    u ∈ todo ∨ ((∀ n ∈ nodeConsts x, declared n) ∧ ∀ c ∈ nodeChildren x, MarkedS sm c)
  present : ∀ u, MarkedS sm u → u ∈ todo ∨ ∃ x, nodes u.val = some x

/-- With nothing pending, a checked node names only declared constants at and below it. -/
theorem ClosedS.reach {declared : U32 → Prop} {nodes : Nat → Option expr_ast.Node} {sm : parse.StreamMemo}
    (h : ClosedS declared nodes sm ([] : List _)) {u n : U32} (hr : ConstReach nodes u n) :
    MarkedS sm u → declared n := by
  induction hr with
  | here hx hn =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact hm'.1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact ih (hm'.2 _ hc)

/-- `StreamMemo::deps_ok` (`parse.rs:297-302`) reads a node's bit. -/
theorem deps_ok_iff {sm : parse.StreamMemo} {e : U32} {b : Bool}
    (h : parse.StreamMemo.impl.deps_ok sm e = Result.ok b) : b = true ↔ MarkedS sm e := by
  sorry

/-- `StreamMemo::set_deps_ok` (`parse.rs:309-316`) sets a node's bit and keeps every other bit and the
parameter table. -/
theorem set_deps_ok_spec {sm sm' : parse.StreamMemo} {e : U32}
    (h : parse.StreamMemo.set_deps_ok sm e = Result.ok sm') :
    (∀ u, MarkedS sm' u ↔ u = e ∨ MarkedS sm u) ∧ sm'.param_ok = sm.param_ok := by
  sorry

/-- `StreamMemo::test_and_set_deps_ok` (`parse.rs:318-329`) answers a node's old bit, sets it, and keeps
every other bit and the parameter table. -/
theorem test_and_set_deps_ok_spec {sm sm' : parse.StreamMemo} {e : U32} {b : Bool}
    (h : parse.StreamMemo.test_and_set_deps_ok sm e = Result.ok (b, sm')) :
    (b = true ↔ MarkedS sm e) ∧ (∀ u, MarkedS sm' u ↔ u = e ∨ MarkedS sm u) ∧
      sm'.param_ok = sm.param_ok := by
  sorry

/-- `check_dependencies_monotonic`'s worklist loop (`parse.rs:2389-2428`): when it succeeds, every checked
node names only declared constants at and below it, the nodes checked before stay checked, and it
checks only nodes below its worklist. -/
theorem depS_loop_ok :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope →
      ClosedS (Declared self) (termCell self.t.scope) self.stream_memo todo.val →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ out.2.1.dependencies = self.dependencies ∧
        out.2.1.stream_memo.param_ok = self.stream_memo.param_ok ∧
        ClosedS (Declared out.2.1) (termCell self.t.scope) out.2.1.stream_memo ([] : List _) ∧
        (∀ u, MarkedS self.stream_memo u → MarkedS out.2.1.stream_memo u) ∧
        MarksBound (termCell self.t.scope) (MarkedS self.stream_memo) (MarkedS out.2.1.stream_memo)
          todo.val := by
  sorry

/-- The dependency table in use is closed: the stream memo's checked bits when recording, with the plain
table empty, and the plain table otherwise. -/
def DepClosed (inp : parse.Input) : Prop :=
  if inp.recording_deps then
    ClosedS (Declared inp) (termCell inp.t.scope) inp.stream_memo ([] : List _) ∧ ∀ j, memoFlag inp.dependencies j = false
  else ClosedB (Declared inp) (termCell inp.t.scope) inp.dependencies ([] : List _)

/-- A node the dependency table in use marks. -/
def DepMarked (inp : parse.Input) (u : U32) : Prop :=
  if inp.recording_deps then MarkedS inp.stream_memo u else MarkedB inp.dependencies u

/-- `check_dependencies` (`parse.rs:2352-2371`): when it succeeds, every constant named at or below
`root` is declared, the dependency table stays closed, and every node it newly marks lies in every
child-closed set containing `root`. -/
theorem dep_ok {self self' : parse.Input} {root : U32} (hwf : TermStoreWF self.t.scope)
    (hdc : DepClosed self) (h : parse.Input.check_dependencies self root = Result.ok (.Ok (), self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
      self'.recording_deps = self.recording_deps ∧ DepClosed self' ∧
      (∀ n, ConstReach (termCell self.t.scope) root n → Declared self n) ∧
      MarksBound (termCell self.t.scope) (DepMarked self) (DepMarked self') [root] := by
  sorry

#print axioms dep_ok

end Layered.Check

namespace Layered.Session

open Layered.Check

/-! ### Literal admission -/

def LiteralAt (nodes : Nat → Option expr_ast.Node) (root : U32) (nm : Lean.Name) : Prop :=
  ∃ e, NodeBelow nodes root e ∧
    (((∃ k, nodes e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
     ((∃ x, nodes e.val = some (.Str x)) ∧ nm ∈ strLitNames))

/-- The literal dependencies of the marked roots and the cached string flag are spelled. -/
structure LiteralAdmission (inp : parse.Input) : Prop where
  cached : inp.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm
  memo : ∀ root nm, DepMarked inp root → LiteralAt (termCell inp.t.scope) root nm → Spelled inp.env nm

end Layered.Session
