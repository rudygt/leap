import Layered.Check.NdjsonDeps
import Layered.Check.UniverseScopeFrame

/-!
# The Install-Time Footprint (`parse.rs:1188-1290`)

`install` checks a safe declaration's type, and its value when it has one, with `check_dependencies`
before it adds the row. On success, every constant
named at or below the type or the value is declared in the input `install` started from.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- The parts of the input the dependency tables are read against. -/
def DepTablesEq (a b : parse.Input) : Prop :=
  a.t = b.t ∧ a.env = b.env ∧ a.views = b.views ∧ a.recording_deps = b.recording_deps ∧
    a.stream_memo = b.stream_memo ∧ a.dependencies = b.dependencies

theorem DepTablesEq.refl (a : parse.Input) : DepTablesEq a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem DepTablesEq.trans {a b c : parse.Input} (h1 : DepTablesEq a b) (h2 : DepTablesEq b c) :
    DepTablesEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

theorem DepClosed.tables {a b : parse.Input} (hab : DepTablesEq a b) (h : DepClosed b) : DepClosed a := by
  sorry

theorem params_within_fast_tables {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = Result.ok (b, self')) : DepTablesEq self' self := by
  sorry

/-- `check_universe_scope` (`parse.rs:1525-1548`) succeeds without touching the dependency tables. -/
theorem universe_scope_tables {self self' : parse.Input} {root : U32} {params : Slice U32} {nm : U32}
    (h : parse.Input.check_universe_scope self root params nm = Result.ok (.Ok (), self')) :
    DepTablesEq self' self := by
  unfold parse.Input.check_universe_scope at h
  unwind h using [params_within_fast_tables]
  all_goals first
    | (simp at h; done)
    | (cases (Prod.mk.inj (Result.ok_injective h)).1; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [DepTablesEq, and_true])

/-- `install` (`parse.rs:1188-1290`) of a safe declaration: every constant named at or below its type,
and at or below its value, is declared in the input it started from. -/
theorem install_footprint {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hsafe : d.unsafe_ = false) (hpart : d.«partial» = false)
    (hwf : TermStoreWF inp.t.scope) (hdc : DepClosed inp)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    (∀ n, ConstReach (termCell inp.t.scope) d.ty n → Declared inp n) ∧
      ∀ v, value = some v → ∀ n, ConstReach (termCell inp.t.scope) v n → Declared inp n := by
  sorry

#print axioms install_footprint

end Layered.Check
