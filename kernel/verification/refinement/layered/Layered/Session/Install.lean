import Layered.Session.Declare

/-!
# The physical core across installing a flagged declaration

An unsafe or partial declaration is installed without a checker job: its expressions pass the uninterpreted-expression checks, an opaque body may be fingerprinted, the context is captured, its validation leaves the terms as they are, and its row is inserted. A safe total declaration passes the dependency and universe-scope checks, is inserted, and queues a checker job. Every returned outcome keeps the physical core, with the row function updated when the row is inserted.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

set_option maxHeartbeats 1000000 in
-- Unwinding a branch of `install` takes more than the default budget: the extracted body has many nested binds.
/-- Installing an unsafe declaration keeps the core. -/
theorem InputCore.install_unsafe {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hpart : d.«partial» = true → plainKind d.kind) (hU : d.unsafe_ = true)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  sorry

set_option maxHeartbeats 1000000 in
-- Unwinding a branch of `install` takes more than the default budget: the extracted body has many nested binds.
/-- Installing a safe partial declaration keeps the core. -/
theorem InputCore.install_partial {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hpart : d.«partial» = true → plainKind d.kind) (hU : d.unsafe_ = false)
    (hP : d.«partial» = true) (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) :
    ∃ rows', InputCore out rows' k := by
  sorry

/-- Installing a safe total declaration keeps the core: its row is inserted and its checker job queued. -/
theorem InputCore.install_safe {inp out : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hU : d.unsafe_ = false) (hP : d.«partial» = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  sorry

/-- `a` reaches an output `b` that keeps the core, possibly with more rows. -/
def CoreReach (b a : parse.Input) : Prop := ∀ rows k, InputCore a rows k → ∃ rows', InputCore b rows' k

theorem CoreReach.apply {a b : parse.Input} {k : Nat} (hr : CoreReach b a) :
    (∃ rows, InputCore a rows k) → ∃ rows', InputCore b rows' k := fun ⟨rows, hc⟩ => hr rows k hc

end Layered.Session
