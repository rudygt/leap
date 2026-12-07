import Layered.Session.BlockOk

/-!
# Reserved names of an accepted inductive block

`builtins::validate` (`builtins.rs:68-77`) refuses a row with a reserved name that is unsafe or partial, and
`inductive::validate_all` (`inductive.rs:820-836`) runs it on every name the block wrote. So in a run that returns
`.Ok ()`, no member of the block has a reserved name and an unsafe flag: the rows the block writes at its members'
names carry the members' flags, and validation reads them.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `generate_nested` on acceptance, called as `check_block` calls it (the members share one flag `U`, the input's rows
are `rows`, the members' names are not taken, and the reserved recursor names avoid them), leaves at each member's name
only a row with flag `U`.
It does not assert that the row is present: the refusal of unsafe reserved members takes presence from
`validate_all`, which finds the row. The refusal of unsafe reserved members takes this as a hypothesis. -/
def GenerateNestedFlags : Prop :=
  ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (i4 o : parse.Input)
    (recn : Slice U32) (U : Bool) v (rows : U32 → Option env.Decl),
    (∀ i ∈ inds.val, i.d.unsafe_ = U) → (∀ c ∈ ctors.val, c.d.unsafe_ = U) →
    EnvRows i4.env rows →
    (∀ n ∈ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name), lookupDeclInMap i4.env.decls n = Result.ok none) →
    (∀ n ∈ recn.val, n ∉ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name)) →
    inductive.generate_nested i4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recn .Generated =
      Result.ok (.Ok v, o) →
    ∀ n ∈ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name), ∀ d,
      lookupDeclInMap o.env.decls n = Result.ok (some d) → d.unsafe_ = U

end Layered.Session
