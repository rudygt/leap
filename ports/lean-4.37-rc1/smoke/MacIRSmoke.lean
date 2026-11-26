module
prelude
public import Init.Prelude

/-- Exercise constructor matching and calls to Nat primitives in the IR interpreter. -/
@[noinline] public def portArithmetic (n : Nat) : Nat :=
  match n with
  | 0 => 17
  | Nat.succ k => Nat.add (Nat.mul k 3) 2

example : Eq (portArithmetic 0) 17 := Eq.refl 17
example : Eq (portArithmetic 5) 14 := Eq.refl 14
