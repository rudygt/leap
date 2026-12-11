namespace Shared

@[noinline] def f (n : Nat) : Nat := n * 1000 + 7

@[noinline] def g (n : Nat) : Nat := f n + 1

end Shared
