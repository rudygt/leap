namespace Shared

def f (n : Nat) : Nat := n + 100

end Shared

def h (n : Nat) : Nat := Shared.f n + 1

#eval Shared.f 4

#eval h 4
