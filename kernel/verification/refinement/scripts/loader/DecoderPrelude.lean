private def loaderWordStep (p : U128 × U32) : U128 :=
  UScalar.mk (BitVec.ofNat _ ((p.1.val <<< 32) ||| p.2.val))

private def loaderWordFold : core.ops.function.FnMut Unit (U128 × U32) U128 where
  FnOnceInst := ⟨fun _ p => ok (loaderWordStep p)⟩
  call_mut := fun f p => ok (loaderWordStep p, f)

private def loaderCountStep (stop calls : Nat) (p : U128 × U32) : Result U128 :=
  if calls + 1 == stop then fail .panic
  else ok (UScalar.mk (BitVec.ofNat _ (3 * p.1.val + p.2.val + calls + 1)))

private def loaderCountFold (stop : Nat) : core.ops.function.FnMut Nat (U128 × U32) U128 where
  FnOnceInst := ⟨loaderCountStep stop⟩
  call_mut := fun count p => do
    let acc ← loaderCountStep stop count p
    ok (acc, count + 1)
