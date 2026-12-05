import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# Models that delegate to a boundary

Five linked models in the checked theorems' reach do nothing but hand their argument to an I/O or dispatch boundary
that the host rows interpret, so there is no value of theirs to compare by evaluation:

* `String`'s and `Vec`'s `Hash::hash` call the primitive `str` and slice `Hash::hash` boundaries
  (`HashExternal.lean`): the typed writes those make are erased from the `Hasher` dictionary.
* `Arc<T>`'s and `&T`'s `Display::fmt` call `T`'s, with the formatter passed through.
* `BigUint`'s `Display::fmt` calls the `Formatter::pad_integral` boundary `padUnsignedDecimal` on its canonical
  decimal digits; the probe compares those digits (`BigUint.decimal`) with Rust's `to_str_radix(10)`.

Each statement below is the delegation, for all arguments. It relates the model to its boundary; the boundary
itself is the host row's.
-/

open Aeneas Aeneas.Std Result Kernel

namespace BoundaryDelegations

theorem string_hash {H : Type} (hasher : core.hash.Hasher H) (s : String) (state : H) :
    alloc.string.String.Insts.CoreHashHash.hash hasher s state =
      (do let bytes ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
          Str.Insts.CoreHashHash.hash hasher bytes state) := rfl

theorem vec_hash {T A H : Type} (hash : core.hash.Hash T) (hasher : core.hash.Hasher H)
    (v : alloc.vec.Vec T) (state : H) :
    alloc.vec.Vec.Insts.CoreHashHash.hash A hash hasher v state =
      Slice.Insts.CoreHashHash.hash hash hasher v.slice state := rfl

theorem arc_display {T A : Type} (display : core.fmt.Display T) (x : alloc.sync.Arc T)
    (f : core.fmt.Formatter) :
    alloc.sync.Arc.Insts.CoreFmtDisplay.fmt A display x f = display.fmt x f := rfl

theorem ref_display {T : Type} (display : core.fmt.Display T) (x : T) (f : core.fmt.Formatter) :
    Shared0T.Insts.CoreFmtDisplay.fmt display x f = display.fmt x f := rfl

theorem biguint_display (a : num_bigint.biguint.BigUint) (f : core.fmt.Formatter) :
    num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt a f =
      num_bigint.Model.padUnsignedDecimal a.decimal f := rfl

end BoundaryDelegations
