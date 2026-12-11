module
public import KernelModel.StdExtra
@[expose] public section

open Aeneas Aeneas.Std Result

namespace KernelModel.FlatCast

def bounded {α : Type _} (xs : List α) : Option (Slice α) :=
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

def encode {α : Type} {width : Usize} (bytes : α → Array U8 width) (xs : List α) : Option (Slice U8) :=
  bounded (xs.flatMap fun x => (bytes x).val)

def decode {α : Type} {width : Usize} (word : Array U8 width → α) (bs : List U8) : Option (Slice α) := do
  if width.val = 0 ∨ bs.length % width.val ≠ 0 then none else
    let words ← (List.range (bs.length / width.val)).mapM fun i =>
      let chunk := (bs.drop (i * width.val)).take width.val
      if h : chunk.length = width.val then some (word (Array.from chunk h)) else none
    bounded words

universe u v
/-- Moving scalars across type equalities allows the polymorphic external to use the scalar
    codecs at the four instantiations reached by the extraction. -/
def toConcrete {A : Type u} {C : Type} (h : ULift.{0} A = ULift.{u} C) (a : A) : C :=
  (cast h (ULift.up a)).down

def fromConcrete {B : Type v} {C : Type} (h : ULift.{0} B = ULift.{v} C) (a : C) : B :=
  (cast h.symm (ULift.up a)).down

def mapSlice {A : Type} {B : Type v} (f : A → B) (s : Slice A) : Slice B :=
  Slice.from (s.val.map f) (by simp)

def repack {B : Type v} {C : Type} (h : ULift.{0} B = ULift.{v} C) :
    Option (Slice C) → Result (Slice B)
  | some xs => ok (mapSlice (fromConcrete h) xs)
  | none => fail .panic

open Classical in
/-- Little-endian views of valid aligned sections. The start address is supplied by the
    accepted-image invariant at the word-reading calls. -/
noncomputable def castSection {A : Type u} {B : Type v} (s : Slice A) : Result (Slice B) := do
  if ha : ULift.{0} A = ULift.{u} U8 then
    let bytes := s.val.map (toConcrete ha)
    if hb : ULift.{0} B = ULift.{v} U32 then
      repack hb (decode core.num.U32.from_le_bytes bytes)
    else if hb : ULift.{0} B = ULift.{v} U64 then
      repack hb (decode core.num.U64.from_le_bytes bytes)
    else fail .panic
  else if hb : ULift.{0} B = ULift.{v} U8 then
    if ha : ULift.{0} A = ULift.{u} U32 then
      repack hb (encode core.num.U32.to_le_bytes (s.val.map (toConcrete ha)))
    else if ha : ULift.{0} A = ULift.{u} U64 then
      repack hb (encode core.num.U64.to_le_bytes (s.val.map (toConcrete ha)))
    else fail .panic
  else fail .panic

end KernelModel.FlatCast

namespace KernelModel.FlatCast

private theorem cardScalar (ty : UScalarTy) :
    Nat.card (ULift.{0} (UScalar ty)) = 2 ^ ty.numBits := by
  let e : UScalar ty ≃ BitVec ty.numBits := ⟨UScalar.bv, UScalar.mk, fun _ => rfl, fun _ => rfl⟩
  exact (Nat.card_congr (Equiv.ulift.trans (e.trans BitVec.equivFin.toEquiv))).trans (Nat.card_fin _)

private theorem distinct {a b : UScalarTy} (h : 2 ^ a.numBits ≠ 2 ^ b.numBits) :
    ULift.{0} (UScalar a) ≠ ULift.{0} (UScalar b) :=
  fun eq => h ((cardScalar a).symm.trans ((congrArg Nat.card eq).trans (cardScalar b)))

private theorem toConcrete_self (C : Type) : toConcrete (A := C) (C := C) rfl = id := rfl
private theorem fromConcrete_self (C : Type) : fromConcrete (B := C) (C := C) rfl = id := rfl

private theorem repack_self {C : Type} (x : Option (Slice C)) :
    repack (B := C) (C := C) rfl x = match x with | some s => ok s | none => fail .panic := by
  cases x <;> simp [repack, mapSlice, fromConcrete_self]

theorem bytesToU32 (s : Slice U8) :
    castSection (B := U32) s =
      match decode core.num.U32.from_le_bytes s.val with | some xs => ok xs | none => fail .panic := by
  simp [castSection, toConcrete_self, repack_self]
  cases decode core.num.U32.from_le_bytes s.val <;> rfl

theorem bytesToU64 (s : Slice U8) :
    castSection (B := U64) s =
      match decode core.num.U64.from_le_bytes s.val with | some xs => ok xs | none => fail .panic := by
  have h := distinct (a := .U64) (b := .U32) (by decide)
  simp [castSection, toConcrete_self, h, repack_self]
  cases decode core.num.U64.from_le_bytes s.val <;> rfl

theorem u32ToBytes (s : Slice U32) :
    castSection (B := U8) s =
      match encode core.num.U32.to_le_bytes s.val with | some xs => ok xs | none => fail .panic := by
  have h := distinct (a := .U32) (b := .U8) (by decide)
  simp [castSection, toConcrete_self, h, repack_self]
  cases encode core.num.U32.to_le_bytes s.val <;> rfl

theorem u64ToBytes (s : Slice U64) :
    castSection (B := U8) s =
      match encode core.num.U64.to_le_bytes s.val with | some xs => ok xs | none => fail .panic := by
  have h := distinct (a := .U64) (b := .U8) (by decide)
  have h' := distinct (a := .U64) (b := .U32) (by decide)
  simp [castSection, toConcrete_self, h, h', repack_self]
  cases encode core.num.U64.to_le_bytes s.val <;> rfl

end KernelModel.FlatCast
