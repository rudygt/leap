import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# Helper relations of the value gate

A linked helper is not compared directly. It counts as covered when every caller of it in the linked inventory
(`model-inventory.jsonl`'s dependencies) is compared directly or is itself a covered helper, and when this file
relates the caller to it:

* `rel_*`: the caller unfolds to the helper applied (`∀ args, op args = helper …`, by `rfl`). A helper passed as an
  argument of the applied helper (an iterator instance such as `StdModel.drainIterator` in `StdModel.all …`) is
  related by the same statement.
* The checked table: the helper occurs inside the caller's unfolding equation, or in that of a recursive caller's
  auxiliary definition.

A helper reached only this way is exercised at the arguments its callers pass. An accumulator or loop helper
(`countLoop`, `sumLoop`, `minLoop`, `positionLoop`, `extendLoop`, `partitionPointLoop`, `insertionSortByKeyGo`,
`binarySearchAux`) is exercised only at states reachable from its caller's start. These are a separate class from
direct comparisons and are never counted as direct.
-/

universe u_1 u_2 u_3 u_4 u_5

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Models

namespace HelperRelations

/-- `KernelModel.fxFinish` is `KernelModel.Fx.finish` applied. -/
theorem rel_0 : ∀ (writes : List (List Aeneas.Std.U8)), KernelModel.fxFinish writes = KernelModel.Fx.finish (List.foldl KernelModel.Fx.write 0 writes) := by intros; rfl

/-- `alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.all` is `StdModel.all` applied. -/
theorem rel_1 : ∀ {T : Type u_1} {A : Type u_2} {F : Type u_3} (coreopsfunctionFnMutFTupleTBoolInst : Aeneas.Std.core.ops.function.FnMut F T Bool), alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.all coreopsfunctionFnMutFTupleTBoolInst = StdModel.all (StdModel.drainIterator T A) coreopsfunctionFnMutFTupleTBoolInst := by intros; rfl

/-- `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all` is `StdModel.all` applied. -/
theorem rel_2 : ∀ {T : Type u_1} {F : Type u_2} {N : Aeneas.Std.Usize} (opsfunctionFnMutFTupleTBoolInst : Aeneas.Std.core.ops.function.FnMut F T Bool), core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all opsfunctionFnMutFTupleTBoolInst = StdModel.all (StdModel.arrayIterator T N) opsfunctionFnMutFTupleTBoolInst := by intros; rfl

/-- `core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.all` is `StdModel.all` applied. -/
theorem rel_3 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} {F : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.all traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.all (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.all` is `StdModel.all` applied. -/
theorem rel_4 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {F : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.all traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.all (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.all` is `StdModel.all` applied. -/
theorem rel_5 : ∀ {B : Type u_1} {I : Type u_2} {F : Type u_3} {Clause0_Item : Type u_4} {F1 : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutFTupleBBoolInst : Aeneas.Std.core.ops.function.FnMut F1 B Bool), core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.all traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst opsfunctionFnMutFTupleBBoolInst = StdModel.all (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutFTupleBBoolInst := by intros; rfl

/-- `core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.all` is `StdModel.all` applied. -/
theorem rel_6 : ∀ {I : Type u_1} {Clause0_Clause0_Item : Type u_2} {F : Type u_3} (traitsdouble_endedDoubleEndedIteratorInst : Aeneas.Std.core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item) (opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Clause0_Item Bool), core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.all traitsdouble_endedDoubleEndedIteratorInst opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst = StdModel.all (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst) opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.all` is `StdModel.all` applied. -/
theorem rel_7 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {F : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.all traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.all (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.all` is `StdModel.all` applied. -/
theorem rel_8 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} {Clause1_Item : Type u_4} {F : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause1_Item) (opsfunctionFnMutFTuplePairBoolInst : Aeneas.Std.core.ops.function.FnMut F (Clause0_Item × Clause1_Item) Bool), core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.all traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutFTuplePairBoolInst = StdModel.all (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTuplePairBoolInst := by intros; rfl

/-- `core.iter.traits.iterator.Iterator.all.default` is `StdModel.all` applied. -/
theorem rel_9 : ∀ {Self : Type u_1} {F : Type u_2} {Clause0_Item : Type u_3} (IteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator Self Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.traits.iterator.Iterator.all.default IteratorInst opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.all IteratorInst opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all` is `StdModel.all` applied. -/
theorem rel_10 : ∀ {T : Type u_1} {F : Type u_2} (opsfunctionFnMutFTupleSharedATBoolInst : Aeneas.Std.core.ops.function.FnMut F T Bool), core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all opsfunctionFnMutFTupleSharedATBoolInst = StdModel.all (Aeneas.Std.core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutFTupleSharedATBoolInst := by intros; rfl

/-- `json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.all` is `StdModel.all` applied. -/
theorem rel_11 : ∀ {F : Type u_1} (coreopsfunctionFnMutFTupleValueBoolInst : Aeneas.Std.core.ops.function.FnMut F Kernel.json.Value Bool), json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.all coreopsfunctionFnMutFTupleValueBoolInst = StdModel.all StdModel.jsonIterator coreopsfunctionFnMutFTupleValueBoolInst := by intros; rfl

/-- `alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.any` is `StdModel.any` applied. -/
theorem rel_12 : ∀ {T : Type u_1} {A : Type u_2} {F : Type u_3} (coreopsfunctionFnMutFTupleTBoolInst : Aeneas.Std.core.ops.function.FnMut F T Bool), alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.any coreopsfunctionFnMutFTupleTBoolInst = StdModel.any (StdModel.drainIterator T A) coreopsfunctionFnMutFTupleTBoolInst := by intros; rfl

/-- `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.any` is `StdModel.any` applied. -/
theorem rel_13 : ∀ {T : Type u_1} {F : Type u_2} {N : Aeneas.Std.Usize} (opsfunctionFnMutFTupleTBoolInst : Aeneas.Std.core.ops.function.FnMut F T Bool), core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.any opsfunctionFnMutFTupleTBoolInst = StdModel.any (StdModel.arrayIterator T N) opsfunctionFnMutFTupleTBoolInst := by intros; rfl

/-- `core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.any` is `StdModel.any` applied. -/
theorem rel_14 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} {F : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.any traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.any (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.any` is `StdModel.any` applied. -/
theorem rel_15 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {F : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.any traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.any (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.any` is `StdModel.any` applied. -/
theorem rel_16 : ∀ {B : Type u_1} {I : Type u_2} {F : Type u_3} {Clause0_Item : Type u_4} {F1 : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutFTupleBBoolInst : Aeneas.Std.core.ops.function.FnMut F1 B Bool), core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.any traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst opsfunctionFnMutFTupleBBoolInst = StdModel.any (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutFTupleBBoolInst := by intros; rfl

/-- `core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.any` is `StdModel.any` applied. -/
theorem rel_17 : ∀ {I : Type u_1} {Clause0_Clause0_Item : Type u_2} {F : Type u_3} (traitsdouble_endedDoubleEndedIteratorInst : Aeneas.Std.core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item) (opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Clause0_Item Bool), core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.any traitsdouble_endedDoubleEndedIteratorInst opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst = StdModel.any (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst) opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.any` is `StdModel.any` applied. -/
theorem rel_18 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {F : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.any traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.any (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.any` is `StdModel.any` applied. -/
theorem rel_19 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} {Clause1_Item : Type u_4} {F : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause1_Item) (opsfunctionFnMutFTuplePairBoolInst : Aeneas.Std.core.ops.function.FnMut F (Clause0_Item × Clause1_Item) Bool), core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.any traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutFTuplePairBoolInst = StdModel.any (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTuplePairBoolInst := by intros; rfl

/-- `core.iter.traits.iterator.Iterator.any.default` is `StdModel.any` applied. -/
theorem rel_20 : ∀ {Self : Type u_1} {F : Type u_2} {Clause0_Item : Type u_3} (IteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator Self Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item Bool), core.iter.traits.iterator.Iterator.any.default IteratorInst opsfunctionFnMutFTupleClause0_ItemBoolInst = StdModel.any IteratorInst opsfunctionFnMutFTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any` is `StdModel.any` applied. -/
theorem rel_21 : ∀ {T : Type u_1} {F : Type u_2} (opsfunctionFnMutFTupleSharedATBoolInst : Aeneas.Std.core.ops.function.FnMut F T Bool), core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any opsfunctionFnMutFTupleSharedATBoolInst = StdModel.any (Aeneas.Std.core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutFTupleSharedATBoolInst := by intros; rfl

/-- `json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.any` is `StdModel.any` applied. -/
theorem rel_22 : ∀ {F : Type u_1} (coreopsfunctionFnMutFTupleValueBoolInst : Aeneas.Std.core.ops.function.FnMut F Kernel.json.Value Bool), json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.any coreopsfunctionFnMutFTupleValueBoolInst = StdModel.any StdModel.jsonIterator coreopsfunctionFnMutFTupleValueBoolInst := by intros; rfl

/-- `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count` is `StdModel.arrayIterator` applied. -/
theorem rel_23 : ∀ {T : Type u_1} {N : Aeneas.Std.Usize}, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count = StdModel.count (StdModel.arrayIterator T N) := by intros; rfl

/-- `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.find` is `StdModel.arrayIterator` applied. -/
theorem rel_24 : ∀ {T : Type u_1} {P : Type u_2} {N : Aeneas.Std.Usize} (opsfunctionFnMutPTupleShared0TBoolInst : Aeneas.Std.core.ops.function.FnMut P T Bool), core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.find opsfunctionFnMutPTupleShared0TBoolInst = StdModel.find (StdModel.arrayIterator T N) opsfunctionFnMutPTupleShared0TBoolInst := by intros; rfl

/-- `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.position` is `StdModel.arrayIterator` applied. -/
theorem rel_25 : ∀ {T : Type u_1} {P : Type u_2} {N : Aeneas.Std.Usize} (opsfunctionFnMutPTupleTBoolInst : Aeneas.Std.core.ops.function.FnMut P T Bool), core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.position opsfunctionFnMutPTupleTBoolInst = StdModel.position (StdModel.arrayIterator T N) opsfunctionFnMutPTupleTBoolInst := by intros; rfl

/-- `core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.count` is `StdModel.chainIterator` applied. -/
theorem rel_26 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause0_Item), core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.count traitsiteratorIteratorInst traitsiteratorIteratorInst1 = StdModel.count (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) := by intros; rfl

/-- `core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.find` is `StdModel.chainIterator` applied. -/
theorem rel_27 : ∀ {A : Type u_1} {B : Type u_2} {P : Type u_3} {Clause0_Item : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool), core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.find traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst = StdModel.find (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.position` is `StdModel.chainIterator` applied. -/
theorem rel_28 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} {P : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause0_Item) (opsfunctionFnMutPTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool), core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.position traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutPTupleClause0_ItemBoolInst = StdModel.position (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTupleClause0_ItemBoolInst := by intros; rfl

/-- `alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.count` is `StdModel.drainIterator` applied. -/
theorem rel_29 : ∀ {T : Type u_1} {A : Type u_2}, alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.count = StdModel.count (StdModel.drainIterator T A) := by intros; rfl

/-- `alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.find` is `StdModel.drainIterator` applied. -/
theorem rel_30 : ∀ {T : Type u_1} {A : Type u_2} {P : Type u_3} (coreopsfunctionFnMutPTupleShared0TBoolInst : Aeneas.Std.core.ops.function.FnMut P T Bool), alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.find coreopsfunctionFnMutPTupleShared0TBoolInst = StdModel.find (StdModel.drainIterator T A) coreopsfunctionFnMutPTupleShared0TBoolInst := by intros; rfl

/-- `alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.position` is `StdModel.drainIterator` applied. -/
theorem rel_31 : ∀ {T : Type u_1} {A : Type u_2} {P : Type u_3} (coreopsfunctionFnMutPTupleTBoolInst : Aeneas.Std.core.ops.function.FnMut P T Bool), alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.position coreopsfunctionFnMutPTupleTBoolInst = StdModel.position (StdModel.drainIterator T A) coreopsfunctionFnMutPTupleTBoolInst := by intros; rfl

/-- `core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count` is `StdModel.filterIterator` applied. -/
theorem rel_32 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool), core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst = StdModel.count (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst) := by intros; rfl

/-- `core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.find` is `StdModel.filterIterator` applied. -/
theorem rel_33 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {P1 : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 : Aeneas.Std.core.ops.function.FnMut P1 Clause0_Item Bool), core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.find traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 = StdModel.find (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 := by intros; rfl

/-- `core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.position` is `StdModel.filterIterator` applied. -/
theorem rel_34 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {P1 : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutPTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P1 Clause0_Item Bool), core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.position traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutPTupleClause0_ItemBoolInst = StdModel.position (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutPTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.find` is `StdModel.find` applied. -/
theorem rel_35 : ∀ {B : Type u_1} {I : Type u_2} {F : Type u_3} {Clause0_Item : Type u_4} {P : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutPTupleShared0BBoolInst : Aeneas.Std.core.ops.function.FnMut P B Bool), core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.find traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst opsfunctionFnMutPTupleShared0BBoolInst = StdModel.find (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutPTupleShared0BBoolInst := by intros; rfl

/-- `core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.find` is `StdModel.find` applied. -/
theorem rel_36 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Clause0_Item : Type u_3} (traitsdouble_endedDoubleEndedIteratorInst : Aeneas.Std.core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Clause0_Item Bool), core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.find traitsdouble_endedDoubleEndedIteratorInst opsfunctionFnMutPTupleShared0Clause0_Clause0_ItemBoolInst = StdModel.find (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst) opsfunctionFnMutPTupleShared0Clause0_Clause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.find` is `StdModel.find` applied. -/
theorem rel_37 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {P1 : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 : Aeneas.Std.core.ops.function.FnMut P1 Clause0_Item Bool), core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.find traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 = StdModel.find (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 := by intros; rfl

/-- `core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.find` is `StdModel.find` applied. -/
theorem rel_38 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} {Clause1_Item : Type u_4} {P : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause1_Item) (opsfunctionFnMutPTupleShared0PairBoolInst : Aeneas.Std.core.ops.function.FnMut P (Clause0_Item × Clause1_Item) Bool), core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.find traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutPTupleShared0PairBoolInst = StdModel.find (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTupleShared0PairBoolInst := by intros; rfl

/-- `core.iter.traits.iterator.Iterator.find.default` is `StdModel.find` applied. -/
theorem rel_39 : ∀ {Self : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} (IteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator Self Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool), core.iter.traits.iterator.Iterator.find.default IteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst = StdModel.find IteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst := by intros; rfl

/-- `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find` is `StdModel.find` applied. -/
theorem rel_40 : ∀ {T : Type u_1} {P : Type u_2} (opsfunctionFnMutPTupleSharedASharedATBoolInst : Aeneas.Std.core.ops.function.FnMut P T Bool), core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find opsfunctionFnMutPTupleSharedASharedATBoolInst = StdModel.find (Aeneas.Std.core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutPTupleSharedASharedATBoolInst := by intros; rfl

/-- `json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.find` is `StdModel.find` applied. -/
theorem rel_41 : ∀ {P : Type u_1} (coreopsfunctionFnMutPTupleSharedAValueBoolInst : Aeneas.Std.core.ops.function.FnMut P Kernel.json.Value Bool), json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.find coreopsfunctionFnMutPTupleSharedAValueBoolInst = StdModel.find StdModel.jsonIterator coreopsfunctionFnMutPTupleSharedAValueBoolInst := by intros; rfl

/-- `StdModel.insertionSortByKey` is `StdModel.insertionSortByKeyGo` applied. -/
theorem rel_42 : ∀ {T : Type u_1} {K : Type u_2} (cmpK : K → K → Aeneas.Std.Result Ordering) (x : List (T × K)), StdModel.insertionSortByKey cmpK x = match x with | [] => Aeneas.Std.Result.ok [] | x :: xs => StdModel.insertionSortByKeyGo cmpK [x] xs := by intros; rfl

/-- `core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.count` is `StdModel.mapIterator` applied. -/
theorem rel_43 : ∀ {B : Type u_1} {I : Type u_2} {F : Type u_3} {Clause0_Item : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item B), core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.count traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst = StdModel.count (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) := by intros; rfl

/-- `core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.position` is `StdModel.mapIterator` applied. -/
theorem rel_44 : ∀ {B : Type u_1} {I : Type u_2} {F : Type u_3} {Clause0_Item : Type u_4} {P : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst : Aeneas.Std.core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutPTupleBBoolInst : Aeneas.Std.core.ops.function.FnMut P B Bool), core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.position traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst opsfunctionFnMutPTupleBBoolInst = StdModel.position (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutPTupleBBoolInst := by intros; rfl

/-- `core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.position` is `StdModel.position` applied. -/
theorem rel_45 : ∀ {I : Type u_1} {Clause0_Clause0_Item : Type u_2} {P : Type u_3} (traitsdouble_endedDoubleEndedIteratorInst : Aeneas.Std.core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item) (opsfunctionFnMutPTupleClause0_Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Clause0_Item Bool), core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.position traitsdouble_endedDoubleEndedIteratorInst opsfunctionFnMutPTupleClause0_Clause0_ItemBoolInst = StdModel.position (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst) opsfunctionFnMutPTupleClause0_Clause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.position` is `StdModel.position` applied. -/
theorem rel_46 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} {P1 : Type u_4} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutPTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P1 Clause0_Item Bool), core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.position traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst opsfunctionFnMutPTupleClause0_ItemBoolInst = StdModel.position (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutPTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.position` is `StdModel.position` applied. -/
theorem rel_47 : ∀ {A : Type u_1} {B : Type u_2} {Clause0_Item : Type u_3} {Clause1_Item : Type u_4} {P : Type u_5} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator A Clause0_Item) (traitsiteratorIteratorInst1 : Aeneas.Std.core.iter.traits.iterator.Iterator B Clause1_Item) (opsfunctionFnMutPTuplePairBoolInst : Aeneas.Std.core.ops.function.FnMut P (Clause0_Item × Clause1_Item) Bool), core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.position traitsiteratorIteratorInst traitsiteratorIteratorInst1 opsfunctionFnMutPTuplePairBoolInst = StdModel.position (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTuplePairBoolInst := by intros; rfl

/-- `core.iter.traits.iterator.Iterator.position.default` is `StdModel.position` applied. -/
theorem rel_48 : ∀ {Self : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} (IteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator Self Clause0_Item) (opsfunctionFnMutPTupleClause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool), core.iter.traits.iterator.Iterator.position.default IteratorInst opsfunctionFnMutPTupleClause0_ItemBoolInst = StdModel.position IteratorInst opsfunctionFnMutPTupleClause0_ItemBoolInst := by intros; rfl

/-- `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position` is `StdModel.position` applied. -/
theorem rel_49 : ∀ {T : Type u_1} {P : Type u_2} (opsfunctionFnMutPTupleSharedATBoolInst : Aeneas.Std.core.ops.function.FnMut P T Bool), core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position opsfunctionFnMutPTupleSharedATBoolInst = StdModel.position (Aeneas.Std.core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutPTupleSharedATBoolInst := by intros; rfl

/-- `json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.position` is `StdModel.position` applied. -/
theorem rel_50 : ∀ {P : Type u_1} (coreopsfunctionFnMutPTupleValueBoolInst : Aeneas.Std.core.ops.function.FnMut P Kernel.json.Value Bool), json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.position coreopsfunctionFnMutPTupleValueBoolInst = StdModel.position StdModel.jsonIterator coreopsfunctionFnMutPTupleValueBoolInst := by intros; rfl

/-- `StdModel.position` is `StdModel.positionLoop` applied. -/
theorem rel_51 : ∀ {I : Type u_1} {P : Type u_2} {T : Type u_3} (it : Aeneas.Std.core.iter.traits.iterator.Iterator I T) (pred : Aeneas.Std.core.ops.function.FnMut P T Bool) (self : I) (p : P), StdModel.position it pred self p = StdModel.positionLoop it pred self p 0#usize := by intros; rfl

/-- `core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get` is `StdModel.strGet` applied. -/
theorem rel_52 : ∀ (r : Aeneas.Std.core.ops.range.RangeFrom Aeneas.Std.Usize) (s : Aeneas.Std.Str), core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get r s = StdModel.strGet { start := r.start, «end» := Aeneas.Std.Slice.len s } s := by intros; rfl

/-- `core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get` is `StdModel.strGet` applied. -/
theorem rel_53 : ∀ (r : Aeneas.Std.core.ops.range.Range Aeneas.Std.Usize) (s : Aeneas.Std.Str), core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get r s = StdModel.strGet r s := by intros; rfl

/-- `core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut` is `StdModel.strGetMut` applied. -/
theorem rel_54 : ∀ (r : Aeneas.Std.core.ops.range.RangeFrom Aeneas.Std.Usize) (s : Aeneas.Std.Str), core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut r s = StdModel.strGetMut { start := r.start, «end» := Aeneas.Std.Slice.len s } s := by intros; rfl

/-- `core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut` is `StdModel.strGetMut` applied. -/
theorem rel_55 : ∀ (r : Aeneas.Std.core.ops.range.Range Aeneas.Std.Usize) (s : Aeneas.Std.Str), core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut r s = StdModel.strGetMut r s := by intros; rfl

/-- `core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut` is `StdModel.strIndexMut` applied. -/
theorem rel_56 : ∀ (r : Aeneas.Std.core.ops.range.RangeFrom Aeneas.Std.Usize) (s : Aeneas.Std.Str), core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut r s = StdModel.strIndexMut { start := r.start, «end» := Aeneas.Std.Slice.len s } s := by intros; rfl

/-- `core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut` is `StdModel.strIndexMut` applied. -/
theorem rel_57 : ∀ (r : Aeneas.Std.core.ops.range.Range Aeneas.Std.Usize) (s : Aeneas.Std.Str), core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut r s = StdModel.strIndexMut r s := by intros; rfl

/-- `Str.Insts.AllocBorrowToOwnedString.to_owned` is `StdModel.stringOfStr` applied. -/
theorem rel_58 : Str.Insts.AllocBorrowToOwnedString.to_owned = StdModel.stringOfStr := rfl

/-- `alloc.string.String.Insts.CoreConvertFromBoxStr.from` is `StdModel.stringOfStr` applied. -/
theorem rel_59 : alloc.string.String.Insts.CoreConvertFromBoxStr.from = StdModel.stringOfStr := rfl

/-- `alloc.string.String.Insts.CoreConvertFromShared0Str.from` is `StdModel.stringOfStr` applied. -/
theorem rel_60 : alloc.string.String.Insts.CoreConvertFromShared0Str.from = StdModel.stringOfStr := rfl

/-- `Usize.Insts.CoreIterTraitsAccumSumUsize.sum` is `StdModel.sumLoop` applied. -/
theorem rel_61 : ∀ {I : Type u_1} (iteratorIteratorIUsizeInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Aeneas.Std.Usize) (it : I), Usize.Insts.CoreIterTraitsAccumSumUsize.sum iteratorIteratorIUsizeInst it = StdModel.sumLoop iteratorIteratorIUsizeInst it 0#usize := by intros; rfl

/-- `core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next` is `StdModel.takeWhileNext` applied. -/
theorem rel_62 : ∀ {I : Type u_1} {P : Type u_2} {Clause0_Item : Type u_3} (traitsiteratorIteratorInst : Aeneas.Std.core.iter.traits.iterator.Iterator I Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : Aeneas.Std.core.ops.function.FnMut P Clause0_Item Bool), core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst = StdModel.takeWhileNext traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst := by intros; rfl

/-! ## Helpers inside a caller's body

For each pair below the helper occurs in the caller's unfolding equation (`Lean.Meta.getUnfoldEqnFor?`), or, for a
recursive caller, in that of one of the auxiliary definitions its equation reaches (its `match_`, `go` or loop
definitions). The caller is compared directly or is itself a covered helper; the check fails if a pair does not hold.
-/

open Lean Meta Elab Command in
/-- `h` occurs in the unfolding equation of `c` or of a declaration named under `c` that it reaches. -/
partial def mentionsHelper (c h : Name) (fuel : Nat := 4) : MetaM Bool := do
  let some eq ← getUnfoldEqnFor? c (nonRec := true) | return false
  let ty ← inferType (mkConst eq ((← getConstInfo c).levelParams.map mkLevelParam))
  if ty.containsConst (· == h) then return true
  if fuel == 0 then return false
  for aux in ty.getUsedConstants do
    if c.isPrefixOf aux && aux != c && (← mentionsHelper aux h (fuel - 1)) then return true
  return false

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let pairs : List (Name × Name) := [
    (`std.collections.hash.map.HashMap.clear, `KernelModel.FiniteMap.empty),
    (`std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default, `KernelModel.FiniteMap.empty),
    (`KernelModel.FiniteMap.put, `KernelModel.FiniteMap.erase),
    (`std.collections.hash.map.HashMap.remove, `KernelModel.FiniteMap.erase),
    (`std.collections.hash.map.HashMap.entry, `KernelModel.FiniteMap.put),
    (`std.collections.hash.map.HashMap.insert, `KernelModel.FiniteMap.put),
    (`std.collections.hash.map.HashMap.contains_key, `KernelModel.FiniteMap.search),
    (`std.collections.hash.map.HashMap.entry, `KernelModel.FiniteMap.search),
    (`std.collections.hash.map.HashMap.get, `KernelModel.FiniteMap.search),
    (`std.collections.hash.map.HashMap.insert, `KernelModel.FiniteMap.search),
    (`std.collections.hash.map.HashMap.remove, `KernelModel.FiniteMap.search),
    (`std.collections.hash.set.HashSet.contains, `KernelModel.FiniteMap.search),
    (`KernelModel.Fx.hashBytes, `KernelModel.Fx.bulk),
    (`KernelModel.Fx.write, `KernelModel.Fx.hashBytes),
    (`KernelModel.Fx.bulk, `KernelModel.Fx.littleEndian),
    (`KernelModel.Fx.hashBytes, `KernelModel.Fx.littleEndian),
    (`KernelModel.Fx.bulk, `KernelModel.Fx.multiplyMix),
    (`KernelModel.Fx.hashBytes, `KernelModel.Fx.multiplyMix),
    (`limits.CancelToken.poll, `KernelModel.PollToken.poll),
    (`std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone, `KernelModel.cloneEntries),
    (`std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone, `KernelModel.clonedContents),
    (`rustc_hash.FxHasher.Insts.CoreHashHasher.finish, `KernelModel.fxFinish),
    (`std.collections.hash.map.HashMap.entry, `KernelModel.updateValue),
    (`std.collections.hash.map.HashMap.insert, `KernelModel.withContents),
    (`core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all, `StdModel.all),
    (`core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, `StdModel.arrayIterator),
    (`core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.sum, `StdModel.arrayIterator),
    (`StdModel.arrayIterator, `StdModel.arrayNext),
    (`core.slice.Slice.binary_search, `StdModel.binarySearchAux),
    (`core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, `StdModel.chainIterator),
    (`core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.sum, `StdModel.chainIterator),
    (`StdModel.chainIterator, `StdModel.chainNext),
    (`BoxSlice.Insts.CoreConvertFromShared0Slice.from, `StdModel.cloneList),
    (`StdModel.cloneIntoList, `StdModel.cloneList),
    (`alloc.vec.Vec.extend_from_within, `StdModel.cloneList),
    (`Str.Insts.CoreCmpOrd.cmp, `StdModel.cmpByteList),
    (`Str.Insts.CoreCmpPartialOrdStr.partial_cmp, `StdModel.cmpByteList),
    (`core.num.U64.count_ones, `StdModel.countOnes),
    (`alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next, `StdModel.drainIterator),
    (`alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.sum, `StdModel.drainIterator),
    (`StdModel.drainIterator, `StdModel.drainNext),
    (`BoxSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter, `StdModel.extendLoop),
    (`alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend, `StdModel.extendLoop),
    (`alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend, `StdModel.extendLoop),
    (`core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next, `StdModel.filterIterator),
    (`core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.sum, `StdModel.filterIterator),
    (`StdModel.filterIterator, `StdModel.filterNext),
    (`StdModel.insertionSortByKeyGo, `StdModel.insertByKey),
    (`alloc.slice.Slice.sort_by_key, `StdModel.insertionSortByKey),
    (`core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, `StdModel.mapIterator),
    (`core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.sum, `StdModel.mapIterator),
    (`alloc.slice.Slice.sort_by_key, `StdModel.mapKeys),
    (`core.array.Array.map, `StdModel.mapList),
    (`StdModel.mapIterator, `StdModel.mapNext),
    (`core.iter.traits.iterator.Iterator.min.default, `StdModel.minLoop),
    (`core.slice.Slice.partition_point, `StdModel.partitionPointLoop),
    (`Shared0Slice.Insts.CoreCmpPartialEqArray.ne, `StdModel.sliceEq),
    (`alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne, `StdModel.sliceEq),
    (`StdModel.strGetMut, `StdModel.strGet),
    (`StdModel.strIndexMut, `StdModel.strGet),
    (`core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, `StdModel.strGet),
    (`core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, `StdModel.strGet),
    (`alloc.string.String.Insts.CoreConvertFromCowAStrString.from, `StdModel.stringOfStr),
    (`alloc.string.String.push_str, `StdModel.stringOfStr),
    (`core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar.next_back, `StdModel.stringOfStr),
    (`StdModel.takeWhileIterator, `StdModel.takeWhileNext),
    (`core.num.U64.trailing_zeros, `StdModel.trailingZeros),
    (`core.num.Usize.trailing_zeros, `StdModel.trailingZeros)]
  let missing ← pairs.filterM fun (c, h) => return !(← mentionsHelper c h)
  unless missing.isEmpty do throwError m!"helpers not in their callers' equations: {missing}"
  -- Rejecting control: a helper that a caller does not use is not found in its equation.
  if ← mentionsHelper `std.collections.hash.map.HashMap.clear `StdModel.all then
    throwError "the equation check accepted an unused helper"
  logInfo m!"{pairs.length} caller–helper pairs checked in the callers' equations"

/-! ## `FiniteMap.lookup`, by specification

No linked model calls `FiniteMap.lookup`. It is what the directly compared `HashMap.get` returns, by
`Leap.Refinement.Models.hashMap_get_spec` under that lemma's hypotheses: the key's `Eq` is lawful (`EqSpec`) and
`get` borrows the key as itself. This is a specification relation, not an unfolding.
-/

theorem lookup_by_get {K V S A H : Type _}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqK) (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    std.collections.hash.map.HashMap.get eqK hashK build ⟨fun x => ok x⟩ hashK eqK m k =
      ok (m.contents.lookup k) :=
  Leap.Refinement.Models.hashMap_get_spec eqK hashK build hEq m k

end HelperRelations
