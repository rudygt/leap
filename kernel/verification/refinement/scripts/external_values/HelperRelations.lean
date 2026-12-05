import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# Helper relations of the value gate

The gate (`external_values/helpers.py`) computes the helper class from the linked inventory: a model-internal helper
is covered when every caller of it is compared directly or is itself covered, recursing through intermediate
definitions, and every such caller edge is witnessed by the callee's occurrence in the caller's unfolding equation
(`HelperEdges.lean` in the gate's output). Those are static relations between definitions; which branches of a helper
the direct cases evaluate is not established by them.

This file states the wrapper relations readably and the one relation by specification:

* `rel_*`: the caller unfolds to the helper applied (`∀ args, op args = helper …`, by `rfl`). A helper passed as an
  argument of the applied helper (an iterator instance such as `StdModel.drainIterator` in `StdModel.all …`) is
  related by the same statement.
* `lookup_by_get`: `FiniteMap.lookup`, which no linked model calls, is what the directly compared `HashMap.get`
  returns under the specification's hypotheses.

Accumulator and loop helpers (`countLoop`, `sumLoop`, `minLoop`, `positionLoop`, `extendLoop`, `partitionPointLoop`,
`insertionSortByKeyGo`, `binarySearchAux`) are related only at the arguments their callers pass, which start them at
their callers' initial states. Helpers are a separate class from direct comparisons and are never counted as direct.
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
