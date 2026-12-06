-- Reviewed external function interface for `Kernel.Funs`.
-- Pure foreign library operations are linked from `KernelModel.*` before `Kernel.Funs` elaborates.
-- Raw Aeneas template is preserved separately in `FunsExternal_Template.lean`.
module
public import Aeneas
public import KernelModel.Packed
public import Kernel.Types
public import KernelModel.BigUint
public import KernelModel.Std
public import KernelModel.Collections
public import KernelModel.HashExternal
public import KernelModel.FlatCast
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open Kernel

/-! ### Remaining external declarations -/

/-- [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]:
    Source: '/rustc/library/core/src/alloc/layout.rs', lines 156:4-156:96
    Name pattern: [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]
    Visibility: public -/
@[rust_fun
  "core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked"]
axiom core.alloc.layout.Layout.from_size_alignment_unchecked
  : Std.Usize → core.mem.alignment.Alignment → Result core.alloc.layout.Layout

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::min]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::min] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::min"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.min
  {T : Type _} {N : Std.Usize} (cmpOrdInst : core.cmp.Ord T) :
  core.array.iter.IntoIter T N → Result (Option T)

/-- [core::clone::{impl core::clone::CloneToUninit for T}::clone_to_uninit]:
    Source: '/rustc/library/core/src/clone.rs', lines 650:4-650:51
    Name pattern: [core::clone::{core::clone::CloneToUninit<@T>}::clone_to_uninit]
    Visibility: public -/
@[rust_fun "core::clone::{core::clone::CloneToUninit<@T>}::clone_to_uninit"]
axiom core.clone.CloneToUninit.Blanket.clone_to_uninit
  {T : Type _} (CloneInst : core.clone.Clone T) :
  T → MutRawPtr Std.U8 → Result Unit

/-- [core::cmp::{impl core::cmp::PartialEq<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::eq]:
    Source: '/rustc/library/core/src/cmp.rs', lines 696:15-696:24
    Name pattern: [core::cmp::{core::cmp::PartialEq<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::eq]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::eq"]
axiom core.cmp.Reverse.Insts.CoreCmpPartialEqReverse.eq
  {T : Type _} (PartialEqInst : core.cmp.PartialEq T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Bool

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::ge]:
    Source: '/rustc/library/core/src/cmp.rs', lines 722:4-722:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::ge]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::ge"]
axiom core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.ge
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Bool

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::gt]:
    Source: '/rustc/library/core/src/cmp.rs', lines 718:4-718:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::gt]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::gt"]
axiom core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.gt
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Bool

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::le]:
    Source: '/rustc/library/core/src/cmp.rs', lines 714:4-714:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::le]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::le"]
def core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.le
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T)
  (x y : core.cmp.Reverse T) : Result Bool := PartialOrdInst.le y x

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::lt]:
    Source: '/rustc/library/core/src/cmp.rs', lines 710:4-710:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::lt]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::lt"]
axiom core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.lt
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Bool

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::partial_cmp]:
    Source: '/rustc/library/core/src/cmp.rs', lines 705:4-705:65
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::partial_cmp"]
axiom core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.partial_cmp
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result (Option Ordering)

/-- [core::cmp::{impl core::cmp::Ord for core::cmp::Reverse<T>}::cmp]:
    Source: '/rustc/library/core/src/cmp.rs', lines 731:4-731:49
    Name pattern: [core::cmp::{core::cmp::Ord<core::cmp::Reverse<@T>>}::cmp]
    Visibility: public -/
@[rust_fun "core::cmp::{core::cmp::Ord<core::cmp::Reverse<@T>>}::cmp"]
axiom core.cmp.Reverse.Insts.CoreCmpOrd.cmp
  {T : Type _} (OrdInst : core.cmp.Ord T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Ordering

/-- [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2627:4-2632:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish"]
axiom core.fmt.Formatter.debug_tuple_field2_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2644:4-2650:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish"]
axiom core.fmt.Formatter.debug_tuple_field3_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Dyn (fun _dyn => core.fmt.Debug _dyn) →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2917:4-2917:50
    Name pattern: [core::fmt::{core::fmt::Debug<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
axiom Str.Insts.CoreFmtDebug.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Display for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2965:4-2965:50
    Name pattern: [core::fmt::{core::fmt::Display<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Display<str>}::fmt"]
axiom Str.Insts.CoreFmtDisplay.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for (U, T)}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3094:16-3094:62; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 3123:0-3123:46
    Name pattern: [core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt"]
axiom Pair.Insts.CoreFmtDebug.fmt
  {U : Type _} {T : Type _} (DebugInst : core.fmt.Debug U) (DebugInst1 :
  core.fmt.Debug T) :
  (U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for (W, V, U, T)}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3094:16-3094:62; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 3123:0-3123:46
    Name pattern: [core::fmt::{core::fmt::Debug<(@W, @V, @U, @T)>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@W, @V, @U, @T)>}::fmt"]
axiom TupleWVUT.Insts.CoreFmtDebug.fmt
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (DebugInst :
  core.fmt.Debug W) (DebugInst1 : core.fmt.Debug V) (DebugInst2 :
  core.fmt.Debug U) (DebugInst3 : core.fmt.Debug T) :
  (W × V × U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for [T]}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3127:4-3127:50
    Name pattern: [core::fmt::{core::fmt::Debug<[@T]>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<[@T]>}::fmt"]
axiom Slice.Insts.CoreFmtDebug.fmt
  {T : Type _} (DebugInst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::io::error::{impl core::fmt::Display for core::io::error::Error}::fmt]:
    Source: '/rustc/library/core/src/io/error.rs', lines 521:4-521:62
    Name pattern: [core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt"]
axiom core.io.error.Error.Insts.CoreFmtDisplay.fmt
  :
  core.io.error.Error → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::min] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::min"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.min
  {A : Type _} {B : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause0_Item) (cmpOrdInst : core.cmp.Ord Clause0_Item) :
  core.iter.adapters.chain.Chain A B → Result (Option Clause0_Item)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::take_while]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::take_while] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::take_while"]
axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.take_while
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst1 : core.ops.function.FnMut
  P1 Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result
    (core.iter.adapters.take_while.TakeWhile (core.iter.adapters.filter.Filter
    I P) P1)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::min] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::min"]
axiom core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.min
  {I : Type _} {P : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) (cmpOrdInst : core.cmp.Ord Clause0_Item) :
  core.iter.adapters.filter.Filter I P → Result (Option Clause0_Item)

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::min] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::min"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.min
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (cmpOrdInst : core.cmp.Ord B) :
  core.iter.adapters.map.Map I F → Result (Option B)

/-- [core::iter::adapters::rev::{impl core::iter::traits::iterator::Iterator<Clause0_Clause0_Item> for core::iter::adapters::rev::Rev<I>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/rev.rs', lines 45:0-47:27
    Name pattern: [core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::min] -/
@[rust_fun
  "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::min"]
axiom core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.min
  {I : Type _} {Clause0_Clause0_Item : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
  core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (cmpOrdInst : core.cmp.Ord Clause0_Clause0_Item) :
  core.iter.adapters.rev.Rev I → Result (Option Clause0_Clause0_Item)

/-- [core::iter::adapters::take_while::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::take_while::TakeWhile<I, P>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/take_while.rs', lines 37:0-39:31
    Name pattern: [core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::min] -/
@[rust_fun
  "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::min"]
axiom
  core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.min
  {I : Type _} {P : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) (cmpOrdInst : core.cmp.Ord Clause0_Item) :
  core.iter.adapters.take_while.TakeWhile I P → Result (Option Clause0_Item)

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::min] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::min"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.min
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item) (cmpOrdPairInst :
  core.cmp.Ord (Clause0_Item × Clause1_Item)) :
  core.iter.adapters.zip.Zip A B → Result (Option (Clause0_Item ×
    Clause1_Item))

/-- [core::iter::range::{impl core::iter::traits::iterator::Iterator<A> for core::ops::range::Range<A>}::min]:
    Source: '/rustc/library/core/src/iter/range.rs', lines 1221:4-1223:15
    Name pattern: [core::iter::range::{core::iter::traits::iterator::Iterator<core::ops::range::Range<@A>, @A>}::min]
    Visibility: public -/
@[rust_fun
  "core::iter::range::{core::iter::traits::iterator::Iterator<core::ops::range::Range<@A>, @A>}::min"]
axiom core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.min
  {A : Type _} (StepInst : core.iter.range.Step A) (cmpOrdInst : core.cmp.Ord
  A) :
  core.ops.range.Range A → Result (Option A)

/-- [core::num::error::{impl core::fmt::Debug for core::num::error::TryFromIntError}::fmt]:
    Source: '/rustc/library/core/src/num/error.rs', lines 8:9-8:14
    Name pattern: [core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
axiom core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
  :
  core.num.error.TryFromIntError → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::option::{impl core::fmt::Debug for core::option::Option<T>}::fmt]:
    Source: '/rustc/library/core/src/option.rs', lines 592:15-592:20
    Name pattern: [core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt"]
axiom core.option.Option.Insts.CoreFmtDebug.fmt
  {T : Type _} (fmtDebugInst : core.fmt.Debug T) :
  Option T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::result::{impl core::fmt::Debug for core::result::Result<T, E>}::fmt]:
    Source: '/rustc/library/core/src/result.rs', lines 553:15-553:20
    Name pattern: [core::result::{core::fmt::Debug<core::result::Result<@T, @E>>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::result::{core::fmt::Debug<core::result::Result<@T, @E>>}::fmt"]
axiom core.result.Result.Insts.CoreFmtDebug.fmt
  {T : Type _} {E : Type _} (fmtDebugInst : core.fmt.Debug T) (fmtDebugInst1 :
  core.fmt.Debug E) :
  core.result.Result T E → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [leap_kernel::storage::page_cache::{leap_kernel::storage::page_cache::Pages<T>}::get]:
    Source: 'src/storage/page_cache.rs', lines 51:4-53:5 -/
axiom storage.page_cache.Pages.get
  {T : Type _} : storage.page_cache.Pages T → Std.Usize → Result T

/-- [alloc::sync::{alloc::sync::Arc<T>}::get_mut]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2791:4-2791:53
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::get_mut]
    Visibility: public -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::get_mut"]
axiom alloc.sync.Arc.get_mut
  {T : Type _} (A : Type _) :
  alloc.sync.Arc T → Result ((Option T) × (Option T → alloc.sync.Arc T))

/-- [alloc::vec::{alloc::vec::Vec<T>}::capacity]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1444:4-1444:41
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::capacity]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::capacity"]
axiom alloc.vec.Vec.capacity
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result Std.Usize

/-- [leap_kernel::parse::catch_worker]:
    Source: 'src/parse.rs', lines 2533:0-2535:1 -/
axiom parse.catch_worker
  {S : Type _} {O : Type _} {R : Type _} {F : Type _}
  (coreopsfunctionFnOnceFPairSMut0ORInst : core.ops.function.FnOnce F (S × O)
  (R × O)) :
  S → O → F → Result ((core.result.Result R Unit) × O)
axiom_closure_mono parse.catch_worker

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 227:4-227:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut"]
axiom
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.Range Std.Usize → MutRawPtr Str → Result (MutRawPtr Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 199:4-199:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked"]
axiom
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  : core.ops.range.Range Std.Usize → ConstRawPtr Str → Result (ConstRawPtr Str)

@[trait_default, rust_fun "num_traits::cast::ToPrimitive::to_u32"]
def num_traits.cast.ToPrimitive.to_u32.default
  {Self : Type _} (ToPrimitiveInst : num_traits.cast.ToPrimitive Self) :
  Self → Result (Option Std.U32) :=
  fun x => do
    let o ← ToPrimitiveInst.to_u64 x
    match o with
    | none => ok none
    | some v =>
      if h : v.val ≤ U32.max then
        ok (some (U32.ofNatCore v.val (by simp [U32.max, U32.numBits, UScalarTy.numBits] at h ⊢; omega)))
      else
        ok none

/-- [leap_kernel::parse::checkers::{leap_kernel::parse::checkers::Handle<T>}::wait]:
    Source: 'src/parse/checkers.rs', lines 14:4-16:5 -/
axiom parse.checkers.Handle.wait
  {T : Type _} :
  parse.checkers.Handle T → Result (core.result.Result T
    std.sync.mpsc.RecvError)

/-- [alloc::fmt::format]:
    Source: '/rustc/library/alloc/src/fmt.rs', lines 651:0-651:52
    Name pattern: [alloc::fmt::format]
    Visibility: public -/
@[rust_fun "alloc::fmt::format"]
axiom alloc.fmt.format : core.fmt.Arguments → Result String

/-- [leap_kernel::limits::{leap_kernel::limits::CancelToken}::poll]:
    Source: 'src/limits.rs', lines 44:4-46:5 -/
def limits.CancelToken.poll (t : limits.CancelToken) : Result (Bool × limits.CancelToken) := ok (KernelModel.PollToken.poll t)

/-- [leap_kernel::limits::{leap_kernel::limits::CancelToken}::never]:
    Source: 'src/limits.rs', lines 40:4-42:5 -/
def limits.CancelToken.never : Result limits.CancelToken := ok KernelModel.PollToken.never

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 518:4-518:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.RangeFrom Std.Usize → MutRawPtr Str → Result (MutRawPtr Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 512:4-512:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  :
  core.ops.range.RangeFrom Std.Usize → ConstRawPtr Str → Result (ConstRawPtr
    Str)

/-- [std::sync::once_lock::{std::sync::once_lock::OnceLock<T>}::new]:
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 140:4-140:37
    Name pattern: [std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new]
    Visibility: public -/
@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new"]
axiom std.sync.once_lock.OnceLock.new
  (T : Type _) : Result (std.sync.once_lock.OnceLock T)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::min]:
    Source: 'src/json.rs', lines 367:0-380:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.min
  (corecmpOrdValueInst : core.cmp.Ord json.Value) :
  json.Elements → Result (Option json.Value)

/-- [alloc::string::{impl core::fmt::Debug for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2793:4-2793:60
    Name pattern: [alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDebug.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::string::{impl core::fmt::Display for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2785:4-2785:60
    Name pattern: [alloc::string::{core::fmt::Display<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Display<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDisplay.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::borrow::{impl core::fmt::Display for alloc::borrow::Cow<'_0, B, Clause1_Owned>}::fmt]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 425:4-425:60
    Name pattern: [alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt"]
axiom alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt
  {B : Type _} {Clause1_Owned : Type _} (corefmtDisplayInst : core.fmt.Display
  B) (ToOwnedInst : alloc.borrow.ToOwned B Clause1_Owned) (corefmtDisplayInst1
  : core.fmt.Display Clause1_Owned) :
  alloc.borrow.Cow B Clause1_Owned → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::str::error::{impl core::fmt::Debug for core::str::error::Utf8Error}::fmt]:
    Source: '/rustc/library/core/src/str/error.rs', lines 45:37-45:42
    Name pattern: [core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt"]
axiom core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt
  :
  core.str.error.Utf8Error → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::min]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::min] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::min"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.min
  {T : Type _} {A : Type _} (corecmpOrdInst : core.cmp.Ord T) :
  alloc.vec.drain.Drain T A → Result (Option T)

/-- [alloc::string::{impl alloc::string::ToString for T}::to_string]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2965:4-2965:33
    Name pattern: [alloc::string::{alloc::string::ToString<@T>}::to_string]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
axiom alloc.string.ToString.Blanket.to_string
  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String

/-- [std::sync::once_lock::{std::sync::once_lock::OnceLock<T>}::get_or_init]:
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 346:4-348:25
    Name pattern: [std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init]
    Visibility: public -/
@[rust_fun
  "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init"]
axiom std.sync.once_lock.OnceLock.get_or_init
  {T : Type _} {F : Type _} (coreopsfunctionFnOnceFTupleTInst :
  core.ops.function.FnOnce F Unit T) :
  std.sync.once_lock.OnceLock T → F → Result T
axiom_closure_mono std.sync.once_lock.OnceLock.get_or_init

/-- [leap_kernel::parse::checkers::run]:
    Source: 'src/parse/checkers.rs', lines 69:0-73:1 -/
axiom parse.checkers.run
  {T : Type _} {T1 : Type _} (coreopsfunctionFnOnceT1TuplePairTBoolInst :
  core.ops.function.FnOnce T1 Unit (T × Bool)) :
  T1 → Result (core.result.Result (parse.checkers.Handle T)
    core.io.error.Error)

/-- [leap_kernel::parse::claim_range]:
    Source: 'src/parse.rs', lines 2449:0-2488:1 -/
axiom parse.claim_range
  :
  Slice (std.sync.poison.mutex.Mutex (Std.Usize × Std.Usize)) → Std.Usize →
    Result (Option (Std.Usize × Std.Usize))

/-- [std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<T>}::new]:
    Source: '/rustc/library/std/src/sync/poison/mutex.rs', lines 350:4-350:38
    Name pattern: [std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<@T>}::new]
    Visibility: public -/
@[rust_fun
  "std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<@T>}::new"]
axiom std.sync.poison.mutex.Mutex.new
  {T : Type _} : T → Result (std.sync.poison.mutex.Mutex T)

/-- [leap_kernel::limits::{leap_kernel::limits::Limits}::declaring]:
    Source: 'src/limits.rs', lines 64:4-66:5 -/
axiom limits.Limits.declaring : Result limits.Limits

/-- [core::slice::{[T]}::sort_unstable_by_key]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3257:4-3260:15
    Name pattern: [core::slice::{[@T]}::sort_unstable_by_key]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::sort_unstable_by_key"]
axiom core.slice.Slice.sort_unstable_by_key
  {T : Type _} {K : Type _} {F : Type _} (opsfunctionFnMutFTupleShared0TKInst :
  core.ops.function.FnMut F T K) (cmpOrdInst : core.cmp.Ord K) :
  Slice T → F → Result (Slice T)

/-- [core::tuple::{impl core::cmp::Ord for (W, V, U, T)}::cmp]:
    Source: '/rustc/library/core/src/tuple.rs', lines 114:16-114:60; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::Ord<(@W, @V, @U, @T)>}::cmp]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::Ord<(@W, @V, @U, @T)>}::cmp"]
axiom TupleWVUT.Insts.CoreCmpOrd.cmp
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpOrdInst :
  core.cmp.Ord W) (cmpOrdInst1 : core.cmp.Ord V) (cmpOrdInst2 : core.cmp.Ord U)
  (cmpOrdInst3 : core.cmp.Ord T) :
  (W × V × U × T) → (W × V × U × T) → Result Ordering

/-- [core::tuple::{impl core::cmp::PartialOrd<(W, V, U, T)> for (W, V, U, T)}::ge]:
    Source: '/rustc/library/core/src/tuple.rs', lines 81:16-81:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::ge]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::ge"]
axiom TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.ge
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialOrdInst :
  core.cmp.PartialOrd W W) (cmpPartialOrdInst1 : core.cmp.PartialOrd V V)
  (cmpPartialOrdInst2 : core.cmp.PartialOrd U U) (cmpPartialOrdInst3 :
  core.cmp.PartialOrd T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialOrd<(W, V, U, T)> for (W, V, U, T)}::gt]:
    Source: '/rustc/library/core/src/tuple.rs', lines 85:16-85:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::gt]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::gt"]
axiom TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.gt
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialOrdInst :
  core.cmp.PartialOrd W W) (cmpPartialOrdInst1 : core.cmp.PartialOrd V V)
  (cmpPartialOrdInst2 : core.cmp.PartialOrd U U) (cmpPartialOrdInst3 :
  core.cmp.PartialOrd T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialOrd<(W, V, U, T)> for (W, V, U, T)}::le]:
    Source: '/rustc/library/core/src/tuple.rs', lines 77:16-77:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::le]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::le"]
axiom TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.le
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialOrdInst :
  core.cmp.PartialOrd W W) (cmpPartialOrdInst1 : core.cmp.PartialOrd V V)
  (cmpPartialOrdInst2 : core.cmp.PartialOrd U U) (cmpPartialOrdInst3 :
  core.cmp.PartialOrd T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialOrd<(W, V, U, T)> for (W, V, U, T)}::lt]:
    Source: '/rustc/library/core/src/tuple.rs', lines 73:16-73:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::lt]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::lt"]
axiom TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.lt
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialOrdInst :
  core.cmp.PartialOrd W W) (cmpPartialOrdInst1 : core.cmp.PartialOrd V V)
  (cmpPartialOrdInst2 : core.cmp.PartialOrd U U) (cmpPartialOrdInst3 :
  core.cmp.PartialOrd T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialOrd<(W, V, U, T)> for (W, V, U, T)}::partial_cmp]:
    Source: '/rustc/library/core/src/tuple.rs', lines 69:16-69:76; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::partial_cmp"]
axiom TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.partial_cmp
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialOrdInst :
  core.cmp.PartialOrd W W) (cmpPartialOrdInst1 : core.cmp.PartialOrd V V)
  (cmpPartialOrdInst2 : core.cmp.PartialOrd U U) (cmpPartialOrdInst3 :
  core.cmp.PartialOrd T T) :
  (W × V × U × T) → (W × V × U × T) → Result (Option Ordering)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::count]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2113:4-2113:27
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::count]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::count"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.count
  {K : Type _} {V : Type _} :
  std.collections.hash.map.Iter K V → Result Std.Usize

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::chain]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::chain] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::chain"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.chain
  {K : Type _} {V : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorUPairSharedAKSharedAVClause0_IntoIterInst :
  core.iter.traits.collect.IntoIterator U (K × V) Clause0_IntoIter) :
  std.collections.hash.map.Iter K V → U → Result
    (core.iter.adapters.chain.Chain (std.collections.hash.map.Iter K V)
    Clause0_IntoIter)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::map]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::map] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::map"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.map
  {K : Type _} {V : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFTuplePairSharedAKSharedAVBInst :
  core.ops.function.FnMut F (K × V) B) :
  std.collections.hash.map.Iter K V → F → Result (core.iter.adapters.map.Map
    (std.collections.hash.map.Iter K V) F)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::filter]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::filter] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::filter"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.filter
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleSharedAPairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result
    (core.iter.adapters.filter.Filter (std.collections.hash.map.Iter K V) P)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::take_while]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::take_while] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::take_while"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.take_while
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleSharedAPairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result
    (core.iter.adapters.take_while.TakeWhile (std.collections.hash.map.Iter K
    V) P)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::all]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::all] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::all"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.all
  {K : Type _} {V : Type _} {F : Type _}
  (coreopsfunctionFnMutFTuplePairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut F (K × V) Bool) :
  std.collections.hash.map.Iter K V → F → Result (Bool ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::any]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::any] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::any"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.any
  {K : Type _} {V : Type _} {F : Type _}
  (coreopsfunctionFnMutFTuplePairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut F (K × V) Bool) :
  std.collections.hash.map.Iter K V → F → Result (Bool ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::find]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::find] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::find"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.find
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleSharedAPairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result ((Option (K × V)) ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::position]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::position] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::position"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.position
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTuplePairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result ((Option Std.Usize) ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::min]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::min] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::min"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.min
  {K : Type _} {V : Type _} (corecmpOrdPairSharedAKSharedAVInst : core.cmp.Ord
  (K × V)) :
  std.collections.hash.map.Iter K V → Result (Option (K × V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::sum]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::sum] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::sum"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.sum
  {K : Type _} {V : Type _} {S : Type _}
  (coreitertraitsaccumSumSPairSharedAKSharedAVInst : core.iter.traits.accum.Sum
  S (K × V)) :
  std.collections.hash.map.Iter K V → Result S

/-- [std::env::var_os]:
    Source: '/rustc/library/std/src/env.rs', lines 264:0-264:58
    Name pattern: [std::env::var_os]
    Visibility: public -/
@[rust_fun "std::env::var_os"]
axiom std.env.var_os
  {K : Type _} (coreconvertAsRefKOsStrInst : core.convert.AsRef K
  std.ffi.os_str.OsStr) :
  K → Result (Option std.ffi.os_str.OsString)

/-- [std::io::stdio::_eprint]:
    Source: '/rustc/library/std/src/io/stdio.rs', lines 1326:0-1326:40
    Name pattern: [std::io::stdio::_eprint]
    Visibility: public -/
@[rust_fun "std::io::stdio::_eprint"]
axiom std.io.stdio._eprint : core.fmt.Arguments → Result Unit

/-- [std::sync::mpsc::{std::sync::mpsc::SyncSender<T>}::send]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 709:4-709:56
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send"]
axiom std.sync.mpsc.SyncSender.send
  {T : Type _} :
  std.sync.mpsc.SyncSender T → T → Result (core.result.Result Unit
    (std.sync.mpsc.SendError T))

/-- [std::sync::mpsc::{std::sync::mpsc::Receiver<T>}::try_recv]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 830:4-830:53
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv"]
axiom std.sync.mpsc.Receiver.try_recv
  {T : Type _} :
  std.sync.mpsc.Receiver T → Result (core.result.Result T
    std.sync.mpsc.TryRecvError)

/-- [alloc::boxed::{impl core::fmt::Debug for alloc::boxed::Box<T>}::fmt]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2293:4-2293:60
    Name pattern: [alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt"]
axiom Box.Insts.CoreFmtDebug.fmt
  {T : Type _} (A : Type _) (corefmtDebugInst : core.fmt.Debug T) :
  T → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [alloc::io::read::Read::read]:
    Source: '/rustc/library/alloc/src/io/read.rs', lines 167:4-167:55
    Name pattern: [alloc::io::read::Read::read]
    Visibility: public -/
@[trait_default, rust_fun "alloc::io::read::Read::read"]
axiom alloc.io.read.Read.read.default
  {Self : Type _} (ReadInst : alloc.io.read.Read Self) :
  Self → Slice Std.U8 → Result ((core.result.Result Std.Usize
    core.io.error.Error) × Self × (Slice Std.U8))

/-- [memchr::memchr::memchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 27:0-27:59
    Name pattern: [memchr::memchr::memchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memchr"]
axiom memchr.memchr.memchr : Std.U8 → Slice Std.U8 → Result (Option Std.Usize)

/-- [memchr::memchr::memrchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 59:0-59:60
    Name pattern: [memchr::memchr::memrchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memrchr"]
axiom memchr.memchr.memrchr : Std.U8 → Slice Std.U8 → Result (Option Std.Usize)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 50:4-50:53
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc_zeroed]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 55:4-55:60
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc_zeroed
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::dealloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 60:4-60:59
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.dealloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Result Unit

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::realloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 65:4-65:86
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.realloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Std.Usize →
    Result (MutRawPtr Std.U8)

/-- [leap_kernel::parse::transaction::next_checkpoint]:
    Source: 'src/parse/transaction.rs', lines 11:0-14:1 -/
axiom parse.transaction.next_checkpoint
  :
  core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64) →
    Result (Option Std.U64)

/-- [leap_kernel::parse::transaction::CHECKPOINTS]
    Source: 'src/parse/transaction.rs', lines 8:0-8:88 -/
def parse.transaction.CHECKPOINTS : Result (core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)) :=
  ok (.processStatic .checkpoints)

/-- [leap_kernel::storage::page_cache::{leap_kernel::storage::page_cache::Pages<T>}::trim]:
    Source: 'src/storage/page_cache.rs', lines 80:4-84:5 -/
axiom storage.page_cache.Pages.trim
  {T : Type _} :
  storage.page_cache.Pages T → Std.Usize → Result (storage.page_cache.Pages T)

/-- [leap_kernel::storage::page_cache::{leap_kernel::storage::page_cache::Pages<T>}::bytes]:
    Source: 'src/storage/page_cache.rs', lines 62:4-64:5 -/
axiom storage.page_cache.Pages.bytes
  {T : Type _} : storage.page_cache.Pages T → Result Std.Usize

/-- [leap_kernel::ingest::lines]:
    Source: 'src/ingest.rs', lines 363:0-397:1
    Visibility: public -/
axiom ingest.lines
  {T0 : Type _} {T1 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (coreopsfunctionFnMutT1PairU64SharedSliceU8ResultUsizeErrorDiagnosticInst :
  core.ops.function.FnMut T1 (Std.U64 × (Slice Std.U8)) (core.result.Result
  Std.Usize (error_ast.Error error.Diagnostic))) :
  T0 → T1 → Result (core.result.Result Unit (error_ast.Error error.Diagnostic))

/-- [leap_kernel::ingest::lines::<_, leap_kernel::parse::{leap_kernel::parse::Input}::read_inner::{closure}<_, _, _, _>>]:
    Source: 'src/ingest.rs', lines 363:0-397:1
    Visibility: public -/
axiom ingest.linesT0read_innerclosure
  {T0 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (allocioreadReadInst1 : alloc.io.read.Read T0) :
  T0 → parse.Input.read_inner.closure T0 → Result ((core.result.Result Unit
    (error_ast.Error error.Diagnostic)) × (parse.Input.read_inner.closure T0) ×
    (parse.Input.read_inner.closure T0) × (parse.Input.read_inner.closure T0))

/-- [leap_kernel::limits::NEVER]
    Source: 'src/limits.rs', lines 11:0-11:50 -/
def limits.NEVER : Result (core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)) :=
  ok (.processStatic .neverCancel)

/-- [leap_kernel::limits::DECLARING]
    Source: '/rustc/library/std/src/thread/local.rs', lines 284:25-285:100; this code is generated from a macro invocation at: 'src/limits.rs', lines 13:0-16:1 -/
axiom limits.DECLARING
  : Result (std.thread.local.LocalKey (core.cell.Cell limits.Limits))

/-- [leap_kernel::limits::with_limits]:
    Source: 'src/limits.rs', lines 24:0-32:1
    Visibility: public -/
axiom limits.with_limits
  {T : Type _} {T1 : Type _} (coreopsfunctionFnOnceT1TupleTInst :
  core.ops.function.FnOnce T1 Unit T) :
  Std.U64 → Std.U32 → core.sync.atomic.Atomic Bool
    (core.sync.atomic.private.Align1 Std.U8) → T1 → Result T

/-- [leap_kernel::limits::{impl core::clone::Clone for leap_kernel::limits::CancelToken}::clone]:
    Source: 'src/limits.rs', lines 35:9-35:14
    Visibility: public -/
def limits.CancelToken.Insts.CoreCloneClone.clone (t : limits.CancelToken) : Result limits.CancelToken := ok t

/-- [leap_kernel::main]:
    Source: 'src/main.rs', lines 5:0-77:1 -/
axiom main : Result Unit

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::ensure_quiescent]:
    Source: 'src/parse.rs', lines 328:4-336:5 -/
axiom parse.Input.ensure_quiescent
  : parse.Input → Result (core.result.Result Unit core.io.error.Error)

/-- [leap_kernel::storage::producer::{leap_kernel::storage::Map<K, V>}::iter]:
    Source: 'src/storage/producer.rs', lines 7:4-23:5
    Visibility: public -/
axiom storage.producer.Map.iter
  {K : Type _} {V : Type _} (corehashHashInst : core.hash.Hash K)
  (corecmpEqInst : core.cmp.Eq K) (StableHashInst : storage.StableHash K) :
  storage.Map K V → Result (alloc.vec.into_iter.IntoIter (K × V))

axiom storage.page_cache.Pages.is_shared
  {T : Type _} : storage.page_cache.Pages T → Result Bool

axiom storage.page_cache.Pages.share
  {T : Type _} : storage.page_cache.Pages T → Result (storage.page_cache.Pages T)

/-- [leap_kernel::storage::page_cache::{leap_kernel::storage::page_cache::Pages<T>}::{impl core::ops::function::FnOnce<(&'_0 leap_kernel::storage::page_cache::Pages<T>,), leap_kernel::storage::page_cache::Pages<T>> for for<'_0_1> leap_kernel::storage::page_cache::{leap_kernel::storage::page_cache::Pages<T>}::share<'_0_1, T>}::call_once]:
    Source: 'src/storage/page_cache.rs', lines 66:4-68:5 -/
axiom
  storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once
  {T : Type _} :
  Unit → storage.page_cache.Pages T → Result (storage.page_cache.Pages T)

axiom storage.page_cache.Pages.renewed
  {T : Type _} : storage.page_cache.Pages T → Result (storage.page_cache.Pages T)

axiom alloc.sync.Arc.strong_count
  {T : Type _} (A : Type _) : alloc.sync.Arc T → Result Std.Usize

/-- One recorded observation of the backing's bytes and eight-byte start alignment. -/
axiom flat.observe : flat.Mapped → Result ((Slice Std.U8) × Bool)

def flat.Mapped.Insts.CoreCloneClone.clone (backing : flat.Mapped) : Result flat.Mapped :=
  ok backing

/-- Stable backing supplies the bytes of the same recorded slice through every clone. -/
noncomputable def flat.mapped_bytes (backing : flat.Mapped) : Result (Slice Std.U8) := do
  let (bytes, _) ← flat.observe backing
  ok bytes

axiom flat.identity : std.path.Path → Result (core.result.Result (Std.U64 × Std.U64) core.io.error.Error)

/-- The ABI emitted by the stamped kernel's build script. -/
def flat.fingerprint : Result Std.U64 := ok 0x79a6dcfe89d0b0f0#u64

axiom flat.invalidDataError : Str → core.io.error.Error

noncomputable def flat.bad (message : Str) : Result core.io.error.Error :=
  ok (flat.invalidDataError message)

axiom flat.unexpectedEofError : core.io.error.Error

noncomputable def flat.Rejection.into_io : Kernel.flat.Rejection → Result core.io.error.Error
  | .Eof => ok flat.unexpectedEofError
  | .Format => flat.bad (toStr "unsupported kernel base format")
  | .HashOrAbi => flat.bad (toStr "kernel base hash or ABI mismatch")
  | .Identity => flat.bad (toStr "kernel base export identity mismatch")
  | .DeclarationCount => flat.bad (toStr "declaration count too large")
  | .Size => flat.bad (toStr "kernel base size mismatch")
  | .SectionSize => flat.bad (toStr "section size overflow")
  | .Directory => flat.bad (toStr "invalid section directory")
  | .SectionOffset => flat.bad (toStr "section offset overflow")
  | .SectionBounds => flat.bad (toStr "section exceeds file bounds")
  | .SectionCount => flat.bad (toStr "section count too large")
  | .Counts => flat.bad (toStr "inconsistent kernel base counts")
  | .HintIndex => flat.bad (toStr "inconsistent kernel base hint index")
  | .TableCapacity => flat.bad (toStr "invalid base table capacity")

noncomputable def bytemuck.cast_slice {A B : Type _} (_ : bytemuck.no_uninit.NoUninit A)
    (_ : bytemuck.anybitpattern.AnyBitPattern B) (s : Slice A) : Result (Slice B) :=
  KernelModel.FlatCast.castSection s

axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold
  {T : Type _} {Acc : Type _} {Fold : Type _} {N : Std.Usize}
  (opsfunctionFnMutFoldPairAccInst : core.ops.function.FnMut Fold (Acc × T)
  Acc) :
  core.array.iter.IntoIter T N → Acc → Fold → Result Acc

axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.fold
  {A : Type _} {B : Type _} {Acc : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutFPairAccInst : core.ops.function.FnMut F (Acc ×
  Clause0_Item) Acc) :
  core.iter.adapters.chain.Chain A B → Acc → F → Result Acc

axiom
  core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.fold
  {I : Type _} {Acc : Type _} {Fold : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFoldPairAccPairUsizeClause0_ItemAccInst :
  core.ops.function.FnMut Fold (Acc × (Std.Usize × Clause0_Item)) Acc) :
  core.iter.adapters.enumerate.Enumerate I → Acc → Fold → Result Acc

axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.fold
  {I : Type _} {P : Type _} {Acc : Type _} {Fold : Type _} {Clause0_Item :
  Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFoldPairAccInst
  : core.ops.function.FnMut Fold (Acc × Clause0_Item) Acc) :
  core.iter.adapters.filter.Filter I P → Acc → Fold → Result Acc

axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.fold
  {B : Type _} {I : Type _} {F : Type _} {Acc : Type _} {G : Type _}
  {Clause0_Item : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B) (opsfunctionFnMutGPairAccInst : core.ops.function.FnMut G
  (Acc × B) Acc) :
  core.iter.adapters.map.Map I F → Acc → G → Result Acc

axiom core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.fold
  {I : Type _} {Acc : Type _} {F : Type _} {Clause0_Clause0_Item : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
  core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutFPairAccInst : core.ops.function.FnMut F (Acc ×
  Clause0_Clause0_Item) Acc) :
  core.iter.adapters.rev.Rev I → Acc → F → Result Acc

axiom
  core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.fold
  {I : Type _} {P : Type _} {AAA : Type _} {FFF : Type _} {Clause0_Item :
  Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFFFPairAAAInst
  : core.ops.function.FnMut FFF (AAA × Clause0_Item) AAA) :
  core.iter.adapters.take_while.TakeWhile I P → AAA → FFF → Result AAA

axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.fold
  {A : Type _} {B : Type _} {Acc : Type _} {F : Type _} {Clause0_Item : Type _}
  {Clause1_Item : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause1_Item) (opsfunctionFnMutFPairAccPairAccInst : core.ops.function.FnMut
  F (Acc × (Clause0_Item × Clause1_Item)) Acc) :
  core.iter.adapters.zip.Zip A B → Acc → F → Result Acc

axiom core.iter.traits.iterator.Iterator.fold.default
  {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × Clause0_Item) B)
  :
  Self → B → F → Result B

axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.fold
  {T : Type _} {A : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × T) B) :
  alloc.vec.drain.Drain T A → B → F → Result B

axiom alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold
  {T : Type _} {A : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × T) B) :
  alloc.vec.into_iter.IntoIter T → B → F → Result B

axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.fold
  {K : Type _} {V : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFPairBPairSharedAKSharedAVBInst :
  core.ops.function.FnMut F (B × (K × V)) B) :
  std.collections.hash.map.Iter K V → B → F → Result B

axiom alloc.string.FromUtf8Error.Insts.CoreFmtDebug.fmt
  :
  alloc.string.FromUtf8Error → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- The BLAKE3 digest of these bytes at the artifact format boundary. -/
axiom parse.artifact.io.blake3Digest : Slice Std.U8 → Array Std.U8 32#usize

noncomputable def parse.artifact.io.section_hash (bytes : Slice Std.U8) : Result (Array Std.U8 32#usize) :=
  ok (parse.artifact.io.blake3Digest bytes)

axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.fold
  {B : Type _} {F : Type _} (coreopsfunctionFnMutFPairBValueBInst :
  core.ops.function.FnMut F (B × json.Value) B) :
  json.Elements → B → F → Result B

axiom snapshot.pages.decoded_bytes
  {T : Type _} (FootprintInst : snapshot.pages.Footprint T) :
  Slice T → Result Std.Usize

axiom snapshot.KEPT_BASES : Result Std.Usize

axiom snapshot.path : std.path.Path → Result std.path.PathBuf

axiom snapshot.prune_bases
  : std.path.Path → Result (core.result.Result Unit core.io.error.Error)

axiom snapshot.create
  :
  std.path.Path → Result (core.result.Result std.path.PathBuf
    core.io.error.Error)

axiom snapshot.write
  :
  parse.Input → std.path.Path → Result (core.result.Result Unit
    core.io.error.Error)

axiom snapshot.write_image
  {T0 : Type _} {T1 : Type _}
  (coreopsfunctionFnOnceT0TupleBufWriterFileResultBufWriterFileErrorInst :
  core.ops.function.FnOnce T0 (alloc.io.buffered.bufwriter.BufWriter
  std.fs.File) (core.result.Result (alloc.io.buffered.bufwriter.BufWriter
  std.fs.File) core.io.error.Error))
  (coreopsfunctionFnOnceT1TupleResultTupleErrorInst : core.ops.function.FnOnce
  T1 Unit (core.result.Result Unit core.io.error.Error)) :
  std.path.Path → T0 → T1 → Result (core.result.Result Unit
    core.io.error.Error)

axiom snapshot.Staged.Insts.CoreOpsDropDrop.drop
  : snapshot.Staged → Result snapshot.Staged

axiom snapshot.load_mapped
  :
  std.path.Path → alloc.sync.Arc (Dyn (fun _dyn => core.convert.AsRef _dyn
    (Slice Std.U8))) → core.num.nonzero.NonZero Std.Usize
    core.num.niche_types.NonZeroUsizeInner → Result (core.result.Result
    parse.Input core.io.error.Error)

axiom snapshot.from_export_image
  :
  alloc.sync.Arc flat.Image → core.num.nonzero.NonZero Std.Usize
    core.num.niche_types.NonZeroUsizeInner → Result (core.result.Result
    parse.Input core.io.error.Error)

axiom snapshot.BOOTSTRAP_SOURCE : Result (Std.U64 × Std.U64)

axiom snapshot.write_bootstrap
  :
  parse.Input → std.path.Path → Slice (Std.U32 × (Array Std.U8 32#usize)) →
    Array Std.U8 32#usize → Result (core.result.Result Unit
    core.io.error.Error)

axiom snapshot.load_bootstrap_mapped
  :
  alloc.sync.Arc (Dyn (fun _dyn => core.convert.AsRef _dyn (Slice Std.U8))) →
    Slice (Std.U32 × (Array Std.U8 32#usize)) → Array Std.U8 32#usize →
    core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner →
    Result (core.result.Result parse.Input core.io.error.Error)

axiom snapshot.load_bootstrap_mapped_root
  :
  alloc.sync.Arc (Dyn (fun _dyn => core.convert.AsRef _dyn (Slice Std.U8))) →
    Slice (Std.U32 × (Array Std.U8 32#usize)) → Array Std.U8 32#usize →
    core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner →
    Result (core.result.Result parse.Input core.io.error.Error)

/-- The host constructs an io::Error of kind Other with the supplied message. -/
axiom snapshot.thaw.otherError : Str → core.io.error.Error

noncomputable def snapshot.thaw.refused (message : Str) : Result core.io.error.Error :=
  ok (snapshot.thaw.otherError message)

axiom storage.page_cache.Pages.new
  {T : Type _} {D : Type _} (DecoderInst : storage.Decoder D T) :
  alloc.sync.Arc flat.Image → Std.Usize → Result (storage.page_cache.Pages T)

axiom alloc.sync.Arc.ptr_eq
  {T : Type _} (A : Type _) : alloc.sync.Arc T → alloc.sync.Arc T → Result Bool

axiom core.io.write.Write.write_all.default
  {Self : Type _} (WriteInst : core.io.write.Write Self) :
  Self → Slice Std.U8 → Result ((core.result.Result Unit core.io.error.Error) ×
    Self)

axiom storage.producer.Arena.image_prefix
  {T : Type _} :
  verified_arena.Arena T → Result (Option ((alloc.sync.Arc flat.Image) ×
    Std.Usize))

axiom storage.producer.Arena.with_uncached
  {T : Type _} {R : Type _} {T2 : Type _}
  (coreopsfunctionFnOnceT2TupleShared0TRInst : core.ops.function.FnOnce T2 T R)
  :
  verified_arena.Arena T → Std.Usize → T2 → Result R

axiom
  storage.producer.Arena.with_uncached0ArcStrTupleArrayU328U32U32write_namesclosureclosure
  {T0 : Type _} (coreiowriteWriteInst : core.io.write.Write T0)
  (coreioseekSeekInst : core.io.seek.Seek T0) :
  verified_arena.Arena (alloc.sync.Arc Str) → Std.Usize →
    snapshot.encode.write_names.closure.closure T0 → Result (((Array Std.U32
    8#usize) × Std.U32 × Std.U32) ×
    (snapshot.encode.write_names.closure.closure T0))

axiom
  storage.producer.Arena.with_uncached0NameKeyTupleArrayU328U32U32write_namesclosure
  {T0 : Type _} (coreiowriteWriteInst : core.io.write.Write T0)
  (coreioseekSeekInst : core.io.seek.Seek T0) :
  verified_arena.Arena env.NameKey → Std.Usize →
    snapshot.encode.write_names.closure T0 → Result (((Array Std.U32 8#usize) ×
    Std.U32 × Std.U32) × (snapshot.encode.write_names.closure T0))

axiom
  storage.producer.Arena.with_uncached0NodeTupleU32U32U32U32write_nodesclosure
  {T0 : Type _} (coreiowriteWriteInst : core.io.write.Write T0)
  (coreioseekSeekInst : core.io.seek.Seek T0) :
  verified_arena.Arena expr_ast.Node → Std.Usize →
    snapshot.encode.write_nodes.closure T0 → Result ((Std.U32 × Std.U32 ×
    Std.U32 × Std.U32) × (snapshot.encode.write_nodes.closure T0) ×
    (snapshot.encode.write_nodes.closure T0))

axiom storage.producer.Map.image_prefix
  {K : Type _} {V : Type _} (corehashHashInst : core.hash.Hash K)
  (corecmpEqInst : core.cmp.Eq K) (StableHashInst : storage.StableHash K) :
  storage.Map K V → Result (Option ((alloc.sync.Arc flat.Image) × Std.Usize))

axiom storage.producer.Map.is_overridden_or_removed
  {K : Type _} {V : Type _} (corehashHashInst : core.hash.Hash K)
  (corecmpEqInst : core.cmp.Eq K) (StableHashInst : storage.StableHash K) :
  storage.Map K V → K → Result Bool

axiom storage.producer.Map.sorted_local_entries
  {K : Type _} {V : Type _} (corehashHashInst : core.hash.Hash K)
  (corecmpEqInst : core.cmp.Eq K) (StableHashInst : storage.StableHash K)
  (corecmpOrdInst : core.cmp.Ord K) :
  storage.Map K V → Result (alloc.vec.Vec (K × V))

axiom
  storage.producer.Map.try_for_each_sorted_uncached0U32ArcDeclErrorwrite_declsclosure
  {T0 : Type _} (corehashHashU32Inst : core.hash.Hash Std.U32)
  (corecmpEqU32Inst : core.cmp.Eq Std.U32) (StableHashU32Inst :
  storage.StableHash Std.U32) (corecmpOrdU32Inst : core.cmp.Ord Std.U32)
  (corecloneCloneU32Inst : core.clone.Clone Std.U32) (coreiowriteWriteInst :
  core.io.write.Write T0) (coreioseekSeekInst : core.io.seek.Seek T0) :
  storage.Map Std.U32 (alloc.sync.Arc env.Decl) →
    snapshot.encode.write_decls.closure T0 → Result ((core.result.Result Unit
    core.io.error.Error) × (snapshot.encode.write_decls.closure T0) ×
    (snapshot.encode.write_decls.closure T0) ×
    (snapshot.encode.write_decls.closure T0) ×
    (snapshot.encode.write_decls.closure T0))
