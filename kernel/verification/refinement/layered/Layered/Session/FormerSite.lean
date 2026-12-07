import Layered.Session.BlockEntry

/-!
# The prefix of `add_typed` up to the former check

`formerSite inp blk` runs the generated bind sequence of `add_typed inp blk` through `check_block`,
`generate_nested`, `generate` and `generate_inner` (on the nonempty branch through
`with_saved_decls`, `guarded` and `generate_auxiliary`) up to the call of
`check_formers_and_domains`, and throws that call's arguments there. Every preceding bind is the
generated one lifted into `ExceptT FormerArgs Result`, so the calls before the site run once at their
original arguments; ordinary refusals before the site return as in Rust, and the exception bypasses
the return continuations of the enclosing calls.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel

namespace Layered.Session

noncomputable section

/-- The arguments of `check_formers_and_domains` at its call in `generate_inner`. -/
structure FormerArgs where
  ck : check.Checker
  inds : Slice inductive.Ind
  ctors : Slice inductive.Ctor
  np : Usize

/-- Computations cut at the former check. -/
def FormerCut (α : Type) : Type := ExceptT FormerArgs Result α

instance : Monad FormerCut := inferInstanceAs (Monad (ExceptT FormerArgs Result))
instance : MonadExceptOf FormerArgs FormerCut := inferInstanceAs (MonadExceptOf FormerArgs (ExceptT FormerArgs Result))
instance (α : Type) : Lean.Order.CCPO (FormerCut α) := inferInstanceAs (Lean.Order.CCPO (ExceptT FormerArgs Result α))
instance : Lean.Order.MonoBind FormerCut := inferInstanceAs (Lean.Order.MonoBind (ExceptT FormerArgs Result))

/-- A generated bind inside the cut. -/
def liftR {α : Type} (x : Result α) : FormerCut α := ExceptT.lift x

/-- The run of a cut computation. -/
def FormerCut.run {α : Type} (x : FormerCut α) : Result (Except FormerArgs α) := ExceptT.run x

/-- `generate_inner` up to the former check, which it always reaches. -/
def generateInnerCut (input : parse.Input) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) :
    FormerCut Empty :=
  liftR (core.slice.Slice.iter inds) >>= fun i =>
  liftR (core.iter.traits.iterator.Iterator.map.default
    (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
    inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32 i ()) >>= fun m =>
  liftR (core.iter.traits.iterator.Iterator.collect.default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
    inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32)
    (core.iter.traits.collect.FromIteratorVec U32) m) >>= fun _ =>
  liftR (Slice.index_usize inds 0#usize) >>= fun i1 =>
  liftR (Slice.index_usize inds 0#usize) >>= fun paramInd =>
  liftR (alloc.vec.CloneVec.clone core.clone.CloneU32 paramInd.d.params) >>= fun ps =>
  liftR (term.Terms.param_levels input.t (alloc.vec.Vec.deref ps)) >>= fun (_, t) =>
  liftR (Slice.index_usize inds 0#usize) >>= fun safetyInd =>
  liftR (parse.views.Input.context { input with t }) >>= fun (context, input1) =>
  liftR (lift (alloc.sync.Arc.deref context)) >>= fun c =>
  liftR (parse.Input.package_store input1 c) >>= fun (store, input2) =>
  liftR (core.mem.take term.Terms.Insts.CoreDefaultDefault input2.t) >>= fun (t1, _) =>
  liftR (lift (alloc.sync.Arc.deref context)) >>= fun c1 =>
  liftR (alloc.vec.CloneVec.clone core.clone.CloneU32 ps) >>= fun v =>
  liftR (check.Checker.with_safety t1 input2.env c1 store v safetyInd.d.unsafe_) >>= fun ck =>
  throw ⟨ck, inds, ctors, i1.params⟩

/-- `with_saved_decls` of the auxiliary generation up to the former check: the save, the guard, the
closure and `generate_auxiliary` run `generate` over the expanded families. -/
def savedAuxiliaryCut (input : parse.Input) (nested : inductive.Nested) : FormerCut Empty :=
  liftR (env.Environment.save_decls input.env) >>= fun (_, e) =>
  let self := { input with env := e }
  let (_, b) := core.mem.replace self.transaction_failed true
  generateInnerCut { self with transaction_failed := b } (alloc.vec.Vec.deref nested.inds)
    (alloc.vec.Vec.deref nested.ctors)

/-- `generate_nested` on generated records up to the former check; its ordinary returns before the
site are refusals. -/
def generateNestedCut (input : parse.Input) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice U32) : FormerCut (error_ast.Error error.Diagnostic × parse.Input) :=
  liftR (inductive.Nested.new input inds ctors) >>= fun (r, input1) =>
  match r with
  | .Err e => pure (e, input1)
  | .Ok val =>
    liftR (inductive.Nested.replace_ctors val input1) >>= fun (r1, val1, input2) =>
    match r1 with
    | .Err e => pure (e, input2)
    | .Ok _ =>
      liftR (inductive.Nested.group_order val1 input2) >>= fun r2 =>
      match r2 with
      | .Err e => pure (e, input2)
      | .Ok _ =>
        let nnested := alloc.vec.Vec.len val1.mapping
        if nnested = 0#usize then
          generateInnerCut input2 inds ctors >>= fun x => nomatch x
        else
          liftR (inductive.Nested.set_nested_count val1 nnested) >>= fun nested =>
          liftR (inductive.Nested.recursor_names nested input2 inds recnames) >>= fun (r3, input3) =>
          match r3 with
          | .Err e => pure (e, input3)
          | .Ok _ => savedAuxiliaryCut input3 nested >>= fun x => nomatch x

/-- `check_block` on generated records up to the former check. -/
def checkBlockCut (input : parse.Input) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) :
    FormerCut ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input) :=
  liftR (parse.Input.record_package_verdicts input) >>= fun input1 =>
  liftR (inductive.check_block_closed input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
    .Generated) >>= fun r =>
  match r with
  | .Err _ => pure (r, input1)
  | .Ok _ =>
    liftR (inductive.check_block_literals input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      .Generated) >>= fun (r1, input2) =>
    match r1 with
    | .Err _ => pure (r1, input2)
    | .Ok _ =>
      liftR (lift (Array.to_slice (Std.Array.empty inductive.Rec))) >>= fun s7 =>
      liftR (inductive.reserve_names input2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) s7) >>= fun r2 =>
      match r2 with
      | .Err e => pure (.Err e, input2)
      | .Ok _ =>
        liftR (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice inductive.Ind) inds 0#usize) >>= fun i =>
        liftR (inductive.check_ind_metadata (alloc.vec.Vec.deref inds) header.np
          (alloc.vec.Vec.deref header.ps) (alloc.vec.Vec.deref header.names) i.d.unsafe_) >>= fun r3 =>
        match r3 with
        | .Err _ => pure (r3, input2)
        | .Ok _ =>
          liftR (inductive.check_ctor_params input2 (alloc.vec.Vec.deref ctors)
            (alloc.vec.Vec.deref header.ps) header.np (alloc.vec.Vec.deref header.names)
            (alloc.vec.Vec.deref header.levels) i.d.unsafe_) >>= fun r4 =>
          match r4 with
          | .Err _ => pure (r4, input2)
          | .Ok _ =>
            liftR (inductive.reject_block_nested_names input2 (alloc.vec.Vec.deref inds)
              (alloc.vec.Vec.deref ctors)) >>= fun r5 =>
            match r5 with
            | .Err _ => pure (r5, input2)
            | .Ok _ =>
              liftR (inductive.reserved_recursor_names input2 (alloc.vec.Vec.deref header.names)) >>=
                fun (recnames, input4) =>
              liftR (inductive.check_recursor_names input4 (alloc.vec.Vec.deref recnames)
                (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref ctors)) >>= fun r6 =>
              match r6 with
              | .Err _ => pure (r6, input4)
              | .Ok _ =>
                generateNestedCut input4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
                  (alloc.vec.Vec.deref recnames) >>= fun (e, input5) =>
                pure (.Err e, input5)

/-- The loop of `add_typed` over the submitted families up to the former check. -/
def addTypedLoopCut (iter : alloc.vec.into_iter.IntoIter declaration.Inductive) (input : parse.Input)
    (i : U32) (names : alloc.vec.Vec U32) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) :
    FormerCut ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input) :=
  liftR (alloc.vec.into_iter.IteratorIntoIter.next iter) >>= fun (o, iter1) =>
  match o with
  | none =>
    liftR (inductive.block_header input (alloc.vec.Vec.deref inds)) >>= fun (r, input1) =>
    match r with
    | .Err e => pure (.Err e, input1)
    | .Ok val =>
      liftR (inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors) >>= fun r1 =>
      match r1 with
      | .Err e => pure (.Err e, input1)
      | .Ok val1 => checkBlockCut input1 inds val1 val
  | some i1 =>
    liftR (core.slice.Slice.iter (alloc.vec.Vec.deref i1.constructors)) >>= fun i2 =>
    liftR (core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter declaration.Constructor)
      inductive.add_typed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ConstructorU32 i2 ()) >>= fun m =>
    liftR (core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter declaration.Constructor)
      inductive.add_typed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ConstructorU32)
      (core.iter.traits.collect.FromIteratorVec U32) m) >>= fun ctor_names =>
    liftR (declaration.Signature.into_decl i1.signature input env.Kind.Axiom i1.unsafe_ false) >>= fun r =>
    match r with
    | .Err e => pure (.Err e, input)
    | .Ok val =>
      liftR (lift (UScalar.cast .Usize i)) >>= fun i3 =>
      liftR (lift (UScalar.cast .Usize i1.indices)) >>= fun i4 =>
      liftR (alloc.vec.CloneVec.clone core.clone.CloneU32 names) >>= fun v =>
      liftR (alloc.vec.Vec.push inds
        ({ d := val, params := i3, indices := i4, ctors := ctor_names, nested := 0#usize,
           recursive := false, reflexive := false, all := v } : inductive.Ind)) >>= fun inds1 =>
      liftR (alloc.vec.IntoIteratorVec.into_iter i1.constructors) >>= fun ii =>
      liftR (core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorVecIntoIter declaration.Constructor) ii) >>= fun iter2 =>
      liftR (inductive.add_typed_loop0_loop0 iter2 input i names inds1 ctors iter1
        i1.indices i1.unsafe_ i1.signature.name) >>= fun s1 =>
      match s1 with
      | Sum.inl v1 => addTypedLoopCut iter1 input i names inds1 v1
      | Sum.inr r1 => pure (r1, input)
partial_fixpoint

/-- `add_typed inp blk` up to the former check. -/
def formerSite (input : parse.Input) (block : declaration.InductiveBlock) :
    FormerCut ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input) :=
  liftR (core.slice.Slice.iter (alloc.vec.Vec.deref block.types)) >>= fun i =>
  liftR (core.iter.traits.iterator.Iterator.map.default
    (core.iter.traits.iterator.IteratorSliceIter declaration.Inductive)
    inductive.add_typed.closure.Insts.CoreOpsFunctionFnMutTupleShared0InductiveU32 i ()) >>= fun m =>
  liftR (core.iter.traits.iterator.Iterator.collect.default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter declaration.Inductive)
    inductive.add_typed.closure.Insts.CoreOpsFunctionFnMutTupleShared0InductiveU32)
    (core.iter.traits.collect.FromIteratorVec U32) m) >>= fun names =>
  liftR (alloc.vec.IntoIteratorVec.into_iter block.types) >>= fun iter =>
  addTypedLoopCut iter input block.params names (alloc.vec.Vec.new inductive.Ind)
    (alloc.vec.Vec.new inductive.Ctor)

end

end Layered.Session
