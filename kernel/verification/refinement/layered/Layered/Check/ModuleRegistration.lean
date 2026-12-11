import Layered.Check.Iter

/-! # Declaration keys in artifact registration order -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_index_val vec_push_val slice_index_val usize_wrapping_succ_val)

namespace Layered.Check

private def ctorNames (t : declaration.Inductive) : List U32 :=
  t.constructors.val.map (·.signature.name)

private def familyNames (t : declaration.Inductive) : List U32 :=
  t.signature.name :: ctorNames t

private theorem shared_vec_iter_rest {T : Type} {v : alloc.vec.Vec T} {iter : core.slice.iter.Iter T}
    (call : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      alloc.alloc.Global v = Result.ok iter) :
    sliceRest iter = v.val := by
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at call
  unfold core.slice.Slice.iter at call
  cases Result.ok_injective call
  rfl

private theorem constructor_names_loop :
    ∀ (iter : core.slice.iter.Iter declaration.Constructor) (names out : alloc.vec.Vec U32),
      declaration.Declaration.names_loop0_loop0 iter names = Result.ok out →
      out.val = names.val ++ (sliceRest iter).map (·.signature.name) := by
  partial_induct declaration.Declaration.names_loop0_loop0
  intro loop ih iter names out call
  obtain ⟨⟨item, next⟩, pop, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases hs : sliceRest iter with
  | nil =>
    rw [hs] at head
    subst item
    cases Result.ok_injective call
    simp
  | cons c cs =>
    rw [hs] at head tail
    subst item
    obtain ⟨added, push, rest⟩ := bind_eq_ok call
    rw [ih next added out rest, vec_push_val push, tail]
    simp only [List.tail_cons, List.map_cons, List.append_assoc, List.singleton_append]

private theorem family_names_loop :
    ∀ (iter : core.slice.iter.Iter declaration.Inductive) (names types out formers : alloc.vec.Vec U32),
      declaration.Declaration.names_loop0 iter names types = Result.ok (out, formers) →
      out.val = names.val ++ (sliceRest iter).flatMap familyNames ∧
      formers.val = types.val ++ (sliceRest iter).map (·.signature.name) := by
  partial_induct declaration.Declaration.names_loop0
  intro loop ih iter names types out formers call
  obtain ⟨⟨item, next⟩, pop, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases hs : sliceRest iter with
  | nil =>
    rw [hs] at head
    subst item
    cases Result.ok_injective call
    simp
  | cons t ts =>
    rw [hs] at head tail
    subst item
    obtain ⟨names', pushName, call⟩ := bind_eq_ok call
    obtain ⟨types', pushType, call⟩ := bind_eq_ok call
    obtain ⟨ci, started, call⟩ := bind_eq_ok call
    obtain ⟨names'', addedCtors, call⟩ := bind_eq_ok call
    obtain ⟨outNames, outTypes⟩ := ih next names'' types' out formers call
    rw [outNames, constructor_names_loop ci names' names'' addedCtors, outTypes, vec_push_val pushName,
      vec_push_val pushType, shared_vec_iter_rest started, tail]
    simp only [List.tail_cons, List.flatMap_cons, List.map_cons, List.append_assoc,
      familyNames, ctorNames, List.cons_append, List.nil_append, and_self]

/-- The registration input enumerates each former immediately before its own
constructors, and supplies the former list separately for recursor registration. -/
theorem declaration_inductive_names {block : declaration.InductiveBlock}
    {names types : alloc.vec.Vec U32} (call : declaration.Declaration.names (.Inductive block) = Result.ok (names, types)) :
    names.val = block.types.val.flatMap (fun t => t.signature.name :: t.constructors.val.map (·.signature.name)) ∧
    types.val = block.types.val.map (·.signature.name) := by
  unfold declaration.Declaration.names at call
  dsimp only at call
  obtain ⟨iter, started, call⟩ := bind_eq_ok call
  have listed := family_names_loop iter _ _ names types call
  rw [shared_vec_iter_rest started] at listed
  exact listed

/-- Registration order and canonical public-role order contain the same keys
with the same multiplicities. Generated recursor keys are appended in both. -/
theorem declaration_inductive_role_order {block : declaration.InductiveBlock}
    {names types : alloc.vec.Vec U32} (call : declaration.Declaration.names (.Inductive block) = Result.ok (names, types))
    (recursors : List U32) :
    (names.val ++ recursors).Perm (types.val ++ block.types.val.flatMap ctorNames ++ recursors) := by
  obtain ⟨decls, formers⟩ := declaration_inductive_names call
  rw [decls, formers]
  apply List.Perm.append_right
  generalize block.types.val = fs
  induction fs with
  | nil => exact .refl _
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    apply List.Perm.cons
    exact (ih.append_left (ctorNames t)).trans (by
      simp only [← List.append_assoc]
      exact (List.perm_append_comm).append_right _)

/-- The primary recursor keys are generated from the actual former keys in
order. Each allocation uses the environment returned by the preceding one. -/
inductive PrimaryRecursorNames : List U32 → parse.Input → List U32 → parse.Input → Prop where
  | nil {input} : PrimaryRecursorNames ([] : List _) input ([] : List _) input
  | cons {parents input generated after parent key env'}
      (allocated : env.Environment.str_name input.env parent (toStr "rec") = Result.ok (key, env'))
      (rest : PrimaryRecursorNames parents { input with env := env' } generated after) :
      PrimaryRecursorNames (parent :: parents) input (key :: generated) after

theorem register_primary_recursors (types : Slice U32) :
    ∀ (input : parse.Input) (prior : alloc.vec.Vec U32) (i : Usize)
      (after : parse.Input) (out : alloc.vec.Vec U32) (endIdx : Usize),
      parse.views.Input.register_installed_loop0 types input prior i = Result.ok (after, out, endIdx) →
      ∃ generated, out.val = prior.val ++ generated ∧ endIdx.val = max i.val types.val.length ∧
        PrimaryRecursorNames (types.val.drop i.val) input generated after := by
  partial_induct parse.views.Input.register_installed_loop0
  intro loop ih input prior i after out endIdx call
  dsimp only at call
  by_cases more : i < Slice.len types
  · simp only [more, ↓reduceIte] at call
    obtain ⟨parent, lookedUp, call⟩ := bind_eq_ok call
    obtain ⟨⟨key, env'⟩, named, call⟩ := bind_eq_ok call
    obtain ⟨tail, pushed, call⟩ := bind_eq_ok call
    simp only [lift, bind_ok] at call
    let next := i.wrapping_add 1#usize
    obtain ⟨bound, parentAt⟩ := slice_index_val lookedUp
    have advance : next.val = i.val + 1 := usize_wrapping_succ_val i bound (by scalar_tac)
    obtain ⟨keys, outKeys, endAt, rest⟩ := ih _ tail next after out endIdx call
    refine ⟨key :: keys, ?_, ?_, ?_⟩
    · simp only [outKeys, vec_push_val pushed, List.append_assoc, List.singleton_append]
    · rw [endAt, advance]
      omega
    · rw [List.drop_eq_getElem_cons bound, ← parentAt, ← advance]
      exact .cons named rest
  · simp only [more, ↓reduceIte] at call
    cases Result.ok_injective call
    have tested : ¬ i.val < (Slice.len types).val := more
    have done : types.val.length ≤ i.val := by simpa only [Slice.len_val, Nat.not_lt] using tested
    rw [List.drop_eq_nil_of_le done, Nat.max_eq_left done]
    exact ⟨[], by simp, rfl, .nil⟩

/-- Auxiliary recursor registration appends the first former's generated
children in their actual suffix order. -/
inductive AuxiliaryRecursorNames (parent : U32) :
    Nat → parse.Input → List U32 → parse.Input → Prop where
  | nil {k input} : AuxiliaryRecursorNames parent k input ([] : List _) input
  | cons {k input generated after initial suffix text key env'} {digits : U64}
      (seed : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "rec_") = Result.ok initial)
      (num : digits.val = k + 1)
      (decimal : env.push_decimal initial digits = Result.ok suffix)
      (deref : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref suffix = Result.ok text)
      (allocated : env.Environment.str_name input.env parent text = Result.ok (key, env'))
      (rest : AuxiliaryRecursorNames parent (k + 1) { input with env := env' } generated after) :
      AuxiliaryRecursorNames parent k input (key :: generated) after

theorem register_auxiliary_recursors (first parent : U32) (firstCount nested : Usize) :
    ∀ (input : parse.Input) (prior : alloc.vec.Vec U32) (k : Usize)
      (after : parse.Input) (out : alloc.vec.Vec U32),
      parse.views.Input.register_installed_loop1 input prior firstCount first parent nested k = Result.ok (after, out) →
      ∃ generated, out.val = prior.val ++ generated ∧ generated.length = nested.val - k.val ∧
        AuxiliaryRecursorNames parent k.val input generated after := by
  partial_induct parse.views.Input.register_installed_loop1
  intro loop ih input prior k after out call
  dsimp only at call
  by_cases more : k < nested
  · simp only [more, ↓reduceIte, lift, bind_ok] at call
    obtain ⟨initial, seed, call⟩ := bind_eq_ok call
    obtain ⟨suffix, decimal, call⟩ := bind_eq_ok call
    obtain ⟨text, deref, call⟩ := bind_eq_ok call
    obtain ⟨⟨key, env'⟩, named, call⟩ := bind_eq_ok call
    obtain ⟨tail, pushed, call⟩ := bind_eq_ok call
    let next := k.wrapping_add 1#usize
    have increment : next.val = k.val + 1 := usize_wrapping_succ_val k (show k.val < nested.val from more)
      (by scalar_tac)
    have digits : (UScalar.cast .U64 next).val = next.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have bound := next.hBounds
      simp only [UScalarTy.numBits] at bound ⊢
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] at bound <;> omega
    obtain ⟨keys, outKeys, size, rest⟩ := ih _ tail next after out call
    refine ⟨key :: keys, ?_, ?_, .cons seed (digits.trans increment) decimal deref named ?_⟩
    · simp only [outKeys, vec_push_val pushed, List.append_assoc, List.singleton_append]
    · simp only [List.length_cons, size, increment]
      have := show k.val < nested.val from more
      omega
    · rw [← increment]
      exact rest
  · simp only [more, ↓reduceIte] at call
    cases Result.ok_injective call
    have done : nested.val ≤ k.val := Nat.le_of_not_gt more
    exact ⟨[], by simp, by simp only [List.length_nil, Nat.sub_eq_zero_of_le done], .nil⟩

/-- The registration calls for a settled block use each member's installed
key and the display read at that point in the registration sequence. -/
inductive RegisterBlockRows : List U32 → parse.Input → parse.Input → Prop where
  | nil {input} : RegisterBlockRows ([] : List _) input input
  | cons {key display rest input named changed views after}
      (displayed : parse.views.Input.display_name input key = Result.ok (display, named))
      (written : parse.views.ModuleViews.register named.views key display named.env = Result.ok (changed, views))
      (following : RegisterBlockRows rest { named with views } after) :
      RegisterBlockRows (key :: rest) input after

theorem register_installed_rows (installed : alloc.vec.Vec U32) :
    ∀ (input : parse.Input) (changed : Bool) (i : Usize) (after : parse.Input) (changed' : Bool),
      parse.views.Input.register_installed_loop2 input installed changed i = Result.ok (after, changed') →
      RegisterBlockRows (installed.val.drop i.val) input after := by
  partial_induct parse.views.Input.register_installed_loop2
  intro loop ih input changed i after changed' call
  dsimp only at call
  by_cases more : i < alloc.vec.Vec.len installed
  · simp only [more, ↓reduceIte] at call
    obtain ⟨key, indexed, call⟩ := bind_eq_ok call
    simp only [lift, bind_ok] at call
    obtain ⟨⟨display, named⟩, read, call⟩ := bind_eq_ok call
    obtain ⟨⟨regChanged, views⟩, written, call⟩ := bind_eq_ok call
    rw [alloc.vec.Vec.index_slice_index] at indexed
    obtain ⟨within, lookup⟩ := vec_index_val indexed
    let next := i.wrapping_add 1#usize
    have advance : next.val = i.val + 1 := usize_wrapping_succ_val i within (by scalar_tac)
    rw [List.drop_eq_getElem_cons within, ← lookup, ← advance]
    exact .cons read written (ih _ _ next after changed' call)
  · simp only [more, ↓reduceIte] at call
    cases Result.ok_injective call
    have tested : ¬ i.val < (alloc.vec.Vec.len installed).val := more
    have done : installed.val.length ≤ i.val := by
      simpa only [alloc.vec.Vec.len_val, Nat.not_lt] using tested
    rw [List.drop_eq_nil_of_le done]
    exact .nil

end Layered.Check
