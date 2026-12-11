import Layered.Check.ModuleDirectory
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.ModuleOwnerTrace
import Layered.Check.IntoDecl
import Layered.Check.PackageContext

/-! # The cursor across artifact block publication -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_index_val)

namespace Layered.Check.ModuleCodec

private abbrev Reader := parse.artifact.wire.Reader
private abbrev BlockReader := parse.artifact.decls.BlockReader
private abbrev Group := parse.artifact.decls.Group
private abbrev Directory := parse.artifact.decls.Directory

local macro "open_publication " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

local macro "reject_publication " h:ident : tactic => `(tactic|
  (repeat' first
    | solve | contradiction | cases Result.ok_injective $h:ident
    | (directory_next_bind $h
       obtain ⟨stepValue, stepAt, $h⟩ := bind_eq_ok $h)
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
    | split at $h:ident))

theorem register_artifact_keeps_view_fields {before after : parse.Input} {key display : U32}
    (call : parse.views.Input.register_artifact_declaration before key display = Result.ok after) :
    moduleViewFields after.views = moduleViewFields before.views := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨flag, views⟩, registered, call⟩ := bind_eq_ok call
  simp only [uncurry] at call
  have hv : after.views = views := by
    split at call
    · rw [(refresh_context_progress call).1]
    · cases Result.ok_injective call; rfl
  rw [hv]
  exact (register_view_fields registered).1

private theorem replayed_quotient_publication_frame {input after : parse.Input} {row : env.Decl} {display : U32}
    (call : quotient.check_replayed input row display = Result.ok (.Ok (), after)) :
    Layered.Check.DeclsKept input.env after.env ∧ after.views = input.views ∧ queuedWork after = queuedWork input := by
  unfold quotient.check_replayed at call
  cases kind : row.kind <;> simp only [kind] at call
  all_goals try (simp at call)
  case Quot k =>
    simp only [lift, bind_ok] at call
    iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨primitive, _, call⟩ := bind_eq_ok call
    cases primitive with
    | Err _ =>
      dsimp only at call
      cases Result.ok_injective call
    | Ok _ =>
      dsimp only at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨family, _, call⟩ := bind_eq_ok call
        cases family with
        | Err _ =>
          dsimp only at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
        | Ok _ =>
          dsimp only at call
          iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨named, namesAt, call⟩ := bind_eq_ok call
          cases named with
          | inr stopped =>
            rcases stopped with ⟨status, endInput⟩
            have bad : ∃ e, status = .Err e := by
              split at namesAt
              · iterate 2 obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                obtain ⟨member, _, namesAt⟩ := bind_eq_ok namesAt
                cases member with
                | Ok _ => exact nomatch Result.ok_injective namesAt
                | Err _ =>
                  dsimp only at namesAt
                  obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                  cases Sum.inr.inj (Result.ok_injective namesAt)
                  exact ⟨_, rfl⟩
              · exact nomatch Result.ok_injective namesAt
            obtain ⟨_, rfl⟩ := bad
            cases Result.ok_injective call
          | inl named =>
            rcases named with ⟨environment, mk⟩
            have kept : Layered.Check.DeclsKept input.env environment := by
              split at namesAt
              · obtain ⟨⟨_, namedEnv⟩, nameAt, namesAt⟩ := bind_eq_ok namesAt
                obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                obtain ⟨member, _, namesAt⟩ := bind_eq_ok namesAt
                cases member with
                | Ok _ =>
                  cases Sum.inl.inj (Result.ok_injective namesAt)
                  exact Layered.Check.name_kept nameAt
                | Err _ =>
                  dsimp only at namesAt
                  obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                  exact nomatch Result.ok_injective namesAt
              · cases Sum.inl.inj (Result.ok_injective namesAt)
                exact Layered.Check.DeclsKept.refl _
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨eq, eqAt, call⟩ := bind_eq_ok call
            cases eq with
            | inr stopped =>
              rcases stopped with ⟨status, endInput⟩
              have bad : ∃ e, status = .Err e := by
                split at eqAt
                · obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨provided, _, eqAt⟩ := bind_eq_ok eqAt
                  cases provided with
                  | Ok _ => exact nomatch Result.ok_injective eqAt
                  | Err _ =>
                    dsimp only at eqAt
                    obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                    cases Sum.inr.inj (Result.ok_injective eqAt)
                    exact ⟨_, rfl⟩
                · exact nomatch Result.ok_injective eqAt
              obtain ⟨_, rfl⟩ := bad
              cases Result.ok_injective call
            | inl eq =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨verified, checked⟩, primitiveAt, call⟩ := bind_eq_ok call
              have checkedFrame := Layered.Check.quotient_primitive_frame primitiveAt
              cases verified with
              | Err _ => cases Result.ok_injective call
              | Ok _ =>
                unwind call
                all_goals cases Result.ok_injective call
                all_goals rw [checkedFrame]
                all_goals exact ⟨kept, rfl, rfl⟩

/-- Registering an artifact declaration changes only the module views and, when the registration refreshes the
spelling context, the context and its generation. -/
theorem register_artifact_keeps_input {before after : parse.Input} {key display : U32}
    (call : parse.views.Input.register_artifact_declaration before key display = Result.ok after) :
    after = { before with views := after.views, context := after.context, generations := after.generations } := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨flag, views⟩, -, call⟩ := bind_eq_ok call
  simp only [uncurry] at call
  split at call
  · have h := (refresh_context_progress call).1
    have hv : after.views = views := by rw [h]
    rw [hv]
    exact h
  · cases Result.ok_injective call
    rfl

private theorem partial_registration_outputs {block : BlockReader} {number : U32}
    {reader : Reader} {group partialGroup : Group} {size start index : Usize} :
    ∀ iter input result tail,
      block.read_block_loop0_loop0 iter number input reader group size start index partialGroup =
        Result.ok (result, tail) → tail = reader ∧ result.env = input.env ∧
        moduleViewFields result.views = moduleViewFields input.views ∧
        OwnerRegistrations iter.iter.val input.views result.views ∧
        result.t = input.t ∧ queuedWork result = queuedWork input := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro loop ih iter input result tail call
  dsimp only at call
  obtain ⟨⟨entry, remaining⟩, step, call⟩ := bind_eq_ok call
  rcases Layered.Check.enumIntoIter_next step with ⟨rfl, empty⟩ | ⟨_, key, rfl, order⟩
  · cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl, empty.symm ▸ .nil, rfl, rfl⟩
  · open_publication call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨next, registered, call⟩ := bind_eq_ok call
    obtain ⟨sameReader, envEq, maskEq, trace, terms, work⟩ := ih _ _ _ _ call
    have registrations := OwnerRegistrations.artifact_cons registered trace
    have maskKept := register_artifact_keeps_view_fields registered
    have returned := register_artifact_keeps_input registered
    exact ⟨sameReader, envEq.trans (by rw [returned]), maskEq.trans maskKept, order.symm ▸ registrations,
      terms.trans (by rw [returned]), work.trans (by rw [returned])⟩

private abbrev InsertReturn :=
  (parse.Input × Reader) ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × Reader)

private def insertCursor : InsertReturn → Reader
  | .inl (_, tail) => tail
  | .inr (_, _, tail) => tail

private theorem insert_registration_outputs {directory : Directory} {reader : Reader} {start : Usize} :
    ∀ declarations input index (result : InsertReturn),
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        Result.ok result → insertCursor result = reader ∧
        (∀ out tail, result ≠ .inr (.Ok (), out, tail)) ∧
        (∀ out tail, result = .inl (out, tail) →
          OwnerRegistrations (declarations.val.reverse.map env.Decl.name) input.views out.views ∧ out.t = input.t ∧ queuedWork out = queuedWork input) := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index result call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨remaining, last⟩ := Layered.Check.vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    have empty := List.getLast?_eq_none_iff.mp last.symm
    simp only [empty, List.reverse_nil, List.map_nil]
    exact ⟨rfl, by simp, fun out tail h => by cases h; exact ⟨.nil, rfl, rfl⟩⟩
  | some row =>
    obtain ⟨rows, contents⟩ := List.getLast?_eq_some_iff.mp last.symm
    have restOrder : rest.val = rows := by simp [remaining, contents]
    obtain ⟨⟨status, inserted⟩, insertedAt, call⟩ := bind_eq_ok call
    have insertFrame := (insert_decl_frame insertedAt).1
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      exact ⟨rfl, by simp, by simp⟩
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨registeredInput, registered, call⟩ := bind_eq_ok call
      obtain ⟨cursor, rejected, trace⟩ := ih _ _ _ _ call
      refine ⟨cursor, rejected, fun out tail accepted => ?_⟩
      obtain ⟨registrations, terms, work⟩ := trace out tail accepted
      rw [contents, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
      rw [restOrder] at registrations
      have returned := register_artifact_keeps_input registered
      have views : inserted.views = input.views := by rw [insertFrame]
      have insertedT : inserted.t = input.t := by rw [insertFrame]
      have insertedJobs : queuedWork inserted = queuedWork input := by
        change inserted.jobs = input.jobs
        rw [insertFrame]
      have nextT : registeredInput.t = inserted.t := by rw [returned]
      have nextJobs : queuedWork registeredInput = queuedWork inserted := by
        change _ = inserted.jobs
        rw [returned]
      exact ⟨views ▸ OwnerRegistrations.artifact_cons (before := inserted) registered registrations,
        terms.trans (nextT.trans insertedT), work.trans (nextJobs.trans insertedJobs)⟩

private abbrev PartialNameMap :=
  core.iter.adapters.map.Map (core.slice.iter.Iter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure

private abbrev partialNameIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure.Insts.CoreOpsFunctionFnMutTupleShared2DeclU32

private theorem partial_names_in_order {declarations : alloc.vec.Vec env.Decl}
    {m : PartialNameMap} {names : alloc.vec.Vec U32}
    (sourceAt : Layered.Check.sliceRest m.iter = declarations.val)
    (collected : core.iter.traits.iterator.Iterator.collect.default partialNameIterator
      (core.iter.traits.collect.FromIteratorVec U32) m = Result.ok names) :
    names.val = declarations.val.map env.Decl.name := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at collected
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collected
  obtain ⟨list, elements, collected⟩ := bind_eq_ok collected
  have order := Layered.Check.iterToList_spec
    (Layered.Check.map_pops (f := parse.artifact.decls.BlockReader.read_block.closure.Insts.CoreOpsFunctionFnMutTupleShared2DeclU32)
      Layered.Check.slice_pops (g := fun _ row => row.name) (by
        intro closure row key after called
        cases closure
        cases Result.ok_injective called
        exact ⟨rfl, rfl⟩)) m ([] : List _) list elements
  split at collected
  · cases Result.ok_injective collected
    simpa [alloc.vec.Vec.from_val, sourceAt] using order
  · simp at collected

private abbrev PartialDefinitionMap :=
  core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure_1

private abbrev partialDefinitionIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorVecIntoIter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32

/-- The selected value belongs to the decoded definition in this slot. -/
def RecheckedDefinition (row : env.Decl) (checked : env.Decl × U32) : Prop :=
  checked.1 = row ∧ ∃ hints, row.kind = .Definition checked.2 hints

private theorem partial_definition_list :
    ∀ (m : PartialDefinitionMap) (acc out : List (env.Decl × U32)),
      alloc.vec.FromIteratorVec.iterToList partialDefinitionIterator m acc = Result.ok out →
      ∃ remaining, out = acc.reverse ++ remaining ∧
        List.Forall₂ RecheckedDefinition m.iter.val remaining := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro loop ih m acc out call
  dsimp only at call
  obtain ⟨⟨item, next⟩, nextAt, call⟩ := bind_eq_ok call
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    StdModel.mapIterator, StdModel.mapNext] at nextAt
  obtain ⟨⟨source, remaining⟩, nativeNext, nextAt⟩ := bind_eq_ok nextAt
  change alloc.vec.into_iter.IteratorIntoIter.next m.iter = Result.ok (source, remaining) at nativeNext
  unfold alloc.vec.into_iter.IteratorIntoIter.next at nativeNext
  split at nativeNext
  · rename_i empty
    cases Result.ok_injective nativeNext
    simp only [Aeneas.Std.uncurry_apply_pair] at nextAt
    cases Result.ok_injective nextAt
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    cases Result.ok_injective call
    exact ⟨[], by simp, empty.symm ▸ .nil⟩
  · rename_i row rest pending
    cases Result.ok_injective nativeNext
    open_publication nextAt
    obtain ⟨⟨value, nextFn⟩, mapped, nextAt⟩ := bind_eq_ok nextAt
    change parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32.call_mut
      m.f _ = _ at mapped
    unfold parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32.call_mut
      at mapped
    cases kind : row.kind <;> rw [kind] at mapped <;> dsimp only at mapped <;> try (solve | simp at mapped)
    case Definition decodedValue hints =>
      cases Result.ok_injective mapped
      simp only [Aeneas.Std.uncurry_apply_pair] at nextAt
      cases Result.ok_injective nextAt
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      obtain ⟨remaining, content, paired⟩ := ih _ _ _ call
      have restPaired : List.Forall₂ RecheckedDefinition rest remaining := by
        simpa only [alloc.vec.Vec.from_val] using paired
      exact ⟨(row, decodedValue) :: remaining, by simpa [List.append_assoc] using content,
        pending.symm ▸ .cons ⟨rfl, hints, kind⟩ restPaired⟩

private theorem partial_definitions_in_order {declarations : alloc.vec.Vec env.Decl}
    {m : PartialDefinitionMap} {defs : alloc.vec.Vec (env.Decl × U32)}
    (sourceAt : m.iter = declarations)
    (collected : core.iter.traits.iterator.Iterator.collect.default partialDefinitionIterator
      (core.iter.traits.collect.FromIteratorVec (env.Decl × U32)) m = Result.ok defs) :
    List.Forall₂ RecheckedDefinition declarations.val defs.val := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at collected
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collected
  obtain ⟨list, elements, collected⟩ := bind_eq_ok collected
  obtain ⟨remaining, rfl, paired⟩ := partial_definition_list m ([] : List _) list elements
  split at collected
  · cases Result.ok_injective collected
    rw [← sourceAt]
    simpa only [alloc.vec.Vec.from_val] using paired
  · simp at collected

/-- The selected publication path, viewed at the actual checker and insertion calls. -/
inductive BlockPublication (input output : parse.Input) (group : Group)
    (declarations : alloc.vec.Vec env.Decl) (reader tail : Reader) (start : Usize) : Prop
  | rechecked {defs : alloc.vec.Vec (env.Decl × U32)} {checked : parse.Input}
      (partialGroup : group = .Partial)
      (mask : parse.views.Input.has_partial_axioms input = Result.ok true)
      (operands : List.Forall₂ RecheckedDefinition declarations.val defs.val)
      (check : parse.Input.mutual_definitions input defs = Result.ok (.Ok (), checked))
      (post : output.env = checked.env)
      (saved : moduleViewFields output.views = moduleViewFields checked.views)
      (owners : OwnerRegistrations (declarations.val.map env.Decl.name) checked.views output.views)
      (terms : output.t = checked.t)
      (work : queuedWork output = queuedWork checked) :
      BlockPublication input output group declarations reader tail start
  | inserted {directory : Directory} {checked : parse.Input} {count : Usize}
      {reversed : alloc.vec.Vec env.Decl}
      (order : reversed.val = declarations.val.reverse)
      (kept : Layered.Check.DeclsKept input.env checked.env)
      (saved : checked.views = input.views)
      (checking : checked = input ∨ ∃ row display, declarations.val[0]? = some row ∧
        quotient.check_replayed input row display = Result.ok (.Ok (), checked))
      (terms : output.t = checked.t)
      (work : queuedWork output = queuedWork input)
      (owners : OwnerRegistrations (declarations.val.map env.Decl.name) checked.views output.views)
      (publish : parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory reversed
        { checked with count } reader start 0#usize = Result.ok (.inl (output, tail))) :
      BlockPublication input output group declarations reader tail start

set_option maxHeartbeats 600000 in
-- Invert the nested results for partial groups, inductives and singleton quotient checks.
theorem block_publication_calls {block : BlockReader} {number : U32}
    {input output : parse.Input} {group : Group} {size start : Usize} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : Reader}
    (call : block.read_block_loop0 number input reader group size start declarations size =
      Result.ok (.Ok (), output, tail)) :
    tail = reader ∧ BlockPublication input output group declarations reader tail start := by
  rw [parse.artifact.decls.BlockReader.read_block_loop0.eq_def] at call
  simp only [lt_irrefl, ↓reduceIte] at call
  obtain ⟨isPartial, groupAt, call⟩ := bind_eq_ok call
  obtain ⟨checked, partialAt, call⟩ := bind_eq_ok call
  cases checked with
  | inr accepted =>
    cases Result.ok_injective call
    split at partialAt
    · rename_i selected
      obtain ⟨_, mask, partialAt⟩ := bind_eq_ok partialAt
      split at partialAt
      · rename_i enabled
        obtain ⟨slice, sliced, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨nameMap, mappedNames, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨names, collectedNames, partialAt⟩ := bind_eq_ok partialAt
        have sourceAt : Layered.Check.sliceRest nameMap.iter = declarations.val := by
          cases Result.ok_injective mappedNames
          exact Layered.Check.slice_iter_rest sliced
        have namesInOrder := partial_names_in_order sourceAt collectedNames
        obtain ⟨native, started, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨mapped, mappedAt, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨definitions, collected, partialAt⟩ := bind_eq_ok partialAt
        have nativeAt : native = declarations := (Result.ok_injective started).symm
        have readAt : mapped.iter = declarations := by
          have := Result.ok_injective mappedAt
          cases this
          exact nativeAt
        have operands := partial_definitions_in_order readAt collected
        obtain ⟨⟨status, input'⟩, checked, partialAt⟩ := bind_eq_ok partialAt
        cases status with
        | Err _ => cases Result.ok_injective partialAt
        | Ok _ =>
          open_publication partialAt
          obtain ⟨nativeNames, beganNames, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨enumerated, enumeratedAt, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨⟨_, _⟩, lease, partialAt⟩ := bind_eq_ok partialAt
          cases Result.ok_injective partialAt
          obtain ⟨sameReader, envEq, maskEq, owners, terms, work⟩ := partial_registration_outputs _ _ _ _ lease
          have iterKeys : enumerated.iter.val = declarations.val.map env.Decl.name := by
            cases Result.ok_injective enumeratedAt
            cases Result.ok_injective beganNames
            exact namesInOrder
          rw [iterKeys] at owners
          have selectedGroup : group = .Partial := by
            simp only [selected] at groupAt
            cases group <;>
              simp [parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq,
                parse.artifact.decls.Group.read_discriminant] at groupAt ⊢
          exact ⟨sameReader, .rechecked selectedGroup (enabled ▸ mask) operands checked envEq maskEq owners terms work⟩
      · cases Result.ok_injective partialAt
    · cases Result.ok_injective partialAt
  | inl proceed =>
    cases proceed
    open_publication call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨links, linksAt, call⟩ := bind_eq_ok call
    cases links with
    | inr abort =>
      cases Result.ok_injective call
      reject_publication linksAt
    | inl proceed =>
      cases proceed
      open_publication call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨bootstrap, bootstrapAt, call⟩ := bind_eq_ok call
      cases bootstrap with
      | inr abort =>
        cases Result.ok_injective call
        reject_publication bootstrapAt
      | inl proceed =>
        cases proceed
        open_publication call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨quotient, quotientAt, call⟩ := bind_eq_ok call
        cases quotient with
        | inr abort =>
          cases Result.ok_injective call
          split at quotientAt
          · obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨selected, selectedAt, quotientAt⟩ := bind_eq_ok quotientAt
            cases selected with
            | inl _ => cases Result.ok_injective quotientAt
            | inr _ =>
              cases Result.ok_injective quotientAt
              split at selectedAt
              · iterate 2 obtain ⟨_, _, selectedAt⟩ := bind_eq_ok selectedAt
                obtain ⟨⟨status, _⟩, _, selectedAt⟩ := bind_eq_ok selectedAt
                cases status <;> cases Result.ok_injective selectedAt
              · cases Result.ok_injective selectedAt
          · cases Result.ok_injective quotientAt
        | inl pair =>
          rcases pair with ⟨directory, checked⟩
          have checkedFrame : Layered.Check.DeclsKept input.env checked.env ∧
              checked.views = input.views ∧ queuedWork checked = queuedWork input ∧
              (checked = input ∨ ∃ row display, declarations.val[0]? = some row ∧
                quotient.check_replayed input row display = Result.ok (.Ok (), checked)) := by
            split at quotientAt
            · obtain ⟨row, first, quotientAt⟩ := bind_eq_ok quotientAt
              obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
              obtain ⟨selected, selectedAt, quotientAt⟩ := bind_eq_ok quotientAt
              have chosen : selected = .inl (directory, checked) := by
                cases selected <;> exact Result.ok_injective quotientAt
              subst selected
              split at selectedAt
              · rw [first, bind_ok] at selectedAt
                obtain ⟨_, _, selectedAt⟩ := bind_eq_ok selectedAt
                obtain ⟨⟨status, after⟩, replayed, selectedAt⟩ := bind_eq_ok selectedAt
                cases status with
                | Err _ => exact nomatch Result.ok_injective selectedAt
                | Ok accepted =>
                  cases accepted
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective selectedAt))
                  obtain ⟨kept, views, work⟩ := replayed_quotient_publication_frame replayed
                  obtain ⟨bound, atRow⟩ := vec_index_val first
                  have selected : declarations.val[0]? = some row :=
                    List.getElem?_eq_some_iff.mpr ⟨bound, atRow.symm⟩
                  exact ⟨kept, views, work, .inr ⟨row, _, selected, replayed⟩⟩
              · obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective selectedAt))
                exact ⟨Layered.Check.DeclsKept.refl _, rfl, rfl, .inl rfl⟩
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective quotientAt))
              exact ⟨Layered.Check.DeclsKept.refl _, rfl, rfl, .inl rfl⟩
          open_publication call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨status, _, call⟩ := bind_eq_ok call
          cases status with
          | Err _ =>
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
          | Ok _ =>
            open_publication call
            obtain ⟨installed, registered, call⟩ := bind_eq_ok call
            obtain ⟨frame, rejects, registrations⟩ := insert_registration_outputs _ _ _ _ registered
            cases installed with
            | inl record =>
              rcases record with ⟨returned, endReader⟩
              cases Result.ok_injective call
              have reversed :
                  ((alloc.vec.Vec.deref_mut declarations).2
                    (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut declarations).1)).val =
                    declarations.val.reverse := by
                simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse,
                  Slice.from_val]
              obtain ⟨owners, terms, work⟩ := registrations returned endReader rfl
              rw [reversed, List.reverse_reverse] at owners
              exact ⟨frame, .inserted reversed checkedFrame.1 checkedFrame.2.1 checkedFrame.2.2.2 terms (work.trans checkedFrame.2.2.1) owners registered⟩
            | inr record =>
              exact (rejects output tail (congrArg Sum.inr (Result.ok_injective call))).elim

theorem block_publication_cursor {block : BlockReader} {number : U32}
    {input output : parse.Input} {group : Group} {size start : Usize} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : Reader}
    (call : block.read_block_loop0 number input reader group size start declarations size =
      Result.ok (.Ok (), output, tail)) : tail = reader :=
  (block_publication_calls call).1

end Layered.Check.ModuleCodec
