import Layered.Check.MapJournal
import Layered.Check.EnvInsert
import Layered.Check.ModulePublicationCursor
import Layered.Check.ModulePayloadReads
import Layered.Check.ModuleClosure
import Layered.Check.InstallUninterpreted
import Layered.Check.EnvTransaction
import Layered.Check.PackageContext

/-! # Declaration map updates while publishing a decoded block -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (arenaLen lookupDeclInMap)

namespace Layered.Check.ModuleCodec

/-- Look up a newly installed row, falling back to the predecessor map for
keys outside the decoded block. -/
def installedByKey (declarations : List env.Decl) (prior : U32 → Option env.Decl) : U32 → Option env.Decl :=
  fun key => (declarations.find? (fun row => row.name == key)).orElse (fun _ => prior key)

theorem installedByKey_append (first last : List env.Decl) (prior : U32 → Option env.Decl) :
    installedByKey (first ++ last) prior = installedByKey first (installedByKey last prior) := by
  funext key
  simp only [installedByKey, List.find?_append]
  cases first.find? (fun row => row.name == key) <;> rfl

private theorem installedByKey_singleton (row : env.Decl) (prior : U32 → Option env.Decl) :
    installedByKey [row] prior = Function.update prior row.name (some row) := by
  funext key
  by_cases same : key = row.name
  · subst key
    simp [installedByKey]
  · have different : row.name ≠ key := Ne.symm same
    simp [installedByKey, different, Function.update_of_ne same]

theorem installedByKey_reverse {declarations : List env.Decl} (prior : U32 → Option env.Decl)
    (distinct : (declarations.map (·.name)).Nodup) :
    installedByKey declarations.reverse prior = installedByKey declarations prior := by
  induction declarations generalizing prior with
  | nil => rfl
  | cons row rest ih =>
    have keys := List.nodup_cons.mp distinct
    rw [List.reverse_cons, installedByKey_append, ih _ keys.2, installedByKey_singleton]
    rw [show row :: rest = [row] ++ rest from rfl, installedByKey_append, installedByKey_singleton]
    funext key
    by_cases same : key = row.name
    · subst key
      have vacant : rest.find? (fun old => old.name == row.name) = none := by
        apply List.find?_eq_none.mpr
        intro old present equal
        apply keys.1
        have presentKey : old.name ∈ rest.map (·.name) := List.mem_map_of_mem present
        rwa [beq_iff_eq.mp equal] at presentKey
      simp [installedByKey, vacant]
    · simp [installedByKey, Function.update_of_ne same]

private theorem register_artifact_keeps_env {before after : parse.Input} {key display : U32}
    (call : parse.views.Input.register_artifact_declaration before key display = Result.ok after) :
    after.env = before.env := by
  rw [register_artifact_keeps_input call]

private abbrev InsertReturn :=
  (parse.Input × parse.artifact.wire.Reader) ⊕
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader)

private def insertRowsResult (input : parse.Input) (prior : U32 → Option env.Decl) (declarations : List env.Decl) :
    InsertReturn → Prop
  | .inl (out, _) =>
      EnvRows out.env (installedByKey declarations prior) ∧
      (∀ row ∈ declarations, prior row.name = none) ∧
      moduleViewFields out.views = moduleViewFields input.views ∧ envNameFields out.env = envNameFields input.env
  | .inr _ => True

private theorem register_decoded_rows {directory : parse.artifact.decls.Directory}
    {reader : parse.artifact.wire.Reader} {start : Usize} :
    ∀ declarations input index returned prior,
      EnvRows input.env prior →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        Result.ok returned →
      insertRowsResult input prior declarations.val returned := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index returned prior before call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨restEq, itemEq⟩ := vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    have empty := List.getLast?_eq_none_iff.mp itemEq.symm
    simp only [insertRowsResult, empty]
    exact ⟨before, by simp⟩
  | some row =>
    obtain ⟨⟨status, insertedInput⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      trivial
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨display, _, call⟩ := bind_eq_ok call
      obtain ⟨next, registered, call⟩ := bind_eq_ok call
      obtain ⟨keyFree, wrote, names, nameMap, nameKeys, nameIntern⟩ :=
        env_insert_rows before (insert_decl_env inserted)
      obtain ⟨hrec, _⟩ := insert_decl_frame inserted
      have namesAt : envNameFields next.env = envNameFields input.env := by
        rw [register_artifact_keeps_env registered]
        simp only [envNameFields, names, nameMap, nameKeys, nameIntern]
      have ready : EnvRows next.env (Function.update prior row.name (some row)) := by
        rw [register_artifact_keeps_env registered]
        exact wrote
      have following := ih rest next (index.wrapping_add 1#usize) returned _ ready call
      cases returned with
      | inr _ => trivial
      | inl complete =>
        rcases complete with ⟨out, tail⟩
        obtain ⟨post, fresh, maskKept, namesKept⟩ := following
        have registeredMask : moduleViewFields next.views = moduleViewFields input.views := by
          rw [register_artifact_keeps_view_fields (before := insertedInput) registered, hrec]
        obtain ⟨preceding, listEq⟩ := List.getLast?_eq_some_iff.mp itemEq.symm
        have restList : rest.val = preceding := by simp [restEq, listEq]
        refine ⟨?_, ?_, maskKept.trans registeredMask, namesKept.trans namesAt⟩
        · rw [restList] at post
          rw [listEq, installedByKey_append, installedByKey_singleton]
          exact post
        · intro member included
          rw [listEq, List.mem_append] at included
          rcases included with earlier | last
          · have free := fresh member (restList.symm ▸ earlier)
            by_cases same : member.name = row.name
            · simp [same] at free
            · simpa only [Function.update_of_ne same] using free
          · have : member = row := by simpa using last
            subst member
            exact keyFree

/-- The ordinary publication loop preserves all earlier declaration lookups and
installs the decoded rows at their reserved keys. -/
theorem insert_registration_rows {directory : parse.artifact.decls.Directory}
    {reader tail : parse.artifact.wire.Reader} {start index : Usize}
    {input output : parse.Input} {declarations : alloc.vec.Vec env.Decl} {prior : U32 → Option env.Decl}
    (before : EnvRows input.env prior)
    (call : parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
      Result.ok (.inl (output, tail))) :
    EnvRows output.env (installedByKey declarations.val prior) ∧
    (∀ row ∈ declarations.val, prior row.name = none) ∧
    moduleViewFields output.views = moduleViewFields input.views ∧ envNameFields output.env = envNameFields input.env :=
  register_decoded_rows declarations input index _ prior before call

private theorem installedByKey_reverse_fold (rows : List env.Decl) (prior : U32 → Option env.Decl) :
    rows.foldl (fun (table : U32 → Option env.Decl) row => Function.update table row.name (some row)) prior =
      installedByKey rows.reverse prior := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, installedByKey_append, installedByKey_singleton]

private theorem rechecked_definitions {rows : List env.Decl} {defs : List (env.Decl × U32)}
    (operands : List.Forall₂ RecheckedDefinition rows defs) :
    defs.map Prod.fst = rows ∧ ∀ (pair : env.Decl × U32), pair ∈ defs →
      ∃ hints, pair.1.kind = .Definition pair.2 hints := by
  induction operands with
  | nil => simp
  | @cons row pair rows defs binding rest ih =>
    obtain ⟨eq, value⟩ := binding
    refine ⟨by simp only [List.map_cons, eq, ih.1], ?_⟩
    intro entry member
    rcases List.mem_cons.mp member with rfl | earlier
    · rwa [eq]
    · exact ih.2 _ earlier

private theorem mutual_insert_rows {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter input output prior,
      parse.Input.mutual_definitions_loop0_loop0 iter input names scope = Result.ok (.inl output) →
      EnvRows input.env prior →
      EnvRows output.env (installedByKey (iter.val.map Prod.fst).reverse prior) ∧ output.views = input.views ∧ output.t = input.t ∧
      queuedWork output = queuedWork input ∧ envNameFields output.env = envNameFields input.env := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter input output prior call rows
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, _⟩, rfl, order⟩
  · cases Result.ok_injective call
    rw [empty]
    exact ⟨rows, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨status, insertedInput⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ => cases Result.ok_injective call
    | Ok _ =>
      simp only [lift, bind_ok] at call
      obtain ⟨_, next, names, nameMap, nameKeys, nameIntern⟩ :=
        env_insert_rows rows (insert_decl_env inserted)
      obtain ⟨hrec, _⟩ := insert_decl_frame inserted
      obtain ⟨final, kept, terms, work, finalNames⟩ := ih rest _ output _ call next
      have namesAt : envNameFields insertedInput.env = envNameFields input.env := by
        simp only [envNameFields, names, nameMap, nameKeys, nameIntern]
      rw [order, List.map_cons, List.reverse_cons, installedByKey_append, installedByKey_singleton]
      exact ⟨final, kept.trans (by rw [hrec]), terms.trans (by rw [hrec]),
        work.trans (by rw [hrec]), finalNames.trans namesAt⟩

private theorem mutual_check_rows {decls : alloc.vec.Vec (env.Decl × U32)}
    {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ input iter output prior result,
      parse.Input.mutual_definitions_loop0 input decls names scope iter = Result.ok result →
      (result = .inr output ∨ result = .inl (.Ok (), output)) →
      EnvRows input.env prior →
      (∀ pair ∈ sliceRest iter, ∃ hints, pair.1.kind = .Definition pair.2 hints) →
      EnvRows output.env (installedByKey (decls.val.map Prod.fst).reverse prior) ∧ output.views = input.views ∧ output.t = input.t ∧
      queuedWork output = queuedWork input ∧ envNameFields output.env = envNameFields input.env := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih input iter output prior result call success rows definitions
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  try simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨step, checked, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨iter, began, checked⟩ := bind_eq_ok checked
    obtain ⟨inserted, write, checked⟩ := bind_eq_ok checked
    cases inserted with
    | inr _ =>
      cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      rcases success with impossible | left
      · cases impossible
      · exact (mutual_insert_loop_err names scope _ _ _ write output (congrArg Sum.inr (Sum.inl.inj left))).elim
    | inl next =>
      cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      rcases success with right | impossible
      · cases right
        have contents : iter.val = decls.val := by
          unfold alloc.vec.IntoIteratorVec.into_iter at began
          cases Result.ok_injective began
          rfl
        simpa only [contents] using mutual_insert_rows iter input _ prior write rows
      · cases impossible
  | some member =>
    obtain ⟨head, remainder⟩ := slice_next_rest popped
    have bound : member ∈ sliceRest iter := List.mem_of_head? head.symm
    obtain ⟨hints, defKind⟩ := definitions member bound
    have restDefs : ∀ pair ∈ sliceRest rest, ∃ hints, pair.1.kind = .Definition pair.2 hints := by
      intro pair present
      rw [remainder] at present
      exact definitions pair (List.mem_of_mem_tail present)
    obtain ⟨row, term⟩ := member
    cases step with
    | inl rejected =>
      have bad : rejected.1 ≠ .Ok () := by
        unwind checked
        all_goals first
          | (cases Result.ok_injective checked; intro both; cases both)
          | cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      rcases success with impossible | left
      · cases impossible
      · exact (bad (congrArg Prod.fst (Sum.inl.inj left))).elim
    | inr step =>
      cases step with
      | inr _ =>
        unwind checked
        all_goals cases Result.ok_injective checked
      | inl state =>
        obtain ⟨next, nextDecls, nextNames, nextScope, nextIter⟩ := state
        have same : next.env = input.env ∧ next.views = input.views ∧ next.t = input.t ∧
            queuedWork next = queuedWork input ∧ nextDecls = decls ∧ nextNames = names ∧ nextScope = scope ∧ nextIter = rest := by
          unwind checked using [check_uninterpreted_expr_sp]
          all_goals try (cases Result.ok_injective checked)
          have frame : SPOnly _ input := SPOnly.trans (by assumption) (by assumption)
          obtain ⟨_, nextAt⟩ := frame
          refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
          · simpa only [] using congrArg parse.Input.env nextAt
          · simpa only [] using congrArg parse.Input.views nextAt
          · have termFrame := congrArg parse.Input.t nextAt
            simp only [] at termFrame
            simp only []
            rw [← termFrame]
            exact builtins_validate_definition_eq defKind (by assumption)
          · simpa only [] using congrArg queuedWork nextAt
        obtain ⟨sameEnv, sameViews, sameTerms, sameWork, declsEq, namesEq, scopeEq, iterEq⟩ := same
        have nextRows : EnvRows next.env prior := sameEnv.symm ▸ rows
        simp only [declsEq, namesEq, scopeEq, iterEq] at call
        obtain ⟨outRows, views, terms, work, names⟩ := ih _ _ _ _ _ call success nextRows restDefs
        exact ⟨outRows, views.trans sameViews, terms.trans sameTerms, work.trans sameWork,
          names.trans (congrArg envNameFields sameEnv)⟩

private theorem mutual_definitions_rows {input output : parse.Input} {defs : alloc.vec.Vec (env.Decl × U32)}
    {prior : U32 → Option env.Decl} (before : EnvRows input.env prior)
    (definitions : ∀ pair ∈ defs.val, ∃ hints, pair.1.kind = .Definition pair.2 hints)
    (call : parse.Input.mutual_definitions input defs = Result.ok (.Ok (), output)) :
    EnvRows output.env (installedByKey (defs.val.map Prod.fst).reverse prior) ∧ output.views = input.views ∧ output.t = input.t ∧
      queuedWork output = queuedWork input ∧ envNameFields output.env = envNameFields input.env := by
  have atEntry : ∀ it, SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      alloc.alloc.Global defs = Result.ok it →
      ∀ pair ∈ sliceRest it, ∃ hints, pair.1.kind = .Definition pair.2 hints := by
    intro it iterAt pair found
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at iterAt
    have initial : sliceRest it = defs.val := by
      unfold core.slice.Slice.iter at iterAt
      cases Result.ok_injective iterAt
      simp [sliceRest, alloc.vec.Vec.val]
    exact definitions pair (initial ▸ found)
  unfold parse.Input.mutual_definitions at call
  unwind call
  all_goals first
    | (cases Result.ok_injective call; exact mutual_check_rows _ _ _ _ _ (by assumption) (.inr rfl) before
         (atEntry _ (by assumption)))
    | (cases Result.ok_injective call; exact mutual_check_rows _ _ _ _ _ (by assumption) (.inl rfl) before
         (atEntry _ (by assumption)))
    | cases Result.ok_injective call

/-- At the recheck branch's actual mask, the installed declaration map uses the same
decoded rows as the ordinary insertion branch. Later restoration uses the checkpoint's saved rows. -/
theorem rechecked_registration_rows {input checked output : parse.Input}
    {declarations : alloc.vec.Vec env.Decl} {defs : alloc.vec.Vec (env.Decl × U32)}
    {prior : U32 → Option env.Decl}
    (before : EnvRows input.env prior)
    (operands : List.Forall₂ RecheckedDefinition declarations.val defs.val)
    (check : parse.Input.mutual_definitions input defs = Result.ok (.Ok (), checked))
    (published : output.env = checked.env) :
    EnvRows output.env (installedByKey declarations.val.reverse prior) ∧
    checked.views = input.views ∧ checked.t = input.t ∧ queuedWork checked = queuedWork input ∧
      envNameFields output.env = envNameFields input.env := by
  obtain ⟨keys, definitions⟩ := rechecked_definitions operands
  obtain ⟨rows, views, terms, work, names⟩ := mutual_definitions_rows before definitions check
  rw [← keys, published]
  exact ⟨rows, views, terms, work, names⟩

/-- Insertion and masked rechecking agree on the decoded rows and preserve
the saved partial definitions through registration. -/
theorem BlockPublication.rows_frame {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize} {prior : U32 → Option env.Decl}
    (publication : BlockPublication input output group declarations reader tail start)
    (before : EnvRows input.env prior)
    (distinct : (declarations.val.map (·.name)).Nodup) :
    EnvRows output.env (installedByKey declarations.val prior) ∧
    moduleViewFields output.views = moduleViewFields input.views ∧
      OwnerRegistrations (declarations.val.map env.Decl.name) input.views output.views := by
  cases publication with
  | @inserted directory checked count reversed order kept saved _ _ _ owners call =>
    obtain ⟨rows, _, mask, _⟩ := insert_registration_rows (input := { checked with count }) (before.kept kept) call
    rw [order, installedByKey_reverse prior distinct] at rows
    exact ⟨rows, mask.trans (congrArg moduleViewFields saved), saved ▸ owners⟩
  | rechecked _ _ operands check post saved owners _ _ =>
    obtain ⟨rows, kept, _⟩ := rechecked_registration_rows before operands check post
    rw [installedByKey_reverse prior distinct] at rows
    exact ⟨rows, saved.trans (congrArg moduleViewFields kept), kept ▸ owners⟩

/-- The stored terms through a payload block are unchanged unless the actual
first declaration is checked as a quotient primitive. -/
theorem BlockPublication.preserves_terms {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize} {prior : U32 → Option env.Decl}
    (publication : BlockPublication input output group declarations reader tail start)
    (before : EnvRows input.env prior) {P : term.Terms → Prop} (entry : P input.t)
    (quotient : ∀ row display checked, declarations.val[0]? = some row →
      Kernel.quotient.check_replayed input row display = Result.ok (.Ok (), checked) → P checked.t) : P output.t := by
  cases publication with
  | inserted _ _ _ checking terms _ _ _ =>
    rw [terms]
    rcases checking with rfl | ⟨row, display, selected, call⟩
    · exact entry
    · exact quotient row display _ selected call
  | rechecked _ _ operands check post _ _ terms _ =>
    obtain ⟨_, _, checkedTerms, _⟩ := rechecked_registration_rows before operands check post
    rwa [terms, checkedTerms]

/-- Publication changes the name tables only through the actual quotient
precheck, when that branch was selected. -/
theorem BlockPublication.name_fields {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize} {prior : U32 → Option env.Decl}
    (publication : BlockPublication input output group declarations reader tail start)
    (before : EnvRows input.env prior) :
    ∃ checked : parse.Input, envNameFields output.env = envNameFields checked.env ∧
      (checked = input ∨ ∃ row display, quotient.check_replayed input row display = Result.ok (.Ok (), checked)) := by
  cases publication with
  | @inserted directory checked count reversed order kept saved checking terms work owners publish =>
    obtain ⟨_, _, _, names⟩ := insert_registration_rows (input := { checked with count }) (before.kept kept) publish
    refine ⟨checked, names, ?_⟩
    rcases checking with same | ⟨row, display, _, check⟩
    · exact .inl same
    · exact .inr ⟨row, display, check⟩
  | rechecked _ _ operands check post _ _ _ _ =>
    exact ⟨input, (rechecked_registration_rows before operands check post).2.2.2.2, .inl rfl⟩

/-- Neither an inserted block nor a masked recheck submits background work. -/
theorem BlockPublication.queued_work {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize} {prior : U32 → Option env.Decl}
    (publication : BlockPublication input output group declarations reader tail start)
    (before : EnvRows input.env prior) : queuedWork output = queuedWork input := by
  cases publication with
  | inserted _ _ _ _ _ work _ _ => exact work
  | rechecked _ _ operands check post _ _ _ work =>
    exact work.trans (rechecked_registration_rows before operands check post).2.2.2.1

/-- The payload reader publishes blocks in directory order, retaining the
same mask across the complete sequence. -/
theorem PayloadBlocksRead.rows_frame {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (before : EnvRows input.env prior) (distinct : (declarations.flatten.map (·.name)).Nodup) :
    EnvRows output.env (installedByKey declarations.flatten prior) ∧
      moduleViewFields output.views = moduleViewFields input.views ∧
      OwnerRegistrations (declarations.flatten.map env.Decl.name) input.views output.views ∧
      queuedWork output = queuedWork input := by
  induction trace generalizing prior with
  | nil => exact ⟨before, rfl, .nil, rfl⟩
  | @cons _ _ _ _ _ _ _ decoded _ complete _ _ rest _ _ _ _ _ _ _ decodedAt publication _ _ ih =>
    have parts : (decoded.map (·.name) ++ rest.flatten.map (·.name)).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    obtain ⟨afterHead, headMask, headOwners⟩ :=
      published.rows_frame before (by simpa only [decodedAt] using headKeys)
    rw [decodedAt] at afterHead headOwners
    obtain ⟨afterRest, restMask, restOwners, restWork⟩ := ih afterHead restKeys
    refine ⟨?_, restMask.trans headMask, ?_, restWork.trans (published.queued_work before)⟩
    · rw [← installedByKey_reverse prior distinct, List.flatten_cons, List.reverse_append,
        installedByKey_append, installedByKey_reverse prior headKeys, installedByKey_reverse _ restKeys]
      exact afterRest
    · simpa only [List.flatten_cons, List.map_append] using headOwners.append restOwners

/-- The replay's local declaration table is numbered in declaration-directory order.
The row counter advances by the number of registered keys, including on the masked partial path. -/
theorem ReaderBinds.replay_native_owners {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {effective : U32 → Option env.Decl} (openedRows : EnvRows call.opened.env effective)
    {ordinal : U32} {identity : alloc.sync.Arc Str} (active : call.opened.views.current = some ordinal)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord call.opened.views.identities
      (UScalar.cast .Usize ordinal) = Result.ok (some identity)) :
    moduleIdentityFields call.replayed.views = moduleIdentityFields call.opened.views ∧
      call.replayed.views.identities = call.opened.views.identities ∧
      call.replayed.views.next_row.val = call.opened.views.next_row.val + call.rows.declarations.val.length ∧
      (∀ i key, call.rows.declarations.val[i]? = some key →
        ∃ slot : U32, storage.packed.OwnerMap.lookup_entry call.replayed.views.owners key = Result.ok (some (ordinal, slot)) ∧
          slot.val = call.opened.views.next_row.val + i ∧ slot.val < U32.max) ∧
      (∀ key ∉ call.rows.declarations.val, storage.packed.OwnerMap.lookup_entry call.replayed.views.owners key =
        storage.packed.OwnerMap.lookup_entry call.opened.views.owners key) := by
  obtain ⟨_, _, decoded, _, _, _, trace, keyOrder, _, _, _, _⟩ := call.reserved_payload_keys
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨_, _, registrations, _⟩ := trace.rows_frame (openedRows.kept prepared.1.1) (keyOrder.symm ▸ distinct)
  rw [keyOrder] at registrations
  have atPayload : call.replay.afterTerms.views.current = some ordinal :=
    (congrArg (fun f => f.2.1) prepared.1.views).trans active
  have sameOwners := prepared.1.owners
  have sameIdentity : call.replay.afterTerms.views.identities = call.opened.views.identities :=
    congrArg (fun f => f.2.1) sameOwners
  have atIdentity : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord call.replay.afterTerms.views.identities
      (UScalar.cast .Usize ordinal) = Result.ok (some identity) := sameIdentity.symm ▸ native
  obtain ⟨_, identities, count, _, placed, outside⟩ := registrations.native_rows distinct atPayload atIdentity
  have offset : call.replay.afterTerms.views.next_row = call.opened.views.next_row :=
    congrArg Prod.fst sameOwners
  have ownerMap : call.replay.afterTerms.views.owners = call.opened.views.owners :=
    congrArg (fun f => f.2.2.1) sameOwners
  rw [offset] at count placed
  rw [ownerMap] at outside
  have moduleIdentity := registrations.moduleIdentity.trans (congrArg (fun f => f.2.2.2) sameOwners)
  exact ⟨moduleIdentity, identities.trans sameIdentity, count, placed, outside⟩

/-- The successful reader's payload keys, in their reserved directory order,
are exactly the updates in the replayed receiver. -/
theorem ReaderBinds.replayed_rows {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {effective : U32 → Option env.Decl} (openedRows : EnvRows call.opened.env effective) :
    ∃ declarations : List (List env.Decl),
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows call.replay.directory
        0#usize 0#usize call.replay.afterTerms call.replay.termsTail declarations call.replayed call.replay.finalTail ∧
      declarations.flatten.map (·.name) = call.rows.declarations.val ∧
      EnvRows call.replayed.env (installedByKey declarations.flatten effective) ∧
      moduleViewFields call.replayed.views = moduleViewFields call.opened.views := by
  obtain ⟨_, _, decoded, _, _, _, trace, keyOrder, _, _, _, _⟩ := call.reserved_payload_keys
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨installed, saved, _, _⟩ :=
    trace.rows_frame (openedRows.kept prepared.1.1) (keyOrder.symm ▸ distinct)
  exact ⟨decoded, trace, keyOrder, installed, saved.trans prepared.1.views⟩

/-- The payload replay contributes installed rows without appending writing
blocks, including when the section contains bootstrap groups. -/
theorem ReaderBinds.replay_pending_blocks {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {effective : U32 → Option env.Decl} (openedRows : EnvRows call.opened.env effective) :
    call.replayed.views.installed_blocks = call.opened.views.installed_blocks := by
  obtain ⟨_, _, _, _, frame⟩ := call.replayed_rows openedRows
  exact congrArg (fun fields => fields.2.2.2) frame

private theorem replace_saved_row (arc : ArcGetMutLaw)
    {before after : env.Environment} {rows : U32 → Option env.Decl} {row : env.Decl}
    (envRows : EnvRows before rows)
    (replaced : env.Environment.replace_view_declaration before row = Result.ok after) :
    EnvRows after (Function.update rows row.name (some row)) ∧ envNameFields after = envNameFields before := by
  unfold env.Environment.replace_view_declaration at replaced
  obtain ⟨_, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨_, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨⟨label, next⟩, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨⟨map, back⟩, opened, replaced⟩ := bind_eq_ok replaced
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at replaced
  obtain ⟨newMap, updated, replaced⟩ := bind_eq_ok replaced
  cases Result.ok_injective replaced
  obtain ⟨rfl, written⟩ := arc_exclusive_mut_ok arc opened
  refine ⟨⟨fun key => ?_, fun key decl found => ?_, fun _ _ absent => ?_, fun _ _ absent => ?_,
    fun _ _ absent => ?_, fun _ _ absent => ?_, fun _ _ absent => ?_⟩, rfl⟩
  · change lookupDeclInMap (back newMap) key = _
    rw [written]
    unfold lookupDeclInMap
    rw [map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32 (f := id) (fun _ => rfl)
      lawfulEq_u32 updated key]
    by_cases same : key = row.name
    · subst key
      simp only [id_eq, ↓reduceIte, Function.update_self]
    · simp only [id_eq, same, ↓reduceIte, Function.update_of_ne same]
      exact envRows.map key
  · by_cases same : key = row.name
    · subst key
      simp at found
      rw [← found]
    · rw [Function.update_of_ne same] at found
      exact envRows.names key decl found
  all_goals cases absent

/-- Masked keys retain their original rows in the restore vector and their
effective rows cannot be selected as partial definitions again. -/
def PartialMaskFrame (prior effective : U32 → Option env.Decl) (saved : List env.Decl) : Prop :=
  (∀ row ∈ saved, prior row.name = some row ∧ row.partial = true ∧
    ∃ masked, effective row.name = some masked ∧ masked.partial = false ∧ masked.kind = .Axiom ∧
      masked.ty = row.ty) ∧
  (∀ key, (∀ row ∈ saved, row.name ≠ key) → effective key = prior key)

theorem PartialMaskFrame.absent {prior effective : U32 → Option env.Decl} {saved : List env.Decl}
    (frame : PartialMaskFrame prior effective saved) {key : U32} (missing : effective key = none) :
    prior key = none := by
  suffices unmasked : ∀ row ∈ saved, row.name ≠ key by rw [← frame.2 key unmasked]; exact missing
  intro row found same
  obtain ⟨_, _, masked, maskAt, _⟩ := frame.1 row found
  rw [same, missing] at maskAt
  cases maskAt

private theorem PartialMaskFrame.push {prior effective : U32 → Option env.Decl}
    {saved : List env.Decl} {row masked : env.Decl}
    (frame : PartialMaskFrame prior effective saved)
    (selected : effective row.name = some row) (partialAt : row.partial = true)
    (same : masked.name = row.name) (closed : masked.partial = false) (kind : masked.kind = .Axiom)
    (type : masked.ty = row.ty) :
    PartialMaskFrame prior (Function.update effective masked.name (some masked)) (saved ++ [row]) := by
  have fresh : ∀ old ∈ saved, old.name ≠ row.name := by
    intro old found duplicate
    obtain ⟨_, _, priorMask, atOld, oldPartial, _⟩ := frame.1 old found
    rw [duplicate, selected] at atOld
    rw [← Option.some.inj atOld, partialAt] at oldPartial
    contradiction
  refine ⟨?_, ?_⟩
  · intro old found
    rcases List.mem_append.mp found with before | last
    · obtain ⟨original, oldPartial, existing, current, flag, maskKind, maskType⟩ := frame.1 old before
      exact ⟨original, oldPartial, existing, by rwa [same, Function.update_of_ne (fresh old before)], flag, maskKind, maskType⟩
    · simp only [List.mem_singleton] at last
      subst old
      exact ⟨(frame.2 row.name fresh).symm.trans selected, partialAt,
        masked, by simp only [same, Function.update_self], closed, kind, type⟩
  · intro key outside
    have notNew := outside row (List.mem_append_right saved (by simp))
    rw [same, Function.update_of_ne (Ne.symm notNew)]
    exact frame.2 key (fun old found => outside old (List.mem_append_left [row] found))

private abbrev dependencyViews (views : parse.views.ModuleViews) :=
  (views.modules, views.closures, views.artifacts, (views.installed_blocks, decodeOwnerFields views))

private theorem select_partial_axioms_frame_loop (arc : ArcGetMutLaw)
    (prior : U32 → Option env.Decl) {current : U32} {message : Str} :
    ∀ iter views environment outViews outEnv effective,
      parse.views.ModuleViews.select_partial_axioms_loop0 iter views environment current message =
        Result.ok (.Ok (), outViews, outEnv) →
      EnvRows environment effective → PartialMaskFrame prior effective views.partial_definitions.val →
      ∃ output, EnvRows outEnv output ∧ PartialMaskFrame prior output outViews.partial_definitions.val ∧
        outViews.current = views.current ∧ dependencyViews outViews = dependencyViews views ∧
          envNameFields outEnv = envNameFields environment ∧
          (∀ snaps, EnvJournaled environment snaps → EnvJournaled outEnv snaps) := by
  partial_induct parse.views.ModuleViews.select_partial_axioms_loop0
  intro loop ih iter views environment outViews outEnv effective call rows frame
  dsimp only at call
  obtain ⟨⟨operand, remaining⟩, _, call⟩ := bind_eq_ok call
  cases operand with
  | none => cases Result.ok_injective call; exact ⟨effective, rows, frame, rfl, rfl, rfl, fun _ hj => hj⟩
  | some operand =>
    obtain ⟨module, display⟩ := operand
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨owner, _, call⟩ := bind_eq_ok call
    cases owner with
    | Err _ =>
      dsimp only at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    | Ok owner =>
      dsimp only at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      · obtain ⟨included, _, call⟩ := bind_eq_ok call
        cases included with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
        | true =>
          simp only [↓reduceIte] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨selected, _, call⟩ := bind_eq_ok call
          cases selected with
          | Err _ =>
            dsimp only at call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
          | Ok key =>
            dsimp only at call
            simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at call
            change (do let d ← lookupDeclInMap environment.decls key; _) = _ at call
            rw [rows.map key] at call
            simp only [Bind.bind, bind_ok] at call
            cases atKey : effective key with
            | none =>
              try rw [atKey] at call
              obtain ⟨verdict, returned, call⟩ := bind_eq_ok call
              have rejected : verdict = .Err (toStr "partial axiom has no installed declaration") :=
                (Result.ok_injective returned).symm
              subst verdict
              dsimp only at call
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
            | some row =>
              try rw [atKey] at call
              obtain ⟨verdict, returned, call⟩ := bind_eq_ok call
              have accepted : verdict = .Ok row := Result.ok_injective returned |>.symm
              subst verdict
              simp only [lift, alloc.sync.Arc.clone, bind_ok] at call
              split at call
              · rename_i partialAt
                obtain ⟨params, _, call⟩ := bind_eq_ok call
                obtain ⟨saved, pushed, call⟩ := bind_eq_ok call
                obtain ⟨next, replaced, call⟩ := bind_eq_ok call
                have atName := rows.names key row atKey
                let masked : env.Decl := { row with
                  «name» := key
                  params := params
                  kind := .Axiom
                  unsafe_ := true
                  «partial» := false
                  identity := none }
                have selectedAt : effective row.name = some row := by simpa only [atName] using atKey
                have extended := frame.push (masked := masked) selectedAt partialAt atName.symm rfl rfl rfl
                obtain ⟨nextRows, names⟩ := replace_saved_row arc rows replaced
                obtain ⟨final, finalRows, finalMask, finalCurrent, finalViews, finalNames, finalJournal⟩ :=
                  ih remaining { views with partial_definitions := saved } next _ _ _ call nextRows
                    (by simpa only [Leap.Refinement.Models.vec_push_val pushed, alloc.sync.Arc.new, masked] using extended)
                exact ⟨final, finalRows, finalMask, finalCurrent, finalViews, finalNames.trans names,
                  fun snaps hj => finalJournal snaps (replace_view_declaration_journaled arc hj replaced)⟩
              · obtain ⟨_, _, call⟩ := bind_eq_ok call
                cases Result.ok_injective call

/-- Opening a mask changes a row in place only after reading an actual partial
definition at its selected key. Each saved operand is its original row. -/
theorem select_partial_axioms_frame (arc : ArcGetMutLaw)
    {views outViews : parse.views.ModuleViews} {environment outEnv : env.Environment}
    {axioms : Slice (U32 × U32)} {prior : U32 → Option env.Decl}
    (rows : EnvRows environment prior) (empty : views.partial_definitions.val = [])
    (call : views.select_partial_axioms environment axioms = Result.ok (.Ok (), outViews, outEnv)) :
    ∃ effective, EnvRows outEnv effective ∧ PartialMaskFrame prior effective outViews.partial_definitions.val ∧
      outViews.current = views.current ∧ dependencyViews outViews = dependencyViews views ∧
      envNameFields outEnv = envNameFields environment ∧
          (∀ snaps, EnvJournaled environment snaps → EnvJournaled outEnv snaps) := by
  unfold parse.views.ModuleViews.select_partial_axioms at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact select_partial_axioms_frame_loop arc prior _ _ _ _ _ _ call rows (by simp [empty, PartialMaskFrame])

theorem add_module_loop_views {imports : Slice U32} {views : parse.views.ModuleViews}
    {module : U32} :
    ∀ closure parents i result,
      parse.views.ModuleViews.add_module_loop imports views module closure parents i = Result.ok (.inr result) →
      result.1 = views := by
  partial_induct parse.views.ModuleViews.add_module_loop
  intro loop ih closure parents i result call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨owner, _, call⟩ := bind_eq_ok call
    cases owner with
    | none =>
      dsimp only at call
      iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    | some _ =>
      dsimp only at call
      simp only [lift, bind_ok] at call
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      exact ih _ _ _ _ call
  · exact (congrArg Prod.fst (Sum.inr.inj (Result.ok_injective call))).symm

private theorem add_module_keeps_mask_registry {before after : parse.views.ModuleViews}
    {module owner : U32} {text : Str} {imports : Slice U32}
    (call : before.add_module module text imports = Result.ok (.Ok owner, after)) :
    after.partial_definitions = before.partial_definitions ∧ after.artifacts = before.artifacts ∧
      after.installed_blocks = before.installed_blocks ∧ after.next_row = before.next_row ∧
      after.owners = before.owners ∧ after.native_modules = before.native_modules ∧
      after.native_indices = before.native_indices := by
  unfold parse.views.ModuleViews.add_module at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨status, _, call⟩ := bind_eq_ok call
      cases status with
      | Err _ =>
        dsimp only at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      | Ok _ =>
        dsimp only at call
        simp only [lift, bind_ok] at call
        iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨finished, loop, call⟩ := bind_eq_ok call
        cases finished with
        | inl pair =>
          rcases pair with ⟨_, _⟩
          cases Result.ok_injective call
        | inr triple =>
          obtain ⟨views, _, _⟩ := triple
          have kept := add_module_loop_views _ _ _ _ loop
          dsimp only at call
          iterate 9 obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact ⟨congrArg (·.partial_definitions) kept, congrArg (·.artifacts) kept,
            congrArg (·.installed_blocks) kept, congrArg (·.next_row) kept, congrArg (·.owners) kept,
            congrArg (·.native_modules) kept, congrArg (·.native_indices) kept⟩

private theorem select_all_loop_keeps_views {views : parse.views.ModuleViews}
    {terms : term.Terms} {environment : env.Environment} :
    ∀ localMap i ranks result,
      localMap.flat = none → views.select_all_loop terms environment localMap i ranks = Result.ok result →
      match result with
      | .inl (status, after) => after = views ∧ ∃ error, status = .Err error
      | .inr (after, localMap') => after = views ∧ localMap'.flat = none := by
  partial_induct parse.views.ModuleViews.select_all_loop
  intro loop ih localMap i ranks result unpacked call
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨status, _⟩, _, call⟩ := bind_eq_ok call
    cases status with
    | Err error => cases Result.ok_injective call; exact ⟨rfl, error, rfl⟩
    | Ok choice =>
      obtain ⟨next, inserted, call⟩ := bind_eq_ok call
      have flat : next.flat = none := by
        cases choice with
        | none =>
          cases Result.ok_injective inserted
          exact unpacked
        | some _ =>
          dsimp only at inserted
          split at inserted
          · exact (map_insert_flat inserted).trans unpacked
          · cases Result.ok_injective inserted
            exact unpacked
      simp only [lift, bind_ok] at call
      exact ih _ _ _ _ flat call
  · cases Result.ok_injective call
    exact ⟨rfl, unpacked⟩

theorem select_all_keeps_view_fields {views after : parse.views.ModuleViews}
    {terms : term.Terms} {environment : env.Environment}
    (call : views.select_all terms environment = Result.ok (.Ok (), after)) :
    moduleViewFields after = moduleViewFields views ∧ dependencyViews after = dependencyViews views ∧
      after.local.flat = none := by
  unfold parse.views.ModuleViews.select_all at call
  obtain ⟨localMap, fresh, call⟩ := bind_eq_ok call
  have unpacked : localMap.flat = none := by
    unfold storage.Map.Insts.CoreDefaultDefault.default at fresh
    iterate 2 obtain ⟨_, _, fresh⟩ := bind_eq_ok fresh
    cases Result.ok_injective fresh
    rfl
  obtain ⟨result, loop, call⟩ := bind_eq_ok call
  have kept := select_all_loop_keeps_views _ _ _ _ unpacked loop
  cases result with
  | inl output =>
    rcases output with ⟨verdict, _⟩
    obtain ⟨_, error, rfl⟩ := kept
    cases Result.ok_injective call
  | inr output =>
    rcases output with ⟨_, _⟩
    dsimp only at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · simp only [lift, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨by simpa only [] using congrArg moduleViewFields kept.1,
        by simpa only [] using congrArg dependencyViews kept.1, kept.2⟩
    · cases Result.ok_injective call
      exact ⟨by simpa only [] using congrArg moduleViewFields kept.1,
        by simpa only [] using congrArg dependencyViews kept.1, kept.2⟩

theorem select_all_keeps_owner_state {before after : parse.views.ModuleViews}
    {terms : term.Terms} {environment : env.Environment}
    (call : before.select_all terms environment = Result.ok (.Ok (), after)) :
    after.current = before.current ∧ after.installed_blocks = before.installed_blocks ∧
      decodeOwnerFields after = decodeOwnerFields before := by
  obtain ⟨fields, dependencies, _⟩ := select_all_keeps_view_fields call
  exact ⟨congrArg (fun f => f.2.1) fields, congrArg (fun f => f.2.2.2) fields,
    congrArg (fun f => f.2.2.2.2) dependencies⟩

/-- Opening a module carries the actual selected mask through route selection
and dependency reset. -/
theorem enter_module_mask_frame (arc : ArcGetMutLaw)
    {before after : parse.Input} {module : U32} {text : Str}
    {imports : Slice U32} {axioms : Slice (U32 × U32)} {prior : U32 → Option env.Decl}
    (rows : EnvRows before.env prior) (empty : before.views.partial_definitions.val = [])
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after)) :
    ∃ effective, EnvRows after.env effective ∧ PartialMaskFrame prior effective after.views.partial_definitions.val ∧
      after.views.current.isSome = true ∧
      after.views.artifacts = before.views.artifacts ∧
      after.views.installed_blocks = before.views.installed_blocks ∧
      ∃ (registered : parse.views.ModuleViews) (owner : U32),
        Nonempty (ModuleRegistration before.views registered module text imports owner) ∧
        after.views.modules = registered.modules ∧ after.views.closures = registered.closures ∧
        after.views.current = some owner ∧ after.views.identities = registered.identities ∧
        after.views.next_row = before.views.next_row ∧ after.views.owners = before.views.owners ∧
        after.views.native_modules = before.views.native_modules ∧ after.views.native_indices = before.views.native_indices ∧
        after.t = before.t ∧ queuedWork after = queuedWork before ∧
        envNameFields after.env = envNameFields before.env ∧ after.views.local.flat = none ∧
        after.transaction = before.transaction ∧
        (∀ snaps, EnvJournaled before.env snaps → EnvJournaled after.env snaps) := by
  unfold parse.views.Input.enter_module_view at call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  · split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · obtain ⟨noMasks, _, call⟩ := bind_eq_ok call
      obtain ⟨ready, checked, call⟩ := bind_eq_ok call
      cases ready with
      | inr pair =>
        obtain ⟨ret, receiver⟩ := pair
        have refused : ∃ e, ret = .Err e := by
          cases noMasks with
          | true => exact nomatch Result.ok_injective checked
          | false =>
            obtain ⟨_, _, checked⟩ := bind_eq_ok checked
            split at checked
            · exact nomatch Result.ok_injective checked
            · obtain ⟨_, _, checked⟩ := bind_eq_ok checked
              cases Sum.inr.inj (Result.ok_injective checked)
              exact ⟨_, rfl⟩
        obtain ⟨_, rfl⟩ := refused
        cases Result.ok_injective call
      | inl _ =>
        dsimp only at call
        iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
        · obtain ⟨⟨added, views⟩, addedAt, call⟩ := bind_eq_ok call
          cases added with
          | Err _ => cases Result.ok_injective call
          | Ok owner =>
            obtain ⟨⟨masked, maskedViews, environment⟩, maskAt, call⟩ := bind_eq_ok call
            obtain ⟨selection, selectionAt, call⟩ := bind_eq_ok call
            unfold core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1 at selectionAt
            cases masked with
            | Err error =>
              dsimp only at selectionAt
              simp only [bind_ok] at selectionAt
              have same : selection = (.Err error, before.t, environment, maskedViews) :=
                (Result.ok_injective selectionAt).symm
              subst selection
              iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
            | Ok _ =>
              obtain ⟨dispatch, dispatched, selectionAt⟩ := bind_eq_ok selectionAt
              obtain ⟨callback, routed, dispatched⟩ := bind_eq_ok dispatched
              unfold parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at routed
              obtain ⟨⟨selected, selectedViews⟩, routedAt, routed⟩ := bind_eq_ok routed
              have callbackEq : callback = (selected, before.t, environment, selectedViews) :=
                (Result.ok_injective routed).symm
              subst callback
              have dispatchEq : dispatch = (selected, false, selectedViews) :=
                (Result.ok_injective dispatched).symm
              subst dispatch
              have selectionEq : selection = (selected, before.t, environment, selectedViews) :=
                (Result.ok_injective selectionAt).symm
              subst selection
              cases selected with
              | Err _ =>
                iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
                cases Result.ok_injective call
              | Ok _ =>
                simp only [lift, bind_ok] at call
                obtain ⟨kept, selectedRegistry, localMap⟩ := select_all_keeps_view_fields routedAt
                have keptMask : selectedViews.partial_definitions = maskedViews.partial_definitions :=
                  congrArg Prod.fst kept
                have keptCurrent : selectedViews.current = maskedViews.current :=
                  congrArg (fun fields => fields.2.1) kept
                obtain ⟨unmasked, entryRegistry, entryBlocks, entryRow, entryOwners, entryNames, entryKeys⟩ :=
                  add_module_keeps_mask_registry addedAt
                obtain ⟨effective, effectiveRows, frame, current, maskedRegistry, fieldNames, journal⟩ :=
                  select_partial_axioms_frame arc rows (unmasked.symm ▸ empty) maskAt
                have registry := selectedRegistry.trans maskedRegistry
                have artifacts := (congrArg (fun fields => fields.2.2.1) registry).trans entryRegistry
                have blocks := (congrArg (fun fields => fields.2.2.2.1) registry).trans entryBlocks
                have modules := congrArg Prod.fst registry
                have closures := congrArg (fun fields => fields.2.1) registry
                have registration := add_module_registration addedAt
                have owners := congrArg (fun fields => fields.2.2.2.2) registry
                have nextRow := (congrArg Prod.fst owners).trans entryRow
                have sameIdentity := congrArg (fun f => f.2.1) owners
                have sameOwners := (congrArg (fun f => f.2.2.1) owners).trans entryOwners
                have nativeNames := (congrArg (fun f => f.2.2.2.2.2.1) owners).trans entryNames
                have nativeKeys := (congrArg (fun f => f.2.2.2.2.2.2) owners).trans entryKeys
                iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
                split at call
                · unfold parse.transaction.Input.clear_checking_stores_for_mask at call
                  obtain ⟨mid, href, call⟩ := bind_eq_ok call
                  obtain ⟨hmid, -⟩ := refresh_context_progress href
                  unfold parse.Input.clear_dependencies at call
                  simp only [Aeneas.Std.bind_assoc, bind_ok] at call
                  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
                  cases Result.ok_injective call
                  have hmidE : mid.env = environment := by rw [hmid]
                  obtain ⟨_, hmidV⟩ : ∃ v, mid.views = { selectedViews with direct_imports := v } := ⟨_, by rw [hmid]⟩
                  have hmidT : mid.t = before.t := by rw [hmid]
                  have hmidJ : mid.jobs = before.jobs := by rw [hmid]
                  have hmidTr : mid.transaction = before.transaction := by rw [hmid]
                  exact ⟨effective, by rw [hmidE]; exact effectiveRows,
                    by rw [hmidV]; rwa [keptMask],
                    by rw [hmidV, keptCurrent, current]; rfl,
                    by rw [hmidV]; exact artifacts,
                    by rw [hmidV]; exact blocks,
                    views, owner, registration,
                    by rw [hmidV]; exact modules,
                    by rw [hmidV]; exact closures,
                    by rw [hmidV]; exact keptCurrent.trans current,
                    by rw [hmidV]; exact sameIdentity,
                    by rw [hmidV]; exact nextRow,
                    by rw [hmidV]; exact sameOwners,
                    by rw [hmidV]; exact nativeNames,
                    by rw [hmidV]; exact nativeKeys,
                    hmidT, hmidJ,
                    by rw [hmidE]; exact fieldNames,
                    by rw [hmidV]; exact localMap,
                    hmidTr,
                    by rw [hmidE]; exact journal⟩
                · obtain ⟨mid, href, call⟩ := bind_eq_ok call
                  obtain ⟨hmid, -⟩ := refresh_context_progress href
                  unfold parse.Input.clear_dependencies at call
                  simp only [Aeneas.Std.bind_assoc, bind_ok] at call
                  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
                  cases Result.ok_injective call
                  have hmidE : mid.env = environment := by rw [hmid]
                  obtain ⟨_, hmidV⟩ : ∃ v, mid.views = { selectedViews with direct_imports := v } := ⟨_, by rw [hmid]⟩
                  have hmidT : mid.t = before.t := by rw [hmid]
                  have hmidJ : mid.jobs = before.jobs := by rw [hmid]
                  have hmidTr : mid.transaction = before.transaction := by rw [hmid]
                  exact ⟨effective, by rw [hmidE]; exact effectiveRows,
                    by rw [hmidV]; rwa [keptMask],
                    by rw [hmidV, keptCurrent, current]; rfl,
                    by rw [hmidV]; exact artifacts,
                    by rw [hmidV]; exact blocks,
                    views, owner, registration,
                    by rw [hmidV]; exact modules,
                    by rw [hmidV]; exact closures,
                    by rw [hmidV]; exact keptCurrent.trans current,
                    by rw [hmidV]; exact sameIdentity,
                    by rw [hmidV]; exact nextRow,
                    by rw [hmidV]; exact sameOwners,
                    by rw [hmidV]; exact nativeNames,
                    by rw [hmidV]; exact nativeKeys,
                    hmidT, hmidJ,
                    by rw [hmidE]; exact fieldNames,
                    by rw [hmidV]; exact localMap,
                    hmidTr,
                    by rw [hmidE]; exact journal⟩

private theorem restore_rows_loop (arc : ArcGetMutLaw) (saved : List env.Decl)
    {before after : env.Environment} {rows : U32 → Option env.Decl}
    (envRows : EnvRows before rows)
    (restored : parse.views.ModuleViews.restore_partial_definitions_loop ⟨saved⟩ before = Result.ok after) :
    EnvRows after (saved.foldl (fun (map : U32 → Option env.Decl) row =>
      Function.update map row.name (some row)) rows) ∧ after.name_keys = before.name_keys := by
  induction saved generalizing before rows with
  | nil =>
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at restored
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at restored
    cases Result.ok_injective restored
    exact ⟨envRows, rfl⟩
  | cons row rest ih =>
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at restored
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at restored
    obtain ⟨next, replaced, iterated⟩ := bind_eq_ok restored
    obtain ⟨inserted, keys⟩ := replace_saved_row arc envRows replaced
    obtain ⟨final, kept⟩ := ih inserted iterated
    exact ⟨final, kept.trans (congrArg (fun f => f.2.2.1) keys)⟩

/-- The mask restoration replaces exactly the saved keys, in drain order. -/
theorem restore_partial_rows (arc : ArcGetMutLaw)
    {views afterViews : parse.views.ModuleViews} {before after : env.Environment}
    {rows : U32 → Option env.Decl} (table : EnvRows before rows)
    (restored : parse.views.ModuleViews.restore_partial_definitions views before = Result.ok (afterViews, after)) :
    EnvRows after (installedByKey views.partial_definitions.val.reverse rows) ∧
      after.name_keys = before.name_keys := by
  unfold parse.views.ModuleViews.restore_partial_definitions at restored
  obtain ⟨⟨iter, drained⟩, drainedAt, restored⟩ := bind_eq_ok restored
  have iterAt : iter = ⟨views.partial_definitions.val⟩ := by
    unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds at drainedAt
    simp only [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound,
      core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound, alloc.vec.Vec.len, bind_ok] at drainedAt
    split at drainedAt
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective drainedAt)
      simp
    · simp at drainedAt
  obtain ⟨final, loop, restored⟩ := bind_eq_ok restored
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective restored)
  obtain ⟨readback, keys⟩ := restore_rows_loop arc _ table (iterAt ▸ loop)
  rw [installedByKey_reverse_fold] at readback
  exact ⟨readback, keys⟩

/-- Restoring the active masks preserves the newly installed rows and restores
the exact predecessor map at every key outside their domain. -/
theorem restore_installed_rows (arc : ArcGetMutLaw)
    {views afterViews : parse.views.ModuleViews}
    {preEnv afterEnv : env.Environment} {prior effective : U32 → Option env.Decl} {declarations : List env.Decl}
    (envRows : EnvRows preEnv (installedByKey declarations effective))
    (fresh : ∀ row ∈ declarations, prior row.name = none)
    (saved : ∀ copy ∈ views.partial_definitions.val, prior copy.name = some copy)
    (unmasked : ∀ key, (∀ copy ∈ views.partial_definitions.val, copy.name ≠ key) → effective key = prior key)
    (restored : parse.views.ModuleViews.restore_partial_definitions views preEnv = Result.ok (afterViews, afterEnv)) :
    EnvRows afterEnv (installedByKey declarations prior) := by
  have readback := (restore_partial_rows arc envRows restored).1
  have mapEq : installedByKey views.partial_definitions.val.reverse (installedByKey declarations effective) =
      installedByKey declarations prior := by
    funext key
    cases found : views.partial_definitions.val.reverse.find? (fun row => row.name == key) with
    | none =>
      have outside : ∀ copy ∈ views.partial_definitions.val, copy.name ≠ key := by
        intro copy member equal
        exact List.find?_eq_none.mp found copy (List.mem_reverse.mpr member) (beq_iff_eq.mpr equal)
      simp only [installedByKey, found, Option.orElse_none, unmasked key outside]
    | some copy =>
      have original := saved copy (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
      have selected := List.find?_some (p := fun row : env.Decl => row.name == key) found
      have keyAt : copy.name = key := beq_iff_eq.mp selected
      have vacant : declarations.find? (fun row => row.name == key) = none := by
        apply List.find?_eq_none.mpr
        intro row member hit
        have absent := fresh row member
        rw [beq_iff_eq.mp hit, ← keyAt, original] at absent
        cases absent
      simp only [installedByKey, found, vacant, Option.orElse_none, Option.orElse_some]
      exact original.symm.trans (congrArg prior keyAt)
  rw [mapEq] at readback
  exact readback

/-- The directory freshness check runs against the opened, masked table.
Transport its absence facts to the predecessor table before restoring the mask. -/
theorem ReplayBinds.restore_rows {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    {views afterViews : parse.views.ModuleViews} {preEnv afterEnv : env.Environment}
    {prior effective : U32 → Option env.Decl} {declarations : List env.Decl}
    (call : ReplayBinds opened replayed reader arg tag rows addresses) (arc : ArcGetMutLaw)
    (openedRows : EnvRows opened.env effective)
    (mask : PartialMaskFrame prior effective opened.views.partial_definitions.val)
    (names : declarations.map (·.name) = rows.declarations.val)
    (saved : views.partial_definitions.val = opened.views.partial_definitions.val)
    (installed : EnvRows preEnv (installedByKey declarations effective))
    (restored : parse.views.ModuleViews.restore_partial_definitions views preEnv = Result.ok (afterViews, afterEnv)) :
    EnvRows afterEnv (installedByKey declarations prior) := by
  have fresh := call.payload_prefix_fresh.1.2
  apply restore_installed_rows arc installed _ _ _ restored
  · intro row present
    have selected : row.name ∈ rows.declarations.val := names ▸ List.mem_map_of_mem present
    exact mask.absent (Result.ok_injective ((openedRows.map row.name).symm.trans (fresh row.name selected)))
  · intro row present
    exact (mask.1 row (saved ▸ present)).1
  · intro key outside
    apply mask.2 key
    simpa only [saved] using outside

end Layered.Check.ModuleCodec
