import Layered.Check.ModuleRegistryPlacement
import Layered.Check.ModuleArtifactFrames
import Layered.Check.ModuleReplayNames
import Layered.Check.QuotientReplayFrame
import Layered.Session.Import
import Layered.Nbe.Physical.EngineTermsFrame

/-! # Physical stores through an artifact payload -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session

namespace Layered.Check.ModuleCodec

/-- An accepted row's type is read through the generated metadata index at
the payload's actual predecessor. -/
theorem declaration_type_closed {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {index : Usize} {row : env.Decl} (store : StoreOK input.t.u.levels input.t.scope)
    (call : block.declaration input reader group index = Result.ok (.Ok row, tail)) : TermClosed input.t row.ty := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ty, _, _, _, _, termAt, _, _, typeAt, _⟩ :=
    declaration_payload_header call
  obtain ⟨_, _, metadata, derefAt, indexed, noFree, _⟩ := block_term_fields termAt
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at derefAt
  cases Result.ok_injective derefAt
  have cell := arena_index_cell store.terms.metasWF indexed
  rw [cast_usize_val] at cell
  have inBounds : ty.val < arenaLen input.t.scope.nodes := by
    rw [← store.terms.len]
    exact arenaCell_some_lt store.terms.metasWF cell
  obtain ⟨raw, decoded⟩ := store.terms.decodes ty inBounds
  rw [typeAt]
  have free := store.terms.free ty metadata raw cell decoded
  rw [noFree] at free
  exact ⟨raw, decoded, by simpa using free.symm⟩

private theorem DeclarationReads.types_closed {block input group start index reader declarations tail}
    (read : DeclarationReads block input group start index reader declarations tail)
    (store : StoreOK input.t.u.levels input.t.scope) :
    ∀ row ∈ declarations, TermClosed input.t row.ty := by
  induction read with
  | nil => simp
  | cons call _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact declaration_type_closed store call
    · exact ih row earlier

theorem closed_at_growing_nodes {entry exit : term.Terms} {ty : U32}
    (closed : TermClosed entry ty) (grows : ArenaExtends entry.scope.nodes exit.scope.nodes) :
    TermClosed exit ty := by
  obtain ⟨T, read, bound⟩ := closed
  exact ⟨T, read.mono grows, bound⟩

/-- The evaluator preserves the term store on both successful calls in sort
inference. The trailing universe writes preserve the store and old cells. -/
private theorem quotient_sort_preserves_store {stage checked : check.Checker} {ty l : U32}
    (entry : ImportTermsOK stage.en.t)
    (call : check.Checker.infer_sort stage ty true = Result.ok (.Ok l, checked)) :
    ImportTermsOK checked.en.t ∧ ArenaExtends stage.en.t.scope.nodes checked.en.t.scope.nodes ∧
      ArenaExtends stage.en.t.u.levels checked.en.t.u.levels := by
  obtain ⟨mid, normalized, v, w, inferred, head, writes⟩ := infer_sort_level_steps call
  have kept := (engine_whnf_terms_frame head).trans (engine_infer_terms_frame inferred)
  rw [kept] at writes
  obtain ⟨scope, store, levels, memo, univs⟩ := writes.ok entry.store entry.levels entry.inst
  refine ⟨⟨store, levels, memo⟩, ?_, univs⟩
  rw [scope]
  exact .refl _

/-- Each publication reads its types in the predecessor's store. A quotient
uses the actual checker and sort call before its declaration is installed. -/
theorem PayloadBlocksRead.preserves_store {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (table : EnvRows input.env prior) (entry : ImportTermsOK input.t)
    (types : ∀ key row, prior key = some row → TermClosed input.t row.ty)
    (distinct : (declarations.flatten.map env.Decl.name).Nodup) :
    ImportTermsOK output.t ∧ ArenaExtends input.t.scope.nodes output.t.scope.nodes ∧
      ArenaExtends input.t.u.levels output.t.u.levels ∧
      ∀ key row, installedByKey declarations.flatten prior key = some row → TermClosed output.t row.ty := by
  induction trace generalizing prior with
  | nil => exact ⟨entry, .refl _, .refl _, types⟩
  | @cons _ _ input _ _ _ _ decoded _ complete next _ rest _ _ _ _ _ _ read decodedAt publication _ _ ih =>
    have parts : (decoded.map env.Decl.name ++ rest.flatten.map env.Decl.name).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    have rowTypes := read.types_closed entry.store
    obtain ⟨nextRows, _, _⟩ := published.rows_frame table (by simpa only [decodedAt] using headKeys)
    rw [decodedAt] at nextRows
    obtain ⟨nextStore, nextNodes, nextLevels⟩ := published.preserves_terms table
      (P := fun t => ImportTermsOK t ∧ ArenaExtends input.t.scope.nodes t.scope.nodes ∧
        ArenaExtends input.t.u.levels t.u.levels) ⟨entry, .refl _, .refl _⟩ (by
        intro row display checked selected replayed
        rw [decodedAt] at selected
        obtain ⟨T, decoded, _⟩ := rowTypes row (List.mem_of_getElem? selected)
        obtain ⟨_, _, _, _, _, stage, final, _, _, _, _, _, _, store, levels,
          inst, nodes, univs, _, sorted, outputAt⟩ :=
          replayed_quotient_sort_entry replayed table entry.store entry.levels entry.inst
            (fun key row found => by
              obtain ⟨raw, typed, _⟩ := types key row found
              exact ⟨raw, typed⟩) decoded
        obtain ⟨finished, finalNodes, finalLevels⟩ :=
          quotient_sort_preserves_store ⟨store, levels, inst⟩ sorted
        rw [outputAt]
        exact ⟨finished, nodes.trans finalNodes, univs.trans finalLevels⟩)
    have nextTypes key row (found : installedByKey decoded prior key = some row) : TermClosed next.t row.ty := by
      apply closed_at_growing_nodes _ nextNodes
      unfold installedByKey at found
      cases selected : decoded.find? (fun d => d.name == key) with
      | none => exact types key row (by simpa only [selected, Option.orElse_none] using found)
      | some foundRow =>
        have same : foundRow = row := Option.some.inj (by simpa only [selected, Option.orElse_some] using found)
        subst foundRow
        exact rowTypes row (List.mem_of_find?_eq_some selected)
    obtain ⟨final, finalNodes, finalLevels, finalTypes⟩ := ih nextRows nextStore nextTypes restKeys
    refine ⟨final, nextNodes.trans finalNodes, nextLevels.trans finalLevels, ?_⟩
    rw [← installedByKey_reverse prior distinct, List.flatten_cons, List.reverse_append,
      installedByKey_append, installedByKey_reverse prior headKeys, installedByKey_reverse _ restKeys]
    exact finalTypes

/-- The syntax tables and directory preserve the name-table invariant between
opening the receiver and the first payload block. -/
theorem ReplayBinds.syntax_names {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses) (names : NameTablesOK opened.env) :
    NameTablesOK call.afterTerms.env :=
  call.payload_prefix_fresh.1.1.2.2.1 names

/-- The stores at the end of replay extend the predecessor cells through both
opening checkpoints, table decoding and all payload publications. -/
theorem ReaderBinds.replayed_store {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK before) {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (types : ∀ key row, prior key = some row → TermClosed before.t row.ty) :
    ImportTermsOK call.replayed.t ∧ ArenaExtends before.t.scope.nodes call.replayed.t.scope.nodes ∧
      ArenaExtends before.t.u.levels call.replayed.t.u.levels ∧
      LocalUniversesOK call.replayed.t.u.levels call.rows ∧
      ∀ key row, env.Environment.get call.replayed.env key = Result.ok (.Ok row) →
        TermClosed call.replayed.t row.ty := by
  obtain ⟨store, levels, memo, levelGrow, nodeGrow, localRows⟩ :=
    call.syntax_store_of_ready arc mapErr mapErrOk ready unmasked registry
  obtain ⟨_, _, effective, opened, mask, _⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨declarations, trace, names, replayRows, _⟩ := call.replayed_rows opened
  have effectiveTypes key row (found : effective key = some row) :
      TermClosed call.replay.afterTerms.t row.ty := by
    apply closed_at_growing_nodes _ nodeGrow
    by_cases outside : ∀ saved ∈ call.opened.views.partial_definitions.val, saved.name ≠ key
    · exact types key row ((mask.2 key outside).symm.trans found)
    · push_neg at outside
      obtain ⟨saved, member, same⟩ := outside
      obtain ⟨original, _, masked, read, _, _, typeAt⟩ := mask.1 saved member
      rw [same, found] at read
      rw [Option.some.inj read, typeAt]
      exact types saved.name saved original
  obtain ⟨final, nodes, univs, closed⟩ := trace.preserves_store (opened.kept prepared.1.1)
    ⟨store, levels, memo⟩ effectiveTypes (names.symm ▸ distinct)
  refine ⟨final, nodeGrow.trans nodes, levelGrow.trans univs, ⟨localRows.1, ?_⟩, ?_⟩
  · intro i key flag found atFlag
    exact (localRows.2 i key flag found atFlag).mono univs levels final.levels
  · intro key row found
    exact closed key row ((env_get_rows replayRows key row).mp found)

/-- After both closes, the installed level table reads the payload's levels in
the returned store and the predecessor registry still reads its old cells. -/
theorem ReaderBinds.after_store {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK before) {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (types : ∀ key row, prior key = some row → TermClosed before.t row.ty) :
    ImportTermsOK after.t ∧ ArenaExtends before.t.scope.nodes after.t.scope.nodes ∧
      ArenaExtends before.t.u.levels after.t.u.levels ∧ RegistryUniversesOK after ∧
      ∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) → TermClosed after.t row.ty := by
  obtain ⟨physical, nodes, univs, localRows, closed⟩ :=
    call.replayed_store arc mapErr mapErrOk ready unmasked registry table types
  obtain ⟨settled, flush, closedTerms⟩ := artifact_commit_terms call.closeModule
  obtain ⟨idleJobs, idlePending, idleBatch⟩ := call.replay_idle arc mapErrOk table unmasked
  have settledTerms := (flush_idle mapErr mapErrOk idleJobs idlePending idleBatch flush).1
  obtain ⟨_, _, effective, opened, mask, active⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨declarations, trace, names, replayRows, _⟩ := call.replayed_rows opened
  obtain ⟨_, inactive, jobs, pending, batch, _, _, _⟩ :=
    call.close_payload_rows arc mapErrOk opened mask active trace names
  have final := call.publish.committed arc mapErr mapErrOk jobs pending batch inactive
  have finalTerms := final.2.2.2.1.trans (closedTerms.trans settledTerms)
  obtain ⟨returnedRows, installed, earlier⟩ := call.commit_payload_rows arc mapErr mapErrOk table unmasked trace names
  refine ⟨finalTerms.symm ▸ physical, finalTerms.symm ▸ nodes, finalTerms.symm ▸ univs, ?_, ?_⟩
  · intro moduleIndex entry i key flag selected atLevel
    rw [finalTerms]
    by_cases same : moduleIndex = arg.index
    · subst moduleIndex
      obtain ⟨newEntry, published, packed⟩ := installed
      cases Option.some.inj (Result.ok_injective (published.symm.trans selected))
      exact localRows.packed packed atLevel
    · have old := registry moduleIndex entry i key flag ((earlier moduleIndex same).symm.trans selected) atLevel
      exact old.mono univs ready.levels physical.levels
  · intro key row found
    rw [finalTerms]
    have atKey := (env_get_rows returnedRows key row).mp found
    unfold installedByKey at atKey
    cases selected : declarations.flatten.find? (fun row => row.name == key) with
    | none =>
      exact closed_at_growing_nodes (types key row (by simpa only [selected, Option.orElse_none] using atKey)) nodes
    | some decoded =>
      have atReplay : installedByKey declarations.flatten effective key = some row := by
        simpa only [installedByKey, selected, Option.orElse_some] using atKey
      exact closed key row ((env_get_rows replayRows key row).mpr atReplay)

set_option maxHeartbeats 600000 in
-- The close binders retain the complete extracted input records.
/-- Successful acquisition provides the next call's readiness once the
payload restores its predecessor mask and publishes the installed rows. -/
theorem ReaderBinds.after_entry_ready {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK before) {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (types : ∀ key row, prior key = some row → TermClosed before.t row.ty)
    {text : String} (utf8 : strToUTF8? arg.name = some text) :
    WriterEntryReady after ∧ RegistryUniversesOK after ∧
      ∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) → TermClosed after.t row.ty := by
  obtain ⟨_, _, effective, opened, mask, active⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨declarations, trace, order, _, _⟩ := call.replayed_rows opened
  obtain ⟨rows, inactive, jobs, pending, batch, _, _, _⟩ :=
    call.close_payload_rows arc mapErrOk opened mask active trace order
  obtain ⟨replayJobs, replayPending, replayBatch⟩ := call.replay_idle arc mapErrOk table unmasked
  have replayNames := call.replayed_name_keys arc mapErr mapErrOk ready unmasked table
  have closedNames : NameKeysOK call.closed.env := by
    apply artifact_commit_name_keys arc call.closeModule
    intro settled flush
    have envAt := (flush_idle mapErr mapErrOk replayJobs replayPending replayBatch flush).2.1
    exact envAt.symm ▸ replayNames
  let publishing := {call.closed with views := {call.closed.views with artifacts := call.publish.registry}}
  have finalNames : NameKeysOK after.env := by
    apply artifact_commit_name_keys (before := publishing) arc call.publish.close
    intro settled flush
    have envAt : settled.env = call.closed.env :=
      (flush_idle mapErr mapErrOk (inp := publishing) jobs pending batch flush).2.1
    exact envAt.symm ▸ closedNames
  have final := call.publish.committed arc mapErr mapErrOk jobs pending batch inactive
  have artifacts := call.after_ready arc mapErr mapErrOk table unmasked ready.artifacts utf8
  obtain ⟨physical, _, _, finalRegistry, finalTypes⟩ :=
    call.after_store arc mapErr mapErrOk ready unmasked registry table types
  exact ⟨⟨⟨_, final.2.2.2.2 _ rows⟩, finalNames, artifacts, physical.store, physical.levels, physical.inst⟩,
    finalRegistry, finalTypes⟩

/-- A successful writer settles the actual input left by moving its blocks.
Its outer publication retains that store. -/
theorem WriterBinds.after_store {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) (ready : WriterEntryReady before) :
    ImportTermsOK after.t ∧ ArenaExtends before.t.scope.nodes after.t.scope.nodes ∧
      ArenaExtends before.t.u.levels after.t.u.levels := by
  obtain ⟨settled, flush, closedTerms⟩ := artifact_commit_terms call.closeModule
  let moved := {before with views := {before.views with installed_blocks := call.emptied}}
  have settledFrame := flush_success_frame (before := moved) arc mapErr mapErrOk ready.store ready.levels
    ready.inst ready.names.tables.flush flush
  obtain ⟨jobs, pending, batch, inactive⟩ := call.inner_idle mapErrOk mark
  have final := call.publish.committed arc mapErr mapErrOk jobs pending batch inactive
  rw [final.2.2.2.1, closedTerms]
  refine ⟨⟨settledFrame.store, settledFrame.levels, settledFrame.inst⟩, ?_, ?_⟩
  · intro key node found
    rw [settledFrame.nodes]
    exact found
  · intro key level found
    rw [settledFrame.levelCells]
    exact found

set_option maxHeartbeats 600000 in
-- The close binders retain the complete extracted input records.
/-- Successful publication supplies the physical conditions for a subsequent
artifact call using the returned receiver. -/
theorem WriterBinds.after_entry_ready {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) (ready : WriterEntryReady before)
    {text : String} (utf8 : strToUTF8? arg.name = some text) : WriterEntryReady after := by
  obtain ⟨prior, table⟩ := ready.rows
  obtain ⟨jobs, pending, batch, inactive⟩ := call.inner_idle mapErrOk mark
  obtain ⟨_, _, _, ⟨rows, closedTable⟩, _⟩ := call.inner_rows arc mapErrOk table
  have final := call.publish.committed arc mapErr mapErrOk jobs pending batch inactive
  let moved := {before with views := {before.views with installed_blocks := call.emptied}}
  have closedNames : NameKeysOK call.closed.env := by
    apply artifact_commit_name_keys (before := moved) arc call.closeModule
    intro settled flush
    have frame := flush_success_frame (before := moved) arc mapErr mapErrOk ready.store ready.levels ready.inst
      ready.names.tables.flush flush
    exact ready.names.agree frame.env frame.namesWF frame.keysWF
  let publishing := {call.closed with views := {call.closed.views with artifacts := call.publish.registry}}
  have names : NameKeysOK after.env := by
    apply artifact_commit_name_keys (before := publishing) arc call.publish.close
    intro settled flush
    have envAt : settled.env = call.closed.env :=
      (flush_idle mapErr mapErrOk (inp := publishing) jobs pending batch flush).2.1
    exact envAt.symm ▸ closedNames
  obtain ⟨physical, _, _⟩ := call.after_store arc mapErr mapErrOk mark ready
  exact ⟨⟨rows, final.2.2.2.2 rows closedTable⟩, names, call.after_ready arc mapErr mapErrOk mark table ready.artifacts utf8,
    physical.store, physical.levels, physical.inst⟩

/-- The reached receiver of a successful public write is ready for its next
artifact operation, using the compound handle obtained from that event. -/
theorem writer_ready_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : ∀ before, w.before = some before → WriterEntryReady before) :
    ∃ after, w.after = some after ∧ WriterEntryReady after := by
  obtain ⟨before, after, pair, _, _, pre, post, owned, argument, _, _, _, ⟨bind⟩⟩ :=
    writer_binds_at_return run w
  exact ⟨after, post, bind.after_entry_ready arc mapErr mapErrOk (product_module_mark_inactive run w owned)
    (ready before pre) (module_arg_name_decodes argument)⟩

end Layered.Check.ModuleCodec
