import Layered.Check.ModuleArtifactReady
import Layered.Check.ModuleCommit
import Layered.Check.QuotientCalls

/-! # Physical registry and declaration producers for artifact entries -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models
open Leap.EndStatement ModuleWire

namespace Layered.Check.ModuleCodec

/-- An installation copies the UTF-8 ABI module name into the registry. The
registry's old names keep their exact entries after the outer close. -/
theorem RegistryBinds.names_decode {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance} {hash : Array U8 32#usize}
    {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : RegistryBinds before after cp arg tag hash imports rows addresses)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (idleJobs : before.jobs.val = [])
    (inactive : before.views.current = none) (old : RegistryNamesDecode before)
    {text : String} (utf8 : strToUTF8? arg.name = some text) : RegistryNamesDecode after := by
  have registry := (call.committed arc mapErr mapErrOk idleJobs inactive).1
  have nameAt : alloc.sync.Arc.as_ref call.moduleName = arg.name := by
    have read := call.ownName
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at read
    exact congrArg alloc.sync.Arc.as_ref (Result.ok_injective read).symm
  intro i entry selected
  have selected := (registry i).symm.trans selected
  by_cases same : i = arg.index
  · simp only [same, ↓reduceIte] at selected
    have entryAt := Option.some.inj (Result.ok_injective selected)
    subst entry
    exact ⟨text, by simpa only [alloc.sync.Arc.as_ref, alloc.sync.Arc.new, ← nameAt] using utf8⟩
  · exact old i entry (by simpa only [same, ↓reduceIte] using selected)

private theorem writer_imports_active {input : parse.Input} {arg : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports}
    (call : parse.artifact.Input.artifact_commit_imports input arg = Result.ok (.Ok imports)) :
    input.views.current.isSome = true := by
  unfold parse.artifact.Input.artifact_commit_imports at call
  obtain ⟨selected, found, call⟩ := bind_eq_ok call
  cases selected with
  | false =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  | true =>
    cases active : input.views.current with
    | none => simp [parse.views.Input.current_module_is, core.option.Option.is_some_and, active] at found
    | some _ => rfl

/-- A successful writer closes the active view and preserves the readiness
facts needed by subsequent artifact calls. -/
theorem WriterBinds.after_ready {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) {rows : U32 → Option env.Decl} (table : EnvRows before.env rows)
    (ready : ArtifactsReady before) {text : String} (utf8 : strToUTF8? arg.name = some text) :
    ArtifactsReady after := by
  obtain ⟨jobs, inactive⟩ := call.inner_idle mapErrOk mark
  obtain ⟨_, _, _, ⟨closedRows, closedTable⟩, rowAt⟩ := call.inner_rows arc mapErrOk table
  have final := call.publish.committed arc mapErr mapErrOk jobs inactive
  have afterTable := final.2.2.2.2 closedRows closedTable
  have closedNames : RegistryNamesDecode call.closed := by
    intro index entry found
    rw [call.inner_registry mapErrOk index] at found
    exact ready.registry index entry found
  have active := writer_imports_active call.resolve
  have mask := artifact_commit_mask_empty call.closeModule mapErrOk mark (by
    intro inactive
    change before.views.current = none at inactive
    simp [inactive] at active)
  have blocks := artifact_commit_blocks_empty call.closeModule mapErrOk mark active
  have frames := artifact_commit_inactive_views call.publish.close mapErrOk inactive
  have afterMask : after.views.partial_definitions.val = [] := by rw [frames.1]; exact mask
  have afterBlocks : after.views.installed_blocks.val = [] := by rw [frames.2]; exact blocks
  refine ⟨call.publish.names_decode arc mapErr mapErrOk jobs inactive closedNames utf8, ?_, ?_, ?_⟩
  · intro key row native spelling found kind textAt
    have read := (env_get_rows closedTable key row).mpr ((env_get_rows afterTable key row).mp found)
    rcases rowAt key row read with original | ⟨saved, _⟩
    · exact ready.quotients key row native spelling original kind textAt
    · obtain ⟨_, _, definition⟩ := ready.savedDefinitions row saved
      rw [definition] at kind
      cases kind
  · simp [afterMask]
  · simp [PendingBlockGroups, afterBlocks]

/-- The native identity call retains both the installed registry and the
declarations that determine future writing groups. -/
theorem name_native_module_ready {before after : parse.Input} {module : U32} {text : Str}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : parse.views.Input.name_native_module before module text = Result.ok (status, after))
    (ready : ArtifactsReady before) : ArtifactsReady after := by
  unfold parse.views.Input.name_native_module at call
  unwind call
  all_goals
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨ready.registry, ready.quotients, ready.savedDefinitions, ready.groups⟩

/-- Opening a module keeps the registry and can only replace selected
partial definitions with unsafe axiom rows in the effective table. -/
theorem enter_module_artifacts_ready (arc : ArcGetMutLaw)
    {before after : parse.Input} {module : U32} {text : Str}
    {imports : Slice U32} {axioms : Slice (U32 × U32)} {prior : U32 → Option env.Decl}
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after))
    (table : EnvRows before.env prior) (ready : ArtifactsReady before)
    (unmasked : before.views.partial_definitions.val = []) (noPending : before.views.installed_blocks.val = [])
    (partialDef : ∀ row, prior row.name = some row → row.partial = true →
      ∃ value hints, row.kind = .Definition value hints) :
    ArtifactsReady after := by
  obtain ⟨effective, visible, mask, _, registry, pending, _⟩ := enter_module_mask_frame arc table unmasked call
  refine ⟨?_, ?_, ?_, by simp [PendingBlockGroups, pending, noPending]⟩
  · intro index entry found
    rw [registry] at found
    exact ready.registry index entry found
  · intro key row tag spelling found kind textAt
    have read := (env_get_rows visible key row).mp found
    have outside : ∀ saved ∈ after.views.partial_definitions.val, saved.name ≠ key := by
      intro saved member same
      obtain ⟨_, _, masked, effectiveAt, _, maskKind, _⟩ := mask.1 saved member
      rw [same, read] at effectiveAt
      have eq := Option.some.inj effectiveAt
      rw [← eq, kind] at maskKind
      cases maskKind
    have original := (mask.2 key outside).symm.trans read
    exact ready.quotients key row tag spelling ((env_get_rows table key row).mpr original) kind textAt
  · intro row member
    obtain ⟨saved, flag, _⟩ := mask.1 row member
    exact partialDef row saved flag

/-- The mask leaves only unmasked definitions with the partial bit set. -/
theorem SourcePartialDefinitions.enter_module {before after : parse.Input}
    {module : U32} {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    {prior : U32 → Option env.Decl} (definitions : SourcePartialDefinitions before)
    (arc : ArcGetMutLaw) (table : EnvRows before.env prior) (empty : before.views.partial_definitions.val = [])
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after)) :
    SourcePartialDefinitions after := by
  obtain ⟨_, visible, mask, _⟩ := enter_module_mask_frame arc table empty call
  intro key row found partialFlag
  have atRow := (env_get_rows visible key row).mp found
  have unmasked : ∀ saved ∈ after.views.partial_definitions.val, saved.name ≠ key := by
    intro saved member same
    obtain ⟨_, _, replaced, replacedAt, unflagged, _⟩ := mask.1 saved member
    rw [same, atRow] at replacedAt
    have equal := Option.some.inj replacedAt
    rw [← equal, partialFlag] at unflagged
    cases unflagged
  have original := (mask.2 key unmasked).symm.trans atRow
  exact definitions key row ((env_get_rows table key row).mpr original) partialFlag

/-- Restore artifact readiness from the same checkpoint that supplied the
environment and registry journals. -/
theorem artifact_ready_restored {input after saved : parse.Input} {mark : parse.views.ViewsMark}
    {snapshots : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (call : parse.views.ModuleViews.rollback input.views after.t after.env mark = Result.ok after.views)
    (journal : Journaled input.views.artifacts (snapshots ++ [mapSnap saved.views.artifacts]))
    (backing : input.views.artifacts.flat = saved.views.artifacts.flat)
    (inactive : mark.current = none) (empty : mark.blocks = 0#usize)
    {rows : U32 → Option env.Decl} (table : EnvRows saved.env rows)
    (restored : EnvAgrees after.env saved.env) (drained : after.env.checking_cache = none)
    (ready : ArtifactsReady saved) :
    ArtifactsReady after := by
  obtain ⟨registry, mask, pending, _⟩ := rollback_artifact_views call journal backing
  simp [inactive] at mask
  simp [empty] at pending
  have afterTable := table.agree restored (.inl drained)
  refine ⟨?_, ?_, by simp [mask], by simp [PendingBlockGroups, pending]⟩
  · intro index entry found
    rw [registry index] at found
    exact ready.registry index entry found
  · intro key row tag spelling found kind textAt
    have read := (env_get_rows table key row).mpr ((env_get_rows afterTable key row).mp found)
    exact ready.quotients key row tag spelling read kind textAt

/-- Both quotient producers use the same exact closed list of kind texts. -/
theorem primitive_name_kind_text {kind spelling : Str}
    (call : quotient.primitive_name kind = Result.ok (.Ok spelling)) :
    ∃ q, strToUTF8? kind = some (quotientText q) := by
  unfold quotient.primitive_name at call
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at call
  have choices : kind = toStr "type" ∨ kind = toStr "ctor" ∨ kind = toStr "lift" ∨ kind = toStr "ind" := by
    split at call
    · exact .inl (by simpa using ‹decide _ = true›)
    · split at call
      · exact .inr (.inl (by simpa using ‹decide _ = true›))
      · split at call
        · exact .inr (.inr (.inl (by simpa using ‹decide _ = true›)))
        · split at call
          · exact .inr (.inr (.inr (by simpa using ‹decide _ = true›)))
          · obtain ⟨_, _, contra⟩ := bind_eq_ok call
            cases Result.ok_injective contra
  rcases choices with rfl | rfl | rfl | rfl
  · exact ⟨.type, quotient_wire_strings.1⟩
  · exact ⟨.ctor, quotient_wire_strings.2.1⟩
  · exact ⟨.lift, quotient_wire_strings.2.2.1⟩
  · exact ⟨.ind, quotient_wire_strings.2.2.2⟩

theorem replayed_quotient_text {before after : parse.Input} {row : env.Decl} {display : U32}
    (call : quotient.check_replayed before row display = Result.ok (.Ok (), after))
    {native : String} {text : Str} (kind : row.kind = .Quot native)
    (read : alloc.string.String.as_str native = Result.ok text) :
    ∃ q, strToUTF8? text = some (quotientText q) := by
  obtain ⟨k, value, spelling, _, _, _, _, tag, atText, checked, _⟩ := quotient_replayed_calls call
  have same := env.Kind.Quot.inj (tag.symm.trans kind)
  subst k
  change StdModel.strOfString native = Result.ok text at read
  obtain rfl := Result.ok_injective (atText.symm.trans read)
  exact primitive_name_kind_text checked

private theorem DeclarationReads.quotient_single {block input group start index reader declarations tail}
    (trace : DeclarationReads block input group start index reader declarations tail)
    {row : env.Decl} (member : row ∈ declarations) {tag : String} (kind : row.kind = .Quot tag) :
    group = .Single := by
  induction trace with
  | nil => simp at member
  | cons read _ ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact (replayed_quotient_row_shape read kind).1
    · exact ih earlier

private theorem DirectoryColumns.single_size {directory : parse.artifact.decls.Directory}
    {before after : parse.artifact.arena.Rows} {blocks : List DirectoryBlockRead}
    (columns : DirectoryColumns emptyDirectory directory before after blocks)
    {i size : Usize}
    (group : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice parse.artifact.decls.Group) directory.groups i = Result.ok .Single)
    (count : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice Usize) directory.sizes i = Result.ok size) :
    size = 1#usize := by
  have groupAt := vector_index_at group
  have sizeAt := vector_index_at count
  rw [columns.1] at groupAt
  rw [columns.2.1] at sizeAt
  change (blocks.map (·.group))[i.val]? = some _ at groupAt
  change (blocks.map (·.size))[i.val]? = some _ at sizeAt
  rw [List.getElem?_map] at groupAt sizeAt
  obtain ⟨entry, found, isSingle⟩ := Option.map_eq_some_iff.mp groupAt
  rw [found, Option.map_some] at sizeAt
  apply UScalar.eq_of_val_eq
  exact congrArg UScalar.val (Option.some.inj sizeAt).symm |>.trans (entry.single isSingle)

private theorem PayloadBlocksRead.quotient_text {imports needs rows directory index block input reader
    declarations output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader declarations output tail)
    {before after : parse.artifact.arena.Rows} {blocks : List DirectoryBlockRead}
    (columns : DirectoryColumns emptyDirectory directory before after blocks)
    {row : env.Decl} (member : row ∈ declarations.flatten) {tag : String} (kind : row.kind = .Quot tag)
    {text : Str} (spelling : alloc.string.String.as_str tag = Result.ok text) :
    ∃ q, strToUTF8? text = some (quotientText q) := by
  induction trace with
  | nil => simp at member
  | @cons index block input reader group size ordinal decoded after complete next middle rest output tail
      groupAt sizeAt _ count read _ _ call _ ih =>
    rw [List.flatten_cons, List.mem_append] at member
    rcases member with head | older
    · have singleGroup := read.quotient_single head kind
      subst group
      have singleSize := columns.single_size groupAt sizeAt
      subst size
      obtain ⟨sole, singleton⟩ := List.length_eq_one_iff.mp count
      have found : row = sole := by simpa only [singleton, List.mem_singleton] using head
      rw [← found] at singleton
      rw [singleton] at read
      obtain ⟨actual, checked, _, _, display, actualRead, _, checkedAt, _, _⟩ := single_block_calls call
      cases read with
      | cons read rest =>
        rw [usize_wrapping_add_zero] at read
        have same := congrArg Prod.fst (Result.ok_injective (actualRead.symm.trans read))
        have named := core.result.Result.Ok.inj same
        subst actual
        exact replayed_quotient_text (checkedAt tag kind).2.2.2 kind spelling
    · exact ih older

/-- A successful acquisition adds canonical quotient payloads and a
UTF-8 registry entry. Closing the two marks leaves the receiver idle. -/
theorem ReaderBinds.after_ready {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) (ready : ArtifactsReady before)
    {text : String} (utf8 : strToUTF8? arg.name = some text) :
    ArtifactsReady after := by
  obtain ⟨registry, _, effective, openedRows, mask, active⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨_, _, declarations, _, _, _, trace, names, _, _, _, _⟩ := call.reserved_payload_keys
  obtain ⟨installed, inactive, jobs, closedMask, closedBlocks, closedRegistry⟩ :=
    call.close_payload_rows arc mapErrOk openedRows mask active trace names
  obtain ⟨_, _, _, _, columns, _, _, _⟩ := call.directory_members
  have final := call.publish.committed arc mapErr mapErrOk jobs inactive
  have afterTable := final.2.2.2.2 _ installed
  have closedNames : RegistryNamesDecode call.closed := by
    intro index entry found
    rw [closedRegistry index, registry index] at found
    exact ready.registry index entry found
  have frames := artifact_commit_inactive_views call.publish.close mapErrOk inactive
  have afterMask : after.views.partial_definitions.val = [] := by rw [frames.1]; exact closedMask
  have afterBlocks : after.views.installed_blocks.val = [] := by rw [frames.2]; exact closedBlocks
  refine ⟨call.publish.names_decode arc mapErr mapErrOk jobs inactive closedNames utf8, ?_, ?_, ?_⟩
  · intro key row tag spelling found kind textAt
    have read := (env_get_rows afterTable key row).mp found
    unfold installedByKey at read
    cases hit : declarations.flatten.find? (fun row => row.name == key) with
    | none =>
      rw [hit, Option.orElse_none] at read
      exact ready.quotients key row tag spelling ((env_get_rows table key row).mpr read) kind textAt
    | some decoded =>
      rw [hit, Option.orElse_some] at read
      have equal := Option.some.inj read
      subst decoded
      exact trace.quotient_text columns (List.mem_of_find?_eq_some hit) kind textAt
  · simp [afterMask]
  · simp [PendingBlockGroups, afterBlocks]

theorem ReaderBinds.after_partial_definitions {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) (definitions : SourcePartialDefinitions before) :
    SourcePartialDefinitions after := by
  obtain ⟨blocks, trace, _, afterTable, _⟩ := call.committed_rows arc mapErr mapErrOk table unmasked
  intro key row found partialFlag
  have published := (env_get_rows afterTable key row).mp found
  unfold installedByKey at published
  cases member : blocks.flatten.find? (fun row => row.name == key) with
  | none =>
    rw [member, Option.orElse_none] at published
    exact definitions key row ((env_get_rows table key row).mpr published) partialFlag
  | some decoded =>
    rw [member, Option.orElse_some] at published
    cases Option.some.inj published
    exact trace.partial_definitions _ (List.mem_of_find?_eq_some member) partialFlag

theorem WriterBinds.after_partial_definitions {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) {rows : U32 → Option env.Decl} (table : EnvRows before.env rows)
    (ready : ArtifactsReady before) (definitions : SourcePartialDefinitions before) : SourcePartialDefinitions after := by
  obtain ⟨jobs, inactive⟩ := call.inner_idle mapErrOk mark
  obtain ⟨_, _, _, ⟨closedRows, closedTable⟩, rowAt⟩ := call.inner_rows arc mapErrOk table
  have afterTable := (call.publish.committed arc mapErr mapErrOk jobs inactive).2.2.2.2 closedRows closedTable
  intro key row found partialFlag
  have read := (env_get_rows closedTable key row).mpr ((env_get_rows afterTable key row).mp found)
  rcases rowAt key row read with original | ⟨saved, _⟩
  · exact definitions key row original partialFlag
  · exact ready.savedDefinitions row saved

end Layered.Check.ModuleCodec
