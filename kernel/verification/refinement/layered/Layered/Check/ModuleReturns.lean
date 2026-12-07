import LeapRefinement.EndStatement.ModuleGraph
import Layered.Check.ModuleCommit
import Layered.Check.ModuleDirectImports
import Layered.Check.ModuleSectionWrites
import Layered.Session.Spelling
import Layered.Session.Flush
import Layered.Session.TermBuilders

/-! # Artifact bind and decoder witnesses at returned calls -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement ModuleWire
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session

namespace Layered.Check.ModuleCodec

/-- The guarded commit runs the writer at the receiver and compound handle
selected from the call's pre-state. -/
theorem writer_binds_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p) :
    ∃ before after pair module sec,
      w.before = some before ∧ w.after = some after ∧
      p[w.event].pre.pairs w.value.pair = some pair ∧ w.value.arg.AtABI module ∧
      parse.Input.ensure_publishes before = .ok (.Ok ()) ∧
      w.value.bytes = bytesAtReturn sec.bytes ∧ w.value.digest = digestAtReturn sec.hash ∧
      Nonempty (WriterBinds I.dictionary I.hasher before after pair module (abiProvenance w.value.tag) sec) := by
  obtain ⟨before, after, pair, module, sec, pre, post, pairAt, argAt, guard, written, bytes, digest, _, _, _⟩ :=
    w.commit_at run
  exact ⟨before, after, pair, module, sec, pre, post, pairAt, argAt, guard, bytes, digest, writer_binds written⟩

theorem abi_string_decodes (text : String) (fits : text.toUTF8.size ≤ Usize.max) :
    strToUTF8? (stringToStr text fits) = some text := by
  apply Layered.Session.strToUTF8_of_bytes
  simp only [stringToStr, Layered.Session.bv, Layered.Session.sbv, Slice.from_val,
    List.map_map, String.toUTF8_eq_toByteArray, Layered.Check.byteArray_toList]
  exact List.map_congr_left (fun _ _ => rfl)

theorem module_arg_name_decodes {arg : ModuleArg} {module : parse.artifact.Module}
    (matched : arg.AtABI module) : strToUTF8? module.name = some arg.name := by
  obtain ⟨fits, _, _, rfl⟩ := matched
  exact abi_string_decodes arg.name fits

/-- The captured name-arena invariant supplies UTF-8 at each structural
name operand read by the writer. -/
theorem name_texts_decode {environment : env.Environment}
    (names : Layered.Session.NameKeysOK environment) : NameTextsDecode environment := by
  intro source parent component read
  unfold env.Environment.name_key at read
  simp only [lift, bind_ok] at read
  have found := Layered.Terms.arena_index_cell names.tables.2.1 read
  have index : (UScalar.cast .Usize source).val = source.val := by scalar_tac
  rw [index] at found
  exact names.utf8 _ _ _ found

/-- Local inputs to independent decoding of the emitted bytes. The direct
and sparse name operands inherit their text from the installed registries. -/
def WriterBinds.DecoderInputs {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product) : Prop :=
  NameTextsDecode call.closed.env ∧
  RegistryNamesDecode before ∧ RegistryNamesDecode call.closed ∧
  CanonicalQuotPayloads call.closed ∧
  (∀ members ∈ call.blocks.val, ∀ digest e e' d p d' p',
    parse.artifact.decls.write_block call.closed members.deref digest e d p =
      .ok (.Ok (), e', d', p') → DirectoryGuards (provenanceView tag) members.deref d d')

/-- The decoder's text premises follow from the source name arena and
the single predecessor registry of the producing call. -/
theorem WriterBinds.decoderInputs_of_registry {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (names : Layered.Session.NameKeysOK call.closed.env) (registry : RegistryNamesDecode before)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (quotients : CanonicalQuotPayloads call.closed)
    (directory : ∀ members ∈ call.blocks.val, ∀ digest e e' d p d' p',
      parse.artifact.decls.write_block call.closed members.deref digest e d p =
        .ok (.Ok (), e', d', p') → DirectoryGuards (provenanceView tag) members.deref d d') :
    call.DecoderInputs := by
  refine ⟨name_texts_decode names, registry, ?_, quotients, directory⟩
  intro index entry selected
  rw [call.inner_registry mapErrOk index] at selected
  exact registry index entry selected

private theorem finish_success_frame {before after : parse.Input}
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (store : StoreOK before.t.u.levels before.t.scope) (levels : LevelArenaWF before.t.u.levels)
    (inst : InstOK before.t) (names : FlushNameTablesOK before.env)
    (call : parse.Input.finish before = Result.ok (.Ok (), after)) :
    SettleFrame before after ∧ FlushNameTablesOK after.env := by
  obtain ⟨mid, verdict, frame, nameTables, mapped, envAt, viewsAt, rootAt, fingerprintsAt⟩ :=
    finish_pre arc store levels inst names call
  obtain rfl := mapErrOk _ _ _ mapped
  rw [mapErr _] at mapped
  have termAt := (Prod.mk.inj (Result.ok_injective mapped)).2.symm
  refine ⟨⟨viewsAt.trans frame.views, rootAt.trans frame.root, fingerprintsAt.trans frame.fingerprints,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [termAt]; exact frame.store
  · rw [termAt]; exact frame.levels
  · rw [termAt]; exact frame.inst
  · rw [termAt]; exact frame.nodes
  · rw [termAt]; exact frame.levelCells
  · rw [termAt]; exact frame.map
  · rw [envAt]; exact frame.env
  · rw [envAt]; exact frame.cache
  · rw [envAt]; exact frame.namesWF
  · rw [envAt]; exact frame.keysWF
  · rw [termAt]; exact frame.metaCells
  · rw [envAt]; exact nameTables

theorem flush_success_frame {before after : parse.Input}
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (store : StoreOK before.t.u.levels before.t.scope) (levels : LevelArenaWF before.t.u.levels)
    (inst : InstOK before.t) (names : FlushNameTablesOK before.env)
    (call : parse.Input.flush before = Result.ok (.Ok (), after)) :
    SettleFrame before after := by
  obtain ⟨_, _, _, _, _, _, _, _, first, second, finish₁, dispatch, finish₂⟩ := flush_ok mapErrOk call
  obtain ⟨frame₁, names₁⟩ := finish_success_frame arc mapErr mapErrOk store levels inst names finish₁
  rcases dispatch with ⟨_, rfl⟩ | ⟨_, budget, _, sent⟩
  · exact frame₁.trans (finish_success_frame arc mapErr mapErrOk frame₁.store frame₁.levels frame₁.inst names₁ finish₂).1
  · obtain ⟨frameS, namesS⟩ := submit_jobs_frame arc
      (a := {first with transaction_failed := true}) (b := {second with transaction_failed := true})
      frame₁.store frame₁.levels frame₁.inst names₁ sent
    have combined : SettleFrame first second :=
      ⟨frameS.views, frameS.root, frameS.fingerprints, frameS.store, frameS.levels, frameS.inst, frameS.nodes,
        frameS.levelCells, frameS.map, frameS.env, frameS.cache, frameS.namesWF, frameS.keysWF, frameS.metaCells⟩
    exact frame₁.trans (combined.trans
      (finish_success_frame arc mapErr mapErrOk combined.store combined.levels combined.inst namesS finish₂).1)

/-- The stores and structural names survive a checkpoint in an active or
inactive module. Freezing preserves the cells used by earlier registry entries. -/
theorem checkpoint_physical {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (store : StoreOK before.t.u.levels before.t.scope) (levels : LevelArenaWF before.t.u.levels)
    (memo : InstOK before.t) (names : Layered.Session.NameKeysOK before.env) :
    StoreOK after.t.u.levels after.t.scope ∧ LevelArenaWF after.t.u.levels ∧ InstOK after.t ∧
      NameKeysOK after.env ∧ ArenaExtends before.t.u.levels after.t.u.levels ∧
      ArenaExtends before.t.scope.nodes after.t.scope.nodes := by
  obtain ⟨_, flush, freeze, began, _⟩ := Layered.Check.input_checkpoint_frame call
  have frame := flush_success_frame arc mapErr mapErrOk store levels memo names.tables.flush flush
  obtain ⟨storeAt, wf, instAt, nodeCells, _, levelCells, _⟩ :=
    Layered.Check.terms_freeze_ok frame.store frame.levels frame.inst (fun _ _ _ h => arc _ _ _ h) freeze
  have namesAt := names.agree frame.env frame.namesWF frame.keysWF
  obtain ⟨agree, displays, keys⟩ := begin_env_agrees arc frame.namesWF frame.keysWF began
  refine ⟨storeAt, wf, instAt, namesAt.agree agree displays keys, ?_, ?_⟩
  · intro slot value found
    simpa only [levelCells, frame.levelCells] using found
  · intro slot value found
    simpa only [nodeCells, frame.nodes] using found

/-- The writer's local decoding premises follow from the physical entry
invariants and the actual inner checkpoint return. -/
theorem WriterBinds.decoderInputs_of_ready {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {rows : U32 → Option env.Decl} (table : EnvRows before.env rows)
    (names : NameKeysOK before.env) (ready : ArtifactsReady before)
    (store : StoreOK before.t.u.levels before.t.scope) (levels : LevelArenaWF before.t.u.levels)
    (intern : InstOK before.t) : call.DecoderInputs := by
  obtain ⟨flushed, flush, keys, _, rowAt⟩ := call.inner_rows arc mapErrOk table
  let moved := {before with views := {before.views with installed_blocks := call.emptied}}
  have frame := flush_success_frame (before := moved) arc mapErr mapErrOk store levels intern names.tables.flush flush
  have cells : arenaCell call.closed.env.name_keys = arenaCell before.env.name_keys := by
    rw [keys]
    exact arenaCell_agree names.tables.2.1 frame.keysWF frame.env.2.2.2.2.2.2.2
  have texts : NameTextsDecode call.closed.env := by
    intro source parent component read
    unfold env.Environment.name_key at read
    simp only [lift, bind_ok] at read
    rw [keys] at read
    have found := arena_index_cell frame.keysWF read
    have cast : (UScalar.cast .Usize source).val = source.val := by scalar_tac
    rw [cast, ← keys, cells] at found
    exact names.utf8 _ _ _ found
  refine ⟨texts, ready.registry, ?_, ?_, ?_⟩
  · intro key entry selected
    rw [call.inner_registry mapErrOk key] at selected
    exact ready.registry key entry selected
  · intro key row native text found kind decoding
    rcases rowAt key row found with installed | ⟨saved, _⟩
    · exact ready.quotients key row native text installed kind decoding
    · obtain ⟨_, _, defKind⟩ := ready.savedDefinitions row saved
      rw [defKind] at kind
      cases kind
  · intro members present digest e e' d p d' p' written
    rw [call.blocks_at] at present
    apply directoryGuards_of_pendingGroup written
    intro key row group first selected classification
    have shape := ready.groups members present key
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using first)
    rcases rowAt key row selected with read | ⟨saved, same⟩
    · simpa only [alloc.vec.Vec.deref, Slice.from_val] using shape.2 row group read classification
    · exact (shape.1 row saved same).elim

private theorem encoder_texts_at {input : parse.Input} (texts : NameTextsDecode input.env)
    {encoder : Encoder} (inputAt : encoder.input = input) : EncoderTextsDecode encoder :=
  ⟨inputAt.symm ▸ texts, fun _ value _ _ read =>
    ⟨alloc.sync.Arc.deref value, Layered.Session.strToUTF8_of_bytes (Layered.Session.bv_strOfString read)⟩⟩

/-- Independently decode the product and recover the syntax operands at
their producing encoder calls. -/
theorem WriterBinds.decoded_section {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    {moduleText : String} (moduleName : strToUTF8? arg.name = some moduleText)
    (inputs : call.DecoderInputs) :
    ∃ records : SectionRecords, decodeSection (bytesAtReturn product.bytes) = some records ∧
      records.manifest.name = moduleText ∧ records.manifest.tag = provenanceView tag ∧
      SyntaxSourcesAt call.closed call.rows records ∧
      ManifestDependenciesWritten call.closed arg arg.toolchain tag call.imports records.manifest ∧
      DirectoryAddresses records.directory call.addresses.val ∧
      List.Forall₂ (PayloadSourceAt call.closed) call.rows.declarations.val records.payload ∧
      List.Forall₂ (fun members => DirectoryBlockWritten call.closed members.val) call.blocks.val records.directory := by
  obtain ⟨order, _, assembly⟩ := call.section_assembly
  obtain ⟨texts, direct, sparse, canonical, guards⟩ := inputs
  simpa only [bytesAtReturn, order, alloc.vec.Vec.deref, Slice.from_val] using
    assembly.decoded (fun _ inputAt => encoder_texts_at texts inputAt) moduleName (call.direct_names_decode direct) sparse canonical
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using guards)

/-- The levels actually encoded by a successful writer belong to its closed
input. The close may settle jobs, and all earlier level cells keep their readings. -/
theorem WriterBinds.closed_universes {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (store : StoreOK before.t.u.levels before.t.scope) (levels : LevelArenaWF before.t.u.levels)
    (memo : InstOK before.t) (names : Layered.Session.NameKeysOK before.env) (inputs : call.DecoderInputs) :
    LevelArenaWF call.closed.t.u.levels ∧ ArenaExtends before.t.u.levels call.closed.t.u.levels ∧
      LocalUniversesOK call.closed.t.u.levels call.rows := by
  obtain ⟨settled, flush, termsAt⟩ := artifact_commit_terms call.closeModule
  let moved := {before with views := {before.views with installed_blocks := call.emptied}}
  have frame := flush_success_frame (before := moved) arc mapErr mapErrOk store levels memo names.tables.flush flush
  have closedWF : LevelArenaWF call.closed.t.u.levels := termsAt.symm ▸ frame.levels
  have growth : ArenaExtends before.t.u.levels call.closed.t.u.levels := by
    intro slot level read
    rw [termsAt, frame.levelCells]
    exact read
  obtain ⟨_, _, assembly⟩ := call.section_assembly
  obtain ⟨texts, _, _, canonical, _⟩ := inputs
  exact ⟨closedWF, growth, assembly.universe_store (fun _ inputAt => encoder_texts_at texts inputAt) canonical closedWF⟩

private theorem source_at {α β : Type} {related : α → β → Prop}
    {keys : List α} {records : List β} (fields : List.Forall₂ related keys records)
    {i : Nat} {record : β} (selected : records[i]? = some record) :
    ∃ key, keys[i]? = some key ∧ related key record := by
  induction fields generalizing i with
  | nil => simp at selected
  | cons field _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj selected
      exact ⟨_, rfl, field⟩
    | succ i =>
      exact ih (by simpa using selected)

theorem WriterBinds.syntax_sources {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    {moduleText : String} (moduleName : strToUTF8? arg.name = some moduleText)
    (inputs : call.DecoderInputs) {records : SectionRecords}
    (decoded : decodeSection (bytesAtReturn product.bytes) = some records) :
    SyntaxSourcesAt call.closed call.rows records := by
  obtain ⟨observed, read, _, _, fields, _, _, _⟩ := call.decoded_section moduleName inputs
  exact Option.some.inj (read.symm.trans decoded) ▸ fields

theorem WriterBinds.name_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    {moduleText : String} (moduleName : strToUTF8? arg.name = some moduleText)
    (inputs : call.DecoderInputs) {records : SectionRecords}
    (decoded : decodeSection (bytesAtReturn product.bytes) = some records)
    {i : Nat} {record : NameRec} (selected : records.names[i]? = some record) :
    ∃ key, call.rows.names.val[i]? = some key ∧ NameSourceAt call.closed key record :=
  source_at (call.syntax_sources moduleName inputs decoded).1 selected

theorem WriterBinds.level_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    {moduleText : String} (moduleName : strToUTF8? arg.name = some moduleText)
    (inputs : call.DecoderInputs) {records : SectionRecords}
    (decoded : decodeSection (bytesAtReturn product.bytes) = some records)
    {i : Nat} {record : LevelRec} (selected : records.levels[i]? = some record) :
    ∃ entry, (call.rows.levels.val.zip call.rows.level_parameters.val)[i]? = some entry ∧
      LevelSourceAt call.closed entry record :=
  source_at (call.syntax_sources moduleName inputs decoded).2.1 selected

/-- Identify the source cell and memoized key at a decoded term index. -/
theorem WriterBinds.term_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    {moduleText : String} (moduleName : strToUTF8? arg.name = some moduleText)
    (inputs : call.DecoderInputs) {records : SectionRecords}
    (decoded : decodeSection (bytesAtReturn product.bytes) = some records)
    {i : Nat} {record : TermRec} (selected : records.terms[i]? = some record) :
    ∃ key, call.rows.terms.val[i]? = some key ∧ TermSourceAt call.closed key record :=
  source_at (call.syntax_sources moduleName inputs decoded).2.2 selected

/-- The selected payload is written from the declaration at its committed key. -/
theorem WriterBinds.decoded_payload_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    {moduleText : String} (moduleName : strToUTF8? arg.name = some moduleText)
    (inputs : call.DecoderInputs) {records : SectionRecords}
    (decoded : decodeSection (bytesAtReturn product.bytes) = some records)
    {i : Nat} {record : PayloadRec} (selected : records.payload[i]? = some record) :
    ∃ key, call.rows.declarations.val[i]? = some key ∧ PayloadSourceAt call.closed key record := by
  obtain ⟨observed, read, _, _, _, _, _, fields, _⟩ := call.decoded_section moduleName inputs
  have same := Option.some.inj (read.symm.trans decoded)
  exact source_at fields (same.symm ▸ selected)

/-- Decode the exact successful product under the writer's local text and
block conditions. The ABI module name supplies its own UTF-8 evidence. -/
theorem writer_decodes_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p)
    (inputs : ∀ {before after pair module sec},
      w.before = some before → w.after = some after →
      p[w.event].pre.pairs w.value.pair = some pair → w.value.arg.AtABI module →
      w.value.bytes = bytesAtReturn sec.bytes → w.value.digest = digestAtReturn sec.hash →
      ∀ call : WriterBinds I.dictionary I.hasher before after pair module (abiProvenance w.value.tag) sec,
        call.DecoderInputs) :
    ∃ records : SectionRecords, decodeSection w.value.bytes = some records ∧
      records.manifest.name = w.value.arg.name ∧ records.manifest.tag = w.value.tag := by
  obtain ⟨_, _, _, _, _, pre, post, pairAt, argAt, _, bytes, digest, ⟨call⟩⟩ :=
    writer_binds_at_return run w
  obtain ⟨records, decoded, nameAt, tagAt, _⟩ :=
    call.decoded_section (module_arg_name_decodes argAt) (inputs pre post pairAt argAt bytes digest call)
  have tagEq : provenanceView (abiProvenance w.value.tag) = w.value.tag := by cases w.value.tag <;> rfl
  exact ⟨records, bytes.symm ▸ decoded, nameAt, tagAt.trans tagEq⟩

/-- The import witnesses use the bytes at the event and the actual mutable
receiver returned after closing the two temporary marks. -/
theorem reader_binds_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p) :
    ∃ before after module fits tag,
      a.before = some before ∧ a.after = some after ∧ a.value.arg.AtABI module ∧
      a.value.tag = provenanceAtReturn tag ∧
      Nonempty (ReaderBinds I.dictionary I.hasher before after module (abiBytes a.value.bytes fits)
        (abiDigest a.value.expected) tag) := by
  obtain ⟨before, after, module, fits, tag, pre, post, argAt, read, tagAt, _⟩ := a.import_at run
  exact ⟨before, after, module, fits, tag, pre, post, argAt, tagAt, reader_binds read⟩

theorem abiBytes_roundtrip (bytes : WireBytes) (fits : bytes.length ≤ Usize.max) :
    (abiBytes bytes fits).val.map (fun b => UInt8.ofNat b.val) = bytes := by
  rw [abiBytes, abiSlice, Slice.from_val, List.map_map]
  conv_rhs => rw [← List.map_id bytes]
  exact List.map_congr_left (fun byte _ => show UInt8.ofNat byte.toNat = byte from UInt8.ofNat_toNat)

theorem receiver_decodes_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p) :
    ∃ records : SectionRecords, decodeSection a.value.bytes = some records ∧ records.manifest.tag = a.value.tag := by
  obtain ⟨_, _, _, fits, tag, _, _, _, tagAt, ⟨call⟩⟩ := reader_binds_at_return run a
  obtain ⟨records, decoded, tagRead, _⟩ := call.decoded_section
  exact ⟨records, by simpa only [abiBytes_roundtrip] using decoded, tagRead.trans tagAt.symm⟩

/-- The public writer's digest is the digest of the bytes it returned. -/
theorem writer_hash_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {rust : PublicArtifactOps b}
    {p : EndPrefix LaterOp} (binding : ArtifactWrapperBinding rust I) (run : ModuleExec I p) (w : Product p) :
    ∃ bytes : Slice U8,
      bytes.val.map (fun b => UInt8.ofNat b.val) = w.value.bytes ∧
      digestAtReturn (rust.blake3Digest bytes) = w.value.digest := by
  obtain ⟨_, _, _, _, product, _, _, _, _, _, bytes, digest, ⟨call⟩⟩ := writer_binds_at_return run w
  obtain ⟨_, _, assembly⟩ := call.section_assembly
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, buffers⟩ := assembly
  obtain ⟨_, _, _, _, _, _, _, _, _, hashed⟩ := buffers
  have hashEq := Result.ok_injective ((binding.2.2 product.bytes.deref).symm.trans hashed.2)
  refine ⟨product.bytes.deref, ?_, (congrArg digestAtReturn hashEq).trans digest.symm⟩
  simpa only [bytesAtReturn, alloc.vec.Vec.deref, Slice.from_val] using bytes.symm

private theorem digest_roundtrip (digest : Digest) : digestAtReturn (abiDigest digest) = digest := by
  apply Vector.mk_eq.mpr
  apply _root_.Array.ext'
  simp only [abiDigest, Aeneas.Std.Array.from_val, List.map_map]
  conv_rhs => rw [← List.map_id digest.toArray.toList]
  exact List.map_congr_left (fun byte _ => show UInt8.ofNat byte.toNat = byte from UInt8.ofNat_toNat)

/-- A successful public acquisition compared the expected digest with the
digest of the original argument bytes. -/
theorem receiver_hash_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {rust : PublicArtifactOps b}
    {p : EndPrefix LaterOp} (binding : ArtifactWrapperBinding rust I) (run : ModuleExec I p) (a : Acq p) :
    ∃ (fits : a.value.bytes.length ≤ Usize.max),
      digestAtReturn (rust.blake3Digest (abiBytes a.value.bytes fits)) = a.value.expected := by
  obtain ⟨_, _, _, fits, _, _, _, _, _, ⟨call⟩⟩ := reader_binds_at_return run a
  have hashEq := Result.ok_injective ((binding.2.2 (abiBytes a.value.bytes fits)).symm.trans call.hash)
  exact ⟨fits, (congrArg digestAtReturn hashEq).trans (digest_roundtrip _)⟩

private def PairMarksInactive (state : EndHostState) : Prop :=
  ∀ id pair, state.pairs id = some pair → pair.module.views.current = none

private theorem pair_marks_update {state : EndHostState} (prior : PairMarksInactive state)
    {id : TokenId} {value : Option parse.artifact.ModuleCheckpoint}
    (new : ∀ pair, value = some pair → pair.module.views.current = none) :
    PairMarksInactive { state with pairs := setHostEntry state.pairs id value } := by
  intro slot pair found
  change setHostEntry state.pairs id value slot = some pair at found
  by_cases same : slot = id
  · exact new pair (by simpa only [setHostEntry, same, ↓reduceIte] using found)
  · exact prior slot pair (by simpa only [setHostEntry, same, ↓reduceIte] using found)

private theorem pair_marks_step {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {st : EndHostState} {ev : EndEvent LaterOp} (step : moduleGraph I st ev) (prior : PairMarksInactive st) :
    PairMarksInactive ev.pre ∧ PairMarksInactive ev.post := by
  obtain ⟨index, call, pre, ret, post, obs⟩ := ev
  obtain ⟨drops, run⟩ := step
  have preKnown : PairMarksInactive pre := by
    intro id pair found
    change pre = obs.applyDrops st at drops
    rw [drops] at found
    change (if id ∈ obs.droppedPairs then none else st.pairs id) = some pair at found
    split at found
    · cases found
    · exact prior id pair found
  refine ⟨preKnown, ?_⟩
  have kept (same : post.pairs = pre.pairs) : PairMarksInactive post := by
    intro id pair found
    exact preKnown id pair (same ▸ found)
  have updated {id value} (same : post.pairs = setHostEntry pre.pairs id value)
      (new : ∀ pair : parse.artifact.ModuleCheckpoint, value = some pair → pair.module.views.current = none) :
      PairMarksInactive post := by
    intro id pair found
    exact pair_marks_update preKnown new id pair (same ▸ found)
  cases call with
  | session call => exact kept run.2.2.1
  | later _ => exact False.elim run
  | moduleOp op =>
    cases op <;> dsimp only [moduleGraphWith, mutateAt, beginAt, movePair] at run
    case newRoot =>
      obtain ⟨_, _, _, atPost⟩ := run
      apply kept
      rw [atPost]
      rfl
    case nameNative =>
      obtain ⟨_, _, _, _, _, _, atPost⟩ := run
      apply kept
      rw [atPost]
      rfl
    case enterRootView =>
      obtain ⟨_, _, _, _, _, _, _, _, atPost⟩ := run
      apply kept
      rw [atPost]
      rfl
    case importArtifact =>
      obtain ⟨_, _, _, _, _, _, _, _, atPost⟩ := run
      apply kept
      rw [atPost]
      rfl
    case beginArtifact =>
      obtain ⟨_, _, _, _, raw, _, began, _, result⟩ := run
      cases raw with
      | Err _ =>
        apply kept
        rw [result.2]
        rfl
      | Ok pair =>
        obtain ⟨_, _, _, ⟨opened⟩⟩ := begin_module_binds began
        exact updated (congrArg EndHostState.pairs result.2)
          (fun candidate same => Option.some.inj same ▸ opened.module_mark_inactive)
    case rollbackArtifact =>
      obtain ⟨_, _, raw, _, _, _, _, _, result⟩ := run
      cases raw <;> exact updated (congrArg EndHostState.pairs result.2) (fun _ impossible => nomatch impossible)
    case commitArtifact =>
      obtain ⟨_, _, _, _, raw, _, _, _, _, _, result⟩ := run
      cases raw <;> exact updated (congrArg EndHostState.pairs result.2) (fun _ impossible => nomatch impossible)

private theorem pair_marks_prefix {LaterOp : Type → Type} {b : BuildIdentity} {I : ArtifactInterpretation b}
    {p : EndPrefix LaterOp} (run : ModuleExec I p) :
    PairMarksInactive p.endState ∧ ∀ ev ∈ p, PairMarksInactive ev.pre := by
  induction run with
  | nil =>
    constructor
    · intro id pair impossible
      cases impossible
    · simp
  | @snoc p ev run atIndex step ih =>
    obtain ⟨pre, post⟩ := pair_marks_step step.2 ih.1
    refine ⟨by simpa [EndPrefix.endState] using post, ?_⟩
    intro event found
    rcases List.mem_append.mp found with past | now
    · exact ih.2 event past
    · rw [List.mem_singleton] at now
      subst event
      exact pre

/-- The wrapper consumes the compound handle opened at an inactive mask. -/
theorem product_module_mark_inactive {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p)
    {pair : parse.artifact.ModuleCheckpoint} (owned : p[w.event].pre.pairs w.value.pair = some pair) :
    pair.module.views.current = none :=
  (pair_marks_prefix run).2 p[w.event] (List.getElem_mem (h := w.event.isLt)) w.value.pair pair owned

/-- At the writer's actual returned receiver, the newly installed table
belongs to the product's module and uses its recorded block order. -/
theorem writer_tables_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    ∃ before after pair module sec,
      w.before = some before ∧ w.after = some after ∧
      p[w.event].pre.pairs w.value.pair = some pair ∧ w.value.arg.AtABI module ∧
      w.value.bytes = bytesAtReturn sec.bytes ∧ w.value.digest = digestAtReturn sec.hash ∧
      ∃ (call : WriterBinds I.dictionary I.hasher before after pair module (abiProvenance w.value.tag) sec),
        InstalledTablesAt after module.index call.rows call.addresses ∧
        call.rows.declarations.val = call.blocks.val.flatMap (fun block => block.val) := by
  obtain ⟨before, after, pair, module, sec, atPre, atPost, pairAt, argAt, _, bytes, digest, ⟨call⟩⟩ :=
    writer_binds_at_return run w
  have marks := (pair_marks_prefix run).2 p[w.event] (List.getElem_mem (h := w.event.isLt))
  exact ⟨before, after, pair, module, sec, atPre, atPost, pairAt, argAt, bytes, digest, call,
    call.tables_at arc mapErr mapErrOk (marks w.value.pair pair pairAt), call.section_assembly.1⟩

/-- The actual public product, its inner close and the independently decoded
fields of the byte stream. -/
structure WriterAt {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) {p : EndPrefix LaterOp} (w : Product p) where
  before : parse.Input
  after : parse.Input
  pair : parse.artifact.ModuleCheckpoint
  module : parse.artifact.Module
  product : parse.artifact.Section
  source : w.before = some before
  returned : w.after = some after
  owns : p[w.event].pre.pairs w.value.pair = some pair
  argument : w.value.arg.AtABI module
  publishes : parse.Input.ensure_publishes before = .ok (.Ok ())
  bytes : w.value.bytes = bytesAtReturn product.bytes
  digest : w.value.digest = digestAtReturn product.hash
  bind : WriterBinds I.dictionary I.hasher before after pair module (abiProvenance w.value.tag) product
  records : SectionRecords
  decoded : decodeSection w.value.bytes = some records
  manifestName : records.manifest.name = w.value.arg.name
  provenance : records.manifest.tag = w.value.tag
  dependencies : ManifestDependenciesWritten bind.closed module module.toolchain (abiProvenance w.value.tag) bind.imports
    records.manifest
  syntaxFields : SyntaxSourcesAt bind.closed bind.rows records
  payload : List.Forall₂ (PayloadSourceAt bind.closed) bind.rows.declarations.val records.payload
  directory : List.Forall₂ (fun members => DirectoryBlockWritten bind.closed members.val) bind.blocks.val records.directory
  addresses : DirectoryAddresses records.directory bind.addresses.val
  registry : InstalledTablesAt after module.index bind.rows bind.addresses
  localOrder : bind.rows.declarations.val = bind.blocks.val.flatMap (fun block => block.val)

/-- The decoder premises compose with the observed publication and packed
registry witnesses at the same returned call. -/
theorem writer_fields_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (inputs : ∀ {before after pair module sec},
      w.before = some before → w.after = some after →
      p[w.event].pre.pairs w.value.pair = some pair → w.value.arg.AtABI module →
      w.value.bytes = bytesAtReturn sec.bytes → w.value.digest = digestAtReturn sec.hash →
      ∀ call : WriterBinds I.dictionary I.hasher before after pair module (abiProvenance w.value.tag) sec,
        call.DecoderInputs) : Nonempty (WriterAt I w) := by
  obtain ⟨before, after, pair, module, sec, pre, post, pairAt, argAt, guard, bytes, digest, ⟨call⟩⟩ :=
    writer_binds_at_return run w
  have marks := (pair_marks_prefix run).2 p[w.event] (List.getElem_mem (h := w.event.isLt))
  have registry := call.tables_at arc mapErr mapErrOk (marks w.value.pair pair pairAt)
  obtain ⟨records, decoded, nameAt, tagAt, syntaxFields, dependencies, directory, payload, directoryFields⟩ :=
    call.decoded_section (module_arg_name_decodes argAt) (inputs pre post pairAt argAt bytes digest call)
  have tagEq : provenanceView (abiProvenance w.value.tag) = w.value.tag := by cases w.value.tag <;> rfl
  exact ⟨⟨before, after, pair, module, sec, pre, post, pairAt, argAt, guard, bytes, digest, call, records,
    bytes.symm ▸ decoded, nameAt, tagAt.trans tagEq, dependencies, syntaxFields, payload, directoryFields,
    directory, registry, call.section_assembly.1⟩⟩

/-- The physical entry facts consumed by the successful writer's local
decoder proof. These are projections of the reachable receiver. -/
structure WriterEntryReady (input : parse.Input) : Prop where
  rows : ∃ rows, EnvRows input.env rows
  names : NameKeysOK input.env
  artifacts : ArtifactsReady input
  store : StoreOK input.t.u.levels input.t.scope
  levels : LevelArenaWF input.t.u.levels
  inst : InstOK input.t

theorem ArtifactsReady.reads_frame {before after : parse.Input} {rows : U32 → Option env.Decl}
    (ready : ArtifactsReady before) (entry : EnvRows before.env rows) (exit : EnvRows after.env rows)
    (registry : ∀ key, moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key)
    (mask : after.views.partial_definitions.val = before.views.partial_definitions.val)
    (blocks : after.views.installed_blocks.val = before.views.installed_blocks.val) :
    ArtifactsReady after := by
  have same {key : U32} {row : env.Decl} (found : env.Environment.get after.env key = Result.ok (.Ok row)) :
      env.Environment.get before.env key = Result.ok (.Ok row) :=
    (env_get_rows entry key row).mpr ((env_get_rows exit key row).mp found)
  refine ⟨?_, fun _ _ _ _ found => ready.quotients _ _ _ _ (same found), ?_, ?_⟩
  · intro key registryEntry found
    exact ready.registry key registryEntry ((registry key) ▸ found)
  · simpa only [mask] using ready.savedDefinitions
  · intro block present key keyAt
    have original : block ∈ before.views.installed_blocks.val := by rwa [blocks] at present
    obtain ⟨outside, group⟩ := ready.groups block original key keyAt
    exact ⟨by simpa only [mask] using outside, fun row tag found => group row tag (same found)⟩

theorem ArtifactsReady.rows_frame {before after : parse.Input} {rows : U32 → Option env.Decl}
    (ready : ArtifactsReady before) (entry : EnvRows before.env rows) (exit : EnvRows after.env rows)
    (views : moduleViewFields after.views = moduleViewFields before.views) : ArtifactsReady after := by
  have registry : after.views.artifacts = before.views.artifacts := congrArg (fun fields => fields.2.2.1) views
  exact ready.reads_frame entry exit (fun key => by rw [registry])
    (congrArg (fun fields => fields.1.val) views) (congrArg (fun fields => fields.2.2.2.val) views)

private theorem WriterEntryReady.intern {before after : parse.Input} {key : env.NameKey} {nameKey : U32}
    (ready : WriterEntryReady before) (main : KeyLive before.env key)
    (intern : env.Environment.intern_name before.env key = Result.ok (nameKey, after.env))
    (returned : after = { before with env := after.env }) : WriterEntryReady after := by
  obtain ⟨rows, table⟩ := ready.rows
  have kept := table.of_declsKept (intern_name_facts ready.names.tables intern).2.2
  have views : after.views = before.views := by rw [returned]
  have terms : after.t = before.t := by rw [returned]
  exact ⟨⟨rows, kept⟩, ready.names.intern main intern, ready.artifacts.rows_frame table kept (congrArg moduleViewFields views),
    terms.symm ▸ ready.store, terms.symm ▸ ready.levels, terms.symm ▸ ready.inst⟩

/-- The flush and the environment journal opened by a successful
checkpoint retain the same name-map backing. -/
theorem checkpoint_name_backing {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) :
    after.env.name_map.flat = before.env.name_map.flat := by
  obtain ⟨_, flush, _, began, _⟩ := input_checkpoint_frame call
  have frame := flush_success_frame arc mapErr mapErrOk ready.store ready.levels ready.inst
    ready.names.tables.flush flush
  obtain ⟨agree, _, _⟩ := begin_env_agrees arc frame.namesWF frame.keysWF began
  exact agree.2.2.2.1.trans frame.env.2.2.2.1

/-- The physical tables at an owned rollback are the saved checkpoint's
tables. This result uses the state returned by the join, before the rewind. -/
theorem restored_checkpoint_physical {joined saved after : parse.Input}
    {frozen : term.Terms} {cp : parse.transaction.Checkpoint}
    {rows : U32 → Option env.Decl} {snapshots : List env.Environment} {snapshot : env.Environment}
    (arc : ArcGetMutLaw) (current : WriterEntryReady joined) (savedReady : WriterEntryReady saved)
    (savedRows : EnvRows saved.env rows) (agrees : EnvAgrees saved.env snapshot)
    (journal : EnvJournaled joined.env (snapshots ++ [snapshot]))
    (mark : term.Terms.checkpoint saved.t = Result.ok cp.terms)
    (nameExtent : cp.names.val = arenaLen saved.env.names)
    (nodes : arenaVals saved.t.scope.nodes <+: arenaVals joined.t.scope.nodes)
    (metas : arenaVals saved.t.scope.meta <+: arenaVals joined.t.scope.meta)
    (levels : arenaVals saved.t.u.levels <+: arenaVals joined.t.u.levels)
    (freeze : term.Terms.freeze joined.t = Result.ok frozen)
    (rewind : term.Terms.rewind frozen cp.terms = Result.ok after.t)
    (undo : env.Environment.rollback_transaction joined.env cp.names = Result.ok after.env) :
    EnvRows after.env rows ∧ NameKeysOK after.env ∧ EnvJournaled after.env snapshots ∧
      StoreOK after.t.u.levels after.t.scope ∧ LevelArenaWF after.t.u.levels ∧ InstOK after.t ∧
      arenaCell after.t.scope.nodes = arenaCell saved.t.scope.nodes ∧
      arenaCell after.t.u.levels = arenaCell saved.t.u.levels := by
  obtain ⟨store, univs, _, nodesAt, metasAt, levelsAt, _⟩ :=
    terms_freeze_ok current.store current.levels current.inst (fun _ _ _ h => arc _ _ _ h) freeze
  have frozenNodes := arenaVals_eq_of_cells current.store.terms.nodesWF store.terms.nodesWF nodesAt
  have frozenMetas := arenaVals_eq_of_cells current.store.terms.metasWF store.terms.metasWF metasAt
  have frozenLevels := arenaVals_eq_of_cells current.levels.mem univs.mem levelsAt
  obtain ⟨nodeExtent, levelExtent⟩ := terms_checkpoint_spec savedReady.store.terms.nodesWF
    savedReady.levels.mem mark
  obtain ⟨afterStore, afterLevels, afterInst, rowNodes, _, rowLevels⟩ :=
    terms_rewind_restores (fun _ _ _ h => arc _ _ _ h) savedReady.store savedReady.levels store univs
      (frozenNodes ▸ nodes) (frozenMetas ▸ metas) (frozenLevels ▸ levels) nodeExtent levelExtent rewind
  have names := savedReady.names.tables
  have nameLength : cp.names.val = (arenaVals snapshot.names).length := by
    rw [← agrees.2.2.2.2.2.2.1, arenaVals_length names.1]
    exact nameExtent
  have keyLength : cp.names.val = (arenaVals snapshot.name_keys).length := by
    rw [← agrees.2.2.2.2.2.2.2, arenaVals_length names.2.1, ← names.2.2.1]
    exact nameExtent
  obtain ⟨journal, restored, wfNames, wfKeys, cache⟩ :=
    env_rollback_journaled arc journal current.names.tables.1 current.names.tables.2.1 nameLength keyLength undo
  have same := restored.trans agrees.symm
  refine ⟨savedRows.agree same (.inl cache), savedReady.names.agree same wfNames wfKeys, journal,
    afterStore, afterLevels, afterInst, funext (fun slot => ?_), funext (fun slot => ?_)⟩
  · rw [arenaCell_eq_vals afterStore.terms.nodesWF, arenaCell_eq_vals savedReady.store.terms.nodesWF, rowNodes]
  · rw [arenaCell_eq_vals afterLevels.mem, arenaCell_eq_vals savedReady.levels.mem, rowLevels]

/-- The name builders retain physical readiness through active and inactive views. -/
theorem WriterEntryReady.str_name {before after : parse.Input} {pre key : U32} {text : Str}
    (ready : WriterEntryReady before) (parent : pre.val < arenaLen before.env.name_keys)
    (utf8 : ∃ spelling, strToUTF8? text = some spelling)
    (call : parse.Input.str_name before pre text = Result.ok (key, after)) :
    WriterEntryReady after ∧ after.views = before.views := by
  obtain ⟨intern, returned⟩ := input_str_name_call call
  exact ⟨ready.intern (key := .Str pre text) ⟨parent, utf8⟩ intern returned, by rw [returned]⟩

theorem WriterEntryReady.num_name {before after : parse.Input} {pre key : U32} {number : num_bigint.biguint.BigUint}
    (ready : WriterEntryReady before) (parent : pre.val < arenaLen before.env.name_keys)
    (call : parse.Input.num_name before pre number = Result.ok (key, after)) :
    WriterEntryReady after ∧ after.views = before.views := by
  obtain ⟨intern, returned⟩ := input_num_name_call call
  exact ⟨ready.intern (key := .Num pre number) parent intern returned, by rw [returned]⟩

private theorem WriterEntryReady.terms {before after : parse.Input} (ready : WriterEntryReady before)
    (returned : after = { before with t := after.t }) (store : StoreOK after.t.u.levels after.t.scope)
    (levels : LevelArenaWF after.t.u.levels) (inst : InstOK after.t) :
    WriterEntryReady after ∧ after.views = before.views := by
  obtain ⟨rows, table⟩ := ready.rows
  have environment : after.env = before.env := by rw [returned]
  have afterRows : EnvRows after.env rows := environment.symm ▸ table
  have views : after.views = before.views := by rw [returned]
  exact ⟨⟨⟨rows, afterRows⟩, environment.symm ▸ ready.names,
    ready.artifacts.rows_frame table afterRows (congrArg moduleViewFields views), store, levels, inst⟩, views⟩

/-- The term builders grow the input arenas without changing the owner tables or masks. -/
theorem WriterEntryReady.level {before after : parse.Input} {level : level_ast.Univ} {key : U32}
    (ready : WriterEntryReady before) (call : parse.Input.level before level = Result.ok (key, after)) :
    WriterEntryReady after ∧ after.views = before.views := by
  obtain ⟨step, returned⟩ := input_level_call call
  obtain ⟨_, store, levels, inst, _, _⟩ := terms_level_ok ready.store ready.levels ready.inst step
  exact ready.terms returned store levels inst

theorem WriterEntryReady.node {before after : parse.Input} {node : expr_ast.Node} {key : U32}
    (ready : WriterEntryReady before) (live : NodeHandlesLive (arenaLen before.env.name_keys)
      (arenaLen before.t.u.levels) (arenaLen before.t.scope.nodes) node)
    (call : parse.Input.node before node = Result.ok (key, after)) :
    WriterEntryReady after ∧ after.views = before.views := by
  obtain ⟨step, returned⟩ := input_node_call call
  obtain ⟨raw, decoded⟩ := rawOfNode_live ready.store live
  obtain ⟨store, grows, u, _⟩ := terms_node_store_ok ready.store decoded step
  have scope := terms_node_scope step
  obtain ⟨values, same, memo⟩ := ready.inst
  have inst : InstOK after.t := by
    refine ⟨values, ?_, ?_⟩
    · rw [scope]; exact same
    · rw [scope]; exact memo.mono grows (ArenaExtends.refl _)
  exact ready.terms returned store (u.symm ▸ ready.levels) inst

private theorem WriterEntryReady.settle {before after : parse.Input} (ready : WriterEntryReady before)
    (frame : SettleFrame before after) : WriterEntryReady after := by
  obtain ⟨rows, table⟩ := ready.rows
  have kept := table.agree frame.env (.inr frame.cache)
  exact ⟨⟨rows, kept⟩, ready.names.agree frame.env frame.namesWF frame.keysWF,
    ready.artifacts.rows_frame table kept (congrArg moduleViewFields frame.views), frame.store, frame.levels, frame.inst⟩

theorem WriterEntryReady.finish {before after : parse.Input}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ready : WriterEntryReady before) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.Input.finish before = Result.ok (verdict, after)) :
    WriterEntryReady after ∧ after.views = before.views ∧
      (∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) ↔
        env.Environment.get before.env key = Result.ok (.Ok row)) ∧
      ArenaExtends before.t.scope.nodes after.t.scope.nodes ∧
      ArenaExtends before.t.u.levels after.t.u.levels ∧ ArenaExtends before.t.scope.meta after.t.scope.meta := by
  obtain ⟨mid, pending, frame, _, mapped, envAt, viewAt, _, _⟩ :=
    finish_pre arc ready.store ready.levels ready.inst ready.names.tables.flush call
  have middle := ready.settle frame
  obtain ⟨rows, entryRows⟩ := ready.rows
  have table := entryRows.agree frame.env (.inr frame.cache)
  have afterRows : EnvRows after.env rows := by rw [envAt]; exact table
  have step : ImportTermsOK after.t ∧ ArenaExtends mid.t.scope.nodes after.t.scope.nodes ∧
      ArenaExtends mid.t.u.levels after.t.u.levels ∧ ArenaExtends mid.t.scope.meta after.t.scope.meta := by
    cases pending with
    | Ok value =>
      cases value
      rw [okFrame] at mapped
      rw [← (Prod.mk.inj (Result.ok_injective mapped)).2]
      exact ⟨⟨middle.store, middle.levels, middle.inst⟩, .refl _, .refl _, .refl _⟩
    | Err error =>
      rw [errFrame] at mapped
      obtain ⟨⟨_, terms⟩, imported, mapped⟩ := bind_eq_ok mapped
      obtain ⟨importedTerms, nodes, levels, _, metas⟩ :=
        import_diag_terms_ok arc ⟨middle.store, middle.levels, middle.inst⟩ imported
      rw [← (Prod.mk.inj (Result.ok_injective mapped)).2]
      exact ⟨importedTerms, nodes, levels, metas⟩
  obtain ⟨terms, nodes, levels, metas⟩ := step
  have keepsNodes : ArenaExtends before.t.scope.nodes mid.t.scope.nodes := fun k _ read => (frame.nodes k).trans read
  have keepsLevels : ArenaExtends before.t.u.levels mid.t.u.levels := fun k _ read => (frame.levelCells k).trans read
  exact ⟨⟨⟨rows, afterRows⟩, envAt.symm ▸ middle.names, middle.artifacts.rows_frame table afterRows (congrArg moduleViewFields viewAt),
    terms.store, terms.levels, terms.inst⟩, viewAt.trans frame.views,
    fun key row => (env_get_rows afterRows key row).trans (env_get_rows entryRows key row).symm,
    keepsNodes.trans nodes, keepsLevels.trans levels, (arenaExtends_of_cells frame.metaCells).trans metas⟩

private abbrev WriterBatchFrame (before input : parse.Input) : Prop := WriterEntryReady input ∧ input.views = before.views ∧
    (∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) ↔
      env.Environment.get before.env key = Result.ok (.Ok row)) ∧
    ArenaExtends before.t.scope.nodes input.t.scope.nodes ∧ ArenaExtends before.t.u.levels input.t.u.levels
private theorem writer_batch_methods {before : parse.Input}
    (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t'))) :
    let P := WriterBatchFrame before
    (∀ {a b verdict}, P a → parse.Input.finish a = Result.ok (verdict, b) → P b) ∧
    (∀ {a b budget verdict}, P a → parse.Input.submit a budget = Result.ok (verdict, b) → P b) ∧
    (∀ {a}, P a → ∀ value, P { a with transaction_failed := value }) := by
  let P := WriterBatchFrame before
  have poison {input : parse.Input} (entry : P input) (value : Bool) :
      P { input with transaction_failed := value } := by
    obtain ⟨⟨rows, names, ⟨registry, quotients, definitions, groups⟩, store, levels, inst⟩,
      views, retained, growNodes, growLevels⟩ := entry
    exact ⟨⟨rows, names, ⟨registry, quotients, definitions, groups⟩, store, levels, inst⟩,
      views, retained, growNodes, growLevels⟩
  have finish {a b : parse.Input} {ret} (entry : P a) (ran : parse.Input.finish a = Result.ok (ret, b)) : P b := by
    obtain ⟨entryReady, views, retained, growNodes, growLevels⟩ := entry
    obtain ⟨ready, viewAt, kept, nodes, levels, _⟩ := entryReady.finish arc okFrame errFrame ran
    exact ⟨ready, viewAt.trans views, fun key row => (kept key row).trans (retained key row),
      growNodes.trans nodes, growLevels.trans levels⟩
  have jobs {a b : parse.Input} {budget ret} (entry : P a)
      (ran : parse.Input.submit_jobs a budget = Result.ok (ret, b)) : P b := by
    obtain ⟨entryReady, views, retained, growNodes, growLevels⟩ := entry
    obtain ⟨frame, _⟩ := submit_jobs_frame arc entryReady.store entryReady.levels entryReady.inst
      entryReady.names.tables.flush ran
    obtain ⟨rows, table⟩ := entryReady.rows
    have kept := table.agree frame.env (.inr frame.cache)
    exact ⟨entryReady.settle frame, frame.views.trans views,
      fun key row => (env_get_rows kept key row).trans ((env_get_rows table key row).symm.trans (retained key row)),
      growNodes.trans (fun k _ read => (frame.nodes k).trans read),
      growLevels.trans (fun k _ read => (frame.levelCells k).trans read)⟩
  exact ⟨finish, input_submit_preserves P finish jobs poison, poison⟩

/-- Submitting jobs retains the declaration rows and the module view, and
extends the term cells even if settlement reports a diagnostic. -/
theorem WriterEntryReady.submit {before after : parse.Input} {budget : Usize}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ready : WriterEntryReady before) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.Input.submit before budget = Result.ok (verdict, after)) :
    WriterEntryReady after ∧ after.views = before.views ∧
      (∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) ↔
        env.Environment.get before.env key = Result.ok (.Ok row)) ∧
      ArenaExtends before.t.scope.nodes after.t.scope.nodes ∧
      ArenaExtends before.t.u.levels after.t.u.levels := by
  obtain ⟨_, submit, _⟩ := writer_batch_methods (before := before) arc okFrame errFrame
  exact submit ⟨ready, rfl, fun _ _ => Iff.rfl, .refl _, .refl _⟩ call

/-- The actual flush preserves the writer's physical invariants on successful
and failed verdicts, including when a module view is active. -/
theorem WriterEntryReady.flush {before after : parse.Input}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ready : WriterEntryReady before) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.Input.flush before = Result.ok (verdict, after)) :
    WriterEntryReady after ∧ after.views = before.views ∧
      (∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) ↔
        env.Environment.get before.env key = Result.ok (.Ok row)) ∧
      ArenaExtends before.t.scope.nodes after.t.scope.nodes ∧
      ArenaExtends before.t.u.levels after.t.u.levels := by
  obtain ⟨finish, submit, poison⟩ := writer_batch_methods (before := before) arc okFrame errFrame
  exact input_flush_preserves (WriterBatchFrame before) finish submit poison
    ⟨ready, rfl, fun _ _ => Iff.rfl, .refl _, .refl _⟩ call

theorem writer_at_return_of_ready {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (reachable : ∀ before, w.before = some before → WriterEntryReady before) : Nonempty (WriterAt I w) := by
  apply writer_fields_at_return run w arc mapErr mapErrOk
  intro before _ _ _ _ pre _ _ _ _ _ call
  obtain ⟨⟨rows, table⟩, names, artifacts, store, levels, inst⟩ := reachable before pre
  exact call.decoderInputs_of_ready arc mapErr mapErrOk table names artifacts store levels inst

/-- A successful acquisition retains the rows installed by its actual payload
and the registry tables at its returned receiver. -/
theorem receiver_rows_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : ∀ before, a.before = some before → EnvRows before.env prior)
    (unmasked : ∀ before, a.before = some before → before.views.partial_definitions.val = []) :
    ∃ before after module fits tag,
      a.before = some before ∧ a.after = some after ∧ a.value.arg.AtABI module ∧
      a.value.tag = provenanceAtReturn tag ∧
      ∃ (call : ReaderBinds I.dictionary I.hasher before after module (abiBytes a.value.bytes fits)
          (abiDigest a.value.expected) tag) (declarations : List (List env.Decl))
        (records : SectionRecords) (layout : List DirectoryBlockRead),
        decodeSection a.value.bytes = some records ∧ records.manifest.tag = a.value.tag ∧
        records.directory = layout.map DirectoryBlockRead.record ∧
        DirectoryMembersAligned layout ∧
        DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows layout ∧
        (layout.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
        (∀ b ∈ layout, ∀ member ∈ b.placed,
          DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
        (∀ sectionId address ordinal member,
          localDirectoryMember sectionId layout address = some (ordinal, member) →
          call.addresses.val[address.index]? = some (member.digest, member.member)) ∧
        PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows call.replay.directory
          0#usize 0#usize call.replay.afterTerms call.replay.termsTail declarations call.replayed call.replay.finalTail ∧
        List.Forall₂ (PayloadFieldsRead call.rows call.replay.imported.deref)
          records.payload declarations.flatten ∧
        declarations.flatten.map (·.name) = call.rows.declarations.val ∧
        EnvRows after.env (installedByKey declarations.flatten prior) ∧
        InstalledTablesAt after module.index call.rows call.addresses := by
  obtain ⟨before, after, module, fits, tag, atPre, atPost, argAt, tagAt, ⟨call⟩⟩ :=
    reader_binds_at_return run a
  obtain ⟨declarations, trace, names, installed, packed⟩ :=
    call.committed_rows arc mapErr mapErrOk (table before atPre) (unmasked before atPre)
  obtain ⟨records, decoded, provenance, _, _, _, _, _, _, _, layout, directory, aligned, columns, distinct, fields, _⟩ :=
    call.decoded_section
  have payloadFields := call.payload_fields_of_trace decoded trace names
  refine ⟨before, after, module, fits, tag, atPre, atPost, argAt, tagAt, call, declarations,
    records, layout, by simpa only [abiBytes_roundtrip] using decoded, provenance.trans tagAt.symm,
    directory, aligned, columns, distinct, fields, ?_, trace, payloadFields, names, installed, packed⟩
  intro sectionId address ordinal member found
  rw [call.replay.memberAddresses]
  exact (columns.localMember found).2.2.2.2.2

end Layered.Check.ModuleCodec
