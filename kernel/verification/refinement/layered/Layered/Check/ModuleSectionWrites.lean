import Layered.Check.ModulePayloadWrites
import Layered.Check.ModuleManifestWrites

/-! # Independent decoding of the complete emitted section -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement.ModuleWire Leap.Refinement.Levels

namespace Layered.Check.ModuleCodec

private theorem MemberWrites.table_growth {input earlier index encoder directory payload members final outDir outPayload}
    (writes : MemberWrites input earlier index encoder directory payload members final outDir outPayload)
    (canonical : CanonicalQuotPayloads input) : SectionGrowth encoder final := by
  induction writes with
  | nil => exact .refl _
  | @cons earlier index encoder directory payload nextEncoder nextDirectory nextPayload final outDir outPayload
      member members row display named reference displayEnd parent parentEnd prior nextEarlier
      fetched _ _ namedAt _ _ _ _ payloadAt _ _ ih =>
    obtain ⟨_, _, _, growth, _, _⟩ :=
      write_declaration_payload_decoded (fun k s => canonical member row k s fetched) payloadAt
    exact (SectionGrowth.name namedAt).trans (growth.trans ih)

theorem BlockWrites.table_growth {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {arg : parse.artifact.Module} {hasher : H}
    {before after : Encoder} {directory payload outDir outPayload : Writer}
    {known : AddressMap} {addresses outputAddresses : alloc.vec.Vec BlockAddress}
    {blocks : List (alloc.vec.Vec U32)}
    (writes : BlockWrites inst input arg hasher before directory payload known addresses
      blocks after outDir outPayload outputAddresses)
    (canonical : CanonicalQuotPayloads input) : SectionGrowth before after := by
  induction writes with
  | nil => exact .refl _
  | cons _ wrote _ _ ih =>
    obtain ⟨_, _, _, members⟩ := write_block_members wrote
    exact (members.table_growth canonical).trans ih

private theorem writer_empty {writer : Writer}
    (call : parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok writer) :
    writerBytes writer = [] := by
  unfold parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default at call
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at call
  rw [← Result.ok_injective call]
  rfl

private theorem encoder_initial_tables {input : parse.Input} {refs : ReferenceMap}
    {module : U32} {encoder : Encoder}
    (call : parse.artifact.arena.Encoder.new input refs module = Result.ok encoder) :
    encoder.input = input ∧ encoder.module = module ∧ encoder.addresses = none ∧
      encoder.rows.names.val = [] ∧ writerBytes encoder.names = [] ∧
      encoder.rows.levels.val = [] ∧ encoder.rows.level_parameters.val = [] ∧
      writerBytes encoder.levels = [] ∧
      encoder.rows.terms.val = [] ∧ writerBytes encoder.terms = [] ∧ encoder.imported.val = [] ∧ LevelMemoSound encoder := by
  unfold parse.artifact.arena.Encoder.new at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨rows, init, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨allocated, memo, call⟩ := bind_eq_ok call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, namesEmpty, call⟩ := bind_eq_ok call
  obtain ⟨_, levelsEmpty, call⟩ := bind_eq_ok call
  obtain ⟨_, termsEmpty, call⟩ := bind_eq_ok call
  unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at init
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at init
  cases Result.ok_injective init
  cases Result.ok_injective call
  refine ⟨rfl, rfl, rfl, rfl, writer_empty namesEmpty, rfl, rfl, writer_empty levelsEmpty, rfl, writer_empty termsEmpty, rfl, rfl, ?_⟩
  intro key slot found
  obtain ⟨_, emptyMemo, noEntries, _⟩ :=
    Leap.Refinement.Models.hashMap_default_spec (K := U32) (V := U32)
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (by rfl)
  change Layered.Check.fmLook allocated.contents key = some slot at found
  rw [Result.ok_injective (memo.symm.trans emptyMemo), noEntries] at found
  simp [Layered.Check.fmLook, KernelModel.FiniteMap.empty] at found

/-- The levels published by the section encoder refer to the closed input,
with the flags written from the same level trees. -/
theorem SectionAssembly.universe_store {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {module : parse.artifact.Module} {toolchain : Array U8 32#usize}
    {tag : parse.artifact.manifest.Provenance} {imports : parse.artifact.ResolvedImports} {hasher : H}
    {blocks : Slice (alloc.vec.Vec U32)} {built : parse.artifact.Section}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec BlockAddress}
    (assembly : SectionAssembly inst input module toolchain tag imports hasher blocks built rows addresses)
    (text : ∀ encoder : Encoder, encoder.input = input → EncoderTextsDecode encoder)
    (canonical : CanonicalQuotPayloads input) (wf : LevelArenaWF input.t.u.levels) :
    LocalUniversesOK input.t.u.levels rows := by
  obtain ⟨_, initial, encoder, _, _, _, _, _, _, started, _, _, writes, _, buffers⟩ := assembly
  obtain ⟨atInput, _, mode, _, _, noLevels, noFlags, _, _, _, _, memo⟩ := encoder_initial_tables started
  have empty : LocalUniversesOK initial.input.t.u.levels initial.rows := by
    simp [LocalUniversesOK, noLevels, noFlags]
  have growth := writes.table_growth canonical mode (text initial atInput)
  obtain ⟨_, valid⟩ := growth.universe_store (atInput.symm ▸ wf) memo empty
  obtain ⟨_, _, _, _, result, _⟩ := buffers
  simpa only [LocalUniversesOK, growth.1, atInput, congrArg (·.levels) result,
    congrArg (·.level_parameters) result] using valid

private def countedBytes (word : U32) (buffer : Writer) : WireBytes :=
  (core.num.U32.to_le_bytes word).val.map (fun b => UInt8.ofNat b.val) ++ writerBytes buffer

private theorem counted_rows {α : Type} {field : Leap.EndStatement.ModuleWire.Field α}
    {word : U32} {after : Writer} {size : Nat} {bytes : WireBytes} {records : List α}
    (out : writerBytes after = bytes) (count : word.val = size) (width : size ≤ bytes.length)
    (parsed : ∀ tail, reads (readMany size field) (bytes ++ tail) records tail) :
    ∀ tail, reads (readVec 1 field) (countedBytes word after ++ tail) records tail := by
  intro tail
  have countAt := canonical_word_reads word (bytes ++ tail)
  have readAt := parsed tail
  have fits : size ≤ bytes.length + tail.length := by omega
  simp only [reads] at countAt readAt
  simp [reads, countedBytes, out, readVec, readCount, Bind.bind, StateT.bind, countAt,
    readAt, fits, count, guard, List.append_assoc]

private theorem TableOutput.counted {α β : Type} {field : Leap.EndStatement.ModuleWire.Field α}
    {related : β → α → Prop} {sources : List β} {word : U32} {before after : Writer}
    (empty : writerBytes before = []) (count : word.val = sources.length)
    (outputs : TableOutput field related sources before after) :
    ∃ records : List α,
      List.Forall₂ related sources records ∧
      ∀ tail, reads (readVec 1 field) (countedBytes word after ++ tail) records tail := by
  obtain ⟨bytes, records, out, width, matched, parsed⟩ := outputs
  rw [empty, List.nil_append] at out
  exact ⟨records, matched, counted_rows out count width parsed⟩

private theorem zip_projections {α β : Type} (pairs : List (α × β)) :
    (pairs.map Prod.fst).zip (pairs.map Prod.snd) = pairs := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    cases pair
    simp [ih]

private theorem BlockWrites.counted_directory {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {arg : parse.artifact.Module} {hasher : H}
    {before after : Encoder} {header start payload outDir outPayload : Writer}
    {known : AddressMap} {outputAddresses : alloc.vec.Vec BlockAddress}
    {blocks : Slice (alloc.vec.Vec U32)} {tag : Provenance}
    (writes : BlockWrites inst input arg hasher before start payload known (alloc.vec.Vec.new BlockAddress)
      blocks.val after outDir outPayload outputAddresses)
    (count : header.count (Slice.len blocks) = Result.ok (.Ok (), start))
    (guards : ∀ members ∈ blocks.val, ∀ digest e e' d p d' p',
      parse.artifact.decls.write_block input (alloc.vec.Vec.deref members) digest e d p =
        Result.ok (.Ok (), e', d', p') → DirectoryGuards tag members.deref d d') :
    ∃ fields : List DirBlock,
      (fields.map (fun b => b.members.length)).sum = (blocks.val.flatMap (fun b => b.val)).length ∧
      DirectoryAddresses fields outputAddresses.val ∧
      FieldOutput header outDir (readVec 37 (readDirBlock tag)) fields ∧
      List.Forall₂ (fun members => DirectoryBlockWritten input members.val) blocks.val fields := by
  obtain ⟨bytes, fields, out, order, size, readback, ⟨added, addressesAt, placed⟩, matched⟩ :=
    writes.directory_decoded guards
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at addressesAt
  refine ⟨fields, ?_, addressesAt.symm ▸ placed, ?_, matched⟩
  · rw [order, List.length_flatMap]
  · exact counted_output (field := fun n => readMany n (readDirBlock tag)) (emitted := bytes) (by decide)
      count (by simpa only [Slice.len_val, Slice.length, Nat.mul_comm] using size) out
      (by simpa only [Slice.len_val, Slice.length] using readback)

/-- The emitted syntax rows match the actual source handles in byte order. -/
def SyntaxSourcesAt (input : parse.Input) (rows : parse.artifact.arena.Rows)
    (records : SectionRecords) : Prop :=
  List.Forall₂ (NameSourceAt input) rows.names.val records.names ∧
  List.Forall₂ (LevelSourceAt input) (rows.levels.val.zip rows.level_parameters.val) records.levels ∧
  List.Forall₂ (TermSourceAt input) rows.terms.val records.terms

/-- The dependency rows preserve the actual direct and first-use sparse
registry entries supplied to the manifest writer. -/
def ManifestDependenciesWritten (input : parse.Input) (module : parse.artifact.Module) (toolchain : Array U8 32#usize)
    (tag : parse.artifact.manifest.Provenance) (imports : parse.artifact.ResolvedImports)
    (manifest : Manifest) : Prop :=
  manifest.toolchain.toArray = (toolchain.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
  List.Forall₂ DirectRefAt imports.modules.deref.val manifest.direct ∧
  ∃ (start finish : Writer) (sparse : Slice (alloc.sync.Arc parse.artifact.Installed)),
    parse.artifact.manifest.write start module.name toolchain tag imports.modules.deref sparse =
      Result.ok (.Ok (), finish) ∧ List.Forall₂ DirectRefAt sparse.val manifest.sparse ∧
    ∀ entry ∈ sparse.val, ∃ dep,
      parse.views.Input.artifact_imports input module.index dep = Result.ok true ∧
      moduleMapGet input.views.artifacts dep = Result.ok (some entry)

/-- Read the complete byte product from the actual writer assembly. The text
and group premises describe the source input and members at the observed writes. -/
theorem SectionAssembly.decoded {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {module : parse.artifact.Module} {toolchain : Array U8 32#usize}
    {tag : parse.artifact.manifest.Provenance} {imports : parse.artifact.ResolvedImports} {hasher : H}
    {blocks : Slice (alloc.vec.Vec U32)} {built : parse.artifact.Section}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec BlockAddress} {moduleText : String}
    (assembly : SectionAssembly inst input module toolchain tag imports hasher blocks built rows addresses)
    (text : ∀ encoder : Encoder, encoder.input = input → EncoderTextsDecode encoder)
    (moduleName : Leap.EndStatement.strToUTF8? module.name = some moduleText)
    (directText : ∀ entry ∈ imports.modules.deref.val, ∃ nameText,
      Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).name) = some nameText)
    (sparseText : RegistryNamesDecode input)
    (canonical : CanonicalQuotPayloads input)
    (guards : ∀ members ∈ blocks.val, ∀ digest e e' d p d' p',
      parse.artifact.decls.write_block input (alloc.vec.Vec.deref members) digest e d p =
        Result.ok (.Ok (), e', d', p') → DirectoryGuards (provenanceView tag) members.deref d d') :
    ∃ records : SectionRecords, decodeSection (built.bytes.val.map (fun b => UInt8.ofNat b.val)) = some records ∧
      records.manifest.name = moduleText ∧ records.manifest.tag = provenanceView tag ∧
      SyntaxSourcesAt input rows records ∧
      ManifestDependenciesWritten input module toolchain tag imports records.manifest ∧
      DirectoryAddresses records.directory addresses.val ∧
      List.Forall₂ (PayloadSourceAt input) (blocks.val.flatMap (·.val)) records.payload ∧
      List.Forall₂ (fun members => DirectoryBlockWritten input members.val) blocks.val records.directory := by
  obtain ⟨_, initial, encoder, header, directoryStart, directory, payload, _, _, started, empty,
    counted, writes, _, buffers⟩ := assembly
  have headerEmpty := writer_empty empty
  obtain ⟨inputAt, modAt, mode, emptyNames, nameBuffer, emptyLevels, emptyFlags, levelBuffer, emptyTerms, termBuffer, emptyImports, _⟩ :=
    encoder_initial_tables started
  obtain ⟨_, _, ⟨nameKeys, nameOrder, nameOutput⟩, ⟨_, levelPairs, levelOrder, flagOrder, levelOutput⟩,
    ⟨termKeys, terms, termBytes, termOrder, termAt, termWidth, termSources, termOutput⟩, sparseEntries⟩ :=
    writes.table_growth canonical mode (text initial inputAt)
  obtain ⟨fields, fieldCount, directoryAddresses, directoryOutput, directoryFields⟩ := writes.counted_directory counted guards
  obtain ⟨pairs, payloadBytes, _, payloadAt, payloadSources, readPayloads⟩ := writes.payload_decoded canonical

  obtain ⟨writtenManifest, nameWord, levelWord, termWord, manifestAt, namesAt, levelsAt, termsAt, bytesAt, _⟩ :=
    buffers.buffers
  obtain ⟨_, _, _, _, rowEq, _⟩ := buffers
  have nameRows := congrArg (·.names) rowEq
  have levelRows := congrArg (·.levels) rowEq
  have flagRows := congrArg (·.level_parameters) rowEq
  have termRows := congrArg (·.terms) rowEq
  simp only [nameRows, levelRows, termRows, nameOrder, levelOrder, termOrder, emptyNames, emptyLevels,
    emptyTerms, List.nil_append, List.length_map] at namesAt levelsAt termsAt
  obtain ⟨names, nameSources, readNames⟩ := nameOutput.counted nameBuffer namesAt
  obtain ⟨levels, levelSources, readLevels⟩ := levelOutput.counted levelBuffer levelsAt
  rw [termBuffer, List.nil_append] at termAt
  have readTerms := counted_rows termAt termsAt termWidth termOutput
  have namesMatch : List.Forall₂ (NameSourceAt input) rows.names.val names := by
    simpa only [inputAt, nameRows, nameOrder, emptyNames, List.nil_append] using nameSources
  have levelsMatch : List.Forall₂ (LevelSourceAt input)
      (rows.levels.val.zip rows.level_parameters.val) levels := by
    simpa only [inputAt, levelRows, flagRows, levelOrder, flagOrder, emptyLevels, emptyFlags,
      List.nil_append, zip_projections] using levelSources
  have termsMatch : List.Forall₂ (TermSourceAt input) rows.terms.val terms := by
    simpa only [inputAt, termRows, termOrder, emptyTerms, List.nil_append] using termSources
  have sparseInClosure : ∀ entry ∈ encoder.imported.deref.val, ∃ dep,
      parse.views.Input.artifact_imports input module.index dep = Result.ok true ∧
      moduleMapGet input.views.artifacts dep = Result.ok (some entry) := by
    intro entry sparse
    obtain initialEntry | ⟨index, hImp, fromRegistry⟩ := sparseEntries.2 entry
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using sparse)
    · rw [emptyImports] at initialEntry
      cases initialEntry
    · exact ⟨index, by simpa only [inputAt, modAt] using hImp, by simpa only [inputAt] using fromRegistry⟩
  have importText : ∀ entry ∈ imports.modules.deref.val ++ encoder.imported.deref.val, ∃ nameText,
      Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).name) = some nameText := by
    intro entry found
    rcases List.mem_append.mp found with direct | sparse
    · exact directText entry direct
    · obtain ⟨index, _, fromRegistry⟩ := sparseInClosure entry sparse
      exact sparseText index entry fromRegistry
  obtain ⟨_, manifest, sparse, nameAt, tagAt, toolchainAt, directAt, sparseAt, ⟨manifestBytes, manifestOffset, manifestRead⟩,
    ⟨sparseBytes, sparseOffset, sparseRead⟩⟩ :=
    write_manifest_decoded moduleName importText manifestAt
  obtain ⟨directoryBytes, directoryAt, directoryRead⟩ := directoryOutput
  rw [headerEmpty, List.nil_append] at manifestOffset directoryAt payloadAt
  rw [manifestOffset] at sparseOffset
  let termTail := payloadBytes
  let directoryTail := countedBytes termWord encoder.terms ++ termTail
  let levelTail := directoryBytes ++ directoryTail
  let nameTail := countedBytes levelWord encoder.levels ++ levelTail
  let sparseTail := countedBytes nameWord encoder.names ++ nameTail
  let manifestTail := sparseBytes ++ sparseTail
  have complete : built.bytes.val.map (fun b => UInt8.ofNat b.val) = manifestBytes ++ manifestTail := by
    simp only [bytesAt, List.map_append]
    change writerBytes writtenManifest ++
      ((core.num.U32.to_le_bytes nameWord).val.map (fun b => UInt8.ofNat b.val)) ++
      writerBytes encoder.names ++
      ((core.num.U32.to_le_bytes levelWord).val.map (fun b => UInt8.ofNat b.val)) ++
      writerBytes encoder.levels ++ writerBytes directory ++
      ((core.num.U32.to_le_bytes termWord).val.map (fun b => UInt8.ofNat b.val)) ++
      writerBytes encoder.terms ++ writerBytes payload = _
    simp only [manifestTail, sparseTail, nameTail, levelTail, directoryTail, termTail, countedBytes,
      sparseOffset, directoryAt, payloadAt, List.append_assoc]
  have first := manifestRead manifestTail
  have references := sparseRead sparseTail
  have nameRecords := readNames nameTail
  have levelRecords := readLevels levelTail
  have directoryRecords := directoryRead directoryTail
  have termRecords := readTerms termTail
  have payloadRecords := readPayloads ([] : List _)
  simp only [reads, List.append_nil, ← fieldCount] at payloadRecords
  simp only [reads] at first references nameRecords levelRecords directoryRecords termRecords
  refine ⟨⟨{ manifest with sparse }, names, levels, fields, terms, pairs.map Prod.fst⟩, ?_, nameAt, tagAt,
    ⟨namesMatch, levelsMatch, termsMatch⟩, ⟨toolchainAt, directAt, _, _, _, manifestAt, sparseAt, sparseInClosure⟩,
    directoryAddresses, payloadSources, directoryFields⟩
  change readVec 36 readDependency manifestTail = _ at references
  change readVec 1 readName sparseTail = _ at nameRecords
  change readVec 1 readLevel nameTail = _ at levelRecords
  change readVec 37 (readDirBlock (provenanceView tag)) levelTail = _ at directoryRecords
  change readVec 1 readTerm directoryTail = _ at termRecords
  change readMany _ readPayload termTail = _ at payloadRecords
  simp only [decodeSection, complete, first, Bind.bind, Option.bind_some, references, nameRecords,
    levelRecords, tagAt, directoryRecords, termRecords, payloadRecords, guard, List.isEmpty_nil,
    ↓reduceIte, Pure.pure]

end Layered.Check.ModuleCodec
