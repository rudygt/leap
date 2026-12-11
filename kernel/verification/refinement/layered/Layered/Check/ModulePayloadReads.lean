import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModuleTermReads
import Layered.Check.ModulePacked
import Layered.Check.ModulePublicationCursor

/-! # Declaration payload reads in section order -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_add_val usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

/-- Declaration reads follow the reserving directory's flattened indices. The
whole block is decoded against the input at its predecessor. -/
inductive DeclarationReads
    (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (group : parse.artifact.decls.Group) (start : Usize) :
    Usize → parse.artifact.wire.Reader → List env.Decl → parse.artifact.wire.Reader → Prop
  | nil {index reader} : DeclarationReads block input group start index reader ([] : List _) reader
  | cons {index reader middle tail row rows}
      (read : block.declaration input reader group (start.wrapping_add index) = Result.ok (.Ok row, middle))
      (rest : DeclarationReads block input group start (index.wrapping_add 1#usize) middle rows tail) :
    DeclarationReads block input group start index reader (row :: rows) tail

-- Use the same extracted function at the decode boundary to retain all of its
-- group-specific checks, including successful mutual reconsideration.
private theorem block_payload_loop {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {size start : Usize} {out : parse.Input}
    {tail : parse.artifact.wire.Reader} :
    ∀ index reader declarations,
      index.val ≤ size.val →
      parse.artifact.decls.BlockReader.read_block_loop0 block block.block input reader group size start
        declarations index = Result.ok (.Ok (), out, tail) →
      ∃ (decoded : List env.Decl) (after : parse.artifact.wire.Reader) (complete : alloc.vec.Vec env.Decl),
        decoded.length = size.val - index.val ∧
        DeclarationReads block input group start index reader decoded after ∧
        complete.val = declarations.val ++ decoded ∧
        parse.artifact.decls.BlockReader.read_block_loop0 block block.block input after group size start
          complete size = Result.ok (.Ok (), out, tail) := by
  intro index reader declarations within
  generalize measured : size.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index reader declarations with
  | h remaining ih =>
    intro call
    by_cases more : index.val < size.val
    · have hstep := call
      rw [parse.artifact.decls.BlockReader.read_block_loop0.eq_def] at hstep
      have test : index < size := more
      simp only [test, ↓reduceIte, lift, bind_ok] at hstep
      obtain ⟨⟨status, middle⟩, read, hstep⟩ := bind_eq_ok hstep
      cases status with
      | Err _ => cases Result.ok_injective hstep
      | Ok row =>
        obtain ⟨extended, pushed, hstep⟩ := bind_eq_ok hstep
        let next := index.wrapping_add 1#usize
        have advance : next.val = index.val + 1 := usize_wrapping_succ_val index more (by scalar_tac)
        have smaller : size.val - next.val < remaining := by omega
        obtain ⟨decoded, after, complete, len, readRest, membersAt, finalized⟩ :=
          ih _ smaller next middle extended (by omega) rfl hstep
        refine ⟨row :: decoded, after, complete, by simp only [List.length_cons]; omega,
          .cons read readRest, ?_, finalized⟩
        rw [membersAt, vec_push_val pushed, List.append_assoc, List.singleton_append]
    · have atEnd : index = size := UScalar.eq_of_val_eq (by omega)
      subst index
      exact ⟨[], reader, declarations, (Nat.sub_self _).symm.trans measured, .nil, by simp, call⟩

/-- Successful replay reads a complete block before publishing any member from
that block. The following phase receives the ordered list returned by those reads. -/
theorem read_block_payloads {block : parse.artifact.decls.BlockReader}
    {input output : parse.Input} {group : parse.artifact.decls.Group} {size start : Usize}
    {reader tail : parse.artifact.wire.Reader}
    (call : block.read_block input reader group size start = Result.ok (.Ok (), output, tail)) :
    ∃ (decoded : List env.Decl) (after : parse.artifact.wire.Reader) (complete : alloc.vec.Vec env.Decl),
      decoded.length = size.val ∧ DeclarationReads block input group start 0#usize reader decoded after ∧
      complete.val = decoded ∧
      parse.artifact.decls.BlockReader.read_block_loop0 block block.block input after group size start
        complete size = Result.ok (.Ok (), output, tail) := by
  obtain ⟨decoded, after, complete, len, trace, members, finished⟩ :=
    block_payload_loop 0#usize reader (alloc.vec.Vec.new env.Decl) (by scalar_tac) call
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, alloc.vec.Vec.new,
    alloc.vec.Vec.from_val, List.nil_append] at len members
  exact ⟨decoded, after, complete, len, trace, members, finished⟩

/-- Per-block declaration traces at the exact input and output of each
successful publication in the receiver. -/
inductive PayloadBlocksRead (imports : Slice parse.artifact.InstalledRows)
    (needs : Slice parse.artifact.arena.Needs) (rows : parse.artifact.arena.Rows)
    (directory : parse.artifact.decls.Directory) :
    Usize → Usize → parse.Input → parse.artifact.wire.Reader → List (List env.Decl) →
    parse.Input → parse.artifact.wire.Reader → Prop
  | nil {index block input reader} :
    PayloadBlocksRead imports needs rows directory index block input reader ([] : List _) input reader
  | cons {index block input reader group size ordinal decoded after complete
      next middle rest out tail}
      (groupAt : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice parse.artifact.decls.Group) directory.groups block = Result.ok group)
      (sizeAt : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice Usize) directory.sizes block = Result.ok size)
      (numbered : parse.artifact.wire.index32 (block.wrapping_add 1#usize) = Result.ok (.Ok ordinal))
      (memberCount : decoded.length = size.val)
      (read : DeclarationReads ⟨imports, rows, needs, directory, ordinal⟩
        input group index 0#usize reader decoded after)
      (decodedAt : complete.val = decoded)
      (publication : parse.artifact.decls.BlockReader.read_block_loop0
        ⟨imports, rows, needs, directory, ordinal⟩ ordinal input after group size index complete size =
        Result.ok (.Ok (), next, middle))
      (call : parse.artifact.decls.BlockReader.read_block ⟨imports, rows, needs, directory, ordinal⟩
        input reader group size index = Result.ok (.Ok (), next, middle))
      (following : PayloadBlocksRead imports needs rows directory (index.wrapping_add size)
        (block.wrapping_add 1#usize) next middle rest out tail) :
    PayloadBlocksRead imports needs rows directory index block input reader (decoded :: rest) out tail

private theorem read_payload_blocks_loop
    (imports : Slice parse.artifact.InstalledRows) (needs : Slice parse.artifact.arena.Needs)
    (rows : parse.artifact.arena.Rows) (directory : parse.artifact.decls.Directory)
    (out : parse.Input) (tail : parse.artifact.wire.Reader) :
    ∀ index block input reader,
      parse.artifact.decls.read_blocks_loop imports needs input reader rows directory index block =
        Result.ok (.Ok (), out, tail) →
      ∃ declarations, declarations.length = directory.groups.val.length - block.val ∧
        PayloadBlocksRead imports needs rows directory index block input reader declarations out tail := by
  intro index block input reader
  generalize measured : directory.groups.val.length - block.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index block input reader with
  | h remaining ih =>
    intro call
    rw [parse.artifact.decls.read_blocks_loop] at call
    split at call
    · rename_i more
      simp only [lift, bind_ok] at call
      obtain ⟨group, groupAt, call⟩ := bind_eq_ok call
      obtain ⟨size, sizeAt, call⟩ := bind_eq_ok call
      obtain ⟨number, numbered, call⟩ := bind_eq_ok call
      cases number with
      | Err _ => cases Result.ok_injective call
      | Ok ordinal =>
        obtain ⟨⟨status, next, middle⟩, published, call⟩ := bind_eq_ok call
        cases status with
        | Err _ => cases Result.ok_injective call
        | Ok _ =>
          let nextBlock := block.wrapping_add 1#usize
          have advance : nextBlock.val = block.val + 1 := usize_wrapping_succ_val block more (by scalar_tac)
          have within : block.val < directory.groups.val.length := by simpa using more
          have shorter : directory.groups.val.length - nextBlock.val < remaining := by omega
          obtain ⟨rest, len, follows⟩ := ih _ shorter _ nextBlock next middle rfl call
          obtain ⟨decoded, after, complete, count, read, recorded, publication⟩ := read_block_payloads published
          exact ⟨decoded :: rest, by simp only [List.length_cons, len]; omega,
            .cons groupAt sizeAt numbered count read recorded publication published follows⟩
    · rename_i done
      cases Result.ok_injective call
      have past : directory.groups.val.length ≤ block.val := by simpa using Nat.le_of_not_gt done
      exact ⟨[], (Nat.sub_eq_zero_of_le past).symm.trans measured, .nil⟩

/-- An accepted section supplies the ordered payload reads and the exact
publication call for every directory block. -/
theorem read_blocks_payloads {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {rows : parse.artifact.arena.Rows} {directory : parse.artifact.decls.Directory}
    {input output : parse.Input} {reader tail : parse.artifact.wire.Reader}
    (call : parse.artifact.decls.read_blocks input reader imports rows directory needs =
      Result.ok (.Ok (), output, tail)) :
    ∃ declarations, declarations.length = directory.groups.val.length ∧
      PayloadBlocksRead imports needs rows directory 0#usize 0#usize input reader declarations output tail := by
  obtain ⟨declarations, len, trace⟩ :=
    read_payload_blocks_loop imports needs rows directory output tail 0#usize 0#usize input reader call
  exact ⟨declarations, by simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] using len, trace⟩

/-- The declaration payload loop starts exactly where the successful term
table read leaves the input cursor. -/
theorem ReaderBinds.payload_calls {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ declarations, declarations.length = call.replay.directory.groups.val.length ∧
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows
        call.replay.directory 0#usize 0#usize call.replay.afterTerms call.replay.termsTail
        declarations call.replayed call.replay.finalTail :=
  read_blocks_payloads call.replay.readBlocks

theorem vector_index_at {α : Type} {entries : alloc.vec.Vec α} {i : Usize} {value : α}
    (call : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) entries i = Result.ok value) :
    entries.val[i.val]? = some value := by
  simp only [alloc.vec.Vec.index, Slice.index_usize, Slice.getElem?_Usize_eq] at call
  cases found : entries.slice.val[i.val]? with
  | none => simp [found] at call
  | some entry => simpa [alloc.vec.Vec.val, found] using call

theorem DeclarationReads.key_at {block input group start index reader decoded tail}
    (trace : DeclarationReads block input group start index reader decoded tail)
    {i : Nat} {row : env.Decl} (atRow : decoded[i]? = some row)
    (bound : start.val + index.val + i < Usize.max) :
    block.rows.declarations.val[start.val + index.val + i]? = some row.name := by
  induction trace generalizing i with
  | nil => simp at atRow
  | @cons index reader middle tail actual rest atCurrent _ ih =>
    cases i with
    | zero =>
      have same : actual = row := by simpa using atRow
      subst actual
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, indexed, _⟩ :=
        declaration_payload_header atCurrent
      have readKey := vector_index_at indexed
      have placed := usize_wrapping_add_val start index (show start.val + index.val ≤ Usize.max by omega)
      simpa only [placed, Nat.add_zero] using readKey
    | succ i =>
      have advance : (index.wrapping_add 1#usize).val = index.val + 1 := by
        apply usize_wrapping_succ_val index (show index.val < Usize.max by omega)
        omega
      have restBound : start.val + (index.wrapping_add 1#usize).val + i < Usize.max := by omega
      have next := ih (i := i) (by simpa using atRow) restBound
      have flat : start.val + (index.wrapping_add 1#usize).val + i = start.val + index.val + (i + 1) := by omega
      rwa [flat] at next

/-- A payload row's key comes from the same directory slot as its flattened ordinal. -/
private theorem DeclarationReads.partial_definitions {block input group start index reader rows tail}
    (trace : DeclarationReads block input group start index reader rows tail) :
    ∀ row ∈ rows, row.«partial» = true → ∃ value hints, row.kind = .Definition value hints := by
  induction trace with
  | nil => simp
  | cons read _ ih =>
    intro row included partialFlag
    rcases List.mem_cons.mp included with rfl | earlier
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _⟩ :=
        declaration_payload_header read
      exact shape partialFlag
    · exact ih row earlier partialFlag

theorem PayloadBlocksRead.partial_definitions {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader decoded output tail) :
    ∀ row ∈ decoded.flatten, row.«partial» = true → ∃ value hints, row.kind = .Definition value hints := by
  induction trace with
  | nil => simp
  | cons _ _ _ _ read _ _ _ _ ih =>
    intro row included partialFlag
    rcases List.mem_append.mp included with head | rest
    · exact read.partial_definitions row head partialFlag
    · exact ih row rest partialFlag

theorem PayloadBlocksRead.key_at {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader decoded output tail)
    {i : Nat} {row : env.Decl} (atRow : decoded.flatten[i]? = some row)
    (bound : index.val + i < Usize.max) :
    rows.declarations.val[index.val + i]? = some row.name := by
  induction trace generalizing i with
  | nil => simp at atRow
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      _ _ _ count read _ _ _ _ ih =>
    simp only [List.flatten_cons] at atRow
    by_cases inBlock : i < decoded.length
    · rw [List.getElem?_append_left inBlock] at atRow
      exact read.key_at atRow (by simpa using bound)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inBlock)] at atRow
      have sum : index.val + size.val ≤ Usize.max := by omega
      have advance := usize_wrapping_add_val index size sum
      have laterBound : (index.wrapping_add size).val + (i - decoded.length) < Usize.max := by omega
      have nextKey := ih atRow laterBound
      have flat : (index.wrapping_add size).val + (i - decoded.length) = index.val + i := by omega
      rwa [flat] at nextKey

private theorem PayloadBlocksRead.sizes {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader decoded output tail)
    (len : decoded.length = directory.groups.val.length - block.val)
    (sizes : directory.sizes.val.length = directory.groups.val.length) :
    decoded.map List.length = (directory.sizes.val.drop block.val).map UScalar.val := by
  induction trace with
  | @nil index block input reader =>
    have past : directory.sizes.val.length ≤ block.val := by simp only [List.length_nil] at len; omega
    rw [List.drop_eq_nil_of_le past]
    rfl
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      _ sizeAt _ count _ _ _ _ _ ih =>
    have hit := vector_index_at sizeAt
    obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp hit
    have advance := usize_wrapping_succ_val block within directory.sizes.slice.property
    have restLen : rest.length = directory.groups.val.length - (block.wrapping_add 1#usize).val := by
      simp only [List.length_cons] at len
      omega
    have following := ih restLen
    rw [advance] at following
    rw [List.drop_eq_getElem_cons within, entry, List.map_cons, List.map_cons, count, following]

private theorem DirectoryMembersAligned.key_count {blocks : List DirectoryBlockRead}
    (aligned : DirectoryMembersAligned blocks) :
    (blocks.flatMap (fun b => b.placed.map (·.key))).length =
      (blocks.map (fun b => b.size.val)).sum := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨_, indices, _⟩ := aligned block (by simp)
    have count : block.placed.length = block.size.val := by
      simpa using congrArg List.length indices
    have tail := ih (fun b inTail => aligned b (List.mem_cons_of_mem _ inTail))
    simp [count, tail]

/-- The selected sparse slot is the packed table of the registry entry read
at that position of the manifest. -/
theorem ReaderBinds.sparse_slot_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {slot : Nat} {installed : parse.artifact.InstalledRows}
    (chosen : call.replay.imported.deref.val[slot]? = some installed) :
    ∃ (refs : List SparseRef) (dep : SparseRef),
      reads (readVec 36 readDependency) (remainingBytes call.payload) (refs.map Prod.fst)
        (remainingBytes call.replay.refsTail) ∧
      refs[slot]? = some dep ∧ SparseRefAt call.opened arg.index arg.toolchain dep ∧
      installed = (alloc.sync.Arc.deref dep.2.2).rows := by
  obtain ⟨refs, read, refsAt, _, registry⟩ := read_references_fields call.replay.readRefs
  simp only [alloc.vec.Vec.deref, Slice.from_val, call.replay.importedRows, refsAt, List.map_map,
    List.getElem?_map] at chosen
  obtain ⟨dep, depAt, same⟩ := Option.map_eq_some_iff.mp chosen
  exact ⟨refs, dep, read, depAt, registry dep (List.mem_of_getElem? depAt), same.symm⟩

/-- An external name, term or declaration operand uses the table from the same
sparse slot it read, and the index within that table. -/
theorem ReaderBinds.dependency_operand_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {rows : parse.artifact.arena.Rows} {table : parse.artifact.arena.Table}
    {ref : parse.artifact.wire.Row} {key : U32}
    (imported : ref.slot ≠ parse.artifact.wire.SELF_SLOT)
    (resolved : parse.artifact.arena.resolve ref rows call.replay.imported.deref table = Result.ok (.Ok key)) :
    ∃ (refs : List SparseRef) (dep : SparseRef),
      reads (readVec 36 readDependency) (remainingBytes call.payload) (refs.map Prod.fst)
        (remainingBytes call.replay.refsTail) ∧
      refs[ref.slot.val]? = some dep ∧ SparseRefAt call.opened arg.index arg.toolchain dep ∧
      (alloc.sync.Arc.deref dep.2.2).rows.get table (UScalar.cast .Usize ref.index) = Result.ok (some key) := by
  rcases resolve_fields resolved with localRead | sparse
  · exact (imported localRead.1).elim
  · obtain ⟨_, installed, installedAt, keyAt⟩ := sparse
    obtain ⟨refs, dep, read, depAt, registry, named⟩ := call.sparse_slot_at installedAt
    exact ⟨refs, dep, read, depAt, registry, named ▸ keyAt⟩

/-- A universe operand reads the parameter bit together with the level from
the same position of the selected dependency table. -/
theorem ReaderBinds.dependency_level_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {rows : parse.artifact.arena.Rows} {ref : parse.artifact.wire.Row} {key : U32} {param : Bool}
    (imported : ref.slot ≠ parse.artifact.wire.SELF_SLOT)
    (resolved : LevelRowAt rows call.replay.imported.deref ref key param) :
    ∃ (refs : List SparseRef) (dep : SparseRef),
      reads (readVec 36 readDependency) (remainingBytes call.payload) (refs.map Prod.fst)
        (remainingBytes call.replay.refsTail) ∧
      refs[ref.slot.val]? = some dep ∧ SparseRefAt call.opened arg.index arg.toolchain dep ∧
      (alloc.sync.Arc.deref dep.2.2).rows.level (UScalar.cast .Usize ref.index) = Result.ok (some (key, param)) := by
  simp only [LevelRowAt, ite_eq_right imported] at resolved
  obtain ⟨_, installedAt, keyAt⟩ := resolved
  obtain ⟨refs, dep, read, depAt, registry, named⟩ := call.sparse_slot_at installedAt
  exact ⟨refs, dep, read, depAt, registry, named ▸ keyAt⟩

/-- Access to a qualified declaration operand also reads that entry's own
packed member address. -/
theorem ReaderBinds.dependency_member_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {rows : parse.artifact.arena.Rows} {ref : parse.artifact.wire.Row} {key : U32}
    (imported : ref.slot ≠ parse.artifact.wire.SELF_SLOT)
    (resolved : parse.artifact.arena.resolve ref rows call.replay.imported.deref .Declarations = Result.ok (.Ok key)) :
    ∃ (refs : List SparseRef) (dep : SparseRef) (address : Array U8 32#usize × U32),
      reads (readVec 36 readDependency) (remainingBytes call.payload) (refs.map Prod.fst)
        (remainingBytes call.replay.refsTail) ∧
      refs[ref.slot.val]? = some dep ∧ SparseRefAt call.opened arg.index arg.toolchain dep ∧
      (alloc.sync.Arc.deref dep.2.2).rows.get .Declarations (UScalar.cast .Usize ref.index) = Result.ok (some key) ∧
      (alloc.sync.Arc.deref dep.2.2).rows.address (UScalar.cast .Usize ref.index) = Result.ok (some address) := by
  obtain ⟨refs, dep, read, depAt, registry, keyAt⟩ := call.dependency_operand_at imported resolved
  obtain ⟨address, addressAt⟩ := packed_address_of_declaration keyAt
  exact ⟨refs, dep, address, read, depAt, registry, keyAt, addressAt⟩

/-- The section part of a qualified address is built from the producing or
acquiring module's actual name, toolchain and section digest. -/
def physicalSectionId (arg : parse.artifact.Module) (hash : Array U8 32#usize) : Option SectionId :=
  (Leap.EndStatement.strToUTF8? arg.name).map fun text =>
    ⟨text, ⟨(arg.toolchain.val.map fun b => UInt8.ofNat b.val).toArray, by simp [arg.toolchain.property]⟩,
      ⟨(hash.val.map fun b => UInt8.ofNat b.val).toArray, by simp [hash.property]⟩⟩

/-- The declarations reserved by the directory are the declaration array at
the actual payload reads and the array passed to registration. -/
theorem ReaderBinds.reserved_payload_keys {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (sectionId : SectionId) (blocks : List DirectoryBlockRead) (declarations : List (List env.Decl)),
      physicalSectionId arg expected = some sectionId ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (blocks.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) ∧
      DirectoryMembersAligned blocks ∧
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows
        call.replay.directory 0#usize 0#usize call.replay.afterTerms call.replay.termsTail
        declarations call.replayed call.replay.finalTail ∧
      declarations.flatten.map (·.name) = call.rows.declarations.val ∧
      declarations.map List.length = blocks.map (fun b => b.size.val) ∧
      call.rows.declarations.val = blocks.flatMap (fun b => b.placed.map (·.key)) ∧
      (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      ∀ address ordinal member,
        localDirectoryMember sectionId blocks address = some (ordinal, member) →
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member ∧
        call.rows.declarations.val[address.index]? = some member.key ∧
        call.replay.directory.display.val[address.index]? = some member.display ∧
        call.replay.directory.generated.val[address.index]? = some member.generated ∧
        call.replay.directory.arities.val[address.index]? = some member.arity ∧
        call.replay.directory.blocks.val[address.index]? = some ordinal ∧
        call.addresses.val[address.index]? = some (member.digest, member.member) ∧
        (∃ row : env.Decl, declarations.flatten[address.index]? = some row ∧ row.name = member.key) ∧
        ∃ index : Usize, index.val = address.index ∧
          call.publish.packed.get .Declarations index = Result.ok (some member.key) ∧
          call.publish.packed.address index = Result.ok (some (member.digest, member.member)) := by
  obtain ⟨manifest, _, _, nameAt, _⟩ := call.manifest_fields
  have identified : ∃ sectionId, physicalSectionId arg expected = some sectionId := by
    unfold physicalSectionId
    rw [nameAt]
    exact ⟨_, rfl⟩
  obtain ⟨sectionId, sectionAt⟩ := identified
  obtain ⟨blocks, read, _, aligned, columns, fresh, fields, addresses⟩ := call.directory_members
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, _, levels⟩ := read_tables_rows call.replay.readTables
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.replay.readTerms
  have initialized := call.replay.init
  have initialEmpty : call.replay.initialRows.declarations.val = [] := by
    simp only [parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initialized
    rw [← Result.ok_injective initialized]
    rfl
  have tableEmpty : call.replay.tables.declarations.val = [] := by
    rw [levels.decl_frame.2, names.decl_frame.2]
    exact initialEmpty
  obtain ⟨declarations, length, trace⟩ := call.payload_calls
  have groups : call.replay.directory.groups.val = blocks.map (·.group) := columns.1
  have sizes : call.replay.directory.sizes.val = blocks.map (·.size) := columns.2.1
  have sizesLength : call.replay.directory.sizes.val.length = call.replay.directory.groups.val.length := by
    rw [sizes, groups, List.length_map, List.length_map]
  have decodedSizes := trace.sizes (by simpa using length) sizesLength
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, sizes, List.map_map, Function.comp_def] at decodedSizes
  have keyColumn : call.rows.declarations.val = blocks.flatMap (fun b => b.placed.map (·.key)) := by
    rw [terms.decl_frame.2, columns.2.2.1, tableEmpty, List.nil_append]
  have flatCount : declarations.flatten.length = call.rows.declarations.val.length := by
    rw [List.length_flatten, decodedSizes, keyColumn, aligned.key_count]
  have keyOrder : declarations.flatten.map (·.name) = call.rows.declarations.val := by
    apply List.ext_getElem (by simpa only [List.length_map] using flatCount)
    intro i inPayload inDirectory
    have inRows : i < declarations.flatten.length := by simpa only [List.length_map] using inPayload
    have fits : i < Usize.max := inDirectory.trans_le call.rows.declarations.slice.property
    have nameAt := trace.key_at (List.getElem?_eq_getElem inRows) (by simpa using fits)
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add,
      List.getElem?_eq_getElem inDirectory] at nameAt
    simpa only [List.getElem_map] using (Option.some.inj nameAt).symm
  refine ⟨sectionId, blocks, declarations, sectionAt, read, aligned, trace, keyOrder, decodedSizes, keyColumn, fresh, ?_⟩
  intro address ordinal member memberAt
  obtain ⟨key, display, generated, arity, block, _⟩ := columns.localMember memberAt
  rw [tableEmpty, List.length_nil, Nat.zero_add] at key
  have key : call.rows.declarations.val[address.index]? = some member.key := by
    rw [terms.decl_frame.2]
    exact key
  have within := (List.getElem?_eq_some_iff.mp key).1
  have indexBound : address.index < Usize.max := within.trans_le call.rows.declarations.slice.property
  have flatWithin : address.index < declarations.flatten.length := flatCount.symm ▸ within
  let row := declarations.flatten[address.index]
  have fetched : declarations.flatten[address.index]? = some row := List.getElem?_eq_getElem flatWithin
  have readKey := trace.key_at fetched (by simpa using indexBound)
  simp only [show (0#usize).val = 0 from rfl, Nat.zero_add] at readKey
  have equality : row.name = member.key := Option.some.inj (readKey.symm.trans key)
  have addressAt := addresses sectionId address ordinal member memberAt
  have fits : address.index < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at indexBound ⊢
    omega
  let index : Usize := UScalar.ofNatCore address.index fits
  have packed := call.publish.packed_member_at (index := index) key addressAt
  exact ⟨localDirectoryMember.fields fields memberAt, key, display, generated, arity, block, addressAt,
    ⟨row, fetched, equality⟩, index, rfl, packed.1, packed.2.1⟩

theorem DeclarationReads.decoded {block input group start index reader declarations tail}
    (trace : DeclarationReads block input group start index reader declarations tail) :
    ∃ (records : List (PayloadRec × env.Decl)),
      records.map Prod.snd = declarations ∧
      reads (readMany declarations.length readPayload) (remainingBytes reader)
        (records.map Prod.fst) (remainingBytes tail) ∧
      List.Forall₂ (PayloadFieldsRead block.rows block.imported) (records.map Prod.fst) declarations := by
  induction trace with
  | nil => exact ⟨[], rfl, rfl, .nil⟩
  | @cons _ _ _ _ row _ read _ ih =>
    obtain ⟨record, here, fields⟩ := declaration_payload_decoded read
    obtain ⟨records, rows, following, fieldsRest⟩ := ih
    refine ⟨(record, row) :: records, by simp only [List.map_cons, rows], ?_, .cons fields fieldsRest⟩
    simp only [reads] at here following
    simp only [reads, List.length_cons, List.map_cons, readMany, Bind.bind, StateT.bind, Pure.pure,
      StateT.pure, here, following, Option.bind_some]

private theorem forall₂_append_of {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem PayloadBlocksRead.decoded {imports needs rows directory index block input reader declarations output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader declarations output tail) :
    ∃ (records : List (PayloadRec × env.Decl)),
      records.map Prod.snd = declarations.flatten ∧
      reads (readMany declarations.flatten.length readPayload) (remainingBytes reader)
        (records.map Prod.fst) (remainingBytes tail) ∧
      List.Forall₂ (PayloadFieldsRead rows imports) (records.map Prod.fst) declarations.flatten := by
  induction trace with
  | nil => exact ⟨[], rfl, rfl, .nil⟩
  | cons _ _ _ _ readsAt _ publication _ _ ih =>
    obtain ⟨records, headRows, headRead, headFields⟩ := readsAt.decoded
    obtain ⟨rest, restRows, restRead, restFields⟩ := ih
    rw [block_publication_cursor publication] at restRead
    refine ⟨records ++ rest, by simp only [List.map_append, headRows, restRows, List.flatten_cons], by
      simpa only [List.flatten_cons, List.length_append, List.map_append] using
        readMany_append_of_reads headRead restRead, ?_⟩
    simpa only [List.map_append, List.flatten_cons] using forall₂_append_of headFields restFields

/-- Replay decodes all declaration payloads and reaches the actual end of the
section, with every wire payload record paired field-by-field to its physical declaration. -/
theorem ReaderBinds.payload_decoded {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (records : List (PayloadRec × env.Decl)) (declarations : List (List env.Decl)),
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows
        call.replay.directory 0#usize 0#usize call.replay.afterTerms call.replay.termsTail
        declarations call.replayed call.replay.finalTail ∧
      records.map Prod.snd = declarations.flatten ∧
      records.length = (call.replay.directory.sizes.val.map UScalar.val).sum ∧
      reads (readMany records.length readPayload) (remainingBytes call.replay.termsTail)
        (records.map Prod.fst) ([] : List _) ∧
      List.Forall₂ (PayloadFieldsRead call.rows call.replay.imported.deref)
        (records.map Prod.fst) declarations.flatten := by
  obtain ⟨_, _, _, _, columns, _, _, _⟩ := call.directory_members
  have lengths : call.replay.directory.sizes.val.length = call.replay.directory.groups.val.length := by
    rw [columns.2.1, columns.1]
    simp [emptyDirectory, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
  obtain ⟨declarations, blocks, trace⟩ := call.payload_calls
  have counts := trace.sizes (by simpa using blocks) lengths
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at counts
  obtain ⟨records, paired, decoded, fields⟩ := trace.decoded
  have len := congrArg List.length paired
  simp only [List.length_map] at len
  rw [← len, reader_end_fields call.replay.endReader] at decoded
  refine ⟨records, declarations, trace, paired, ?_, decoded, fields⟩
  rw [len, List.length_flatten, counts]

/-- The independent decoder accepts the exact bytes of a successful
acquisition with the manifest, directory, terms and field-paired declaration payloads
read at their actual cursors. -/
theorem ReaderBinds.decoded_section {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ records : SectionRecords, decodeSection (bytes.val.map fun b => UInt8.ofNat b.val) = some records ∧
      records.manifest.tag = provenanceView tag ∧
      ∃ (terms : List (TermRec × U32)) (base : parse.artifact.arena.Needs) (start : parse.artifact.wire.Reader),
        records.terms = terms.map Prod.fst ∧
        call.rows.terms.val = call.replay.dirRows.terms.val ++ terms.map Prod.snd ∧
        TermRowsRead call.replay.imported.deref call.replay.afterDir start call.replay.dirRows
          (alloc.vec.Vec.new parse.artifact.arena.Needs) base terms call.replay.afterTerms call.replay.termsTail
          call.rows call.replay.needs call.replay.literals ∧
        StructuralReadsAt call.replay.initialRows call.replay.tables call.replay.imported.deref
          records.names records.levels ∧
        ∃ layout : List DirectoryBlockRead, records.directory = layout.map DirectoryBlockRead.record ∧
          DirectoryMembersAligned layout ∧
          DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows layout ∧
          (layout.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
          (∀ b ∈ layout, ∀ member ∈ b.placed,
            DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
          reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
            (layout.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) ∧
          reads (readMany records.payload.length readPayload) (remainingBytes call.replay.termsTail)
            records.payload ([] : List _) ∧
          records.payload.length = call.rows.declarations.val.length ∧
          ∃ declarations : List (List env.Decl),
            PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows
              call.replay.directory 0#usize 0#usize call.replay.afterTerms call.replay.termsTail
              declarations call.replayed call.replay.finalTail ∧
            List.Forall₂ (PayloadFieldsRead call.rows call.replay.imported.deref)
              records.payload declarations.flatten := by
  obtain ⟨manifest, names, levels, layout, terms, base, start, tagAt, preamble, counts, aligned, columns,
    distinct, fields, termsAt, handles, trace, structural, dirAt⟩ := call.term_prefix
  let blocks := layout.map DirectoryBlockRead.record
  obtain ⟨pairs, declarations, payloadTrace, _, len, payloadAt, payloadFields⟩ := call.payload_decoded
  have payloadLen : (blocks.map (fun b => b.members.length)).sum = pairs.length :=
    (congrArg List.sum counts).trans len.symm
  have declCount : (pairs.map Prod.fst).length = call.rows.declarations.val.length := by
    have hSizes : call.replay.directory.sizes.val = layout.map (·.size) := columns.2.1
    have hKeyCol : call.rows.declarations.val = layout.flatMap (fun b => b.placed.map (·.key)) := by
      have initialized := call.replay.init
      have initialEmpty : call.replay.initialRows.declarations.val = [] := by
        simp only [parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default,
          alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initialized
        rw [← Result.ok_injective initialized]
        rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, namesT, _, _, levelsT⟩ := read_tables_rows call.replay.readTables
      have tableEmpty : call.replay.tables.declarations.val = [] := by
        rw [levelsT.decl_frame.2, namesT.decl_frame.2]
        exact initialEmpty
      rw [trace.decl_frame.2, columns.2.2.1, tableEmpty, List.nil_append]
    rw [List.length_map, len, hKeyCol, aligned.key_count, hSizes, List.map_map]
    rfl
  let input := bytes.val.map (fun b => UInt8.ofNat b.val)
  refine ⟨⟨manifest, names, levels, blocks, terms.map Prod.fst, pairs.map Prod.fst⟩,
    ?_, tagAt, terms, base, start, rfl, handles, trace, structural, layout, rfl, aligned, columns, distinct, fields,
    dirAt, by simpa only [List.length_map] using payloadAt, declCount, declarations, payloadTrace, payloadFields⟩
  change decodeSection input = _
  change reads _ input _ _ at preamble
  simp only [reads, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at preamble
  simp only [reads] at termsAt payloadAt
  unfold decodeSection
  cases headerRead : readManifestPrefix input with
  | none => simp [headerRead] at preamble
  | some headerPair =>
    rcases headerPair with ⟨header, afterHeader⟩
    cases sparseRead : readVec 36 readDependency afterHeader with
    | none => simp [headerRead, sparseRead] at preamble
    | some sparsePair =>
      rcases sparsePair with ⟨sparse, afterRefs⟩
      cases namesRead : readVec 1 readName afterRefs with
      | none => simp [headerRead, sparseRead, namesRead] at preamble
      | some namePair =>
        rcases namePair with ⟨names', afterNames⟩
        cases levelsRead : readVec 1 readLevel afterNames with
        | none => simp [headerRead, sparseRead, namesRead, levelsRead] at preamble
        | some levelPair =>
          rcases levelPair with ⟨levels', afterLevels⟩
          cases directoryRead : readVec 37 (readDirBlock header.tag) afterLevels with
          | none => simp [headerRead, sparseRead, namesRead, levelsRead, directoryRead] at preamble
          | some directoryPair =>
            rcases directoryPair with ⟨blocks', afterBlocks⟩
            have matched : (({ header with sparse }, names', levels', blocks'), afterBlocks) =
                ((manifest, names, levels, blocks), remainingBytes call.replay.dirTail) := by
              simpa [headerRead, sparseRead, namesRead, levelsRead, directoryRead] using preamble
            obtain ⟨packEq, cursorEq⟩ := Prod.mk.inj matched
            obtain ⟨manifestEq, namesEq, levelsEq, blocksEq⟩ := by simpa only [Prod.mk.injEq] using packEq
            simp [sparseRead, namesRead, levelsRead, directoryRead, cursorEq, termsAt,
              manifestEq, namesEq, levelsEq, blocksEq, payloadLen, payloadAt, guard]

/-- Any payload block trace of a `ReaderBinds` matches the independently decoded
`records.payload` field by field. -/
theorem ReaderBinds.payload_fields_of_trace {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {records : SectionRecords}
    (decoded : decodeSection (bytes.val.map fun b => UInt8.ofNat b.val) = some records)
    {declarations : List (List env.Decl)}
    (trace : PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows
      call.replay.directory 0#usize 0#usize call.replay.afterTerms call.replay.termsTail
      declarations call.replayed call.replay.finalTail)
    (names : declarations.flatten.map (·.name) = call.rows.declarations.val) :
    List.Forall₂ (PayloadFieldsRead call.rows call.replay.imported.deref)
      records.payload declarations.flatten := by
  obtain ⟨observed, read, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, payloadReadAt, declCount, _⟩ :=
    call.decoded_section
  have same := Option.some.inj (decoded.symm.trans read)
  subst same
  obtain ⟨decodedPairs, _, pairsRead, pairsFields⟩ := trace.decoded
  have lenEq : declarations.flatten.length = records.payload.length := by
    rw [declCount, ← names, List.length_map]
  rw [reader_end_fields call.replay.endReader, lenEq] at pairsRead
  have payloadEq : decodedPairs.map Prod.fst = records.payload :=
    (Prod.mk.inj (Option.some.inj (pairsRead.symm.trans payloadReadAt))).1
  rwa [← payloadEq]

end Layered.Check.ModuleCodec
