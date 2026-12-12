import Layered.Check.ModuleCommit

/-! # Local declaration placement at the returned receiver -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire

namespace Layered.Check.ModuleCodec

theorem installedByKey_member {rows : List env.Decl} {prior : U32 → Option env.Decl}
    (distinct : (rows.map (·.name)).Nodup) {row : env.Decl} (member : row ∈ rows) :
    installedByKey rows prior row.name = some row := by
  induction rows with
  | nil => simp at member
  | cons head rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [installedByKey]
    · have diff : head.name ≠ row.name := by
        intro same
        have named : row.name ∈ rest.map (·.name) := List.mem_map_of_mem inRest
        rw [← same] at named
        exact fresh named
      have different : (head.name == row.name) = false :=
        Bool.eq_false_iff.mpr (fun same => diff (beq_iff_eq.mp same))
      simpa only [installedByKey, List.find?_cons, different] using ih tail inRest

/-- Each local declaration address identifies the row at that directory index
and the same key in the receiver returned by the public import. -/
theorem ReaderBinds.local_placement {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) :
    ∃ (sectionId : SectionId) (blocks : List DirectoryBlockRead) (declarations : List (List env.Decl)),
      physicalSectionId arg expected = some sectionId ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (blocks.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) ∧
      DirectoryMembersAligned blocks ∧
      InstalledTablesAt after arg.index call.rows call.addresses ∧
      EnvRows after.env (installedByKey declarations.flatten prior) ∧
      (∀ address ordinal member, localDirectoryMember sectionId blocks address = some (ordinal, member) →
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member ∧
        call.replay.directory.display.val[address.index]? = some member.display ∧
        call.replay.directory.generated.val[address.index]? = some member.generated ∧
        call.replay.directory.arities.val[address.index]? = some member.arity ∧
        call.replay.directory.blocks.val[address.index]? = some ordinal ∧
        call.addresses.val[address.index]? = some (member.digest, member.member) ∧
        ∃ row : env.Decl, declarations.flatten[address.index]? = some row ∧
          row.name = member.key ∧ lookupDeclInMap after.env.decls member.key = Result.ok (some row)) ∧
      (∀ left right leftOrdinal rightOrdinal leftMember rightMember,
        localDirectoryMember sectionId blocks left = some (leftOrdinal, leftMember) →
        localDirectoryMember sectionId blocks right = some (rightOrdinal, rightMember) →
        leftMember.key = rightMember.key → left = right) := by
  obtain ⟨sectionId, blocks, _, sectionAt, directory, aligned, _, _, _, _, fresh, reserved⟩ :=
    call.reserved_payload_keys
  obtain ⟨declarations, _, names, installed, packed⟩ := call.committed_rows arc mapErr mapErrOk table unmasked
  have distinct := names.symm ▸ call.replay.payload_prefix_fresh.2
  refine ⟨sectionId, blocks, declarations, sectionAt, directory, aligned, packed, installed, ?_, ?_⟩
  · intro address ordinal member located
    obtain ⟨fields, key, display, generated, arity, block, digest, _, _⟩ := reserved address ordinal member located
    rw [← names, List.getElem?_map] at key
    obtain ⟨row, rowAt, keyAt⟩ := Option.map_eq_some_iff.mp key
    have selected := installedByKey_member (prior := prior) distinct (List.mem_of_getElem? rowAt)
    refine ⟨fields, display, generated, arity, block, digest, row, rowAt, keyAt, ?_⟩
    rw [← keyAt, installed.map, selected]
  · intro left right leftOrdinal rightOrdinal leftMember rightMember leftAt rightAt same
    exact localDirectoryMember_key_injective fresh leftAt rightAt same

/-- The locally reserved keys are absent from the predecessor declarations,
including rows temporarily replaced by the opening mask. -/
theorem ReaderBinds.local_keys_fresh {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) :
    ∀ key ∈ call.rows.declarations.val, prior key = none := by
  obtain ⟨_, _, effective, openedRows, mask, _⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  intro key member
  have fresh := call.replay.payload_prefix_fresh.1.2 key member
  exact mask.absent (Result.ok_injective ((openedRows.map key).symm.trans fresh))

/-- A sparse declaration operand uses a packed member of the predecessor's
installed registry and belongs to the actual direct-import closure. -/
theorem ReaderBinds.dependency_member_predecessor {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) (order : ClosureOrder before.views)
    {rows : parse.artifact.arena.Rows} {ref : parse.artifact.wire.Row} {key : U32}
    (imported : ref.slot ≠ parse.artifact.wire.SELF_SLOT)
    (resolved : parse.artifact.arena.resolve ref rows call.replay.imported.deref .Declarations =
      Result.ok (.Ok key)) :
    ∃ (refs : List SparseRef) (dep : SparseRef) (address : Array U8 32#usize × U32),
      reads (readVec 36 readDependency) (remainingBytes call.payload) (refs.map Prod.fst)
        (remainingBytes call.replay.refsTail) ∧
      refs[ref.slot.val]? = some dep ∧
      dep.2.1 ≠ arg.index ∧ InDirectClosure before.views call.imports.direct.val dep.2.1 ∧
      moduleMapGet before.views.artifacts dep.2.1 = Result.ok (some dep.2.2) ∧
      (alloc.sync.Arc.deref dep.2.2).rows.get .Declarations (UScalar.cast .Usize ref.index) =
        Result.ok (some key) ∧
      (alloc.sync.Arc.deref dep.2.2).rows.address (UScalar.cast .Usize ref.index) =
        Result.ok (some address) := by
  obtain ⟨refs, dep, addr, read, selected, ⟨_, _, _, included, installed, _, _⟩, keyAt, addressAt⟩ :=
    call.dependency_member_at imported resolved
  obtain ⟨registry, closure⟩ := call.dependency_registry arc mapErrOk table unmasked order
  obtain ⟨distinct, member⟩ := (closure dep.2.1).mp included
  rw [registry] at installed
  exact ⟨refs, dep, addr, read, selected, distinct, member, installed, keyAt, addressAt⟩

end Layered.Check.ModuleCodec
