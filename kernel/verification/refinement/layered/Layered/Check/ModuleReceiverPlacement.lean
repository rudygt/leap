import Layered.Check.ModuleReceiverRows

/-! # Declaration addresses and resolved operands at a returned import -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory

namespace Layered.Check.ModuleCodec

/-- A declaration address in the complete installed direct closure. Its table
slot, section identity and key all come from the same predecessor entry. -/
def DependencyDeclAt (before : parse.Input) (direct : List U32) (address : RowAddress) (key : U32) : Prop :=
  address.table = .decl ∧
  ∃ (moduleIndex : U32) (entry : alloc.sync.Arc parse.artifact.Installed) (slot : Usize),
    InDirectClosure before.views direct moduleIndex ∧
    moduleMapGet before.views.artifacts moduleIndex = .ok (some entry) ∧
    strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name) = some address.sectionId.moduleName ∧
    digestAtReturn (alloc.sync.Arc.deref entry).toolchain = address.sectionId.toolchain ∧
    digestAtReturn (alloc.sync.Arc.deref entry).hash = address.sectionId.digest ∧
    slot.val = address.index ∧
    (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key)

/-- The predecessor's recorded row occurrences for qualified addresses in
the selected closure. The occurrence is the installed row of the packed key. -/
structure PredecessorAddresses (before : parse.Input) (direct : List U32)
    (event : Nat) (sectionId : SectionId) (byKey : U32 → Option Placement) where
  occurrence : RowAddress → Option Placement
  graph : ∀ a o, occurrence a = some o ↔ ∃ k, DependencyDeclAt before direct a k ∧ byKey k = some o
  total : ∀ a k, DependencyDeclAt before direct a k → ∃ o, occurrence a = some o ∧ byKey k = some o
  injective : ∀ {a z o}, occurrence a = some o → occurrence z = some o → a = z
  earlier : ∀ {a o}, occurrence a = some o → o.eventIdx < event
  foreign : ∀ {a o}, occurrence a = some o → a.sectionId ≠ sectionId

/-- The selected sparse operand's predecessor entry, including the actual slot
in the independent reference vector and the actual closure membership. -/
def SparseOperandAt (before : parse.Input) (direct : List U32) (r tail : parse.artifact.wire.Reader)
    (ref : parse.artifact.wire.Row) (dep : SparseRef) : Prop :=
  ∃ refs : List SparseRef,
    reads (readVec 36 readDependency) (remainingBytes r) (refs.map Prod.fst) (remainingBytes tail) ∧
    refs[ref.slot.val]? = some dep ∧
    InDirectClosure before.views direct dep.2.1 ∧ moduleMapGet before.views.artifacts dep.2.1 = .ok (some dep.2.2)

/-- A resolver uses the supplied prefix on a self reference, or the exact
predecessor registry lookup when the operand uses a sparse slot. Levels also
preserve the bit paired with the level handle. -/
structure ReceiverOperandSquares {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) : Prop where
  ordinary : ∀ rows ref table key,
    parse.artifact.arena.resolve ref rows l.bind.replay.imported.deref table = .ok (.Ok key) →
    (ref.slot = parse.artifact.wire.SELF_SLOT ∧ ∃ tablePrefix : Slice U32,
      rows.table table = .ok tablePrefix ∧ tablePrefix.val[ref.index.val]? = some key) ∨
    (ref.slot ≠ parse.artifact.wire.SELF_SLOT ∧ ∃ dep,
      SparseOperandAt l.before l.bind.imports.direct.val l.bind.payload l.bind.replay.refsTail ref dep ∧
      (alloc.sync.Arc.deref dep.2.2).rows.get table (UScalar.cast .Usize ref.index) = .ok (some key))
  level : ∀ rows ref key bit, LevelRowAt rows l.bind.replay.imported.deref ref key bit →
    (ref.slot = parse.artifact.wire.SELF_SLOT ∧
      rows.level (UScalar.cast .Usize ref.index) = .ok (some (key, bit))) ∨
    (ref.slot ≠ parse.artifact.wire.SELF_SLOT ∧ ∃ dep,
      SparseOperandAt l.before l.bind.imports.direct.val l.bind.payload l.bind.replay.refsTail ref dep ∧
      (alloc.sync.Arc.deref dep.2.2).rows.level (UScalar.cast .Usize ref.index) = .ok (some (key, bit)))

theorem ReceiverLocalAt.operand_squares {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = []) (ordered : ClosureOrder l.before.views) :
    ReceiverOperandSquares l := by
  obtain ⟨sameRegistry, closure⟩ := l.bind.dependency_registry arc mapErrOk l.preRows unmasked ordered
  have move {refs : List SparseRef} {dep : SparseRef} {ref : parse.artifact.wire.Row}
      (read : ModuleWire.reads (readVec 36 readDependency) (remainingBytes l.bind.payload) (refs.map Prod.fst)
        (remainingBytes l.bind.replay.refsTail))
      (atSlot : refs[ref.slot.val]? = some dep)
      (installed : SparseRefAt l.bind.opened l.module.index l.module.toolchain dep) :
      SparseOperandAt l.before l.bind.imports.direct.val l.bind.payload l.bind.replay.refsTail ref dep := by
    obtain ⟨_, _, _, included, registry, _, _⟩ := installed
    exact ⟨refs, read, atSlot, ((closure dep.2.1).mp included).2, (sameRegistry _).symm.trans registry⟩
  refine ⟨?_, ?_⟩
  · intro rows ref table key read
    rcases resolve_fields read with self | ⟨imported, _⟩
    · exact .inl self
    · obtain ⟨refs, dep, parse, atSlot, installed, fetch⟩ := l.bind.dependency_operand_at imported read
      exact .inr ⟨imported, dep, move parse atSlot installed, fetch⟩
  · intro rows ref key bit read
    by_cases self : ref.slot = parse.artifact.wire.SELF_SLOT
    · exact .inl ⟨self, by simpa only [LevelRowAt, ite_eq_left self] using read⟩
    · obtain ⟨refs, dep, parse, atSlot, installed, fetch⟩ := l.bind.dependency_level_at self read
      exact .inr ⟨self, dep, move parse atSlot installed, fetch⟩

/-- One placement for the entire acquisition, including dependencies that
have no sparse slot in its bytes. -/
structure PhysicalSectionPlacement {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) where
  place : RowAddress → Option Placement
  byKey : U32 → Option Placement
  onLocal : ∀ addr ordinal member,
    localDirectoryMember l.sectionId l.layout addr = some (ordinal, member) →
    ∃ row ∈ l.blocks.flatMap (·.rows), row.address = addr ∧
      row.blockIndex = ordinal.val - 1 ∧ row.memberIndex = member.member.val ∧
      row.addressMember = ⟨digestAtReturn member.digest, member.member.val.toUInt32⟩ ∧
      row.key = member.key.val ∧ row.display = member.display.val ∧ place addr = some row.atReceiver ∧
      ∃ (native : env.Decl), l.declarations.flatten[addr.index]? = some native ∧
        lookupDeclInMap l.after.env.decls member.key = Result.ok (some native) ∧
        row.installed = artifactRow native
  onDependency : ∀ addr key,
    DependencyDeclAt l.before l.bind.imports.direct.val addr key →
    ∃ o, place addr = some o ∧ byKey key = some o
  domain : ∀ addr, (place addr).isSome ↔
    (localDirectoryMember l.sectionId l.layout addr).isSome ∨
      ∃ key, DependencyDeclAt l.before l.bind.imports.direct.val addr key
  injective : ∀ {x y o}, place x = some o → place y = some o → x = y
  operands : ReceiverOperandSquares l

private def placeLocal (sectionId : SectionId) (layout : List DirectoryBlockRead) (epoch event : Nat)
    (address : RowAddress) : Option Placement :=
  (localDirectoryMember sectionId layout address).map (fun _ => ⟨epoch, event, address.index⟩)

private theorem local_member_identity {sectionId : SectionId} {layout : List DirectoryBlockRead}
    {address : RowAddress} {found : U32 × DirectoryMemberRead}
    (h : localDirectoryMember sectionId layout address = some found) :
    address.sectionId = sectionId ∧ address.table = .decl := by
  unfold localDirectoryMember at h
  split at h
  · assumption
  · cases h

/-- The directory reserve and the earlier registry form one injective
placement. The earlier keys in the map come from the retained history. -/
theorem ReceiverLocalAt.placement {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) {byKey : U32 → Option Placement}
    (prior : PredecessorAddresses l.before l.bind.imports.direct.val a.event.val l.sectionId byKey)
    (operands : ReceiverOperandSquares l) : Nonempty (PhysicalSectionPlacement l) := by
  let loc := placeLocal l.sectionId l.layout epoch a.event.val
  let place := fun a => (loc a).orElse (fun _ => prior.occurrence a)
  have old {addr o} (read : prior.occurrence addr = some o) :
      localDirectoryMember l.sectionId l.layout addr = none := by
    cases checked : localDirectoryMember l.sectionId l.layout addr with
    | none => rfl
    | some row => exact (prior.foreign read (local_member_identity checked).1).elim
  have localRead {addr ordinal member} (read : localDirectoryMember l.sectionId l.layout addr = some (ordinal, member)) :
      place addr = some ⟨epoch, a.event.val, addr.index⟩ := by
    simp [place, loc, placeLocal, read]
  have priorRead {addr o} (read : prior.occurrence addr = some o) : place addr = some o := by
    simp [place, loc, placeLocal, old read, read]
  refine ⟨⟨place, byKey, ?_, ?_, ?_, ?_, operands⟩⟩
  · intro addr ordinal member read
    obtain ⟨row, memberAt, address, occ, blockIndex, memberIndex, content, key, display, received⟩ := l.member_at read
    exact ⟨row, memberAt, address, blockIndex, memberIndex, content, key, display, occ.symm ▸ localRead read, received⟩
  · intro addr key read
    obtain ⟨o, oAt, keyAt⟩ := prior.total addr key read
    exact ⟨o, priorRead oAt, keyAt⟩
  · intro addr
    cases read : localDirectoryMember l.sectionId l.layout addr with
    | some row => simp [place, loc, placeLocal, read]
    | none =>
      simp only [place, loc, placeLocal, read, Option.map_none, Option.orElse_none, Option.isSome_none,
        Bool.false_eq_true, false_or]
      constructor
      · intro existsOcc
        obtain ⟨o, oAt⟩ := Option.isSome_iff_exists.mp existsOcc
        obtain ⟨key, dep, _⟩ := (prior.graph addr o).mp oAt
        exact ⟨key, dep⟩
      · rintro ⟨key, dep⟩
        obtain ⟨o, oAt, _⟩ := prior.total addr key dep
        rw [oAt]
        rfl
  · intro x y o xAt yAt
    cases foundX : localDirectoryMember l.sectionId l.layout x <;>
      cases foundY : localDirectoryMember l.sectionId l.layout y
    · simp only [place, loc, placeLocal, foundX, foundY, Option.map_none, Option.orElse_none] at xAt yAt
      exact prior.injective xAt yAt
    · rename_i right
      rcases right with ⟨ordinal, member⟩
      have atEvent := congrArg Placement.eventIdx (Option.some.inj ((localRead foundY).symm.trans yAt))
      simp only [place, loc, placeLocal, foundX, Option.map_none, Option.orElse_none] at xAt
      exact (Nat.ne_of_lt (prior.earlier xAt) atEvent.symm).elim
    · rename_i left
      rcases left with ⟨ordinal, member⟩
      have atEvent := congrArg Placement.eventIdx (Option.some.inj ((localRead foundX).symm.trans xAt))
      simp only [place, loc, placeLocal, foundY, Option.map_none, Option.orElse_none] at yAt
      exact (Nat.ne_of_lt (prior.earlier yAt) atEvent.symm).elim
    · rename_i left right
      rcases left with ⟨ordinalL, memberL⟩
      rcases right with ⟨ordinalR, memberR⟩
      have hx := local_member_identity foundX
      have hy := local_member_identity foundY
      have index : x.index = y.index := by
        simpa using congrArg Placement.rowInBlock
          (Option.some.inj (((localRead foundX).symm.trans xAt).trans (yAt.symm.trans (localRead foundY))))
      cases x
      cases y
      simp_all

/-- Resolve an actual declaration operand to the occurrence selected by
the acquisition's single placement. A local operand uses the reserved member
at its flattened index, and a sparse operand uses the packed predecessor row
at the exact dependency slot. -/
theorem PhysicalSectionPlacement.declaration_operand_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {l : ReceiverLocalAt I a epoch} (placed : PhysicalSectionPlacement l) (names : RegistryNamesDecode l.before)
    {ref : parse.artifact.wire.Row} {key : U32}
    (read : parse.artifact.arena.resolve ref l.bind.rows l.bind.replay.imported.deref .Declarations =
      Result.ok (.Ok key)) :
    ∃ (address : RowAddress) (occ : Placement), placed.place address = some occ ∧
      address.index = ref.index.val ∧
      ((ref.slot = parse.artifact.wire.SELF_SLOT ∧ ∃ ordinal member,
          localDirectoryMember l.sectionId l.layout address = some (ordinal, member) ∧ member.key = key) ∨
       (ref.slot ≠ parse.artifact.wire.SELF_SLOT ∧
        ∃ dep, SparseOperandAt l.before l.bind.imports.direct.val l.bind.payload l.bind.replay.refsTail ref dep ∧
          DependencyDeclAt l.before l.bind.imports.direct.val address key ∧ placed.byKey key = some occ)) := by
  rcases placed.operands.ordinary l.bind.rows ref .Declarations key read with
    ⟨self, entries, atTable, atKey⟩ | ⟨sparse, dep, atSlot, atKey⟩
  · have entriesAt := (Result.ok_injective atTable).symm
    change entries = l.bind.rows.declarations.deref at entriesAt
    subst entries
    have atKey : l.bind.rows.declarations.val[ref.index.val]? = some key := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey
    have mapped : (directoryMembers l.layout).map (fun p => p.2.key) = l.bind.rows.declarations.val := by
      rw [l.directoryKeys]
      simp [directoryMembers, List.map_flatMap, List.map_map, Function.comp_def]
    rw [← mapped, List.getElem?_map] at atKey
    obtain ⟨⟨ordinal, member⟩, inDirectory, rfl⟩ := Option.map_eq_some_iff.mp atKey
    let address : RowAddress := ⟨l.sectionId, .decl, ref.index.val⟩
    have selected : localDirectoryMember l.sectionId l.layout address = some (ordinal, member) := by
      simpa [address, localDirectoryMember] using inDirectory
    obtain ⟨row, _, _, _, _, _, _, _, occurrence, _⟩ := placed.onLocal address ordinal member selected
    exact ⟨address, row.atReceiver, occurrence, rfl, .inl ⟨self, ordinal, member, selected, rfl⟩⟩
  · have actual := atSlot
    obtain ⟨_, _, _, inClosure, registered⟩ := actual
    obtain ⟨text, utf8⟩ := names dep.2.1 dep.2.2 registered
    let entry := alloc.sync.Arc.deref dep.2.2
    let address : RowAddress :=
      ⟨⟨text, digestAtReturn entry.toolchain, digestAtReturn entry.hash⟩, .decl, ref.index.val⟩
    let slot := UScalar.cast .Usize ref.index
    have index : slot.val = ref.index.val := by dsimp [slot]; scalar_tac
    have dependency : DependencyDeclAt l.before l.bind.imports.direct.val address key :=
      ⟨rfl, dep.2.1, dep.2.2, slot, inClosure, registered, utf8, rfl, rfl, index, atKey⟩
    obtain ⟨occ, occurrence, earlier⟩ := placed.onDependency address key dependency
    exact ⟨address, occ, occurrence, rfl, .inr ⟨sparse, dep, atSlot, dependency, earlier⟩⟩

structure ReceiverAt {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) {p : EndPrefix LaterOp} (a : Acq p) where
  localReturn : ReceiverLocalAt I a a.value.input
  placement : PhysicalSectionPlacement localReturn

theorem receiver_at_return_of_ready {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (reachable : ∀ before, a.before = some before →
      (∃ prior, EnvRows before.env prior) ∧ before.views.partial_definitions.val = [] ∧ ClosureOrder before.views)
    (directory : ∀ l : ReceiverLocalAt I a a.value.input, ∃ byKey,
      Nonempty (PredecessorAddresses l.before l.bind.imports.direct.val a.event.val l.sectionId byKey)) :
    Nonempty (ReceiverAt I a) := by
  obtain ⟨l⟩ := receiver_local_at_return run a a.value.input arc mapErr mapErrOk (fun before read =>
    ⟨(reachable before read).1, (reachable before read).2.1⟩)
  obtain ⟨_, ⟨prior⟩⟩ := directory l
  obtain ⟨placed⟩ := l.placement prior
    (l.operand_squares arc mapErrOk (reachable l.before l.source).2.1 (reachable l.before l.source).2.2)
  exact ⟨⟨l, placed⟩⟩

end Layered.Check.ModuleCodec
