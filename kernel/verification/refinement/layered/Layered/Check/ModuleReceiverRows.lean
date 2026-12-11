import Layered.Check.ModuleReturns
import Layered.Check.ModuleLocalPlacement
import Layered.Check.ModuleRuleFuel
import Layered.Session.Views
import ModuleTheory.Coupling

/-! # Local blocks and rows of a returned acquisition -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Layered.Session Layered.Terms Leap.Refinement.Terms

namespace Layered.Check.ModuleCodec

def keyIndex : KeyView U32 → KeyView Nat
  | .root => .root
  | .str p s => .str p.val s
  | .num p n => .num p.val n

def levelIndex : LevelView U32 → LevelView Nat
  | .zero => .zero
  | .param n => .param n.val
  | .succ u => .succ u.val
  | .max u v => .max u.val v.val
  | .imax u v => .imax u.val v.val

def kindIndex : KindView U32 → KindView Nat
  | .axiomRow => .axiomRow
  | .definition v h => .definition v.val h
  | .opaqueRow => .opaqueRow
  | .former np ni cs rec refl nested all result idx =>
    .former np ni (cs.map UScalar.val) rec refl nested (all.map UScalar.val) result.val idx.val
  | .ctor p np nf => .ctor p.val np nf
  | .recursor np ni nm nn rules flag parent =>
    .recursor np ni nm nn (rules.map fun r => ⟨r.ctor.val, r.nfields, r.rhs.val⟩) flag parent.val
  | .quotient tag => .quotient tag

def identityIndex : IdentityView U32 → IdentityView Nat
  | .body v theoremTag => .body v.val theoremTag
  | .theoremHash hash => .theoremHash hash
  | .former np ni cs all nested rec refl unsafeFlag =>
    .former np ni (cs.map UScalar.val) (all.map UScalar.val) nested rec refl unsafeFlag
  | .ctor owner np nf unsafeFlag => .ctor owner.val np nf unsafeFlag

/-- Row handles are their physical word values. -/
def artifactRow (d : env.Decl) : RowView Nat :=
  let v := rowV d
  ⟨⟨v.name.val, v.params.map UScalar.val, v.ty.val⟩, kindIndex v.kind,
    v.unsafeFlag, v.partialFlag, v.identity.map identityIndex⟩

/-- The captured receiver arena in the same slot representation as the module theory. -/
noncomputable def artifactCells (input : parse.Input) : Cells Nat where
  nameCount := arenaLen input.env.name_keys
  levelCount := arenaLen input.t.u.levels
  nodeCount := termLen input.t.scope
  key i := ((arenaCell input.env.name_keys i).bind keyV).map keyIndex
  level i := (arenaCell input.t.u.levels i).map (levelIndex ∘ levelV)
  node i := (termCell input.t.scope i).map physicalNodeV

private def artifactGroup : parse.artifact.decls.Group → Fin 5
  | .Single => 0
  | .Inductive => 1
  | .Unsafe => 2
  | .Partial => 3
  | .BootstrapInductive => 4

private def replayMember (cells : Cells Nat) (sectionId : SectionId) (epoch event blockIndex start : Nat)
    (member : DirectoryMemberRead) (row : env.Decl) : ReplayRow Nat :=
  let i := start + member.member.val
  { address := ⟨sectionId, .decl, i⟩
    blockIndex := blockIndex
    memberIndex := member.member.val
    addressMember := ⟨digestAtReturn member.digest, member.member.val.toUInt32⟩
    atReceiver := ⟨epoch, event, i⟩
    display := member.display.val
    key := member.key.val
    installed := artifactRow row
    cells := cells }

private def replayBlock (cells : Cells Nat) (sectionId : SectionId) (epoch event start : Nat)
    (block : DirectoryBlockRead) (rows : List env.Decl) : ReplayBlock Nat :=
  let i := block.ordinal.val - 1
  { epoch := epoch
    importEvent := event
    sectionId := sectionId
    blockIndex := i
    groupTag := artifactGroup block.group
    rows := List.zipWith (replayMember cells sectionId epoch event i start) block.placed rows }

def replayBlocks (cells : Cells Nat) (sectionId : SectionId) (epoch event : Nat) :
    Nat → List (DirectoryBlockRead × List env.Decl) → List (ReplayBlock Nat)
  | _, [] => []
  | start, (block, rows) :: rest =>
    replayBlock cells sectionId epoch event start block rows ::
      replayBlocks cells sectionId epoch event (start + block.size.val) rest

/-- Pair the independently parsed directory and the actual declaration reads
at their block boundaries, keeping the declaration key at every position. -/
theorem directory_payload_align {layout : List DirectoryBlockRead} {rows : List (List env.Decl)}
    (placed : DirectoryMembersAligned layout)
    (sizes : rows.map List.length = layout.map (fun b => b.size.val))
    (keys : rows.flatten.map (·.name) = layout.flatMap (fun b => b.placed.map (·.key))) :
    List.Forall₂ (fun d members => members.map (·.name) = d.placed.map (·.key)) layout rows := by
  induction layout generalizing rows with
  | nil =>
    cases rows with
    | nil => exact .nil
    | cons hd rest => simp at sizes
  | cons d tail ih =>
    cases rows with
    | nil => simp at sizes
    | cons head rest =>
      obtain ⟨count, lengths⟩ := List.cons.inj sizes
      have m := congrArg List.length (placed d (List.mem_cons_self ..)).2.1
      simp only [List.length_map, List.length_range'] at m
      have len : (head.map (·.name)).length = (d.placed.map (·.key)).length := by simp [count, m]
      simp only [List.flatten_cons, List.map_append, List.flatMap_cons] at keys
      have headKeys := congrArg (List.take (head.map (·.name)).length) keys
      have same : head.map (·.name) = d.placed.map (·.key) := by
        rwa [List.take_left, len, List.take_left] at headKeys
      rw [same, List.append_cancel_left_eq] at keys
      exact .cons same (ih (fun b mem => placed b (List.mem_cons_of_mem _ mem)) lengths keys)

private theorem replay_blocks_lengths {cells : Cells Nat} {sectionId : SectionId} {epoch event : Nat}
    {layout : List DirectoryBlockRead} {rows : List (List env.Decl)}
    (paired : List.Forall₂ (fun d members => members.map (·.name) = d.placed.map (·.key)) layout rows)
    (aligned : DirectoryMembersAligned layout) (start : Nat) :
    (replayBlocks cells sectionId epoch event start (layout.zip rows)).map (fun b => b.rows.length) =
      layout.map (·.size.val) := by
  induction paired generalizing start with
  | nil => rfl
  | @cons d members ds rs same _ ih =>
    have lengthEq := congrArg List.length same
    have lengthAt := congrArg List.length (aligned d (List.mem_cons_self ..)).2.1
    simp only [List.length_map, List.length_range'] at lengthEq lengthAt
    simp only [List.zip_cons_cons, replayBlocks, List.map_cons, replayBlock, List.length_zipWith]
    rw [lengthEq, Nat.min_self, lengthAt, ih (fun b mem => aligned b (List.mem_cons_of_mem _ mem))]

private theorem replay_blocks_member {cells : Cells Nat} {sectionId : SectionId}
    {epoch event : Nat} {layout : List DirectoryBlockRead} {rows : List (List env.Decl)}
    (paired : List.Forall₂ (fun d members => members.map (·.name) = d.placed.map (·.key)) layout rows)
    (aligned : DirectoryMembersAligned layout) (start : Nat)
    {i : Nat} {ordinal : U32} {member : DirectoryMemberRead}
    (found : (directoryMembers layout)[i]? = some (ordinal, member)) :
    ∃ row ∈ (replayBlocks cells sectionId epoch event start (layout.zip rows)).flatMap (·.rows),
      row.address = ⟨sectionId, .decl, start + i⟩ ∧
      row.atReceiver = ⟨epoch, event, start + i⟩ ∧
      row.blockIndex = ordinal.val - 1 ∧ row.memberIndex = member.member.val ∧
      row.addressMember = ⟨digestAtReturn member.digest, member.member.val.toUInt32⟩ ∧
      row.key = member.key.val ∧ row.display = member.display.val ∧
      ∃ (native : env.Decl), rows.flatten[i]? = some native ∧
        native.name = member.key ∧ row.installed = artifactRow native := by
  induction paired generalizing start i with
  | nil => simp [directoryMembers] at found
  | @cons d members ds rs same _ ih =>
    have lined := aligned d (List.mem_cons_self ..)
    have lengthEq := congrArg List.length same
    have lengthAt := congrArg List.length lined.2.1
    simp only [List.length_map, List.length_range'] at lengthEq lengthAt
    change ((d.placed.map (fun p => (d.ordinal, p))) ++ directoryMembers ds)[i]? = some (ordinal, member) at found
    by_cases inBlock : i < d.placed.length
    · have inner : i < members.length := by simpa only [lengthEq] using inBlock
      rw [List.getElem?_append_left (by simpa only [List.length_map] using inBlock),
        List.getElem?_map, List.getElem?_eq_getElem inBlock, Option.map_some] at found
      obtain ⟨blockAt, slot⟩ := Prod.mk.inj (Option.some.inj found)
      have ord := congrArg (fun xs : List Nat => xs[i]?) lined.2.1
      have slotIndex : member.member.val = i := by
        rw [List.getElem?_map, List.getElem?_eq_getElem inBlock, Option.map_some, slot] at ord
        have fits : i < (List.range' 0 d.size.val).length := by simpa only [List.length_range', ← lengthAt] using inBlock
        rw [List.getElem?_eq_getElem fits, List.getElem_range', Nat.zero_add, Nat.one_mul] at ord
        exact Option.some.inj ord
      have nameAt := congrArg (fun xs : List U32 => xs[i]?) same
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem inner,
        List.getElem?_eq_getElem inBlock, Option.map_some, Option.map_some, slot] at nameAt
      let row := replayMember cells sectionId epoch event (d.ordinal.val - 1) start member members[i]
      have present : row ∈ (replayBlock cells sectionId epoch event start d members).rows := by
        have bound : i < (List.zipWith (replayMember cells sectionId epoch event (d.ordinal.val - 1) start)
            d.placed members).length := by simp only [List.length_zipWith, Nat.lt_min]; exact ⟨inBlock, inner⟩
        have selected := List.getElem_mem (h := bound)
        simpa only [replayBlock, List.getElem_zipWith, slot, row] using selected
      refine ⟨row, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, members[i], ?_, Option.some.inj nameAt, rfl⟩
      · exact List.mem_flatMap.mpr ⟨replayBlock cells sectionId epoch event start d members, by simp [replayBlocks], present⟩
      · simp [row, replayMember, slotIndex]
      · simp [row, replayMember, slotIndex]
      · simp only [row, replayMember, blockAt]
      · simp only [List.flatten_cons, List.getElem?_append_left inner, List.getElem?_eq_getElem inner]
    · rw [List.getElem?_append_right (by simpa only [List.length_map] using Nat.le_of_not_gt inBlock),
        List.length_map] at found
      obtain ⟨row, inside, address, occurrence, blockIndex, memberIndex, content, key, display, native, nativeAt, named, read⟩ :=
        ih (fun b mem => aligned b (List.mem_cons_of_mem _ mem)) (start + d.size.val) found
      have offset : start + d.size.val + (i - d.placed.length) = start + i := by omega
      refine ⟨row, by simp only [List.zip_cons_cons, replayBlocks, List.flatMap_cons, List.mem_append]; exact .inr inside,
        by rwa [offset] at address, by rwa [offset] at occurrence,
        blockIndex, memberIndex, content, key, display, native, ?_, named, read⟩
      have outside : members.length ≤ i := by omega
      rw [List.flatten_cons, List.getElem?_append_right outside, lengthEq]
      exact nativeAt

/-- Every local replay row comes from the same directory reservation and
payload read, and the set of installed rows is the actual returned map delta. -/
structure ReceiverLocalAt {LaterOp : Type → Type} {b : BuildIdentity}
    (I : ArtifactInterpretation b) {p : EndPrefix LaterOp} (a : Acq p) (epoch : Nat) where
  before : parse.Input
  after : parse.Input
  module : parse.artifact.Module
  fits : a.value.bytes.length ≤ Usize.max
  tag : parse.artifact.manifest.Provenance
  source : a.before = some before
  returned : a.after = some after
  argument : a.value.arg.AtABI module
  provenance : a.value.tag = provenanceAtReturn tag
  bind : ReaderBinds I.dictionary I.hasher before after module (abiBytes a.value.bytes fits)
    (abiDigest a.value.expected) tag
  records : SectionRecords
  decoded : decodeSection a.value.bytes = some records
  sectionId : SectionId
  identity : physicalSectionId module (abiDigest a.value.expected) = some sectionId
  layout : List DirectoryBlockRead
  directory : records.directory = layout.map DirectoryBlockRead.record
  aligned : DirectoryMembersAligned layout
  directoryKeys : bind.rows.declarations.val = layout.flatMap (fun b => b.placed.map (·.key))
  directoryMember : ∀ address ordinal member, localDirectoryMember sectionId layout address = some (ordinal, member) →
    DirectoryMemberFields bind.replay.tables bind.replay.imported.deref member ∧
    bind.replay.directory.display.val[address.index]? = some member.display ∧
    bind.replay.directory.generated.val[address.index]? = some member.generated ∧
    bind.replay.directory.arities.val[address.index]? = some member.arity ∧
    bind.replay.directory.blocks.val[address.index]? = some ordinal ∧
    bind.addresses.val[address.index]? = some (member.digest, member.member)
  declarations : List (List env.Decl)
  declarationKeys : declarations.flatten.map (·.name) = bind.rows.declarations.val
  registered : List.Forall₂ (fun d members => members.map (·.name) = d.placed.map (·.key)) layout declarations
  reads : PayloadBlocksRead bind.replay.imported.deref bind.replay.needs.deref bind.rows bind.replay.directory
    0#usize 0#usize bind.replay.afterTerms bind.replay.termsTail declarations bind.replayed bind.replay.finalTail
  payloadFields : List.Forall₂ (PayloadFieldsRead bind.rows bind.replay.imported.deref)
    records.payload declarations.flatten
  blocks : List (ReplayBlock Nat)
  localBlocks : blocks = replayBlocks (artifactCells bind.replayed) sectionId epoch a.event.val 0 (layout.zip declarations)
  blockSizes : blocks.map (fun b => b.rows.length) = records.directory.map (fun b => b.members.length)
  prior : U32 → Option env.Decl
  preRows : EnvRows before.env prior
  delta : EnvRows after.env (installedByKey declarations.flatten prior)
  registry : InstalledTablesAt after module.index bind.rows bind.addresses
  priorRegistry : ∀ i ≠ module.index, moduleMapGet after.views.artifacts i = moduleMapGet before.views.artifacts i

/-- The locally placed row at an address has that address's actual reserved
key, display and member ordinal. -/
theorem ReceiverLocalAt.member_at {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (localAt : ReceiverLocalAt I a epoch) {address : RowAddress} {ordinal : U32} {member : DirectoryMemberRead}
    (found : localDirectoryMember localAt.sectionId localAt.layout address = some (ordinal, member)) :
    ∃ row ∈ localAt.blocks.flatMap (·.rows),
      row.address = address ∧ row.atReceiver = ⟨epoch, a.event.val, address.index⟩ ∧
      row.blockIndex = ordinal.val - 1 ∧ row.memberIndex = member.member.val ∧
      row.addressMember = ⟨digestAtReturn member.digest, member.member.val.toUInt32⟩ ∧
      row.key = member.key.val ∧ row.display = member.display.val ∧
      ∃ (native : env.Decl), localAt.declarations.flatten[address.index]? = some native ∧
        lookupDeclInMap localAt.after.env.decls member.key = Result.ok (some native) ∧
        row.installed = artifactRow native := by
  unfold localDirectoryMember at found
  split at found
  · rename_i selected
    have identified : RowAddress.mk localAt.sectionId .decl address.index = address := by
      cases address
      cases selected with
      | intro h₁ h₂ =>
        dsimp only at h₁ h₂
        subst_vars
        rfl
    rw [localAt.localBlocks]
    obtain ⟨row, present, addressAt, occurrence, blockIndex, memberIndex, content, key, display, native, nativeAt, named, read⟩ :=
      replay_blocks_member (cells := artifactCells localAt.bind.replayed) (sectionId := localAt.sectionId)
        (epoch := epoch) (event := a.event.val) localAt.registered localAt.aligned 0 found
    have distinct := localAt.declarationKeys.symm ▸ localAt.bind.replay.payload_prefix_fresh.2
    have installed := installedByKey_member (prior := localAt.prior) distinct (List.mem_of_getElem? nativeAt)
    refine ⟨row, present, by simpa only [Nat.zero_add, identified] using addressAt,
      by simpa only [Nat.zero_add] using occurrence, blockIndex, memberIndex, content,
      key, display, native, nativeAt, ?_, read⟩
    rw [← named, localAt.delta.map, installed]
  · cases found

/-- Every row built by `replayBlocks` carries the supplied `cells`. -/
theorem replayBlocks_row_cells (cells : Cells Nat) (sectionId : SectionId) (epoch event : Nat) :
    ∀ (start : Nat) (pairs : List (DirectoryBlockRead × List env.Decl)) (rr : ReplayRow Nat),
      rr ∈ (replayBlocks cells sectionId epoch event start pairs).flatMap (·.rows) →
      rr.cells = cells
  | _, [], _, h => by simp [replayBlocks] at h
  | start, (blk, rows) :: rest, rr, h => by
    simp only [replayBlocks, List.flatMap_cons, List.mem_append] at h
    rcases h with hHead | hTail
    · change rr ∈ List.zipWith (replayMember cells sectionId epoch event (blk.ordinal.val - 1) start)
        blk.placed rows at hHead
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hHead
      simp only [List.getElem_zipWith] at hEq
      rw [← hEq]
      rfl
    · exact replayBlocks_row_cells cells sectionId epoch event (start + blk.size.val) rest rr hTail

/-- Rows built by `replayBlocks` over an aligned directory have pairwise distinct `atReceiver`
placements, so `r₁.atReceiver = r₂.atReceiver` forces `r₁ = r₂`. -/
theorem replayBlocks_atReceiver_unique (cells : Cells Nat) (sectionId : SectionId)
    (epoch event : Nat) :
    ∀ (start : Nat) (pairs : List (DirectoryBlockRead × List env.Decl))
      (r₁ r₂ : ReplayRow Nat),
      (∀ p ∈ pairs, p.1.placed.length = p.1.size.val ∧
        p.1.placed.map (fun m => m.member.val) = List.range' 0 p.1.size.val) →
      r₁ ∈ (replayBlocks cells sectionId epoch event start pairs).flatMap (·.rows) →
      r₂ ∈ (replayBlocks cells sectionId epoch event start pairs).flatMap (·.rows) →
      r₁.atReceiver = r₂.atReceiver →
      r₁ = r₂ := by
  intro start pairs
  induction pairs generalizing start with
  | nil =>
    intro r₁ _ _ h₁; simp [replayBlocks] at h₁
  | cons hd tl ih =>
    rcases hd with ⟨blk, rows⟩
    intro r₁ r₂ hAligned h₁ h₂ hEq
    have hRange : ∀ r ∈ (replayBlock cells sectionId epoch event start blk rows).rows,
        start ≤ r.atReceiver.rowInBlock ∧ r.atReceiver.rowInBlock < start + blk.size.val := by
      intro r hr
      obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hr
      simp only [replayBlock, List.getElem_zipWith] at hAt
      have hiPl : i < blk.placed.length := by
        simp only [replayBlock, List.length_zipWith, Nat.lt_min] at hi; exact hi.1
      have hHead := (hAligned (blk, rows) (List.mem_cons_self ..)).2
      have hMemVal : (blk.placed[i]'hiPl).member.val = i := by
        have hGet := congrArg (fun xs : List Nat => xs[i]?) hHead
        have hiSz : i < (List.range' 0 blk.size.val).length := by
          rw [List.length_range', ← (hAligned (blk, rows) (List.mem_cons_self ..)).1]; exact hiPl
        rw [List.getElem?_map, List.getElem?_eq_getElem hiPl, Option.map_some,
          List.getElem?_eq_getElem hiSz, List.getElem_range', Nat.zero_add, Nat.one_mul] at hGet
        exact Option.some.inj hGet
      rw [← hAt]
      simp only [replayMember, hMemVal]
      have hLt : i < blk.size.val := (hAligned (blk, rows) (List.mem_cons_self ..)).1 ▸ hiPl
      omega
    have hTailGe : ∀ (s : Nat) (ps : List (DirectoryBlockRead × List env.Decl)) (r : ReplayRow Nat),
        r ∈ (replayBlocks cells sectionId epoch event s ps).flatMap (·.rows) →
        s ≤ r.atReceiver.rowInBlock := by
      intro s ps
      induction ps generalizing s with
      | nil => intro _ h; simp [replayBlocks] at h
      | cons p ps ih' =>
        intro r hr
        simp only [replayBlocks, List.flatMap_cons, List.mem_append] at hr
        rcases hr with hH | hT
        · obtain ⟨i, _, hAt⟩ := List.mem_iff_getElem.mp hH
          simp only [replayBlock, List.getElem_zipWith] at hAt
          rw [← hAt]; simp [replayMember]
        · have := ih' (s + p.1.size.val) r hT
          omega
    simp only [replayBlocks, List.flatMap_cons, List.mem_append] at h₁ h₂
    rcases h₁ with h₁H | h₁T <;> rcases h₂ with h₂H | h₂T
    · obtain ⟨i₁, hi₁, hAt₁⟩ := List.mem_iff_getElem.mp h₁H
      obtain ⟨i₂, hi₂, hAt₂⟩ := List.mem_iff_getElem.mp h₂H
      simp only [replayBlock, List.getElem_zipWith] at hAt₁ hAt₂
      have hi₁Pl : i₁ < blk.placed.length := by
        simp only [replayBlock, List.length_zipWith, Nat.lt_min] at hi₁; exact hi₁.1
      have hi₂Pl : i₂ < blk.placed.length := by
        simp only [replayBlock, List.length_zipWith, Nat.lt_min] at hi₂; exact hi₂.1
      have hHead := (hAligned (blk, rows) (List.mem_cons_self ..)).2
      have hMemVal : ∀ (i : Nat) (hi : i < blk.placed.length), (blk.placed[i]'hi).member.val = i := by
        intro i hi
        have hGet := congrArg (fun xs : List Nat => xs[i]?) hHead
        have hiSz : i < (List.range' 0 blk.size.val).length := by
          rw [List.length_range', ← (hAligned (blk, rows) (List.mem_cons_self ..)).1]; exact hi
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          List.getElem?_eq_getElem hiSz, List.getElem_range', Nat.zero_add, Nat.one_mul] at hGet
        exact Option.some.inj hGet
      have hIdx : i₁ = i₂ := by
        have hRow := congrArg Placement.rowInBlock hEq
        rw [← hAt₁, ← hAt₂] at hRow
        simp only [replayMember, hMemVal i₁ hi₁Pl, hMemVal i₂ hi₂Pl] at hRow
        omega
      subst hIdx
      rw [← hAt₁, ← hAt₂]
    · have := (hRange r₁ h₁H).2
      have := hTailGe (start + blk.size.val) tl r₂ h₂T
      have hRow := congrArg Placement.rowInBlock hEq
      omega
    · have := hTailGe (start + blk.size.val) tl r₁ h₁T
      have := (hRange r₂ h₂H).2
      have hRow := congrArg Placement.rowInBlock hEq
      omega
    · exact ih (start + blk.size.val) r₁ r₂
        (fun p hp => hAligned p (List.mem_cons_of_mem _ hp)) h₁T h₂T hEq

private theorem replay_blocks_payload_member {cells : Cells Nat} {sectionId : SectionId}
    {epoch event : Nat} {layout : List DirectoryBlockRead} {rows : List (List env.Decl)}
    (paired : List.Forall₂ (fun d members => members.map (·.name) = d.placed.map (·.key)) layout rows)
    {start : Nat} {block : ReplayBlock Nat}
    (inBlock : block ∈ replayBlocks cells sectionId epoch event start (layout.zip rows))
    {member : ReplayRow Nat} (inRows : member ∈ block.rows) :
    ∃ row ∈ rows.flatten, member.installed = artifactRow row := by
  induction paired generalizing start with
  | nil => simp [replayBlocks] at inBlock
  | @cons d members ds rs _ _ ih =>
    simp only [List.zip_cons_cons, replayBlocks, List.mem_cons] at inBlock
    rcases inBlock with rfl | later
    · change member ∈ List.zipWith _ d.placed members at inRows
      obtain ⟨i, bound, atMember⟩ := List.getElem_of_mem inRows
      have insideBoth : i < d.placed.length ∧ i < members.length := by
        simpa only [List.length_zipWith, Nat.lt_min] using bound
      have inside := insideBoth.2
      refine ⟨members[i], List.mem_append_left _ (List.getElem_mem (h := inside)), ?_⟩
      rw [← atMember, List.getElem_zipWith]
      rfl
    · obtain ⟨row, found, result⟩ := ih later
      exact ⟨row, List.mem_append_right members found, result⟩

private theorem DeclarationReads.member_call {block input group start index reader rows tail}
    (trace : DeclarationReads block input group start index reader rows tail)
    {row : env.Decl} (member : row ∈ rows) :
    ∃ index reader tail, block.declaration input reader group index = Result.ok (.Ok row, tail) := by
  induction trace with
  | nil => simp at member
  | cons read _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, _, _, read⟩
    · exact ih later

private theorem PayloadBlocksRead.member_call {imports needs rows directory index block input reader
    declarations output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader declarations output tail)
    {row : env.Decl} (member : row ∈ declarations.flatten) :
    ∃ physical input reader tail group index,
      (physical : parse.artifact.decls.BlockReader).declaration input reader group index = Result.ok (.Ok row, tail) := by
  induction trace with
  | nil => simp at member
  | cons _ _ _ _ read _ _ _ _ ih =>
    rcases List.mem_append.mp member with head | later
    · obtain ⟨index, cursor, tail, call⟩ := read.member_call head
      exact ⟨_, _, cursor, tail, _, index, call⟩
    · exact ih later

/-- Each decoded payload record at flattened index `i` matches the installed
declaration at that same index field by field, and resolves to that same row in
the returned receiver map. -/
theorem ReceiverLocalAt.payload_at {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (localAt : ReceiverLocalAt I a epoch) {i : Nat} {record : PayloadRec}
    (selected : localAt.records.payload[i]? = some record) :
    ∃ native : env.Decl,
      localAt.declarations.flatten[i]? = some native ∧
      PayloadFieldsRead localAt.bind.rows localAt.bind.replay.imported.deref record native ∧
      lookupDeclInMap localAt.after.env.decls native.name = Result.ok (some native) := by
  have hLen := localAt.payloadFields.length_eq
  obtain ⟨hLt, hRec⟩ := List.getElem?_eq_some_iff.mp selected
  have hDeclLt : i < localAt.declarations.flatten.length := hLen ▸ hLt
  refine ⟨localAt.declarations.flatten[i], List.getElem?_eq_getElem hDeclLt, ?_, ?_⟩
  · have hAt := List.forall₂_iff_get.mp localAt.payloadFields
    have hField := hAt.2 i hLt hDeclLt
    simpa only [List.get_eq_getElem, hRec] using hField
  · have distinct := localAt.declarationKeys.symm ▸ localAt.bind.replay.payload_prefix_fresh.2
    have installed := installedByKey_member (prior := localAt.prior) distinct
      (List.getElem_mem (h := hDeclLt))
    rw [localAt.delta.map, installed]

/-- Each row in a replay block carries the native declaration accepted by the
member's own decoder call. -/
theorem ReceiverLocalAt.member_payload {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (localAt : ReceiverLocalAt I a epoch) {block : ReplayBlock Nat} (inBlock : block ∈ localAt.blocks)
    {member : ReplayRow Nat} (inRows : member ∈ block.rows) :
    ∃ physical input reader tail group index row,
      (physical : parse.artifact.decls.BlockReader).declaration input reader group index = Result.ok (.Ok row, tail) ∧
      member.installed = artifactRow row := by
  rw [localAt.localBlocks] at inBlock
  obtain ⟨row, present, retained⟩ := replay_blocks_payload_member localAt.registered inBlock inRows
  obtain ⟨physical, input, reader, tail, group, index, call⟩ := localAt.reads.member_call present
  exact ⟨physical, input, reader, tail, group, index, row, call, retained⟩

/-- The receiving cut gets quotient safety from the directory member's
actual decoder, including when a block was read inside a masked import. -/
theorem ReceiverLocalAt.quotRowsSafe {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (localAt : ReceiverLocalAt I a epoch) {block : ReplayBlock Nat} (inBlock : block ∈ localAt.blocks) :
    QuotRowsSafe (ModuleItem.rows id (.replay block)) := by
  intro row found tag kind
  change row ∈ block.rows.filterMap (ReplayRow.placed id) at found
  obtain ⟨member, memberAt, placed⟩ := List.mem_filterMap.mp found
  unfold ReplayRow.placed at placed
  obtain ⟨decodedKey, _, rfl⟩ := Option.map_eq_some_iff.mp placed
  obtain ⟨_, _, _, _, _, _, native, read, nativeAt⟩ := localAt.member_payload inBlock memberAt
  have tagged : native.kind = .Quot tag := by
    change member.installed.kind = .quotient tag at kind
    rw [nativeAt] at kind
    cases named : native.kind <;> simp [artifactRow, rowV, kindV, kindIndex, named] at kind ⊢
    exact kind
  obtain ⟨_, safe, total, _⟩ := replayed_quotient_row_shape read tagged
  change decide member.installed.Safe = true
  rw [nativeAt]
  exact decide_eq_true ⟨safe, total⟩

/-- Assemble the local part of a receiver witness from the actual successful
import, using a single payload trace for the rows and their directory. -/
theorem receiver_local_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p) (epoch : Nat)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (reachable : ∀ before, a.before = some before →
      (∃ prior, EnvRows before.env prior) ∧ before.views.partial_definitions.val = []) :
    Nonempty (ReceiverLocalAt I a epoch) := by
  obtain ⟨before, after, module, fits, tag, atPre, atPost, argAt, tagAt, ⟨call⟩⟩ :=
    reader_binds_at_return run a
  obtain ⟨⟨prior, table⟩, unmasked⟩ := reachable before atPre
  obtain ⟨sectionId, layout, declarations, sectionAt, parsed, aligned, trace, names, sizes, layoutKeys, _, members⟩ :=
    call.reserved_payload_keys
  obtain ⟨installed, packed, registry⟩ := call.commit_payload_rows arc mapErr mapErrOk table unmasked trace names
  obtain ⟨records, decoded, _, _, _, _, _, _, _, _, observed, directory, _, _, _, _, readAt, _⟩ :=
    call.decoded_section
  have equal : observed.map DirectoryBlockRead.record = layout.map DirectoryBlockRead.record :=
    (Prod.mk.inj (Option.some.inj (readAt.symm.trans parsed))).1
  have directory := directory.trans equal
  have alignedPayload := directory_payload_align aligned sizes (names.trans layoutKeys)
  have payloadFields := call.payload_fields_of_trace decoded trace names
  let blocks := replayBlocks (artifactCells call.replayed) sectionId epoch a.event.val 0 (layout.zip declarations)
  refine ⟨⟨before, after, module, fits, tag, atPre, atPost, argAt, tagAt, call, records,
    by simpa only [abiBytes_roundtrip] using decoded, sectionId, sectionAt, layout, directory, aligned,
    layoutKeys, ?_, declarations, names, alignedPayload, trace, payloadFields, blocks, rfl, ?_, prior, table,
    installed, packed, registry⟩⟩
  · intro address ordinal member found
    obtain ⟨fields, _, display, generated, arity, blockIndex, content, _⟩ := members address ordinal member found
    exact ⟨fields, display, generated, arity, blockIndex, content⟩
  · rw [directory]
    have sizesAt := replay_blocks_lengths (cells := artifactCells call.replayed) (sectionId := sectionId)
      (epoch := epoch) (event := a.event.val) alignedPayload aligned 0
    rw [List.map_map]
    apply sizesAt.trans
    apply List.map_congr_left
    intro block found
    exact (aligned block found).1.symm

end Layered.Check.ModuleCodec
