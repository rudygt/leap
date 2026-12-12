import Layered.Check.ModuleManifest
import LeapRefinement.Models.Host

/-! # Successful section publication and acquisition binds -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)

namespace Layered.Check.ModuleCodec

structure RegistryBinds (before after : parse.Input) (cp : parse.transaction.Checkpoint)
    (arg : parse.artifact.Module) (tag : parse.artifact.manifest.Provenance)
    (hash : Array U8 32#usize) (imports : parse.artifact.ResolvedImports)
    (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec (Array U8 32#usize × U32)) where
  packed : parse.artifact.InstalledRows
  moduleName : alloc.sync.Arc Str
  registry : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)
  pack : parse.artifact.InstalledRows.from_owned before rows addresses.deref = Result.ok packed
  ownName : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from arg.name = Result.ok moduleName
  insert : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
    before.views.artifacts arg.index
    (alloc.sync.Arc.new ⟨moduleName, hash, arg.toolchain, tag, imports.direct, packed⟩) = Result.ok registry
  close : parse.artifact.Input.commit_artifact_checkpoint
    { before with views := { before.views with artifacts := registry } } cp = Result.ok (.Ok (), after)

structure WriterBinds {H : Type} (inst : parse.artifact.SectionHasher H) (hasher : H)
    (before after : parse.Input) (cp : parse.artifact.ModuleCheckpoint)
    (arg : parse.artifact.Module) (tag : parse.artifact.manifest.Provenance)
    (product : parse.artifact.Section) where
  imports : parse.artifact.ResolvedImports
  blocks : alloc.vec.Vec (alloc.vec.Vec U32)
  emptied : alloc.vec.Vec (alloc.vec.Vec U32)
  closed : parse.Input
  rows : parse.artifact.arena.Rows
  addresses : alloc.vec.Vec (Array U8 32#usize × U32)
  owns : parse.transaction.Input.owns_checkpoint before cp.module = Result.ok (.Ok ())
  toolchain : arg.toolchain = cp.toolchain
  resolve : parse.artifact.Input.artifact_commit_imports before arg = Result.ok (.Ok imports)
  take : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
    before.views.installed_blocks = Result.ok (blocks, emptied)
  closeModule : parse.artifact.Input.commit_artifact_checkpoint
    { before with views := { before.views with installed_blocks := emptied } } cp.module = Result.ok (.Ok (), closed)
  encode : parse.artifact.encode inst closed arg tag imports blocks.deref hasher =
    Result.ok (.Ok (product, rows, addresses))
  publish : RegistryBinds closed after cp.publication arg tag product.hash imports rows addresses

/-- The publication outputs are observed at their successful extracted binds. -/
theorem writer_binds {H : Type} {inst : parse.artifact.SectionHasher H} {hasher : H}
    {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section}
    (h : parse.artifact.Input.commit_hashed_artifact inst before cp arg tag hasher =
      Result.ok (.Ok product, after)) :
    Nonempty (WriterBinds inst hasher before after cp arg tag product) := by
  unfold parse.artifact.Input.commit_hashed_artifact at h
  obtain ⟨owns, hOwns, h⟩ := bind_eq_ok h
  cases owns with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    rw [u8_array_ne, bind_ok] at h
    by_cases hToolchain : arg.toolchain = cp.toolchain
    · rw [decide_eq_false (fun h => h hToolchain)] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨resolved, hResolve, h⟩ := bind_eq_ok h
      cases resolved with
      | Err _ =>
        obtain ⟨⟨rolled, _⟩, _, h⟩ := bind_eq_ok h
        cases rolled <;> cases Result.ok_injective h
      | Ok imports =>
        obtain ⟨⟨blocks, empty⟩, hTake, h⟩ := bind_eq_ok h
        obtain ⟨⟨close, closed⟩, hClose, h⟩ := bind_eq_ok h
        cases close with
        | Err _ =>
          obtain ⟨⟨rolled, _⟩, _, h⟩ := bind_eq_ok h
          cases rolled <;> cases Result.ok_injective h
        | Ok _ =>
          obtain ⟨encoded, hEncode, h⟩ := bind_eq_ok h
          cases encoded with
          | Err _ =>
            obtain ⟨⟨rolled, _⟩, _, h⟩ := bind_eq_ok h
            cases rolled <;> cases Result.ok_injective h
          | Ok payload =>
            obtain ⟨sec, rows, addresses⟩ := payload
            obtain ⟨packed, hPacked, h⟩ := bind_eq_ok h
            obtain ⟨moduleName, hName, h⟩ := bind_eq_ok h
            simp only [lift, bind_ok] at h
            obtain ⟨registry, hRegistry, h⟩ := bind_eq_ok h
            obtain ⟨⟨closedPub, final⟩, hPub, h⟩ := bind_eq_ok h
            cases closedPub with
            | Err _ => cases Result.ok_injective h
            | Ok _ =>
              obtain ⟨hSection, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              cases core.result.Result.Ok.inj hSection
              exact ⟨⟨imports, blocks, empty, closed, rows, addresses, hOwns, hToolchain, hResolve,
                hTake, hClose, hEncode, ⟨packed, moduleName, registry, hPacked, hName, hRegistry, hPub⟩⟩⟩
    · simp only [decide_eq_true hToolchain, ↓reduceIte] at h
      obtain ⟨⟨rolled, _⟩, _, h⟩ := bind_eq_ok h
      cases rolled with
      | Err _ => cases Result.ok_injective h
      | Ok _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h

/-- Exact loop invariant for `parse.artifact.replay_loop`: appends each imported `Installed.rows`
in slice order. -/
theorem replay_loop_spec
    (imports : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)) :
    ∀ (acc : alloc.vec.Vec parse.artifact.InstalledRows) (i : Usize)
      (out : alloc.vec.Vec parse.artifact.InstalledRows),
      parse.artifact.replay_loop imports acc i = Result.ok out →
      out.val = acc.val ++ (imports.val.drop i.val).map (fun a => (alloc.sync.Arc.deref a).rows) := by
  partial_induct parse.artifact.replay_loop
  intro loop ih acc i out h
  dsimp only at h
  by_cases hlt : i < alloc.vec.Vec.len imports
  · simp only [hlt, ↓reduceIte] at h
    have hltNat : i.val < imports.val.length := by
      have h1 : i.val < (alloc.vec.Vec.len imports).val := hlt
      have h2 : (alloc.vec.Vec.len imports).val = imports.val.length := by simp [alloc.vec.Vec.len]
      omega
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    let i1 := i.wrapping_add 1#usize
    have hrec := ih acc1 i1 out h
    have haEq : imports.val[i.val] = a := by
      rw [alloc.vec.Vec.index_slice_index] at ha
      unfold alloc.vec.Vec.index_usize at ha
      cases hg : imports.val[i.val]? with
      | none =>
        rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at ha
        exact absurd ha (by simp)
      | some y =>
        rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at ha
        cases Result.ok_injective ha
        exact Option.some.inj ((List.getElem?_eq_getElem hltNat).symm.trans hg)
    have hi1Val : i1.val = i.val + 1 :=
      usize_wrapping_succ_val i hltNat (by scalar_tac)
    have hacc1 : acc1.val = acc.val ++ [(alloc.sync.Arc.deref a).rows] := vec_push_val hpush
    rw [hrec, hacc1, hi1Val, List.append_assoc, List.singleton_append, ← haEq]
    congr 1
    rw [List.drop_eq_getElem_cons hltNat]
    rfl
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hge : imports.val.length ≤ i.val := by
      have h1 : ¬ (i.val < (alloc.vec.Vec.len imports).val) := hlt
      have h2 : (alloc.vec.Vec.len imports).val = imports.val.length := by simp [alloc.vec.Vec.len]
      omega
    rw [List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]

structure ReplayBinds (before after : parse.Input) (reader : parse.artifact.wire.Reader)
    (arg : parse.artifact.Module) (tag : parse.artifact.manifest.Provenance)
    (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec (Array U8 32#usize × U32)) where
  refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)
  imported : alloc.vec.Vec parse.artifact.InstalledRows
  initialRows : parse.artifact.arena.Rows
  tables : parse.artifact.arena.Rows
  dirRows : parse.artifact.arena.Rows
  directory : parse.artifact.decls.Directory
  needs : alloc.vec.Vec parse.artifact.arena.Needs
  literals : parse.artifact.arena.Needs
  refsTail : parse.artifact.wire.Reader
  tablesTail : parse.artifact.wire.Reader
  dirTail : parse.artifact.wire.Reader
  termsTail : parse.artifact.wire.Reader
  finalTail : parse.artifact.wire.Reader
  afterTables : parse.Input
  afterDir : parse.Input
  afterTerms : parse.Input
  readRefs : parse.artifact.manifest.read_references reader before arg = Result.ok (.Ok refs, refsTail)
  importedRows : imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows)
  init : parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = Result.ok initialRows
  readTables : parse.artifact.arena.read_tables before refsTail imported.deref initialRows =
    Result.ok (.Ok (), afterTables, tablesTail, tables)
  readDirectory : parse.artifact.decls.read_directory afterTables tablesTail imported.deref tables tag =
    Result.ok (.Ok directory, afterDir, dirTail, dirRows)
  readTerms : parse.artifact.arena.read_terms afterDir dirTail imported.deref dirRows
    directory.blocks.deref directory.arities.deref = Result.ok (.Ok (needs, literals), afterTerms, termsTail, rows)
  readBlocks : parse.artifact.decls.read_blocks afterTerms termsTail imported.deref rows directory
    needs.deref = Result.ok (.Ok (), after, finalTail)
  endReader : parse.artifact.wire.Reader.end finalTail = Result.ok (.Ok ())
  stringSupport : literals.string = true →
    parse.Input.literal_dependencies after (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok (.Ok ())
  natSupport : literals.string = false → literals.nat = true →
    parse.Input.literal_dependencies after (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok ())
  memberAddresses : addresses = directory.addresses

/-- A successful replay reads each grammar phase at the cursor returned by the preceding phase. -/
theorem replay_binds {before after : parse.Input} {reader : parse.artifact.wire.Reader}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (h : parse.artifact.replay before reader arg tag = Result.ok (.Ok (rows, addresses), after)) :
    Nonempty (ReplayBinds before after reader arg tag rows addresses) := by
  unfold parse.artifact.replay at h
  obtain ⟨⟨refsResult, refsTail⟩, hRefs, h⟩ := bind_eq_ok h
  cases refsResult with
  | Err _ => cases Result.ok_injective h
  | Ok refs =>
    obtain ⟨imported, hImported, h⟩ := bind_eq_ok h
    have order : imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows) := by
      simpa [alloc.vec.Vec.with_capacity] using
        replay_loop_spec refs (alloc.vec.Vec.with_capacity _ _) 0#usize imported hImported
    obtain ⟨init, hInit, h⟩ := bind_eq_ok h
    obtain ⟨⟨tableResult, afterTables, tablesTail, tables⟩, hTables, h⟩ := bind_eq_ok h
    cases tableResult with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨⟨dirResult, afterDir, dirTail, dirRows⟩, hDir, h⟩ := bind_eq_ok h
      cases dirResult with
      | Err _ => cases Result.ok_injective h
      | Ok dir =>
        obtain ⟨⟨termResult, afterTerms, termsTail, out⟩, hTerms, h⟩ := bind_eq_ok h
        cases termResult with
        | Err _ => cases Result.ok_injective h
        | Ok payload =>
          obtain ⟨needs, literals⟩ := payload
          obtain ⟨⟨blockResult, afterBlocks, finalTail⟩, hBlocks, h⟩ := bind_eq_ok h
          cases blockResult with
          | Err _ => cases Result.ok_injective h
          | Ok _ =>
            obtain ⟨endResult, hEnd, h⟩ := bind_eq_ok h
            cases endResult with
            | Err _ => cases Result.ok_injective h
            | Ok _ =>
              suffices
                (literals.string = true → parse.Input.literal_dependencies afterBlocks
                  (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok (.Ok ())) ∧
                (literals.string = false → literals.nat = true → parse.Input.literal_dependencies afterBlocks
                  (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok ())) ∧
                (out, dir.addresses) = (rows, addresses) ∧ afterBlocks = after by
                obtain ⟨hString, hNat, hRows, rfl⟩ := this
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRows
                exact ⟨⟨refs, imported, init, tables, dirRows, dir, needs, literals, refsTail,
                  tablesTail, dirTail, termsTail, finalTail, afterTables, afterDir, afterTerms,
                  hRefs, order, hInit, hTables, hDir, hTerms, hBlocks, hEnd, hString, hNat, rfl⟩⟩
              cases hString : literals.string
              · simp only [hString, Bool.false_eq_true, ↓reduceIte] at h
                cases hNat : literals.nat
                · simp only [hNat, Bool.false_eq_true, ↓reduceIte] at h
                  have returned := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨by simp, by simp, core.result.Result.Ok.inj returned.1, returned.2⟩
                · simp only [hNat, ↓reduceIte, lift, bind_ok] at h
                  obtain ⟨verdict, checked, h⟩ := bind_eq_ok h
                  cases verdict with
                  | Err _ => cases Result.ok_injective h
                  | Ok _ =>
                    have returned := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨by simp, fun _ _ => checked, core.result.Result.Ok.inj returned.1, returned.2⟩
              · simp only [hString, ↓reduceIte, lift, bind_ok] at h
                obtain ⟨verdict, checked, h⟩ := bind_eq_ok h
                cases verdict with
                | Err _ => cases Result.ok_injective h
                | Ok _ =>
                  have returned := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨fun _ => checked, by simp, core.result.Result.Ok.inj returned.1, returned.2⟩

structure ReaderBinds {H : Type} (inst : parse.artifact.SectionHasher H) (hasher : H)
    (before after : parse.Input) (arg : parse.artifact.Module) (bytes : Slice U8)
    (expected : Array U8 32#usize) (tag : parse.artifact.manifest.Provenance) where
  imports : parse.artifact.ResolvedImports
  start : parse.artifact.wire.Reader
  payload : parse.artifact.wire.Reader
  pair : parse.artifact.ModuleCheckpoint
  opened : parse.Input
  replayed : parse.Input
  closed : parse.Input
  rows : parse.artifact.arena.Rows
  addresses : alloc.vec.Vec (Array U8 32#usize × U32)
  hash : inst.hash hasher bytes = Result.ok expected
  resolve : parse.artifact.Module.resolve_imports arg before = Result.ok (.Ok imports)
  initReader : parse.artifact.wire.Reader.new bytes = Result.ok start
  manifest : parse.artifact.manifest.read start arg imports.modules.deref = Result.ok (.Ok tag, payload)
  openModule : parse.artifact.Input.open_module_artifact before arg imports = Result.ok (.Ok pair, opened)
  replay : ReplayBinds opened replayed payload arg tag rows addresses
  closeModule : parse.artifact.Input.commit_artifact_checkpoint replayed pair.module = Result.ok (.Ok (), closed)
  publish : RegistryBinds closed after pair.publication arg tag expected imports rows addresses

/-- A successful acquisition uses the actual bytes, opened module and final registry insertion. -/
theorem reader_binds {H : Type} {inst : parse.artifact.SectionHasher H} {hasher : H}
    {before after : parse.Input} {arg : parse.artifact.Module} {bytes : Slice U8}
    {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (h : parse.artifact.Input.import_hashed_artifact inst before arg bytes expected hasher =
      Result.ok (.Ok tag, after)) :
    Nonempty (ReaderBinds inst hasher before after arg bytes expected tag) := by
  unfold parse.artifact.Input.import_hashed_artifact at h
  obtain ⟨hash, hHash, h⟩ := bind_eq_ok h
  rw [u8_array_ne, bind_ok] at h
  by_cases hExpected : hash = expected
  · rw [decide_eq_false (fun h => h hExpected)] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨resolved, hResolve, h⟩ := bind_eq_ok h
    cases resolved with
    | Err _ => cases Result.ok_injective h
    | Ok imports =>
      obtain ⟨start, hStart, h⟩ := bind_eq_ok h
      obtain ⟨⟨manifest, payload⟩, hManifest, h⟩ := bind_eq_ok h
      cases manifest with
      | Err _ => cases Result.ok_injective h
      | Ok prov =>
        obtain ⟨⟨openResult, opened⟩, hOpen, h⟩ := bind_eq_ok h
        cases openResult with
        | Err _ => cases Result.ok_injective h
        | Ok pair =>
          obtain ⟨⟨replayResult, replayed⟩, hReplay, h⟩ := bind_eq_ok h
          cases replayResult with
          | Err _ =>
            obtain ⟨⟨rolled, _⟩, _, h⟩ := bind_eq_ok h
            cases rolled <;> cases Result.ok_injective h
          | Ok out =>
            obtain ⟨rows, addresses⟩ := out
            obtain ⟨⟨closeResult, closed⟩, hClose, h⟩ := bind_eq_ok h
            cases closeResult with
            | Err _ =>
              obtain ⟨⟨rolled, _⟩, _, h⟩ := bind_eq_ok h
              cases rolled <;> cases Result.ok_injective h
            | Ok _ =>
              obtain ⟨packed, hPacked, h⟩ := bind_eq_ok h
              obtain ⟨moduleName, hName, h⟩ := bind_eq_ok h
              simp only [lift, bind_ok] at h
              obtain ⟨registry, hRegistry, h⟩ := bind_eq_ok h
              obtain ⟨⟨pubResult, final⟩, hPub, h⟩ := bind_eq_ok h
              cases pubResult with
              | Err _ => cases Result.ok_injective h
              | Ok _ =>
                obtain ⟨hRet, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                cases core.result.Result.Ok.inj hRet
                obtain ⟨replay⟩ := replay_binds hReplay
                exact ⟨⟨imports, start, payload, pair, opened, replayed, closed, rows, addresses,
                  hExpected ▸ hHash, hResolve, hStart, hManifest, hOpen, replay, hClose,
                    ⟨packed, moduleName, registry, hPacked, hName, hRegistry, hPub⟩⟩⟩
  · simp only [decide_eq_true hExpected, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

open Leap.EndStatement.ModuleWire in
/-- The original acquisition bytes contain the manifest whose sparse vector feeds the replay tables. -/
theorem ReaderBinds.manifest_fields {H : Type}
    {inst : parse.artifact.SectionHasher H} {hasher : H} {before after : parse.Input}
    {arg : parse.artifact.Module} {bytes : Slice U8} {expected : Array U8 32#usize}
    {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (records : Manifest) (refs : List SparseRef),
      reads (do let hd ← readManifestPrefix; let sparse ← readVec 36 readDependency;
                pure { hd with sparse }) (bytes.val.map fun b => UInt8.ofNat b.val)
        records (remainingBytes call.replay.refsTail) ∧
      Leap.EndStatement.strToUTF8? arg.name = some records.name ∧
      records.toolchain.toArray = (arg.toolchain.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      records.tag = provenanceView tag ∧
      List.Forall₂ DirectRefAt call.imports.modules.deref.val records.direct ∧
      records.sparse = refs.map Prod.fst ∧
      call.replay.imported.val = refs.map (fun ref => (alloc.sync.Arc.deref ref.2.2).rows) ∧
      (refs.map (·.2.1)).Nodup ∧ ∀ ref ∈ refs, SparseRefAt call.opened arg.index arg.toolchain ref := by
  obtain ⟨manifest, prefixRead, nameRead, toolchain, provenance, _, direct⟩ := read_manifest_fields call.manifest
  obtain ⟨refs, sparse, installed, distinct, lookup⟩ := read_references_fields call.replay.readRefs
  have initialized := call.initReader
  change Result.ok {remaining := bytes} = Result.ok call.start at initialized
  have startBytes := congrArg remainingBytes (Result.ok_injective initialized)
  change bytes.val.map (fun b => UInt8.ofNat b.val) = remainingBytes call.start at startBytes
  have imported : call.replay.imported.val = refs.map (fun ref => (alloc.sync.Arc.deref ref.2.2).rows) := by
    rw [call.replay.importedRows, installed, List.map_map]
    rfl
  refine ⟨{ manifest with sparse := refs.map Prod.fst }, refs, ?_, nameRead, toolchain,
    provenance, direct, rfl, imported, distinct, lookup⟩
  simp only [reads] at prefixRead sparse ⊢
  simp only [startBytes, Bind.bind, StateT.bind, prefixRead, Option.bind_some, sparse]
  rfl

end Layered.Check.ModuleCodec
