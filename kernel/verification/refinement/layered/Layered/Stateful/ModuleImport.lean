import Layered.Stateful.Module

/-!
# Milestone 6 artifact reader simulation statements (`Layered.Stateful.ModuleImport`)

Artifact reader lemmas R2–R9, `import_open_module_artifact_sim`, `import_hashed_artifact_sim`,
`import_realizes`, and `import_module_artifact_sim` (`stateful-layer-m6.md` §5.2 R), complementing
the four signed reader leaves (`import_manifest_read_sim`, `import_check_relocation_sim`,
`import_read_level_sim`, `import_read_child_sim`) in `Layered.Stateful.Module`.
-/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.SessionTheory Leap.Refinement.Terms
open Layered.Sim Layered.Check Layered.Session

/-! ### Reader helpers R2–R8 (`manifest`, `arena`, `decls`) -/

/-- Model-level open-import invariant for `openModuleArtifactDraw` → `replay` → `rollback_module_artifact`:
`k` is obtained from a valid (`KM.Inv`) pre-open state `k₀` (which may be either a regular session
input or an import root, since `open_module_artifact` does not call `ensure_publishes`) by flushing
`k₀`, pushing the paired `(modInner, modOuter)` checkpoints, and entering `M`'s module view.
Holding `KM.Inv` on `k₀` rather than `k` avoids `KM.Inv.rootNoModMarks` on root importers. -/
def OpenImportInv (k₀ k : Model.KM) (M : Model.ModuleArg) : Prop :=
  Model.KM.Inv k₀ ∧
  k₀.failed = false ∧ k₀.view = none ∧ Model.NoUnowned k₀ ∧
  k₀.nativeNameOf M.index = some M.name ∧ k₀.artifactOf M.index = none ∧
  k₀.toK.FlushOK ∧
  k = { k₀.flushed with
    view := some ⟨M.index, Model.closureOf k₀ M, false⟩
    masked := Model.maskOf k₀.flushed M.partialAxioms
    marks :=
      { len := k₀.entries.length, kind := .modInner, view := k₀.view, masked := k₀.masked } ::
      { len := k₀.entries.length, kind := .modOuter, view := k₀.view, masked := k₀.masked } ::
      k₀.marks }

/-- Reader helper R2 (`manifest.read_references`, `artifact/manifest.rs:85-130`): consumes the sparse
referenced-module vector (`ModuleWire.readVec 36 ModuleWire.readDependency`), verifying distinctness
(`Nodup`), closure membership (`closureOf' k (M.imports.map Prod.fst)`), and matching installed
name, toolchain, and hash (`RefsInstalled`). Takes `OpenImportInv k₀ k M` (valid on both session
and root importers, supplying `KM.Inv k₀` and `M`'s open view/closure). -/
theorem import_manifest_references_sim {s : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd rd' : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (hcall : parse.artifact.manifest.read_references rd s rawMod = .ok (.Ok refs, rd')) :
    ∃ sparse,
      ModuleWire.readVec 36 ModuleWire.readDependency (bytesOfU8List rd.remaining.val) =
        some (sparse, bytesOfU8List rd'.remaining.val) ∧
      (sparse.map Prod.fst).Nodup ∧
      List.Forall₂
        (fun art pair =>
          ∃ (idx32 : U32) (idx : Model.ModIdx) (mArt : Model.Installed),
            UInt32.ofNat idx32.val = idx ∧
            lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
            idx ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
            k.artifactOf idx = some mArt ∧
            strToUTF8? art.«name» = some pair.1 ∧
            digestOfArray art.hash = pair.2 ∧
            mArt.name = pair.1 ∧ mArt.hash = pair.2 ∧ mArt.toolchain = M.toolchain)
        refs.val sparse := by
  sorry

/-- Reader helper R3 (`tables_read`, `arena.read_tables`, `artifact/arena.rs:444-508`): on fresh
empty `arows` tables over a writer-shaped wire prefix (`decodeNameTable = some decNames` and
`decodeLevelTable = some decLevels`, which pin all table references to `SELF_SLOT`), consumes the
name and level tables from `rd` and interns them into `s`, preserving `ArenasExtend` and
`RepPacked` with in-bounds handles denoting `decNames` and `decLevels`. -/
theorem import_read_tables_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {nRecs : List ModuleWire.NameRec} {lRecs : List ModuleWire.LevelRec}
    {rest : List UInt8}
    {decNames : Array Model.Name} {decLevels : Array Model.ULevel}
    (hp : RepPacked s rows)
    (hempty : arows.names.val = [] ∧ arows.levels.val = [] ∧ arows.level_parameters.val = [])
    (hwire : (do
      let (ns, rest₁) ← ModuleWire.readVec 1 ModuleWire.readName (bytesOfU8List rd.remaining.val)
      let (ls, rest₂) ← ModuleWire.readVec 1 ModuleWire.readLevel rest₁
      pure ((ns, ls), rest₂)) = some ((nRecs, lRecs), rest))
    (hdecN : Model.decodeNameTable nRecs = some decNames)
    (hdecL : Model.decodeLevelTable decNames lRecs = some decLevels)
    (hcall : parse.artifact.arena.read_tables s rd imported arows = .ok (.Ok (), s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    (∀ k : Model.KM, RepViews s k rows → RepViews s' k rows) ∧
    s'.views = s.views ∧
    arows'.declarations = arows.declarations ∧ arows'.terms = arows.terms ∧
    bytesOfU8List rd'.remaining.val = rest ∧
    List.Forall₂ (DenotesName s') arows'.names.val decNames.toList ∧
    List.Forall₂ (DenotesLevel s') arows'.levels.val decLevels.toList ∧
    (∀ h ∈ arows'.names.val, h.val < arenaLen s'.env.names) ∧
    (∀ h ∈ arows'.levels.val, h.val < arenaLen s'.t.u.levels) := by
  sorry

/-- The tag consumed by Group.read for each wire directory group. -/
def directoryGroup : ModuleWire.BlockGroup → parse.artifact.decls.Group
  | .single => .Single
  | .inductive => .Inductive
  | .unsafe => .Unsafe
  | .partial => .Partial
  | .bootstrapInductive => .BootstrapInductive

/-- Block addresses pair the wire digest with a zero-based index local to that block. -/
def BlockAddressesAt (addresses : List (Array Std.U8 32#usize × U32)) (off : Nat)
    (blk : ModuleWire.DirBlock) : Prop :=
  ∀ j < blk.members.length, ∃ hash i, addresses[off + j]? = some (hash, i) ∧
    digestOfArray hash = blk.digest ∧ i.val = j

/-- The entries appended by one successful directory read. Display rows use the same local
name table and imported tables as the physical reader. -/
def DirectoryBlockAt (dir : parse.artifact.decls.Directory) (groupIdx off blockNo : Nat)
    (arows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (blk : ModuleWire.DirBlock) : Prop :=
  dir.groups.val[groupIdx]? = some (directoryGroup blk.group) ∧
  BlockAddressesAt dir.addresses.val off blk ∧
  ∀ j dm, blk.members[j]? = some dm →
    ∃ (wr : parse.artifact.wire.Row) (h b : U32) (a : Usize),
      wr.slot.val = dm.display.slot.toNat ∧ wr.index.val = dm.display.index.toNat ∧
      parse.artifact.arena.resolve wr arows imported .Names = .ok (.Ok h) ∧
      dir.display.val[off + j]? = some h ∧ dir.generated.val[off + j]? = some dm.parent.isSome ∧
      dir.blocks.val[off + j]? = some b ∧ b.val = blockNo ∧
      dir.arities.val[off + j]? = some a ∧ a.val = dm.arity

/-- Reader helper R4b (`Directory.read_block`, `artifact/decls.rs:299-362`): consumes one
`ModuleWire.readDirBlock` from `rd`, appending one group/size entry to `dir` and
`blk.members.length` fresh, duplicate-free, in-bounds handles to `arows.declarations` (extending
the existing prefix), preserving `ArenasExtend` and `RepPacked`. -/
theorem import_directory_read_block_sim {dir dir' : parse.artifact.decls.Directory}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {res res' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {blkIdx : U32} {prov : parse.artifact.manifest.Provenance}
    (hp : RepPacked s rows)
    (hdirAlign : dir.display.val.length = arows.declarations.val.length ∧
      dir.generated.val.length = arows.declarations.val.length ∧
      dir.blocks.val.length = arows.declarations.val.length ∧
      dir.arities.val.length = arows.declarations.val.length ∧
      dir.addresses.val.length = arows.declarations.val.length)
    (hlocal : ∀ n h, lookupModU32 s.views.«local» n = .ok (some h) →
      n.val < arenaLen s.env.names ∧ h.val < arenaLen s.env.names ∧
      ∀ dn, DenotesName s n dn → ∃ hn, DenotesName s h hn ∧ ViewNamePlacement dn hn)
    (hminted : ∀ c disp, lookupModU32 s.views.minted c = .ok (some disp) →
      c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
      ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ ViewNamePlacement dn cn)
    (hcall : parse.artifact.decls.Directory.read_block dir s rd imported arows res blkIdx prov =
      .ok (.Ok (), dir', s', rd', arows', res')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    ∃ blk : ModuleWire.DirBlock,
      ModuleWire.readDirBlock (wireProvenanceOfRaw prov) (bytesOfU8List rd.remaining.val) =
        some (blk, bytesOfU8List rd'.remaining.val) ∧
      DirectoryBlockAt dir' dir.groups.val.length arows.declarations.val.length blkIdx.val arows imported blk ∧
      dir'.groups.val.take dir.groups.val.length = dir.groups.val ∧
      dir'.groups.val.length = dir.groups.val.length + 1 ∧
      dir'.sizes.val.take dir.sizes.val.length = dir.sizes.val ∧
      dir'.sizes.val.length = dir.sizes.val.length + 1 ∧
      (∃ sz, dir'.sizes.val.getLast? = some sz ∧ sz.val = blk.members.length) ∧
      dir'.addresses.val.take dir.addresses.val.length = dir.addresses.val ∧
      dir'.addresses.val.length = dir.addresses.val.length + blk.members.length ∧
      dir'.display.val.take dir.display.val.length = dir.display.val ∧
      dir'.display.val.length = dir.display.val.length + blk.members.length ∧
      dir'.generated.val.take dir.generated.val.length = dir.generated.val ∧
      dir'.generated.val.length = dir.generated.val.length + blk.members.length ∧
      dir'.blocks.val.take dir.blocks.val.length = dir.blocks.val ∧
      dir'.blocks.val.length = dir.blocks.val.length + blk.members.length ∧
      dir'.arities.val.take dir.arities.val.length = dir.arities.val ∧
      dir'.arities.val.length = dir.arities.val.length + blk.members.length ∧
      arows'.declarations.val.take arows.declarations.val.length = arows.declarations.val ∧
      arows'.declarations.val.length = arows.declarations.val.length + blk.members.length ∧
      (arows'.declarations.val.drop arows.declarations.val.length).Nodup ∧
      (∀ h ∈ arows'.declarations.val.drop arows.declarations.val.length,
        h.val < arenaLen s'.env.names ∧ rows h = none) ∧
      arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
      arows'.level_parameters = arows.level_parameters ∧ arows'.terms = arows.terms ∧
      (∀ n h, lookupModU32 s'.views.«local» n = .ok (some h) →
        n.val < arenaLen s'.env.names ∧ h.val < arenaLen s'.env.names ∧
        ∀ dn, DenotesName s' n dn → ∃ hn, DenotesName s' h hn ∧ ViewNamePlacement dn hn) ∧
      (∀ c disp, lookupModU32 s'.views.minted c = .ok (some disp) →
        c.val < arenaLen s'.env.names ∧ disp.val < arenaLen s'.env.names ∧
        ∃ cn dn, DenotesName s' c cn ∧ DenotesName s' disp dn ∧ ViewNamePlacement dn cn) ∧
      (∀ h, Layered.Check.SetMem res' h ↔ Layered.Check.SetMem res h ∨
        h ∈ arows'.declarations.val.drop arows.declarations.val.length) ∧
      (∀ h ∈ arows'.declarations.val.drop arows.declarations.val.length,
        ¬ Layered.Check.SetMem res h) ∧
      (∀ (decNames : Array Model.Name),
        List.Forall₂ (DenotesName s) arows.names.val decNames.toList →
        (∀ dm ∈ blk.members, (Model.lookupSelf decNames dm.display).isSome) →
        let off := arows.declarations.val.length
        ∀ (j : Nat) (dm : ModuleWire.DirMember) (disp : Model.Name),
          blk.members[j]? = some dm →
          Model.lookupSelf decNames dm.display = some disp →
          ∃ h actual,
            arows'.declarations.val[off + j]? = some h ∧
            DenotesName s' h actual ∧
            ViewNamePlacement disp actual ∧
            (∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn actual) ∧
            ((disp ∈ Model.fixedNames → actual = disp) ∧
             (disp ∉ Model.fixedNames → actual ∉ Model.fixedNames)) ∧
            ∀ p, dm.parent = some p →
              p < j ∧
              ∃ (pm : ModuleWire.DirMember) (pdisp pactual : Model.Name) (ph : U32) (suffix : String),
                blk.members[p]? = some pm ∧
                Model.lookupSelf decNames pm.display = some pdisp ∧
                arows'.declarations.val[off + p]? = some ph ∧
                DenotesName s' ph pactual ∧
                disp = .str pdisp suffix ∧
                actual = .str pactual suffix) := by
  sorry

/-- Reader helper R4 (`directory_read`, `decls.read_directory`, `artifact/decls.rs:265-296`):
on empty `arows.declarations`, consumes `ModuleWire.readVec 37 (ModuleWire.readDirBlock tag)` from
`rd`, populating `dir` (`groups`/`sizes`/`addresses` matching `dirBlocks`) and allocating fresh,
duplicate-free, in-bounds declaration handles in `arows'.declarations` whose denoted names `ν`
satisfy `FixedPreserving`, `RecSuffixPreserving`, and non-copy of `fixedNames` whenever all
directory display references resolve in `decNames` (`SELF_SLOT`). -/
theorem import_read_directory_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {k₀ k : Model.KM} {M : Model.ModuleArg}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows} {prov : parse.artifact.manifest.Provenance}
    {dir : parse.artifact.decls.Directory} {decNames : Array Model.Name}
    (hp : RepPacked s rows) (hviews : RepViews s k rows) (hinv : OpenImportInv k₀ k M)
    (hempty : arows.declarations.val = [])
    (hnames : List.Forall₂ (DenotesName s) arows.names.val decNames.toList)
    (hcall : parse.artifact.decls.read_directory s rd imported arows prov =
      .ok (.Ok dir, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.terms = arows.terms ∧
    ∃ dirBlocks : List ModuleWire.DirBlock,
      ModuleWire.readVec 37 (ModuleWire.readDirBlock (wireProvenanceOfRaw prov))
        (bytesOfU8List rd.remaining.val) =
        some (dirBlocks, bytesOfU8List rd'.remaining.val) ∧
      (∀ b blk, dirBlocks[b]? = some blk →
        DirectoryBlockAt dir b ((dirBlocks.take b).map (·.members.length)).sum (b + 1)
          arows imported blk) ∧
      dir.display.val.length = arows'.declarations.val.length ∧
      dir.generated.val.length = arows'.declarations.val.length ∧
      dir.blocks.val.length = arows'.declarations.val.length ∧
      dir.arities.val.length = arows'.declarations.val.length ∧
      dir.groups.val.length = dirBlocks.length ∧
      dir.sizes.val.length = dirBlocks.length ∧
      List.Forall₂ (fun sz blk => sz.val = blk.members.length) dir.sizes.val dirBlocks ∧
      dir.addresses.val.length = arows'.declarations.val.length ∧
      arows'.declarations.val.length = (dirBlocks.map (·.members.length)).sum ∧
      arows'.declarations.val.Nodup ∧
      (∀ h ∈ arows'.declarations.val, h.val < arenaLen s'.env.names ∧ rows h = none) ∧
      ∃ ν : Nat → Model.Name,
        (∀ i h, arows'.declarations.val[i]? = some h → DenotesName s' h (ν i)) ∧
        (∀ i j, i < arows'.declarations.val.length → j < arows'.declarations.val.length →
          ν i = ν j → i = j) ∧
        (∀ i, i < arows'.declarations.val.length →
          ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn (ν i)) ∧
        ((∀ blk ∈ dirBlocks, ∀ dm ∈ blk.members, (Model.lookupSelf decNames dm.display).isSome) →
          ∀ (bIdx : Nat) (blk : ModuleWire.DirBlock), dirBlocks[bIdx]? = some blk →
            let off := ((dirBlocks.take bIdx).map (·.members.length)).sum
            ∀ (j : Nat) (dm : ModuleWire.DirMember) (disp : Model.Name),
              blk.members[j]? = some dm →
              Model.lookupSelf decNames dm.display = some disp →
              ((disp ∈ Model.fixedNames → ν (off + j) = disp) ∧
               (disp ∉ Model.fixedNames → ν (off + j) ∉ Model.fixedNames)) ∧
              ∀ p, dm.parent = some p →
                p < j ∧
                ∃ (pm : ModuleWire.DirMember) (pdisp : Model.Name) (suffix : String),
                  blk.members[p]? = some pm ∧
                  Model.lookupSelf decNames pm.display = some pdisp ∧
                  disp = .str pdisp suffix ∧
                  ν (off + j) = .str (ν (off + p)) suffix) := by
  sorry

/-- Reader helper R5 (`terms_read`, `arena.read_terms`, `artifact/arena.rs:552-645`): on empty
`arows.terms` over a writer-shaped wire table (`decodeTermTable decLevels tRecs = some decTerms`,
pinning level and child references to `SELF_SLOT`), consumes `ModuleWire.readVec 1 readTerm` from
`rd` and builds `arows'.terms` with in-bounds handles denoting `decTerms` instantiated at
`(ν, deps)`, preserving `ArenasExtend` and `RepPacked`. -/
theorem import_read_terms_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {declBlocks : Slice U32} {declArities : Slice Usize}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs}
    {tRecs : List ModuleWire.TermRec} {rest : List UInt8}
    {decLevels : Array Model.ULevel} {decTerms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (hp : RepPacked s rows)
    (hempty : arows.terms.val = [])
    (hlevels : List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList)
    (hdecls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName s h (deps slot i.val))
    (hwire : ModuleWire.readVec 1 ModuleWire.readTerm (bytesOfU8List rd.remaining.val) =
      some (tRecs, rest))
    (hdecT : Model.decodeTermTable decLevels tRecs = some decTerms)
    (hcall : parse.artifact.arena.read_terms s rd imported arows declBlocks declArities =
      .ok (.Ok needs, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.declarations = arows.declarations ∧
    bytesOfU8List rd'.remaining.val = rest ∧
    List.Forall₂ (fun h st => DenotesTerm s' h (st.inst ν deps))
      arows'.terms.val decTerms.toList ∧
    ∀ h ∈ arows'.terms.val, h.val < termLen s'.t.scope := by
  sorry

/-- Reader helper R6 (`links_valid`, `decls.validate_inductive_links`, `artifact/decls.rs:767-884`):
on duplicate-free block declarations, read-only verification that every member is an inductive
former, constructor, or recursor, every constructor matches a former in `decls` with the same
`params` and appears in its `ctors`, and every recursor targets a former in `decls` or visible via
`parse.views.Input.get_dependency` (supporting nested inductives). -/
theorem import_validate_inductive_links_sim {s : parse.Input} {decls : Slice env.Decl}
    (hnodup : (decls.val.map (·.«name»)).Nodup)
    (hcall : parse.artifact.decls.validate_inductive_links s decls = .ok (.Ok ())) :
    ∀ d ∈ decls.val,
      match d.kind with
      | .Inductive _ _ _ _ _ _ _ _ _ => True
      | .Constructor ind params _ =>
          ∃ f ∈ decls.val, f.«name» = ind ∧
            ∃ ni ctors rec refl nst all r i,
              f.kind = .Inductive params ni ctors rec refl nst all r i ∧
              d.«name» ∈ ctors.val
      | .Recursor _ _ _ _ _ _ ind =>
          (∃ f ∈ decls.val, f.«name» = ind ∧
            ∃ np ni ctors rec refl nst all r i,
              f.kind = .Inductive np ni ctors rec refl nst all r i) ∨
          (∃ f, parse.views.Input.get_dependency s ind = .ok (.Ok f) ∧
            ∃ np ni ctors rec refl nst all r i,
              f.kind = .Inductive np ni ctors rec refl nst all r i)
      | _ => False := by
  sorry

/-- Reader helper R7a (`BlockReader.declaration`, `artifact/decls.rs:435-555`): over a writer-shaped
payload (`decodeRow decNames decLevels decTerms dm pl = some sr`) with denoted and in-bounds rows
and imported declarations (`hdeps`), consumes `pl` from `rd` without mutating `s`, producing `d`
with `DeclHandlesIn s.t d` whose denotation matches `sr.inst ν deps idx.val`. -/
theorem import_block_reader_declaration_sim {br : parse.artifact.decls.BlockReader}
    {s : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {idx : Usize} {d : env.Decl}
    {decNames : Array Model.Name} {decLevels : Array Model.ULevel} {decTerms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {dm : ModuleWire.DirMember} {pl : ModuleWire.PayloadRec} {rest : List UInt8}
    {sr : Model.SRow}
    (hp : RepPacked s rows)
    (hnames : List.Forall₂ (DenotesName s) br.rows.names.val decNames.toList)
    (hlevels : List.Forall₂ (DenotesLevel s) br.rows.levels.val decLevels.toList)
    (hterms : List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
      br.rows.terms.val decTerms.toList)
    (hdecls : ∀ i h, br.rows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName s h (deps slot i.val))
    (hbounds : (∀ h ∈ br.rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ br.rows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hwire : ModuleWire.readPayload (bytesOfU8List rd.remaining.val) = some (pl, rest))
    (hdec : Model.decodeRow decNames decLevels decTerms dm pl = some sr)
    (hcall : parse.artifact.decls.BlockReader.declaration br s rd grp idx = .ok (.Ok d, rd')) :
    bytesOfU8List rd'.remaining.val = rest ∧
    DeclHandlesIn s.t d ∧
    DenotesRow s d (sr.inst ν deps idx.val) := by
  sorry

/-- Reader helper R7 (`BlockReader.read_block`, `artifact/decls.rs:640-760`): with in-bounds handle
tables (`hbounds`), consumes `size.val` `ModuleWire.readPayload` records from `rd`, runs
`mutual_definitions` recheck on `Group.Partial` when `has_partial_axioms`,
`validate_inductive_links` on `Group.Inductive`, and `quotient::check_replayed` on `Group.Single`
`.Quot`, installs those `size.val` rows into `rows'` (leaving existing rows unchanged), and
registers them in `s'.views`. -/
theorem import_read_block_sim {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {size start : Usize}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ br.rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ br.rows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hcall : parse.artifact.decls.BlockReader.read_block br s rd grp size start =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ ∃ j < size.val, br.rows.declarations.val[start.val + j]? = some h) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany size.val ModuleWire.readPayload (bytesOfU8List rd.remaining.val) =
            some (pls, bytesOfU8List rd'.remaining.val) ∧
          (∀ j < size.val, ∃ h d,
            br.rows.declarations.val[start.val + j]? = some h ∧ rows' h = some d) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) br.rows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) br.rows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              br.rows.terms.val decTerms.toList →
            (∀ i h, br.rows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              br.imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (j : Nat) dm pl sr, j < size.val → pls[j]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, br.rows.declarations.val[start.val + j]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps (start.val + j)))) := by
  sorry

/-- Reader helper R8 (`blocks_read`, `decls.read_blocks`, `artifact/decls.rs:610-638`): with
in-bounds handle tables (`hbounds`) and directory group/size alignment (`hdirLen`), chains
`import_read_block_sim` over every block in `dir`, preserving `RepPacked` on both `Ok` and `Err`,
and on `Ok` consuming all `(dir.sizes.val.map (·.val)).sum` `ModuleWire.readPayload` records from
`rd` and installing every declaration of `arows.declarations` with its decoded `DenotesRow`. -/
theorem import_read_blocks_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ arows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ arows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hdirLen : dir.groups.val.length = dir.sizes.val.length ∧
      (dir.sizes.val.map (·.val)).sum = arows.declarations.val.length)
    (hcall : parse.artifact.decls.read_blocks s rd imported arows dir needs =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ h ∈ arows.declarations.val) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany ((dir.sizes.val.map (·.val)).sum) ModuleWire.readPayload
            (bytesOfU8List rd.remaining.val) =
            some (pls, bytesOfU8List rd'.remaining.val) ∧
          (∀ h ∈ arows.declarations.val, (rows' h).isSome) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) arows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              arows.terms.val decTerms.toList →
            (∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (i : Nat) dm pl sr, i < arows.declarations.val.length → pls[i]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, arows.declarations.val[i]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps i))) := by
  sorry

/-! ### Top-level artifact import chain (R9, R9a, R9b, R, full `import_module_artifact_sim`) -/

/-- Reader helper R9 (`parse.artifact.replay`, `artifact/mod.rs:503-537`): semantic decoder on `.Ok`
for the post-manifest wire suffix of a writer-shaped section `σ` inside an open module view for `M`
(taking `OpenImportInv k₀ k M` established by `import_open_module_artifact_sim`, valid on both
session and root importers): establishes `RefsInstalled`, `Realized`, non-copy of `fixedNames`,
exact row denotations (`DenotesRow`) and converse row-origin frame for every installed row of `new`,
and declaration/address alignment for `register_installed`. -/
theorem import_replay_sim {s s' : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {arows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {σ : Model.ASection} {manifestPrefix : List UInt8}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (henc : Model.Encodes σ (manifestPrefix ++ bytesOfU8List rd.remaining.val))
    (hpre : ∃ hd,
      ModuleWire.readManifestPrefix (manifestPrefix ++ bytesOfU8List rd.remaining.val) =
        some (hd, bytesOfU8List rd.remaining.val) ∧
      hd.name = M.name ∧ hd.toolchain = M.toolchain ∧
      List.Forall₂
        (fun imp pair =>
          ∃ art, k.artifactOf imp.1 = some art ∧
            art.name = pair.1 ∧ art.hash = pair.2 ∧ art.hash = imp.2 ∧
            art.toolchain = M.toolchain)
        M.imports hd.direct)
    (hprov : provenanceOfRaw prov = σ.provenance)
    (hcall : parse.artifact.replay s rd rawMod prov = .ok (.Ok (arows, addrs), s')) :
    ArenasExtend s s' ∧
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (rows' : U32 → Option env.Decl),
      RepPacked s' rows' ∧
      (∀ h raw, g.rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw → g.rows h = some raw ∨ h ∈ arows.declarations.val) ∧
      Model.RefsInstalled k M σ ∧ Model.Realized k M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      (∀ e ∈ new, ∀ r ∈ e.rows,
        ∃ h d, DenotesName s' h r.name ∧ rows' h = some d ∧ DenotesRow s' d r) ∧
      arows.declarations.val.length = (new.flatMap (·.wireRows)).length ∧
      (∃ recs, ModuleWire.decodeSection (manifestPrefix ++ bytesOfU8List rd.remaining.val) = some recs ∧
        ∀ b blk, recs.directory[b]? = some blk →
          BlockAddressesAt addrs.val ((recs.directory.take b).map (·.members.length)).sum blk) ∧
      addrs.val.length = arows.declarations.val.length ∧
      (∀ i h, arows.declarations.val[i]? = some h →
        DenotesName s' h (ν i) ∧ (rows' h).isSome) := by
  sorry

/-- Wire-independent failure frame for `parse.artifact.replay` (arbitrary bytes, no `Encodes`
premise): on `.Err`, preserves `ArenasExtend`, the open checkpoint transaction, the untouched
native-module registry (`native_modules`, `native_indices`), physical `RepPacked`, saved
checkpoint marks (`RepMarksM`), and `RepCachesFailed`, without requiring full `RepM` on
uncertified partially installed rows. -/
theorem import_replay_err_frame {s s' : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {err : error_ast.Error error.Diagnostic}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (hcall : parse.artifact.replay s rd rawMod prov = .ok (.Err err, s')) :
    ArenasExtend s s' ∧
    s'.transaction = s.transaction ∧
    s'.views.native_modules = s.views.native_modules ∧
    s'.views.native_indices = s.views.native_indices ∧
    ∃ rows',
      RepPacked s' rows' ∧
      RepMarksM s' k { g with rows := rows' } ctr ∧
      RepCachesFailed s' := by
  sorry

/-- Wire-independent open → failed replay → rollback recovery (`artifact/mod.rs:344-354`, arbitrary
bytes, both session and root importers): anchored directly to a represented pre-open state
`RepM s₀ k₀ g₀ ctr` with `Model.KM.Inv k₀`, opening the paired `(publication, module)` checkpoints
via `openModuleArtifactDraw`, failing in `parse.artifact.replay` on arbitrary wire bytes, and
invoking `rollback_module_artifact` always succeeds (`r = .Ok ()`), preserves all arenas of `s₀`
(`ArenasExtend s₀ s'`), and restores unpoisoned `RepM s' k₀.flushed g₀ ctr'` (with `ctr ≤ ctr'`). -/
theorem import_open_replay_err_rollback_sim {draw₁ draw₂ : Option U64}
    {s₀ sOpen sErr s' : parse.Input} {k₀ : Model.KM} {g₀ : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rd : parse.artifact.wire.Reader} {prov : parse.artifact.manifest.Provenance}
    {err : error_ast.Error error.Diagnostic}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s₀ k₀ g₀ ctr) (hinv : Model.KM.Inv k₀)
    (hwork : FlushWorkerContracts s₀ k₀.toK g₀)
    (hmod : DenotesModuleArg s₀ rawMod M)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ mArt, k₀.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hopen : openModuleArtifactDraw draw₁ draw₂ s₀ rawMod imports = .ok (.Ok mcp, sOpen))
    (hreplay : parse.artifact.replay sOpen rd rawMod prov = .ok (.Err err, sErr))
    (hrb : parse.artifact.Input.rollback_module_artifact sErr mcp = .ok (r, s')) :
    ∃ ctr',
      ctr ≤ ctr' ∧
      draw₁ = some mcp.publication.owner ∧ draw₂ = some mcp.module.owner ∧
      ctr' = mcp.module.owner.val ∧
      k₀.toK.FlushOK ∧
      r = .Ok () ∧
      ArenasExtend s₀ s' ∧
      RepM s' k₀.flushed g₀ ctr' := by
  sorry

/-- Reader helper R9a (`openModuleArtifactDraw`): flushes pending jobs (via `hwork`), verifies
`k.nativeNameOf M.index = some M.name` and `k.artifactOf M.index = none`, opens the paired
`(publication, module)` checkpoints at `(draw₁, draw₂)`, and enters `M`'s module view
inside `importHashedArtifactDraw` (for both session and root importers), preserving `ArenasExtend`
and establishing `OpenImportInv k k' M` and `RepM` on `.Ok mcp` or `RepM`/`RepMFailed` on `.Err`. -/
theorem import_open_module_artifact_sim {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ mArt, k.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : openModuleArtifactDraw draw₁ draw₂ s rawMod imports = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        draw₁ = some mcp.publication.owner ∧ draw₂ = some mcp.module.owner ∧
        ctr' = mcp.module.owner.val ∧
        OpenImportInv k k' M ∧
        (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
          ArenasExtend s smOut.inpC ∧ smOut.rowsC = g.rows) ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
  sorry

/-- Reader helper R9b (`importHashedArtifactDraw`): verifies the section hash via `hasher`, reads
the manifest, calls `openModuleArtifactDraw` (using `hwork` and fresh `(draw₁, draw₂)`), `replay`,
and `commit_artifact_checkpoint` (rolling back cleanly via `rollback_module_artifact` on error),
establishing `RefsInstalled`, `Realized`, and `RepM` at the post-import state. -/
theorem import_hashed_artifact_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize} {hasher : H}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hhashFn : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hhash : blake3 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : importHashedArtifactDraw inst draw₁ draw₂ s rawMod rawBytes rawHash hasher =
      .ok (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧ k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧ Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      RepM s'
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts }
        g' ctr := by
  sorry

/-- Reader lemma R (`import_realizes`, `stateful-layer-m6.md` §5.2): instantiates
`import_hashed_artifact_sim` with the extracted BLAKE3 section hasher `blake3M6`. -/
theorem import_realizes
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hhash : blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash =
      .ok (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧
      k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧
      Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      RepM s'
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts }
        g' ctr := by
  sorry

/-- Full `importModuleArtifactDraw` simulation combining `import_realizes` (R) with the DAG writer's
certified `SectionOf kW MW σ` and `Model.Module.ImportSound` (`deps_correspond` +
`renaming_of_partial` + `import_entries_valid`) to step `KM.Step.importModule` on `.Ok` (producing
the renaming `φ` and preserving `QuotEqNameM6`), while covering `.Err` on arbitrary inputs
(including poisoned `k.failed = true`, bad bytes, hash mismatches, or uncertified sections) with
no writer-certification premise. -/
theorem import_module_artifact_sim
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    {secOfHash : Model.Digest → Option Model.ASection}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hcertR : Model.ArtifactsCertified secOfHash k)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash = .ok (r, s')) :
    (∀ prov (kW : Model.KM) (MW : Model.ModuleArg) (σ : Model.ASection),
      r = .Ok prov →
      Model.KM.Inv kW → kW.isRoot = false → QuotEqNameM6 kW → Model.ArtifactsCertified secOfHash kW →
      (∀ e ∈ kW.entries, e.owner = some MW.index → e.checked = true) →
      (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) →
      Model.SectionOf kW MW σ →
      blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash →
      Model.Encodes σ (bytesOfU8List rawBytes.val) →
      secOfHash (digestOfArray rawHash) = some σ →
      ∃ (φ : Model.Renaming) (k' : Model.KM) (g' : RepGhost),
        let new := (kW.entries.filter (·.owner == some MW.index)).map
          (Model.MEntry.renameForImport φ M.index)
        k' = { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts } ∧
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .ok k' ∧
        RepM s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ (k' : Model.KM) (g' : RepGhost),
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .err k' ∧
        if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) := by
  sorry

end Layered.Stateful
