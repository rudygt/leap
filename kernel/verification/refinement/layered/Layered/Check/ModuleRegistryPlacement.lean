import Layered.Check.ModuleReceiverPlacement
import Layered.Check.InputBuilders
import Layered.Session.Alloc

/-! # Recovering qualified placement from registry ownership -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.Refinement.Levels Leap.Refinement.Terms
open Layered.Session Layered.Check Layered.Terms

namespace Layered.Check.ModuleCodec

/-- The levels in registered sections still refer to the current arena, with
closedness certified at every packed slot whose parameter flag is false. -/
def RegistryUniversesOK (input : parse.Input) : Prop :=
  ∀ moduleIndex entry (index : Usize) key flag,
    moduleMapGet input.views.artifacts moduleIndex = .ok (some entry) →
    (alloc.sync.Arc.deref entry).rows.level index = .ok (some (key, flag)) →
    UniverseRowOK input.t.u.levels key flag

theorem LocalUniversesOK.packed {arena : verified_arena.Arena level_ast.Univ}
    {input : parse.Input} {rows : parse.artifact.arena.Rows}
    {addresses : Slice (Array U8 32#usize × U32)} {installed : parse.artifact.InstalledRows}
    (valid : LocalUniversesOK arena rows) (packed : PackedRowsAt input rows addresses installed)
    {index : Usize} {key : U32} {flag : Bool} (read : installed.level index = .ok (some (key, flag))) :
    UniverseRowOK arena key flag := by
  obtain ⟨_, _, bound, _, _, _, _, _, _, table, _⟩ := packed
  rw [table] at read
  obtain ⟨⟨source, sourceFlag⟩, selected, stored⟩ := Option.bind_eq_some_iff.mp (Result.ok_injective read)
  by_cases fits : source.val < bound.val
  · obtain ⟨rfl, rfl⟩ : source = key ∧ sourceFlag = flag := by
      simpa [boundedId, fits] using stored
    obtain ⟨sourceAt, flagAt⟩ := List.getElem?_zip_eq_some.mp selected
    exact valid.2 index.val source sourceFlag sourceAt flagAt
  · simp [boundedId, fits] at stored

theorem ReplayBinds.imported_universes {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses) (registry : RegistryUniversesOK opened) :
    ImportedUniversesOK opened.t.u.levels call.imported.deref := by
  obtain ⟨refs, _, readRefs, _, resolved⟩ := read_references_fields call.readRefs
  intro slot entry index key flag selected read
  have found : entry ∈ call.imported.val := by
    have member := List.mem_of_getElem? selected
    simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using member
  rw [call.importedRows, readRefs, List.map_map] at found
  obtain ⟨ref, mem, rfl⟩ := List.mem_map.mp found
  obtain ⟨_, _, _, _, entryAt, _, _⟩ := resolved ref mem
  exact registry ref.2.1 ref.2.2 index key flag entryAt read

theorem RegistryUniversesOK.frame {before after : parse.Input} (prior : RegistryUniversesOK before)
    (registry : ∀ key, moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key)
    (grows : ArenaExtends before.t.u.levels after.t.u.levels)
    (preWF : LevelArenaWF before.t.u.levels) (postWF : LevelArenaWF after.t.u.levels) :
    RegistryUniversesOK after := by
  intro moduleIndex entry index key flag found read
  rw [registry] at found
  exact (prior _ _ _ _ _ found read).mono grows preWF postWF

/-- The writer's outer checkpoint installs the encoded level table and keeps
all earlier registered level operands live. -/
theorem WriterBinds.after_registry_universes {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) (ready : WriterEntryReady before)
    (registry : RegistryUniversesOK before) : RegistryUniversesOK after := by
  obtain ⟨rows, table⟩ := ready.rows
  have inputs := call.decoderInputs_of_ready arc mapErr mapErrOk table ready.names ready.artifacts
    ready.store ready.levels ready.inst
  obtain ⟨wf, growth, valid⟩ := call.closed_universes arc mapErr mapErrOk ready.store ready.levels
    ready.inst ready.names inputs
  obtain ⟨jobs, inactive⟩ := call.inner_idle mapErrOk mark
  obtain ⟨_, _, _, termsAt, _⟩ := call.publish.committed arc mapErr mapErrOk jobs inactive
  intro moduleIndex entry index key flag found read
  rw [termsAt]
  rw [call.registry_lookup arc mapErr mapErrOk mark moduleIndex] at found
  by_cases same : moduleIndex = arg.index
  · simp only [same, ↓reduceIte] at found
    cases Option.some.inj (Result.ok_injective found)
    exact valid.packed (installed_rows_fields call.publish.pack) read
  · rw [ite_eq_right same] at found
    exact (registry moduleIndex entry index key flag found read).mono growth ready.levels wf

/-- The successful acquisition's two opening marks and mask preserve the
predecessor cells. The syntax tables begin with universes from that registry. -/
theorem ReaderBinds.syntax_store_of_ready {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK before) :
    StoreOK call.replay.afterTerms.t.u.levels call.replay.afterTerms.t.scope ∧
      LevelArenaWF call.replay.afterTerms.t.u.levels ∧ InstOK call.replay.afterTerms.t ∧
      ArenaExtends before.t.u.levels call.replay.afterTerms.t.u.levels ∧
      TermCellsExtends before.t.scope call.replay.afterTerms.t.scope ∧
      LocalUniversesOK call.replay.afterTerms.t.u.levels call.rows := by
  obtain ⟨opening⟩ := open_module_binds call.openModule
  obtain ⟨pubStore, pubLevels, pubInst, pubNames, pubGrow, pubNodes⟩ :=
    checkpoint_physical opening.publication arc mapErr mapErrOk ready.store ready.levels ready.inst ready.names
  obtain ⟨markedStore, markedLevels, markedInst, _, markedGrow, markedNodes⟩ :=
    checkpoint_physical opening.moduleMark arc mapErr mapErrOk pubStore pubLevels pubInst pubNames
  obtain ⟨prior, table⟩ := ready.rows
  obtain ⟨pubRows, pubMask, _⟩ := checkpoint_rows arc mapErrOk table opening.publication
  obtain ⟨markedRows, markedMask, _⟩ := checkpoint_rows arc mapErrOk pubRows opening.moduleMark
  have empty : opening.marked.views.partial_definitions.val = [] := by rw [markedMask, pubMask, unmasked]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enteredTerms, _⟩ :=
    enter_module_mask_frame arc markedRows empty opening.enter
  have openGrowth : ArenaExtends before.t.u.levels call.opened.t.u.levels :=
    enteredTerms.symm ▸ pubGrow.trans markedGrow
  have openNodes : TermCellsExtends before.t.scope call.opened.t.scope :=
    enteredTerms.symm ▸ fun k v h => markedNodes k v (pubNodes k v h)
  have reg := registry.frame (call.opened_rows_registry arc mapErrOk table unmasked).1
    openGrowth ready.levels (enteredTerms.symm ▸ markedLevels)
  obtain ⟨store, wf, memo, grow, nodes, localRows⟩ := call.replay.syntax_store
    (enteredTerms.symm ▸ markedStore) (enteredTerms.symm ▸ markedLevels) (enteredTerms.symm ▸ markedInst)
    (call.replay.imported_universes reg)
  exact ⟨store, wf, memo, openGrowth.trans grow, fun k v h => nodes.cells k v (openNodes k v h), localRows⟩

/-- A published declaration table agrees with the native name map and the
owner map. The owner map stores the module ordinal and the row's table index.
This is the live `parse.Input` registry invariant; for the bootstrap-image
wire projection of the same name, see `Leap.Image.RegistryOwnership`. -/
structure RegistryOwnership (input : parse.Input) : Prop where
  nativeInverse : ∀ i text, parse.views.Input.native_module_name input i = .ok (some text) →
    parse.views.Input.native_module_index input text = .ok (some i)
  nativeIndexForward : ∀ text i, parse.views.Input.native_module_index input text = .ok (some i) →
    parse.views.Input.native_module_name input i = .ok (some text)
  nameAt : ∀ moduleIndex entry, moduleMapGet input.views.artifacts moduleIndex = .ok (some entry) →
    parse.views.Input.native_module_index input (alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name) =
      .ok (some moduleIndex)
  ordinalInj : ∀ {i j o}, moduleMapGet input.views.modules i = .ok (some o) →
    moduleMapGet input.views.modules j = .ok (some o) → i = j
  owner : ∀ moduleIndex entry (slot : Usize) key,
    moduleMapGet input.views.artifacts moduleIndex = .ok (some entry) →
    (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) →
    ∃ (ordinal row : U32), moduleMapGet input.views.modules moduleIndex = .ok (some ordinal) ∧
      storage.packed.OwnerMap.lookup_entry input.views.owners key = .ok (some (ordinal, row)) ∧ row.val = slot.val

theorem RegistryOwnership.entry_name_of_index {input : parse.Input} (own : RegistryOwnership input)
    {moduleIndex : U32} {entry : alloc.sync.Arc parse.artifact.Installed} {spelling : Str}
    (hReg : moduleMapGet input.views.artifacts moduleIndex = .ok (some entry))
    (hIdx : parse.views.Input.native_module_index input spelling = .ok (some moduleIndex)) :
    alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name = spelling := by
  have h1 := own.nativeIndexForward _ _ (own.nameAt moduleIndex entry hReg)
  have h2 := own.nativeIndexForward _ _ hIdx
  exact Option.some.inj (Result.ok_injective (h1.symm.trans h2))


private noncomputable abbrev nativeIndexGet (input : parse.Input) (text : Str) : Result (Option U32) :=
  storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord input.views.native_indices text

private theorem native_index_get (input : parse.Input) (text : Str) :
    parse.views.Input.native_module_index input text = nativeIndexGet input text := by
  change Aeneas.Std.bind (nativeIndexGet input text)
    (core.option.OptionShared0T.copied core.marker.CopyU32) = nativeIndexGet input text
  have copied : core.option.OptionShared0T.copied core.marker.CopyU32 =
      (Result.ok : Option U32 → Result (Option U32)) := by
    funext found
    cases found <;> rfl
  rw [copied, Aeneas.Std.bind_pure]

/-- Naming a native module updates the mutually inverse name lookups and
preserves the bindings of every installed section. -/
theorem RegistryOwnership.name_native_module {before after : parse.Input} {module : U32} {text : Str}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (prior : RegistryOwnership before)
    (call : parse.views.Input.name_native_module before module text = .ok (status, after)) :
    RegistryOwnership after := by
  unfold parse.views.Input.name_native_module at call
  obtain ⟨ready, _, call⟩ := bind_eq_ok call
  cases ready with
  | Err err =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact prior
  | Ok _ =>
    dsimp only at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact prior
    · obtain ⟨empty, _, call⟩ := bind_eq_ok call
      cases empty with
      | true =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact prior
      | false =>
        obtain ⟨inUse, _, call⟩ := bind_eq_ok call
        cases inUse with
        | true =>
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          exact prior
        | false =>
          obtain ⟨usedIndex, usedModIdx, call⟩ := bind_eq_ok call
          cases usedIndex with
          | true =>
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
            exact prior
          | false =>
            have vacantMod : moduleMapGet before.views.native_modules module = .ok none := by
              unfold storage.Map.contains_key at usedModIdx
              obtain ⟨old, found, result⟩ := bind_eq_ok usedModIdx
              cases old with
              | none => exact found
              | some _ => cases Result.ok_injective result
            obtain ⟨usedName, usedText, call⟩ := bind_eq_ok call
            cases usedName with
            | true =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
              exact prior
            | false =>
              have vacant : nativeIndexGet before text = .ok none := by
                unfold storage.Map.contains_key at usedText
                obtain ⟨old, found, result⟩ := bind_eq_ok usedText
                cases old with
                | none => exact found
                | some _ => cases Result.ok_injective result
              obtain ⟨stored, copied, call⟩ := bind_eq_ok call
              simp only [alloc.sync.Arc.clone, lift, bind_ok] at call
              obtain ⟨modules, wroteModule, call⟩ := bind_eq_ok call
              obtain ⟨names, wroteName, call⟩ := bind_eq_ok call
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
              have spelling : alloc.sync.Arc.as_ref stored = text := by
                unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at copied
                exact congrArg alloc.sync.Arc.as_ref (Result.ok_injective copied).symm
              have indexAt (q : Str) : nativeIndexGet { before with views :=
                  { before.views with native_modules := modules, native_indices := names } } q =
                  if q = text then .ok (some module) else nativeIndexGet before q := by
                change nativeIndexGet { before with views := { before.views with native_indices := names } } q = _
                rw [← spelling]
                exact map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
                  (B := core.borrow.BorrowArc Str) (f := alloc.sync.Arc.as_ref) (fun _ => rfl)
                  lawfulEq_str wroteName q
              have modulesAt (i : U32) : moduleMapGet modules i =
                  if i = module then .ok (some stored) else moduleMapGet before.views.native_modules i :=
                map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
                  (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 wroteModule i
              refine ⟨?_, ?_, ?_, prior.ordinalInj, prior.owner⟩
              · intro i q found
                rw [native_name_get] at found
                change Aeneas.Std.bind (moduleMapGet modules i) _ = .ok (some q) at found
                rw [modulesAt] at found
                rw [native_index_get, indexAt]
                by_cases sameIndex : i = module
                · subst i
                  simp only [eq_self, ↓reduceIte, bind_ok, Option.map_some] at found
                  have sameText := Option.some.inj (Result.ok_injective found)
                  simp only [← sameText, spelling, eq_self, ↓reduceIte]
                · have old := prior.nativeInverse i q (by
                    rw [native_name_get]
                    simpa only [sameIndex, ↓reduceIte] using found)
                  rw [native_index_get] at old
                  have different : q ≠ text := by
                    intro same
                    rw [same, vacant] at old
                    cases Result.ok_injective old
                  simpa only [different, ↓reduceIte] using old
              · intro q i found
                rw [native_index_get, indexAt] at found
                rw [native_name_get]
                change Aeneas.Std.bind (moduleMapGet modules i) _ = .ok (some q)
                rw [modulesAt]
                by_cases sameText : q = text
                · subst q
                  simp only [eq_self, ↓reduceIte] at found
                  have sameMod := Option.some.inj (Result.ok_injective found)
                  subst sameMod
                  simp only [eq_self, ↓reduceIte, bind_ok, Option.map_some, spelling]
                · rw [ite_eq_right sameText] at found
                  have old := prior.nativeIndexForward q i (by rwa [native_index_get])
                  rw [native_name_get] at old
                  have different : i ≠ module := by
                    intro same
                    subst i
                    change Aeneas.Std.bind (moduleMapGet before.views.native_modules module) _ = _ at old
                    rw [vacantMod, bind_ok] at old
                    cases Result.ok_injective old
                  simpa only [ite_eq_right different] using old
              · intro i entry known
                have old := prior.nameAt i entry known
                rw [native_index_get] at old ⊢
                rw [indexAt]
                have different : alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name ≠ text := by
                  intro same
                  rw [same, vacant] at old
                  cases Result.ok_injective old
                simpa only [different, ↓reduceIte] using old

/-- Decode both directions of the qualified declaration lookup from the native
name map, the registry and the recorded owner/index pair. -/
theorem RegistryOwnership.dependency_keys {input : parse.Input} (store : RegistryOwnership input)
    {direct : List U32} :
    (∀ {address k k'}, DependencyDeclAt input direct address k →
      DependencyDeclAt input direct address k' → k = k') ∧
    (∀ {address address' k}, DependencyDeclAt input direct address k →
      DependencyDeclAt input direct address' k → address = address') := by
  constructor
  · intro address k k' left right
    obtain ⟨_, i, e, slot, _, reg, utf8, _, _, atSlot, fetched⟩ := left
    obtain ⟨_, j, e', slot', _, reg', utf8', _, _, atSlot', fetched'⟩ := right
    have lookup := store.nameAt _ _ reg
    rw [strToUTF8_inj utf8 utf8'] at lookup
    have same := Option.some.inj (Result.ok_injective (lookup.symm.trans (store.nameAt _ _ reg')))
    subst j
    have same := Option.some.inj (Result.ok_injective (reg.symm.trans reg'))
    subst e'
    have sameSlot : slot = slot' := UScalar.eq_of_val_eq (atSlot.trans atSlot'.symm)
    subst slot'
    exact Option.some.inj (Result.ok_injective (fetched.symm.trans fetched'))
  · intro address address' k left right
    obtain ⟨t, i, e, slot, _, reg, utf8, tool, digest, atSlot, fetched⟩ := left
    obtain ⟨t', j, e', slot', _, reg', utf8', tool', digest', atSlot', fetched'⟩ := right
    obtain ⟨owner, index, moduleAt, found, ix⟩ := store.owner i e slot k reg fetched
    obtain ⟨owner', index', moduleAt', found', ix'⟩ := store.owner j e' slot' k reg' fetched'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective (found.symm.trans found')))
    have same := store.ordinalInj moduleAt moduleAt'
    subst j
    have same := Option.some.inj (Result.ok_injective (reg.symm.trans reg'))
    subst e'
    have sectionEq : address.sectionId = address'.sectionId := by
      have names := Option.some.inj (utf8.symm.trans utf8')
      have tools := tool.symm.trans tool'
      have hashes := digest.symm.trans digest'
      cases left : address.sectionId with
      | mk textA toolA hashA =>
        cases right : address'.sectionId with
        | mk textB toolB hashB =>
          simpa only [left, right, SectionId.mk.injEq] using And.intro names (And.intro tools hashes)
    have position := atSlot.symm.trans (ix.symm.trans (ix'.trans atSlot'))
    cases address
    cases address'
    simp_all

/-- Construct the placement supplied by the predecessor history. Key identity
is proved from the owner's actual row index, while the history supplies each
installed key's occurrence and its event. -/
theorem predecessorAddresses_of_ownership {before : parse.Input} {direct : List U32}
    {event : Nat} {sectionId : SectionId} {byKey : U32 → Option Placement}
    (registered : RegistryOwnership before)
    (historical : ∀ addr k, DependencyDeclAt before direct addr k →
      ∃ o, byKey k = some o ∧ o.eventIdx < event)
    (keyInj : ∀ {n k o}, byKey n = some o → byKey k = some o → n = k)
    (foreign : ∀ addr k, DependencyDeclAt before direct addr k → addr.sectionId ≠ sectionId) :
    Nonempty (PredecessorAddresses before direct event sectionId byKey) := by
  classical
  let Hits := fun addr (o : Placement) => ∃ k, DependencyDeclAt before direct addr k ∧ byKey k = some o
  have unique {addr o o'} (one : Hits addr o) (other : Hits addr o') : o = o' := by
    obtain ⟨n, x, atX⟩ := one
    obtain ⟨k, y, atY⟩ := other
    have eq := registered.dependency_keys.1 x y
    subst k
    exact Option.some.inj (atX.symm.trans atY)
  let occurrence := fun addr => if h : ∃ o, Hits addr o then some h.choose else none
  have graph (addr o) : occurrence addr = some o ↔ Hits addr o := by
    unfold occurrence
    split
    · rename_i h
      constructor
      · intro same
        exact (Option.some.inj same) ▸ h.choose_spec
      · intro found
        exact congrArg some (unique h.choose_spec found)
    · rename_i miss
      exact iff_of_false (by simp) (fun found => miss ⟨o, found⟩)
  refine ⟨⟨occurrence, graph, ?_, ?_, ?_, ?_⟩⟩
  · intro addr n row
    obtain ⟨o, placed, _⟩ := historical addr n row
    exact ⟨o, (graph _ _).mpr ⟨n, row, placed⟩, placed⟩
  · intro a z o x y
    obtain ⟨n, dep, atDep⟩ := (graph _ _).mp x
    obtain ⟨k, dep', atDep'⟩ := (graph _ _).mp y
    obtain rfl := keyInj atDep atDep'
    exact registered.dependency_keys.2 dep dep'
  · intro a o read
    obtain ⟨k, dep, atDep⟩ := (graph _ _).mp read
    obtain ⟨p, atEarlier, earlier⟩ := historical a k dep
    exact Option.some.inj (atEarlier.symm.trans atDep) ▸ earlier
  · intro a o read
    obtain ⟨k, dep, _⟩ := (graph _ _).mp read
    exact foreign a k dep


/-- Successful module opening separates local declaration addresses from
every dependency address in its predecessor's direct closure. -/
theorem ReceiverLocalAt.dependency_foreign {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = [])
    (ownership : RegistryOwnership l.before) {address : RowAddress} {key : U32}
    (read : DependencyDeclAt l.before l.bind.imports.direct.val address key) :
    address.sectionId ≠ l.sectionId := by
  intro same
  obtain ⟨_, i, entry, _, closure, reg, text, _, _, _, _⟩ := read
  obtain ⟨openAt⟩ := open_module_binds l.bind.openModule
  have nameAt : strToUTF8? l.module.name = some l.sectionId.moduleName := by
    have identity := l.identity
    unfold physicalSectionId at identity
    cases decoded : strToUTF8? l.module.name with
    | none => simp [decoded] at identity
    | some spelling =>
      simp only [decoded, Option.map_some] at identity
      exact congrArg (fun id : SectionId => some id.moduleName) (Option.some.inj identity)
  have spellings : alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name = l.module.name :=
    strToUTF8_inj (text.trans (congrArg (fun id : SectionId => some id.moduleName) same)) nameAt
  have lookup := ownership.nameAt i entry reg
  rw [spellings] at lookup
  have sameIndex := Option.some.inj (Result.ok_injective
    (lookup.symm.trans (ownership.nativeInverse _ _ openAt.preflight.registered)))
  subst i
  obtain ⟨_, registeredAt, _⟩ := l.bind.opened_rows_registry arc mapErrOk l.preRows unmasked
  obtain ⟨marked, registered, owner, ⟨registration⟩, _, modules, _⟩ := registeredAt
  obtain ⟨earlier, found, _⟩ := closure
  rw [← modules, registration.indexFresh] at found
  cases Result.ok_injective found

/-- The receiving registry reuses its predecessor's owner assignments and publishes
the newly numbered local directory as the returned entry. -/
theorem RegistryOwnership.after_import {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (prior : RegistryOwnership l.before)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = []) (zero : l.before.views.next_row.val = 0)
    (identityWF : BaseLenWF l.before.views.identities)
    (identityLength : l.before.views.identities.len = l.before.views.closures.len)
    (ordinals : ModuleOrdinals l.before.views) (order : ClosureOrder l.before.views)
    (live : ∀ i entry slot key, moduleMapGet l.before.views.artifacts i = .ok (some entry) →
      (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) → l.prior key ≠ none) :
    RegistryOwnership l.after ∧ ModuleOrdinals l.after.views ∧ ClosureOrder l.after.views ∧ BaseLenWF l.after.views.identities ∧
      l.after.views.identities.len = l.after.views.closures.len := by
  obtain ⟨ordinal, modules, newOrdinals, newOrder, newIdentity, newLength, namesAt, indicesAt, assigned, untouched⟩ :=
    l.bind.published_owners arc mapErrOk l.preRows unmasked zero identityWF identityLength ordinals order
  have nativeName (i : U32) : parse.views.Input.native_module_name l.after i =
      parse.views.Input.native_module_name l.before i := by
    rw [native_name_get, native_name_get, namesAt]
  have nativeIndex (text : Str) : parse.views.Input.native_module_index l.after text =
      parse.views.Input.native_module_index l.before text := by
    rw [native_index_get, native_index_get]
    unfold nativeIndexGet
    rw [indicesAt]
  obtain ⟨opened⟩ := open_module_binds l.bind.openModule
  have named := prior.nativeInverse _ _ opened.preflight.registered
  obtain ⟨_, _, _, ready, mask, active⟩ := l.bind.opened_rows_registry arc mapErrOk l.preRows unmasked
  obtain ⟨_, closed, jobs, _, _, _⟩ :=
    l.bind.close_payload_rows arc mapErrOk ready mask active l.reads l.declarationKeys
  have entryAt := (l.bind.publish.committed arc mapErr mapErrOk jobs closed).1 l.module.index
  simp only [eq_self, ↓reduceIte] at entryAt
  have publishedName : alloc.sync.Arc.as_ref l.bind.publish.moduleName = l.module.name := by
    have read := l.bind.publish.ownName
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at read
    exact congrArg alloc.sync.Arc.as_ref (Result.ok_injective read).symm
  refine ⟨⟨?_, ?_, ?_, newOrdinals.2, ?_⟩, newOrdinals, newOrder, newIdentity, newLength⟩
  · intro i text registered
    rw [nativeIndex]
    exact prior.nativeInverse i text ((nativeName i).symm ▸ registered)
  · intro text i registered
    rw [nativeName]
    exact prior.nativeIndexForward text i ((nativeIndex text).symm ▸ registered)
  · intro i entry found
    rw [nativeIndex]
    by_cases same : i = l.module.index
    · subst i
      have entryEq := Option.some.inj (Result.ok_injective (found.symm.trans entryAt))
      rw [entryEq]
      simpa only [alloc.sync.Arc.deref, alloc.sync.Arc.new, publishedName] using named
    · exact prior.nameAt i entry ((l.priorRegistry i same).symm ▸ found)
  · intro i entry slot key found selected
    by_cases same : i = l.module.index
    · subst i
      obtain ⟨published, registered, packed⟩ := l.registry
      have entryEq := Option.some.inj (Result.ok_injective (found.symm.trans registered))
      subst entry
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, keys, _, _⟩ := packed
      have keyAt := Result.ok_injective ((keys slot).symm.trans selected)
      obtain ⟨row, owner, number, _⟩ := assigned slot.val key keyAt
      refine ⟨ordinal, row, ?_, owner, number⟩
      rw [modules, ite_eq_left (by simp)]
    · have old := (l.priorRegistry i same).symm ▸ found
      obtain ⟨owner, row, oldModule, oldOwner, number⟩ := prior.owner i entry slot key old selected
      have outside : key ∉ l.bind.rows.declarations.val := fun included =>
        live i entry slot key old selected (l.bind.local_keys_fresh arc mapErrOk l.preRows unmasked key included)
      refine ⟨owner, row, ?_, (untouched key outside).trans oldOwner, number⟩
      rw [modules, ite_eq_right same, oldModule]

/-- The writer's installed directory projects the physical owner rows of its
pending declaration blocks. Previously published directories retain their owners. -/
theorem RegistryOwnership.after_writer {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) (prior : RegistryOwnership before)
    (pending : PendingOwnerRows before.views) : RegistryOwnership after := by
  obtain ⟨ordinal, active, entered, namedAt⟩ := call.entry_module
  obtain ⟨_, _, namesAt, indicesAt, modules, owners⟩ := call.owner_registry mapErrOk
  have nativeName (i : U32) : parse.views.Input.native_module_name after i =
      parse.views.Input.native_module_name before i := by
    rw [native_name_get, native_name_get, namesAt]
  have nativeIndex (text : Str) : parse.views.Input.native_module_index after text =
      parse.views.Input.native_module_index before text := by
    rw [native_index_get, native_index_get]
    unfold nativeIndexGet
    rw [indicesAt]
  have publishedName : alloc.sync.Arc.as_ref call.publish.moduleName = arg.name := by
    have read := call.publish.ownName
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at read
    exact congrArg alloc.sync.Arc.as_ref (Result.ok_injective read).symm
  have registry := call.registry_lookup arc mapErr mapErrOk mark
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i text registered
    rw [nativeIndex]
    exact prior.nativeInverse i text ((nativeName i).symm ▸ registered)
  · intro text i registered
    rw [nativeName]
    exact prior.nativeIndexForward text i ((nativeIndex text).symm ▸ registered)
  · intro i entry found
    rw [nativeIndex]
    by_cases same : i = arg.index
    · subst i
      have entryAt := registry arg.index
      simp only [eq_self, ↓reduceIte] at entryAt
      have entryEq := Option.some.inj (Result.ok_injective (found.symm.trans entryAt))
      rw [entryEq]
      simpa only [alloc.sync.Arc.deref, alloc.sync.Arc.new, publishedName] using prior.nativeInverse _ _ namedAt
    · rw [registry, ite_eq_right same] at found
      exact prior.nameAt i entry found
  · intro i j owner left right
    rw [modules] at left right
    exact prior.ordinalInj left right
  · intro i entry slot key found selected
    by_cases same : i = arg.index
    · subst i
      obtain ⟨published, registered, packed⟩ := call.tables_at arc mapErr mapErrOk mark
      have entryEq := Option.some.inj (Result.ok_injective (found.symm.trans registered))
      subst entry
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, keys, _, _⟩ := packed
      have keyAt := Result.ok_injective ((keys slot).symm.trans selected)
      rw [call.section_assembly.1, call.blocks_at] at keyAt
      obtain ⟨row, owner, number, _⟩ := pending.2 ordinal active slot.val key keyAt
      exact ⟨ordinal, row, (modules _).trans entered, (owners key).trans owner, number⟩
    · rw [registry, ite_eq_right same] at found
      obtain ⟨o, row, oldModule, oldOwner, number⟩ := prior.owner i entry slot key found selected
      exact ⟨o, row, (modules i).trans oldModule, (owners key).trans oldOwner, number⟩

/-- The physical history associates each earlier installed row key with
its occurrence, independently of whether a later section mentions it. -/
structure RegistryHistoryAt (before : parse.Input) (event : Nat) where
  byKey : U32 → Option Placement
  injective : ∀ {n k o}, byKey n = some o → byKey k = some o → n = k
  earlier : ∀ {k o}, byKey k = some o → o.eventIdx < event
  placed : ∀ i entry (slot : Usize) key,
    moduleMapGet before.views.artifacts i = .ok (some entry) →
    (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) →
    ∃ o, byKey key = some o ∧ o.eventIdx < event

/-- A frame that keeps registry lookups carries every earlier occurrence to
the new event bound. This applies to a rollback's saved receiver as well. -/
theorem RegistryHistoryAt.transport {before after : parse.Input} {earliest event : Nat}
    (prior : RegistryHistoryAt before earliest) (elapsed : earliest ≤ event)
    (registry : ∀ index, moduleMapGet after.views.artifacts index = moduleMapGet before.views.artifacts index) :
    ∃ next : RegistryHistoryAt after event, next.byKey = prior.byKey := by
  refine ⟨⟨prior.byKey, prior.injective, fun found => (prior.earlier found).trans_le elapsed, ?_⟩, rfl⟩
  intro index entry slot key present selected
  rw [registry] at present
  obtain ⟨o, oAt, earlier⟩ := prior.placed index entry slot key present selected
  exact ⟨o, oAt, earlier.trans_le elapsed⟩

private theorem RegistryOwnership.of_registry_reads {before after : parse.Input} (prior : RegistryOwnership before)
    (names : after.views.native_modules = before.views.native_modules)
    (indices : after.views.native_indices = before.views.native_indices)
    (modules : ∀ i, moduleMapGet after.views.modules i = moduleMapGet before.views.modules i)
    (registry : ∀ i, moduleMapGet after.views.artifacts i = moduleMapGet before.views.artifacts i)
    (owners : ∀ i entry (slot : Usize) key,
      moduleMapGet before.views.artifacts i = .ok (some entry) →
      (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) →
      storage.packed.OwnerMap.lookup_entry after.views.owners key =
        storage.packed.OwnerMap.lookup_entry before.views.owners key) :
    RegistryOwnership after := by
  have nativeName (i : U32) : parse.views.Input.native_module_name after i = parse.views.Input.native_module_name before i := by
    rw [native_name_get, native_name_get, names]
  have nativeIndex (text : Str) : parse.views.Input.native_module_index after text =
      parse.views.Input.native_module_index before text := by
    rw [native_index_get, native_index_get]
    unfold nativeIndexGet
    rw [indices]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i text registered
    rw [nativeName] at registered
    rw [nativeIndex]
    exact prior.nativeInverse i text registered
  · intro text i registered
    rw [nativeIndex] at registered
    rw [nativeName]
    exact prior.nativeIndexForward text i registered
  · intro i entry registered
    rw [registry] at registered
    rw [nativeIndex]
    exact prior.nameAt i entry registered
  · intro i j o left right
    rw [modules] at left right
    exact prior.ordinalInj left right
  · intro i entry slot key registered selected
    rw [registry] at registered
    obtain ⟨o, row, hModule, hOwner, hRow⟩ := prior.owner i entry slot key registered selected
    exact ⟨o, row, (modules i).trans hModule, (owners i entry slot key registered selected).trans hOwner, hRow⟩

theorem RegistryOwnership.of_frame {before after : parse.Input} (prior : RegistryOwnership before)
    (frame : OwnerRegistryFrame before.views after.views)
    (registry : ∀ index, moduleMapGet after.views.artifacts index = moduleMapGet before.views.artifacts index) :
    RegistryOwnership after :=
  prior.of_registry_reads frame.2.2.1 frame.2.2.2.1 frame.2.2.2.2.1 registry
    (fun _ _ _ key _ _ => frame.2.2.2.2.2 key)

/-- Native registration changes the owners of the appended keys. The
registry retains its owners when its installed sections do not read those keys. -/
theorem RegistryOwnership.after_native_registration {before after : parse.Input}
    (prior : RegistryOwnership before) {keys : List U32} {registered : parse.views.ModuleViews}
    (trace : OwnerRegistrations keys before.views registered)
    (output : after.views = { registered with installed_blocks := after.views.installed_blocks })
    {ordinal : U32} {identity : alloc.sync.Arc Str} (active : before.views.current = some ordinal)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord before.views.identities
      (UScalar.cast .Usize ordinal) = .ok (some identity))
    (distinct : keys.Nodup)
    (fresh : ∀ i entry (slot : Usize) key,
      moduleMapGet before.views.artifacts i = .ok (some entry) →
      (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) → key ∉ keys) :
    RegistryOwnership after := by
  obtain ⟨_, _, _, _, _, owners⟩ := trace.native_rows distinct active native
  have views := trace.viewFields.1
  have ids := trace.moduleIdentity
  refine prior.of_registry_reads ?_ ?_ ?_ ?_ ?_
  · rw [output]; exact congrArg (fun f => f.2.2.1) ids
  · rw [output]; exact congrArg (fun f => f.2.2.2) ids
  · intro i
    rw [output]
    exact congrArg (fun f => moduleMapGet f.2.1 i) ids
  · intro i
    rw [output]
    exact congrArg (fun f => moduleMapGet f.2.2.1 i) views
  · intro i entry slot key found selected
    rw [output]
    exact owners key (fresh i entry slot key found selected)

private theorem default_module_lookup {V : Type} [MapRecord (U32 × V)] {m : storage.Map U32 V}
    (made : storage.Map.Insts.CoreDefaultDefault.default U32 V = .ok m) (key : U32) :
    moduleMapGet m key = .ok none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at made
  obtain ⟨localMap, localAt, made⟩ := bind_eq_ok made
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  cases Result.ok_injective made
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at localAt
  obtain ⟨_, _, localAt⟩ := bind_eq_ok localAt
  cases Result.ok_injective localAt
  unfold moduleMapGet storage.Map.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp [KernelModel.FiniteMap.empty, core.option.Option.is_none]

abbrev FreshArtifactFacts (input : parse.Input) : Prop :=
  ArtifactsReady input ∧ RegistryOwnership input ∧ ClosureOrder input.views ∧
    (∀ event, Nonempty (RegistryHistoryAt input event)) ∧
    input.views.current = none ∧ input.views.partial_definitions.val = [] ∧ input.views.installed_blocks.val = [] ∧
    input.views.next_row.val = 0 ∧ ModuleOrdinals input.views ∧ BaseLenWF input.views.identities ∧
    input.views.identities.len = input.views.closures.len ∧ RegistryUniversesOK input

private theorem fresh_artifact_facts {input : parse.Input}
    (views : parse.views.ModuleViews.Insts.CoreDefaultDefault.default = .ok input.views)
    (envAt : env.Environment.new = .ok input.env) : FreshArtifactFacts input := by
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at views
  obtain ⟨modules, modulesAt, views⟩ := bind_eq_ok views
  iterate 3 obtain ⟨_, _, views⟩ := bind_eq_ok views
  obtain ⟨closures, closureAt, views⟩ := bind_eq_ok views
  obtain ⟨_, _, views⟩ := bind_eq_ok views
  obtain ⟨native, nativeAt, views⟩ := bind_eq_ok views
  obtain ⟨nativeIdx, nativeIdxAt, views⟩ := bind_eq_ok views
  obtain ⟨artifacts, artifactsAt, views⟩ := bind_eq_ok views
  obtain ⟨identities, identitiesAt, views⟩ := bind_eq_ok views
  obtain ⟨_, _, views⟩ := bind_eq_ok views
  obtain ⟨pending, pendingAt, views⟩ := bind_eq_ok views
  iterate 3 obtain ⟨_, _, views⟩ := bind_eq_ok views
  obtain ⟨current, currentAt, views⟩ := bind_eq_ok views
  iterate 2 obtain ⟨_, _, views⟩ := bind_eq_ok views
  obtain ⟨mask, maskAt, views⟩ := bind_eq_ok views
  obtain ⟨_, _, views⟩ := bind_eq_ok views
  have viewsAt := (Result.ok_injective views).symm
  have noArtifacts (i : U32) : moduleMapGet input.views.artifacts i = .ok none := by
    rw [viewsAt]
    exact default_module_lookup artifactsAt i
  have noNative (i : U32) : parse.views.Input.native_module_name input i = .ok none := by
    rw [native_name_get, viewsAt]
    change Aeneas.Std.bind (moduleMapGet native i) _ = _
    rw [default_module_lookup nativeAt i, bind_ok]
    rfl
  have noNativeIdx (q : Str) : parse.views.Input.native_module_index input q = .ok none := by
    rw [native_index_get]
    unfold nativeIndexGet
    rw [viewsAt]
    unfold storage.Map.Insts.CoreDefaultDefault.default at nativeIdxAt
    obtain ⟨localMap, localAt, nativeIdxAt⟩ := bind_eq_ok nativeIdxAt
    obtain ⟨_, _, nativeIdxAt⟩ := bind_eq_ok nativeIdxAt
    cases Result.ok_injective nativeIdxAt
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at localAt
    obtain ⟨_, _, localAt⟩ := bind_eq_ok localAt
    cases Result.ok_injective localAt
    unfold storage.Map.get
    rw [hashmap_get _ _ _ (B := core.borrow.BorrowArc Str) (f := alloc.sync.Arc.as_ref)
      (fun _ => rfl) _ lawfulEq_str]
    simp [KernelModel.FiniteMap.empty, core.option.Option.is_none]
  have noModules (i : U32) : moduleMapGet input.views.modules i = .ok none := by
    rw [viewsAt]
    exact default_module_lookup modulesAt i
  have closureEmpty : closures.len.val = 0 := by
    unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at closureAt
    cases Result.ok_injective closureAt
    rfl
  have closureOrder : ClosureOrder input.views := by
    rw [viewsAt]
    exact ClosureOrder.empty (BaseLenWF.default closureAt) closureEmpty
  have noMask : input.views.partial_definitions.val = [] := by
    rw [viewsAt]
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at maskAt
    cases Result.ok_injective maskAt
    rfl
  have noPending : input.views.installed_blocks.val = [] := by
    rw [viewsAt]
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at pendingAt
    cases Result.ok_injective pendingAt
    rfl
  have inactive : input.views.current = none := by
    rw [viewsAt]
    exact (Result.ok_injective currentAt).symm
  refine ⟨⟨?_, ?_, by simp [noMask], by simp [PendingBlockGroups, noPending]⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, closureOrder, ?_, inactive, noMask, noPending, ?_, ?_, ?_, ?_, ?_⟩
  · intro i entry selected
    rw [noArtifacts i] at selected
    cases Result.ok_injective selected
  · intro key row tag spelling found _ _
    have table := (env_new_invariants (t := input.t) envAt).1.table
    cases (env_get_rows table key row).mp found
  · intro i text registered
    rw [noNative i] at registered
    cases Result.ok_injective registered
  · intro text i registered
    rw [noNativeIdx text] at registered
    cases Result.ok_injective registered
  · intro i entry selected
    rw [noArtifacts i] at selected
    cases Result.ok_injective selected
  · intro i _ _ found _
    rw [noModules i] at found
    cases Result.ok_injective found
  · intro i entry slot key selected fetched
    rw [noArtifacts i] at selected
    cases Result.ok_injective selected
  · intro event
    refine ⟨⟨fun _ => none, ?_, ?_, ?_⟩⟩
    · intro k n o read _
      cases read
    · intro k o read
      cases read
    · intro i entry slot key selected fetched
      rw [noArtifacts i] at selected
      cases Result.ok_injective selected

  · rw [viewsAt]
    rfl
  · refine ⟨fun i _ found => ?_, fun {i _ _} found _ => ?_⟩ <;>
      rw [noModules i] at found <;> cases Result.ok_injective found
  · rw [viewsAt]
    exact BaseLenWF.default identitiesAt
  · rw [viewsAt]
    apply UScalar.eq_of_val_eq
    change identities.len.val = closures.len.val
    rw [closureEmpty]
    unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at identitiesAt
    cases Result.ok_injective identitiesAt
    rfl
  · intro index entry i key flag found _
    rw [noArtifacts index] at found
    cases Result.ok_injective found

/-- Input construction starts the module history with empty physical
registries, views and declaration rows. -/
theorem input_new_artifact_facts
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : parse.Input} (call : parse.Input.new threads = .ok input) :
    FreshArtifactFacts input := by
  unfold parse.Input.new at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨environment, envAt, call⟩ := bind_eq_ok call
  iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨views, viewAt, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  have returned := (Result.ok_injective call).symm
  exact fresh_artifact_facts (viewAt.trans (congrArg (fun r : parse.Input => Result.ok r.views) returned).symm)
    (envAt.trans (congrArg (fun r : parse.Input => Result.ok r.env) returned).symm)

/-- Root construction changes the root flag after the same empty
initialization. -/
theorem input_new_root_artifact_facts
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : parse.Input} (call : parse.Input.new_root threads = .ok input) :
    FreshArtifactFacts input := by
  unfold parse.Input.new_root at call
  obtain ⟨before, created, call⟩ := bind_eq_ok call
  unfold parse.Input.into_root at call
  cases Result.ok_injective call
  obtain ⟨ready, registry, ordered, history, inactive, mask, pending, zero, ordinals, identityWF, identityLength, universes⟩ := input_new_artifact_facts created
  refine ⟨⟨ready.registry, ready.quotients, ready.savedDefinitions, ready.groups⟩,
    ⟨?_, ?_, ?_, registry.ordinalInj, registry.owner⟩, ordered, ?_, inactive, mask, pending, zero, ordinals, identityWF, identityLength, universes⟩
  · exact registry.nativeInverse
  · exact registry.nativeIndexForward
  · exact registry.nameAt
  · intro event
    obtain ⟨h⟩ := history event
    exact ⟨⟨h.byKey, h.injective, h.earlier, h.placed⟩⟩

/-- The source prefix starts with the physical writer invariants and an empty
history. Root creation changes the root flag of the same freshly allocated input. -/
theorem input_new_writer_ready (arc : ArcGetMutLaw)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : parse.Input} (call : parse.Input.new threads = .ok input) :
    WriterEntryReady input ∧ SourcePartialDefinitions input := by
  have core := Layered.Session.input_new_core arc call
  exact ⟨⟨⟨_, core.rows⟩, core.keys, (input_new_artifact_facts call).1, core.store, core.levels, core.inst, core.compactNone⟩,
    fun key row found _ => by cases (env_get_rows core.rows key row).mp found⟩

theorem input_new_root_writer_ready (arc : ArcGetMutLaw)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : parse.Input} (call : parse.Input.new_root threads = .ok input) :
    WriterEntryReady input ∧ SourcePartialDefinitions input := by
  unfold parse.Input.new_root at call
  obtain ⟨before, created, call⟩ := bind_eq_ok call
  unfold parse.Input.into_root at call
  cases Result.ok_injective call
  obtain ⟨⟨rows, names, ⟨registry, quotients, definitions, groups⟩, store, levels, inst, comp⟩, partialRows⟩ :=
    input_new_writer_ready arc created
  exact ⟨⟨rows, names, ⟨registry, quotients, definitions, groups⟩, store, levels, inst, comp⟩, partialRows⟩

/-- At one event, assign the fresh physical keys their indices in the actual
row vector. Previously recorded keys retain their placements. -/
theorem RegistryHistoryAt.add_rows {before after : parse.Input} {event epoch : Nat}
    (h : RegistryHistoryAt before event) (keys : List U32)
    (fresh : ∀ key ∈ keys, h.byKey key = none)
    (registry : ∀ i entry (slot : Usize) key,
      moduleMapGet after.views.artifacts i = .ok (some entry) →
      (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) →
      moduleMapGet before.views.artifacts i = .ok (some entry) ∨ key ∈ keys) :
    ∃ next : RegistryHistoryAt after (event + 1),
      ∀ key, next.byKey key = match keys.idxOf? key with
        | some i => some ⟨epoch, event, i⟩
        | none => h.byKey key := by
  let introduced := fun (i : Nat) => Placement.mk epoch event i
  let byKey := fun key => match keys.idxOf? key with
    | some i => some (introduced i)
    | none => h.byKey key
  have indexRead {key i} (selected : keys.idxOf? key = some i) : keys[i]? = some key := by
    obtain ⟨bound, named, _⟩ := List.idxOf?_eq_some_iff.mp selected
    rw [List.getElem?_eq_getElem bound, named]
  have oldRead {key o} (read : h.byKey key = some o) : byKey key = some o := by
    have absent : key ∉ keys := fun found => by rw [fresh key found] at read; cases read
    simpa only [byKey, List.idxOf?_eq_none_iff.mpr absent] using read
  have which {key o} (read : byKey key = some o) :
      h.byKey key = some o ∨ ∃ i, keys[i]? = some key ∧ o = introduced i := by
    cases selected : keys.idxOf? key with
    | none => exact .inl (by simpa only [byKey, selected] using read)
    | some i =>
      have equal : some (introduced i) = some o := by simpa only [byKey, selected] using read
      exact .inr ⟨i, indexRead selected, (Option.some.inj equal).symm⟩
  refine ⟨⟨byKey, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro k n o left right
    rcases which left with old | ⟨i, localAt, atEvent⟩ <;>
      rcases which right with older | ⟨j, localBt, btEvent⟩
    · exact h.injective old older
    · have beforeEvent := h.earlier old
      rw [btEvent] at beforeEvent
      exact (Nat.lt_irrefl _ beforeEvent).elim
    · have beforeEvent := h.earlier older
      rw [atEvent] at beforeEvent
      exact (Nat.lt_irrefl _ beforeEvent).elim
    · have same := congrArg Placement.rowInBlock (atEvent.symm.trans btEvent)
      change i = j at same
      subst j
      exact Option.some.inj (localAt.symm.trans localBt)
  · intro k o read
    rcases which read with old | ⟨i, _, rfl⟩
    · exact (h.earlier old).trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  · intro i entry slot key found selected
    rcases registry i entry slot key found selected with retained | added
    · obtain ⟨o, earlier, time⟩ := h.placed i entry slot key retained selected
      exact ⟨o, oldRead earlier, time.trans (Nat.lt_succ_self _)⟩
    · cases atIndex : keys.idxOf? key with
      | none => exact ((List.idxOf?_eq_none_iff.mp atIndex) added).elim
      | some i => exact ⟨introduced i, by simp only [byKey, atIndex], Nat.lt_succ_self _⟩

/-- The declarations in the appended writing block enter history at the
declaration event. All previously published entries remain in the registry. -/
theorem RegistryHistoryAt.after_native_registration {before after : parse.Input} {event epoch : Nat}
    (prior : RegistryHistoryAt before event) {installed : alloc.vec.Vec U32}
    {registered : parse.views.ModuleViews}
    (trace : OwnerRegistrations installed.val before.views registered)
    (output : after.views = { registered with installed_blocks := after.views.installed_blocks })
    (fresh : ∀ key ∈ installed.val, prior.byKey key = none) :
    ∃ next : RegistryHistoryAt after (event + 1),
      ∀ key, next.byKey key = match installed.val.idxOf? key with
        | some i => some ⟨epoch, event, i⟩
        | none => prior.byKey key := by
  apply prior.add_rows installed.val fresh
  intro i entry slot key found _
  have registry : after.views.artifacts = before.views.artifacts := by
    rw [output]
    exact congrArg (fun fields => fields.2.2.1) trace.viewFields.1
  rw [registry] at found
  exact .inl found

/-- The returned registry extends retained occurrences with the directory
keys at this event. Previously installed sections retain their occurrences. -/
theorem RegistryHistoryAt.after_import {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (h : RegistryHistoryAt l.before a.event.val)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = [])
    (live : ∀ {k o}, h.byKey k = some o → l.prior k ≠ none) :
    ∃ next : RegistryHistoryAt l.after (a.event.val + 1),
      ∀ key, next.byKey key = match l.bind.rows.declarations.val.idxOf? key with
        | some i => some ⟨epoch, a.event.val, i⟩
        | none => h.byKey key := by
  apply h.add_rows l.bind.rows.declarations.val
  · intro key included
    cases checked : h.byKey key with
    | none => rfl
    | some o => exact (live checked (l.bind.local_keys_fresh arc mapErrOk l.preRows unmasked key included)).elim
  · intro i entry slot key found selected
    by_cases sameIndex : i = l.module.index
    · subst i
      obtain ⟨_, registry, packed⟩ := l.registry
      have same := Option.some.inj (Result.ok_injective (registry.symm.trans found))
      subst entry
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, declarations, _, _⟩ := packed
      exact .inr (List.mem_of_getElem? (Result.ok_injective ((declarations slot).symm.trans selected)))
    · exact .inl ((l.priorRegistry i sameIndex).symm.trans found)

/-- A writer publication preserves the original occurrences of the declarations
in its section, including when a later acquisition places them elsewhere. -/
theorem RegistryHistoryAt.after_writer {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance} {event : Nat}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) (prior : RegistryHistoryAt before event)
    (recorded : ∀ key ∈ before.views.installed_blocks.val.flatMap (·.val), ∀ row,
      env.Environment.get call.closed.env key = Result.ok (.Ok row) → ∃ o, prior.byKey key = some o) :
    ∃ next : RegistryHistoryAt after (event + 1), next.byKey = prior.byKey := by
  have registry := call.registry_lookup arc mapErr mapErrOk mark
  refine ⟨⟨prior.byKey, prior.injective, fun read => (prior.earlier read).trans (Nat.lt_succ_self _), ?_⟩, rfl⟩
  intro i entry slot key found selected
  by_cases same : i = arg.index
  · subst i
    obtain ⟨published, registered, packed⟩ := call.tables_at arc mapErr mapErrOk mark
    have entryEq := Option.some.inj (Result.ok_injective (found.symm.trans registered))
    subst entry
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, keys, _, _⟩ := packed
    have keyAt := Result.ok_injective ((keys slot).symm.trans selected)
    rw [call.section_assembly.1] at keyAt
    have member := List.mem_of_getElem? keyAt
    obtain ⟨row, found⟩ := call.member_live member
    obtain ⟨o, oAt⟩ := recorded key (by rwa [← call.blocks_at]) row found
    exact ⟨o, oAt, (prior.earlier oAt).trans (Nat.lt_succ_self _)⟩
  · rw [registry, ite_eq_right same] at found
    obtain ⟨o, oAt, bound⟩ := prior.placed i entry slot key found selected
    exact ⟨o, oAt, bound.trans (Nat.lt_succ_self _)⟩

/-- Build the receiver witness using recorded registry entries and row
occurrences, deriving the qualified address lookup and its exact domain. -/
theorem receiver_at_return_of_history {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (reachable : ∀ before, a.before = some before →
      (∃ prior, EnvRows before.env prior) ∧ before.views.partial_definitions.val = [] ∧
        ClosureOrder before.views ∧ RegistryOwnership before)
    (history : ∀ before, a.before = some before → Nonempty (RegistryHistoryAt before a.event.val)) :
    Nonempty (ReceiverAt I a) := by
  apply receiver_at_return_of_ready run a arc mapErr mapErrOk
  · intro before read
    obtain ⟨rows, unmasked, closure, _⟩ := reachable before read
    exact ⟨rows, unmasked, closure⟩
  · intro l
    obtain ⟨_, unmasked, _, ownership⟩ := reachable l.before l.source
    obtain ⟨h⟩ := history l.before l.source
    refine ⟨h.byKey, predecessorAddresses_of_ownership ownership ?_ h.injective ?_⟩
    · rintro addr key ⟨_, i, entry, slot, _, reg, _, _, _, _, fetched⟩
      exact h.placed i entry slot key reg fetched
    · intro addr key read
      exact l.dependency_foreign arc mapErrOk unmasked ownership read

end Layered.Check.ModuleCodec
