import Layered.Check.ModulePayloadStore
import Layered.Check.DeclareFrames
import Layered.Check.InstallUninterpreted
import Layered.Check.ValidateFrameProof
import Layered.Session.CoreCalls

/-! # Physical readiness along a module source prefix -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session

namespace Layered.Check.ModuleCodec

/-- Physical declaration keys named by installed sections have a row in
the current environment, including at a masked occurrence. -/
def RegistryRowsLive (input : parse.Input) : Prop :=
  ∀ i entry (slot : Usize) key, moduleMapGet input.views.artifacts i = Result.ok (some entry) →
    (alloc.sync.Arc.deref entry).rows.get .Declarations slot = Result.ok (some key) →
    ∃ row, env.Environment.get input.env key = Result.ok (.Ok row)

/-- Pending writer keys can be supplied by a live row or a row in the
temporary mask that the writer restores before encoding. -/
private def PendingRowAt (input : parse.Input) (key : U32) : Prop :=
  ∃ row, env.Environment.get input.env key = Result.ok (.Ok row) ∨
    (row ∈ input.views.partial_definitions.val ∧ row.name = key)

/-- The selected occurrence map covers pending rows and resolves to live
declarations. Publication and registration use this same map. -/
def ModuleHistoryAt {input : parse.Input} {event : Nat} (history : RegistryHistoryAt input event) : Prop :=
  (∀ key ∈ input.views.installed_blocks.val.flatMap (·.val),
    PendingRowAt input key → ∃ occ, history.byKey key = some occ) ∧
  ∀ key occ, history.byKey key = some occ →
    ∃ row, env.Environment.get input.env key = Result.ok (.Ok row)

private theorem ModuleHistoryAt.frame {before after : parse.Input} {event next : Nat}
    {prior : RegistryHistoryAt before event} (history : ModuleHistoryAt prior) (advance : event ≤ next)
    (registry : ∀ key, moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key)
    (mask : after.views.partial_definitions.val = before.views.partial_definitions.val)
    (blocks : after.views.installed_blocks.val = before.views.installed_blocks.val)
    (retained : ∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) ↔
      env.Environment.get before.env key = Result.ok (.Ok row)) :
    ∃ reached : RegistryHistoryAt after next, ModuleHistoryAt reached ∧ reached.byKey = prior.byKey := by
  obtain ⟨reached, coordinate⟩ := prior.transport advance registry
  refine ⟨reached, ⟨?_, ?_⟩, coordinate⟩
  · intro key member read
    obtain ⟨row, found | ⟨saved, same⟩⟩ := read
    · rw [coordinate]
      exact history.1 key (blocks ▸ member) ⟨row, .inl ((retained key row).mp found)⟩
    · rw [coordinate]
      exact history.1 key (blocks ▸ member) ⟨row, .inr ⟨mask ▸ saved, same⟩⟩
  · intro key occ found
    rw [coordinate] at found
    obtain ⟨row, read⟩ := history.2 key occ found
    exact ⟨row, (retained key row).mpr read⟩

/-- State carried at the next event of a source input. The history records
the installed registry coordinates that a later section can read. -/
structure ModuleInputAt (input : parse.Input) (event : Nat) : Prop where
  ready : WriterEntryReady input
  partials : SourcePartialDefinitions input
  types : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) → TermClosed input.t row.ty
  universes : RegistryUniversesOK input
  ownership : RegistryOwnership input
  closureOrder : ClosureOrder input.views
  history : ∃ history : RegistryHistoryAt input event, ModuleHistoryAt history
  idle : input.views.current = none →
    input.views.partial_definitions.val = [] ∧ input.views.installed_blocks.val = [] ∧ input.views.next_row.val = 0
  ordinals : ModuleOrdinals input.views
  identities : BaseLenWF input.views.identities
  identityLength : input.views.identities.len = input.views.closures.len
  pendingOwners : PendingOwnerRows input.views
  savedTypes : ∀ row ∈ input.views.partial_definitions.val, TermClosed input.t row.ty
  registryRows : RegistryRowsLive input

private theorem ModuleInputAt.of_new {input : parse.Input} {event : Nat}
    (ready : WriterEntryReady input) (partials : SourcePartialDefinitions input)
    (fresh : FreshArtifactFacts input)
    (empty : ∀ key row, env.Environment.get input.env key ≠ Result.ok (.Ok row)) :
    ModuleInputAt input event := by
  obtain ⟨_, owners, order, histories, _, masks, blocks, next, ordinals, identities, len, univs⟩ := fresh
  obtain ⟨initial⟩ := histories 0
  obtain ⟨history, sameHistory⟩ := initial.transport (Nat.zero_le event) (fun _ => rfl)
  refine ⟨ready, partials, fun key row found => (empty key row found).elim, univs, owners, order,
    ⟨history, by simp [blocks], ?_⟩, fun _ => ⟨masks, blocks, next⟩, ordinals, identities, len,
    PendingOwnerRows.empty next blocks, by simp [masks], ?_⟩
  · intro key occ recorded
    rw [sameHistory] at recorded
    exact (Nat.not_lt_zero _ (initial.earlier recorded)).elim
  · intro i e slot key found selected
    obtain ⟨_, _, impossible⟩ := initial.placed i e slot key found selected
    exact (Nat.not_lt_zero _ impossible).elim

theorem ModuleInputAt.new_input (arc : ArcGetMutLaw)
    {threads : NonZeroUsize} {input : parse.Input} {event : Nat}
    (call : parse.Input.new threads = Result.ok input) : ModuleInputAt input event := by
  obtain ⟨ready, partials⟩ := input_new_writer_ready arc call
  apply of_new ready partials (input_new_artifact_facts call)
  intro key row found
  cases ((env_get_rows (input_new_core arc call).rows key row).mp found)

theorem ModuleInputAt.new_root (arc : ArcGetMutLaw)
    {threads : NonZeroUsize} {input : parse.Input} {event : Nat}
    (call : parse.Input.new_root threads = Result.ok input) : ModuleInputAt input event := by
  have rooted := input_new_root_writer_ready arc call
  have fresh := input_new_root_artifact_facts call
  apply of_new rooted.1 rooted.2 fresh
  intro key row found
  unfold parse.Input.new_root at call
  obtain ⟨before, created, call⟩ := bind_eq_ok call
  unfold parse.Input.into_root at call
  cases Result.ok_injective call
  cases ((env_get_rows (input_new_core arc created).rows key row).mp found)

/-- A returned state with the same logical view reads and physical rows
carries the saved history forward, even when its journals have changed. -/
theorem ModuleInputAt.reads_frame {before after : parse.Input} {event next : Nat}
    (entry : ModuleInputAt before event) (ready : WriterEntryReady after)
    (owners : OwnerRegistryFrame before.views after.views)
    (registry : ∀ key, moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key)
    (mask : after.views.partial_definitions.val = before.views.partial_definitions.val)
    (active : after.views.current = before.views.current)
    (blocks : after.views.installed_blocks.val = before.views.installed_blocks.val)
    (rowIndex : after.views.next_row = before.views.next_row)
    (retained : ∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) ↔
      env.Environment.get before.env key = Result.ok (.Ok row))
    (nodes : ArenaExtends before.t.scope.nodes after.t.scope.nodes)
    (levels : ArenaExtends before.t.u.levels after.t.u.levels)
    (advance : event ≤ next) : ModuleInputAt after next := by
  obtain ⟨history, prior⟩ := entry.history
  obtain ⟨history', reached, _⟩ := prior.frame advance registry mask blocks retained
  refine ⟨ready, fun key row found flag => entry.partials key row ((retained key row).mp found) flag,
    ?_, entry.universes.frame registry levels entry.ready.levels ready.levels,
    entry.ownership.of_frame owners registry, entry.closureOrder.of_closures_eq owners.1, ⟨history', reached⟩,
    ?_, entry.ordinals.congr (congrArg storage.Base.len owners.1) owners.2.2.2.2.1,
    owners.2.1.symm ▸ entry.identities,
    ?_, ?_, ?_, ?_⟩
  · intro key row found
    obtain ⟨raw, read, bound⟩ := entry.types key row ((retained key row).mp found)
    exact ⟨raw, read.mono nodes, bound⟩
  · intro inactive
    rw [mask, blocks, rowIndex]
    exact entry.idle (active.symm.trans inactive)
  · rw [owners.2.1, owners.1]
    exact entry.identityLength
  · unfold PendingOwnerRows
    rw [blocks, rowIndex, active]
    exact ⟨entry.pendingOwners.1, fun ordinal current index key selected => by
      obtain ⟨slot, reads, eq, room⟩ := entry.pendingOwners.2 ordinal current index key selected
      exact ⟨slot, (owners.2.2.2.2.2 key).trans reads, eq, room⟩⟩
  · intro row member
    obtain ⟨raw, read, bound⟩ := entry.savedTypes row (mask ▸ member)
    exact ⟨raw, read.mono nodes, bound⟩
  · intro i e slot key found selected
    obtain ⟨row, existsOnEntry⟩ := entry.registryRows i e slot key ((registry i) ▸ found) selected
    exact ⟨row, (retained key row).mpr existsOnEntry⟩

/-- Term growth and a retained declaration table carry the same published
occurrences while temporary name routes are updated. -/
theorem ModuleInputAt.keep_rows {before after : parse.Input} {event next : Nat}
    (entry : ModuleInputAt before event) (ready : WriterEntryReady after)
    (views : (moduleViewFields after.views, decodeOwnerFields after.views) =
      (moduleViewFields before.views, decodeOwnerFields before.views))
    (retained : ∀ key row, env.Environment.get after.env key = Result.ok (.Ok row) ↔
      env.Environment.get before.env key = Result.ok (.Ok row))
    (nodes : ArenaExtends before.t.scope.nodes after.t.scope.nodes)
    (levels : ArenaExtends before.t.u.levels after.t.u.levels)
    (advance : event ≤ next) : ModuleInputAt after next := by
  have mask : after.views.partial_definitions = before.views.partial_definitions := congrArg (fun fields => fields.1.1) views
  have active : after.views.current = before.views.current := congrArg (fun fields => fields.1.2.1) views
  have blocks : after.views.installed_blocks = before.views.installed_blocks := congrArg (fun fields => fields.1.2.2.2) views
  have rowIndex : after.views.next_row = before.views.next_row := congrArg (fun fields => fields.2.1) views
  have identities : after.views.identities = before.views.identities := congrArg (fun fields => fields.2.2.1) views
  have ownerMap : after.views.owners = before.views.owners := congrArg (fun fields => fields.2.2.2.1) views
  have closures : after.views.closures = before.views.closures := congrArg (fun fields => fields.2.2.2.2.1) views
  have modulesAt : after.views.modules = before.views.modules := congrArg (fun fields => fields.2.2.2.2.2.1) views
  have artifacts : after.views.artifacts = before.views.artifacts :=
    congrArg (fun fields => fields.1.2.2.1) views
  have registry key : moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key := by
    rw [artifacts]
  have modules key : moduleMapGet after.views.modules key = moduleMapGet before.views.modules key := by
    rw [modulesAt]
  have owners : OwnerRegistryFrame before.views after.views :=
    ⟨closures, identities, congrArg (fun fields => fields.2.2.2.2.2.2.1) views,
      congrArg (fun fields => fields.2.2.2.2.2.2.2) views, modules, fun key => by rw [ownerMap]⟩
  exact entry.reads_frame ready owners registry (congrArg alloc.vec.Vec.val mask) active
    (congrArg alloc.vec.Vec.val blocks) rowIndex retained nodes levels advance

private theorem ModuleInputAt.reframe {before after : parse.Input} {event next : Nat}
    (entry : ModuleInputAt before event) (views : after.views = before.views)
    (envAt : after.env = before.env) (terms : after.t = before.t) (elapsed : event ≤ next) :
    ModuleInputAt after next := by
  obtain ⟨prior, table⟩ := entry.ready.rows
  have kept : EnvRows after.env prior := envAt.symm ▸ table
  have ready : WriterEntryReady after := ⟨⟨prior, kept⟩, envAt.symm ▸ entry.ready.names,
    entry.ready.artifacts.rows_frame table kept (congrArg moduleViewFields views), terms.symm ▸ entry.ready.store,
    terms.symm ▸ entry.ready.levels, terms.symm ▸ entry.ready.inst⟩
  exact entry.keep_rows ready (congrArg (fun v => (moduleViewFields v, decodeOwnerFields v)) views) (fun _ _ => by rw [envAt])
    (terms.symm ▸ .refl _) (terms.symm ▸ .refl _) elapsed

theorem ModuleInputAt.take_release {before after : parse.Input} {event : Nat} {flag : Bool}
    (entry : ModuleInputAt before event)
    (call : parse.Input.take_large_checking_release before = Result.ok (flag, after)) :
    ModuleInputAt after (event + 1) := by
  simp only [parse.Input.take_large_checking_release, core.mem.take,
    core.default.DefaultBool.default, bind_ok] at call
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact entry.reframe rfl rfl rfl (Nat.le_succ _)

theorem ModuleInputAt.release_mem {before after : parse.Input} {event : Nat}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (unpacked : InputUnpacked before)
    (call : parse.Input.release_checking_memory before = Result.ok (status, after)) :
    ModuleInputAt after (event + 1) := by
  have frame := release_checking_memory_frame arc unpacked call
  have views := congrArg parse.Input.views frame
  have envAt := congrArg parse.Input.env frame
  have termAt := congrArg parse.Input.t frame
  exact entry.reframe views envAt termAt (Nat.le_succ _)

theorem ModuleInputAt.level {before after : parse.Input} {event : Nat} {level : level_ast.Univ} {key : U32}
    (entry : ModuleInputAt before event) (call : parse.Input.level before level = Result.ok (key, after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨ready, views⟩ := entry.ready.level call
  obtain ⟨step, returned⟩ := input_level_call call
  obtain ⟨terms, _, _, _, levels, _⟩ := terms_level_ok entry.ready.store entry.ready.levels entry.ready.inst step
  have scope : after.t.scope = before.t.scope := by rw [terms]
  have envAt := congrArg parse.Input.env returned
  change after.env = before.env at envAt
  exact entry.keep_rows ready (congrArg (fun v => (moduleViewFields v, decodeOwnerFields v)) views) (fun _ _ => by rw [envAt])
    (scope.symm ▸ .refl _) levels (Nat.le_succ _)

theorem ModuleInputAt.node {before after : parse.Input} {event : Nat} {node : expr_ast.Node} {key : U32}
    (entry : ModuleInputAt before event)
    (live : NodeHandlesLive (arenaLen before.env.name_keys) (arenaLen before.t.u.levels)
      (arenaLen before.t.scope.nodes) node)
    (call : parse.Input.node before node = Result.ok (key, after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨ready, views⟩ := entry.ready.node live call
  obtain ⟨step, returned⟩ := input_node_call call
  obtain ⟨raw, decoded⟩ := rawOfNode_live entry.ready.store live
  obtain ⟨_, nodes, univs, _⟩ := terms_node_store_ok entry.ready.store decoded step
  have levels : after.t.u.levels = before.t.u.levels := congrArg term.Universes.levels univs
  have envAt := congrArg parse.Input.env returned
  change after.env = before.env at envAt
  exact entry.keep_rows ready (congrArg (fun v => (moduleViewFields v, decodeOwnerFields v)) views) (fun _ _ => by rw [envAt])
    nodes (levels.symm ▸ .refl _) (Nat.le_succ _)

private theorem ModuleInputAt.intern_kept {before after : parse.Input} {event : Nat}
    (entry : ModuleInputAt before event) (ready : WriterEntryReady after)
    (returned : after = { before with env := after.env })
    (kept : DeclsKept before.env after.env) : ModuleInputAt after (event + 1) := by
  obtain ⟨rows, table⟩ := entry.ready.rows
  have afterTable := table.kept kept
  have views := congrArg parse.Input.views returned
  have terms := congrArg parse.Input.t returned
  change after.views = before.views at views
  change after.t = before.t at terms
  exact entry.keep_rows ready (congrArg (fun v => (moduleViewFields v, decodeOwnerFields v)) views) (fun key row =>
    (env_get_rows afterTable key row).trans (env_get_rows table key row).symm)
    (terms.symm ▸ .refl _) (terms.symm ▸ .refl _) (Nat.le_succ _)

theorem ModuleInputAt.str_name {before after : parse.Input} {event : Nat} {pre key : U32} {part : Str}
    (entry : ModuleInputAt before event) (parent : pre.val < arenaLen before.env.name_keys)
    (utf8 : ∃ spelling, strToUTF8? part = some spelling)
    (call : parse.Input.str_name before pre part = Result.ok (key, after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨intern, returned⟩ := input_str_name_call call
  exact entry.intern_kept (entry.ready.str_name parent utf8 call).1 returned (intern_name_kept intern)

theorem ModuleInputAt.num_name {before after : parse.Input} {event : Nat} {pre key : U32}
    {part : num_bigint.biguint.BigUint}
    (entry : ModuleInputAt before event) (parent : pre.val < arenaLen before.env.name_keys)
    (call : parse.Input.num_name before pre part = Result.ok (key, after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨intern, returned⟩ := input_num_name_call call
  exact entry.intern_kept (entry.ready.num_name parent call).1 returned (intern_name_kept intern)

private theorem name_native_keeps_input {before after : parse.Input} {module : U32} {text : Str}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : parse.views.Input.name_native_module before module text = Result.ok (status, after)) :
    after = { before with views := { before.views with
      native_modules := after.views.native_modules
      native_indices := after.views.native_indices } } := by
  unfold parse.views.Input.name_native_module at call
  unwind call
  all_goals
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl

/-- A successful native-name registration reads back the spelling it stored. -/
theorem name_native_module_returns_read {before after : parse.Input} {module : U32} {text : Str}
    (call : parse.views.Input.name_native_module before module text = Result.ok (.Ok (), after)) :
    parse.views.Input.native_module_name after module = Result.ok (some text) := by
  unfold parse.views.Input.name_native_module at call
  obtain ⟨status, _, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
    dsimp only at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    · obtain ⟨empty, _, call⟩ := bind_eq_ok call
      cases empty with
      | true =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases (Prod.mk.inj (Result.ok_injective call)).1
      | false =>
        obtain ⟨inUse, _, call⟩ := bind_eq_ok call
        cases inUse with
        | true =>
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases (Prod.mk.inj (Result.ok_injective call)).1
        | false =>
          obtain ⟨usedIndex, _, call⟩ := bind_eq_ok call
          cases usedIndex with
          | true =>
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases (Prod.mk.inj (Result.ok_injective call)).1
          | false =>
            obtain ⟨usedName, _, call⟩ := bind_eq_ok call
            cases usedName with
            | true =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              cases (Prod.mk.inj (Result.ok_injective call)).1
            | false =>
                obtain ⟨stored, copied, call⟩ := bind_eq_ok call
                simp only [alloc.sync.Arc.clone, lift, bind_ok] at call
                obtain ⟨modules, wroteModule, call⟩ := bind_eq_ok call
                obtain ⟨_, _, call⟩ := bind_eq_ok call
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
                have spelling : alloc.sync.Arc.as_ref stored = text := by
                  unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at copied
                  exact congrArg alloc.sync.Arc.as_ref (Result.ok_injective copied).symm
                have moduleAt : moduleMapGet modules module = Result.ok (some stored) := by
                  simpa only [id_eq, eq_self, ↓reduceIte] using
                    map_get_insert _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
                      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 wroteModule module
                rw [native_name_get]
                change Std.bind (moduleMapGet modules module) (fun a => Result.ok (a.map alloc.sync.Arc.as_ref)) = _
                simp only [moduleAt, bind_ok, Option.map_some, spelling]

private theorem env_new_decls_empty {environment : env.Environment}
    (call : env.Environment.new = Result.ok environment) : MapEmpty environment.decls := by
  unfold env.Environment.new at call
  obtain ⟨base, baseAt, call⟩ := bind_eq_ok call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨map, setMap⟩, mapAt, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨updated, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rw [name_map_mut_decls mapAt updated]
  unfold env.Environment.Insts.CoreDefaultDefault.default at baseAt
  obtain ⟨decls, declsAt, baseAt⟩ := bind_eq_ok baseAt
  iterate 8 obtain ⟨_, _, baseAt⟩ := bind_eq_ok baseAt
  cases Result.ok_injective baseAt
  unfold alloc.sync.Arc.default at declsAt
  exact (mapEmpty_default declsAt).1

private theorem input_new_quiet {threads : NonZeroUsize} {input : parse.Input}
    (call : parse.Input.new threads = Result.ok input) :
    input.root = false ∧ input.transaction_failed = false ∧ input.pending.val = [] ∧
      input.pending_batch = none ∧ input.jobs.val = [] ∧
      parse.views.ModuleViews.Insts.CoreDefaultDefault.default = Result.ok input.views := by
  unfold parse.Input.new at call
  iterate 8 obtain ⟨_, _, call⟩ := bind_eq_ok call
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨views, viewAt, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl, rfl, rfl, rfl, viewAt⟩

/-- A fresh ordinary input and a returning native-name registration supply
the preflight and empty-work conditions for the first artifact opening. -/
theorem first_open_preflight {threads : NonZeroUsize} {input named : parse.Input}
    {arg : parse.artifact.Module}
    (created : parse.Input.new threads = Result.ok input)
    (namedCall : parse.views.Input.name_native_module input arg.index arg.name = Result.ok (.Ok (), named)) :
    parse.Input.ensure_publishes named = Result.ok (.Ok ()) ∧ OpenPreflight named arg ∧
    named.pending.val = [] ∧ named.pending_batch = none ∧ named.jobs.val = [] := by
  obtain ⟨root, ready, pending, batch, jobs, viewAt⟩ := input_new_quiet created
  obtain ⟨current, _, _, _, _, _, _, ownerBase, ownerEntries, _, _⟩ := views_default_idle viewAt
  have ownerLen := owner_idle_len ownerBase ownerEntries
  have registered := name_native_module_returns_read namedCall
  have frame := name_native_keeps_input namedCall
  have decls := (env_new_decls_empty (input_new_env created)).len
  refine ⟨?_, ⟨?_, ?_, registered, ?_⟩, ?_⟩
  · rw [frame]
    simp [parse.Input.ensure_publishes, root]
  · rw [frame]
    simp [parse.transaction.Input.transaction_ready, ready]
  · rw [frame]
    simp [parse.views.Input.in_module, core.option.Option.is_some, current]
  · rw [frame]
    unfold parse.views.Input.has_unowned_declarations env.Environment.impl.decls
    simp only [bind_ok, alloc.sync.Arc.deref, decls, ownerLen, bne_self_eq_false]
  · exact ⟨by rw [frame]; exact pending, by rw [frame]; exact batch, by rw [frame]; exact jobs⟩


/-- A live mark prevents changes to the native identity tables. -/
theorem name_native_module_active_mark {before after : parse.Input} {module : U32} {text : Str}
    {owner : U64} {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (active : before.transaction = some owner)
    (call : parse.views.Input.name_native_module before module text = Result.ok (status, after)) :
    after = before := by
  unfold parse.views.Input.name_native_module at call
  obtain ⟨ready, _, call⟩ := bind_eq_ok call
  cases ready with
  | Err _ => exact (Prod.mk.inj (Result.ok_injective call)).2.symm
  | Ok _ =>
    simp only [active, core.option.Option.is_some, Option.isSome, ↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    exact (Prod.mk.inj (Result.ok_injective call)).2.symm

theorem ModuleInputAt.name_native {before after : parse.Input} {event : Nat} {module : U32} {text : Str}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (entry : ModuleInputAt before event)
    (call : parse.views.Input.name_native_module before module text = Result.ok (status, after)) :
    ModuleInputAt after (event + 1) := by
  have returned := name_native_keeps_input call
  let renamed := { before with views := { before.views with
    native_modules := after.views.native_modules
    native_indices := after.views.native_indices } }
  change after = renamed at returned
  have owned := entry.ownership.name_native_module call
  rw [returned] at owned
  have ready : WriterEntryReady renamed :=
    ⟨entry.ready.rows, entry.ready.names, returned ▸ name_native_module_ready call entry.ready.artifacts,
      entry.ready.store, entry.ready.levels, entry.ready.inst⟩
  obtain ⟨history, recorded, live⟩ := entry.history
  obtain ⟨history', sameHistory⟩ := history.transport (after := renamed) (Nat.le_succ _) (fun _ => rfl)
  exact returned.symm ▸ ⟨ready, entry.partials, entry.types, entry.universes, owned, entry.closureOrder.of_closures_eq rfl,
    ⟨history', by rw [sameHistory]; exact recorded, by rw [sameHistory]; exact live⟩, entry.idle, entry.ordinals, entry.identities,
    entry.identityLength, entry.pendingOwners, entry.savedTypes, entry.registryRows⟩

private theorem enter_inactive {before after : parse.Input} {module : U32} {text : Str}
    {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after)) :
    before.views.current = none := by
  unfold parse.views.Input.enter_module_view at call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  · split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · rename_i inactive
      cases current : before.views.current with
      | none => rfl
      | some o => exact (inactive (by simp [core.option.Option.is_some, current])).elim

/-- An accepted module entry retains the registry at its actual old keys and
replaces a masked row only by an axiom with the original closed type. -/
theorem ModuleInputAt.enter_module {before after : parse.Input} {event : Nat} {module : U32} {text : Str}
    {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨empty, pending, zero⟩ := entry.idle (enter_inactive call)
  obtain ⟨prior, table⟩ := entry.ready.rows
  obtain ⟨effective, rows, mask, active, registry, blocks, registered, owner, ⟨registration⟩, modules, closures,
    current, identities, nextRow, owners, nativeNames, nativeKeys, terms, work, names, _⟩ :=
    enter_module_mask_frame arc table empty call
  have readRegistry key : moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key := by
    rw [registry]
  have namesOK := entry.ready.names.congr_names (congrArg Prod.fst names) (congrArg (fun f => f.2.1) names)
    (congrArg (fun f => f.2.2.1) names) (congrArg (fun f => f.2.2.2) names)
  have artifacts := enter_module_artifacts_ready arc call table entry.ready.artifacts empty pending
    (fun row found flag => entry.partials row.name row ((env_get_rows table _ _).mpr found) flag)
  have phys : WriterEntryReady after := ⟨⟨effective, rows⟩, namesOK, artifacts,
    terms.symm ▸ entry.ready.store, terms.symm ▸ entry.ready.levels, terms.symm ▸ entry.ready.inst⟩
  have ownerAt (key : U32) :
      moduleMapGet after.views.modules key =
        if key = module then Result.ok (some owner) else moduleMapGet before.views.modules key := by
    rw [modules]
    exact map_get_insert _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 registration.moduleIndexInsert key
  have lookups (key : U32) : moduleMapGet after.views.modules key = moduleMapGet registered.modules key := by
    rw [modules]
  have ordinals : ModuleOrdinals after.views :=
    (registration.ordinals entry.ordinals).congr (congrArg storage.Base.len closures) lookups
  have owned : RegistryOwnership after := by
    have nativeAt key : parse.views.Input.native_module_name after key = parse.views.Input.native_module_name before key := by
      rw [native_name_get, native_name_get, nativeNames]
    have indexAt (q : Str) :
        parse.views.Input.native_module_index after q = parse.views.Input.native_module_index before q := by
      unfold parse.views.Input.native_module_index
      rw [nativeKeys]
    refine ⟨fun key text h => by rw [indexAt]; exact entry.ownership.nativeInverse key text ((nativeAt key) ▸ h),
      fun text key h => by rw [nativeAt]; exact entry.ownership.nativeIndexForward text key ((indexAt text) ▸ h),
      fun key e found => by rw [indexAt]; exact entry.ownership.nameAt key e ((readRegistry key) ▸ found),
      ordinals.2, ?_⟩
    intro m e slot key found selected
    obtain ⟨old, n, atModule, atKey, atSlot⟩ :=
      entry.ownership.owner m e slot key ((readRegistry m) ▸ found) selected
    have different : m ≠ module := by
      intro same
      subst m
      rw [registration.indexFresh] at atModule
      cases Result.ok_injective atModule
    exact ⟨old, n, by rwa [ownerAt, ite_eq_right different], by rwa [owners], atSlot⟩
  obtain ⟨history, recorded, live⟩ := entry.history
  obtain ⟨oldHistory, sameHistory⟩ := history.transport (Nat.le_succ _) readRegistry
  have keepKey key (read : ∃ row, env.Environment.get before.env key = Result.ok (.Ok row)) :
      ∃ row, env.Environment.get after.env key = Result.ok (.Ok row) := by
    by_cases saved : ∃ original ∈ after.views.partial_definitions.val, original.name = key
    · obtain ⟨original, member, same⟩ := saved
      obtain ⟨_, _, effectiveRow, marked, _, _, _⟩ := mask.1 original member
      exact ⟨effectiveRow, (env_get_rows rows key effectiveRow).mpr (same ▸ marked)⟩
    · obtain ⟨old, installed⟩ := read
      have outside original (member : original ∈ after.views.partial_definitions.val) : original.name ≠ key :=
        fun same => saved ⟨original, member, same⟩
      exact ⟨old, (env_get_rows rows key old).mpr ((mask.2 key outside).trans
        ((env_get_rows table key old).mp installed))⟩
  obtain ⟨identityGrowth, _⟩ := base_push_extends_and_index entry.identities registration.identityAppend
  have identityLen : after.views.identities.len = after.views.closures.len := by
    rw [identities, closures]
    apply UScalar.eq_of_val_eq
    rw [base_push_len_succ registration.identityAppend, base_push_len_succ registration.closureAppend,
      entry.identityLength]
  refine ⟨phys, entry.partials.enter_module arc table empty call, ?_,
    entry.universes.frame readRegistry (terms.symm ▸ .refl _) entry.ready.levels phys.levels,
    owned, (registration.closureOrder entry.closureOrder).of_closures_eq closures,
    ⟨oldHistory, by simp [blocks, pending], fun key occ found => keepKey key (live key occ (sameHistory ▸ found))⟩, (fun absent => by rw [current] at absent; cases absent),
    ordinals, identities.symm ▸ identityGrowth.2.1, identityLen,
    PendingOwnerRows.empty (by rw [nextRow, zero]) (by rw [blocks, pending]), ?_, ?_⟩
  · intro key row found
    have installed := (env_get_rows rows key row).mp found
    by_cases saved : ∃ original ∈ after.views.partial_definitions.val, original.name = key
    · obtain ⟨original, member, same⟩ := saved
      obtain ⟨old, _, masked, marked, _, _, sameType⟩ := mask.1 original member
      have rowAt : masked = row := Option.some.inj (by rwa [← same, marked] at installed)
      rw [← rowAt, sameType, terms]
      exact entry.types _ _ ((env_get_rows table _ _).mpr old)
    · have external original (member : original ∈ after.views.partial_definitions.val) : original.name ≠ key :=
        fun same => saved ⟨original, member, same⟩
      rw [terms]
      exact entry.types key row ((env_get_rows table _ _).mpr ((mask.2 key external).symm.trans installed))
  · intro row member
    rw [terms]
    exact entry.types _ _ ((env_get_rows table _ _).mpr (mask.1 row member).1)
  · intro i e slot key found selected
    exact keepKey key (entry.registryRows i e slot key ((readRegistry i) ▸ found) selected)

/-- An accepted opening builds an unpacked local route, retains both lookup
backings, and installs the closure at the active ordinal. -/
theorem ModuleInputAt.spelling_fields_at_entry {before after : parse.Input} {event : Nat}
    {module : U32} {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after)) :
    after.views.local.flat = none ∧ after.env.name_map = before.env.name_map ∧
      after.views.owners = before.views.owners ∧
      ∀ cur, after.views.current = some cur →
        ∃ words, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index after.views.closures
          (UScalar.cast .Usize cur) = Result.ok words := by
  obtain ⟨prior, table⟩ := entry.ready.rows
  obtain ⟨_, _, _, _, _, _, registered, owner, ⟨registration⟩, _, closures, current, _, _, owners,
    _, _, _, _, names, localMap, _⟩ := enter_module_mask_frame arc table (entry.idle (enter_inactive call)).1 call
  refine ⟨localMap, congrArg (fun fields => fields.2.1) names, owners, ?_⟩
  intro cur active
  have same := Option.some.inj (active.symm.trans current)
  subst cur
  have atAppend : UScalar.cast .Usize owner = before.views.closures.len := by
    apply UScalar.eq_of_val_eq
    rw [show (UScalar.cast .Usize owner).val = owner.val by scalar_tac, registration.ordinalAtEnd]
  refine ⟨registration.closure, ?_⟩
  rw [closures, atAppend]
  exact (base_push_extends_and_index entry.closureOrder.length registration.closureAppend).2

/-- The selected module's closure and the returning owner lookup supply
the scoped spelling route on the receiver returned by view entry. -/
theorem ModuleInputAt.spelling_route_at_entry {before after : parse.Input} {event : Nat} {module : U32}
    {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (unpacked : before.env.name_map.flat = none)
    (ownerLookup : ∀ key, ∃ owner, storage.packed.OwnerMap.lookup_entry before.views.owners key = Result.ok owner)
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after)) :
    after.env.name_map.flat = none ∧ SpellingRouteTotal after := by
  obtain ⟨localMap, nameMap, owners, closure⟩ := entry.spelling_fields_at_entry arc call
  exact ⟨(congrArg (·.flat) nameMap).trans unpacked,
    .of_owner_lookup localMap (fun _ _ key _ => by rw [owners]; exact ownerLookup key) closure⟩

private theorem enter_root_binds {before after : parse.Input} {module : U32}
    {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (call : parse.views.Input.enter_root_view before module text imports axioms = Result.ok (.Ok (), after)) :
    ∃ entered,
      parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), entered) ∧
      after = { entered with root_view := some module } := by
  unfold parse.views.Input.enter_root_view at call
  obtain ⟨check, _, call⟩ := bind_eq_ok call
  cases check with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
    cases hRoot : before.root
    · simp only [hRoot, Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    · simp only [hRoot, ↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases (Prod.mk.inj (Result.ok_injective call)).1
      · obtain ⟨⟨verdict, live⟩, entered, call⟩ := bind_eq_ok call
        cases verdict with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
        | Ok _ =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          exact ⟨_, entered, rfl⟩

/-- Successful root entry returns the ordinary module entry with the root
observation set to that module index. -/
theorem ModuleInputAt.enter_root {before after : parse.Input} {event : Nat} {module : U32}
    {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.views.Input.enter_root_view before module text imports axioms = Result.ok (.Ok (), after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨_, opened, rfl⟩ := enter_root_binds call
  exact (entry.enter_module arc opened).reframe rfl rfl rfl (Nat.le_refl _)

/-- The root observation leaves the active module route selected at opening. -/
theorem ModuleInputAt.spelling_route_at_root {before after : parse.Input} {event : Nat} {module : U32}
    {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (unpacked : before.env.name_map.flat = none)
    (ownerLookup : ∀ key, ∃ owner, storage.packed.OwnerMap.lookup_entry before.views.owners key = Result.ok owner)
    (call : parse.views.Input.enter_root_view before module text imports axioms = Result.ok (.Ok (), after)) :
    after.env.name_map.flat = none ∧ SpellingRouteTotal after := by
  obtain ⟨_, opened, rfl⟩ := enter_root_binds call
  obtain ⟨nameMap, route⟩ := entry.spelling_route_at_entry arc unpacked ownerLookup opened
  exact ⟨nameMap, route.of_frame rfl (fun _ _ => rfl)⟩

/-- Opening a mark on the returned flush receiver freezes its arenas and
keeps the physical rows and registry history. -/
theorem ModuleInputAt.checkpoint_after_flush {before after : parse.Input} {event : Nat}
    {owner : Option U64} {cp : parse.transaction.Checkpoint}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.transaction.Input.checkpoint_after_flush before owner = Result.ok (.Ok cp, after)) :
    ModuleInputAt after event := by
  obtain ⟨_, freeze, began, _, views, _⟩ := checkpoint_after_flush_frame call
  obtain ⟨owners, rowIndex, _, _, active, blocks, mask, registry⟩ := checkpoint_views_begin_frame views
  obtain ⟨rows, table⟩ := entry.ready.rows
  have kept := begin_env_rows arc table began
  obtain ⟨agree, displays, keys⟩ := begin_env_agrees arc entry.ready.names.tables.1
    entry.ready.names.tables.2.1 began
  obtain ⟨store, levels, memo, nodesAt, _, levelsAt, _⟩ := terms_freeze_ok
    entry.ready.store entry.ready.levels entry.ready.inst (fun _ _ _ h => arc _ _ _ h) freeze
  have keepNodes : ArenaExtends before.t.scope.nodes after.t.scope.nodes := by
    intro slot cell found
    simpa only [nodesAt] using found
  have keepLevels : ArenaExtends before.t.u.levels after.t.u.levels := by
    intro slot cell found
    simpa only [levelsAt] using found
  have artifacts := entry.ready.artifacts.reads_frame table kept registry
    (congrArg alloc.vec.Vec.val mask) (congrArg alloc.vec.Vec.val blocks)
  have ready : WriterEntryReady after :=
    ⟨⟨rows, kept⟩, entry.ready.names.agree agree displays keys, artifacts, store, levels, memo⟩
  exact entry.reads_frame ready owners registry (congrArg alloc.vec.Vec.val mask) active
    (congrArg alloc.vec.Vec.val blocks) rowIndex
    (fun key row => (env_get_rows kept key row).trans (env_get_rows table key row).symm)
    keepNodes keepLevels (Nat.le_refl _)

theorem ModuleInputAt.checkpoint_after_flush_routes {before after : parse.Input} {event : Nat}
    {owner : Option U64} {cp : parse.transaction.Checkpoint}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.transaction.Input.checkpoint_after_flush before owner = Result.ok (.Ok cp, after)) :
    after.env.name_map.flat = before.env.name_map.flat ∧
      ∀ key, storage.packed.OwnerMap.lookup_entry after.views.owners key =
        storage.packed.OwnerMap.lookup_entry before.views.owners key := by
  obtain ⟨_, _, began, _, views, _⟩ := checkpoint_after_flush_frame call
  obtain ⟨agree, _, _⟩ := begin_env_agrees arc entry.ready.names.tables.1 entry.ready.names.tables.2.1 began
  exact ⟨agree.2.2.2.1, (checkpoint_views_begin_frame views).1.2.2.2.2.2⟩

/-- A successful checkpoint keeps every registered key, while the actual
settlement can grow the level and term arenas. -/
theorem ModuleInputAt.checkpoint {before after : parse.Input} {event : Nat} {cp : parse.transaction.Checkpoint}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after)) :
    ModuleInputAt after event := by
  obtain ⟨prior, rows⟩ := entry.ready.rows
  obtain ⟨afterRows, mask, _, _, registry⟩ := checkpoint_rows arc mapErrOk rows call
  obtain ⟨ownerFrame, nextRow, _, _, current, pending⟩ := checkpoint_owner_registry call mapErrOk
  obtain ⟨store, levels, inst, names, growL, growN⟩ :=
    checkpoint_physical call arc mapErr mapErrOk entry.ready.store entry.ready.levels entry.ready.inst entry.ready.names
  have old key row (found : env.Environment.get after.env key = Result.ok (.Ok row)) :
      env.Environment.get before.env key = Result.ok (.Ok row) :=
    (env_get_rows rows key row).mpr ((env_get_rows afterRows key row).mp found)
  have artifacts : ArtifactsReady after := by
    refine ⟨?_, fun key row kind text found => entry.ready.artifacts.quotients key row kind text (old key row found),
      ?_, ?_⟩
    · intro key registryEntry found
      exact entry.ready.artifacts.registry key registryEntry ((registry key) ▸ found)
    · rw [mask]
      exact entry.ready.artifacts.savedDefinitions
    · intro block present key first
      have presentBefore : block ∈ before.views.installed_blocks.val := by rwa [pending] at present
      obtain ⟨outside, groupAt⟩ := entry.ready.artifacts.groups block presentBefore key first
      exact ⟨by simpa only [mask] using outside, fun row group found => groupAt row group (old key row found)⟩
  obtain ⟨history, recorded, live⟩ := entry.history
  obtain ⟨history', sameHistory⟩ := history.transport (Nat.le_refl _) registry
  refine ⟨⟨⟨_, afterRows⟩, names, artifacts, store, levels, inst⟩,
    fun key row found flag => entry.partials key row (old key row found) flag,
    ?_, entry.universes.frame registry growL entry.ready.levels levels, entry.ownership.of_frame ownerFrame registry,
    entry.closureOrder.of_closures_eq ownerFrame.1, ⟨history', ?_, ?_⟩, ?_,
    entry.ordinals.congr (congrArg storage.Base.len ownerFrame.1) ownerFrame.2.2.2.2.1,
    ownerFrame.2.1.symm ▸ entry.identities, ?_, ?_, ?_, ?_⟩
  · intro key row found
    obtain ⟨raw, read, bound⟩ := entry.types key row (old key row found)
    exact ⟨raw, read.mono growN, bound⟩
  · intro key member read
    obtain ⟨row, found | ⟨saved, same⟩⟩ := read
    · rw [sameHistory]
      exact recorded key (pending ▸ member) ⟨row, .inl (old key row found)⟩
    · rw [sameHistory]
      exact recorded key (pending ▸ member) ⟨row, .inr ⟨mask ▸ saved, same⟩⟩
  · intro key occ found
    rw [sameHistory] at found
    obtain ⟨row, read⟩ := live key occ found
    exact ⟨row, (env_get_rows afterRows key row).mpr ((env_get_rows rows key row).mp read)⟩
  · intro inactive
    rw [current] at inactive
    rw [mask, pending, nextRow]
    exact entry.idle inactive
  · rw [ownerFrame.2.1, ownerFrame.1]
    exact entry.identityLength
  · unfold PendingOwnerRows
    rw [pending, current, nextRow]
    refine ⟨entry.pendingOwners.1, ?_⟩
    intro ordinal atOrdinal i key found
    obtain ⟨slot, reads, index, room⟩ := entry.pendingOwners.2 ordinal atOrdinal i key found
    exact ⟨slot, (ownerFrame.2.2.2.2.2 key).trans reads, index, room⟩
  · intro row member
    rw [mask] at member
    obtain ⟨raw, read, bound⟩ := entry.savedTypes row member
    exact ⟨raw, read.mono growN, bound⟩

  · intro i e slot key found selected
    obtain ⟨row, live⟩ := entry.registryRows i e slot key ((registry i) ▸ found) selected
    exact ⟨row, (env_get_rows afterRows key row).mpr ((env_get_rows rows key row).mp live)⟩

/-- At a successful typed declaration in a native view, the inner checker
preserves the view. If the declaration registers, the exact appended vector
and its owner writes come from that call's checked input. -/
theorem declare_native_registration {before after : parse.Input} {decl : declaration.Declaration}
    {current : U32} {identity : alloc.sync.Arc Str} (active : before.views.current = some current)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index before.views.identities
      (UScalar.cast .Usize current) = Result.ok (some identity))
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : declaration.Input.declare before decl = Result.ok (.Ok (), after)) :
    ∃ checked, declaration.Input.declare_inner before decl = Result.ok (.Ok (), checked) ∧
      checked.views = before.views ∧
      (after = checked ∨ ∃ names types installed registered,
        decl.names = Result.ok (names, types) ∧
        (∀ key ∈ names.val, lookupDeclInMap before.env.decls key = Result.ok none) ∧
        parse.views.Input.register_installed checked names.deref types.deref = Result.ok after ∧
        OwnerRegistrations installed.val before.views registered ∧
        after.views = { registered with installed_blocks := after.views.installed_blocks } ∧
        after.views.installed_blocks.val = registered.installed_blocks.val ++ [installed] ∧
        DeclsKept checked.env after.env ∧
        DecoderNameSteps checked.env after.env ∧ after.t = checked.t ∧
        (types.val = [] → installed.val = names.val)) := by
  obtain ⟨checked, _, admitted, returned | ⟨names, types, declared, _, absent, registration⟩⟩ :=
    declare_success_registration call
  · exact ⟨checked, admitted, (declare_inner_views_frame okSource admitted).1, .inl returned⟩
  · have views := (declare_inner_views_frame okSource admitted).1
    have activeAt : checked.views.current = some current := by rwa [views]
    have nativeAt : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index checked.views.identities
        (UScalar.cast .Usize current) = Result.ok (some identity) := by rwa [views]
    obtain ⟨installed, registered, trace, frame, vector, tables⟩ :=
      register_installed_native activeAt nativeAt registration
    refine ⟨checked, admitted, views, .inr ⟨names, types, installed, registered, declared, absent,
      registration, views ▸ trace, frame, vector, tables.1, tables.2.1, tables.2.2.1, ?_⟩⟩
    simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using tables.2.2.2

/-- The append to the native writing vector preserves the checked physical
rows and assigns the new occurrences at the declaration event. -/
private theorem ModuleInputAt.after_native_registration {checked after : parse.Input}
    {event epoch : Nat} (entry : ModuleInputAt checked event)
    {installed : alloc.vec.Vec U32} {registered : parse.views.ModuleViews}
    (trace : OwnerRegistrations installed.val checked.views registered)
    (output : after.views = { registered with installed_blocks := after.views.installed_blocks })
    (vector : after.views.installed_blocks.val = registered.installed_blocks.val ++ [installed])
    (physical : DeclsKept checked.env after.env)
    (names : DecoderNameSteps checked.env after.env) (terms : after.t = checked.t)
    {ordinal : U32} {identity : alloc.sync.Arc Str} (active : checked.views.current = some ordinal)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index checked.views.identities
      (UScalar.cast .Usize ordinal) = Result.ok (some identity))
    (distinct : installed.val.Nodup)
    (installedRows : ∀ key ∈ installed.val, ∃ row, env.Environment.get checked.env key = Result.ok (.Ok row))
    (fresh : ∀ key ∈ installed.val, storage.packed.OwnerMap.lookup_entry checked.views.owners key = Result.ok none)
    (groups : ∀ key, installed.val[0]? = some key →
      (∀ saved ∈ checked.views.partial_definitions.val, saved.name ≠ key) ∧
      ∀ row group, env.Environment.get checked.env key = Result.ok (.Ok row) → pendingGroup row = Result.ok group →
        (group = .Single → installed.val.length = 1) ∧ group ≠ .BootstrapInductive)
    (prior : RegistryHistoryAt checked event)
    (recorded : ∀ key ∈ checked.views.installed_blocks.val.flatMap (·.val),
      PendingRowAt checked key → ∃ occ, prior.byKey key = some occ)
    (live : ∀ key occ, prior.byKey key = some occ →
      ∃ row, env.Environment.get checked.env key = Result.ok (.Ok row))
    (freshHistory : ∀ key ∈ installed.val, prior.byKey key = none) :
    ModuleInputAt after (event + 1) ∧ ∃ next : RegistryHistoryAt after (event + 1),
      ModuleHistoryAt next ∧ ∀ key, next.byKey key = match installed.val.idxOf? key with
        | some i => some ⟨epoch, event, i⟩
        | none => prior.byKey key := by
  obtain ⟨rows, table⟩ := entry.ready.rows
  have kept := table.kept physical
  have readEq key row : env.Environment.get after.env key = Result.ok (.Ok row) ↔
      env.Environment.get checked.env key = Result.ok (.Ok row) :=
    (env_get_rows kept key row).trans (env_get_rows table key row).symm
  have viewFields := trace.viewFields.1
  have idFields := trace.moduleIdentity
  have registry i : moduleMapGet after.views.artifacts i = moduleMapGet checked.views.artifacts i := by
    rw [output]
    exact congrArg (fun f => moduleMapGet f.2.2.1 i) viewFields
  have mask : after.views.partial_definitions = checked.views.partial_definitions := by
    rw [output]
    exact congrArg Prod.fst viewFields
  have blocks : after.views.installed_blocks.val = checked.views.installed_blocks.val ++ [installed] :=
    vector.trans (congrArg (fun f => f.2.2.2.val ++ [installed]) viewFields)
  have current : after.views.current = some ordinal := by
    rw [output]
    exact (congrArg (fun f => f.2.1) viewFields).trans active
  have idAt : after.views.identities = checked.views.identities := by
    rw [output]
    exact (trace.native_rows distinct active native).2.1
  have closures : after.views.closures = checked.views.closures := by
    rw [output]
    exact congrArg Prod.fst idFields
  have modulesAt : after.views.modules = checked.views.modules := by
    rw [output]
    exact congrArg (fun f => f.2.1) idFields
  have apart : ∀ key ∈ checked.views.installed_blocks.val.flatMap (·.val), key ∉ installed.val := by
    intro key earlier repeated
    obtain ⟨idx, found⟩ := List.mem_iff_getElem?.mp earlier
    obtain ⟨slot, reads, _, _⟩ := entry.pendingOwners.2 ordinal active idx key found
    rw [fresh key repeated] at reads
    have impossible := Result.ok_injective reads
    cases impossible
  have ownership := entry.ownership.after_native_registration trace output active native distinct
    (fun i e slot key found selected included => by
      obtain ⟨_, _, _, read, _⟩ := entry.ownership.owner i e slot key found selected
      rw [fresh key included] at read
      have impossible := Result.ok_injective read
      cases impossible)
  have artifacts : ArtifactsReady after := by
    refine ⟨fun i e found => entry.ready.artifacts.registry i e ((registry i) ▸ found),
      fun k r q text found => entry.ready.artifacts.quotients k r q text ((readEq k r).mp found),
      by rw [mask]; exact entry.ready.artifacts.savedDefinitions, ?_⟩
    intro block member key first
    rw [blocks, List.mem_append, List.mem_singleton] at member
    have old := entry.ready.artifacts.groups
    rcases member with member | rfl
    · obtain ⟨unmasked, classified⟩ := old block member key first
      exact ⟨by simpa only [mask] using unmasked,
        fun row group found => classified row group ((readEq key row).mp found)⟩
    · obtain ⟨unmasked, classified⟩ := groups key first
      exact ⟨by simpa only [mask] using unmasked,
        fun row group found => classified row group ((readEq key row).mp found)⟩
  have ready : WriterEntryReady after := ⟨⟨rows, kept⟩, names.name_keys entry.ready.names, artifacts,
    terms.symm ▸ entry.ready.store, terms.symm ▸ entry.ready.levels, terms.symm ▸ entry.ready.inst⟩
  obtain ⟨next, coordinate⟩ := prior.after_native_registration (epoch := epoch) trace output freshHistory
  have nextHistory : ModuleHistoryAt next := by
    constructor
    · intro key member ⟨row, found⟩
      rw [coordinate]
      cases atIndex : installed.val.idxOf? key with
      | some i => exact ⟨_, rfl⟩
      | none =>
        rw [blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at member
        rcases member with earlier | added
        · rcases found with read | ⟨saved, same⟩
          · exact recorded key earlier ⟨row, .inl ((readEq key row).mp read)⟩
          · exact recorded key earlier ⟨row, .inr ⟨mask ▸ saved, same⟩⟩
        · exact ((List.idxOf?_eq_none_iff.mp atIndex) added).elim
    · intro key occ found
      rw [coordinate] at found
      cases atIndex : installed.val.idxOf? key with
      | none =>
        rw [atIndex] at found
        obtain ⟨row, reads⟩ := live key occ found
        exact ⟨row, (readEq key row).mpr reads⟩
      | some i =>
        obtain ⟨bound, named, _⟩ := List.idxOf?_eq_some_iff.mp atIndex
        obtain ⟨row, reads⟩ := installedRows key (named ▸ List.getElem_mem (h := bound))
        exact ⟨row, (readEq key row).mpr reads⟩
  refine ⟨⟨ready, fun key row found => entry.partials key row ((readEq key row).mp found),
    fun key row found => terms.symm ▸ entry.types key row ((readEq key row).mp found),
    entry.universes.frame registry (terms.symm ▸ .refl _) entry.ready.levels ready.levels,
    ownership, entry.closureOrder.of_closures_eq closures, ⟨next, nextHistory⟩, ?_,
    entry.ordinals.congr (congrArg storage.Base.len closures) (fun key => by rw [modulesAt]),
    idAt.symm ▸ entry.identities, by rw [idAt, closures]; exact entry.identityLength,
    entry.pendingOwners.append_installed trace output vector active native distinct apart, ?_, ?_⟩, next, nextHistory, coordinate⟩
  · intro inactive
    rw [current] at inactive
    cases inactive
  · intro row member
    exact terms.symm ▸ entry.savedTypes row (mask ▸ member)
  · intro i e slot key found selected
    obtain ⟨row, live⟩ := entry.registryRows i e slot key ((registry i) ▸ found) selected
    exact ⟨row, (readEq key row).mpr live⟩

/-- The non-inductive registration writes the sole installed key at the
declaration event. Its prior absence comes from the history of the checker return. -/
theorem ModuleInputAt.register_single {checked after : parse.Input} {event epoch : Nat}
    (entry : ModuleInputAt checked event) {names types : Slice U32} {key : U32} {row : env.Decl}
    {current : U32} {identity : alloc.sync.Arc Str} (active : checked.views.current = some current)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index checked.views.identities
      (UScalar.cast .Usize current) = Result.ok (some identity))
    (keyAt : names.val = [key]) (noFormers : types.val = [])
    (read : env.Environment.get checked.env key = Result.ok (.Ok row))
    (unowned : storage.packed.OwnerMap.lookup_entry checked.views.owners key = Result.ok none)
    (unmasked : ∀ saved ∈ checked.views.partial_definitions.val, saved.name ≠ key)
    (group : pendingGroup row ≠ Result.ok .BootstrapInductive)
    {prior : RegistryHistoryAt checked event} (history : ModuleHistoryAt prior) (fresh : prior.byKey key = none)
    (call : parse.views.Input.register_installed checked names types = Result.ok after) :
    ModuleInputAt after (event + 1) ∧ ∃ next : RegistryHistoryAt after (event + 1),
      ModuleHistoryAt next ∧ next.byKey key = some ⟨epoch, event, 0⟩ ∧
        ∀ other ≠ key, next.byKey other = prior.byKey other := by
  obtain ⟨installed, registered, trace, output, vector, physical, namesKept, terms, exactKeys⟩ :=
    register_installed_native active native call
  have singleton : installed.val = [key] := (exactKeys noFormers).trans keyAt
  have onlyKey (k : U32) (member : k ∈ installed.val) : k = key := by simpa [singleton] using member
  obtain ⟨ready, next, live, coordinate⟩ :=
    entry.after_native_registration (epoch := epoch) trace output vector physical namesKept terms active native
      (by simp [singleton]) (fun k member => (onlyKey k member).symm ▸ ⟨row, read⟩)
      (fun k member => (onlyKey k member).symm ▸ unowned) (by
        intro head selected
        have atHead : head = key := by simpa [singleton, eq_comm] using selected
        subst head
        refine ⟨unmasked, ?_⟩
        intro found tag readAt tagAt
        cases core.result.Result.Ok.inj (Result.ok_injective (read.symm.trans readAt))
        exact ⟨fun _ => by rw [singleton]; rfl, fun isBootstrap => group (isBootstrap ▸ tagAt)⟩)
      prior history.1 history.2 (fun k member => (onlyKey k member).symm ▸ fresh)
  refine ⟨ready, next, live, ?_, ?_⟩
  · rw [coordinate, singleton]
    simp
  · intro other different
    rw [coordinate, singleton]
    simp [Ne.symm different]

private theorem ModuleInputAt.insert_constant {input checked : parse.Input}
    {event : Nat} (entry : ModuleInputAt input event) {row : env.Decl}
    (insert : env.Environment.insert input.env row = Result.ok (.Ok (), checked.env))
    (view : checked.views = input.views) (grow : TermsGrow input.t checked.t)
    (closed : TermClosed input.t row.ty) (plain : plainKind row.kind)
    (partialKind : row.«partial» = true → ∃ value hints, row.kind = .Definition value hints)
    (unowned : storage.packed.OwnerMap.lookup_entry input.views.owners row.name = Result.ok none) :
    env.Environment.get checked.env row.name = Result.ok (.Ok row) ∧ ModuleInputAt checked event ∧
      ∃ history : RegistryHistoryAt checked event, ModuleHistoryAt history ∧ history.byKey row.name = none := by
  obtain ⟨rows, table⟩ := entry.ready.rows
  obtain ⟨absent, inserted, names, nameMap, keys, interning⟩ := env_insert_rows table insert
  have kept := inserted
  obtain ⟨store, levels, inst, growN, levelGrow⟩ := grow entry.ready.store entry.ready.levels entry.ready.inst
  have freshType := closed_at_growing_nodes closed growN
  have retain key old (read : env.Environment.get input.env key = Result.ok (.Ok old)) :
      env.Environment.get checked.env key = Result.ok (.Ok old) := by
    have oldAt := (env_get_rows table key old).mp read
    have different : key ≠ row.name := by
      intro same
      rw [same, absent] at oldAt
      cases oldAt
    exact (env_get_rows kept key old).mpr (by rw [Function.update_of_ne different, oldAt])
  have source key current (read : env.Environment.get checked.env key = Result.ok (.Ok current)) :
      (key = row.name ∧ current = row) ∨ env.Environment.get input.env key = Result.ok (.Ok current) := by
    have currentAt := (env_get_rows kept key current).mp read
    by_cases same : key = row.name
    · subst key
      rw [Function.update_self] at currentAt
      exact .inl ⟨rfl, (Option.some.inj currentAt).symm⟩
    · rw [Function.update_of_ne same] at currentAt
      exact .inr ((env_get_rows table key current).mpr currentAt)
  have oldPending : row.name ∉ input.views.installed_blocks.val.flatMap (·.val) := by
    intro member
    cases current : input.views.current with
    | none => simp [(entry.idle current).2.1] at member
    | some ordinal =>
      obtain ⟨index, selected⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨_, read, _, _⟩ := entry.pendingOwners.2 ordinal current index row.name selected
      rw [unowned] at read
      have impossible := Result.ok_injective read
      cases impossible
  have artifacts : ArtifactsReady checked := by
    refine ⟨by unfold RegistryNamesDecode; rw [view]; exact entry.ready.artifacts.registry, ?_,
      by rw [view]; exact entry.ready.artifacts.savedDefinitions, ?_⟩
    · intro key new kind text found tag display
      rcases source key new found with ⟨_, rfl⟩ | prior
      · rw [tag] at plain
        cases plain
      · exact entry.ready.artifacts.quotients key new kind text prior tag display
    · intro block present key first
      have here : block ∈ input.views.installed_blocks.val := by rwa [view] at present
      obtain ⟨mask, group⟩ := entry.ready.artifacts.groups block here key first
      have different : key ≠ row.name := fun same =>
        oldPending (same ▸ List.mem_flatMap.mpr ⟨block, here, List.mem_of_getElem? first⟩)
      exact ⟨by rw [view]; exact mask, fun current tag found =>
        group current tag ((source key current found).resolve_left (fun h => different h.1))⟩
  have ready : WriterEntryReady checked := ⟨⟨_, kept⟩,
    entry.ready.names.congr_names names nameMap keys interning, artifacts, store, levels, inst⟩
  have registry i : moduleMapGet checked.views.artifacts i = moduleMapGet input.views.artifacts i := by rw [view]
  obtain ⟨history, pending, live⟩ := entry.history
  obtain ⟨next, coordinate⟩ := history.transport (Nat.le_refl event) registry
  have reached : ModuleHistoryAt next := by
    constructor
    · intro key member ⟨priorRow, read⟩
      rw [view] at member
      rw [coordinate]
      rcases read with found | ⟨masked, same⟩
      · have readBefore := (source key priorRow found).resolve_left (fun h => oldPending (h.1 ▸ member))
        exact pending key member ⟨priorRow, .inl readBefore⟩
      · exact pending key member ⟨priorRow, .inr ⟨view ▸ masked, same⟩⟩
    · intro key occ found
      rw [coordinate] at found
      obtain ⟨old, read⟩ := live key occ found
      exact ⟨old, retain key old read⟩
  have freshHistory : next.byKey row.name = none := by
    rw [coordinate]
    cases found : history.byKey row.name with
    | none => rfl
    | some occ =>
      obtain ⟨old, read⟩ := live row.name occ found
      have existsBefore := (env_get_rows table row.name old).mp read
      rw [absent] at existsBefore
      cases existsBefore
  refine ⟨(env_get_rows kept _ _).mpr (by rw [Function.update_self]), ?_, next, reached, freshHistory⟩
  refine ⟨ready, ?_, ?_, entry.universes.frame registry levelGrow entry.ready.levels ready.levels,
    entry.ownership.of_frame (view.symm ▸ ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩) registry,
    view.symm ▸ entry.closureOrder, ⟨next, reached⟩, view.symm ▸ entry.idle, view.symm ▸ entry.ordinals,
    view.symm ▸ entry.identities, view.symm ▸ entry.identityLength, view.symm ▸ entry.pendingOwners, ?_, ?_⟩
  · intro key new found flag
    rcases source key new found with ⟨_, rfl⟩ | prior
    · exact partialKind flag
    · exact entry.partials key new prior flag
  · intro key new found
    rcases source key new found with ⟨_, rfl⟩ | prior
    · exact freshType
    · exact closed_at_growing_nodes (entry.types key new prior) growN
  · intro row member
    exact closed_at_growing_nodes (entry.savedTypes row (view ▸ member)) growN
  · intro i e slot key found selected
    obtain ⟨old, read⟩ := entry.registryRows i e slot key ((registry i) ▸ found) selected
    exact ⟨old, retain key old read⟩

/-- The non-queued constant arm extends the physical checker input by its
validated row. Pending and published occurrences keep their old rows. -/
theorem ModuleInputAt.install_uninterpreted {input checked : parse.Input}
    {event : Nat} (entry : ModuleInputAt input event) {decl : env.Decl} {value : Option U32}
    {theoremBody fingerprinted : Bool}
    (uninterpreted : decl.unsafe_ = true ∨ decl.«partial» = true)
    (plain : plainKind decl.kind)
    (partialKind : decl.«partial» = true → ∃ value hints, decl.kind = .Definition value hints)
    (unowned : storage.packed.OwnerMap.lookup_entry input.views.owners decl.name = Result.ok none)
    (call : parse.Input.install input decl value theoremBody fingerprinted = Result.ok (.Ok (), checked)) :
    ∃ row, row.name = decl.name ∧ row.kind = decl.kind ∧
      env.Environment.get checked.env decl.name = Result.ok (.Ok row) ∧
      ModuleInputAt checked event ∧ ∃ history : RegistryHistoryAt checked event,
        ModuleHistoryAt history ∧ history.byKey decl.name = none := by
  obtain ⟨mid, captured, ctx, row, terms, environment, _, returned, frame, context, closed, _,
    nameAt, _, typeAt, kindAt, _, partialAt, validate, insert⟩ := install_uninterpreted_eq uninterpreted call
  obtain ⟨termsBefore, envBefore, _, _, outer, _⟩ := input_context_frame context
  rw [termsBefore, frame.1, envBefore, frame.2.1] at validate
  rw [envBefore, frame.2.1] at insert
  have result : env.Environment.insert input.env row = Result.ok (.Ok (), checked.env) := by
    rwa [returned]
  have view : checked.views = input.views := by
    rw [returned]
    exact outer.2.2.2.2.1.trans frame.2.2.2.2.2.2.2.2.2.2.2.1
  have grows : TermsGrow input.t checked.t := by
    rw [returned]
    exact builtinsValidateFrame _ _ _ _ _ _ validate
  have type : TermClosed input.t row.ty := typeAt.symm ▸ check_closed_ok entry.ready.store closed
  have part (flag : row.«partial» = true) : ∃ value hints, row.kind = .Definition value hints := by
    rw [kindAt]
    exact partialKind (partialAt.symm ▸ flag)
  obtain ⟨read, reached, history, live, fresh⟩ := entry.insert_constant result view grows type (kindAt.symm ▸ plain) part
    (nameAt.symm ▸ unowned)
  exact ⟨row, nameAt, kindAt, nameAt ▸ read, reached, history, live, nameAt ▸ fresh⟩

/-- A safe constant captures its context before inserting its row and
queuing its job. A subsequent submission preserves that row. -/
theorem ModuleInputAt.install_safe {input checked : parse.Input}
    {event : Nat} (entry : ModuleInputAt input event) {decl : env.Decl} {value : Option U32}
    {theoremBody fingerprinted : Bool}
    (safe : decl.unsafe_ = false ∧ decl.«partial» = false)
    (kind : decl.kind = .Axiom ∨ (∃ v hints, decl.kind = .Definition v hints ∧ value = some v) ∨ decl.kind = .Opaque)
    (unowned : storage.packed.OwnerMap.lookup_entry input.views.owners decl.name = Result.ok none)
    (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.Input.install input decl value theoremBody fingerprinted = Result.ok (.Ok (), checked)) :
    ∃ row, row.name = decl.name ∧ row.kind = decl.kind ∧
      env.Environment.get checked.env decl.name = Result.ok (.Ok row) ∧
      ModuleInputAt checked event ∧ ∃ history : RegistryHistoryAt checked event,
        ModuleHistoryAt history ∧ history.byKey decl.name = none := by
  obtain ⟨closed, _, mid, dg, ctx, captured, identity, environment, limits, jobs, physical, context, inserted, _, finish⟩ :=
    input_install_safe_calls entry.ready.store safe kind call
  obtain ⟨tAt, eAt, _, _, outer, _⟩ := input_context_frame context
  let row : env.Decl := { decl with kind := decl.kind, identity }
  let pending : parse.Input := { captured with env := environment, jobs }
  have view : pending.views = input.views := outer.2.2.2.2.1.trans physical.vtf.1
  have terms : pending.t = input.t := tAt.trans physical.1
  have insert : env.Environment.insert input.env row = Result.ok (.Ok (), pending.env) := by
    rw [← physical.2.1, ← eAt]
    unfold env.Environment.insert
    simpa only [lift, alloc.sync.Arc.new, bind_ok] using inserted
  have plain : plainKind row.kind := by
    rcases kind with h | ⟨_, _, h, _⟩ | h <;> simp [row, h, plainKind]
  have nonpartial (flag : row.«partial» = true) : ∃ value hints, row.kind = .Definition value hints := by
    have impossible := safe.2.symm.trans flag
    cases impossible
  obtain ⟨present, reached, history, live, fresh⟩ := entry.insert_constant insert view (terms.symm ▸ TermsGrow.refl _)
    closed plain nonpartial unowned
  have keepHistory (views : checked.views = pending.views)
      (retained : ∀ key row, env.Environment.get checked.env key = Result.ok (.Ok row) ↔
        env.Environment.get pending.env key = Result.ok (.Ok row)) :
      ∃ next : RegistryHistoryAt checked event, ModuleHistoryAt next ∧ next.byKey decl.name = none := by
    obtain ⟨next, nextHistory, coordinate⟩ := live.frame (Nat.le_refl event)
      (fun key => by rw [views]) (by rw [views]) (by rw [views]) retained
    exact ⟨next, nextHistory, by rw [coordinate]; exact fresh⟩
  rcases finish with queued | ⟨_, _, budget, settled, submitted, returned⟩
  · have reads : env.Environment.get checked.env decl.name = Result.ok (.Ok row) := by rwa [queued]
    exact ⟨row, rfl, rfl, reads,
      reached.reframe (by rw [queued]) (by rw [queued]) (by rw [queued]) (Nat.le_refl _),
      keepHistory (by rw [queued]) (fun key row => by rw [queued])⟩
  · have pre : parse.Input.submit pending budget = Result.ok (.Ok (), settled) := submitted
    obtain ⟨ready, view, retained, nodes, levels⟩ :=
      reached.ready.submit arc okFrame errFrame pre
    have result := reached.keep_rows ready (congrArg (fun v => (moduleViewFields v, decodeOwnerFields v)) view)
      retained nodes levels (Nat.le_refl _)
    have reads : env.Environment.get checked.env decl.name = Result.ok (.Ok row) := by
      rw [returned]
      exact (retained decl.name row).mpr present
    exact ⟨row, rfl, rfl, reads,
      result.reframe (by rw [returned]) (by rw [returned]) (by rw [returned]) (Nat.le_refl _),
      keepHistory (by rw [returned]; exact view) (fun key row => by rw [returned]; exact retained key row)⟩

/-- At allocation the saved input and the actual journal entries agree.
The checkpoint's extents are those of this returned input. -/
theorem ModuleInputAt.checkpoint_saved {before after : parse.Input} {event : Nat}
    {cp : parse.transaction.Checkpoint} {environments : List env.Environment} {owners : List OwnerSnapshot}
    {modules : List (MapSnap U32 U32)}
    {registries : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (envJournal : EnvJournaled before.env environments)
    (ownerJournal : OwnerJournaled before.views.owners owners)
    (moduleJournal : Journaled before.views.modules modules)
    (registryJournal : Journaled before.views.artifacts registries)
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after)) :
    ∃ saved,
      ModuleInputAt after event ∧ EnvJournaled after.env (environments ++ [saved]) ∧ EnvAgrees after.env saved ∧
      OwnerJournaled after.views.owners (owners ++ [ownerSnapshot after.views.owners]) ∧
      Journaled after.views.modules (modules ++ [mapSnap after.views.modules]) ∧
      Journaled after.views.artifacts (registries ++ [mapSnap after.views.artifacts]) ∧
      term.Terms.checkpoint after.t = Result.ok cp.terms ∧ cp.names.val = arenaLen after.env.names ∧
      cp.views.closures = after.views.closures.len ∧ cp.views.current = after.views.current ∧
      cp.views.next_row = after.views.next_row ∧ cp.views.blocks.val = after.views.installed_blocks.val.length ∧
      cp.parent = before.transaction ∧ after.transaction = some cp.owner := by
  obtain ⟨saved, envJournal, agrees, names, terms, parent, owner⟩ :=
    checkpoint_environment_saved arc mapErr okSource entry.ready.store entry.ready.levels
      entry.ready.inst entry.ready.names.tables.flush envJournal call
  obtain ⟨ownerJournal, _⟩ := checkpoint_owner_journal call okSource ownerJournal
  obtain ⟨moduleJournal, registryJournal, _, _⟩ :=
    checkpoint_directory_journals call okSource moduleJournal registryJournal
  obtain ⟨ext, active, row, blocks⟩ := checkpoint_view_extents call okSource
  obtain ⟨frame, rowAt, _, _, activeAt, blocksAt⟩ := checkpoint_owner_registry call okSource
  exact ⟨saved, entry.checkpoint arc mapErr okSource call, envJournal, agrees, ownerJournal,
    moduleJournal, registryJournal, terms, names, ext.trans (congrArg storage.Base.len frame.1).symm,
    active.trans activeAt.symm, row.trans rowAt.symm,
    blocks.trans (congrArg (fun v => v.val.length) blocksAt).symm, parent, owner⟩

theorem ModuleInputAt.flush {before after : parse.Input} {event : Nat}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.Input.flush before = Result.ok (verdict, after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨ready, views, retained, nodes, levels⟩ := entry.ready.flush arc okFrame errFrame call
  exact entry.keep_rows ready (congrArg (fun v => (moduleViewFields v, decodeOwnerFields v)) views) retained nodes levels (Nat.le_succ _)

private theorem checkpoint_after_flush_error_shape {before after : parse.Input}
    {owner : Option U64} {refusal : error_ast.Error error.Diagnostic}
    (call : parse.transaction.Input.checkpoint_after_flush before owner = Result.ok (.Err refusal, after)) :
    after = before ∨ ∃ t, term.Terms.freeze before.t = Result.ok t ∧
      after = { before with t, env := { before.env with checking_cache := none } } := by
  unfold parse.transaction.Input.checkpoint_after_flush at call
  obtain ⟨observed, _, call⟩ := bind_eq_ok call
  cases observed with
  | Err _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    exact .inl (Prod.mk.inj (Result.ok_injective call)).2.symm
  | Ok _ =>
    obtain ⟨t, frozen, call⟩ := bind_eq_ok call
    obtain ⟨⟨started, _⟩, begin, call⟩ := bind_eq_ok call
    cases started with
    | Ok _ =>
      unwind call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    | Err _ =>
      cases (Layered.Session.begin_transaction_err begin)
      exact .inr ⟨t, frozen, (Prod.mk.inj (Result.ok_injective call)).2.symm⟩

theorem ModuleInputAt.checkpoint_after_flush_error {before after : parse.Input} {event : Nat}
    {owner : Option U64} {refusal : error_ast.Error error.Diagnostic}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.transaction.Input.checkpoint_after_flush before owner = Result.ok (.Err refusal, after)) :
    ModuleInputAt after event := by
  rcases checkpoint_after_flush_error_shape call with rfl | ⟨t, frozen, rfl⟩
  · exact entry
  · obtain ⟨prior, rows⟩ := entry.ready.rows
    have agree := Layered.Session.envAgrees_cache before.env
    have kept := rows.agree agree (.inl rfl)
    have names := entry.ready.names.agree agree entry.ready.names.tables.1 entry.ready.names.tables.2.1
    obtain ⟨store, levels, inst, nodes, _, levelsAt, _⟩ := Layered.Check.terms_freeze_ok
      entry.ready.store entry.ready.levels entry.ready.inst (fun _ _ _ h => arc _ _ _ h) frozen
    refine entry.keep_rows
      ⟨⟨prior, kept⟩, names, entry.ready.artifacts.rows_frame rows kept rfl, store, levels, inst⟩
      rfl (fun key row => (env_get_rows kept key row).trans (env_get_rows rows key row).symm)
      ?_ ?_ (Nat.le_refl _)
    · intro slot value found
      simpa only [nodes] using found
    · intro slot value found
      simpa only [levelsAt] using found

/-- A refused checkpoint keeps the flush successor, possibly with frozen
terms and a cleared environment cache. -/
theorem ModuleInputAt.checkpoint_error {before after : parse.Input} {event : Nat}
    {refusal : error_ast.Error error.Diagnostic}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Err refusal, after)) :
    ModuleInputAt after (event + 1) := by
  unfold parse.transaction.Input.checkpoint at call
  obtain ⟨⟨verdict, flushed⟩, flush, call⟩ := bind_eq_ok call
  have reached := entry.flush arc okFrame errFrame flush
  cases verdict with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact reached
  | Ok _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    exact reached.checkpoint_after_flush_error arc call

/-- An ordinary checkpoint commit keeps the prefix on a refusal and on a
success that leaves the view open. -/
theorem ModuleInputAt.commit_checkpoint {before after : parse.Input} {event : Nat} {cp : parse.transaction.Checkpoint}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.transaction.Input.commit_checkpoint before cp = Result.ok (status, after))
    (keepView : status = .Ok () → cp.views.current.isSome ∨ before.views.current = none) :
    ModuleInputAt after (event + 1) := by
  cases status with
  | Err _ =>
    rcases checkpoint_commit_refusal call with rfl | flush
    · exact entry.keep_rows entry.ready rfl (fun _ _ => Iff.rfl) (.refl _) (.refl _) (Nat.le_succ _)
    · exact entry.flush arc okFrame errFrame flush
  | Ok _ =>
    obtain ⟨flushed, flush, terms, agree, displays, keys, cache, owners, registry, views, rowIndex⟩ :=
      checkpoint_commit_retains_view arc call okSource (keepView rfl)
    obtain ⟨physical, _, _, nodes, levels⟩ := entry.ready.flush arc okFrame errFrame flush
    obtain ⟨prior, table⟩ := entry.ready.rows
    have rows := (table.kept (flush_rows_views okSource flush).1).agree agree (.inr cache)
    have names := physical.names.agree agree (displays.symm ▸ physical.names.tables.1)
      (keys.symm ▸ physical.names.tables.2.1)
    have mask : after.views.partial_definitions.val = before.views.partial_definitions.val :=
      congrArg (fun fields => fields.1.val) views
    have active : after.views.current = before.views.current := congrArg (fun fields => fields.2.1) views
    have blocks : after.views.installed_blocks.val = before.views.installed_blocks.val :=
      congrArg (fun fields => fields.2.2.2.val) views
    have ready : WriterEntryReady after := ⟨⟨prior, rows⟩, names,
      entry.ready.artifacts.reads_frame table rows registry mask blocks, terms.symm ▸ physical.store,
      terms.symm ▸ physical.levels, terms.symm ▸ physical.inst⟩
    exact entry.reads_frame ready owners registry mask active blocks rowIndex
      (fun key row => (env_get_rows rows key row).trans (env_get_rows table key row).symm)
      (terms.symm ▸ nodes) (terms.symm ▸ levels) (Nat.le_succ _)

/-- The actual join used by rollback preserves the live prefix and its
environment journal on either verdict. -/
theorem ModuleInputAt.finish {before after : parse.Input} {event : Nat}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {snapshots : List env.Environment}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (journal : EnvJournaled before.env snapshots)
    (call : parse.Input.finish before = Result.ok (verdict, after)) :
    ModuleInputAt after event ∧ EnvJournaled after.env snapshots ∧
      after.views = before.views ∧ after.transaction = before.transaction ∧
      ArenaExtends before.t.scope.nodes after.t.scope.nodes ∧
      ArenaExtends before.t.u.levels after.t.u.levels ∧ ArenaExtends before.t.scope.meta after.t.scope.meta := by
  obtain ⟨ready, views, rows, nodes, levels, metas⟩ := entry.ready.finish arc okFrame errFrame call
  obtain ⟨mid, _, frame, _, _, envAt, _⟩ :=
    finish_pre arc entry.ready.store entry.ready.levels entry.ready.inst entry.ready.names.tables.flush call
  obtain ⟨declsAt, namesAt, internAt, transaction⟩ := finish_keeps_journal_maps call
  have displays := frame.env.2.2.2.2.2.2.1
  have keys := frame.env.2.2.2.2.2.2.2
  have afterJournal : EnvJournaled after.env snapshots := by
    obtain ⟨decls, declBase, names, nameBase, intern, internBase, sizes⟩ := journal
    unfold EnvJournaled
    rw [declsAt, namesAt, internAt]
    exact ⟨decls, declBase, names, nameBase, intern, internBase,
      pairwise_snoc_replace sizes (envAt.symm ▸ displays) (envAt.symm ▸ keys)⟩
  exact ⟨entry.keep_rows ready (congrArg (fun v => (moduleViewFields v, decodeOwnerFields v)) views)
    rows nodes levels (Nat.le_refl _), afterJournal, views, transaction, nodes, levels, metas⟩

/-- An owned rollback restores the prefix at the mark recorded in the
environment, owner and module journals. -/
theorem ModuleInputAt.restore_checkpoint {before joined saved after : parse.Input}
    {oldEvent event : Nat} {cp : parse.transaction.Checkpoint}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {envSnaps : List env.Environment} {envSaved : env.Environment}
    {ownerSnaps : List OwnerSnapshot} {moduleSnaps : List (MapSnap U32 U32)}
    {registrySnaps : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (entry : ModuleInputAt saved oldEvent) (atJoin : WriterEntryReady joined) (arc : ArcGetMutLaw)
    (join : parse.Input.finish before = Result.ok (verdict, joined))
    (call : parse.transaction.Input.rollback before cp = Result.ok (.Ok (), after))
    (envJournal : EnvJournaled joined.env (envSnaps ++ [envSaved])) (envAt : EnvAgrees saved.env envSaved)
    (ownerJournal : OwnerJournaled joined.views.owners (ownerSnaps ++ [ownerSnapshot saved.views.owners]))
    (moduleJournal : Journaled joined.views.modules (moduleSnaps ++ [mapSnap saved.views.modules]))
    (registryJournal : Journaled joined.views.artifacts (registrySnaps ++ [mapSnap saved.views.artifacts]))
    (ownerBacking : joined.views.owners.base = saved.views.owners.base)
    (moduleBacking : joined.views.modules.flat = saved.views.modules.flat)
    (registryBacking : joined.views.artifacts.flat = saved.views.artifacts.flat)
    (checkpoint : term.Terms.checkpoint saved.t = Result.ok cp.terms)
    (nameExtent : cp.names.val = arenaLen saved.env.names)
    (closureExtent : cp.views.closures = saved.views.closures.len)
    (blockExtent : cp.views.blocks.val = saved.views.installed_blocks.val.length)
    (markCurrent : cp.views.current = saved.views.current)
    (markRow : cp.views.next_row = saved.views.next_row)
    (nodes : arenaVals saved.t.scope.nodes <+: arenaVals joined.t.scope.nodes)
    (metas : arenaVals saved.t.scope.meta <+: arenaVals joined.t.scope.meta)
    (levels : arenaVals saved.t.u.levels <+: arenaVals joined.t.u.levels)
    (closures : BaseExtends saved.views.closures joined.views.closures)
    (identities : BaseExtends saved.views.identities joined.views.identities)
    (blocks : saved.views.installed_blocks.val <+: joined.views.installed_blocks.val)
    (mask : saved.views.current.isSome → joined.views.partial_definitions.val = saved.views.partial_definitions.val)
    (nativeModules : joined.views.native_modules = saved.views.native_modules)
    (nativeIndices : joined.views.native_indices = saved.views.native_indices)
    (elapsed : oldEvent ≤ event) :
    ModuleInputAt after event ∧ EnvJournaled after.env envSnaps ∧
      OwnerJournaled after.views.owners ownerSnaps ∧ Journaled after.views.modules moduleSnaps ∧
      Journaled after.views.artifacts registrySnaps ∧ after.transaction = cp.parent := by
  rcases checkpoint_rollback_frame call with ⟨_, impossible, _⟩ | ⟨_, output, frozen, _, finish, freeze, rewind, undo, views, parent⟩
  · cases impossible
  have actual := (Prod.mk.inj (Result.ok_injective (finish.symm.trans join))).2
  subst output
  obtain ⟨rows, table⟩ := entry.ready.rows
  obtain ⟨restored, names, envUndo, store, univs, inst, nodeCells, levelCells⟩ :=
    restored_checkpoint_physical arc atJoin entry.ready table envAt envJournal checkpoint nameExtent
      nodes metas levels freeze rewind undo
  obtain ⟨ownerUndo, ownerReads, active, rowIndex, _⟩ := rollback_owner_views views ownerJournal ownerBacking
  obtain ⟨closureValues, identityValues, namesAt, indicesAt, modules, moduleUndo⟩ :=
    rollback_module_directory views moduleJournal moduleBacking closures identities closureExtent entry.identityLength
  obtain ⟨registry, maskAt, blocksAt, registryUndo⟩ := rollback_artifact_views views registryJournal registryBacking
  have restoredBlocks : after.views.installed_blocks.val = saved.views.installed_blocks.val := by
    obtain ⟨suffix, appended⟩ := blocks
    rw [blocksAt, blockExtent, ← appended, List.take_left]
  have restoredMask : after.views.partial_definitions.val = saved.views.partial_definitions.val := by
    rw [maskAt, markCurrent]
    cases active : saved.views.current with
    | none => simpa only [active, ↓reduceIte] using (entry.idle active).1.symm
    | some ordinal => simpa only [active, Option.some_ne_none, ↓reduceIte] using mask (by simp [active])
  have ready : WriterEntryReady after := ⟨⟨rows, restored⟩, names,
    entry.ready.artifacts.reads_frame table restored registry restoredMask restoredBlocks, store, univs, inst⟩
  have ownerFrame : OwnerRegistryFrame saved.views after.views :=
    ⟨closureValues, identityValues, namesAt.trans nativeModules, indicesAt.trans nativeIndices, modules, ownerReads⟩
  refine ⟨?_, envUndo, ownerUndo, moduleUndo, registryUndo, parent⟩
  exact entry.reads_frame ready ownerFrame registry restoredMask (active.trans markCurrent) restoredBlocks
    (rowIndex.trans markRow) (fun key row => (env_get_rows restored key row).trans (env_get_rows table key row).symm)
    (fun slot _ read => (congrFun nodeCells slot).trans read)
    (fun slot _ read => (congrFun levelCells slot).trans read) elapsed

/-- The state before an owned rollback supplies the saved checkpoint.
The generated call chooses the join result and all four returned journals. -/
theorem ModuleInputAt.rollback_saved {before saved after : parse.Input}
    {oldEvent event : Nat} {cp : parse.transaction.Checkpoint}
    {envSnaps : List env.Environment} {envSaved : env.Environment}
    {ownerSnaps : List OwnerSnapshot} {moduleSnaps : List (MapSnap U32 U32)}
    {registrySnaps : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (entry : ModuleInputAt before event) (savedAt : ModuleInputAt saved oldEvent) (arc : ArcGetMutLaw)
    (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.transaction.Input.rollback before cp = Result.ok (.Ok (), after))
    (envJournal : EnvJournaled before.env (envSnaps ++ [envSaved])) (envAt : EnvAgrees saved.env envSaved)
    (ownerJournal : OwnerJournaled before.views.owners (ownerSnaps ++ [ownerSnapshot saved.views.owners]))
    (moduleJournal : Journaled before.views.modules (moduleSnaps ++ [mapSnap saved.views.modules]))
    (registryJournal : Journaled before.views.artifacts (registrySnaps ++ [mapSnap saved.views.artifacts]))
    (ownerBacking : before.views.owners.base = saved.views.owners.base)
    (moduleBacking : before.views.modules.flat = saved.views.modules.flat)
    (registryBacking : before.views.artifacts.flat = saved.views.artifacts.flat)
    (checkpoint : term.Terms.checkpoint saved.t = Result.ok cp.terms)
    (nameExtent : cp.names.val = arenaLen saved.env.names)
    (closureExtent : cp.views.closures = saved.views.closures.len)
    (blockExtent : cp.views.blocks.val = saved.views.installed_blocks.val.length)
    (markCurrent : cp.views.current = saved.views.current)
    (markRow : cp.views.next_row = saved.views.next_row)
    (nodes : ArenaExtends saved.t.scope.nodes before.t.scope.nodes)
    (metas : ArenaExtends saved.t.scope.meta before.t.scope.meta)
    (levels : ArenaExtends saved.t.u.levels before.t.u.levels)
    (closures : BaseExtends saved.views.closures before.views.closures)
    (identities : BaseExtends saved.views.identities before.views.identities)
    (blocks : saved.views.installed_blocks.val <+: before.views.installed_blocks.val)
    (mask : saved.views.current.isSome → before.views.partial_definitions.val = saved.views.partial_definitions.val)
    (nativeModules : before.views.native_modules = saved.views.native_modules)
    (nativeIndices : before.views.native_indices = saved.views.native_indices)
    (elapsed : oldEvent ≤ event) :
    ModuleInputAt after event ∧ EnvJournaled after.env envSnaps ∧
      OwnerJournaled after.views.owners ownerSnaps ∧ Journaled after.views.modules moduleSnaps ∧
      Journaled after.views.artifacts registrySnaps ∧ after.transaction = cp.parent := by
  rcases checkpoint_rollback_frame call with ⟨_, impossible, _⟩ | ⟨_, joined, _, _, finish, _⟩
  · cases impossible
  obtain ⟨atJoin, joinedJournal, views, _, joinedNodes, joinedLevels, joinedMetas⟩ :=
    entry.finish arc okFrame errFrame envJournal finish
  exact savedAt.restore_checkpoint atJoin.ready arc finish call joinedJournal envAt
    (views.symm ▸ ownerJournal) (views.symm ▸ moduleJournal) (views.symm ▸ registryJournal)
    (views.symm ▸ ownerBacking) (views.symm ▸ moduleBacking) (views.symm ▸ registryBacking)
    checkpoint nameExtent closureExtent blockExtent markCurrent markRow
    (arenaVals_prefix_of_extends savedAt.ready.store.terms.nodesWF atJoin.ready.store.terms.nodesWF
      (nodes.trans joinedNodes))
    (arenaVals_prefix_of_extends savedAt.ready.store.terms.metasWF atJoin.ready.store.terms.metasWF
      (metas.trans joinedMetas))
    (arenaVals_prefix_of_extends savedAt.ready.levels.mem atJoin.ready.levels.mem (levels.trans joinedLevels))
    (views.symm ▸ closures) (views.symm ▸ identities) (views.symm ▸ blocks) (views.symm ▸ mask)
    (views.symm ▸ nativeModules) (views.symm ▸ nativeIndices) elapsed

/-- The state and extents saved by one actual checkpoint allocation. -/
structure ModuleSavedCheckpoint where
  id : TokenId
  checkpoint : parse.transaction.Checkpoint
  input : parse.Input
  environment : env.Environment
  reached : ModuleInputAt input id.1
  agrees : EnvAgrees input.env environment
  terms : term.Terms.checkpoint input.t = Result.ok checkpoint.terms
  names : checkpoint.names.val = arenaLen input.env.names
  closures : checkpoint.views.closures = input.views.closures.len
  current : checkpoint.views.current = input.views.current
  nextRow : checkpoint.views.next_row = input.views.next_row
  blocks : checkpoint.views.blocks.val = input.views.installed_blocks.val.length

/-- The runtime transaction follows the newest saved checkpoint, then its
recorded parent links back to input creation. -/
def ModuleSavedCheckpoint.owners : Option U64 → List ModuleSavedCheckpoint → Prop
  | owner, [] => owner = none
  | owner, saved :: older =>
    owner = some saved.checkpoint.owner ∧ owners saved.checkpoint.parent older

/-- The four runtime journals share the same saved stack. Its newest mark
comes first, while each underlying journal stores the oldest mark first. -/
structure ModuleJournalsAt (input : parse.Input) (stack : List ModuleSavedCheckpoint) : Prop where
  environment : EnvJournaled input.env (stack.reverse.map (·.environment))
  owners : OwnerJournaled input.views.owners (stack.reverse.map (fun mark => ownerSnapshot mark.input.views.owners))
  modules : Journaled input.views.modules (stack.reverse.map (fun mark => mapSnap mark.input.views.modules))
  artifacts : Journaled input.views.artifacts (stack.reverse.map (fun mark => mapSnap mark.input.views.artifacts))
  transaction : ModuleSavedCheckpoint.owners input.transaction stack

theorem ModuleJournalsAt.new_input {input : parse.Input} {threads : NonZeroUsize}
    (call : parse.Input.new threads = Result.ok input) : ModuleJournalsAt input List.nil := by
  obtain ⟨envAt, owners, modules, artifacts, transaction⟩ := input_new_journals call
  exact ⟨envAt, owners, modules, artifacts, transaction⟩

theorem ModuleJournalsAt.new_root {input : parse.Input} {threads : NonZeroUsize}
    (call : parse.Input.new_root threads = Result.ok input) : ModuleJournalsAt input List.nil := by
  obtain ⟨envAt, owners, modules, artifacts, transaction⟩ := input_new_root_journals call
  exact ⟨envAt, owners, modules, artifacts, transaction⟩

theorem ModuleJournalsAt.level {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {level : level_ast.Univ} {key : U32}
    (journal : ModuleJournalsAt before stack)
    (call : parse.Input.level before level = Result.ok (key, after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨_, returned⟩ := input_level_call call
  rw [returned]
  exact ⟨journal.environment, journal.owners, journal.modules, journal.artifacts, journal.transaction⟩

theorem ModuleJournalsAt.node {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {node : expr_ast.Node} {key : U32}
    (journal : ModuleJournalsAt before stack)
    (call : parse.Input.node before node = Result.ok (key, after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨_, returned⟩ := input_node_call call
  rw [returned]
  exact ⟨journal.environment, journal.owners, journal.modules, journal.artifacts, journal.transaction⟩

theorem ModuleJournalsAt.str_name {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {pre key : U32} {part : Str}
    (journal : ModuleJournalsAt before stack)
    (call : parse.Input.str_name before pre part = Result.ok (key, after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨intern, returned⟩ := input_str_name_call call
  have kept := intern_name_journaled journal.environment intern
  rw [returned]
  exact ⟨kept, journal.owners, journal.modules, journal.artifacts, journal.transaction⟩

theorem ModuleJournalsAt.num_name {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {pre key : U32} {part : num_bigint.biguint.BigUint}
    (journal : ModuleJournalsAt before stack)
    (call : parse.Input.num_name before pre part = Result.ok (key, after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨intern, returned⟩ := input_num_name_call call
  have kept := intern_name_journaled journal.environment intern
  rw [returned]
  exact ⟨kept, journal.owners, journal.modules, journal.artifacts, journal.transaction⟩

theorem ModuleJournalsAt.name_native {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {module : U32} {text : Str} {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (journal : ModuleJournalsAt before stack)
    (call : parse.views.Input.name_native_module before module text = Result.ok (status, after)) :
    ModuleJournalsAt after stack := by
  rw [name_native_keeps_input call]
  exact ⟨journal.environment, journal.owners, journal.modules, journal.artifacts, journal.transaction⟩

theorem ModuleJournalsAt.take_release {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {flag : Bool} (journal : ModuleJournalsAt before stack)
    (call : parse.Input.take_large_checking_release before = Result.ok (flag, after)) :
    ModuleJournalsAt after stack := by
  simp only [parse.Input.take_large_checking_release, core.mem.take,
    core.default.DefaultBool.default, bind_ok] at call
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨journal.environment, journal.owners, journal.modules, journal.artifacts, journal.transaction⟩

theorem ModuleJournalsAt.release_mem {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (journal : ModuleJournalsAt before stack) (arc : ArcGetMutLaw) (unpacked : InputUnpacked before)
    (call : parse.Input.release_checking_memory before = Result.ok (status, after)) :
    ModuleJournalsAt after stack := by
  have frame := release_checking_memory_frame arc unpacked call
  obtain ⟨environment, owners, modules, artifacts, transaction⟩ := journal
  exact ⟨(congrArg parse.Input.env frame).symm ▸ environment,
    (congrArg (·.views.owners) frame).symm ▸ owners,
    (congrArg (·.views.modules) frame).symm ▸ modules,
    (congrArg (·.views.artifacts) frame).symm ▸ artifacts,
    (congrArg parse.Input.transaction frame).symm ▸ transaction⟩

theorem ModuleJournalsAt.flush_ok {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {event : Nat} (journal : ModuleJournalsAt before stack) (entry : ModuleInputAt before event)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : parse.Input.flush before = Result.ok (.Ok (), after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨environment, _, transaction⟩ := flush_environment_keeps_journal arc mapErr okSource entry.ready.store
    entry.ready.levels entry.ready.inst entry.ready.names.tables.flush journal.environment call
  have views := (flush_rows_views okSource call).2.1
  exact ⟨environment, views.symm ▸ journal.owners, views.symm ▸ journal.modules,
    views.symm ▸ journal.artifacts, transaction.symm ▸ journal.transaction⟩

/-- Push the checkpoint actually returned by the allocation on all four
journals and on the transaction's parent chain. -/
theorem ModuleJournalsAt.checkpoint {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {id : TokenId} {cp : parse.transaction.Checkpoint}
    (journals : ModuleJournalsAt before stack) (entry : ModuleInputAt before id.1)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after)) :
    ∃ mark, mark.id = id ∧ mark.checkpoint = cp ∧ mark.input = after ∧ ModuleJournalsAt after (mark :: stack) := by
  obtain ⟨saved, ready, envAt, agrees, owners, modules, artifacts, terms, names,
    closures, current, nextRow, blocks, parent, transaction⟩ :=
    entry.checkpoint_saved arc mapErr okSource journals.environment journals.owners journals.modules journals.artifacts call
  let mark : ModuleSavedCheckpoint :=
    ⟨id, cp, after, saved, ready, agrees, terms, names, closures, current, nextRow, blocks⟩
  refine ⟨mark, rfl, rfl, rfl, ?_⟩
  constructor
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using envAt
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using owners
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using modules
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using artifacts
  · exact ⟨transaction, parent.symm ▸ journals.transaction⟩

/-- The draw's returned mark saves the actual settled environment and
the extents recorded by its four journal begins. -/
theorem ModuleJournalsAt.checkpoint_after_flush {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {id : TokenId} {owner : Option U64} {cp : parse.transaction.Checkpoint}
    (journals : ModuleJournalsAt before stack) (entry : ModuleInputAt before id.1) (arc : ArcGetMutLaw)
    (call : parse.transaction.Input.checkpoint_after_flush before owner = Result.ok (.Ok cp, after)) :
    ∃ mark, mark.id = id ∧ mark.checkpoint = cp ∧ mark.input = after ∧ ModuleJournalsAt after (mark :: stack) := by
  obtain ⟨_, _, began, terms, views, parent, transaction, _⟩ := checkpoint_after_flush_frame call
  have display := entry.ready.names.tables.1
  obtain ⟨envAt, agrees, length, wf, _⟩ :=
    env_begin_journaled arc journals.environment display entry.ready.names.tables.2.1 began
  have size : arenaLen after.env.names = arenaLen before.env.names := by
    rw [← arenaVals_length wf, agrees.2.2.2.2.2.2.1, arenaVals_length display]
  obtain ⟨reads, row, _, ownerAt, current, blocks, _, _⟩ := checkpoint_views_begin_frame views
  obtain ⟨owners, savedOwner, _⟩ := owner_journal_begin journals.owners ownerAt
  obtain ⟨modules, artifacts, _, _⟩ := checkpoint_views_directory_journals views journals.modules journals.artifacts
  obtain ⟨savedLen, savedCurrent, savedRow, savedBlocks⟩ := checkpoint_views_mark_extents views
  let mark : ModuleSavedCheckpoint :=
    ⟨id, cp, after, before.env, entry.checkpoint_after_flush arc call, agrees, terms, length.trans size.symm,
      savedLen.trans (congrArg storage.Base.len reads.1).symm, savedCurrent.trans current.symm,
      savedRow.trans row.symm, savedBlocks.trans (congrArg (fun v => v.val.length) blocks).symm⟩
  refine ⟨mark, rfl, rfl, rfl, ?_⟩
  constructor
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using envAt
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using savedOwner.symm ▸ owners
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using modules
  · simpa only [mark, List.reverse_cons, List.map_append, List.map_singleton] using artifacts
  · exact ⟨transaction, parent.symm ▸ journals.transaction⟩

theorem ModuleJournalsAt.checkpoint_after_flush_error {before after : parse.Input}
    {stack : List ModuleSavedCheckpoint} {owner : Option U64} {refusal : error_ast.Error error.Diagnostic}
    (journals : ModuleJournalsAt before stack)
    (call : parse.transaction.Input.checkpoint_after_flush before owner = Result.ok (.Err refusal, after)) :
    ModuleJournalsAt after stack := by
  rcases checkpoint_after_flush_error_shape call with rfl | ⟨_, _, rfl⟩
  · exact journals
  · exact ⟨journals.environment.congr rfl rfl rfl rfl rfl, journals.owners, journals.modules,
      journals.artifacts, journals.transaction⟩

/-- Entering a view keeps the saved stack. Its module registration and
mask write extend the live directories while journaling their old reads. -/
theorem ModuleJournalsAt.enter_module {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {event : Nat} {module : U32} {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (journals : ModuleJournalsAt before stack) (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨_, rows⟩ := entry.ready.rows
  obtain ⟨_, _, _, _, artifactAt, _, _, _, ⟨registration⟩, moduleAt, _, _, _, _, ownerAt, _, _, _, _, _, _,
    transaction, environment⟩ := enter_module_mask_frame arc rows (entry.idle (enter_inactive call)).1 call
  have modules := (journaled_insert _ _ _ _ lawfulKey_u32 journals.modules registration.moduleIndexInsert).1
  exact ⟨environment _ journals.environment, ownerAt.symm ▸ journals.owners, moduleAt.symm ▸ modules,
    artifactAt.symm ▸ journals.artifacts, transaction.symm ▸ journals.transaction⟩

/-- Root entry only marks the view established by the ordinary opening. -/
theorem ModuleJournalsAt.enter_root {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {event : Nat} {module : U32} {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (journals : ModuleJournalsAt before stack) (entry : ModuleInputAt before event) (arc : ArcGetMutLaw)
    (call : parse.views.Input.enter_root_view before module text imports axioms = Result.ok (.Ok (), after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨opened, entered, rfl⟩ := enter_root_binds call
  obtain ⟨environment, owners, modules, artifacts, transaction⟩ := journals.enter_module entry arc entered
  exact ⟨environment, owners, modules, artifacts, transaction⟩

/-- An accepted close pops the top mark from the parent chain and the
four journals after settlement and any restoration of masked rows. -/
private theorem ModuleJournalsAt.commit_checkpoint_of_flush {before after : parse.Input}
    {mark : ModuleSavedCheckpoint} {stack : List ModuleSavedCheckpoint}
    (journals : ModuleJournalsAt before (mark :: stack)) (arc : ArcGetMutLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (flushJournal : ∀ settled, parse.Input.flush before = Result.ok (.Ok (), settled) →
      EnvJournaled settled.env ((mark :: stack).reverse.map (·.environment)))
    (call : parse.transaction.Input.commit_checkpoint before mark.checkpoint = Result.ok (.Ok (), after)) :
    ModuleJournalsAt after stack := by
  obtain ⟨_, owners, modules, artifacts, transaction⟩ := journals
  simp only [List.reverse_cons, List.map_append, List.map_singleton] at flushJournal owners modules artifacts
  obtain ⟨envAt, ownerAt, moduleAt, artifactAt, parent⟩ :=
    checkpoint_commit_saved_journals arc okSource flushJournal owners modules artifacts call
  exact ⟨envAt, ownerAt, moduleAt, artifactAt, parent.symm ▸ transaction.2⟩

theorem ModuleJournalsAt.commit_checkpoint {before after : parse.Input}
    {mark : ModuleSavedCheckpoint} {stack : List ModuleSavedCheckpoint} {event : Nat}
    (journals : ModuleJournalsAt before (mark :: stack)) (entry : ModuleInputAt before event)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : parse.transaction.Input.commit_checkpoint before mark.checkpoint = Result.ok (.Ok (), after)) :
    ModuleJournalsAt after stack :=
  journals.commit_checkpoint_of_flush arc okSource
    (fun _ flush => (flush_environment_keeps_journal arc mapErr okSource entry.ready.store entry.ready.levels
      entry.ready.inst entry.ready.names.tables.flush journals.environment flush).1) call

/-- At successful publication both closes pop the actual marks. Taking the
blocks keeps the journals, and installing the registry row records its write
under the remaining publication mark. -/
theorem ModuleJournalsAt.after_writer {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} {opening publication : ModuleSavedCheckpoint}
    {stack : List ModuleSavedCheckpoint} {event : Nat}
    (journals : ModuleJournalsAt before (opening :: publication :: stack))
    (entry : ModuleInputAt before event) (call : WriterBinds inst hasher before after cp arg tag product)
    (openMark : opening.checkpoint = cp.module) (pubMark : publication.checkpoint = cp.publication)
    (inactiveMark : cp.module.views.current = none) (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) : ModuleJournalsAt after stack := by
  let moved := {before with views := {before.views with installed_blocks := call.emptied}}
  have movedJournals : ModuleJournalsAt moved (opening :: publication :: stack) :=
    ⟨journals.environment, journals.owners, journals.modules, journals.artifacts, journals.transaction⟩
  have closed : ModuleJournalsAt call.closed (publication :: stack) :=
    movedJournals.commit_checkpoint_of_flush arc okSource
      (fun _ flush => (flush_environment_keeps_journal (before := moved) arc mapErr okSource
        entry.ready.store entry.ready.levels entry.ready.inst entry.ready.names.tables.flush
        movedJournals.environment flush).1)
      (by rw [openMark]; exact artifact_commit_success call.closeModule)
  let publishing := {call.closed with views := {call.closed.views with artifacts := call.publish.registry}}
  have inserted := (journaled_insert _ _ _ _ lawfulKey_u32 closed.artifacts call.publish.insert).1
  have publishJournals : ModuleJournalsAt publishing (publication :: stack) :=
    ⟨closed.environment, closed.owners, closed.modules, inserted, closed.transaction⟩
  obtain ⟨jobs, pending, batch, _⟩ := call.inner_idle okSource inactiveMark
  exact publishJournals.commit_checkpoint_of_flush arc okSource (fun _ flush => by
    have envAt := (flush_idle mapErr okSource (inp := publishing) jobs pending batch flush).2.1
    exact envAt.symm ▸ publishJournals.environment)
    (by rw [pubMark]; exact artifact_commit_success call.publish.close)

/-- The actual top checkpoint's saved input supplies the discharged
allocation equalities on rollback. The returned stack is the older one. -/
theorem ModuleJournalsAt.rollback_checkpoint {before after : parse.Input}
    {mark : ModuleSavedCheckpoint} {stack : List ModuleSavedCheckpoint} {event : Nat}
    (journals : ModuleJournalsAt before (mark :: stack)) (entry : ModuleInputAt before event)
    (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (call : parse.transaction.Input.rollback before mark.checkpoint = Result.ok (.Ok (), after))
    (ownerBacking : before.views.owners.base = mark.input.views.owners.base)
    (moduleBacking : before.views.modules.flat = mark.input.views.modules.flat)
    (registryBacking : before.views.artifacts.flat = mark.input.views.artifacts.flat)
    (nodes : ArenaExtends mark.input.t.scope.nodes before.t.scope.nodes)
    (metas : ArenaExtends mark.input.t.scope.meta before.t.scope.meta)
    (levels : ArenaExtends mark.input.t.u.levels before.t.u.levels)
    (closures : BaseExtends mark.input.views.closures before.views.closures)
    (identities : BaseExtends mark.input.views.identities before.views.identities)
    (blocks : mark.input.views.installed_blocks.val <+: before.views.installed_blocks.val)
    (mask : mark.input.views.current.isSome →
      before.views.partial_definitions.val = mark.input.views.partial_definitions.val)
    (nativeModules : before.views.native_modules = mark.input.views.native_modules)
    (nativeIndices : before.views.native_indices = mark.input.views.native_indices)
    (elapsed : mark.id.1 ≤ event) :
    ModuleInputAt after event ∧ ModuleJournalsAt after stack := by
  obtain ⟨environment, owners, modules, artifacts, transaction⟩ := journals
  simp only [List.reverse_cons, List.map_append, List.map_singleton] at environment owners modules artifacts
  obtain ⟨ready, envAt, ownerAt, moduleAt, artifactAt, parent⟩ :=
    entry.rollback_saved mark.reached arc okFrame errFrame call environment mark.agrees owners modules artifacts
      ownerBacking moduleBacking registryBacking mark.terms mark.names mark.closures mark.blocks mark.current
      mark.nextRow nodes metas levels closures identities blocks mask nativeModules nativeIndices elapsed
  exact ⟨ready, ⟨envAt, ownerAt, moduleAt, artifactAt, parent.symm ▸ transaction.2⟩⟩

/-- Both opening checkpoints occur within the same host event, so earlier
registry occurrences retain their event bound when the module becomes active. -/
theorem ModuleInputAt.begin_module {before after : parse.Input} {event : Nat} {arg : parse.artifact.Module}
    {pair : parse.artifact.ModuleCheckpoint} (entry : ModuleInputAt before event)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : parse.artifact.Input.begin_module_artifact before arg = Result.ok (.Ok pair, after)) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨_, _, _, ⟨opening⟩⟩ := begin_module_binds call
  have published := entry.checkpoint arc mapErr mapErrOk opening.publication
  have marked := published.checkpoint arc mapErr mapErrOk opening.moduleMark
  exact marked.enter_module arc opening.enter

/-- The two checkpoints of a successful opening use one allocation event
and distinct slots. Both saved inputs come from the extracted calls. -/
theorem ModuleJournalsAt.begin_module {before after : parse.Input} {stack : List ModuleSavedCheckpoint}
    {event : Nat} {arg : parse.artifact.Module} {pair : parse.artifact.ModuleCheckpoint}
    (journals : ModuleJournalsAt before stack) (entry : ModuleInputAt before event)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : parse.artifact.Input.begin_module_artifact before arg = Result.ok (.Ok pair, after)) :
    ∃ publication opening, publication.id = (event, 0) ∧ opening.id = (event, 1) ∧
      publication.checkpoint = pair.publication ∧ opening.checkpoint = pair.module ∧
      ModuleJournalsAt after (opening :: publication :: stack) := by
  obtain ⟨_, _, _, ⟨opened⟩⟩ := begin_module_binds call
  obtain ⟨publication, pubId, pubMark, _, promoted⟩ :=
    journals.checkpoint (id := (event, 0)) entry arc mapErr okSource opened.publication
  have promotedAt := entry.checkpoint arc mapErr okSource opened.publication
  obtain ⟨opening, openId, openMark, _, marked⟩ :=
    promoted.checkpoint (id := (event, 1)) promotedAt arc mapErr okSource opened.moduleMark
  have markedAt := promotedAt.checkpoint arc mapErr okSource opened.moduleMark
  exact ⟨publication, opening, pubId, openId, pubMark, openMark, marked.enter_module markedAt arc opened.enter⟩

/-- Artifact opening installs the active route and preserves the name
backing and owner reads across both actual checkpoint calls. -/
theorem ModuleInputAt.spelling_fields_at_begin {before after : parse.Input} {event : Nat}
    {arg : parse.artifact.Module} {pair : parse.artifact.ModuleCheckpoint}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (call : parse.artifact.Input.begin_module_artifact before arg = Result.ok (.Ok pair, after)) :
    after.views.local.flat = none ∧ after.env.name_map.flat = before.env.name_map.flat ∧
      (∀ key, storage.packed.OwnerMap.lookup_entry after.views.owners key =
        storage.packed.OwnerMap.lookup_entry before.views.owners key) ∧
      ∀ cur, after.views.current = some cur →
        ∃ words, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index after.views.closures
          (UScalar.cast .Usize cur) = Result.ok words := by
  obtain ⟨_, _, _, ⟨opening⟩⟩ := begin_module_binds call
  have published := entry.checkpoint arc mapErr mapErrOk opening.publication
  have marked := published.checkpoint arc mapErr mapErrOk opening.moduleMark
  obtain ⟨localMap, names, owners, closure⟩ := marked.spelling_fields_at_entry arc opening.enter
  have nameBefore := checkpoint_name_backing opening.publication arc mapErr mapErrOk entry.ready
  have nameMarked := checkpoint_name_backing opening.moduleMark arc mapErr mapErrOk published.ready
  have ownerReads := ((checkpoint_owner_registry opening.publication mapErrOk).1.trans
    (checkpoint_owner_registry opening.moduleMark mapErrOk).1).2.2.2.2.2
  exact ⟨localMap, (congrArg (·.flat) names).trans (nameMarked.trans nameBefore),
    fun key => by rw [owners]; exact ownerReads key, closure⟩

/-- The actual return from a native open supplies the scoped front's route
when the predecessor's name map is unpacked and its owner reads return. -/
theorem ModuleInputAt.spelling_route_at_begin {before after : parse.Input} {event : Nat}
    {arg : parse.artifact.Module} {pair : parse.artifact.ModuleCheckpoint}
    (entry : ModuleInputAt before event) (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unpacked : before.env.name_map.flat = none)
    (ownerLookup : ∀ key, ∃ owner, storage.packed.OwnerMap.lookup_entry before.views.owners key = Result.ok owner)
    (call : parse.artifact.Input.begin_module_artifact before arg = Result.ok (.Ok pair, after)) :
    after.env.name_map.flat = none ∧ SpellingRouteTotal after := by
  obtain ⟨localMap, nameMap, owners, closure⟩ := entry.spelling_fields_at_begin arc mapErr mapErrOk call
  exact ⟨nameMap.trans unpacked, .of_owner_lookup localMap
    (fun _ _ key _ => by rw [owners]; exact ownerLookup key) closure⟩

/-- A successful writer closes both marks, retaining its earlier
occurrences and associating its returned registry with the fetched rows. -/
theorem ModuleInputAt.after_writer {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} {event : Nat}
    (entry : ModuleInputAt before event) (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) {text : String} (utf8 : strToUTF8? arg.name = some text) :
    ModuleInputAt after (event + 1) := by
  obtain ⟨prior, entryRows⟩ := entry.ready.rows
  obtain ⟨_, _, _, ⟨closedRows, closedTable⟩, source⟩ := call.inner_rows arc mapErrOk entryRows
  obtain ⟨jobs, pending, batch, inactive⟩ := call.inner_idle mapErrOk mark
  let publishing := {call.closed with views := {call.closed.views with artifacts := call.publish.registry}}
  have exit := call.publish.committed arc mapErr mapErrOk jobs pending batch inactive
  have finalTable := exit.2.2.2.2 closedRows closedTable
  have readsAfter key row : env.Environment.get after.env key = Result.ok (.Ok row) ↔
      env.Environment.get call.closed.env key = Result.ok (.Ok row) :=
    (env_get_rows finalTable key row).trans (env_get_rows closedTable key row).symm
  have retained key (found : ∃ row, env.Environment.get before.env key = Result.ok (.Ok row)) :
      ∃ row, env.Environment.get after.env key = Result.ok (.Ok row) := by
    obtain ⟨row, read⟩ := found
    have occupied : prior key ≠ none := by
      rw [(env_get_rows entryRows key row).mp read]
      simp
    obtain ⟨old, kept⟩ := artifact_commit_keeps_live call.closeModule arc mapErrOk entryRows occupied
    exact ⟨old, (readsAfter key old).mpr kept⟩
  have ready := call.after_entry_ready arc mapErr mapErrOk mark entry.ready utf8
  obtain ⟨_, nodes, _⟩ := call.after_store arc mapErr mapErrOk mark entry.ready
  obtain ⟨ordinal, active, _, _⟩ := call.entry_module
  have hasView : before.views.current.isSome = true := by rw [active]; rfl
  have closedMask := artifact_commit_mask_empty call.closeModule mapErrOk mark
    (fun noView => (by rw [noView] at hasView; cases hasView))
  have closedBlocks := artifact_commit_blocks_empty call.closeModule mapErrOk mark hasView
  have closedCount : call.closed.views.next_row = 0#u32 := by
    rw [artifact_commit_next_row call.closeModule mapErrOk]
    simp [mark, active]
  have retired := artifact_commit_inactive_views (before := publishing) call.publish.close mapErrOk inactive
  have finalMask : after.views.partial_definitions.val = [] := by rw [retired.1]; exact closedMask
  have finalBlocks : after.views.installed_blocks.val = [] := by rw [retired.2]; exact closedBlocks
  have finalCount : after.views.next_row.val = 0 := by
    have count := artifact_commit_next_row (before := publishing) call.publish.close mapErrOk
    change after.views.next_row =
      (if cp.publication.views.current.isNone && call.closed.views.current.isSome then 0#u32 else call.closed.views.next_row) at count
    simp [inactive, closedCount] at count
    rw [count]
    rfl
  have frame := call.owner_registry mapErrOk
  obtain ⟨history, recorded, live⟩ := entry.history
  obtain ⟨nextHistory, retainedHistory⟩ := history.after_writer call arc mapErr mapErrOk mark
    (fun key member row read => recorded key member ⟨row, source key row read⟩)
  refine ⟨ready, ?_, ?_, call.after_registry_universes arc mapErr mapErrOk mark entry.ready entry.universes,
    entry.ownership.after_writer call arc mapErr mapErrOk mark entry.pendingOwners,
    entry.closureOrder.of_closures_eq frame.1, ⟨nextHistory, by simp [finalBlocks], ?_⟩,
    fun _ => ⟨finalMask, finalBlocks, finalCount⟩, entry.ordinals.congr (congrArg storage.Base.len frame.1)
      frame.2.2.2.2.1, frame.2.1.symm ▸ entry.identities, ?_, PendingOwnerRows.empty finalCount finalBlocks,
    by simp [finalMask], ?_⟩
  · intro key row found partialFlag
    rcases source key row ((readsAfter key row).mp found) with old | ⟨saved, _⟩
    · exact entry.partials key row old partialFlag
    · exact entry.ready.artifacts.savedDefinitions row saved
  · intro key row found
    have oldType : TermClosed before.t row.ty := by
      rcases source key row ((readsAfter key row).mp found) with old | ⟨saved, _⟩
      · exact entry.types key row old
      · exact entry.savedTypes row saved
    obtain ⟨raw, read, bound⟩ := oldType
    exact ⟨raw, read.mono nodes, bound⟩
  · intro key occ found
    rw [retainedHistory] at found
    exact retained key (live key occ found)
  · rw [frame.2.1, frame.1]
    exact entry.identityLength
  · intro i e slot key found selected
    by_cases same : i = arg.index
    · subst i
      obtain ⟨_, registered, packed⟩ := call.tables_at arc mapErr mapErrOk mark
      have entryAt := Option.some.inj (Result.ok_injective (registered.symm.trans found))
      subst e
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, keys, _, _⟩ := packed
      have member := Result.ok_injective ((keys slot).symm.trans selected)
      rw [call.section_assembly.1] at member
      obtain ⟨row, live⟩ := call.member_live (List.mem_of_getElem? member)
      exact ⟨row, (readsAfter key row).mpr live⟩
    · rw [call.registry_lookup arc mapErr mapErrOk mark i, ite_eq_right same] at found
      exact retained key (entry.registryRows i e slot key found selected)

/-- Advance the physical prefix to the actual imported receiver. New
occurrences come from its directory, and earlier keys keep their rows. -/
theorem ModuleInputAt.after_import {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (entry : ModuleInputAt l.before a.event.val)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    ModuleInputAt l.after (a.event.val + 1) := by
  obtain ⟨opened⟩ := open_module_binds l.bind.openModule
  have beforeInactive : l.before.views.current = none := by
    have read := opened.preflight.inactive
    unfold parse.views.Input.in_module at read
    cases current : l.before.views.current
    · rfl
    · simp [current, core.option.Option.is_some] at read
  obtain ⟨unmasked, _, zero⟩ := entry.idle beforeInactive
  have types key row (found : l.prior key = some row) : TermClosed l.before.t row.ty :=
    entry.types key row ((env_get_rows l.preRows key row).mpr found)
  have oldLive key (read : ∃ row, env.Environment.get l.before.env key = Result.ok (.Ok row)) :
      l.prior key ≠ none := by
    obtain ⟨row, found⟩ := read
    rw [(env_get_rows l.preRows key row).mp found]
    simp
  have fresh := l.bind.local_keys_fresh arc mapErrOk l.preRows unmasked
  have retained key (read : l.prior key ≠ none) :
      ∃ row, env.Environment.get l.after.env key = Result.ok (.Ok row) := by
    have absent : key ∉ l.bind.rows.declarations.val := fun included => read (fresh key included)
    have noMatch : l.declarations.flatten.find? (fun row => row.name == key) = none := by
      apply List.find?_eq_none.mpr
      intro row member same
      exact absent (by rw [← l.declarationKeys, ← beq_iff_eq.mp same]; exact List.mem_map_of_mem member)
    cases old : l.prior key with
    | none => exact (read old).elim
    | some row =>
      exact ⟨row, (env_get_rows l.delta key row).mpr (by simp [installedByKey, noMatch, old])⟩
  have installed key (member : key ∈ l.bind.rows.declarations.val) :
      ∃ row, env.Environment.get l.after.env key = Result.ok (.Ok row) := by
    rw [← l.declarationKeys] at member
    obtain ⟨row, found, rfl⟩ := List.mem_map.mp member
    have distinct := l.declarationKeys.symm ▸ l.bind.replay.payload_prefix_fresh.2
    exact ⟨row, (env_get_rows l.delta _ _).mpr (installedByKey_member distinct found)⟩
  obtain ⟨ready, universes, returnedTypes⟩ := l.bind.after_entry_ready
    arc mapErr mapErrOk entry.ready unmasked entry.universes l.preRows types (module_arg_name_decodes l.argument)
  obtain ⟨ownership, ordinals, order, identities, identityLength⟩ := entry.ownership.after_import l
    arc mapErr mapErrOk unmasked zero entry.identities entry.identityLength entry.ordinals entry.closureOrder
    (fun i e slot key found selected => oldLive key (entry.registryRows i e slot key found selected))
  obtain ⟨history, _, recordedLive⟩ := entry.history
  obtain ⟨nextHistory, occurrences⟩ := history.after_import l arc mapErrOk unmasked
    (fun {k o} found => oldLive k (recordedLive k o found))
  obtain ⟨_, _, effective, openedRows, mask, openedActive⟩ := l.bind.opened_rows_registry arc mapErrOk l.preRows unmasked
  obtain ⟨_, closedInactive, _, _, _, closedMask, closedBlocks, _⟩ :=
    l.bind.close_payload_rows arc mapErrOk openedRows mask openedActive l.reads l.declarationKeys
  obtain ⟨_, replayFrame, _⟩ := l.reads.rows_frame
    (openedRows.kept l.bind.replay.payload_prefix_fresh.1.1.1)
    (l.declarationKeys.symm ▸ l.bind.replay.payload_prefix_fresh.2)
  have replayActive : l.bind.replayed.views.current.isSome = true := by
    have frame := replayFrame.trans l.bind.replay.payload_prefix_fresh.1.1.views
    have currentAt : l.bind.replayed.views.current = l.bind.opened.views.current :=
      congrArg (fun fields => fields.2.1) frame
    rw [currentAt]
    exact openedActive
  have closedCount : l.bind.closed.views.next_row = 0#u32 := by
    have count := artifact_commit_next_row l.bind.closeModule mapErrOk
    rw [count, opened.module_mark_inactive, replayActive]
    rfl
  let publishing := {l.bind.closed with views := {l.bind.closed.views with artifacts := l.bind.publish.registry}}
  obtain ⟨keptMask, keptBlocks⟩ :=
    artifact_commit_inactive_views (before := publishing) l.bind.publish.close mapErrOk closedInactive
  have finalMask : l.after.views.partial_definitions.val = [] := by rw [keptMask]; exact closedMask
  have finalBlocks : l.after.views.installed_blocks.val = [] := by rw [keptBlocks]; exact closedBlocks
  have finalCount : l.after.views.next_row.val = 0 := by
    have count := artifact_commit_next_row (before := publishing) l.bind.publish.close mapErrOk
    change l.after.views.next_row = (if l.bind.pair.publication.views.current.isNone &&
      l.bind.closed.views.current.isSome then 0#u32 else l.bind.closed.views.next_row) at count
    simp [closedInactive, closedCount] at count
    rw [count]
    rfl
  refine ⟨ready, l.bind.after_partial_definitions arc mapErr mapErrOk l.preRows unmasked entry.partials,
    returnedTypes, universes, ownership, order, ⟨nextHistory, by simp [finalBlocks], ?_⟩,
    fun _ => ⟨finalMask, finalBlocks, finalCount⟩, ordinals, identities, identityLength,
    PendingOwnerRows.empty finalCount finalBlocks, by simp [finalMask], ?_⟩
  · intro key occ found
    rw [occurrences] at found
    cases atIndex : l.bind.rows.declarations.val.idxOf? key with
    | none =>
      rw [atIndex] at found
      exact retained key (oldLive key (recordedLive key occ found))
    | some i =>
      obtain ⟨bound, named, _⟩ := List.idxOf?_eq_some_iff.mp atIndex
      exact installed key (named ▸ List.getElem_mem (h := bound))
  · intro i e slot key found selected
    by_cases same : i = l.module.index
    · subst i
      obtain ⟨_, registered, packed⟩ := l.registry
      have entryAt := Option.some.inj (Result.ok_injective (registered.symm.trans found))
      subst e
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, keys, _, _⟩ := packed
      exact installed key (List.mem_of_getElem? (Result.ok_injective ((keys slot).symm.trans selected)))
    · have old := (l.priorRegistry i same).symm ▸ found
      exact retained key (oldLive key (entry.registryRows i e slot key old selected))

/-- View naming can intern a prefix or mint a copy. Both operations keep
every installed declaration and the publication journals. -/
theorem ModuleInputAt.view_op {before after : parse.Input} {event : Nat} {op : ViewCallOp} {key : U32}
    (entry : ModuleInputAt before event) (call : op.run before = Result.ok (key, after)) :
    ModuleInputAt after (event + 1) := by
  have kept : DeclarationFrame before after ∧ after.t = before.t := by
    cases op with
    | declarationName _ => exact view_declaration_name_frame call
    | displayName _ =>
      obtain ⟨frame, _, terms⟩ := display_name_frame call
      exact ⟨frame, terms⟩
  obtain ⟨frame, terms⟩ := kept
  obtain ⟨rows, table⟩ := entry.ready.rows
  have afterRows := table.kept frame.1
  have ready : WriterEntryReady after :=
    ⟨⟨rows, afterRows⟩, frame.2.2.2.2.name_keys entry.ready.names,
      entry.ready.artifacts.rows_frame table afterRows frame.views,
      terms.symm ▸ entry.ready.store, terms.symm ▸ entry.ready.levels, terms.symm ▸ entry.ready.inst⟩
  exact entry.keep_rows ready frame.2.1
    (fun key row => (env_get_rows afterRows key row).trans (env_get_rows table key row).symm)
    (terms.symm ▸ .refl _) (terms.symm ▸ .refl _) (Nat.le_succ _)

/-- Each live input carries its own registry and row history. Host drops
remove entries and cannot create an occurrence. -/
def ModuleInputsAt (state : EndHostState) (event : Nat) : Prop :=
  ∀ inputId input, state.inputs inputId = some input → ModuleInputAt input event

theorem ModuleInputsAt.empty (event : Nat) : ModuleInputsAt EndHostState.empty event := by
  intro _ _ impossible
  cases impossible

theorem ModuleInputsAt.drop {state : EndHostState} {event : Nat} (entry : ModuleInputsAt state event)
    (obs : EndHostObs) : ModuleInputsAt (obs.applyDrops state) event := by
  intro id input selected
  change (if id ∈ obs.droppedInputs then none else state.inputs id) = some input at selected
  split at selected
  · cases selected
  · exact entry id input selected

theorem ModuleInputAt.advance {input : parse.Input} {event next : Nat}
    (entry : ModuleInputAt input event) (elapsed : event ≤ next) : ModuleInputAt input next :=
  entry.keep_rows entry.ready rfl (fun _ _ => Iff.rfl) (.refl _) (.refl _) elapsed

theorem ModuleInputsAt.set_input {state : EndHostState} {event next : Nat}
    (entry : ModuleInputsAt state event) {id : InputId} {input : parse.Input}
    (updated : ModuleInputAt input next) (elapsed : event ≤ next) (marks : List ActiveMark) :
    ModuleInputsAt (state.setInput id input marks) next := by
  intro index out read
  by_cases same : index = id
  · subst index
    simp only [EndHostState.setInput, setHostEntry, ↓reduceIte, eq_self, Option.some.injEq] at read
    exact read ▸ updated
  · simp only [EndHostState.setInput, setHostEntry, ite_eq_right same] at read
    exact (entry index out read).advance elapsed

/-- The state for a returned event is the previous prefix's terminal state
after that event's own host drops. -/
theorem _root_.Leap.EndStatement.ModuleExec.predecessor_at {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p)
    (event : Fin p.length) :
    ModuleExec I (p.take event.val) ∧ p[event.val].index = event.val ∧
      p[event.val].pre = p[event.val].hostObs.applyDrops (EndPrefix.endState (p.take event.val)) := by
  induction run with
  | nil => exact Fin.elim0 event
  | @snoc prior last exec index step ih =>
    by_cases earlier : event.val < prior.length
    · convert ih ⟨event.val, earlier⟩ using 1
      · rw [List.take_append_of_le_length (Nat.le_of_lt earlier)]
      · rw [List.getElem_append_left earlier, List.take_append_of_le_length (Nat.le_of_lt earlier)]
    · have atEnd : event.val = prior.length := by
        have bound := event.isLt
        simp only [List.length_append, List.length_singleton] at bound
        omega
      have atLast : (prior ++ [last])[event.val] = last := by
        rw [List.getElem_append_right (Nat.le_of_eq atEnd.symm)]
        simp only [atEnd, Nat.sub_self, List.getElem_cons_zero]
      have takeEq : (prior ++ [last]).take event.val = prior := by
        rw [atEnd, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      rw [atLast, takeEq]
      exact ⟨exec, index.trans atEnd.symm, step.2.1⟩

/-- Prefix invariants can be read at the corresponding live input of a
particular returned event, including writer and receiver events. -/
theorem ModuleInputsAt.before_event {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p)
    (event : Fin p.length) (entry : ModuleInputsAt (EndPrefix.endState (p.take event.val)) event.val)
    {id : InputId} {input : parse.Input} (read : p[event.val].pre.inputs id = some input) :
    ModuleInputAt input event.val := by
  rw [(run.predecessor_at event).2.2] at read
  exact (entry.drop p[event.val].hostObs) id input read

/-- Advance the selected receiver after a host update, while the other live
inputs carry their histories to the next event. -/
private theorem ModuleInputsAt.returned {pre post : EndHostState} {event : Nat}
    (entry : ModuleInputsAt pre event) {id : InputId} {input : parse.Input}
    (updated : ModuleInputAt input (event + 1))
    (frame : post.inputs = setHostEntry pre.inputs id (some input)) : ModuleInputsAt post (event + 1) := by
  intro i out read
  rw [frame] at read
  exact entry.set_input updated (Nat.le_succ _) List.nil i out read

theorem ModuleInputsAt.new_input_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {threads : NonZeroUsize} {obs : EndHostObs} {ret : CallReturn (.newInput threads)}
    (entry : ModuleInputsAt pre event) (arc : ArcGetMutLaw)
    (graph : sessionGraphAt b state event (.newInput threads) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨input, call, _, frame, _⟩ := graph.1.2.2
  exact entry.returned (ModuleInputAt.new_input arc call) (funext frame)

theorem ModuleInputsAt.str_name_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {parent : U32} {text : String} {obs : EndHostObs} {ret : U32}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.strName id parent text) ret pre post obs)
    (live : LiveEvent (sessionEventAt event (.strName id parent text) ret pre post obs)) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, fits, read, call, frame⟩ := graph.1.2.2
  obtain ⟨selected, found, bound, _⟩ := live
  cases Option.some.inj (found.symm.trans read)
  exact entry.returned ((entry id before read).str_name bound ⟨text, abi_string_decodes text fits⟩ call)
    (funext frame.1)

theorem ModuleInputsAt.num_name_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {parent : U32} {part : num_bigint.biguint.BigUint}
    {obs : EndHostObs} {ret : U32}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.numName id parent part) ret pre post obs)
    (live : LiveEvent (sessionEventAt event (.numName id parent part) ret pre post obs)) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, frame⟩ := graph.1.2.2
  obtain ⟨selected, found, bound⟩ := live
  cases Option.some.inj (found.symm.trans read)
  exact entry.returned ((entry id before read).num_name bound call) (funext frame.1)

theorem ModuleInputsAt.level_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {level : level_ast.Univ} {obs : EndHostObs} {ret : U32}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.level id level) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, frame⟩ := graph.1.2.2
  exact entry.returned ((entry id before read).level call) (funext frame.1)

theorem ModuleInputsAt.node_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {node : expr_ast.Node} {obs : EndHostObs} {ret : U32}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.node id node) ret pre post obs)
    (live : LiveEvent (sessionEventAt event (.node id node) ret pre post obs)) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, frame⟩ := graph.1.2.2
  obtain ⟨selected, found, handles⟩ := live
  cases Option.some.inj (found.symm.trans read)
  exact entry.returned ((entry id before read).node handles call) (funext frame.1)

theorem ModuleInputsAt.take_release_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {obs : EndHostObs} {ret : Bool}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.takeRelease id) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, frame⟩ := graph.1.2.2
  exact entry.returned ((entry id before read).take_release call) (funext frame.1)

theorem ModuleInputsAt.release_mem_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {obs : EndHostObs} {ret : CallReturn (.releaseMem id)}
    (entry : ModuleInputsAt pre event) (arc : ArcGetMutLaw)
    (unpacked : ∀ input, pre.inputs id = some input → InputUnpacked input)
    (graph : sessionGraphAt b state event (.releaseMem id) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, frame⟩ := graph.1.2.2
  exact entry.returned ((entry id before read).release_mem arc (unpacked _ read) call) (funext frame.1)

theorem ModuleInputsAt.view_op_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {op : ViewCallOp} {obs : EndHostObs} {ret : U32}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.viewOp id op) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, frame⟩ := graph.1.2.2
  exact entry.returned ((entry id before read).view_op call) (funext frame.1)

theorem ModuleInputsAt.inspect_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {op : InspectOp} {obs : EndHostObs} {ret : op.Ret}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.inspect id op) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, read, _, frame⟩ := graph.1.2.2
  exact entry.returned ((entry id before read).advance (Nat.le_succ _)) (funext frame.1)

theorem ModuleInputsAt.name_native_return {pre post : EndHostState} {event : Nat}
    {i : InputId} {m : U32} {text : Str} {obs : EndHostObs}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (entry : ModuleInputsAt pre event)
    (graph : mutateAt pre post i status obs (fun input => parse.views.Input.name_native_module input m text)) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, _, rfl⟩ := graph
  exact entry.returned ((entry i before read).name_native call) rfl

theorem ModuleInputsAt.flush_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {obs : EndHostObs} {ret : CallReturn (.flush id)}
    (entry : ModuleInputsAt pre event) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (graph : sessionGraphAt b state event (.flush id) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, frame⟩ := graph.1.2.2
  exact entry.returned ((entry id before read).flush arc okFrame errFrame call) (funext frame.1)

theorem ModuleInputsAt.new_root_return {pre post : EndHostState} {event : Nat}
    {threads : NonZeroUsize} {input : parse.Input} (entry : ModuleInputsAt pre event)
    (arc : ArcGetMutLaw) (call : parse.Input.new_root threads = Result.ok input)
    (frame : post = pre.setInput event input List.nil) : ModuleInputsAt post (event + 1) := by
  subst post
  exact entry.set_input (ModuleInputAt.new_root arc call) (Nat.le_succ _) List.nil

theorem ModuleInputsAt.enter_root_return_ok {pre post : EndHostState} {event : Nat}
    {id : InputId} {module : U32} {text : Str} {imports : Slice U32} {mask : Slice (U32 × U32)}
    {obs : EndHostObs} (entry : ModuleInputsAt pre event) (arc : ArcGetMutLaw)
    (graph : mutateAt pre post id (.Ok ()) obs (fun input =>
      parse.views.Input.enter_root_view input module text imports mask)) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, read, call, _, rfl⟩ := graph
  exact entry.returned ((entry id before read).enter_root arc call) rfl

theorem ModuleInputsAt.begin_return_ok {pre post : EndHostState} {event : Nat} {id : InputId}
    {arg : parse.artifact.Module} {token : TokenId} {obs : EndHostObs}
    (entry : ModuleInputsAt pre event) (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (graph : beginAt pre post event id arg (.Ok token) obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, verdict, read, call, _, returned⟩ := graph
  cases verdict with
  | Err _ =>
    cases returned.1
  | Ok _ =>
    obtain ⟨_, rfl⟩ := returned
    exact entry.returned ((entry id before read).begin_module arc mapErr mapErrOk call) rfl

/-- The host's checkpoint arm keeps the live prefix on either verdict. -/
theorem ModuleInputsAt.checkpoint_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {obs : EndHostObs} {ret : CallReturn (.checkpoint id)}
    (entry : ModuleInputsAt pre event) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (graph : sessionGraphAt b state event (.checkpoint id) ret pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, verdict, selected, call, returned⟩ := graph.1.2.2
  have reached := entry id before selected
  cases verdict <;> cases ret
  · obtain ⟨_, frame, _⟩ := returned
    exact entry.returned ((reached.checkpoint arc okFrame okSource call).advance (Nat.le_succ _)) (funext frame)
  · exact False.elim returned
  · exact False.elim returned
  · exact entry.returned (reached.checkpoint_error arc okFrame errFrame call) (funext returned.2.1)

/-- The allocated host token, new active mark and returned receiver are the
three projections of the same successful ordinary checkpoint. -/
theorem checkpoint_success_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {token : TokenId} {obs : EndHostObs}
    (graph : sessionGraphAt b state event (.checkpoint id) (.Ok token) pre post obs) :
    ∃ before after cp, pre.inputs id = some before ∧ post.inputs id = some after ∧
      parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after) ∧
      post.tokens token = some cp ∧ token = (event, 0) ∧
      post.marks id = ⟨token, cp.owner⟩ :: pre.marks id := by
  obtain ⟨before, after, verdict, selected, call, returned⟩ := graph.1.2.2
  cases verdict with
  | Err _ => exact False.elim returned
  | Ok cp =>
    obtain ⟨tokenAt, frame, _, tokens, _⟩ := returned
    have afterAt : post.inputs id = some after := by
      simpa only [EndHostState.session, ↓reduceIte, eq_self] using frame id
    have cpAt : post.tokens token = some cp := by
      simpa only [EndHostState.session, ↓reduceIte, eq_self] using tokens token
    obtain ⟨marked, markedAt, stack⟩ := graph.2.1
    have same := Option.some.inj (markedAt.symm.trans cpAt)
    subst marked
    exact ⟨before, after, cp, selected, afterAt, call, cpAt, tokenAt,
      by rw [stack]; simp only [setHostEntry, ↓reduceIte, eq_self]⟩

/-- The host selects the ordinary token and receiver used by the commit.
The view condition is needed only on the accepted return. -/
theorem ModuleInputsAt.commit_checkpoint_return {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {token : TokenId} {obs : EndHostObs}
    {ret : CallReturn (.commitCp id token)}
    (entry : ModuleInputsAt pre event) (arc : ArcGetMutLaw) (okFrame : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (errFrame : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    (graph : sessionGraphAt b state event (.commitCp id token) ret pre post obs)
    (keepView : ∀ input cp, pre.inputs id = some input → pre.tokens token = some cp →
      ret = .Ok () → cp.views.current.isSome ∨ input.views.current = none) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, cp, read, selected, call, _, frame, _⟩ := graph.1.2.2
  exact entry.returned ((entry id before read).commit_checkpoint arc okFrame okSource
    errFrame call (keepView before cp read selected)) (funext frame)

/-- Wrong-owner rollback consumes its token and leaves the receiver at the
same physical prefix. -/
theorem ModuleInputsAt.rollback_checkpoint_refusal {b : BuildIdentity} {state pre post : EndHostState}
    {event : Nat} {id : InputId} {token : TokenId} {obs : EndHostObs}
    {error : error_ast.Error error.Diagnostic}
    (entry : ModuleInputsAt pre event)
    (graph : sessionGraphAt b state event (.rollbackCp id token) (.Err error) pre post obs) :
    ModuleInputsAt post (event + 1) := by
  obtain ⟨before, after, _, read, _, _, _, frame, _, _, _, _, _, _, unchanged, _⟩ := graph.1.2.2
  subst after
  exact entry.returned ((entry id before read).advance (Nat.le_succ _)) (funext frame)

/-- At a writer event, the predicate at the preceding prefix supplies the
physical witness and the readiness of the actual returned host state. -/
theorem ModuleInputsAt.writer_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p)
    (entry : ModuleInputsAt (EndPrefix.endState (p.take w.event.val)) w.event.val)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    Nonempty (WriterAt I w) ∧ ModuleInputsAt p[w.event].post (w.event.val + 1) := by
  obtain ⟨before, after, pair, module, sec, pre, _, owned, argument, _, written, _, _, _, _, frame⟩ :=
    w.commit_at run
  have reached := entry.before_event run w.event pre
  have physical := writer_at_return_of_ready run w arc mapErr mapErrOk
    (fun _ read => (entry.before_event run w.event read).ready)
  obtain ⟨bind⟩ := writer_binds written
  have ready := reached.after_writer bind arc mapErr mapErrOk (product_module_mark_inactive run w owned)
    (module_arg_name_decodes argument)
  have drops := (run.predecessor_at w.event).2.2
  exact ⟨physical, (drops.symm ▸ entry.drop p[w.event].hostObs).returned ready frame⟩

/-- At a receiver event, read dependency addresses from the actual
predecessor history and then advance the returned host state. -/
theorem ModuleInputsAt.receiver_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p)
    (entry : ModuleInputsAt (EndPrefix.endState (p.take a.event.val)) a.event.val)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    Nonempty (ReceiverAt I a) ∧ ModuleInputsAt p[a.event].post (a.event.val + 1) := by
  obtain ⟨before, after, module, fits, tag, pre, post, _, imported, _, frame⟩ := a.import_at run
  obtain ⟨bind⟩ := reader_binds imported
  obtain ⟨opened⟩ := open_module_binds bind.openModule
  have inactive : before.views.current = none := by
    have read := opened.preflight.inactive
    unfold parse.views.Input.in_module at read
    cases current : before.views.current
    · rfl
    · simp [current, core.option.Option.is_some] at read
  have unmasked := (entry.before_event run a.event pre).idle inactive |>.1
  obtain ⟨witness⟩ := receiver_at_return_of_history run a arc mapErr mapErrOk (fun input read => by
    cases Option.some.inj (read.symm.trans pre)
    have reached := entry.before_event run a.event pre
    exact ⟨reached.ready.rows, unmasked, reached.closureOrder, reached.ownership⟩)
    (fun _ read => by
      obtain ⟨history, _, _⟩ := (entry.before_event run a.event read).history
      exact ⟨history⟩)
  have reached := entry.before_event run a.event witness.localReturn.source
  have ready := reached.after_import witness.localReturn arc mapErr mapErrOk
  have same := Option.some.inj (witness.localReturn.returned.symm.trans post)
  have drops := (run.predecessor_at a.event).2.2
  exact ⟨⟨witness⟩, (drops.symm ▸ entry.drop p[a.event].hostObs).returned (same ▸ ready) frame⟩

end Layered.Check.ModuleCodec
