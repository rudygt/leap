import Layered.Check.ModuleInstallRows
import Layered.Check.Transaction
import Layered.Check.FlushFrames
import Layered.Check.FlushFields
import Layered.Check.ModuleOpen
import Layered.Check.ModuleOwnerJournal
import Layered.Session.Declare

/-! # Declaration and registry lookups across artifact checkpoint closes -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (lookupDeclInMap arenaLen NonZeroUsize)
open Leap.Refinement.Terms

namespace Layered.Check.ModuleCodec

private noncomputable abbrev wordMapGet {V : Type} :=
  storage.Map.get (V := V) U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)

private theorem map_commit_undo {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K} {before after : storage.Map K V}
    (call : storage.Map.commit hash eq stable before = Result.ok after) :
    after = { before with undo := after.undo } := by
  unfold storage.Map.commit at call
  cases saved : before.undo with
  | none => simp [saved, core.option.Option.as_mut, core.option.Option.expect0Mut1T0,
      core.option.Option.unwrapMut0T0] at call
  | some undo =>
    obtain ⟨⟨_, _⟩, asMut, call⟩ := bind_eq_ok call
    rw [saved] at asMut
    simp only [core.option.Option.as_mut] at asMut
    cases Result.ok_injective asMut
    obtain ⟨⟨_, _⟩, expected, call⟩ := bind_eq_ok call
    simp only [core.option.Option.expect0Mut1T0] at expected
    cases Result.ok_injective expected
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    split at call <;> cases Result.ok_injective call <;> rfl

private theorem word_map_get_undo {V : Type} {before after : storage.Map U32 V}
    (unchanged : after = { before with undo := after.undo }) (key : U32) :
    wordMapGet after key = wordMapGet before key := by
  rw [unchanged]
  unfold wordMapGet storage.Map.get
  congr 1
  funext item
  cases item with
  | some _ => rfl
  | none =>
    dsimp only
    split
    · rfl
    · congr 1
      funext removed
      split
      · rfl
      · apply get_base_flat
        rfl

private theorem word_map_commit_get {V : Type} {before after : storage.Map U32 V}
    (call : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      before = Result.ok after) (key : U32) :
    wordMapGet after key = wordMapGet before key :=
  word_map_get_undo (map_commit_undo call) key

private theorem map_begin_undo {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K} {before after : storage.Map K V}
    (call : storage.Map.begin hash eq stable before = Result.ok after) :
    after = { before with undo := after.undo } := by
  unfold storage.Map.begin at call
  split at call
  · cases Result.ok_injective call
    rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl

private theorem begin_env_fields (arc : ArcGetMutLaw)
    {before after : env.Environment} {nameMark : Usize}
    (call : env.Environment.begin_transaction before = Result.ok (.Ok nameMark, after)) :
    after.decls = { before.decls with undo := after.decls.undo } ∧
    after.name_map = { before.name_map with undo := after.name_map.undo } ∧
    after.name_intern = { before.name_intern with undo := after.name_intern.undo } ∧
    after.checking_cache = none ∧
    verified_arena.Arena.freeze before.names = Result.ok (true, after.names) ∧
    verified_arena.Arena.freeze before.name_keys = Result.ok (true, after.name_keys) := by
  unfold env.Environment.begin_transaction at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  obtain ⟨⟨_, _⟩, displays, call⟩ := bind_eq_ok call
  obtain ⟨_, displaysOk, call⟩ := bind_eq_ok call
  rw [Layered.Terms.massert_ok displaysOk] at displays
  obtain ⟨⟨_, _⟩, names, call⟩ := bind_eq_ok call
  obtain ⟨_, namesOk, call⟩ := bind_eq_ok call
  rw [Layered.Terms.massert_ok namesOk] at names
  obtain ⟨⟨_, writeDecls⟩, exclusiveDecls, call⟩ := bind_eq_ok call
  obtain ⟨rfl, backDecls⟩ := arc_exclusive_mut_ok arc exclusiveDecls
  obtain ⟨decls, beganDecls, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, writeNames⟩, exclusiveNames, call⟩ := bind_eq_ok call
  obtain ⟨rfl, backNames⟩ := arc_exclusive_mut_ok arc exclusiveNames
  obtain ⟨nameMap, beganNames, call⟩ := bind_eq_ok call
  obtain ⟨_, intern, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨by simpa only [backDecls] using map_begin_undo beganDecls,
    by simpa only [backNames] using map_begin_undo beganNames, map_begin_undo intern, rfl, displays, names⟩

theorem begin_env_rows (arc : ArcGetMutLaw)
    {before after : env.Environment} {nameMark : Usize} {rows : U32 → Option env.Decl}
    (table : EnvRows before rows)
    (call : env.Environment.begin_transaction before = Result.ok (.Ok nameMark, after)) :
    EnvRows after rows := by
  obtain ⟨decls, _, _, noCache, _, _⟩ := begin_env_fields arc call
  refine ⟨fun key => (word_map_get_undo decls key).trans (table.map key), table.names, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (intro c entries cached; rw [noCache] at cached; cases cached)

/-- The checkpoint begins journals and freezes arenas without changing any
environment lookup. -/
theorem begin_env_agrees (arc : ArcGetMutLaw) {before after : env.Environment} {nameMark : Usize}
    (displays : Leap.Refinement.Terms.InMemoryArenaWF before.names) (keys : Leap.Refinement.Terms.InMemoryArenaWF before.name_keys)
    (call : env.Environment.begin_transaction before = Result.ok (.Ok nameMark, after)) :
    EnvAgrees after before ∧ Leap.Refinement.Terms.InMemoryArenaWF after.names ∧
      Leap.Refinement.Terms.InMemoryArenaWF after.name_keys := by
  obtain ⟨decls, nameMap, intern, _, freezeDisplays, freezeKeys⟩ := begin_env_fields arc call
  obtain ⟨displaysWF, displayVals⟩ := arena_freeze_vals arc displays freezeDisplays
  obtain ⟨keysWF, keyVals⟩ := arena_freeze_vals arc keys freezeKeys
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, displayVals, keyVals⟩, displaysWF, keysWF⟩
  · rw [decls]; rfl
  · rw [decls]
  · rw [nameMap]; rfl
  · rw [nameMap]
  · rw [intern]; rfl
  · rw [intern]

private theorem commit_env_agrees (arc : ArcGetMutLaw) {before after : env.Environment}
    (call : env.Environment.commit_transaction before = Result.ok after) :
    EnvAgrees after before ∧ after.names = before.names ∧ after.name_keys = before.name_keys ∧
      after.checking_cache = before.checking_cache := by
  unfold env.Environment.commit_transaction at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, backDecls⟩, exclusive, call⟩ := bind_eq_ok call
  obtain ⟨rfl, declBack⟩ := arc_exclusive_mut_ok arc exclusive
  obtain ⟨decls, declAt, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, backNames⟩, exclusive, call⟩ := bind_eq_ok call
  obtain ⟨rfl, nameBack⟩ := arc_exclusive_mut_ok arc exclusive
  obtain ⟨names, nameAt, call⟩ := bind_eq_ok call
  obtain ⟨intern, internAt, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have declsEq := Layered.Session.map_commit_frame declAt
  have namesEq := Layered.Session.map_commit_frame nameAt
  have internEq := Layered.Session.map_commit_frame internAt
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, rfl, rfl, rfl⟩
  · change mapSnap (backDecls decls) = mapSnap before.decls
    rw [declBack, declsEq]
    rfl
  · change (backDecls decls).flat = before.decls.flat
    rw [declBack, declsEq]
  · change mapSnap (backNames names) = mapSnap before.name_map
    rw [nameBack, namesEq]
    rfl
  · change (backNames names).flat = before.name_map.flat
    rw [nameBack, namesEq]
  · change mapSnap intern = mapSnap before.name_intern
    rw [internEq]
    rfl
  · change intern.flat = before.name_intern.flat
    rw [internEq]

private theorem commit_env_frame (arc : ArcGetMutLaw)
    {before after : env.Environment}
    (call : env.Environment.commit_transaction before = Result.ok after) :
    after.names = before.names ∧ after.name_keys = before.name_keys ∧
      ∀ rows : U32 → Option env.Decl, EnvRows before rows → EnvRows after rows := by
  obtain ⟨agree, names, nameKeys, cache⟩ := commit_env_agrees arc call
  exact ⟨names, nameKeys, fun _ rows => rows.agree agree (.inr cache)⟩


private theorem clear_view_fields {before after : parse.views.ModuleViews}
    (call : before.clear_view = Result.ok after) :
    after = { before with «local» := after.local, minted := after.minted, generation := after.generation } := by
  unfold parse.views.ModuleViews.clear_view at call
  unwind call
  all_goals cases Result.ok_injective call; rfl

private theorem clear_view_frame {before after : parse.views.ModuleViews}
    (call : parse.views.ModuleViews.clear_view before = Result.ok after) :
    after.artifacts = before.artifacts ∧ after.copy_of = before.copy_of ∧ after.current = before.current ∧
      after.partial_definitions = before.partial_definitions ∧ after.installed_blocks = before.installed_blocks := by
  rw [clear_view_fields call]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem commit_views_lookups {before after : parse.views.ModuleViews}
    {mark : parse.views.ViewsMark} (call : parse.views.ModuleViews.commit before mark = Result.ok after) :
    (∀ key, wordMapGet after.artifacts key = wordMapGet before.artifacts key) ∧
    (∀ key, wordMapGet after.copy_of key = wordMapGet before.copy_of key) ∧
    (mark.current = none → after.current = none) ∧
    after.partial_definitions = before.partial_definitions ∧
    (mark.current = none → before.current.isSome = true → after.installed_blocks.val = []) ∧
    (before.current = none → after.installed_blocks = before.installed_blocks) := by
  unfold parse.views.ModuleViews.commit at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨registry, committed, call⟩ := bind_eq_ok call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨copies, copyAt, call⟩ := bind_eq_ok call
  have kept : after.artifacts = registry ∧ after.copy_of = copies ∧
      (mark.current = none → after.current = none) ∧
      after.partial_definitions = before.partial_definitions ∧
      (mark.current = none → before.current.isSome = true → after.installed_blocks.val = []) ∧
      (before.current = none → after.installed_blocks = before.installed_blocks) := by
    dsimp only at call
    split at call
    · split at call
      · rename_i marked active
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨blocks, cleared, call⟩ := bind_eq_ok call
        obtain ⟨artifacts, copies, current, mask, keptBlocks⟩ := clear_view_frame call
        refine ⟨artifacts, copies, fun _ => current, mask, fun _ _ => ?_, fun inactive => ?_⟩
        · change after.installed_blocks = blocks at keptBlocks
          rw [keptBlocks]
          unfold alloc.vec.Vec.clear at cleared
          cases Result.ok_injective cleared
          rfl
        · simp [inactive, core.option.Option.is_some] at active
      · rename_i inactive
        cases Result.ok_injective call
        refine ⟨rfl, rfl, fun _ => ?_, rfl, fun _ active => ?_, fun _ => rfl⟩
        · cases present : before.current
          · rfl
          · simp [present, core.option.Option.is_some] at inactive
        · simp [← active, core.option.Option.is_some] at inactive
    · rename_i outer
      cases Result.ok_injective call
      refine ⟨rfl, rfl, fun markAt => ?_, rfl, fun markAt _ => ?_, fun _ => rfl⟩
      all_goals simp [markAt, core.option.Option.is_none] at outer
  exact ⟨fun key => kept.1.symm ▸ word_map_commit_get committed key,
    fun key => kept.2.1.symm ▸ word_map_commit_get copyAt key, kept.2.2⟩

private theorem clear_view_preserves_numbering {before after : parse.views.ModuleViews}
    (call : before.clear_view = Result.ok after) :
    after.owners = before.owners ∧ after.next_row = before.next_row := by
  rw [clear_view_fields call]
  exact ⟨rfl, rfl⟩

/-- The returned rollback either refuses at ownership or uses the state
returned by joining outstanding work before rewinding its arenas and maps. -/
theorem checkpoint_rollback_frame {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : parse.transaction.Input.rollback before cp = Result.ok (status, after)) :
    (∃ error, status = .Err error ∧ after = before) ∨
      ∃ verdict joined frozen, status = .Ok () ∧
        parse.Input.finish before = Result.ok (verdict, joined) ∧
        term.Terms.freeze joined.t = Result.ok frozen ∧
        term.Terms.rewind frozen cp.terms = Result.ok after.t ∧
        env.Environment.rollback_transaction joined.env cp.names = Result.ok after.env ∧
        parse.views.ModuleViews.rollback joined.views after.t after.env cp.views  = Result.ok after.views ∧
        after.transaction = cp.parent := by
  unfold parse.transaction.Input.rollback at call
  obtain ⟨owner, _, call⟩ := bind_eq_ok call
  cases owner with
  | Err error =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨error, rfl, rfl⟩
  | Ok _ =>
    obtain ⟨⟨verdict, joined⟩, joinedAt, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, cleared, call⟩ := bind_eq_ok call
    unfold parse.transaction.Input.clear_checking_stores at cleared
    iterate 2 obtain ⟨_, _, cleared⟩ := bind_eq_ok cleared
    cases Result.ok_injective cleared
    obtain ⟨frozen, freezeAt, call⟩ := bind_eq_ok call
    obtain ⟨terms, rewindAt, call⟩ := bind_eq_ok call
    obtain ⟨_, forgot, call⟩ := bind_eq_ok call
    unfold declaration.identical.Input.forget_fingerprints at forgot
    obtain ⟨_, _, forgot⟩ := bind_eq_ok forgot
    cases Result.ok_injective forgot
    obtain ⟨_, envAt, call⟩ := bind_eq_ok call
    iterate 8 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, viewsAt, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inr ⟨verdict, joined, frozen, rfl, joinedAt, freezeAt, rewindAt, envAt, viewsAt, rfl⟩

/-- The active or inactive view returned by rollback uses the owner journal's
restored map, the recorded row counter and the recorded writing-vector extent. -/
theorem rollback_owner_views {before after saved : parse.views.ModuleViews}
    {terms : term.Terms} {environment : env.Environment} {mark : parse.views.ViewsMark}
    {snapshots : List OwnerSnapshot}
    (call : before.rollback terms environment mark = Result.ok after)
    (journal : OwnerJournaled before.owners (snapshots ++ [ownerSnapshot saved.owners]))
    (backing : before.owners.base = saved.owners.base) :
    OwnerJournaled after.owners snapshots ∧
    (∀ key, storage.packed.OwnerMap.lookup_entry after.owners key =
      storage.packed.OwnerMap.lookup_entry saved.owners key) ∧
    after.current = mark.current ∧ after.next_row = mark.next_row ∧
    after.installed_blocks.val = before.installed_blocks.val.take mark.blocks.val := by
  unfold parse.views.ModuleViews.rollback at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨owners, ownerRollback, call⟩ := bind_eq_ok call
  iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨blocks, truncated, call⟩ := bind_eq_ok call
  obtain ⟨⟨direct, mask⟩, _, call⟩ := bind_eq_ok call
  obtain ⟨cleared, clearedAt, call⟩ := bind_eq_ok call
  obtain ⟨_, _, clearCurrent, _, clearBlocks⟩ := clear_view_frame clearedAt
  obtain ⟨clearOwners, clearRow⟩ := clear_view_preserves_numbering clearedAt
  obtain ⟨retained, savedAt, base⟩ := owner_journal_rollback journal ownerRollback
  have blockContents : blocks.val = before.installed_blocks.val.take mark.blocks.val := by
    unfold alloc.vec.Vec.truncate at truncated
    cases Result.ok_injective truncated
    change (Slice.from _ _).val = _
    simp only [Slice.from_val]
  have atReturn : after.owners = owners ∧ after.next_row = mark.next_row ∧
      after.current = mark.current ∧ after.installed_blocks = blocks := by
    dsimp only at call
    split at call
    · obtain ⟨⟨verdict, selected⟩, selectedAt, call⟩ := bind_eq_ok call
      cases verdict with
      | Err _ => simp [core.result.Result.expect] at call
      | Ok value =>
        cases value
        change Aeneas.Std.bind (Result.ok (() : Unit)) (fun _ => Result.ok selected) = Result.ok after at call
        rw [bind_ok] at call
        cases Result.ok_injective call
        obtain ⟨active, vector, fields⟩ := select_all_keeps_owner_state selectedAt
        exact ⟨(congrArg (fun f => f.2.2.1) fields).trans clearOwners,
          (congrArg Prod.fst fields).trans clearRow, active.trans clearCurrent, vector.trans clearBlocks⟩
    · cases Result.ok_injective call
      exact ⟨clearOwners, clearRow, clearCurrent, clearBlocks⟩
  obtain ⟨ownerAt, offset, active, blockAt⟩ := atReturn
  refine ⟨ownerAt.symm ▸ retained, fun key => ?_, active, offset, ?_⟩
  · rw [ownerAt]
    exact owner_snapshot_lookup savedAt (base.trans backing) key
  · rw [blockAt, blockContents]

/-- The view rollback restores the module directory and its parallel
closure and identity vectors at the recorded extent. -/
theorem rollback_module_directory {before after saved : parse.views.ModuleViews}
    {terms : term.Terms} {environment : env.Environment} {mark : parse.views.ViewsMark}
    {snapshots : List (MapSnap U32 U32)}
    (call : before.rollback terms environment mark = Result.ok after)
    (journal : Journaled before.modules (snapshots ++ [mapSnap saved.modules]))
    (backing : before.modules.flat = saved.modules.flat)
    (closures : BaseExtends saved.closures before.closures)
    (identities : BaseExtends saved.identities before.identities)
    (extent : mark.closures = saved.closures.len)
    (identityExtent : saved.identities.len = saved.closures.len) :
    after.closures = saved.closures ∧ after.identities = saved.identities ∧
      after.native_modules = before.native_modules ∧ after.native_indices = before.native_indices ∧
      (∀ key, moduleMapGet after.modules key = moduleMapGet saved.modules key) ∧
      Journaled after.modules snapshots := by
  unfold parse.views.ModuleViews.rollback at call
  obtain ⟨modules, rollbackMap, call⟩ := bind_eq_ok call
  iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨closureValues, rollbackClosures, call⟩ := bind_eq_ok call
  obtain ⟨identityValues, rollbackIdentities, call⟩ := bind_eq_ok call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  obtain ⟨cleared, clearedAt, call⟩ := bind_eq_ok call
  have shape := clear_view_fields clearedAt
  have frame : after.closures = closureValues ∧ after.identities = identityValues ∧ after.modules = modules ∧
      after.native_modules = before.native_modules ∧ after.native_indices = before.native_indices := by
    dsimp only at call
    split at call
    · obtain ⟨⟨verdict, selected⟩, selectedAt, call⟩ := bind_eq_ok call
      cases verdict with
      | Err _ => simp [core.result.Result.expect] at call
      | Ok value =>
        cases value
        change Aeneas.Std.bind (Result.ok (() : Unit)) (fun _ => Result.ok selected) = Result.ok after at call
        rw [bind_ok] at call
        cases Result.ok_injective call
        have fields := (select_all_keeps_owner_state selectedAt).2.2
        refine ⟨(congrArg (fun f => f.2.2.2.1) fields).trans ?_,
          (congrArg (fun f => f.2.1) fields).trans ?_,
          (congrArg (fun f => f.2.2.2.2.1) fields).trans ?_,
          (congrArg (fun f => f.2.2.2.2.2.1) fields).trans ?_,
          (congrArg (fun f => f.2.2.2.2.2.2) fields).trans ?_⟩ <;> rw [shape]
    · cases Result.ok_injective call
      rw [shape]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨remaining, overlay, flat⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 journal rollbackMap
  rw [extent] at rollbackClosures
  rw [extent, ← identityExtent] at rollbackIdentities
  have closureAt := base_truncate_restore closures rollbackClosures
  have identityAt := base_truncate_restore identities rollbackIdentities
  refine ⟨frame.1.trans closureAt, frame.2.1.trans identityAt, frame.2.2.2.1, frame.2.2.2.2, fun key => ?_, frame.2.2.1.symm ▸ remaining⟩
  rw [frame.2.2.1]
  exact map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl)
    lawfulEq_u32 (congrArg Prod.fst overlay) (flat.trans backing) key

/-- The registry journal restores the saved lookup. The writing vector
is truncated to the mark, and an inactive mark drains the mask. -/
theorem rollback_artifact_views {before after saved : parse.views.ModuleViews}
    {terms : term.Terms} {env : env.Environment} {mark : parse.views.ViewsMark}
    {snapshots : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (call : parse.views.ModuleViews.rollback before terms env mark = Result.ok after)
    (journal : Journaled before.artifacts (snapshots ++ [mapSnap saved.artifacts]))
    (backing : before.artifacts.flat = saved.artifacts.flat) :
    (∀ key, moduleMapGet after.artifacts key = moduleMapGet saved.artifacts key) ∧
      after.partial_definitions.val = (if mark.current = none then [] else before.partial_definitions.val) ∧
      after.installed_blocks.val = before.installed_blocks.val.take mark.blocks.val ∧
      Journaled after.artifacts snapshots := by
  unfold parse.views.ModuleViews.rollback at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨restored, registry, call⟩ := bind_eq_ok call
  iterate 8 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨blocks, truncated, call⟩ := bind_eq_ok call
  obtain ⟨⟨direct, mask⟩, maskAt, call⟩ := bind_eq_ok call
  obtain ⟨cleared, clearedAt, call⟩ := bind_eq_ok call
  have maskContents : mask.val = (if mark.current = none then [] else before.partial_definitions.val) := by
    cases current : mark.current with
    | none =>
      simp only [current, core.option.Option.is_none, Option.isNone, ↓reduceIte] at maskAt ⊢
      obtain ⟨_, _, maskAt⟩ := bind_eq_ok maskAt
      obtain ⟨_, cleared, maskAt⟩ := bind_eq_ok maskAt
      cases Result.ok_injective maskAt
      unfold alloc.vec.Vec.clear at cleared
      cases Result.ok_injective cleared
      rfl
    | some _ =>
      simp only [current, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte,
        Option.some_ne_none] at maskAt ⊢
      cases Result.ok_injective maskAt
      rfl
  have blockContents : blocks.val = before.installed_blocks.val.take mark.blocks.val := by
    unfold alloc.vec.Vec.truncate at truncated
    cases Result.ok_injective truncated
    change (Slice.from _ _).val = _
    simp only [Slice.from_val]
  have frame : after.artifacts = restored ∧ after.partial_definitions = mask ∧ after.installed_blocks = blocks := by
    dsimp only at call
    split at call
    · obtain ⟨⟨verdict, selected⟩, selectedAt, call⟩ := bind_eq_ok call
      cases verdict with
      | Err _ => simp [core.result.Result.expect] at call
      | Ok value =>
        cases value
        change Aeneas.Std.bind (Result.ok (() : Unit)) (fun _ => Result.ok selected) = Result.ok after at call
        rw [bind_ok] at call
        cases Result.ok_injective call
        have fields := (select_all_keeps_view_fields selectedAt).1
        refine ⟨(congrArg (fun f => f.2.2.1) fields).trans ?_,
          (congrArg Prod.fst fields).trans ?_, (congrArg (fun f => f.2.2.2) fields).trans ?_⟩ <;>
            rw [clear_view_fields clearedAt]
    · cases Result.ok_injective call
      rw [clear_view_fields clearedAt]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨remaining, overlay, flat⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 journal registry
  refine ⟨fun key => ?_, by rw [frame.2.1, maskContents], by rw [frame.2.2, blockContents], frame.1.symm ▸ remaining⟩
  rw [frame.1]
  exact map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl)
    lawfulEq_u32 (congrArg Prod.fst overlay) (flat.trans backing) key

theorem artifact_commit_success {before after : parse.Input}
    {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after)) :
    parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Ok (), after) := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at call
  obtain ⟨⟨status, next⟩, committed, call⟩ := bind_eq_ok call
  cases status with
  | Ok _ =>
    cases Result.ok_injective call
    exact committed
  | Err _ =>
    obtain ⟨⟨rolled, _⟩, _, call⟩ := bind_eq_ok call
    cases rolled <;> cases Result.ok_injective call

theorem flush_rows_views
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {before after : parse.Input} (call : parse.Input.flush before = Result.ok (.Ok (), after)) :
    DeclsKept before.env after.env ∧ after.views = before.views ∧
    after.jobs.val = [] ∧ after.pending.val = [] ∧ after.pending_batch = none := by
  obtain ⟨_, _, _, submitted, submit, finish⟩ := flush_success_binds call
  obtain ⟨_, _, submittedViews, _⟩ := submit_ok mapErrOk submit
  have finishedViews : after.views = submitted.views := by
    cases pending : submitted.pending_batch with
    | none => exact (finish_none_ok mapErrOk pending finish).2.2.2.2.2.1
    | some batch => exact (finish_ok mapErrOk pending finish).2.2.2.2.2.2.1
  obtain ⟨_, _, jobs, pending, batch, decls, _, cache, _⟩ := flush_ok mapErrOk call
  exact ⟨⟨decls, .inl cache⟩, finishedViews.trans submittedViews, jobs, pending, batch⟩

/-- Registry lookups unaffected by beginning or committing a checkpoint. -/
def OwnerRegistryFrame (before after : parse.views.ModuleViews) : Prop :=
  after.closures = before.closures ∧ after.identities = before.identities ∧
  after.native_modules = before.native_modules ∧ after.native_indices = before.native_indices ∧
  (∀ key, moduleMapGet after.modules key = moduleMapGet before.modules key) ∧
  (∀ key, storage.packed.OwnerMap.lookup_entry after.owners key =
    storage.packed.OwnerMap.lookup_entry before.owners key)

theorem OwnerRegistryFrame.trans {before middle after : parse.views.ModuleViews}
    (first : OwnerRegistryFrame before middle) (rest : OwnerRegistryFrame middle after) :
    OwnerRegistryFrame before after := by
  obtain ⟨closures₁, ids₁, names₁, indices₁, modules₁, owners₁⟩ := first
  obtain ⟨closures₂, ids₂, names₂, indices₂, modules₂, owners₂⟩ := rest
  exact ⟨closures₂.trans closures₁, ids₂.trans ids₁, names₂.trans names₁, indices₂.trans indices₁,
    fun key => (modules₂ key).trans (modules₁ key), fun key => (owners₂ key).trans (owners₁ key)⟩

/-- Empty inputs start with no saved environment or module tables. -/
theorem input_new_journals {input : parse.Input} {threads : NonZeroUsize}
    (call : parse.Input.new threads = Result.ok input) :
    EnvJournaled input.env List.nil ∧ OwnerJournaled input.views.owners List.nil ∧
      Journaled input.views.modules List.nil ∧ Journaled input.views.artifacts List.nil ∧
      input.transaction = none := by
  unfold parse.Input.new at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨environment, created, call⟩ := bind_eq_ok call
  iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨views, viewAt, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at viewAt
  obtain ⟨modules, moduleAt, viewAt⟩ := bind_eq_ok viewAt
  iterate 4 obtain ⟨_, _, viewAt⟩ := bind_eq_ok viewAt
  obtain ⟨owners, ownerAt, viewAt⟩ := bind_eq_ok viewAt
  iterate 2 obtain ⟨_, _, viewAt⟩ := bind_eq_ok viewAt
  obtain ⟨artifacts, artifactAt, viewAt⟩ := bind_eq_ok viewAt
  iterate 11 obtain ⟨_, _, viewAt⟩ := bind_eq_ok viewAt
  cases Result.ok_injective viewAt
  exact ⟨env_new_journaled created,
    by simp only [OwnerJournaled, (Layered.Session.owner_default_idle ownerAt).2.2.2],
    (journaled_none (map_default_undo moduleAt)).mpr rfl,
    (journaled_none (map_default_undo artifactAt)).mpr rfl, rfl⟩

theorem input_new_root_journals {input : parse.Input} {threads : NonZeroUsize}
    (call : parse.Input.new_root threads = Result.ok input) :
    EnvJournaled input.env List.nil ∧ OwnerJournaled input.views.owners List.nil ∧
      Journaled input.views.modules List.nil ∧ Journaled input.views.artifacts List.nil ∧
      input.transaction = none := by
  unfold parse.Input.new_root at call
  obtain ⟨_, made, call⟩ := bind_eq_ok call
  unfold parse.Input.into_root at call
  cases Result.ok_injective call
  have journals := input_new_journals made
  exact journals

/-- The view journal opens over the actual settled receiver. Its new
undo entries preserve the live owner and registry reads. -/
theorem checkpoint_views_begin_frame {before after : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (call : before.begin = Result.ok (mark, after)) :
    OwnerRegistryFrame before after ∧ after.next_row = before.next_row ∧
      mark.next_row = before.next_row ∧ before.owners.begin = Result.ok after.owners ∧
      after.current = before.current ∧ after.installed_blocks = before.installed_blocks ∧
      after.partial_definitions = before.partial_definitions ∧
      (∀ key, moduleMapGet after.artifacts key = moduleMapGet before.artifacts key) := by
  unfold parse.views.ModuleViews.begin at call
  obtain ⟨_, modules, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, artifacts, call⟩ := bind_eq_ok call
  obtain ⟨_, owners, call⟩ := bind_eq_ok call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨markAt, viewsAt⟩ := Prod.mk.inj (Result.ok_injective call)
  rw [← markAt, ← viewsAt]
  exact ⟨⟨rfl, rfl, rfl, rfl, word_map_get_undo (map_begin_undo modules), owner_begin_lookup owners⟩,
    rfl, rfl, owners, rfl, rfl, rfl, word_map_get_undo (map_begin_undo artifacts)⟩

/-- Opening a checkpoint retains all owner lookups and saves the next native row. -/
theorem checkpoint_owner_registry {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    OwnerRegistryFrame before.views after.views ∧ after.views.next_row = before.views.next_row ∧
      cp.views.next_row = before.views.next_row ∧ before.views.owners.begin = Result.ok after.views.owners ∧
      after.views.current = before.views.current ∧ after.views.installed_blocks = before.views.installed_blocks := by
  obtain ⟨_, flush, _, _, _, began, _⟩ := input_checkpoint_frame call
  rw [(flush_rows_views mapErrOk flush).2.1] at began
  obtain ⟨ownerFrame, row, savedRow, owners, active, blocks, _, _⟩ := checkpoint_views_begin_frame began
  exact ⟨ownerFrame, row, savedRow, owners, active, blocks⟩

theorem checkpoint_views_mark_extents {before after : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (call : before.begin = Result.ok (mark, after)) :
    mark.closures = before.closures.len ∧ mark.current = before.current ∧
      mark.next_row = before.next_row ∧ mark.blocks.val = before.installed_blocks.val.length := by
  unfold parse.views.ModuleViews.begin at call
  simp only [storage.Base.impl.len, bind_ok] at call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  rw [← (Prod.mk.inj (Result.ok_injective call)).1]
  exact ⟨rfl, rfl, rfl, alloc.vec.Vec.len_val _⟩

/-- The returned view mark records the extent and active ordinal of the
actual view after flush. Flush keeps those fields. -/
theorem checkpoint_view_extents {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    cp.views.closures = before.views.closures.len ∧ cp.views.current = before.views.current ∧
      cp.views.next_row = before.views.next_row ∧
      cp.views.blocks.val = before.views.installed_blocks.val.length := by
  obtain ⟨_, flush, _, _, _, began, _⟩ := input_checkpoint_frame call
  rw [(flush_rows_views mapErrOk flush).2.1] at began
  exact checkpoint_views_mark_extents began

theorem checkpoint_views_directory_journals {before after : parse.views.ModuleViews}
    {mark : parse.views.ViewsMark} {modules : List (MapSnap U32 U32)}
    {artifacts : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (call : before.begin = Result.ok (mark, after))
    (moduleJournal : Journaled before.modules modules)
    (artifactJournal : Journaled before.artifacts artifacts) :
    Journaled after.modules (modules ++ [mapSnap after.modules]) ∧
      Journaled after.artifacts (artifacts ++ [mapSnap after.artifacts]) ∧
      after.modules.flat = before.modules.flat ∧ after.artifacts.flat = before.artifacts.flat := by
  unfold parse.views.ModuleViews.begin at call
  obtain ⟨_, modulesAt, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, artifactsAt, call⟩ := bind_eq_ok call
  iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨modules, moduleSaved, moduleBase⟩ := journaled_begin _ _ _ moduleJournal modulesAt
  obtain ⟨artifacts, artifactSaved, artifactBase⟩ := journaled_begin _ _ _ artifactJournal artifactsAt
  rw [← (Prod.mk.inj (Result.ok_injective call)).2]
  exact ⟨moduleSaved.symm ▸ modules, artifactSaved.symm ▸ artifacts, moduleBase, artifactBase⟩

/-- The module and artifact directories append their saved state at the
same mark as the owner journal. -/
theorem checkpoint_directory_journals {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {modules : List (MapSnap U32 U32)}
    {artifacts : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (moduleJournal : Journaled before.views.modules modules)
    (artifactJournal : Journaled before.views.artifacts artifacts) :
    Journaled after.views.modules (modules ++ [mapSnap after.views.modules]) ∧
      Journaled after.views.artifacts (artifacts ++ [mapSnap after.views.artifacts]) ∧
      after.views.modules.flat = before.views.modules.flat ∧ after.views.artifacts.flat = before.views.artifacts.flat := by
  obtain ⟨_, flush, _, _, _, began, _⟩ := input_checkpoint_frame call
  rw [(flush_rows_views mapErrOk flush).2.1] at began
  exact checkpoint_views_directory_journals began moduleJournal artifactJournal

theorem checkpoint_owner_journal {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {snapshots : List OwnerSnapshot}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (prior : OwnerJournaled before.views.owners snapshots) :
    OwnerJournaled after.views.owners (snapshots ++ [ownerSnapshot after.views.owners]) ∧
      after.views.owners.base = before.views.owners.base := by
  obtain ⟨_, _, _, began, _, _⟩ := checkpoint_owner_registry call mapErrOk
  obtain ⟨recorded, saved, backing⟩ := owner_journal_begin prior began
  exact ⟨saved.symm ▸ recorded, backing⟩

theorem checkpoint_rows
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {before after : parse.Input} {cp : parse.transaction.Checkpoint} {rows : U32 → Option env.Decl}
    (table : EnvRows before.env rows)
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after)) :
    EnvRows after.env rows ∧ after.views.partial_definitions = before.views.partial_definitions ∧
      after.views.closures = before.views.closures ∧
      (∀ key, moduleMapGet after.views.modules key = moduleMapGet before.views.modules key) ∧
      (∀ key, moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key) := by
  obtain ⟨_, flush, _, began, _, viewBegin, _⟩ := input_checkpoint_frame call
  obtain ⟨decls, viewsAt, _⟩ := flush_rows_views mapErrOk flush
  rw [viewsAt] at viewBegin
  obtain ⟨owners, _, _, _, _, _, mask, registry⟩ := checkpoint_views_begin_frame viewBegin
  exact ⟨begin_env_rows arc (table.kept decls) began, mask, owners.1, owners.2.2.2.2.1, registry⟩

/-- The state used when an owned rollback joins workers retains the
journaled maps even if settlement imports a rejected diagnostic. -/
theorem finish_keeps_journal_maps {before after : parse.Input}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : parse.Input.finish before = Result.ok (verdict, after)) :
    after.env.decls = before.env.decls ∧ after.env.name_map = before.env.name_map ∧
      after.env.name_intern = before.env.name_intern ∧ after.transaction = before.transaction := by
  unfold parse.Input.finish at call
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨⟨_, settled⟩, settledAt, call⟩ := bind_eq_ok call
  cases (Prod.mk.inj (Result.ok_injective call)).2
  unfold parse.Input.settle_batch at settledAt
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at settledAt
  iterate 6 obtain ⟨_, _, settledAt⟩ := bind_eq_ok settledAt
  obtain ⟨⟨joined, batch, status⟩, joinedAt, settledAt⟩ := bind_eq_ok settledAt
  have recheck {input out : parse.Input} {batch : parse.PendingBatch}
      {seen : Slice Bool} {limit : Usize} {err : Option (error_ast.Error error.Diagnostic)}
      (call : parse.Input.recheck input batch seen limit = Result.ok (err, out)) :
      out.env = input.env ∧ out.transaction = input.transaction := by
    unfold parse.Input.recheck at call
    iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, pooled⟩, pool, call⟩ := bind_eq_ok call
    have pooledAt := (pooled_store_frame pool).1
    unwind call
    all_goals
      cases (Prod.mk.inj (Result.ok_injective call)).2
      rw [pooledAt]
      exact ⟨rfl, rfl⟩
  have shape : joined.env = before.env ∧ joined.transaction = before.transaction := by
    split at joinedAt
    · split at joinedAt
      · unwind joinedAt
        all_goals cases Result.ok_injective joinedAt; exact ⟨rfl, rfl⟩
      · obtain ⟨⟨internal, _, _⟩, internalAt, joinedAt⟩ := bind_eq_ok joinedAt
        cases (Prod.mk.inj (Result.ok_injective joinedAt)).1
        unwind internalAt using [recheck]
        all_goals
          cases (Prod.mk.inj (Result.ok_injective internalAt)).1
          clear_steps
          first | exact ⟨rfl, rfl⟩ | assumption | simp_all
    · cases (Prod.mk.inj (Result.ok_injective joinedAt)).1
      exact ⟨rfl, rfl⟩
  cases batch with
  | none =>
    obtain ⟨_, _, settledAt⟩ := bind_eq_ok settledAt
    cases (Prod.mk.inj (Result.ok_injective settledAt)).2
    exact ⟨by rw [shape.1], by rw [shape.1], by rw [shape.1], shape.2⟩
  | some batch =>
    obtain ⟨released, releasedAt, settledAt⟩ := bind_eq_ok settledAt
    obtain ⟨_, _, settledAt⟩ := bind_eq_ok settledAt
    cases (Prod.mk.inj (Result.ok_injective settledAt)).2
    unfold parse.Input.release_batch at releasedAt
    simp only [core.mem.drop, bind_ok] at releasedAt
    obtain ⟨retiredEnv, retired, releasedAt⟩ := bind_eq_ok releasedAt
    cases Result.ok_injective releasedAt
    obtain ⟨decls, names, intern, _⟩ := retire_snapshot_framing retired
    exact ⟨decls.trans (congrArg env.Environment.decls shape.1),
      names.trans (congrArg env.Environment.name_map shape.1),
      intern.trans (congrArg env.Environment.name_intern shape.1), shape.2⟩

/-- Successful settlement keeps the environment journal and live transaction. -/
theorem flush_environment_keeps_journal {before flushed : parse.Input}
    {snaps : List env.Environment} (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (store : Layered.Terms.StoreOK before.t.u.levels before.t.scope)
    (levels : Leap.Refinement.Levels.LevelArenaWF before.t.u.levels) (inst : InstOK before.t)
    (names : FlushNameTablesOK before.env) (journal : EnvJournaled before.env snaps)
    (flush : parse.Input.flush before = Result.ok (.Ok (), flushed)) :
    EnvJournaled flushed.env snaps ∧ FlushNameTablesOK flushed.env ∧
      flushed.transaction = before.transaction := by
  have mapLaw r t t' (returned : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t')) : r = .Ok () ∧ t' = t := by
    have same := okSource r t t' returned
    subst r
    rw [mapErr] at returned
    exact ⟨rfl, (Prod.mk.inj (Result.ok_injective returned)).2.symm⟩
  obtain ⟨_, budget, _, sent, submit, finish⟩ := flush_success_binds flush
  obtain ⟨_, _, _, _, _, storeS, levelsS, instS, _, _, declsS, mapS, internS, _, namesS, keysS, tablesS, _⟩ :=
    submit_dep_frame mapLaw arc store levels inst names submit
  obtain ⟨_, _, _, _, _, _, _, declsF, mapF, internF, _, namesF, keysF, tablesF⟩ :=
    finish_dep_frame mapLaw storeS levelsS instS tablesS finish
  have displays := arenaVals_eq_of_cells names.1 tablesF.1 (fun k => (namesF k).trans (namesS k))
  have keys := arenaVals_eq_of_cells names.2.1 tablesF.2.1 (fun k => (keysF k).trans (keysS k))
  have flushedJournal : EnvJournaled flushed.env snaps := by
    obtain ⟨decls, declBase, nameMap, nameBase, intern, internBase, sizes⟩ := journal
    unfold EnvJournaled
    rw [declsF.trans declsS, mapF.trans mapS, internF.trans internS]
    exact ⟨decls, declBase, nameMap, nameBase, intern, internBase,
      pairwise_snoc_replace sizes displays keys⟩
  obtain ⟨_, _, _, transactionS, _⟩ := submit_ok okSource submit
  have fields := finish_success_fields mapLaw finish
  have transactionF := congrArg parse.Input.transaction fields
  exact ⟨flushedJournal, tablesF, transactionF.trans transactionS⟩

/-- At checkpoint allocation the environment journal records the actual
post-flush state. Dispatch and settlement preserve the three journaled maps
and the name cells, so the older snapshots still agree. -/
theorem checkpoint_environment_saved {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {snaps : List env.Environment} (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (store : Layered.Terms.StoreOK before.t.u.levels before.t.scope)
    (levels : Leap.Refinement.Levels.LevelArenaWF before.t.u.levels) (inst : InstOK before.t)
    (names : FlushNameTablesOK before.env) (journal : EnvJournaled before.env snaps)
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after)) :
    ∃ saved,
      EnvJournaled after.env (snaps ++ [saved]) ∧ EnvAgrees after.env saved ∧
      cp.names.val = arenaLen after.env.names ∧ term.Terms.checkpoint after.t = Result.ok cp.terms ∧
      cp.parent = before.transaction ∧ after.transaction = some cp.owner := by
  obtain ⟨flushed, flush, _, begins, terms, _, parent, owner, _⟩ := input_checkpoint_frame call
  obtain ⟨flushedJournal, tablesF, transaction⟩ :=
    flush_environment_keeps_journal arc mapErr okSource store levels inst names journal flush
  obtain ⟨opened, agrees, length, wf, _⟩ := env_begin_journaled arc flushedJournal tablesF.1 tablesF.2.1 begins
  have size : arenaLen after.env.names = arenaLen flushed.env.names := by
    rw [← arenaVals_length wf, agrees.2.2.2.2.2.2.1, arenaVals_length tablesF.1]
  exact ⟨flushed.env, opened, agrees, length.trans size.symm, terms, parent.trans transaction, owner⟩

/-- The checkpoint records the registry after the actual flush and the
writing-vector extent at which rollback must resume. -/
theorem checkpoint_artifact_views {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {snapshots : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (journal : Journaled before.views.artifacts snapshots) :
    Journaled after.views.artifacts (snapshots ++ [mapSnap before.views.artifacts]) ∧
      after.views.artifacts.flat = before.views.artifacts.flat ∧ cp.views.current = before.views.current ∧
      cp.views.blocks.val = before.views.installed_blocks.val.length := by
  obtain ⟨flushed, flush, _, _, _, beginViews, _⟩ := input_checkpoint_frame call
  obtain ⟨_, viewAt, _⟩ := flush_rows_views mapErrOk flush
  unfold parse.views.ModuleViews.begin at beginViews
  iterate 2 obtain ⟨_, _, beginViews⟩ := bind_eq_ok beginViews
  obtain ⟨registry, began, beginViews⟩ := bind_eq_ok beginViews
  iterate 5 obtain ⟨_, _, beginViews⟩ := bind_eq_ok beginViews
  obtain ⟨markAt, viewsAt⟩ := Prod.mk.inj (Result.ok_injective beginViews)
  have journalAt := journaled_begin _ _ _ (viewAt.symm ▸ journal) began
  rw [← viewsAt, ← markAt]
  refine ⟨?_, ?_, congrArg parse.views.ModuleViews.current viewAt, ?_⟩
  · rw [← viewAt]
    exact journalAt.1
  · exact journalAt.2.2.trans (congrArg (fun views : parse.views.ModuleViews => views.artifacts.flat) viewAt)
  · rw [← viewAt]
    rfl

theorem native_name_get (input : parse.Input) (i : U32) :
    parse.views.Input.native_module_name input i =
      Aeneas.Std.bind (moduleMapGet input.views.native_modules i)
        (fun found => .ok (found.map alloc.sync.Arc.as_ref)) := by
  unfold parse.views.Input.native_module_name
  apply congrArg (Aeneas.Std.bind (moduleMapGet input.views.native_modules i))
  funext found
  cases found <;>
    simp [core.option.Option.map, alloc.sync.Arc.as_ref,
      alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once]

/-- The opened receiver preserves the predecessor registry's lookups and
registers its closure from the direct parents at the actual entry bind. -/
theorem ReaderBinds.opened_rows_registry {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) :
    (∀ key, moduleMapGet call.opened.views.artifacts key = moduleMapGet before.views.artifacts key) ∧
      (∃ (marked registered : parse.views.ModuleViews) (owner : U32),
        Nonempty (ModuleRegistration marked registered arg.index arg.name call.imports.direct.deref owner) ∧
        marked.closures = before.views.closures ∧
        (∀ key, moduleMapGet marked.modules key = moduleMapGet before.views.modules key) ∧
        call.opened.views.modules = registered.modules ∧ call.opened.views.closures = registered.closures ∧
        call.opened.views.current = some owner ∧ call.opened.views.identities = registered.identities ∧
        call.opened.views.next_row = before.views.next_row ∧ OwnerRegistryFrame before.views marked ∧
        call.opened.views.native_modules = before.views.native_modules ∧
        call.opened.views.native_indices = before.views.native_indices ∧
        ∀ key, storage.packed.OwnerMap.lookup_entry call.opened.views.owners key =
          storage.packed.OwnerMap.lookup_entry before.views.owners key) ∧
      ∃ effective, EnvRows call.opened.env effective ∧
        PartialMaskFrame prior effective call.opened.views.partial_definitions.val ∧
        call.opened.views.current.isSome = true := by
  obtain ⟨opened⟩ := open_module_binds call.openModule
  obtain ⟨publicationRows, publicationMask, publicationClosure, publicationModules, publicationRegistry⟩ :=
    checkpoint_rows arc mapErrOk table opened.publication
  obtain ⟨moduleRows, moduleMask, moduleClosure, moduleModules, moduleRegistry⟩ :=
    checkpoint_rows arc mapErrOk publicationRows opened.moduleMark
  have empty : opened.marked.views.partial_definitions.val = [] := by
    rw [moduleMask, publicationMask, unmasked]
  obtain ⟨effective, rows, mask, active, registry, _, registered, owner, registration, modules, closures,
    current, identities, nextRow, owners, nativeNames, nativeKeys, _, _⟩ :=
    enter_module_mask_frame arc moduleRows empty opened.enter
  obtain ⟨beginPub, pubRow, _⟩ := checkpoint_owner_registry opened.publication mapErrOk
  obtain ⟨beginModule, moduleRow, _⟩ := checkpoint_owner_registry opened.moduleMark mapErrOk
  have frame := beginPub.trans beginModule
  have ⟨_, _, markedNames, markedKeys, _, markedOwners⟩ := frame
  refine ⟨?_, ⟨opened.marked.views, registered, owner, registration, moduleClosure.trans publicationClosure,
    fun key => (moduleModules key).trans (publicationModules key), modules, closures, current, identities,
    nextRow.trans (moduleRow.trans pubRow), frame, nativeNames.trans markedNames, nativeKeys.trans markedKeys,
    fun key => (congrArg (fun m => storage.packed.OwnerMap.lookup_entry m key) owners).trans (markedOwners key)⟩,
    effective, rows, mask, active⟩
  intro key
  rw [registry, moduleRegistry, publicationRegistry]

private theorem parent_dependency {views : parse.views.ModuleViews}
    {keys parents : List U32} {owner : U32}
    (ordered : List.Forall₂ (fun key parent => moduleMapGet views.modules key = Result.ok (some parent))
      keys parents) :
    (∃ parent ∈ parents, parse.views.ModuleViews.includes views parent owner = Result.ok true) ↔
      ∃ key ∈ keys, ∃ parent,
        moduleMapGet views.modules key = Result.ok (some parent) ∧
        parse.views.ModuleViews.includes views parent owner = Result.ok true := by
  induction ordered with
  | nil => simp
  | @cons key parent keys parents indexed _ ih =>
    constructor
    · rintro ⟨p, selected, included⟩
      rcases List.mem_cons.mp selected with rfl | inRest
      · exact ⟨key, List.mem_cons_self, _, indexed, included⟩
      · obtain ⟨other, inKeys, selected, lookup, included⟩ := ih.mp ⟨p, inRest, included⟩
        exact ⟨other, List.mem_cons_of_mem _ inKeys, selected, lookup, included⟩
    · rintro ⟨k, member, p, selected, included⟩
      rcases List.mem_cons.mp member with rfl | inRest
      · have same := Option.some.inj (Result.ok_injective (indexed.symm.trans selected))
        exact ⟨parent, List.mem_cons_self, same.symm ▸ included⟩
      · obtain ⟨other, member, included⟩ := ih.mpr ⟨k, inRest, p, selected, included⟩
        exact ⟨other, List.mem_cons_of_mem _ member, included⟩

/-- A module in the closure of the predecessor's recorded direct imports. -/
def InDirectClosure (views : parse.views.ModuleViews) (direct : List U32) (dependency : U32) : Prop :=
  ∃ owner, moduleMapGet views.modules dependency = Result.ok (some owner) ∧
    ∃ key ∈ direct, ∃ parent, moduleMapGet views.modules key = Result.ok (some parent) ∧
      parse.views.ModuleViews.includes views parent owner = Result.ok true

/-- All eligible dependency rows are found through the predecessor registry
and ordered direct imports, including dependencies absent from sparse slots. -/
theorem ReaderBinds.dependency_registry {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) (order : ClosureOrder before.views) :
    (∀ key, moduleMapGet call.opened.views.artifacts key = moduleMapGet before.views.artifacts key) ∧
      ∀ dependency, parse.views.Input.artifact_imports call.opened arg.index dependency = Result.ok true ↔
        dependency ≠ arg.index ∧ InDirectClosure before.views call.imports.direct.val dependency := by
  obtain ⟨registry, ⟨marked, _, _, ⟨reg⟩, closedOver, moduleLookup, modules, closures, _⟩, _⟩ :=
    call.opened_rows_registry arc mapErrOk table unmasked
  refine ⟨registry, fun dependency => (reg.imports_iff (order.of_closures_eq closedOver) modules closures).trans ?_⟩
  have parents : List.Forall₂ (fun key parent => moduleMapGet before.views.modules key = Result.ok (some parent))
      call.imports.direct.val reg.parents.val := by
    rw [reg.orderedParents]
    have transfer {keys : List U32} {entries : List (U32 × alloc.vec.Vec U64)}
        (ordered : List.Forall₂ (fun key entry =>
          moduleMapGet marked.modules key = Result.ok (some entry.1) ∧
          storage.Base.Insts.CoreOpsIndexIndexUsizeT.index marked.closures
            (UScalar.cast .Usize entry.1) = Result.ok entry.2) keys entries) :
        List.Forall₂ (fun key parent => moduleMapGet before.views.modules key = Result.ok (some parent))
          keys (entries.map Prod.fst) := by
      induction ordered with
      | nil => exact .nil
      | cons selected _ ih =>
        exact .cons (by rw [← moduleLookup]; exact selected.1) ih
    apply transfer
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using reg.orderedImports
  unfold InDirectClosure
  refine and_congr_right (fun _ => exists_congr fun owner => and_congr ?_ ?_)
  · rw [moduleLookup]
  · have includeEarlier (parent : U32) :
        parse.views.ModuleViews.includes marked parent owner =
          parse.views.ModuleViews.includes before.views parent owner := by
      unfold parse.views.ModuleViews.includes
      rw [closedOver]
    simpa only [includeEarlier] using parent_dependency (owner := owner) parents

private theorem enter_module_inactive {before after : parse.Input}
    {module : U32} {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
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
      | some owner => simp [current, core.option.Option.is_some] at inactive

theorem _root_.Layered.Check.OpenBinds.module_mark_inactive {before after : parse.Input} {arg : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports} {pair : parse.artifact.ModuleCheckpoint}
    (opened : OpenBinds before after arg imports pair) :
    pair.module.views.current = none := by
  obtain ⟨flushed, _, _, _, _, viewsBegin, _⟩ := input_checkpoint_frame opened.moduleMark
  obtain ⟨mark, marked⟩ := views_begin_current viewsBegin
  exact mark.trans (marked.symm.trans (enter_module_inactive opened.enter))

private theorem restore_input_frame {before after : parse.Input}
    (call : parse.views.Input.restore_partial_definitions before = Result.ok after) :
    ((after = before ∧ before.views.partial_definitions.val = []) ∨
      parse.views.ModuleViews.restore_partial_definitions before.views before.env = Result.ok (after.views, after.env)) ∧
    after.views.current = before.views.current ∧ after.jobs = before.jobs ∧
    after.pending = before.pending ∧ after.pending_batch = before.pending_batch ∧ after.t = before.t := by
  unfold parse.views.Input.restore_partial_definitions parse.views.Input.has_partial_axioms at call
  simp only [alloc.vec.Vec.is_empty, bind_ok] at call
  cases contents : before.views.partial_definitions.val with
  | nil =>
    simp only [contents, List.isEmpty_nil, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte] at call
    cases Result.ok_injective call
    exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  | cons row rest =>
    simp only [contents, List.isEmpty_cons, Bool.false_eq_true, not_false_eq_true,
      decide_true, ↓reduceIte] at call
    obtain ⟨⟨views, environment⟩, restored, call⟩ := bind_eq_ok call
    unfold parse.transaction.Input.clear_checking_stores_for_mask at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨.inr restored, ?_, rfl, rfl, rfl, rfl⟩
    unfold parse.views.ModuleViews.restore_partial_definitions at restored
    iterate 2 obtain ⟨_, _, restored⟩ := bind_eq_ok restored
    cases Result.ok_injective restored
    rfl

/-- Closing either artifact checkpoint keeps the terms returned by its flush. -/
theorem artifact_commit_terms {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after)) :
    ∃ flushed, parse.Input.flush before = Result.ok (.Ok (), flushed) ∧ after.t = flushed.t := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, _, _, terms, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  refine ⟨flushed, flush, terms.trans ?_⟩
  cases closes
  · rw [remains rfl]
  · exact (restore_input_frame (restore rfl)).2.2.2.2.2

private theorem restore_partial_name_fields :
    ∀ saved before after,
      parse.views.ModuleViews.restore_partial_definitions_loop saved before = Result.ok after →
      envNameFields after = envNameFields before := by
  partial_induct parse.views.ModuleViews.restore_partial_definitions_loop
  intro loop ih saved before after call
  obtain ⟨⟨selected, rest⟩, _, call⟩ := bind_eq_ok call
  cases selected with
  | none => cases Result.ok_injective call; rfl
  | some row =>
    obtain ⟨next, replaced, call⟩ := bind_eq_ok call
    have later := ih rest next after call
    unfold env.Environment.replace_view_declaration at replaced
    iterate 6 obtain ⟨_, _, replaced⟩ := bind_eq_ok replaced
    cases Result.ok_injective replaced
    exact later

private theorem restore_partial_environment_journal (arc : ArcGetMutLaw)
    (snaps : List env.Environment) : ∀ saved before after,
    parse.views.ModuleViews.restore_partial_definitions_loop saved before = Result.ok after →
      EnvJournaled before snaps → EnvJournaled after snaps := by
  partial_induct parse.views.ModuleViews.restore_partial_definitions_loop
  intro loop ih saved before after call journal
  obtain ⟨⟨selected, rest⟩, _, call⟩ := bind_eq_ok call
  cases selected with
  | none => cases Result.ok_injective call; exact journal
  | some _ =>
    obtain ⟨next, replaced, returned⟩ := bind_eq_ok call
    exact ih rest next after returned (replace_view_declaration_journaled arc journal replaced)

private theorem restore_input_environment_journal (arc : ArcGetMutLaw)
    {before after : parse.Input} {snaps : List env.Environment}
    (call : parse.views.Input.restore_partial_definitions before = Result.ok after)
    (journal : EnvJournaled before.env snaps) : EnvJournaled after.env snaps := by
  rcases (restore_input_frame call).1 with ⟨rfl, _⟩ | restored
  · exact journal
  · unfold parse.views.ModuleViews.restore_partial_definitions at restored
    obtain ⟨⟨saved, _⟩, _, restored⟩ := bind_eq_ok restored
    obtain ⟨environment, replaced, returned⟩ := bind_eq_ok restored
    have envAt := congrArg Prod.snd (Result.ok_injective returned)
    change environment = after.env at envAt
    exact envAt ▸ restore_partial_environment_journal arc snaps saved before.env environment replaced journal

private theorem restore_input_names {before after : parse.Input}
    (call : parse.views.Input.restore_partial_definitions before = Result.ok after)
    (names : Layered.Session.NameKeysOK before.env) : Layered.Session.NameKeysOK after.env := by
  rcases (restore_input_frame call).1 with ⟨rfl, _⟩ | restored
  · exact names
  · unfold parse.views.ModuleViews.restore_partial_definitions at restored
    obtain ⟨⟨saved, _⟩, _, restored⟩ := bind_eq_ok restored
    obtain ⟨env, rows, restored⟩ := bind_eq_ok restored
    have envAt := congrArg Prod.snd (Result.ok_injective restored)
    change env = after.env at envAt
    rw [← envAt]
    have kept := restore_partial_name_fields saved before.env env rows
    exact names.congr_names (congrArg Prod.fst kept) (congrArg (fun f => f.2.1) kept)
      (congrArg (fun f => f.2.2.1) kept) (congrArg (fun f => f.2.2.2) kept)

/-- The close's restore and commit preserve the structural name keys from
the actual flush, including when a partial-definition mask is drained. -/
theorem artifact_commit_name_keys {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (arc : ArcGetMutLaw)
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after))
    (names : ∀ settled, parse.Input.flush before = Result.ok (.Ok (), settled) →
      Layered.Session.NameKeysOK settled.env) : Layered.Session.NameKeysOK after.env := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, committed, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  have flushedNames := names flushed flush
  have restoredNames : Layered.Session.NameKeysOK restored.env := by
    cases closes
    · rw [remains rfl]; exact flushedNames
    · exact restore_input_names (restore rfl) flushedNames
  obtain ⟨agrees, displays, keys, _⟩ := commit_env_agrees arc committed
  exact restoredNames.agree agrees (displays.symm ▸ restoredNames.tables.1)
    (keys.symm ▸ restoredNames.tables.2.1)

/-- Closing either artifact checkpoint preserves both `t` and `env.name_keys` from its flush. -/
theorem artifact_commit_cells_eq {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (arc : ArcGetMutLaw)
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after)) :
    ∃ flushed, parse.Input.flush before = Result.ok (.Ok (), flushed) ∧
      after.t = flushed.t ∧ after.env.name_keys = flushed.env.name_keys := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, committed, _, terms, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  have restoredTerms : restored.t = flushed.t := by
    cases closes
    · rw [remains rfl]
    · exact (restore_input_frame (restore rfl)).2.2.2.2.2
  have restoredKeys : restored.env.name_keys = flushed.env.name_keys := by
    cases closes
    · rw [remains rfl]
    · rcases (restore_input_frame (restore rfl)).1 with ⟨rfl, _⟩ | restoredCall
      · rfl
      · unfold parse.views.ModuleViews.restore_partial_definitions at restoredCall
        obtain ⟨⟨saved, _⟩, _, restoredCall⟩ := bind_eq_ok restoredCall
        obtain ⟨env, rows, restoredCall⟩ := bind_eq_ok restoredCall
        have envAt := congrArg Prod.snd (Result.ok_injective restoredCall)
        change env = restored.env at envAt
        rw [← envAt]
        exact congrArg (fun f => f.2.2.1) (restore_partial_name_fields saved flushed.env env rows)
  obtain ⟨_, _, keys, _⟩ := commit_env_agrees arc committed
  exact ⟨flushed, flush, terms.trans restoredTerms, keys.trans restoredKeys⟩

private theorem restore_artifacts {before after : parse.Input}
    (call : parse.views.Input.restore_partial_definitions before = Result.ok after) :
    after.views.artifacts = before.views.artifacts := by
  rcases (restore_input_frame call).1 with ⟨rfl, _⟩ | restoredAt
  · rfl
  · unfold parse.views.ModuleViews.restore_partial_definitions at restoredAt
    iterate 2 obtain ⟨_, _, restoredAt⟩ := bind_eq_ok restoredAt
    exact (congrArg (fun pair : parse.views.ModuleViews × env.Environment => pair.1.artifacts)
      (Result.ok_injective restoredAt)).symm

private theorem restore_owner_registry {before after : parse.Input}
    (call : parse.views.Input.restore_partial_definitions before = Result.ok after) :
    OwnerRegistryFrame before.views after.views ∧ after.views.owners = before.views.owners := by
  rcases (restore_input_frame call).1 with ⟨rfl, _⟩ | restoredAt
  · exact ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  · unfold parse.views.ModuleViews.restore_partial_definitions at restoredAt
    obtain ⟨⟨_, drained⟩, _, restoredAt⟩ := bind_eq_ok restoredAt
    obtain ⟨_, _, restoredAt⟩ := bind_eq_ok restoredAt
    have viewsAt : { before.views with partial_definitions := drained } = after.views :=
      congrArg Prod.fst (Result.ok_injective restoredAt)
    rw [← viewsAt]
    exact ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩

private theorem clear_view_owner_registry {before after : parse.views.ModuleViews}
    (call : before.clear_view = Result.ok after) : OwnerRegistryFrame before after := by
  unfold parse.views.ModuleViews.clear_view at call
  unwind call
  all_goals cases Result.ok_injective call; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private theorem views_commit_next_row {before after : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (call : before.commit mark = Result.ok after) :
    after.next_row = if mark.current.isNone && before.current.isSome then 0#u32 else before.next_row := by
  unfold parse.views.ModuleViews.commit at call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  dsimp only at call
  cases saved : mark.current <;> cases active : before.current
  all_goals simp only [saved, active, core.option.Option.is_none, core.option.Option.is_some,
    Option.isNone, Option.isSome, Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte] at call ⊢
  case none.some =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    exact (clear_view_preserves_numbering call).2
  all_goals cases Result.ok_injective call; rfl

theorem artifact_commit_next_row {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    after.views.next_row =
      if cp.views.current.isNone && before.views.current.isSome then 0#u32 else before.views.next_row := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, _, committed, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  have flushedAt := (flush_rows_views mapErrOk flush).2.1
  have currentAt : restored.views.current = flushed.views.current := by
    cases closes
    · rw [remains rfl]
    · exact (restore_input_frame (restore rfl)).2.1
  have countAt : restored.views.next_row = flushed.views.next_row := by
    cases closes
    · rw [remains rfl]
    · rcases (restore_input_frame (restore rfl)).1 with ⟨rfl, _⟩ | restoredAt
      · rfl
      · unfold parse.views.ModuleViews.restore_partial_definitions at restoredAt
        iterate 2 obtain ⟨_, _, restoredAt⟩ := bind_eq_ok restoredAt
        exact (congrArg (fun pair : parse.views.ModuleViews × env.Environment => pair.1.next_row)
          (Result.ok_injective restoredAt)).symm
  rw [views_commit_next_row committed, currentAt, countAt, flushedAt]

private theorem views_commit_owner_registry {before after : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (call : before.commit mark = Result.ok after) :
    OwnerRegistryFrame before after ∧ before.owners.commit = Result.ok after.owners ∧
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        before.artifacts = Result.ok after.artifacts ∧
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        before.modules = Result.ok after.modules := by
  unfold parse.views.ModuleViews.commit at call
  obtain ⟨modules, withModules, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨registry, withRegistry, call⟩ := bind_eq_ok call
  obtain ⟨owners, withOwners, call⟩ := bind_eq_ok call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  have frame : OwnerRegistryFrame before { before with modules := modules, owners := owners } :=
    ⟨rfl, rfl, rfl, rfl, word_map_commit_get withModules, owner_commit_lookup withOwners⟩
  dsimp only at call
  split at call
  · split at call
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      have kept := clear_view_owner_registry call
      have ownersAt : after.owners = owners := (clear_view_preserves_numbering call).1
      have registryAt : after.artifacts = registry := (clear_view_frame call).1
      have modulesAt := congrArg parse.views.ModuleViews.modules (clear_view_fields call)
      exact ⟨⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2.1,
        fun key => (kept.2.2.2.2.1 key).trans (frame.2.2.2.2.1 key),
        fun key => (kept.2.2.2.2.2 key).trans (frame.2.2.2.2.2 key)⟩,
        ownersAt.symm ▸ withOwners, registryAt.symm ▸ withRegistry, modulesAt.symm ▸ withModules⟩
    · cases Result.ok_injective call
      exact ⟨frame, withOwners, withRegistry, withModules⟩
  · cases Result.ok_injective call
    exact ⟨frame, withOwners, withRegistry, withModules⟩

private theorem checkpoint_commit_registry {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) :
    OwnerRegistryFrame before.views after.views ∧ before.views.owners.commit = Result.ok after.views.owners ∧
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        before.views.artifacts = Result.ok after.views.artifacts ∧
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        before.views.modules = Result.ok after.views.modules := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, _, committed, _⟩ := input_commit_frame call
  have keep := (flush_rows_views mapErrOk flush).2.1
  have ownerFrame : OwnerRegistryFrame flushed.views restored.views ∧ restored.views.owners = flushed.views.owners := by
    cases closes with
    | true => exact restore_owner_registry (restore rfl)
    | false => rw [remains rfl]; exact ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  have artifactsAt : restored.views.artifacts = flushed.views.artifacts := by
    cases closes
    · rw [remains rfl]
    · exact restore_artifacts (restore rfl)
  have modulesAt : restored.views.modules = flushed.views.modules := by
    cases closes
    · rw [remains rfl]
    · rcases (restore_input_frame (restore rfl)).1 with ⟨rfl, _⟩ | restoredAt
      · rfl
      · unfold parse.views.ModuleViews.restore_partial_definitions at restoredAt
        iterate 2 obtain ⟨_, _, restoredAt⟩ := bind_eq_ok restoredAt
        exact (congrArg (fun pair : parse.views.ModuleViews × env.Environment => pair.1.modules)
          (Result.ok_injective restoredAt)).symm
  obtain ⟨preserved, owners, registry, modules⟩ := views_commit_owner_registry committed
  rw [← keep]
  exact ⟨ownerFrame.1.trans preserved, ownerFrame.2 ▸ owners, artifactsAt ▸ registry, modulesAt ▸ modules⟩

/-- A refused commit either keeps the entry or returns the actual failed
flush state. Neither path commits a journal. -/
theorem checkpoint_commit_refusal {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {error : error_ast.Error error.Diagnostic}
    (call : parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Err error, after)) :
    after = before ∨ parse.Input.flush before = Result.ok (.Err error, after) := by
  unfold parse.transaction.Input.commit_checkpoint at call
  obtain ⟨owner, _, call⟩ := bind_eq_ok call
  cases owner with
  | Err _ => exact .inl (Prod.mk.inj (Result.ok_injective call)).2.symm
  | Ok _ =>
    obtain ⟨closing, _, call⟩ := bind_eq_ok call
    obtain ⟨path, selected, call⟩ := bind_eq_ok call
    cases path with
    | inr rejected =>
      have unchanged : rejected.2 = before := by
        split at selected
        · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
          split at selected
          · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
            cases Sum.inr.inj (Result.ok_injective selected)
            rfl
          · cases Result.ok_injective selected
        · cases Result.ok_injective selected
      rw [← unchanged]
      exact .inl (congrArg Prod.snd (Result.ok_injective call)).symm
    | inl _ =>
      obtain ⟨⟨verdict, _⟩, flush, call⟩ := bind_eq_ok call
      cases verdict with
      | Err _ => cases Result.ok_injective call; exact .inr flush
      | Ok _ =>
        unwind call
        all_goals cases (Prod.mk.inj (Result.ok_injective call)).1

/-- The active import root cannot be closed by an accepted commit. -/
theorem checkpoint_commit_keeps_root_view {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (root : parse.Input.in_root_view before = Result.ok true)
    (call : parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Ok (), after)) :
    cp.views.current.isSome ∨ before.views.current = none := by
  cases mark : cp.views.current with
  | some _ => exact .inl (by simp [mark])
  | none =>
    right
    cases active : before.views.current with
    | none => rfl
    | some _ =>
      exfalso
      unfold parse.transaction.Input.commit_checkpoint at call
      obtain ⟨owner, _, call⟩ := bind_eq_ok call
      cases owner with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
      | Ok _ =>
        simp only [mark, core.option.Option.is_none, Option.isNone, ↓reduceIte,
          parse.views.Input.in_module, core.option.Option.is_some, active, Option.isSome, bind_ok,
          root] at call
        obtain ⟨selected, select, call⟩ := bind_eq_ok call
        obtain ⟨_, _, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        cases (Prod.mk.inj (Result.ok_injective call)).1

/-- An accepted commit that leaves the view open performs a successful
flush and commits the two tables without changing their reads. -/
private theorem checkpoint_commit_stays_open {before : parse.Input}
    {cp : parse.transaction.Checkpoint} {closes : Bool}
    (closeAt : closes = true ↔ core.option.Option.is_none cp.views.current = true ∧
      before.views.current.isSome = true)
    (keepView : cp.views.current.isSome ∨ before.views.current = none) : closes = false :=
  Bool.eq_false_iff.mpr (fun yes => by
    obtain ⟨marked, active⟩ := closeAt.mp yes
    rcases keepView with old | idle
    · cases current : cp.views.current <;> simp [current, core.option.Option.is_none] at marked old
    · rw [idle] at active
      cases active)

theorem checkpoint_commit_retains_view {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (arc : ArcGetMutLaw)
    (call : parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (keepView : cp.views.current.isSome ∨ before.views.current = none) :
    ∃ flushed,
      parse.Input.flush before = Result.ok (.Ok (), flushed) ∧ after.t = flushed.t ∧
      EnvAgrees after.env flushed.env ∧ after.env.names = flushed.env.names ∧
      after.env.name_keys = flushed.env.name_keys ∧ after.env.checking_cache = flushed.env.checking_cache ∧
      OwnerRegistryFrame before.views after.views ∧
      (∀ key, moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key) ∧
      moduleViewFields after.views = (before.views.partial_definitions, before.views.current,
        after.views.artifacts, before.views.installed_blocks) ∧ after.views.next_row = before.views.next_row := by
  obtain ⟨flushed, restored, closes, flush, closeAt, _, remains, envCommit, viewCommit, terms, _⟩ :=
    input_commit_frame call
  have views := (flush_rows_views mapErrOk flush).2.1
  have noClose := checkpoint_commit_stays_open closeAt keepView
  cases remains noClose
  obtain ⟨agree, displays, keys, cache⟩ := commit_env_agrees arc envCommit
  obtain ⟨owners, _, registry, _⟩ := checkpoint_commit_registry call mapErrOk
  have fields : moduleViewFields after.views = (before.views.partial_definitions, before.views.current,
      after.views.artifacts, before.views.installed_blocks) ∧ after.views.next_row = before.views.next_row := by
    rw [views] at viewCommit
    unfold parse.views.ModuleViews.commit at viewCommit
    iterate 6 obtain ⟨_, _, viewCommit⟩ := bind_eq_ok viewCommit
    dsimp only at viewCommit
    rcases keepView with marked | inactive
    · cases current : cp.views.current with
      | none => simp [current] at marked
      | some _ =>
        simp only [current, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at viewCommit
        rw [← Result.ok_injective viewCommit]
        exact ⟨rfl, rfl⟩
    · cases current : cp.views.current <;>
      simp only [current, inactive, core.option.Option.is_none, core.option.Option.is_some, Option.isNone,
        Option.isSome, Bool.false_eq_true, ↓reduceIte] at viewCommit <;>
      rw [← Result.ok_injective viewCommit, inactive] <;> exact ⟨rfl, rfl⟩
  exact ⟨flushed, flush, terms, agree, displays, keys, cache, owners, word_map_commit_get registry, fields⟩

/-- Settlement retains occupied declaration keys. A close can restore the
saved row at a masked key, so preservation is stated about occupancy. -/
theorem artifact_commit_keeps_live {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after))
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {rows : U32 → Option env.Decl} (table : EnvRows before.env rows)
    {key : U32} (occupied : rows key ≠ none) :
    ∃ row, env.Environment.get after.env key = Result.ok (.Ok row) := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, commit, _, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  have flushedRows := table.kept (flush_rows_views mapErrOk flush).1
  have final := (commit_env_frame arc commit).2.2
  have occupied_at {rs : U32 → Option env.Decl} (read : EnvRows restored.env rs)
      (existsRow : rs key ≠ none) : ∃ row, env.Environment.get after.env key = Result.ok (.Ok row) := by
    cases selected : rs key with
    | none => exact (existsRow selected).elim
    | some row => exact ⟨row, (env_get_rows (final rs read) key row).mpr selected⟩
  cases closes
  · rw [remains rfl] at occupied_at
    exact occupied_at flushedRows occupied
  · rcases (restore_input_frame (restore rfl)).1 with ⟨rfl, _⟩ | restoredAt
    · exact occupied_at flushedRows occupied
    · obtain ⟨restoredRows, _⟩ := restore_partial_rows arc flushedRows restoredAt
      apply occupied_at restoredRows
      unfold installedByKey
      cases flushed.views.partial_definitions.val.reverse.find? (fun row => row.name == key)
      · exact occupied
      · simp

/-- The actual flush, mask restoration and commit preserve the owner and module tables. -/
theorem artifact_commit_owner_registry {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) : OwnerRegistryFrame before.views after.views :=
  (checkpoint_commit_registry (artifact_commit_success call) mapErrOk).1

/-- Closing a checkpoint drops the saved entries from the two actual journals. -/
theorem checkpoint_commit_journals {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {owners : List OwnerSnapshot} {savedOwner : OwnerSnapshot}
    {registries : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    {savedRegistry : MapSnap U32 (alloc.sync.Arc parse.artifact.Installed)}
    (owner : OwnerJournaled before.views.owners (owners ++ [savedOwner]))
    (registry : Journaled before.views.artifacts (registries ++ [savedRegistry])) :
    OwnerJournaled after.views.owners owners ∧ Journaled after.views.artifacts registries ∧
      after.views.owners.base = before.views.owners.base ∧ after.views.artifacts.flat = before.views.artifacts.flat := by
  obtain ⟨_, committedOwners, committedRegistry, _⟩ := checkpoint_commit_registry call mapErrOk
  obtain ⟨ownerAt, _, ownerBase⟩ := owner_journal_commit owner committedOwners
  obtain ⟨registryAt, _, registryBase⟩ := journaled_commit _ _ _ registry committedRegistry
  exact ⟨ownerAt, registryAt, ownerBase, registryBase⟩

/-- An accepted checkpoint close drops each innermost snapshot. The
environment journal follows the flush and the restoration of masked rows. -/
theorem checkpoint_commit_saved_journals {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {environments : List env.Environment} {envSaved : env.Environment}
    {owners : List OwnerSnapshot} {ownerSaved : OwnerSnapshot}
    {modules : List (MapSnap U32 U32)} {moduleSaved : MapSnap U32 U32}
    {registries : List (MapSnap U32 (alloc.sync.Arc parse.artifact.Installed))}
    {registrySaved : MapSnap U32 (alloc.sync.Arc parse.artifact.Installed)}
    (arc : ArcGetMutLaw)
    (okSource : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (flushJournal : ∀ settled, parse.Input.flush before = Result.ok (.Ok (), settled) →
      EnvJournaled settled.env (environments ++ [envSaved]))
    (ownerJournal : OwnerJournaled before.views.owners (owners ++ [ownerSaved]))
    (moduleJournal : Journaled before.views.modules (modules ++ [moduleSaved]))
    (registryJournal : Journaled before.views.artifacts (registries ++ [registrySaved]))
    (call : parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Ok (), after)) :
    EnvJournaled after.env environments ∧ OwnerJournaled after.views.owners owners ∧
      Journaled after.views.modules modules ∧ Journaled after.views.artifacts registries ∧
      after.transaction = cp.parent := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, envCommit, _, _, _, _, _, parent, _⟩ :=
    input_commit_frame call
  have flushedJournal := flushJournal flushed flush
  have restoredJournal : EnvJournaled restored.env (environments ++ [envSaved]) := by
    cases closes
    · rw [remains rfl]; exact flushedJournal
    · exact restore_input_environment_journal arc (restore rfl) flushedJournal
  obtain ⟨envAt, _⟩ := env_commit_journaled arc restoredJournal envCommit
  obtain ⟨_, ownerCommit, registryCommit, moduleCommit⟩ := checkpoint_commit_registry call okSource
  exact ⟨envAt, (owner_journal_commit ownerJournal ownerCommit).1,
    (journaled_commit _ _ _ moduleJournal moduleCommit).1,
    (journaled_commit _ _ _ registryJournal registryCommit).1, parent⟩

/-- A close to an inactive mark drains the temporary definition mask. At
an already inactive input, the close retains the empty mask. -/
theorem artifact_commit_mask_empty {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.views.current = none)
    (inactiveEmpty : before.views.current = none → before.views.partial_definitions.val = []) :
    after.views.partial_definitions.val = [] := by
  obtain ⟨flushed, restored, closes, flush, isClose, restore, remains, _, viewsCommit, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  rw [(commit_views_lookups viewsCommit).2.2.2.1]
  cases active : before.views.current with
  | none =>
    have noClose : closes = false := Bool.eq_false_iff.mpr (fun yes => by
      have impossible := (isClose.mp yes).2
      rw [active] at impossible
      cases impossible)
    rw [remains noClose, (flush_rows_views mapErrOk flush).2.1]
    exact inactiveEmpty active
  | some _ =>
    have closing : closes = true := isClose.mpr ⟨by rw [mark]; rfl, by rw [active]; rfl⟩
    rcases (restore_input_frame (restore closing)).1 with ⟨rfl, empty⟩ | restoredAt
    · exact empty
    · unfold parse.views.ModuleViews.restore_partial_definitions at restoredAt
      obtain ⟨⟨iter, drained⟩, drain, restoredAt⟩ := bind_eq_ok restoredAt
      obtain ⟨_, _, restoredAt⟩ := bind_eq_ok restoredAt
      have maskAt := congrArg (fun pair : parse.views.ModuleViews × env.Environment =>
        pair.1.partial_definitions.val) (Result.ok_injective restoredAt)
      rw [← maskAt]
      unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds at drain
      simp only [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound,
        core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound, bind_ok] at drain
      split at drain
      · obtain ⟨_, atDrain⟩ := Prod.mk.inj (Result.ok_injective drain)
        rw [← atDrain]
        simp [alloc.vec.Vec.len, alloc.vec.Vec.from]
        rfl
      · simp at drain

/-- The close of an active module consumes its pending writing vector. -/
theorem artifact_commit_blocks_empty {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.views.current = none) (active : before.views.current.isSome = true) :
    after.views.installed_blocks.val = [] := by
  obtain ⟨flushed, restored, closes, flush, isClose, restore, _, _, viewsCommit, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  have closing : closes = true := isClose.mpr ⟨by rw [mark]; rfl, active⟩
  have current := (restore_input_frame (restore closing)).2.1
  apply (commit_views_lookups viewsCommit).2.2.2.2.1 mark
  rw [current, (flush_rows_views mapErrOk flush).2.1]
  exact active

/-- A close performed outside a module retains the mask and writing vector. -/
theorem artifact_commit_inactive_views {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after))
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (inactive : before.views.current = none) :
    after.views.partial_definitions = before.views.partial_definitions ∧
      after.views.installed_blocks = before.views.installed_blocks := by
  obtain ⟨flushed, restored, closes, flush, isClose, _, remains, _, viewsCommit, _⟩ :=
    input_commit_frame (artifact_commit_success call)
  have noClose : closes = false := Bool.eq_false_iff.mpr (fun yes => by
    have impossible := (isClose.mp yes).2
    rw [inactive] at impossible
    cases impossible)
  have kept : restored.views = before.views := (congrArg parse.Input.views (remains noClose)).trans
    (flush_rows_views mapErrOk flush).2.1
  obtain ⟨_, _, _, mask, _, blocks⟩ := commit_views_lookups viewsCommit
  exact ⟨mask.trans (congrArg parse.views.ModuleViews.partial_definitions kept),
    (blocks ((congrArg parse.views.ModuleViews.current kept).trans inactive)).trans
      (congrArg parse.views.ModuleViews.installed_blocks kept)⟩

/-- At the actual inner close, restore the original predecessor rows while
retaining precisely the declarations read from the payload. -/
theorem ReaderBinds.close_payload_rows {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior effective : U32 → Option env.Decl}
    (openedRows : EnvRows call.opened.env effective)
    (mask : PartialMaskFrame prior effective call.opened.views.partial_definitions.val)
    (openedActive : call.opened.views.current.isSome = true)
    {declarations : List (List env.Decl)}
    (trace : PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows call.replay.directory
      0#usize 0#usize call.replay.afterTerms call.replay.termsTail declarations call.replayed call.replay.finalTail)
    (names : declarations.flatten.map (·.name) = call.rows.declarations.val) :
    EnvRows call.closed.env (installedByKey declarations.flatten prior) ∧
      call.closed.views.current = none ∧ call.closed.jobs.val = [] ∧ call.closed.pending.val = [] ∧
      call.closed.pending_batch = none ∧
      call.closed.views.partial_definitions.val = [] ∧ call.closed.views.installed_blocks.val = [] ∧
      ∀ key, moduleMapGet call.closed.views.artifacts key = moduleMapGet call.opened.views.artifacts key := by
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨installed, payloadFrame, _, _⟩ :=
    trace.rows_frame (openedRows.kept prepared.1.1) (names.symm ▸ distinct)
  have saved := payloadFrame.trans prepared.1.views
  obtain ⟨flushed, restored, closes, flush, isClose, restore, _, commit, viewsCommit,
    _, pendingAt, batchAt, jobsAt, _⟩ :=
    input_commit_frame (artifact_commit_success call.closeModule)
  obtain ⟨decls, viewsAt, jobsEmpty, pendingEmpty, batchEmpty⟩ := flush_rows_views mapErrOk flush
  have flushedRows := installed.kept decls
  obtain ⟨opened⟩ := open_module_binds call.openModule
  have mark := opened.module_mark_inactive
  have savedAt : flushed.views.partial_definitions.val = call.opened.views.partial_definitions.val := by
    rw [viewsAt, show call.replayed.views.partial_definitions = _ from congrArg Prod.fst saved]
  have active : call.replayed.views.current.isSome = true := by
    rw [show call.replayed.views.current = _ from congrArg (fun fields => fields.2.1) saved]
    exact openedActive
  have closing : closes = true := isClose.mpr ⟨by rw [mark]; rfl, active⟩
  obtain ⟨path, _, jobsKept, pendingKept, batchKept, _⟩ := restore_input_frame (restore closing)
  have restoredRows : EnvRows restored.env (installedByKey declarations.flatten prior) := by
    rcases path with ⟨rfl, empty⟩ | restoredAt
    · have eq : effective = prior := by
        funext key
        apply mask.2 key
        rw [← savedAt, empty]
        simp
      simpa only [eq] using flushedRows
    · exact call.replay.restore_rows arc openedRows mask names savedAt flushedRows restoredAt
  refine ⟨(commit_env_frame arc commit).2.2 _ restoredRows,
    (commit_views_lookups viewsCommit).2.2.1 mark, by rw [jobsAt, jobsKept, jobsEmpty],
    by rw [pendingAt, pendingKept, pendingEmpty], by rw [batchAt, batchKept, batchEmpty],
    artifact_commit_mask_empty call.closeModule mapErrOk mark (by intro inactive; simp [inactive] at active),
    artifact_commit_blocks_empty call.closeModule mapErrOk mark active, ?_⟩
  intro key
  have registry : call.replayed.views.artifacts = call.opened.views.artifacts :=
    congrArg (fun fields => fields.2.2.1) saved
  exact ((commit_views_lookups viewsCommit).1 key).trans (by
    rw [restore_artifacts (restore closing), viewsAt, registry])

/-- The receiver's inner checkpoint drains any earlier jobs. The syntax
and declaration replay keeps that queue state up to the inner close. -/
theorem ReaderBinds.replay_idle {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) :
    call.replayed.jobs.val = [] ∧ call.replayed.pending.val = [] ∧ call.replayed.pending_batch = none := by
  obtain ⟨entry⟩ := open_module_binds call.openModule
  obtain ⟨pubRows, pubMask, _⟩ := checkpoint_rows arc mapErrOk table entry.publication
  obtain ⟨markedRows, markedMask, _⟩ := checkpoint_rows arc mapErrOk pubRows entry.moduleMark
  have empty : entry.marked.views.partial_definitions.val = [] := by rw [markedMask, pubMask, unmasked]
  obtain ⟨effective, openedRows, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enteredWork, _⟩ :=
    enter_module_mask_frame arc markedRows empty entry.enter
  obtain ⟨_, flush, _, _, _, _, _, _, pendingAt, batchAt, _, jobsAt⟩ := input_checkpoint_frame entry.moduleMark
  obtain ⟨_, _, idleJobs, idlePending, idleBatch⟩ := flush_rows_views mapErrOk flush
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨_, trace, names, _, _⟩ := call.replayed_rows openedRows
  obtain ⟨_, _, _, replayedWork⟩ := trace.rows_frame (openedRows.kept prepared.1.1) (names.symm ▸ distinct)
  have work := (replayedWork.trans prepared.1.2.2.2.1).trans enteredWork
  have jobs := congrArg Prod.fst work
  have pending := congrArg (fun w => w.2.1) work
  have batch := congrArg (fun w => w.2.2) work
  change call.replayed.jobs = entry.marked.jobs at jobs
  change call.replayed.pending = entry.marked.pending at pending
  change call.replayed.pending_batch = entry.marked.pending_batch at batch
  exact ⟨by rw [jobs, jobsAt, idleJobs], by rw [pending, pendingAt, idlePending],
    by rw [batch, batchAt, idleBatch]⟩

/-- The outer checkpoint on an inactive, drained input preserves the packed
entry, all other registry lookups, and the operands used to pack it. -/
theorem RegistryBinds.committed {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance} {hash : Array U8 32#usize}
    {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : RegistryBinds before after cp arg tag hash imports rows addresses)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (idleJobs : before.jobs.val = []) (idlePending : before.pending.val = []) (idleBatch : before.pending_batch = none)
    (inactive : before.views.current = none) :
    (∀ key, wordMapGet after.views.artifacts key =
      if key = arg.index then
        Result.ok (some (alloc.sync.Arc.new ⟨call.moduleName, hash, arg.toolchain, tag, imports.direct, call.packed⟩))
      else wordMapGet before.views.artifacts key) ∧
    (∀ key, parse.views.Input.committed_display_name after key =
      parse.views.Input.committed_display_name before key) ∧
    after.env.names = before.env.names ∧ after.t = before.t ∧
    ∀ decls : U32 → Option env.Decl, EnvRows before.env decls → EnvRows after.env decls := by
  let withRegistry : parse.Input := { before with views := { before.views with artifacts := call.registry } }
  have close : parse.artifact.Input.commit_artifact_checkpoint withRegistry cp = Result.ok (.Ok (), after) :=
    call.close
  obtain ⟨flushed, kept, closes, flush, isClose, _, remains, envCommit, viewsCommit, terms, _⟩ :=
    input_commit_frame (artifact_commit_success close)
  obtain ⟨termsAt, envAt, _, _, _, viewsAt, _, _⟩ :=
    flush_idle mapErr mapErrOk (inp := withRegistry) idleJobs idlePending idleBatch flush
  have noClose : closes = false := by
    apply Bool.eq_false_iff.mpr
    intro closing
    have active := (isClose.mp closing).2
    change before.views.current.isSome = true at active
    rw [inactive] at active
    cases active
  have keptAt := remains noClose
  subst kept
  obtain ⟨registry, copyOf, _⟩ := commit_views_lookups viewsCommit
  obtain ⟨namesAt, _, declarations⟩ := commit_env_frame arc envCommit
  refine ⟨?_, ?_, namesAt.trans (congrArg env.Environment.names envAt),
    terms.trans termsAt, fun rows table => declarations rows (envAt.symm ▸ table)⟩
  · intro key
    rw [registry, viewsAt]
    change wordMapGet call.registry key = _
    exact map_get_insert _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 call.insert key
  · intro key
    have copy := (copyOf key).trans (congrArg (fun views : parse.views.ModuleViews =>
      wordMapGet views.copy_of key) viewsAt)
    unfold parse.views.Input.committed_display_name
    change (wordMapGet after.views.copy_of key >>= _) = (wordMapGet before.views.copy_of key >>= _)
    rw [copy]

/-- The returned import publishes the actual native ordinal and all prior owner lookups
outside its declaration table. The packed declaration slots are the assigned rows. -/
theorem ReaderBinds.published_owners {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) (zero : before.views.next_row.val = 0)
    (identityWF : BaseLenWF before.views.identities) (identityLength : before.views.identities.len = before.views.closures.len)
    (priorOrdinals : ModuleOrdinals before.views) (priorOrder : ClosureOrder before.views) :
    ∃ ordinal, (∀ key, moduleMapGet after.views.modules key =
      if key = arg.index then Result.ok (some ordinal) else moduleMapGet before.views.modules key) ∧
      ModuleOrdinals after.views ∧ ClosureOrder after.views ∧ BaseLenWF after.views.identities ∧ after.views.identities.len = after.views.closures.len ∧
      after.views.native_modules = before.views.native_modules ∧ after.views.native_indices = before.views.native_indices ∧
      (∀ i key, call.rows.declarations.val[i]? = some key →
        ∃ slot : U32, storage.packed.OwnerMap.lookup_entry after.views.owners key = Result.ok (some (ordinal, slot)) ∧
          slot.val = i ∧ slot.val < U32.max) ∧
      (∀ key ∉ call.rows.declarations.val, storage.packed.OwnerMap.lookup_entry after.views.owners key =
        storage.packed.OwnerMap.lookup_entry before.views.owners key) := by
  obtain ⟨_, ⟨marked, registered, ordinal, ⟨registration⟩, markedClosures, moduleLookup, modules, closures,
    active, identities, nextRow, markedFrame, nativeNames, nativeKeys, oldOwners⟩, effective, openedRows, _, _⟩ :=
    call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨opened⟩ := open_module_binds call.openModule
  have named := opened.preflight.registered
  rw [native_name_get] at named
  obtain ⟨entry, namedAt, named⟩ := bind_eq_ok named
  cases entry with
  | none => cases Result.ok_injective named
  | some identity =>
    have markedLookup : moduleMapGet marked.native_modules arg.index = Result.ok (some identity) := by
      rw [markedFrame.2.2.1]
      exact namedAt
    have nativeAt := Result.ok_injective (registration.nativeLookup.symm.trans markedLookup)
    have base := base_push_extends_and_index (markedFrame.2.1.symm ▸ identityWF) registration.identityAppend
    have index : UScalar.cast .Usize ordinal = marked.identities.len := by
      apply UScalar.eq_of_val_eq
      have converted : (UScalar.cast .Usize ordinal).val = ordinal.val := by scalar_tac
      rw [converted, registration.ordinalAtEnd, markedFrame.2.1, markedClosures, identityLength]
    have native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index call.opened.views.identities
      (UScalar.cast .Usize ordinal) = Result.ok (some identity) := by
      rw [identities, index, ← nativeAt]
      exact base.2
    obtain ⟨replayModule, replayIdentity, _, assigned, untouched⟩ := call.replay_native_owners openedRows active native
    obtain ⟨innerClosures, innerIdentity, innerNames, innerKeys, innerModules, innerOwners⟩ :=
      artifact_commit_owner_registry call.closeModule mapErrOk
    obtain ⟨outerClosures, outerIdentity, outerNames, outerKeys, outerModules, outerOwners⟩ :=
      artifact_commit_owner_registry call.publish.close mapErrOk
    have returnedIdentity : after.views.identities = registered.identities :=
      outerIdentity.trans (innerIdentity.trans (replayIdentity.trans identities))
    have replayClosures : call.replayed.views.closures = call.opened.views.closures := congrArg Prod.fst replayModule
    have returnedClosures : after.views.closures = registered.closures :=
      outerClosures.trans (innerClosures.trans (replayClosures.trans closures))
    have replayModules : call.replayed.views.modules = call.opened.views.modules :=
      congrArg (fun f => f.2.1) replayModule
    have returnedModule (key : U32) : moduleMapGet after.views.modules key = moduleMapGet registered.modules key := by
      rw [outerModules, innerModules, replayModules, modules]
    have registeredModule (key : U32) : moduleMapGet registered.modules key =
        if key = arg.index then Result.ok (some ordinal) else moduleMapGet marked.modules key :=
      map_get_insert _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
        (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 registration.moduleIndexInsert key
    have returnedOwner (key : U32) : storage.packed.OwnerMap.lookup_entry after.views.owners key =
        storage.packed.OwnerMap.lookup_entry call.replayed.views.owners key := by
      rw [outerOwners, innerOwners]
    have replayNames : call.replayed.views.native_modules = call.opened.views.native_modules :=
      congrArg (fun f => f.2.2.1) replayModule
    have replayKeys : call.replayed.views.native_indices = call.opened.views.native_indices :=
      congrArg (fun f => f.2.2.2) replayModule
    refine ⟨ordinal, fun key => ?_, ?_, ?_, returnedIdentity.symm ▸ base.1.2.1, ?_,
      outerNames.trans (innerNames.trans (replayNames.trans nativeNames)),
      outerKeys.trans (innerKeys.trans (replayKeys.trans nativeKeys)), ?_, fun key absent => ?_⟩
    · rw [returnedModule, registeredModule, moduleLookup]
    · exact (registration.ordinals (priorOrdinals.congr (congrArg (·.len) markedClosures) moduleLookup)).congr
        (congrArg (·.len) returnedClosures) returnedModule
    · exact (registration.closureOrder (priorOrder.of_closures_eq markedClosures)).of_closures_eq returnedClosures
    · apply UScalar.eq_of_val_eq
      rw [returnedIdentity, returnedClosures, base_push_len_succ registration.identityAppend,
        base_push_len_succ registration.closureAppend, markedFrame.2.1, markedClosures, identityLength]
    · intro i key found
      obtain ⟨slot, reads, assignedRow, room⟩ := assigned i key found
      refine ⟨slot, (returnedOwner key).trans reads, ?_, room⟩
      rwa [nextRow, zero, Nat.zero_add] at assignedRow
    · exact (returnedOwner key).trans ((untouched key absent).trans (oldOwners key))

/-- The final registry entry carries the exact packed lookup tables for
this successful publication. -/
def InstalledTablesAt (input : parse.Input) (moduleIndex : U32) (rows : parse.artifact.arena.Rows)
    (addresses : alloc.vec.Vec (Array U8 32#usize × U32)) : Prop :=
  ∃ entry : alloc.sync.Arc parse.artifact.Installed,
    wordMapGet input.views.artifacts moduleIndex = Result.ok (some entry) ∧
    PackedRowsAt input rows addresses.deref (alloc.sync.Arc.deref entry).rows

theorem RegistryBinds.tables_at {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance} {hash : Array U8 32#usize}
    {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : RegistryBinds before after cp arg tag hash imports rows addresses)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (idleJobs : before.jobs.val = []) (idlePending : before.pending.val = []) (idleBatch : before.pending_batch = none)
    (inactive : before.views.current = none) :
    InstalledTablesAt after arg.index rows addresses := by
  obtain ⟨registry, display, names, terms, _⟩ :=
    call.committed arc mapErr mapErrOk idleJobs idlePending idleBatch inactive
  refine ⟨alloc.sync.Arc.new ⟨call.moduleName, hash, arg.toolchain, tag, imports.direct, call.packed⟩, ?_, ?_⟩
  · simpa only [ite_true, eq_self] using registry arg.index
  · have packed := installed_rows_fields call.pack
    change PackedRowsAt after rows addresses.deref call.packed
    simpa only [PackedRowsAt, display, names, terms] using packed

/-- Close the two marks over the exact payload reads selected at the directory. -/
theorem ReaderBinds.commit_payload_rows {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = [])
    {declarations : List (List env.Decl)}
    (trace : PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows call.replay.directory
      0#usize 0#usize call.replay.afterTerms call.replay.termsTail declarations call.replayed call.replay.finalTail)
    (names : declarations.flatten.map (·.name) = call.rows.declarations.val) :
    EnvRows after.env (installedByKey declarations.flatten prior) ∧
      InstalledTablesAt after arg.index call.rows call.addresses ∧
      ∀ key ≠ arg.index, moduleMapGet after.views.artifacts key = moduleMapGet before.views.artifacts key := by
  obtain ⟨registry, _, effective, openedRows, mask, active⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨installed, inactive, jobs, pending, batch, _, _, closedRegistry⟩ :=
    call.close_payload_rows arc mapErrOk openedRows mask active trace names
  have final := call.publish.committed arc mapErr mapErrOk jobs pending batch inactive
  refine ⟨final.2.2.2.2 _ installed, call.publish.tables_at arc mapErr mapErrOk jobs pending batch inactive, ?_⟩
  intro key different
  have kept : moduleMapGet after.views.artifacts key = moduleMapGet call.closed.views.artifacts key := by
    simpa only [different, ↓reduceIte] using final.1 key
  exact kept.trans ((closedRegistry key).trans (registry key))

/-- The pending block vector comes from the actual move on the input. -/
theorem WriterBinds.blocks_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product) :
    call.blocks = before.views.installed_blocks := by
  have taken := call.take
  unfold core.mem.take at taken
  obtain ⟨_, _, returns⟩ := bind_eq_ok taken
  exact (Prod.mk.inj (Result.ok_injective returns)).1.symm

private theorem current_module_at {input : parse.Input} {key : U32}
    (call : parse.views.Input.current_module_is input key = Result.ok true) :
    ∃ ordinal, input.views.current = some ordinal ∧ moduleMapGet input.views.modules key = Result.ok (some ordinal) := by
  unfold parse.views.Input.current_module_is at call
  cases current : input.views.current with
  | none => simp [current, core.option.Option.is_some_and] at call
  | some ordinal =>
    simp only [current, core.option.Option.is_some_and,
      parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at call
    obtain ⟨selected, found, result⟩ := bind_eq_ok call
    cases selected with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at result
    | some val =>
      have same : val = ordinal := by
        simpa [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqShared.eq,
          core.cmp.impls.PartialEqU32.eq, liftFun2] using result
      subst val
      exact ⟨ordinal, rfl, found⟩

/-- The writer runs in the named view whose ordinal numbers its block vector. -/
theorem WriterBinds.entry_module {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product) :
    ∃ ordinal, before.views.current = some ordinal ∧
      moduleMapGet before.views.modules arg.index = Result.ok (some ordinal) ∧
      parse.views.Input.native_module_name before arg.index = Result.ok (some arg.name) := by
  have loaded := call.resolve
  unfold parse.artifact.Input.artifact_commit_imports at loaded
  obtain ⟨current, currentAt, loaded⟩ := bind_eq_ok loaded
  cases current with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at loaded
    obtain ⟨_, _, loaded⟩ := bind_eq_ok loaded
    cases Result.ok_injective loaded
  | true =>
    simp only [↓reduceIte] at loaded
    obtain ⟨text, textAt, loaded⟩ := bind_eq_ok loaded
    obtain ⟨differs, check, loaded⟩ := bind_eq_ok loaded
    cases differs with
    | true =>
      simp only [↓reduceIte] at loaded
      obtain ⟨_, _, loaded⟩ := bind_eq_ok loaded
      cases Result.ok_injective loaded
    | false =>
      obtain ⟨ordinal, active, entered⟩ := current_module_at currentAt
      rw [registered_name check] at textAt
      exact ⟨ordinal, active, entered, textAt⟩

/-- Taking the writing vector, restoring the mask and closing the two marks
leave the input's numbered owner lookups unchanged. -/
theorem WriterBinds.owner_registry {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) : OwnerRegistryFrame before.views after.views := by
  obtain ⟨innerClosures, innerIdentity, innerNames, innerKeys, innerModules, innerOwners⟩ :=
    artifact_commit_owner_registry call.closeModule mapErrOk
  obtain ⟨outerClosures, outerIdentity, outerNames, outerKeys, outerModules, outerOwners⟩ :=
    artifact_commit_owner_registry call.publish.close mapErrOk
  exact ⟨outerClosures.trans innerClosures, outerIdentity.trans innerIdentity,
    outerNames.trans innerNames, outerKeys.trans innerKeys,
    fun key => (outerModules key).trans (innerModules key), fun key => (outerOwners key).trans (innerOwners key)⟩

/-- Only keys in the active mask can change before encoding. A row selected
after the inner close is either the entry row or one from the saved mask. -/
theorem WriterBinds.inner_rows {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {rows : U32 → Option env.Decl} (table : EnvRows before.env rows) :
    ∃ (input : parse.Input),
      parse.Input.flush { before with views := { before.views with installed_blocks := call.emptied } } =
        Result.ok (.Ok (), input) ∧
      call.closed.env.name_keys = input.env.name_keys ∧
      (∃ closedRows, EnvRows call.closed.env closedRows) ∧
      ∀ key row, env.Environment.get call.closed.env key = Result.ok (.Ok row) →
        (env.Environment.get before.env key = Result.ok (.Ok row)) ∨
        (row ∈ before.views.partial_definitions.val ∧ row.name = key) := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, commit, _, _⟩ :=
    input_commit_frame (artifact_commit_success call.closeModule)
  obtain ⟨kept, viewAt, _⟩ := flush_rows_views mapErrOk flush
  have flushRows := table.kept kept
  have final := (commit_env_frame arc commit).2.2
  have keys := (commit_env_frame arc commit).2.1
  refine ⟨flushed, flush, ?_⟩
  have original (same : EnvRows restored.env rows) : EnvRows call.closed.env rows := final _ same
  cases closes
  · have eq := remains rfl
    subst restored
    refine ⟨keys, ⟨rows, original flushRows⟩, fun key row read => .inl ?_⟩
    exact (env_get_rows table key row).mpr ((env_get_rows (original flushRows) key row).mp read)
  · rcases (restore_input_frame (restore rfl)).1 with ⟨rfl, _⟩ | restoredAt
    · refine ⟨keys, ⟨rows, original flushRows⟩, fun key row read => .inl ?_⟩
      exact (env_get_rows table key row).mpr ((env_get_rows (original flushRows) key row).mp read)
    · have savedAt : flushed.views.partial_definitions = before.views.partial_definitions := by rw [viewAt]
      obtain ⟨restoredRows, keyFrame⟩ := restore_partial_rows arc flushRows restoredAt
      refine ⟨keys.trans keyFrame, ⟨_, final _ restoredRows⟩, ?_⟩
      intro key row found
      have read := (env_get_rows (final _ restoredRows) key row).mp found
      rw [savedAt] at read
      unfold installedByKey at read
      cases selected : before.views.partial_definitions.val.reverse.find? (fun d => d.name == key) with
      | none =>
        rw [selected] at read
        exact .inl ((env_get_rows table key row).mpr read)
      | some saved =>
        rw [selected] at read
        have eq : saved = row := Option.some.inj read
        subst row
        exact .inr ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some selected),
          beq_iff_eq.mp (List.find?_some (p := fun d : env.Decl => d.name == key) selected)⟩

/-- The inner writer close settles the package and restores its mask
without changing the installed dependency entries read by the encoder. -/
theorem WriterBinds.inner_registry {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ()) (key : U32) :
    moduleMapGet call.closed.views.artifacts key = moduleMapGet before.views.artifacts key := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, _, viewsCommit, _⟩ :=
    input_commit_frame (artifact_commit_success call.closeModule)
  obtain ⟨_, flushedViews, _⟩ := flush_rows_views mapErrOk flush
  have kept : restored.views.artifacts = flushed.views.artifacts := by
    cases closes
    · rw [remains rfl]
    · exact restore_artifacts (restore rfl)
  change wordMapGet call.closed.views.artifacts key = wordMapGet before.views.artifacts key
  rw [(commit_views_lookups viewsCommit).1, kept, flushedViews]

/-- The inner checkpoint return is drained and inactive before either
encoding or final publication. -/
theorem WriterBinds.inner_idle {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) :
    call.closed.jobs.val = [] ∧ call.closed.pending.val = [] ∧ call.closed.pending_batch = none ∧
      call.closed.views.current = none := by
  obtain ⟨flushed, restored, closes, flush, _, restore, remains, _, viewsCommit, _,
    pendingAt, batchAt, jobsAt, _⟩ := input_commit_frame (artifact_commit_success call.closeModule)
  obtain ⟨_, _, jobsEmpty, pendingEmpty, batchEmpty⟩ := flush_rows_views mapErrOk flush
  have preserved : restored.jobs = flushed.jobs ∧ restored.pending = flushed.pending ∧
      restored.pending_batch = flushed.pending_batch := by
    cases closes
    · have kept := remains rfl
      subst restored
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, jobs, pending, batch, _⟩ := restore_input_frame (restore rfl)
      exact ⟨jobs, pending, batch⟩
  exact ⟨by rw [jobsAt, preserved.1, jobsEmpty], by rw [pendingAt, preserved.2.1, pendingEmpty],
    by rw [batchAt, preserved.2.2, batchEmpty], (commit_views_lookups viewsCommit).2.2.1 mark⟩

/-- The writer packs at the inner checkpoint return and publishes those
tables at the caller's final receiver. -/
theorem WriterBinds.tables_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) :
    InstalledTablesAt after arg.index call.rows call.addresses := by
  obtain ⟨jobs, pending, batch, inactive⟩ := call.inner_idle mapErrOk mark
  exact call.publish.tables_at arc mapErr mapErrOk jobs pending batch inactive

theorem WriterBinds.registry_lookup {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none) (key : U32) :
    moduleMapGet after.views.artifacts key = if key = arg.index then
      Result.ok (some (alloc.sync.Arc.new ⟨call.publish.moduleName, product.hash, arg.toolchain,
        tag, call.imports.direct, call.publish.packed⟩)) else moduleMapGet before.views.artifacts key := by
  obtain ⟨jobs, pending, batch, inactive⟩ := call.inner_idle mapErrOk mark
  have update : moduleMapGet after.views.artifacts key = if key = arg.index then
      Result.ok (some (alloc.sync.Arc.new ⟨call.publish.moduleName, product.hash, arg.toolchain,
        tag, call.imports.direct, call.publish.packed⟩)) else moduleMapGet call.closed.views.artifacts key :=
    (call.publish.committed arc mapErr mapErrOk jobs pending batch inactive).1 key
  rw [update, call.inner_registry mapErrOk key]

/-- After both checkpoints close, the declaration delta is still the exact
payload and the registry points to its packed tables. -/
theorem ReaderBinds.committed_rows {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = []) :
    ∃ declarations : List (List env.Decl),
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows call.replay.directory
        0#usize 0#usize call.replay.afterTerms call.replay.termsTail declarations call.replayed call.replay.finalTail ∧
      declarations.flatten.map (·.name) = call.rows.declarations.val ∧
      EnvRows after.env (installedByKey declarations.flatten prior) ∧
      InstalledTablesAt after arg.index call.rows call.addresses := by
  obtain ⟨_, _, declarations, _, _, _, trace, names, _, _, _, _⟩ := call.reserved_payload_keys
  obtain ⟨installed, packed, _⟩ := call.commit_payload_rows arc mapErr mapErrOk table unmasked trace names
  exact ⟨declarations, trace, names, installed, packed⟩

end Layered.Check.ModuleCodec
