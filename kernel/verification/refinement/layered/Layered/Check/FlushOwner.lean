import Layered.Check.FlushFrames
import Layered.Check.PooledNameRows

/-! # The owner's state across worker dispatch and settlement -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.EndStatement
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- What the owner can still read after its terms and environment have been frozen,
forked for workers, and retired. The backing storage may change. -/
structure FlushOwnerFrame (a b : parse.Input) (rows : U32 → Option env.Decl) (ownerCtx : synthetic.Context) : Prop where
  views : b.views = a.views
  transaction : b.transaction = a.transaction
  context : b.context = a.context
  generations : b.generations = a.generations
  checks : b.checks = a.checks
  store : StoreOK b.t.u.levels b.t.scope
  levelsWF : LevelArenaWF b.t.u.levels
  inst : InstOK b.t
  nodes : ∀ k, arenaCell b.t.scope.nodes k = arenaCell a.t.scope.nodes k
  metaCells : ∀ k, arenaCell b.t.scope.«meta» k = arenaCell a.t.scope.«meta» k
  levels : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k
  decls : b.env.decls = a.env.decls
  nameMap : b.env.name_map = a.env.name_map
  nameIntern : b.env.name_intern = a.env.name_intern
  cache : b.env.checking_cache = a.env.checking_cache
  names : ∀ k, arenaCell b.env.names k = arenaCell a.env.names k
  keys : ∀ k, arenaCell b.env.name_keys k = arenaCell a.env.name_keys k
  tables : FlushNameTablesOK b.env
  envOK : EnvOK b.t b.env ownerCtx rows

theorem FlushOwnerFrame.trans {a b c rows ownerCtx}
    (h : FlushOwnerFrame a b rows ownerCtx) (j : FlushOwnerFrame b c rows ownerCtx) : FlushOwnerFrame a c rows ownerCtx :=
  ⟨j.views.trans h.views, j.transaction.trans h.transaction, j.context.trans h.context,
    j.generations.trans h.generations, j.checks.trans h.checks, j.store, j.levelsWF, j.inst,
    fun k => (j.nodes k).trans (h.nodes k), fun k => (j.metaCells k).trans (h.metaCells k),
    fun k => (j.levels k).trans (h.levels k), j.decls.trans h.decls, j.nameMap.trans h.nameMap,
    j.nameIntern.trans h.nameIntern, j.cache.trans h.cache, fun k => (j.names k).trans (h.names k),
    fun k => (j.keys k).trans (h.keys k), j.tables, j.envOK⟩

theorem FlushOwnerFrame.reader {a b rows ownerCtx} (frame : FlushOwnerFrame a b rows ownerCtx) {ctx}
    (start : EnvOK a.t a.env ctx rows) (levels : LevelArenaWF a.t.u.levels) : EnvOK b.t b.env ctx rows := by
  have length {α : Type} {x y : verified_arena.Arena α} (wx : InMemoryArenaWF x) (wy : InMemoryArenaWF y)
      (cells : ∀ k, arenaCell y k = arenaCell x k) : arenaLen y = arenaLen x :=
    Nat.le_antisymm (arenaLen_le_of_extends wy wx (arenaExtends_of_cells (fun k => (cells k).symm)))
      (arenaLen_le_of_extends wx wy (arenaExtends_of_cells cells))
  exact envOK_of_cells_eq start frame.decls frame.nameMap frame.cache frame.envOK.namesWF
    (length start.namesWF frame.envOK.namesWF frame.names) frame.names frame.nodes
    (length levels.mem frame.levelsWF.mem frame.levels)

/-- A store left in the pool during flush has only the captured reader after drainage.
Its actual verdicts retain their key while the owner freezes and retires its arenas. -/
theorem FlushOwnerFrame.pool_entry {a b : parse.Input} {rows s ownerCtx} (frame : FlushOwnerFrame a b rows ownerCtx)
    (levelsWF : LevelArenaWF a.t.u.levels)
    (reset : b.context_reset = a.context_reset) (jobs : b.jobs.val = []) (batch : b.pending_batch = none)
    (entry : StorePoolEntryOK a rows s) : StorePoolEntryOK b rows s := by
  have holder := entry.holder.grow (arenaExtends_of_cells frame.nodes) (arenaExtends_of_cells frame.levels)
    (IndexExtends.of_extends (arenaExtends_of_cells frame.keys)) (IndexExtends.of_extends (arenaExtends_of_cells frame.names))
    (show RowsKept a.env b.env from fun _ d hd => ⟨d, by rw [frame.decls]; exact hd, RowKept.refl d⟩)
  rcases entry with ⟨gen, _, vals⟩ | ⟨tag, gen, dead, bound, _, named, readers⟩
  · exact .inl ⟨gen, holder, vals⟩
  refine .inr ⟨tag, gen, dead, frame.generations ▸ bound, holder, ?_, ?_⟩
  · intro n hit
    obtain ⟨d, row⟩ := holder.has_decl hit
    exact frame.envOK.rowsNamed n d (Result.ok_injective ((frame.envOK.table.map n).symm.trans row))
  · intro reader ctx reads same
    cases reads with
    | queued member => rw [jobs] at member; cases member
    | batch installed _ => rw [batch] at installed; cases installed
    | captured live =>
      obtain ⟨tagEq, jr, G, rowEq, known, env, inv, empty⟩ := readers _ _ (.captured (reset ▸ live))
        (same.trans (congrArg synthetic.Context.generation frame.context))
      have rowsEq := rowEq rfl
      subst jr
      have dead' : a.context.live = false := tagEq ▸ dead
      have env' : EnvOK b.t b.env a.context rows := frame.reader env levelsWF
      have sameWorld := staticWorld_congr_env_cells (kn := a.context.known) dead' env env'
        frame.nodes frame.levels frame.names frame.keys
      rw [frame.context]
      refine ⟨tagEq, rows, G, fun _ => rfl, ?_, env', ?_, empty⟩
      · intro slot text member
        rw [resolve_dead a.env b.env a.context text dead']
        exact known slot text member
      · rw [sameWorld]
        exact storeInv_of_rows_extend inv env env' (fun _ _ h => h)

/-- A store eligible before a step that keeps the cells, the declarations, the context and the queued jobs, and leaves
no batch in flight, is eligible after it: each of its readers afterwards read it before, over the same cells. -/
theorem FlushOwnerFrame.pool_entry_keep {a b : parse.Input} {rows : U32 → Option env.Decl}
    {s : nbe.Store} {ownerCtx : synthetic.Context} (frame : FlushOwnerFrame a b rows ownerCtx)
    (levelsWF : LevelArenaWF a.t.u.levels) (reset : b.context_reset = a.context_reset) (jobs : b.jobs = a.jobs)
    (batch : b.pending_batch = none) (entry : StorePoolEntryOK a rows s) : StorePoolEntryOK b rows s := by
  have holder := entry.holder.grow (arenaExtends_of_cells frame.nodes) (arenaExtends_of_cells frame.levels)
    (IndexExtends.of_extends (arenaExtends_of_cells frame.keys)) (IndexExtends.of_extends (arenaExtends_of_cells frame.names))
    (show RowsKept a.env b.env from fun _ d hd => ⟨d, by rw [frame.decls]; exact hd, RowKept.refl d⟩)
  rcases entry with ⟨gen, _, vals⟩ | ⟨tag, gen, dead, bound, _, named, readers⟩
  · exact .inl ⟨gen, holder, vals⟩
  refine .inr ⟨tag, gen, dead, frame.generations ▸ bound, holder, ?_, ?_⟩
  · intro n hit
    obtain ⟨d, row⟩ := holder.has_decl hit
    exact frame.envOK.rowsNamed n d (Result.ok_injective ((frame.envOK.table.map n).symm.trans row))
  -- A reader of the input's own environment before reads the same context afterwards.
  have move : ∀ ctx, PoolEligible a a.env ctx → tag.generation = ctx.generation →
      tag = ctx ∧ ∃ (jobRows : U32 → Option env.Decl) (G : Ghost),
        (b.env = b.env → jobRows = rows) ∧ KnownOK b.env ctx ctx.known ∧ EnvOK b.t b.env ctx jobRows ∧
        StoreInv (staticWorld b.t b.env ctx ctx.known) G s b.env ∧ (∀ lid, G.locals s.context.val lid = none) := by
    intro ctx eligible same
    obtain ⟨tagEq, jr, G, rowEq, known, env, inv, empty⟩ := readers _ _ eligible same
    have rowsEq := rowEq rfl
    subst jr
    have dead' : ctx.live = false := tagEq ▸ dead
    have env' : EnvOK b.t b.env ctx rows := frame.reader env levelsWF
    have sameWorld := staticWorld_congr_env_cells (kn := ctx.known) dead' env env'
      frame.nodes frame.levels frame.names frame.keys
    refine ⟨tagEq, rows, G, fun _ => rfl, ?_, env', ?_, empty⟩
    · intro slot text member
      rw [resolve_dead a.env b.env ctx text dead']
      exact known slot text member
    · rw [sameWorld]
      exact storeInv_of_rows_extend inv env env' (fun _ _ h => h)
  intro reader ctx eligible same
  cases eligible with
  | captured live =>
    have := move _ (.captured (reset ▸ live)) (same.trans (congrArg synthetic.Context.generation frame.context))
    rw [frame.context]
    exact this
  | queued member => exact move _ (.queued (jobs ▸ member)) same
  | batch installed _ => rw [batch] at installed; cases installed

/-- Two frames from one input give the frame between their ends. -/
theorem FlushOwnerFrame.cancel {a b c rows ownerCtx}
    (h : FlushOwnerFrame a b rows ownerCtx) (j : FlushOwnerFrame a c rows ownerCtx) : FlushOwnerFrame c b rows ownerCtx :=
  ⟨h.views.trans j.views.symm, h.transaction.trans j.transaction.symm, h.context.trans j.context.symm,
    h.generations.trans j.generations.symm, h.checks.trans j.checks.symm, h.store, h.levelsWF, h.inst,
    fun k => (h.nodes k).trans (j.nodes k).symm, fun k => (h.metaCells k).trans (j.metaCells k).symm,
    fun k => (h.levels k).trans (j.levels k).symm, h.decls.trans j.decls.symm, h.nameMap.trans j.nameMap.symm,
    h.nameIntern.trans j.nameIntern.symm, h.cache.trans j.cache.symm, fun k => (h.names k).trans (j.names k).symm,
    fun k => (h.keys k).trans (j.keys k).symm, h.tables, h.envOK⟩

theorem finish_owner_frame
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} {rows : U32 → Option env.Decl} {ownerCtx : synthetic.Context}
    (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (ht : FlushNameTablesOK a.env) (he : EnvOK a.t a.env ownerCtx rows)
    (run : a.finish = Result.ok (.Ok (), b)) : FlushOwnerFrame a b rows ownerCtx := by
  obtain ⟨-, -, -, views, transaction, -, ctx, gen, checks, store, lw, inst, -, -, nodes, metaCells,
    levels, decls, nameMap, nameIntern, cache, names, keys, tables, envOK, -⟩ :=
    finish_framing hMapErrOk hs hl hi ht he run
  exact ⟨views, transaction, ctx, gen, checks, store, lw, inst, nodes, metaCells, levels, decls,
    nameMap, nameIntern, cache, names, keys, tables, envOK⟩

/-- A successful flush drains the queues and preserves the owner's readable cells,
including when it dispatches jobs and settles the observed worker handles. -/
theorem flush_owner_frame
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} {rows : U32 → Option env.Decl} {ownerCtx : synthetic.Context}
    (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (ht : FlushNameTablesOK a.env) (he : EnvOK a.t a.env ownerCtx rows)
    (run : a.flush = Result.ok (.Ok (), b)) :
    a.transaction_failed = false ∧ b.transaction_failed = false ∧ b.jobs.val = [] ∧
    b.pending.val = [] ∧ b.pending_batch = none ∧ FlushOwnerFrame a b rows ownerCtx := by
  obtain ⟨start, done_, jobs, pending, batch, -, -, -, first, second, before, dispatch, after⟩ :=
    flush_ok (fun r t t' eq => (hMapErrOk r t t' eq).1) run
  have f := finish_owner_frame hMapErrOk hs hl hi ht he before
  refine ⟨start, done_, jobs, pending, batch, ?_⟩
  rcases dispatch with ⟨-, rfl⟩ | ⟨-, budget, -, submit⟩
  · exact f.trans (finish_owner_frame hMapErrOk f.store f.levelsWF f.inst f.tables f.envOK after)
  · obtain ⟨_, _, -, -, -, -, -, -, -, -, decls, nameMap, nameIntern, cache, names, keys, tables,
      envOK, views, transaction, -, ctx, gen, checks, -, -, -, -, -, -, -, -, -, -,
      store, lw, inst, nodes, metaCells, levels, -, -⟩ :=
      submit_jobs_ok (inp := { first with transaction_failed := true })
        (inp' := { second with transaction_failed := true }) hPool hArcGetMut
        (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
        f.store f.levelsWF f.inst f.tables submit
    have mid : FlushOwnerFrame first second rows ownerCtx :=
      ⟨views, transaction, ctx, gen, checks, store, lw, inst, nodes, metaCells, levels, decls,
        nameMap, nameIntern, cache, names, keys, tables, envOK _ _ f.envOK⟩
    exact (f.trans mid).trans (finish_owner_frame hMapErrOk mid.store mid.levelsWF mid.inst
      mid.tables mid.envOK after)

/-- A successful submission drains the settled batch and dispatches the queue, preserving the owner's readable cells. -/
theorem submit_owner_frame
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} {sb : Usize} {rows : U32 → Option env.Decl} {ownerCtx : synthetic.Context}
    (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (ht : FlushNameTablesOK a.env) (he : EnvOK a.t a.env ownerCtx rows)
    (run : a.submit sb = Result.ok (.Ok (), b)) : FlushOwnerFrame a b rows ownerCtx := by
  unfold parse.Input.submit at run
  obtain ⟨⟨r, first⟩, before, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok u =>
    cases u
    have f := finish_owner_frame hMapErrOk hs hl hi ht he before
    obtain ⟨_, -, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact f
    · simp only [core.mem.replace] at run
      obtain ⟨⟨r1, second⟩, submit, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨_, _, -, -, -, -, -, -, -, -, decls, nameMap, nameIntern, cache, names, keys, tables,
        envOK, views, transaction, -, ctx, gen, checks, -, -, -, -, -, -, -, -, -, -,
        store, lw, inst, nodes, metaCells, levels, -, -⟩ :=
        submit_jobs_ok (inp := { first with transaction_failed := true }) (inp' := second) hPool hArcGetMut
          (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
          f.store f.levelsWF f.inst f.tables submit
      exact f.trans ⟨views, transaction, ctx, gen, checks, store, lw, inst, nodes, metaCells, levels, decls,
        nameMap, nameIntern, cache, names, keys, tables, envOK _ _ f.envOK⟩

end Layered.Check
