import Layered.Session.ReachGrow
import Layered.Session.FlushJoin
import Layered.Session.Flush
import Layered.Check.FlushPhys
import Layered.Check.FlushFields
import Layered.Nbe.WorldMono
import Layered.Check.CallDecls

/-!
# A reachable input across a flush

A successful `flush` of an unpoisoned input with no batch in flight settles its queue: the journal entry's submitted
records move into its settled cut, every queue is empty afterwards, and the flush keeps the cells, the declarations and
the frames' journal, so the flushed input carries `InputReach` for the settled entry. The pooled stores come from the
flush workers' theorem and literal admission from `flush_declsClosed`; the cached context is the flush's premise.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

theorem _root_.Layered.Check.DeclDerivesCert.mono_world {W W' : Layered.Nbe.World} (hX : WorldExtends W W') {d : env.Decl}
    {value : Option U32} {thm : Bool} (h : DeclDerivesCert W d value thm) : DeclDerivesCert W' d value thm := by
  obtain ⟨Δ, τ, u, empty, safe, params, inferred, sort, prop, checked⟩ := h
  exact ⟨Δ, τ, u, empty, safe, params, inferred.mono_world hX, sort.mono_world hX, prop,
    fun v hv => (checked v hv).mono_world hX⟩

theorem envJournaled_of_vals {ev ev' : env.Environment} {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hd : ev'.decls = ev.decls) (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hn : arenaVals ev'.names = arenaVals ev.names) (hk : arenaVals ev'.name_keys = arenaVals ev.name_keys) :
    EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold EnvJournaled
  rw [hd, hm, hi]
  exact ⟨hjd, hfd, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw hn hk⟩

theorem arenaVals_of_cells {α : Type} {a b : verified_arena.Arena α} (wa : InMemoryArenaWF a) (wb : InMemoryArenaWF b)
    (h : ∀ k, arenaCell b k = arenaCell a k) : arenaVals b = arenaVals a :=
  List.ext_getElem? fun i => by rw [← arenaCell_eq_vals wb, ← arenaCell_eq_vals wa, h]

theorem flush_map_err {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {t t' : term.Terms}
    (h : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t')) : r = .Ok () ∧ t' = t := by
  cases r with
  | Ok u =>
    rw [Leap.Host.mapErrDiag_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | Err e =>
    rw [Leap.Host.mapErrDiag_err] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- A successful flush of an unpoisoned input with no batch in flight settles its journal entry. -/
theorem InputReach.flushIdle (arc : ArcGetMutLaw)
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F)
      (a : A), parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    {fullInd : Bool} {p : RustPrefix} {owners : List Nat} {ij : InputJournal} {inp out : parse.Input}
    {d : ReachData} (h : InputReach fullInd p ij inp d) (hc : InputCoupled p owners ij inp)
    (hok : inp.transaction_failed = false) (hnb : d.batch = none) (run : inp.flush = Result.ok (.Ok (), out))
    (cached : CachedContextOK out) :
    InputReach fullInd p
      { iid := ij.iid, H := ij.H.appendSubmitted ij.Q, Q := [], frames := ij.frames,
        failed := out.transaction_failed, arenas := captureArenas out,
        installedKeys := settleInstalledKeys ij.installedKeys } out
      ⟨d.rows, d.frames, [], [], [], none⟩ := by
  have hr := h.ready hok
  have mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t := fun _ _ _ e => flush_map_err e
  obtain ⟨-, htf', hjobs, hpend, hpb, F⟩ :=
    flush_owner_frame pool arc.base mapErr h.core.store h.core.levels h.core.inst h.core.keys.tables.flush hr.live run
  obtain ⟨-, hbase⟩ := flush_verdict_fields mapErr run
  obtain ⟨-, hdeps, -⟩ := flush_literal_fields mapErr run
  obtain ⟨hundo, hdefer, -, -, -, -, -⟩ := flush_kept_fields mapErr run
  obtain ⟨hpool, -⟩ := h.flushWorkers pool catchWorker arc.base hc hok hnb run
  have core' : InputCore out d.rows d.frames.length :=
    InputCore.flush arc (fun x t => Leap.Host.mapErrDiag_ok x t) (fun e t => Leap.Host.mapErrDiag_err e t) h.core run
  have valsN := arenaVals_of_cells h.core.store.terms.nodesWF F.store.terms.nodesWF F.nodes
  have valsM := arenaVals_of_cells h.core.store.terms.metasWF F.store.terms.metasWF F.metaCells
  have valsL := arenaVals_of_cells h.core.levels.mem F.levelsWF.mem F.levels
  have valsNm := arenaVals_of_cells h.core.keys.tables.1 F.tables.1 F.names
  have valsK := arenaVals_of_cells h.core.keys.tables.2.1 F.tables.2.1 F.keys
  have pre : TermsPrefix inp.t out.t :=
    ⟨by rw [valsN], by rw [valsM], by rw [valsL]⟩
  have capture : CellsLe (av (captureArenas inp)) (av (captureArenas out)) := by
    refine ⟨fun i x hx => ?_, fun i x hx => ?_, fun i x hx => ?_⟩
    · simp only [av, captureArenas] at hx ⊢; rw [F.nodes]; exact hx
    · simp only [av, captureArenas] at hx ⊢; rw [F.levels]; exact hx
    · simp only [av, captureArenas] at hx ⊢; rw [F.keys]; exact hx
  have rk : RowsKept inp.env out.env := fun _ d hd => ⟨d, by rw [lookupDeclInMap, F.decls]; exact hd, RowKept.refl d⟩
  have holder : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK inp.t inp.env k vs → HolderOK out.t out.env k vs :=
    fun hh => hh.grow (arenaExtends_of_cells F.nodes) (arenaExtends_of_cells F.levels)
      (IndexExtends.of_extends (arenaExtends_of_cells F.keys)) (IndexExtends.of_extends (arenaExtends_of_cells F.names)) rk
  have empty : ∀ {α : Type} (x : α), x ∈ ([] : List α) → False := fun _ h => by cases h
  refine
    { core := core'
      finish := .inl ⟨hpb, hpend⟩
      frames := h.frames
      frame := h.frame
      transaction := by rw [F.transaction]; exact h.transaction
      parents := h.parents
      journaled := envJournaled_of_vals h.journaled F.decls F.nameMap F.nameIntern valsNm valsK
      chain := chain_grow h.chain pre
      depUndo := fun s hs => by
        have := h.depUndo s hs
        unfold DepUndoOK at this ⊢
        rw [hundo, hdeps]
        exact this
      ready := fun _ =>
        { cut :=
            { wf := hr.cut.wf
              closed := fun pre tail heq => by
                obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp heq.symm
                exact hr.cut.closed ij.Q List.nil (List.append_nil _).symm
              cells := fun r hr' => Layered.Session.CellsLe.trans' (hr.cut.cells r hr') capture }
          live := F.reader hr.live h.core.levels
          phys := flush_physCore mapErr arc.base h.core.store h.core.levels h.core.inst h.core.keys.tables.flush
            hr.phys.1 run
          literals := (flush_declsClosed pool arc.base h.core.keys.tables h.core.store h.core.levels h.core.inst hr.live
            (h.declsClosed hc hok) hr.phys.1.2.2.2 hr.literals run).2.2
          defer := hdefer.trans hr.defer
          cached := cached
          slots := rfl
          jobOf := fun s hs => by simp at hs
          joined := fun j hj => (empty j hj).elim
          waiting := by rw [hjobs]; rfl
          batch := ⟨hpb, hpend, rfl⟩
          gens := fun s hs => by simp at hs
          gensCached := fun s hs => by simp at hs
          quot := fun pre q tail _ _ hq => by cases pre <;> cases hq
          block := fun pre q tail _ _ hq => by cases pre <;> cases hq
          pool := hpool
          returned := fun dd hd => by rw [hpend] at hd; cases hd
          checks := ⟨by rw [F.checks]; exact hr.checks.1, by rw [F.checks]; exact holder hr.checks.2⟩
          baseHolder := by rw [hbase]; exact holder hr.baseHolder }
      failed := fun hf => by rw [htf'] at hf; cases hf }

/-- A store eligible before a step that keeps the cells, the declarations, the context and the queued jobs, and leaves
no batch in flight, is eligible after it: each of its readers afterwards read it before, over the same cells. -/
theorem _root_.Layered.Check.FlushOwnerFrame.pool_entry_keep {a b : parse.Input} {rows : U32 → Option env.Decl}
    {s : nbe.Store} {ownerCtx : synthetic.Context} (frame : FlushOwnerFrame a b rows ownerCtx)
    (levelsWF : Leap.Refinement.Levels.LevelArenaWF a.t.u.levels) (reset : b.context_reset = a.context_reset) (jobs : b.jobs = a.jobs)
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

end Layered.Session
