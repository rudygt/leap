import Layered.Session.ReachBuilders
import Layered.Session.Names
import Layered.Session.Spelling
import LeapRefinement.Session.Declare
import Layered.Check.CallDecls

/-!
# A reachable input across growth of its name tables

Interning a name key (the `str_name` and `num_name` builders) keeps the declaration map and only appends to the name
arenas. A reachable input keeps what it carries across such a step, given the new input's literal admission and cached
context: the cut's rows stay cells of the input, every environment invariant and pooled store moves to the larger
tables, the queued jobs' stored contexts resolve as before, and the open frames' environments stay journaled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

/-- What interning a key does to an environment. -/
structure NamesStep (ev ev' : env.Environment) : Prop where
  kept : DeclsKept ev ev'
  grow : NamesGrow ev ev'
  keep : NamesKeep ev ev'
  cells : NewCells ev ev'
  keys : ArenaExtends ev.name_keys ev'.name_keys
  names : ArenaExtends ev.names ev'.names
  tables : NameTablesOK ev'
  journaled : ∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps

theorem NamesStep.intern {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = Result.ok (n, ev')) : NamesStep ev ev' where
  kept := intern_name_kept h
  grow := intern_name_grow h
  keep := intern_name_keep h
  cells := intern_name_cells h
  keys := (intern_name_tables hnt h).2.2.2
  names := (intern_name_facts hnt h).2.1
  tables := (intern_name_tables hnt h).1
  journaled := fun _ hj => intern_name_journaled hj h

theorem EnvRows.unique {ev ev' : env.Environment} {rows rows' : U32 → Option env.Decl} (h : EnvRows ev rows)
    (h' : EnvRows ev' rows') (hd : ev'.decls = ev.decls) : rows' = rows := by
  funext n
  have a := h.map n
  have b := h'.map n
  rw [hd, a] at b
  exact (Result.ok_injective b).symm

theorem nameKeyDenotes_cell {keys : Nat → Option env.NameKey} {n : U32} {nm : Lean.Name}
    (h : NameKeyDenotes keys n nm) : ∃ k, keys n.val = some k := by
  cases h <;> exact ⟨_, ‹_›⟩

variable {inp : parse.Input} {ev' : env.Environment}

theorem capture_names (hk : ArenaExtends inp.env.name_keys ev'.name_keys) :
    CellsLe (av (captureArenas inp)) (av (captureArenas { inp with env := ev' })) := by
  refine ⟨fun i x h => h, fun i x h => h, fun i x h => ?_⟩
  simp only [av, captureArenas, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨y, hy, hx⟩ := h
  exact ⟨y, hk _ _ hy, hx⟩

theorem StorePoolEntryOK.ofNames {rows : U32 → Option env.Decl} {s : nbe.Store} (step : NamesStep inp.env ev')
    (hnt : NameTablesOK inp.env) (hrows : EnvRows inp.env rows) (entry : StorePoolEntryOK inp rows s) :
    StorePoolEntryOK { inp with env := ev' } rows s := by
  have rk : RowsKept inp.env ev' := fun _ d hd => ⟨d, by rw [lookupDeclInMap, step.kept.1]; exact hd, RowKept.refl d⟩
  have hold : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK inp.t inp.env k vs → HolderOK inp.t ev' k vs :=
    fun h => HolderOK.grow h (ArenaExtends.refl _) (ArenaExtends.refl _) (IndexExtends.of_extends step.keys)
      (IndexExtends.of_extends step.names) rk
  rcases entry with ⟨gen, h, vals⟩ | ⟨tag, gen, dead, bound, h, named, readers⟩
  · exact .inl ⟨gen, hold h, vals⟩
  have hlen : arenaLen inp.env.names ≤ arenaLen ev'.names := arenaLen_le_of_extends hnt.1 step.tables.1 step.names
  -- A reader of the input's own environment moves to the grown one.
  have own : ∀ ctx, PoolEligible inp inp.env ctx → tag.generation = ctx.generation →
      tag = ctx ∧ ∃ (jobRows : U32 → Option env.Decl) (G : Ghost),
        (ev' = ev' → jobRows = rows) ∧ KnownOK ev' ctx ctx.known ∧ EnvOK inp.t ev' ctx jobRows ∧
        StoreInv (staticWorld inp.t ev' ctx ctx.known) G s ev' ∧ (∀ lid, G.locals s.context.val lid = none) := by
    intro ctx elig same
    obtain ⟨tagEq, jr, G, hr, known, env, inv, empty⟩ := readers inp.env ctx elig same
    have jrEq : jr = rows := hr rfl
    subst jrEq
    have dead' : ctx.live = false := tagEq ▸ dead
    have env' : EnvOK inp.t ev' ctx jr := env.intern step.kept step.grow step.keep step.cells
    have hX := staticWorld_extends_grow (kn := ctx.known) dead' env env' (ArenaExtends.refl _) (ArenaExtends.refl _)
      step.names step.keys (fun _ _ h => h)
    refine ⟨tagEq, jr, G, fun _ => rfl, fun slot text hm => ?_, env', ?_, empty⟩
    · rw [resolve_dead inp.env ev' ctx text dead']
      exact known slot text hm
    · refine storeInv_of_rows_extend (inv.mono_world hX fun n op hn hnew => ?_) env env' (fun _ _ h => h)
      obtain ⟨x, hx⟩ := arenaCell_of_lt env.namesWF (named n hn)
      exact (staticWorld_natOp_of_cell env.namesWF env'.namesWF ((step.names _ _ hx).trans hx.symm)).symm.trans hnew
  refine .inr ⟨tag, gen, dead, bound, hold h, fun n hn => Nat.lt_of_lt_of_le (named n hn) hlen, ?_⟩
  intro reader ctx elig same
  cases elig with
  | captured hr => exact own _ (.captured hr) same
  | queued m => exact own _ (.queued m) same
  | batch i m =>
    obtain ⟨tagEq, jr, G, _, known, env, inv, empty⟩ := readers _ _ (.batch i m) same
    refine ⟨tagEq, jr, G, fun heq => ?_, known, env, inv, empty⟩
    exact EnvRows.unique hrows env.table (by rw [heq]; exact step.kept.1)

theorem BatchReach.ofNames {H : HistoryCut} {Q : List SubmittedRecord} {b : DispatchGhost} {mid : List JobSlot}
    (h : BatchReach H Q inp b mid) (step : NamesStep inp.env ev') (pre : NamesPrefix inp.env ev') :
    BatchReach H Q { inp with env := ev' } b mid :=
  { h with
    names := ⟨h.names.1.trans pre.1, h.names.2.trans pre.2⟩
    kept := fun k d hd => by
      change lookupDeclInMap ev'.decls k = _
      rw [lookupDeclInMap, step.kept.1]
      exact h.kept k d hd }

theorem FinishReady.ofNames (h : FinishReady inp) (step : NamesStep inp.env ev') (pre : NamesPrefix inp.env ev') :
    FinishReady { inp with env := ev' } := by
  rcases h with h | ⟨H₀, Q₀, mid₀, b, hb⟩
  · exact .inl h
  · exact .inr ⟨H₀, Q₀, mid₀, b, hb.ofNames step pre⟩

theorem JobOf.ofNames {H : HistoryCut} {Q : List SubmittedRecord} {rows : U32 → Option env.Decl} {s : JobSlot}
    (h : JobOf H Q inp rows s) (hcr : CutReach H Q inp) (step : NamesStep inp.env ev') (hnt : NameTablesOK inp.env) :
    JobOf H Q { inp with env := ev' } rows s := by
  have dead := h.dead.1
  refine
    { h with
      known := fun i text o ht ho => by
        rw [resolve_dead inp.env ev' _ text dead]
        exact h.known i text o ht ho
      env := h.env.intern step.kept step.grow step.keep step.cells
      spell := fun text hst n => ?_ }
  change synthetic.resolve ev' s.job.context text = _ ↔ arenaCell ev'.names n.val = some text ∧ _
  rw [resolve_dead inp.env ev' _ text dead, h.spell text hst n]
  constructor
  · rintro ⟨cell, hr⟩
    exact ⟨step.names _ _ cell, hr⟩
  · rintro ⟨cell, r, hr, hdec⟩
    refine ⟨?_, r, hr, hdec⟩
    have hk := keyDenotes_of_decode (decodeName_mono index (h.preCells hcr) hdec)
    obtain ⟨k, hkc⟩ := nameKeyDenotes_cell hk
    have hlt : n.val < arenaLen inp.env.names := by
      rw [hnt.2.2.1]
      exact arenaCell_some_lt hnt.2.1 hkc
    obtain ⟨x, hx⟩ := arenaCell_of_lt hnt.1 hlt
    rw [step.names _ _ hx] at cell
    rw [hx, cell]

theorem InputReady.ofNames {fullInd : Bool} {ij : InputJournal} {d : ReachData}
    (h : InputReady fullInd ij inp d) (core : InputCore inp d.rows d.frames.length) (step : NamesStep inp.env ev')
    (literals : LiteralAdmission { inp with env := ev' }) (cached : CachedContextOK { inp with env := ev' }) :
    InputReady fullInd ij { inp with env := ev' } d := by
  have hnt := core.keys.tables
  have pre : NamesPrefix inp.env ev' :=
    ⟨arenaVals_prefix_of_extends hnt.1 step.tables.1 step.names,
      arenaVals_prefix_of_extends hnt.2.1 step.tables.2.1 step.keys⟩
  have rk : RowsKept inp.env ev' := fun _ d hd => ⟨d, by rw [lookupDeclInMap, step.kept.1]; exact hd, RowKept.refl d⟩
  have holder : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK inp.t inp.env k vs → HolderOK inp.t ev' k vs :=
    fun hh => HolderOK.grow hh (ArenaExtends.refl _) (ArenaExtends.refl _) (IndexExtends.of_extends step.keys)
      (IndexExtends.of_extends step.names) rk
  have live' : EnvOK inp.t ev' synthetic.Context.LIVE d.rows := h.live.intern step.kept step.grow step.keep step.cells
  have hcur := core.views.current
  refine
    { h with
      cut := { h.cut with cells := fun r hr => Layered.Session.CellsLe.trans' (h.cut.cells r hr) (capture_names step.keys) }
      live := live'
      phys := by
        obtain ⟨⟨⟨tn, tl, tx⟩, rec, owner, dc⟩, clique⟩ := h.phys
        refine ⟨⟨⟨tn.mono fun _ hn => NameOK.mono step.keys hn, tl, tx⟩, rec, owner,
          DepClosed.grow dc core.store (ArenaExtends.refl _) (fun n hn => ?_) rfl rfl rfl⟩, clique⟩
        unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
          parse.views.ModuleViews.visible at hn ⊢
        simp only [hcur, bind_ok, ↓reduceIte] at hn ⊢
        obtain ⟨dd, hd⟩ := hn
        exact ⟨dd, (env_get_rows live'.table n dd).mpr ((env_get_rows h.live.table n dd).mp hd)⟩
      literals := literals
      cached := cached
      jobOf := fun s hs => (h.jobOf s hs).ofNames h.cut step hnt
      batch := ?_
      pool := fun s hs => StorePoolEntryOK.ofNames step hnt core.rows (h.pool s hs)
      returned := fun dd hd s lr pan cov hw => StorePoolEntryOK.ofNames step hnt core.rows (h.returned dd hd s lr pan cov hw)
      checks := ⟨h.checks.1, holder h.checks.2⟩
      baseHolder := holder h.baseHolder }
  have hb := h.batch
  revert hb
  cases d.batch with
  | none => exact id
  | some b => exact fun hb => hb.ofNames step pre

/-- A call that only interns names keeps what the input carries. -/
theorem InputReach.ofNames {fullInd : Bool} {p : RustPrefix} {ij : InputJournal} {d : ReachData}
    (h : InputReach fullInd p ij inp d) (core' : InputCore { inp with env := ev' } d.rows d.frames.length)
    (step : NamesStep inp.env ev')
    (literals : inp.transaction_failed = false → LiteralAdmission { inp with env := ev' })
    (cached : inp.transaction_failed = false → CachedContextOK { inp with env := ev' }) :
    InputReach fullInd p ij { inp with env := ev' } d :=
  have hnt := h.core.keys.tables
  have pre : NamesPrefix inp.env ev' :=
    ⟨arenaVals_prefix_of_extends hnt.1 step.tables.1 step.names,
      arenaVals_prefix_of_extends hnt.2.1 step.tables.2.1 step.keys⟩
  { h with
    core := core'
    finish := h.finish.ofNames step pre
    journaled := step.journaled _ h.journaled
    ready := fun hok => (h.ready hok).ofNames h.core step (literals hok) (cached hok) }

theorem utf8_of_string (text : String) (fits : text.toUTF8.size ≤ Usize.max) :
    strToUTF8? (stringToStr text fits) = some text := by
  apply Layered.Session.strToUTF8_of_bytes
  simp only [stringToStr, Layered.Session.bv, Layered.Session.sbv, Slice.from_val,
    List.map_map, String.toUTF8_eq_toByteArray, Layered.Check.byteArray_toList]
  exact List.map_congr_left (fun _ _ => rfl)

theorem SessionReach.strName {fullInd : Bool} {p : RustPrefix} {iid : InputId} {pfx : U32} {s : String}
    {pre post : HostState} {ret : U32} {obs : HostObs (.strName iid pfx s)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.strName iid pfx s, pre, ret, post, obs⟩)
    (hlive : LiveEvent ⟨.strName iid pfx s, pre, ret, post, obs⟩)
    (cached : ∀ {inp inp' : parse.Input} {r : U32} {hs : s.toUTF8.size ≤ Usize.max} {ctx : synthetic.Context}
      {rows : U32 → Option env.Decl}, NameTablesOK inp.env → inp.env.name_map.flat = none →
      EnvOK inp.t inp.env ctx rows → mapLen inp.views.«local» = Result.ok 0#usize → CachedContextOK inp →
      parse.Input.str_name inp pfx (stringToStr s hs) = Result.ok (r, inp') → CachedContextOK inp') :
    SessionReach fullInd (p ++ [⟨.strName iid pfx s, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hs, hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hn, hinp'⟩ := input_str_name_call hcall
  have hf : inp'.transaction_failed = inp.transaction_failed := by rw [hinp']
  have hsame : MapSame inp inp' := fun k => by rw [(intern_name_kept hn).1]
  have hadv := advance_eq (journal p) ⟨.strName iid pfx s, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  have hpfx : pfx.val < arenaLen inp.env.name_keys := by
    obtain ⟨inp0, h0, hl, -⟩ := hlive
    rw [hpre] at h0
    cases h0
    exact hl
  have core' : InputCore inp' d.rows d.frames.length := InputCore.strName hd.core hpfx ⟨s, utf8_of_string s hs⟩ hcall
  have hd' : InputReach fullInd (p ++ [⟨.strName iid pfx s, pre, ret, post, obs⟩])
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' d := by
    have reach := (hd.ofNames (ev' := inp'.env) (hinp' ▸ core') (NamesStep.intern hd.core.keys.tables hn)
      (fun hok => hinp' ▸ (str_name_declsClosed hd.core.keys.tables hd.core.store (hd.ready hok).live (hd.declsClosed hc hok)
        (hd.ready hok).phys.1.2.2.2 (hd.ready hok).literals hcall).2.2)
      (fun hok => hinp' ▸ cached hd.core.keys.tables hd.core.unpacked.2.2.2.2.2.2.1 (hd.ready hok).live
        hd.core.views.localMap.1 (hd.ready hok).cached hcall)).append [⟨.strName iid pfx s, pre, ret, post, obs⟩]
    rw [← hinp'] at reach
    exact reach.setJournal _ _
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU hd'
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

theorem SessionReach.numName {fullInd : Bool} {p : RustPrefix} {iid : InputId} {pfx : U32} {k : num_bigint.biguint.BigUint}
    {pre post : HostState} {ret : U32} {obs : HostObs (.numName iid pfx k)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.numName iid pfx k, pre, ret, post, obs⟩)
    (hlive : LiveEvent ⟨.numName iid pfx k, pre, ret, post, obs⟩)
    (cached : ∀ {inp inp' : parse.Input} {r : U32} {ctx : synthetic.Context}
      {rows : U32 → Option env.Decl}, NameTablesOK inp.env → inp.env.name_map.flat = none →
      EnvOK inp.t inp.env ctx rows → mapLen inp.views.«local» = Result.ok 0#usize → CachedContextOK inp →
      parse.Input.num_name inp pfx k = Result.ok (r, inp') → CachedContextOK inp') :
    SessionReach fullInd (p ++ [⟨.numName iid pfx k, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hn, hinp'⟩ := input_num_name_call hcall
  have hf : inp'.transaction_failed = inp.transaction_failed := by rw [hinp']
  have hsame : MapSame inp inp' := fun k => by rw [(intern_name_kept hn).1]
  have hadv := advance_eq (journal p) ⟨.numName iid pfx k, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  have hpfx : pfx.val < arenaLen inp.env.name_keys := by
    obtain ⟨inp0, h0, hl⟩ := hlive
    rw [hpre] at h0
    cases h0
    exact hl
  have core' : InputCore inp' d.rows d.frames.length := InputCore.numName hd.core hpfx hcall
  have hd' : InputReach fullInd (p ++ [⟨.numName iid pfx k, pre, ret, post, obs⟩])
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' d := by
    have reach := (hd.ofNames (ev' := inp'.env) (hinp' ▸ core') (NamesStep.intern hd.core.keys.tables hn)
      (fun hok => hinp' ▸ (num_name_declsClosed hd.core.keys.tables hd.core.store (hd.ready hok).live (hd.declsClosed hc hok)
        (hd.ready hok).phys.1.2.2.2 (hd.ready hok).literals hcall).2.2)
      (fun hok => hinp' ▸ cached hd.core.keys.tables hd.core.unpacked.2.2.2.2.2.2.1 (hd.ready hok).live
        hd.core.views.localMap.1 (hd.ready hok).cached hcall)).append [⟨.numName iid pfx k, pre, ret, post, obs⟩]
    rw [← hinp'] at reach
    exact reach.setJournal _ _
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU hd'
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Layered.Session
