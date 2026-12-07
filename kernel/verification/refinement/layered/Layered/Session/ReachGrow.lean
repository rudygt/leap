import Layered.Session.ReachStep
import Layered.Session.FlushReady
import Layered.Session.ReadyRows
import Layered.Check.PoolGrowth
import Layered.Check.NdjsonBuilders
import Layered.Check.ValidateAllDeps

/-!
# A reachable input across growth of its terms

A call that only grows an input's terms (the level and node builders) keeps everything a reachable input carries, given
the new input's physical core, its literal admission and its cached context: the cut's rows stay cells of the input,
every environment invariant, queued job, dispatched batch and pooled store moves along the larger arenas, and the frames'
terms stay prefixes of the input's.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

variable {inp : parse.Input} {t' : term.Terms}

theorem TermsPrefix.trans {a b c : term.Terms} (h1 : TermsPrefix a b) (h2 : TermsPrefix b c) : TermsPrefix a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- A chain of prefixes ending at `a` still is one when its last element grows. -/
theorem chain_grow {l : List term.Terms} {a b : term.Terms} (h : (l ++ [a]).Pairwise TermsPrefix)
    (hab : TermsPrefix a b) : (l ++ [b]).Pairwise TermsPrefix := by
  rw [List.pairwise_append] at h ⊢
  refine ⟨h.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  rw [List.mem_singleton] at hy
  subst hy
  exact (h.2.2 x hx a (List.mem_singleton_self a)).trans hab

theorem capture_grow (hxN : ArenaExtends inp.t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends inp.t.u.levels t'.u.levels) :
    CellsLe (av (captureArenas inp)) (av (captureArenas { inp with t := t' })) := by
  refine ⟨fun i x h => ?_, fun i x h => ?_, fun i x h => h⟩
  · simp only [av, captureArenas, Option.map_eq_some_iff] at h ⊢
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hxN _ _ hy, rfl⟩
  · simp only [av, captureArenas, Option.map_eq_some_iff] at h ⊢
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hxL _ _ hy, rfl⟩

theorem StorePoolEntryOK.ofTerms {rows : U32 → Option env.Decl} {s : nbe.Store}
    (hxN : ArenaExtends inp.t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends inp.t.u.levels t'.u.levels)
    (hlw : InMemoryArenaWF inp.t.u.levels) (hlw' : InMemoryArenaWF t'.u.levels)
    (entry : StorePoolEntryOK inp rows s) : StorePoolEntryOK { inp with t := t' } rows s := by
  have rk : RowsKept inp.env inp.env := fun _ d hd => ⟨d, hd, RowKept.refl d⟩
  have hold : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK inp.t inp.env k vs → HolderOK t' inp.env k vs :=
    fun h => HolderOK.grow h hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) rk
  rcases entry with ⟨gen, h, vals⟩ | ⟨tag, gen, dead, bound, h, named, readers⟩
  · exact .inl ⟨gen, hold h, vals⟩
  refine .inr ⟨tag, gen, dead, bound, hold h, named, ?_⟩
  intro reader ctx elig same
  have elig0 : PoolEligible inp reader ctx := by
    cases elig with
    | captured h => exact .captured h
    | queued m => exact .queued m
    | batch i m => exact .batch i m
  obtain ⟨tagEq, jr, G, hrows, known, env, inv, empty⟩ := readers reader ctx elig0 same
  have dead' : ctx.live = false := tagEq ▸ dead
  have env' : EnvOK t' reader ctx jr := env.grow hxN hlw hlw' hxL
  have hX := staticWorld_extends_grow (kn := ctx.known) dead' env env' hxN hxL (ArenaExtends.refl _)
    (ArenaExtends.refl _) (fun _ _ h => h)
  refine ⟨tagEq, jr, G, hrows, known, env', inv.mono_world hX fun n op _ hop => ?_, empty⟩
  exact (staticWorld_natOp_of_cell (t0 := inp.t) (t1 := t') (ctx0 := ctx) (ctx1 := ctx) (kn0 := ctx.known)
    (kn1 := ctx.known) env.namesWF env.namesWF rfl).symm.trans hop

theorem BatchReach.ofTerms {H : HistoryCut} {Q : List SubmittedRecord} {b : DispatchGhost} {mid : List JobSlot}
    (h : BatchReach H Q inp b mid) (grow : TermsPrefix inp.t t') : BatchReach H Q { inp with t := t' } b mid :=
  { h with terms := h.terms.trans grow }

theorem FinishReady.ofTerms (h : FinishReady inp) (grow : TermsPrefix inp.t t') :
    FinishReady { inp with t := t' } := by
  rcases h with h | ⟨H₀, Q₀, mid₀, b, hb⟩
  · exact .inl h
  · exact .inr ⟨H₀, Q₀, mid₀, b, hb.ofTerms grow⟩

theorem JobOf.ofTerms {H : HistoryCut} {Q : List SubmittedRecord} {rows : U32 → Option env.Decl} {s : JobSlot}
    (h : JobOf H Q inp rows s) (hxN : ArenaExtends inp.t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends inp.t.u.levels t'.u.levels) (hlw : InMemoryArenaWF inp.t.u.levels)
    (hlw' : InMemoryArenaWF t'.u.levels) : JobOf H Q { inp with t := t' } rows s :=
  { h with
    env := h.env.grow hxN hlw hlw' hxL
    closed := jobClosed_grow h.closed hxN }

theorem InputReady.ofTerms {fullInd : Bool} {ij : InputJournal} {d : ReachData}
    (h : InputReady fullInd ij inp d) (core : InputCore inp d.rows d.frames.length)
    (core' : InputCore { inp with t := t' } d.rows d.frames.length)
    (grow : TermsPrefix inp.t t') (hxN : ArenaExtends inp.t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends inp.t.u.levels t'.u.levels)
    (literals : LiteralAdmission { inp with t := t' }) :
    InputReady fullInd ij { inp with t := t' } d := by
  have hlw := core.levels.mem
  have hlw' := core'.levels.mem
  have rk : RowsKept inp.env inp.env := fun _ d hd => ⟨d, hd, RowKept.refl d⟩
  refine
    { h with
      cut := { h.cut with cells := fun r hr => Layered.Session.CellsLe.trans' (h.cut.cells r hr) (capture_grow hxN hxL) }
      live := h.live.grow hxN hlw hlw' hxL
      phys := by
        obtain ⟨⟨⟨tn, tl, tx⟩, rec, owner, dc⟩, clique⟩ := h.phys
        exact ⟨⟨⟨tn, tl.mono fun _ ⟨u, hc⟩ => ⟨u, hxL _ _ hc⟩,
          tx.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩⟩, rec, owner,
          DepClosed.grow dc core.store hxN (fun _ hn => hn) rfl rfl rfl⟩, clique⟩
      literals := literals
      cached := h.cached
      jobOf := fun s hs => (h.jobOf s hs).ofTerms hxN hxL hlw hlw'
      batch := ?_
      pool := fun s hs => StorePoolEntryOK.ofTerms hxN hxL hlw hlw' (h.pool s hs)
      returned := fun dd hd s lr pan cov hw => StorePoolEntryOK.ofTerms hxN hxL hlw hlw' (h.returned dd hd s lr pan cov hw)
      checks := ⟨h.checks.1, HolderOK.grow h.checks.2 hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) rk⟩
      baseHolder := HolderOK.grow h.baseHolder hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) rk }
  have hb := h.batch
  revert hb
  cases d.batch with
  | none => exact id
  | some b => exact fun hb => hb.ofTerms grow

/-- A call that only grows an input's terms keeps what the input carries. -/
theorem InputReach.ofTerms {fullInd : Bool} {p : RustPrefix} {ij : InputJournal} {d : ReachData}
    (h : InputReach fullInd p ij inp d) (core' : InputCore { inp with t := t' } d.rows d.frames.length)
    (grow : TermsPrefix inp.t t') (hxN : ArenaExtends inp.t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends inp.t.u.levels t'.u.levels)
    (literals : inp.transaction_failed = false → LiteralAdmission { inp with t := t' }) :
    InputReach fullInd p ij { inp with t := t' } d :=
  { h with
    core := core'
    finish := h.finish.ofTerms grow
    chain := chain_grow h.chain grow
    ready := fun hok => (h.ready hok).ofTerms h.core core' grow hxN hxL (literals hok) }

theorem _root_.Layered.Check.ArenaGrowth.valsPrefix {α : Type} {a b : verified_arena.Arena α} (h : ArenaGrowth a b) :
    arenaVals a <+: arenaVals b := by
  unfold arenaVals
  rw [h.base]
  exact List.prefix_append_right_inj _ |>.mpr h.tail

theorem _root_.Layered.Check.TermArenaGrowth.termsPrefix {a b : term.Terms} (h : TermArenaGrowth a b) : TermsPrefix a b :=
  ⟨h.nodes.valsPrefix, h.metas.valsPrefix, h.levels.valsPrefix⟩

/-- A call whose terms grow by appending keeps what the input carries. -/
theorem InputReach.ofGrowth {fullInd : Bool} {p : RustPrefix} {ij : InputJournal} {d : ReachData}
    (h : InputReach fullInd p ij inp d) (core' : InputCore { inp with t := t' } d.rows d.frames.length)
    (g : TermArenaGrowth inp.t t') (literals : inp.transaction_failed = false → LiteralAdmission { inp with t := t' }) :
    InputReach fullInd p ij { inp with t := t' } d :=
  h.ofTerms core' g.termsPrefix (g.nodes.cells h.core.store.terms.nodesWF core'.store.terms.nodesWF)
    (g.levels.cells h.core.levels.mem core'.levels.mem) literals

end Layered.Session
