import Layered.Session.Transactions
import Layered.Session.Import
import Layered.Check.FlushFrames
import Layered.Check.CallFacts

/-!
# The physical core across a flush

A flush settles the pending batch, dispatches the queued jobs and settles them again. Settling and dispatching retire, freeze and fork the term arenas without changing a cell, check against a snapshot of the environment that is retired with the batch, and write only the terms, the environment's snapshot leases, the queues, the store pool and the poison bit: the views, the root flag and the fingerprint caches are untouched. The verdict's diagnostic is then imported into the settled terms, which keeps the core as well.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Terms -/

/-- New terms with every node and level cell of the input's terms and the same arena backings keep the core. -/
theorem InputCore.terms {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {t' : term.Terms}
    (hc : InputCore inp rows k) (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels)
    (hinst : InstOK t') (hcN : ∀ i, termCell t'.scope i = termCell inp.t.scope i)
    (hcL : ∀ i, arenaCell t'.u.levels i = arenaCell inp.t.u.levels i)
    (hback : TermsBackingKept inp.t t') :
    InputCore { inp with t := t' } rows k := by
  sorry

theorem terms_retire_map_flat {t t' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.retire t lease = Result.ok t') : t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.retire at h
  obtain ⟨s, _, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.retire at hu
  obtain ⟨a, _, hu⟩ := bind_eq_ok hu
  obtain ⟨i, hi, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  unfold verified_interner.Interner.retire at hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  rfl

theorem terms_fork_leased_map_flat {t child parent' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    parent'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.fork_leased at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨u, lv, mp⟩, u1⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  unfold term.Universes.fork_leased at hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨m, ml⟩, i⟩, hi, hu⟩ := bind_eq_ok hu
  cases (Prod.mk.inj (Result.ok_injective hu)).2
  unfold verified_interner.Interner.fork_leased at hi
  iterate 7 (obtain ⟨_, _, hi⟩ := bind_eq_ok hi)
  cases (Prod.mk.inj (Result.ok_injective hi)).2
  rfl

/-! ### The settlement loop -/

/-- Every returned run of the settlement loop retires leases only: the terms keep every cell, their well-formedness and the level-interner base, whatever the workers returned. -/
theorem settle_loop_terms (batch : parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (inp : parse.Input) (seen : alloc.vec.Vec Bool)
      (count : Usize) (coverage : Bool) (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (out : parse.Input × alloc.vec.Vec Bool × Usize × Bool ×
        Option (Usize × (error_ast.Error error.Diagnostic)) × Option (Usize × (error_ast.Error error.Diagnostic))),
      StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      parse.Input.settle_batch_loop iter inp batch seen count coverage earliest panic1 = Result.ok out →
      out.1 = { inp with t := out.1.t, large_checking_release := out.1.large_checking_release, stores := out.1.stores } ∧
      StoreOK out.1.t.u.levels out.1.t.scope ∧ LevelArenaWF out.1.t.u.levels ∧ InstOK out.1.t ∧
      (∀ k, termCell out.1.t.scope k = termCell inp.t.scope k) ∧
      (∀ k, arenaCell out.1.t.u.levels k = arenaCell inp.t.u.levels k) ∧
      TermsBackingKept inp.t out.1.t := by
  sorry

/-! ### Steps of a settlement -/

/-- `b` keeps what the core reads of `a`: the views, root flag and fingerprint caches, every term cell with the terms' well-formedness and arena backings, and an agreeing environment with the same checking cache, compact interner and name arenas with the same backing. -/
structure SettleFrame (a b : parse.Input) : Prop where
  views : b.views = a.views
  root : b.root = a.root
  fingerprints : b.fingerprints = a.fingerprints
  store : StoreOK b.t.u.levels b.t.scope
  levels : LevelArenaWF b.t.u.levels
  inst : InstOK b.t
  nodes : ∀ k, termCell b.t.scope k = termCell a.t.scope k
  levelCells : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k
  termsBacking : TermsBackingKept a.t b.t
  env : EnvAgrees b.env a.env
  cache : b.env.checking_cache = a.env.checking_cache
  compact : b.env.compact_name_intern = a.env.compact_name_intern
  namesWF : ArenaWF b.env.names
  keysWF : ArenaWF b.env.name_keys
  backing : b.env.names.base.flat.isNone = a.env.names.base.flat.isNone ∧
    b.env.name_keys.base.flat.isNone = a.env.name_keys.base.flat.isNone

theorem SettleFrame.trans {a b c : parse.Input} (h₁ : SettleFrame a b) (h₂ : SettleFrame b c) : SettleFrame a c := by
  sorry

/-- The core moves along a settlement frame. -/
theorem InputCore.settle {a b : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore a rows k) (hf : SettleFrame a b) : InputCore b rows k := by
  have h1 := hc.envAgree hf.env (.inr hf.cache) hf.namesWF hf.keysWF hf.backing hf.compact
  have h2 := h1.terms (t' := b.t) hf.store hf.levels hf.inst hf.nodes hf.levelCells hf.termsBacking
  exact h2.congr rfl rfl hf.views hf.root hf.fingerprints

/-- A settlement step that rewrites only terms with the same cells, well-formedness and arena backings, or fields the core does not read. -/
theorem SettleFrame.ofTerms {a : parse.Input} (hnt : FlushNameTablesOK a.env) {b : parse.Input}
    (hv : b.views = a.views) (hr : b.root = a.root) (hfp : b.fingerprints = a.fingerprints) (he : b.env = a.env)
    (hok' : StoreOK b.t.u.levels b.t.scope) (hlw' : LevelArenaWF b.t.u.levels) (hinst' : InstOK b.t)
    (hcN : ∀ k, termCell b.t.scope k = termCell a.t.scope k)
    (hcL : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k)
    (hback : TermsBackingKept a.t b.t) : SettleFrame a b := by
  sorry

/-- Retiring the batch's environment snapshot is a settlement step. -/
theorem release_batch_frame {a b : parse.Input} {batch : parse.Batch}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.release_batch a batch = Result.ok b) :
    SettleFrame a b ∧ FlushNameTablesOK b.env := by
  sorry

/-- Rechecking a reordered batch on a forked copy of the frozen terms is a settlement step. -/
theorem recheck_frame (hArc : ArcGetMutLaw) {a b : parse.Input} {batch : parse.Batch} {seen : Slice Bool}
    {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.recheck a batch seen before = Result.ok (o, b)) :
    SettleFrame a b ∧ b.env = a.env := by
  sorry

/-- Every returned settlement is a settlement step followed by the import of its verdict's diagnostic into the settled terms. -/
theorem settle_batch_pre (hArc : ArcGetMutLaw) {a out : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.settle_batch a dispatched batch = Result.ok (r, out)) :
    ∃ (mid : parse.Input) (verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      SettleFrame a mid ∧ FlushNameTablesOK mid.env ∧
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 verdict mid.t =
        Result.ok (r, out.t) ∧
      out = { mid with t := out.t } := by
  sorry

theorem FlushNameTablesOK.agree {ev ev' : env.Environment} (h : FlushNameTablesOK ev) (hE : EnvAgrees ev' ev)
    (hwN' : ArenaWF ev'.names) (hwK' : ArenaWF ev'.name_keys) : FlushNameTablesOK ev' := by
  obtain ⟨hwN, hwK, hlen, hk0, hn0, hname, hdisp⟩ := h
  have hcN := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  refine ⟨hwN', hwK', ?_, ?_, ?_, fun q n hq => ?_, fun i k hi hk => ?_⟩
  · rw [arenaLen_agree hwN hwN' hE.2.2.2.2.2.2.1, arenaLen_agree hwK hwK' hE.2.2.2.2.2.2.2, hlen]
  · rw [hcK]; exact hk0
  · rw [hcN]; exact hn0
  · rw [nameGet_agree hE] at hq; rw [hcN]; exact hname q n hq
  · rw [hcK] at hk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi hk
    exact ⟨d, by rw [keyDisplay_agree hwN hwN' hE.2.2.2.2.2.2.1]; exact hd, by rw [hcN]; exact hc⟩

/-! ### Dispatch -/

/-- Joining the workers of an abandoned dispatch retires their leases only. -/
theorem join_abandoned_loop_frame :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (a b : parse.Input),
      StoreOK a.t.u.levels a.t.scope → LevelArenaWF a.t.u.levels → InstOK a.t → FlushNameTablesOK a.env →
      parse.Input.join_abandoned_loop iter a = Result.ok b → SettleFrame a b := by
  sorry

/-- Dispatching workers forks the terms for each one and, when a spawn fails, joins those already running: on either verdict a settlement step. -/
theorem dispatch_loop_frame {T1 : Type}
    (iM : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) parse.Work) :
    ∀ (it : core.ops.range.Range Usize) (a b : parse.Input) (wk : T1) (d : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String),
      StoreOK a.t.u.levels a.t.scope → LevelArenaWF a.t.u.levels → InstOK a.t → FlushNameTablesOK a.env →
      parse.Input.dispatch_loop iM it a wk d = Result.ok (r, b) → SettleFrame a b := by
  sorry

/-- Dispatching the queued jobs as a batch is a settlement step on either verdict. -/
theorem dispatch_batch_frame (hArc : ArcGetMutLaw) {a b : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch) (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.dispatch_batch a budgets useNsLex = Result.ok (r, b)) :
    SettleFrame a b ∧ FlushNameTablesOK b.env := by
  sorry

/-! ### Checking the queued jobs and flush -/

/-- The core after every returned check of the queued jobs: dispatch and settlement are settlement steps, and the
settlement's verdict imports its diagnostic into the settled terms. -/
theorem InputCore.check_queued (hArc : ArcGetMutLaw) {a out : parse.Input} {budgets : Usize × Usize}
    {useNsLex : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.check_queued_with_order a budgets useNsLex = Result.ok (r, out)) : InputCore out rows k := by
  sorry

/-- The core after every returned flush. -/
theorem InputCore.flush (hArc : ArcGetMutLaw) {a out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.flush a = Result.ok (r, out)) : InputCore out rows k :=
  input_flush_preserves (fun s => InputCore s rows k)
    (fun ha hq => ha.check_queued hArc hq)
    (fun ha _ => ha.congr rfl rfl rfl rfl rfl) hc h

end Layered.Session
