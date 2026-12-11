import Layered.Check.PooledVerdicts

/-!
# The query loop (`parse/query.rs`)

`Input::query` flushes, checks the string literals of its operands, seeds a store with the pooled native receipts of the live context and runs passes of a checker over the live context with native operations on demand. A pass that requests a native operation authorizes it, records the verdict and starts again over the returned terms; the pass that requests nothing gives the answer.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- The checker of a query pass at terms `t` and store `s`: a checker over the live context with native operations on demand. -/
def QueryChecker (ev : env.Environment) (params : alloc.vec.Vec U32) (t : term.Terms) (s : nbe.Store)
    (ck : check.Checker) : Prop :=
  ∃ v ck0, alloc.vec.CloneVec.clone core.clone.CloneU32 params = Result.ok v ∧
    check.Checker.new t ev synthetic.Context.LIVE s v = Result.ok ck0 ∧
    ck = { ck0 with en := { ck0.en with native := .OnDemand } }

/-- A query pass answers `r` with checker `ck'`, which requests `wanted`. -/
def QueryPass (ev : env.Environment) (params : alloc.vec.Vec U32) (q : parse.query.Query) (n : Usize)
    (t : term.Terms) (s : nbe.Store) (ck : check.Checker)
    (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)) (ck' : check.Checker)
    (wanted : Option U32) : Prop :=
  QueryChecker ev params t s ck ∧ parse.query.answer ck q n = Result.ok (r, ck') ∧ ck'.en.wanted = wanted

/-- The passes of a query from terms `t` and store `s` to the terms and store of its last pass. Each retry starts with the terms and verdict map returned by its authorization. -/
inductive QueryPasses (ev : env.Environment) (params : alloc.vec.Vec U32) (q : parse.query.Query) (n : Usize) :
    term.Terms → nbe.Store → term.Terms × nbe.Store → Prop
  | done {t s} : QueryPasses ev params q n t s (t, s)
  | retry {t s ck r ck' op b t2 hm out} :
      QueryPass ev params q n t s ck r ck' (some op) →
      native.authorized ck'.en.t ev synthetic.Context.LIVE ck'.en.s.native op = Result.ok (b, t2, hm) →
      QueryPasses ev params q n t2 { ck'.en.s with native := hm } out →
      QueryPasses ev params q n t s out

/-- The query's guards: its flush, then the no-free and string-literal checks of each operand, the left one first. -/
def QueryStart (inp : parse.Input) (q : parse.query.Query) (ready : parse.Input) (store : nbe.Store) : Prop :=
  ∃ flushed known hm, inp.flush = Result.ok (.Ok (), flushed) ∧
    (match q with
     | .Whnf e | .Infer e =>
         scope_backend.Storage.has_free_at flushed.t.scope e = Result.ok false ∧
         flushed.check_string_literals e = Result.ok (.Ok (), ready)
     | .DefEq a b =>
         scope_backend.Storage.has_free_at flushed.t.scope a = Result.ok false ∧
         scope_backend.Storage.has_free_at flushed.t.scope b = Result.ok false ∧
         ∃ mid, flushed.check_string_literals a = Result.ok (.Ok (), mid) ∧
           mid.check_string_literals b = Result.ok (.Ok (), ready)) ∧
    ready.live_known = Result.ok known ∧ ready.pooled_verdicts known = Result.ok hm ∧
    nbe.Store.with_verdicts known hm = Result.ok store

/-- The loop runs passes until one requests nothing, and returns that pass's answer with its terms. -/
theorem query_loop_passes (params : alloc.vec.Vec U32) (q : parse.query.Query) (n : Usize) :
    ∀ self store r out, parse.query.Input.query_loop0_loop0 self params q n store = Result.ok (r, out) →
      ∃ t s ck ck', QueryPasses self.env params q n self.t store (t, s) ∧
        QueryPass self.env params q n t s ck r ck' none ∧ out = { self with t := ck'.en.t } := by
  partial_induct parse.query.Input.query_loop0_loop0
  intro loop ih self store r out run
  obtain ⟨⟨t, td⟩, ht, run⟩ := bind_eq_ok run
  have htt : t = self.t := by
    unfold core.mem.take at ht
    obtain ⟨d, -, ht⟩ := bind_eq_ok ht
    exact (Prod.mk.inj (Result.ok_injective ht)).1.symm
  subst htt
  obtain ⟨v, hv, run⟩ := bind_eq_ok run
  obtain ⟨ck0, hck, run⟩ := bind_eq_ok run
  obtain ⟨e, he, run⟩ := bind_eq_ok run
  unfold nbe.Engine.native_on_demand at he
  cases Result.ok_injective he
  obtain ⟨⟨r1, ck1⟩, hans, run⟩ := bind_eq_ok run
  obtain ⟨wanted, hw, run⟩ := bind_eq_ok run
  unfold nbe.Engine.impl.wanted at hw
  cases Result.ok_injective hw
  obtain ⟨⟨t1, s1⟩, hparts, run⟩ := bind_eq_ok run
  unfold check.Checker.into_parts nbe.Engine.into_parts at hparts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hparts)
  have chk : QueryChecker self.env params self.t store { ck0 with en := { ck0.en with native := .OnDemand } } :=
    ⟨v, ck0, hv, hck, rfl⟩
  cases hwant : ck1.en.wanted with
  | none =>
    rw [hwant] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨_, _, _, ck1, .done, ⟨chk, hans, hwant⟩, rfl⟩
  | some op =>
    rw [hwant] at run
    obtain ⟨⟨hm, back⟩, hvs, run⟩ := bind_eq_ok run
    unfold nbe.Store.verdicts at hvs
    cases Result.ok_injective hvs
    obtain ⟨⟨b, t2, hm1⟩, hauth, run⟩ := bind_eq_ok run
    obtain ⟨t', s', ck', ck'', passes, last, hout⟩ := ih _ _ _ _ run
    exact ⟨t', s', ck', ck'', .retry ⟨chk, hans, hwant⟩ hauth passes, last, hout⟩

/-- A returning query passes its guards, runs zero or more authorization rounds and answers from the pass of its final round. -/
theorem query_last_pass {inp out : parse.Input} {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {answer : parse.query.Answer} (run : parse.query.Input.query inp params q n = Result.ok (.Ok answer, out)) :
    ∃ ready store t s ck ck', QueryStart inp q ready store ∧
      QueryPasses ready.env params q n ready.t store (t, s) ∧
      QueryPass ready.env params q n t s ck (.Ok answer) ck' none ∧ out = { ready with t := ck'.en.t } := by
  obtain ⟨flushed, ready, known, hm, store, hf, guards, hk, hp, hs, loop, -⟩ := query_loop_entry_verdicts run
  obtain ⟨t, s, ck, ck', passes, last, hout⟩ := query_loop_passes params q n ready store _ out loop
  exact ⟨ready, store, t, s, ck, ck', ⟨flushed, known, hm, hf, guards, hk, hp, hs⟩, passes, last, hout⟩

/-- The first pass starts from the live receipts of the post-guard input. -/
theorem QueryStart.verdicts {inp ready : parse.Input} {q : parse.query.Query} {store : nbe.Store}
    (start : QueryStart inp q ready store)
    (base : HolderOK ready.t ready.env ready.base_verdicts.1 ready.base_verdicts.2)
    (pool : ∀ s ∈ ready.stores.val, HolderOK ready.t ready.env s.verdict_known s.native) :
    VerdictsOK ready.t ready.env synthetic.Context.LIVE store.native := by
  obtain ⟨_, _, _, _, _, hk, hp, hs⟩ := start
  exact (query_store_verdicts base pool hk hp hs).2.1

end Layered.Check
