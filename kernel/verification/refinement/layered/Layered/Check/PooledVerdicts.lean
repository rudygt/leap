import Layered.Check.VerdictProvenance
import Layered.Nbe.AllocationBE
import Layered.Nbe.StoreLifecycle
import LeapRefinement.Models.Host

/-! # Reuse of native verifier receipts in query and worker stores -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models Layered.Nbe

namespace Layered.Check

private theorem pool_insert_loop {inp : parse.Input} {ctx : synthetic.Context} (known : nbe.Known)
    (i : Usize) (s : nbe.Store) (hm : NativeVerdicts) :
    ∀ it acc out, parse.Input.pooled_verdicts_loop0_loop0 it inp known acc i s hm = Result.ok out →
      (∀ m, (m, true) ∈ it.remaining → NativeMatch inp.t inp.env ctx m) →
      VerdictsOK inp.t inp.env ctx acc → VerdictsOK inp.t inp.env ctx out := by
  partial_induct parse.Input.pooled_verdicts_loop0_loop0
  intro loop ih it acc out h entries valid
  obtain ⟨⟨o, it'⟩, hn, h⟩ := bind_eq_ok h
  have step := KernelModel.map_next_spec it
  rw [hn, WP.spec_ok] at step
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; exact valid
  | some p =>
    obtain ⟨⟨old, acc'⟩, hins, h⟩ := bind_eq_ok h
    apply ih _ _ _ h
    · intro m hm
      exact entries m (List.tail_subset _ (step.2 ▸ hm))
    · intro m hm
      rcases hashmap_insert_entries_mem eqSpec_u32 hins m true hm with ⟨hn, hb⟩ | prev
      · exact entries m (by
          have hp : (m, true) = p := Prod.ext hn hb
          rw [hp]
          exact List.mem_of_head? step.1.symm)
      · exact valid m prev

private theorem pool_store_loop {inp : parse.Input} {ctx : synthetic.Context} {known : nbe.Known}
    (heads : HeadsAt inp.env ctx known)
    (pool : ∀ s ∈ inp.stores.val, HolderOK inp.t inp.env s.verdict_known s.native) :
    ∀ acc i out, parse.Input.pooled_verdicts_loop0 inp known acc i = Result.ok out →
      VerdictsOK inp.t inp.env ctx acc → VerdictsOK inp.t inp.env ctx out := by
  classical
  partial_induct parse.Input.pooled_verdicts_loop0
  intro loop ih acc i out h valid
  dsimp only at h
  split at h
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    simp only [hs, nbe.Store.impl.verdict_known, verdict_known_eq, bind_ok] at h
    obtain ⟨acc', hacc, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    apply ih _ _ _ h
    split at hacc
    · next eq =>
      have key : s.verdict_known = known := of_decide_eq_true eq
      rw [alloc.vec.Vec.index_slice_index] at hs
      obtain ⟨bound, read⟩ := vec_index_val hs
      have receipts := pool s (read ▸ List.getElem_mem bound) ctx (key ▸ heads)
      simp only [nbe.Store.recorded_verdicts, bind_ok] at hacc
      obtain ⟨it, hit, hacc⟩ := bind_eq_ok hacc
      have iter := KernelModel.map_iter_spec s.native
      change std.collections.hash.map.HashMap.iter _ = Result.ok it at hit
      rw [hit, WP.spec_ok] at iter
      exact pool_insert_loop known _ _ _ _ _ _ hacc (fun m hm => receipts m (iter.1.subset hm)) valid
    · cases Result.ok_injective hacc; exact valid
  · cases Result.ok_injective h; exact valid

/-- Only positives supplied by a holder with the selected whole key enter the pooled map. -/
theorem pooled_verdicts_ok {inp : parse.Input} {known ctx out}
    (heads : HeadsAt inp.env ctx known)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (pool : ∀ s ∈ inp.stores.val, HolderOK inp.t inp.env s.verdict_known s.native)
    (hp : parse.Input.pooled_verdicts inp known = Result.ok out) : VerdictsOK inp.t inp.env ctx out := by
  classical
  unfold parse.Input.pooled_verdicts at hp
  obtain ⟨empty, he, hp⟩ := bind_eq_ok hp
  simp only [verdict_known_eq, bind_ok] at hp
  obtain ⟨acc, ha, hp⟩ := bind_eq_ok hp
  apply pool_store_loop heads pool _ _ _ hp
  split at ha
  · next eq =>
    have key : inp.base_verdicts.1 = known := of_decide_eq_true eq
    obtain ⟨copy, hc, same, _⟩ := hashMap_clone_spec core.clone.CloneU32 core.clone.CloneBool
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl)
      inp.base_verdicts.2
    cases Result.ok_injective (hc.symm.trans ha)
    intro m hm
    exact base ctx (key ▸ heads) m (same ▸ hm)
  · cases Result.ok_injective ha
    intro m hm
    obtain ⟨_, hdef, em, _⟩ := hashMap_default_spec (K := U32) (V := Bool)
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (s0 := ()) rfl
    cases Result.ok_injective (hdef.symm.trans he)
    rw [em] at hm
    cases hm

/-- The query loop starts with the live receipts of its post-guard input. -/
theorem query_store_verdicts {inp : parse.Input} {known hm s}
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (pool : ∀ st ∈ inp.stores.val, HolderOK inp.t inp.env st.verdict_known st.native)
    (hk : inp.live_known = Result.ok known) (hp : inp.pooled_verdicts known = Result.ok hm)
    (hs : nbe.Store.with_verdicts known hm = Result.ok s) :
    s.verdict_known = known ∧ VerdictsOK inp.t inp.env synthetic.Context.LIVE s.native ∧
      HolderOK inp.t inp.env s.verdict_known s.native := by
  unfold nbe.Store.with_verdicts at hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  have res := knownResolutions_of_live_known hk
  have valid := pooled_verdicts_ok res.headsAt base pool hp
  exact ⟨rfl, valid, valid.holder res⟩

/-- `query_loop0` validates the parameters, then each operand, and on a successful run reaches
the flush and the retry loop. -/
private theorem query_loop0_entry {inp : parse.Input} {params : alloc.vec.Vec U32} {q : parse.query.Query}
    {n : Usize} {answer : parse.query.Answer} :
    ∀ (iter : core.slice.iter.Iter U32) (out : parse.Input),
      parse.query.Input.query_loop0 iter inp params q n = Result.ok (.Ok answer, out) →
    ∃ flushed ready known hm store, inp.flush = Result.ok (.Ok (), flushed) ∧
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
      nbe.Store.with_verdicts known hm = Result.ok store ∧
      parse.query.Input.query_loop0_loop0 ready params q n store = Result.ok (.Ok answer, out) ∧
      (HolderOK ready.t ready.env ready.base_verdicts.1 ready.base_verdicts.2 →
       (∀ s ∈ ready.stores.val, HolderOK ready.t ready.env s.verdict_known s.native) →
       VerdictsOK ready.t ready.env synthetic.Context.LIVE store.native) := by
  partial_induct parse.query.Input.query_loop0
  intro rec ih iter out run
  obtain ⟨⟨o, iter1⟩, -, run⟩ := bind_eq_ok run
  try simp only [Aeneas.Std.uncurry_apply_pair] at run
  cases o with
  | some param =>
    dsimp only at run
    obtain ⟨rv, -, run⟩ := bind_eq_ok run
    cases rv with
    | Ok _ => exact ih _ _ run
    | Err e => dsimp only at run; cases (Prod.mk.inj (Result.ok_injective run)).1
  | none =>
    dsimp only at run
    obtain ⟨s0, hs0, run⟩ := bind_eq_ok run
    obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
    have hA : (∃ e, s0 = Sum.inl (q, e)) ∨ s0 = Sum.inr (Sum.inl q) ∨
        ∃ e, s0 = Sum.inr (Sum.inr (.Err e, inp)) := by
      cases q with
      | Whnf e => dsimp only at hs0; exact .inl ⟨_, (Result.ok_injective hs0).symm⟩
      | Infer e => dsimp only at hs0; exact .inl ⟨_, (Result.ok_injective hs0).symm⟩
      | DefEq a b =>
        dsimp only at hs0
        obtain ⟨ra, -, hs0⟩ := bind_eq_ok hs0
        cases ra with
        | Err e => dsimp only at hs0; exact .inr (.inr ⟨e, (Result.ok_injective hs0).symm⟩)
        | Ok _ =>
          dsimp only at hs0
          obtain ⟨rb, -, hs0⟩ := bind_eq_ok hs0
          cases rb with
          | Err e => dsimp only at hs0; exact .inr (.inr ⟨e, (Result.ok_injective hs0).symm⟩)
          | Ok _ => dsimp only at hs0; exact .inr (.inl (Result.ok_injective hs0).symm)
    have hB : s1 = Sum.inl q ∨ ∃ e, s1 = Sum.inr (.Err e, inp) := by
      rcases hA with ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩
      · dsimp only at hs1
        obtain ⟨rv, -, hs1⟩ := bind_eq_ok hs1
        cases rv with
        | Ok _ => dsimp only at hs1; exact .inl (Result.ok_injective hs1).symm
        | Err e1 => dsimp only at hs1; exact .inr ⟨e1, (Result.ok_injective hs1).symm⟩
      · dsimp only at hs1; exact .inl (Result.ok_injective hs1).symm
      · dsimp only at hs1; exact .inr ⟨e, (Result.ok_injective hs1).symm⟩
    rcases hB with rfl | ⟨e, rfl⟩
    · dsimp only at run
      obtain ⟨⟨r, flushed⟩, hf, run⟩ := bind_eq_ok run
      try simp only [Aeneas.Std.uncurry_apply_pair] at run
      cases r with
      | Err err => dsimp only at run; cases (Prod.mk.inj (Result.ok_injective run)).1
      | Ok u =>
        cases u
        dsimp only at run
        obtain ⟨s, hs, run⟩ := bind_eq_ok run
        have hs' : s = .inl flushed := by
          split at hs
          · obtain ⟨b, -, hs⟩ := bind_eq_ok hs
            split at hs
            · obtain ⟨e, -, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              cases Result.ok_injective run
            · cases Result.ok_injective hs; rfl
          · cases Result.ok_injective hs; rfl
        subst hs'
        obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
        obtain ⟨s2, hs2, run⟩ := bind_eq_ok run
        cases q with
        | Whnf e | Infer e =>
          cases Result.ok_injective hs1
          obtain ⟨st, hstD, hs2⟩ := bind_eq_ok hs2
          unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hstD
          cases Result.ok_injective hstD
          obtain ⟨b, hb, hs2⟩ := bind_eq_ok hs2
          cases b with
          | true =>
            simp only [↓reduceIte] at hs2
            obtain ⟨err, -, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            cases Result.ok_injective run
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs2
            obtain ⟨⟨r1, ready⟩, hguard, hs2⟩ := bind_eq_ok hs2
            cases r1 with
            | Err err => cases Result.ok_injective hs2; cases Result.ok_injective run
            | Ok u =>
              cases u
              cases Result.ok_injective hs2
              obtain ⟨known, hk, run⟩ := bind_eq_ok run
              obtain ⟨hm, hp, run⟩ := bind_eq_ok run
              obtain ⟨store, hst, run⟩ := bind_eq_ok run
              exact ⟨flushed, ready, known, hm, store, hf, ⟨hb, hguard⟩, hk, hp, hst, run,
                fun base pool => (query_store_verdicts base pool hk hp hst).2.1⟩
        | DefEq a b =>
          obtain ⟨st, hstD, hs1⟩ := bind_eq_ok hs1
          unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hstD
          cases Result.ok_injective hstD
          obtain ⟨b1, hb1, hs1⟩ := bind_eq_ok hs1
          cases b1 with
          | true =>
            simp only [↓reduceIte] at hs1
            obtain ⟨err, -, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            cases Result.ok_injective hs2
            cases Result.ok_injective run
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            obtain ⟨st', hstD', hs1⟩ := bind_eq_ok hs1
            unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hstD'
            cases Result.ok_injective hstD'
            obtain ⟨b2, hb2, hs1⟩ := bind_eq_ok hs1
            cases b2 with
            | true =>
              simp only [↓reduceIte] at hs1
              obtain ⟨err, -, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1
              cases Result.ok_injective hs2
              cases Result.ok_injective run
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
              obtain ⟨⟨ra, mid⟩, ha, hs1⟩ := bind_eq_ok hs1
              cases ra with
              | Err err =>
                cases Result.ok_injective hs1
                cases Result.ok_injective hs2
                cases Result.ok_injective run
              | Ok u =>
                cases u
                obtain ⟨⟨rb, ready⟩, hb, hs1⟩ := bind_eq_ok hs1
                cases rb with
                | Err err =>
                  cases Result.ok_injective hs1
                  cases Result.ok_injective hs2
                  cases Result.ok_injective run
                | Ok u =>
                  cases u
                  cases Result.ok_injective hs1
                  cases Result.ok_injective hs2
                  obtain ⟨known, hk, run⟩ := bind_eq_ok run
                  obtain ⟨hm, hp, run⟩ := bind_eq_ok run
                  obtain ⟨store, hst, run⟩ := bind_eq_ok run
                  exact ⟨flushed, ready, known, hm, store, hf, ⟨hb1, hb2, mid, ha, hb⟩, hk, hp, hst, run,
                    fun base pool => (query_store_verdicts base pool hk hp hst).2.1⟩
    · dsimp only at run
      cases (Prod.mk.inj (Result.ok_injective run)).1

/-- On a successful query the retry loop receives receipts from the input returned by the
last operand guard. A definitional equality query checks the left operand before the right. -/
theorem query_loop_entry_verdicts {inp out : parse.Input} {params q n answer}
    (run : parse.query.Input.query inp params q n = Result.ok (.Ok answer, out)) :
    ∃ flushed ready known hm store, inp.flush = Result.ok (.Ok (), flushed) ∧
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
      nbe.Store.with_verdicts known hm = Result.ok store ∧
      parse.query.Input.query_loop0_loop0 ready params q n store = Result.ok (.Ok answer, out) ∧
      (HolderOK ready.t ready.env ready.base_verdicts.1 ready.base_verdicts.2 →
       (∀ s ∈ ready.stores.val, HolderOK ready.t ready.env s.verdict_known s.native) →
       VerdictsOK ready.t ready.env synthetic.Context.LIVE store.native) := by
  unfold parse.query.Input.query at run
  obtain ⟨iter, -, run⟩ := bind_eq_ok run
  exact query_loop0_entry iter out run

/-- The selected map is valid in a captured context whose physical key agrees with its resolutions. -/
theorem for_context_verdicts {t ev ctx} {s out : nbe.Store}
    (res : KnownResolutions ev ctx ctx.known) (owner : HolderOK t ev s.verdict_known s.native)
    (hs : nbe.Store.for_context s ctx = Result.ok out) :
    out.verdict_known = ctx.known ∧ VerdictsOK t ev ctx out.native ∧
      HolderOK t ev out.verdict_known out.native := by
  obtain ⟨k, _, vs, hk, _, _, kept, cleared, rfl⟩ := store_for_context_spec hs
  unfold synthetic.Context.impl.known at hk
  obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  suffices valid : VerdictsOK t ev ctx vs from ⟨rfl, valid, valid.holder res⟩
  by_cases eq : s.verdict_known = ctx.known
  · rw [kept eq]
    exact owner ctx (eq ▸ res.headsAt)
  · have clear := KernelModel.map_clear_spec s.native
    rw [cleared eq, WP.spec_ok] at clear
    intro m hm
    rw [clear] at hm
    cases hm

/-- A worker selects its store using the context captured at dispatch. -/
theorem worker_for_context_verdicts {t ev gen names ctx} {s out : nbe.Store}
    (hc : synthetic.Context.new gen names = Result.ok ctx) (owner : HolderOK t ev s.verdict_known s.native)
    (hs : nbe.Store.for_context s ctx = Result.ok out) :
    VerdictsOK t ev ctx out.native ∧ HolderOK t ev out.verdict_known out.native :=
  (for_context_verdicts (knownResolutions_of_context_new hc) owner hs).2

/-- Popping a store transfers its holder evidence. An empty pool seeds from the base key and map. -/
theorem pooled_store_holder {inp rest : parse.Input} {s : nbe.Store}
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (pool : ∀ st ∈ inp.stores.val, HolderOK inp.t inp.env st.verdict_known st.native)
    (hs : inp.pooled_store = Result.ok (s, rest)) :
    HolderOK inp.t inp.env s.verdict_known s.native := by
  unfold parse.Input.pooled_store at hs
  obtain ⟨⟨o, v⟩, hpop, hs⟩ := bind_eq_ok hs
  cases o with
  | none =>
    obtain ⟨hm, hclone, hs⟩ := bind_eq_ok hs
    obtain ⟨st, hst, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    unfold nbe.Store.with_verdicts at hst
    obtain ⟨_, _, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    obtain ⟨copy, hc, same, _⟩ := hashMap_clone_spec core.clone.CloneU32 core.clone.CloneBool
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl)
      inp.base_verdicts.2
    cases Result.ok_injective (hc.symm.trans hclone)
    exact fun ctx heads m hm => base ctx heads m (same ▸ hm)
  | some st =>
    cases Result.ok_injective hs
    exact pool _ (List.mem_of_getLast? (Prod.mk.inj (Result.ok_injective hpop)).1)

/-- The map passed to the actual worker check is authorized at the captured cut. -/
theorem check_job_verdicts {t ev} {s : nbe.Store} {job : parse.Job} {result gen names}
    (hc : synthetic.Context.new gen names = Result.ok (alloc.sync.Arc.deref job.context))
    (owner : HolderOK t ev s.verdict_known s.native) (run : parse.check_job t ev s job = Result.ok result) :
    ∃ selected, nbe.Store.for_context s (alloc.sync.Arc.deref job.context) = Result.ok selected ∧
      check.check_declaration t ev (alloc.sync.Arc.deref job.context) selected
        (alloc.sync.Arc.deref job.decl) job.value job.theorem job.limits = Result.ok result ∧
      VerdictsOK t ev (alloc.sync.Arc.deref job.context) selected.native ∧
      HolderOK t ev selected.verdict_known selected.native := by
  unfold parse.check_job at run
  simp only [lift, bind_ok] at run
  obtain ⟨selected, hs, rest⟩ := bind_eq_ok run
  exact ⟨selected, hs, rest, worker_for_context_verdicts hc owner hs⟩

#print axioms pooled_store_holder
#print axioms check_job_verdicts
#print axioms query_loop_entry_verdicts
#print axioms worker_for_context_verdicts

end Layered.Check
