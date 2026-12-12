import Layered.Check.FlushFrames

/-! # The input fields a successful flush writes -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- Settlement writes only the joined terms, the retired environment, the pool and the release bit. -/
theorem settle_success_fields {inp inp' : parse.Input} {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch} (h : inp.settle_batch dispatched batch = Result.ok (.Ok (), inp')) :
    inp' = { inp with
      t := inp'.t
      env := inp'.env
      stores := inp'.stores
      large_checking_release := inp'.large_checking_release } := by
  sorry

private theorem dispatch_success_fields {Work : Type}
    (make : core.ops.function.FnMut Work (Usize × term.Terms × nbe.Store) parse.Work) :
    ∀ iter (a b : parse.Input) work pending done_,
      parse.Input.dispatch_loop make iter a work pending = Result.ok (.Ok done_, b) →
      b = { a with t := b.t, stores := b.stores } := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter a b work pending done_ run
  beta_reduce at run
  obtain ⟨⟨o, iter'⟩, -, run⟩ := bind_eq_ok run
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective run)).2; rfl
  | some wid =>
    obtain ⟨⟨⟨_, _⟩, t'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, rest⟩, pop, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, work'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨handle, -, run⟩ := bind_eq_ok run
    cases handle with
    | Err _ =>
      iterate 3 obtain ⟨_, -, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok _ =>
      obtain ⟨pending', -, run⟩ := bind_eq_ok run
      rw [(pooled_store_frame pop).1] at run
      exact ih iter' { a with t := t', stores := rest.stores } b work' pending' done_ run

private def flushReaderFields (inp : parse.Input) :=
  (inp.base_verdicts, inp.recording_deps, inp.dependencies, inp.string_package, inp.context, inp.generations,
    (inp.dependency_undo, inp.names, inp.levels, inp.exprs, inp.root, inp.clique))

private theorem dispatch_batch_reader_fields {a b : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool} {x}
    (run : a.dispatch_batch budgets useNsLex = Result.ok (.Ok x, b)) :
    flushReaderFields b = flushReaderFields a := by
  sorry

private theorem flush_reader_fields
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    flushReaderFields b = flushReaderFields a := by
  sorry

/-- Flush preserves the recording mode, the plain dependency marks and the checked string-package flag. -/
theorem flush_literal_fields
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    b.recording_deps = a.recording_deps ∧ b.dependencies = a.dependencies ∧ b.string_package = a.string_package := by
  sorry

end Layered.Check
