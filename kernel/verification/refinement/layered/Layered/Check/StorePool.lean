import Layered.Check.CheckSoundness

/-!
# Valid stores of an input's pool

A pooled store is fresh, or it belongs to a dead context of the input's generations whose store invariant holds at the input. Either way its positive native verdicts are keyed receipts at the input.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The checking readers of an input: its captured context and each queued job, both at the input's
environment. -/
inductive PoolEligible (inp : parse.Input) : env.Environment → synthetic.Context → Prop
  | captured : PoolEligible inp inp.env inp.context
  | queued {job : parse.Job} : job ∈ inp.jobs.val → PoolEligible inp inp.env job.context

/-- Invariant on every cached worker `nbe.Store` in `inp.stores.val`. Either it has no generation, its positive native
verdicts are keyed receipts at the input, and its values hold in every world with some verdict map (a fresh store, or
a seed of the input's base verdicts that came back unused); or it is tagged with a dead context `tag` of the input's
generations, its positive native verdicts are keyed receipts naming cells of the input's name arena, and its values
hold at every eligible reader of the tag's generation, which reads in that very context. -/
def StorePoolEntryOK (inp : parse.Input) (rows : U32 → Option env.Decl) (s : nbe.Store) : Prop :=
  (s.generation = none ∧ HolderOK inp.t inp.env s.verdict_known s.native ∧
    ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { s with native := vs } reader) ∨
  (∃ (tag : synthetic.Context),
    s.generation = some tag.generation ∧ tag.live = false ∧ tag.generation.val ≤ inp.generations.val ∧
    HolderOK inp.t inp.env s.verdict_known s.native ∧
    (∀ n, (n, true) ∈ s.native.contents.entries → n.val < arenaLen inp.env.names) ∧
    ∀ reader ctx, PoolEligible inp reader ctx → tag.generation = ctx.generation →
      tag = ctx ∧ ∃ (jobRows : U32 → Option env.Decl) (G : Ghost),
        (reader = inp.env → jobRows = rows) ∧ KnownOK reader ctx ctx.known ∧
        EnvOK inp.t reader ctx jobRows ∧ StoreInv (staticWorld inp.t reader ctx ctx.known) G s reader ∧
        (∀ lid, G.locals s.context.val lid = none))

/-- A pooled store's positive native verdicts are keyed receipts at the input. -/
theorem StorePoolEntryOK.holder {inp : parse.Input} {rows : U32 → Option env.Decl} {s : nbe.Store}
    (h : StorePoolEntryOK inp rows s) : HolderOK inp.t inp.env s.verdict_known s.native := by
  rcases h with ⟨-, hold, -⟩ | ⟨-, -, -, -, hold, -⟩
  · exact hold
  · exact hold

end Layered.Check
