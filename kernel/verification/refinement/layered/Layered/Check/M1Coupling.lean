import Layered.Check.DeclStreamSoundness
import Layered.Check.StorePool
import Layered.Check.InternName

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (BindingTable arenaCell termCell)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- Logical target data paired with a Rust `parse.Input` across an M1 entry-point trace.
Carries ONLY the logical data (`g`, `K`, `ζ`, `E`, `pre`, `B`, `ps`, `hnodup`, `unsafe_`,
`partial_`) — NO `EnvWF`, NO `WorldAgreesC`, NO `DeclStreamStep`, and NO `M1InputCoupled`.
Every `EnvWF`, `WorldAgreesC`, `DeclStreamStep`, and `M1InputCoupled` witness is constructed
genuinely from `parse.Input.new` and §2–§4 by `M1EntryStep.toDeclStep` and
`M1EntryTrace.toDeclStream`. -/
structure M1Target where
  g : GenContextC
  K : U32 → Prop
  ζ : Sigs
  E : Env ζ
  pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as
  B : BindingTable E pre
  ps : List U32
  hnodup : ps.Nodup
  unsafe_ : Bool
  partial_ : Bool

/-- Materialize the `LogicalWorld` of `T` against `inp`'s live node/level arenas and a derived
`EnvWF T.E`. -/
noncomputable abbrev M1Target.toLogicalWorld (T : M1Target) (inp : parse.Input) (hE : EnvWF T.E) : LogicalWorld :=
  LogicalWorld.mk T.ζ T.E hE T.pre T.B
    (termCell inp.t.scope) (arenaCell inp.t.u.levels) T.ps T.hnodup T.unsafe_ T.partial_

/-- Materialize the `CheckedWorld` of `T` pinned directly to `inp.context` (`inp.context.known`)
and a derived `EnvWF T.E`. -/
noncomputable abbrev M1Target.toCheckedWorld (T : M1Target) (inp : parse.Input) (hE : EnvWF T.E) :
    CheckedWorld :=
  ⟨staticWorld inp.t inp.env inp.context inp.context.known, T.g, T.K, T.toLogicalWorld inp hE⟩

/-- Initial logical target matching `parse.Input.new` above `punitEnv`. -/
def M1Target.init (K₀ : U32 → Prop) : M1Target where
  g := emptyGen
  K := K₀
  ζ := Metalean.Checker.Value.punitSigs
  E := Metalean.Checker.Value.punitEnv
  pre := Env.Prefix.refl
  B := emptyBinding
  ps := []
  hnodup := .nil
  unsafe_ := false
  partial_ := false

/-- **Genuine M1 Input-to-Metalean Coupling (`B4` + settled coverage closed):**
pins `inp` directly to its OWN dead context `inp.context` (no existential `ctx`), carries all
physical kernel invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `NameTablesOK`,
`EnvOK inp.t inp.env inp.context rows`, `KnownOK`, `views.current = none`, empty `views.local`,
`transaction_failed = false`, `StorePoolEntryOK` on `inp.stores`, `HolderOK` on the package
verdicts, queued-job invariants with generation uniqueness), AND guarantees
**settled safe declaration coverage**: every safe declaration in `rows` is either already resolved
in `T.B.resolve` or still queued in `inp.jobs.val` awaiting `flush`. -/
def M1InputCoupled (inp : parse.Input) (T : M1Target) : Prop :=
  ∃ rows : U32 → Option env.Decl,
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    NameTablesOK inp.env ∧
    EnvOK inp.t inp.env inp.context rows ∧
    inp.context.live = false ∧
    inp.context.generation.val ≤ inp.generations.val ∧
    KnownOK inp.env inp.context inp.context.known ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.transaction_failed = false ∧
    (∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) ∧
    HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2 ∧
    (∀ job ∈ inp.jobs.val,
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      rows job.decl.name = some job.decl ∧
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context) ∧
      KnownOK inp.env job.context job.context.known ∧
      EnvOK inp.t inp.env job.context rows) ∧
    (∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
    (∀ n d, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      (∃ occ, T.B.resolve n = some occ) ∨ (∃ job ∈ inp.jobs.val, job.decl.name = n))

/-- `M1InputCoupled` with the name tables a flush keeps once the ingest tables are released. -/
def M1InputCoupledF (inp : parse.Input) (T : M1Target) : Prop :=
  ∃ rows : U32 → Option env.Decl,
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    FlushNameTablesOK inp.env ∧
    EnvOK inp.t inp.env inp.context rows ∧
    inp.context.live = false ∧
    inp.context.generation.val ≤ inp.generations.val ∧
    KnownOK inp.env inp.context inp.context.known ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.transaction_failed = false ∧
    (∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) ∧
    HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2 ∧
    (∀ job ∈ inp.jobs.val,
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      rows job.decl.name = some job.decl ∧
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context) ∧
      KnownOK inp.env job.context job.context.known ∧
      EnvOK inp.t inp.env job.context rows) ∧
    (∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
    (∀ n d, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      (∃ occ, T.B.resolve n = some occ) ∨ (∃ job ∈ inp.jobs.val, job.decl.name = n))

theorem M1InputCoupled.toF {inp : parse.Input} {T : M1Target} (h : M1InputCoupled inp T) : M1InputCoupledF inp T := by
  obtain ⟨rows, h1, h2, h3, hnt, h5⟩ := h
  exact ⟨rows, h1, h2, h3, hnt.flush, h5⟩

theorem M1InputCoupledF.toFull {inp inp' : parse.Input} {T : M1Target} (h : M1InputCoupledF inp' T)
    (hnt : NameTablesOK inp.env) (hi : inp'.env.name_intern = inp.env.name_intern)
    (hk : ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) : M1InputCoupled inp' T := by
  obtain ⟨rows, h1, h2, h3, hntF, h5⟩ := h
  exact ⟨rows, h1, h2, h3, NameTablesOK.of_flush hntF hnt hi hk, h5⟩

/-- **Settled safe declaration coverage:** whenever `M1InputCoupled inp T` holds and `inp.jobs.val = []`
(e.g. immediately after `flush`), EVERY safe declaration stored in `inp.env` resolves in `T.B.resolve`. -/
theorem M1InputCoupled.settled_coverage {inp : parse.Input} {T : M1Target}
    (hC : M1InputCoupled inp T) (hEmpty : inp.jobs.val = [])
    {n : U32} {d : env.Decl}
    (hGet : env.Environment.get inp.env n = Result.ok (.Ok d))
    (hUns : d.unsafe_ = false) (hPart : d.«partial» = false) :
    ∃ occ, T.B.resolve n = some occ := by
  sorry

theorem staticWorld_decl_eq_rows {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (n : U32) :
    (staticWorld t ev ctx kn).decl n = (rows n).map declInfo := by
  sorry

end Layered.Check
