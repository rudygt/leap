import Layered.Check.DeclareDecls
import Layered.Check.NestedRestore

/-!
# The Queued Jobs' Readiness

Every queued job's context resolves the known names (`KnownResolutions`), and its type and value are closed terms of
the store. A queued job's context is dead, so its resolutions do not read the environment (`resolve_dead`); a closed
term stays closed when the store grows (`termClosed_mono`). So a call that keeps the queue keeps its readiness, and a
call that drains it (`flush`, a submission) leaves nothing to keep.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem KnownResolutions.dead {ev ev' : env.Environment} {ctx : synthetic.Context} {k : nbe.Known}
    (h : KnownResolutions ev ctx k) (hl : ctx.live = false) : KnownResolutions ev' ctx k :=
  fun i text o ht ho => (resolve_dead ev ev' ctx text hl).trans (h i text o ht ho)

/-- A call that keeps the queue and grows the store keeps the queued jobs' readiness, over dead job contexts. -/
theorem JobsReady.transport {a b : parse.Input} (h : JobsReady a) (hjobs : b.jobs = a.jobs)
    (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hdead : ∀ j ∈ a.jobs.val, j.context.live = false) :
    JobsReady b := by
  intro j hj
  rw [hjobs] at hj
  obtain ⟨hk, hty, hval⟩ := h j hj
  exact ⟨hk.dead (hdead j hj), termClosed_mono hty hx, fun v hv => termClosed_mono (hval v hv) hx⟩

/-- An empty queue is ready. -/
theorem JobsReady.empty {a : parse.Input} (h : a.jobs.val = []) : JobsReady a := by
  intro j hj
  rw [h] at hj
  cases hj

/-- `flush` drains the queue (`parse.rs:1996`). -/
theorem flush_jobsReady {inp out : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), out)) :
    JobsReady out :=
  JobsReady.empty (flush_ok (fun _ _ _ hh => (settle_map_err_ok hh).1) h).2.2.1

/-- A safe `install` (`parse.rs:1196-1237`) keeps the queued jobs ready: it queues the row's job with the context it has
just captured, which is dead and resolves the known names, over a type and a value `check_closed` found closed; a
full batch submits, which drains the queue. -/
theorem install_jobsReady {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows) (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hkr : KnownResolutions inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨-, hty, hval, d1, inpMid, lim, -, -, hd1ty, -, -, -, htM, -, -, -, -, -, -, -, -, -, -, -, -, -, hliveM,
    hctxM, hknM, -, -, hjobsM, -, hout⟩ := input_install_safe_ok hok hnt hE hlive hknOK hNoLoc hSafe hKind hNamed h
  have hkrM : KnownResolutions inpMid.env inpMid.context inpMid.context.known := by
    rcases hctxM with ⟨hc, -⟩ | ⟨-, -, -, heager, hand⟩
    · rw [hc]; exact hkr.dead hlive
    · exact knownResolutions_of_slots hknM heager hand
  have hM : JobsReady inpMid ∧ ∀ j ∈ inpMid.jobs.val, j.context.live = false := by
    refine ⟨fun j hjm => ?_, fun j hjm => ?_⟩
    · rw [hjobsM] at hjm
      rcases List.mem_append.mp hjm with hjo | hjn
      · obtain ⟨hk, hty', hval'⟩ := hj j hjo
        exact ⟨hk.dead (hdead j hjo), htM ▸ hty', fun v hv => htM ▸ hval' v hv⟩
      · rw [List.mem_singleton.mp hjn]
        refine ⟨hkrM, by rw [htM]; exact hd1ty ▸ hty, fun v hv => ?_⟩
        rw [htM]
        exact hval v (by simpa using hv)
    · rw [hjobsM] at hjm
      rcases List.mem_append.mp hjm with hjo | hjn
      · exact hdead j hjo
      · rw [List.mem_singleton.mp hjn]; exact hliveM
  rcases hout with hout | ⟨-, -, sb, self4, hsub, hout⟩
  · rw [hout]
    exact hM
  · have hempty : self4.jobs.val = [] := by
      obtain ⟨inp1, hfin, -, -, -, rest⟩ := submit_ok (fun _ _ _ hh => (settle_map_err_ok hh).1) hsub
      rcases rest with ⟨hj1, rfl⟩ | ⟨-, -, hj4, -⟩
      · exact hj1
      · exact hj4
    rw [hout]
    exact ⟨JobsReady.empty hempty, fun j hjm => by rw [hempty] at hjm; cases hjm⟩

/-- An `install` of an unsafe or partial row (`parse.rs:1187-1250`) keeps the queued jobs ready: it queues no job, and
its passes, the capture and the flagged row's validation leave the store, so only the environment grows, which a dead
job context does not read. -/
theorem install_flagged_jobsReady {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hu : d.unsafe_ = true ∨ d.«partial» = true)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨self2, self3, ctx, d', t1, e, c, hout, hcore, hctx, -, -, -, -, -, -, hdu, hdp, hval, -⟩ :=
    install_uninterpreted_eq hu h
  have ht1 : t1 = self3.t := validate_flagged_terms (by rw [hdu, hdp]; exact hu) hval
  obtain ⟨ht3, -, -, -, -, -, -, hj3, -⟩ := views_context_frame hctx
  have hjobs : out.jobs = inp.jobs := by rw [hout]; exact hj3.trans hcore.2.2.2.2.2.2.2.1
  have ht : out.t = inp.t := by rw [hout]; exact ht1.trans (ht3.trans hcore.1)
  exact ⟨JobsReady.transport hj hjobs (by rw [ht]; exact ArenaExtends.refl _) hdead,
    fun j hjm => hdead j (by rw [← hjobs]; exact hjm)⟩

/-- A builder that grows the store and keeps the rest of the input keeps the queued jobs ready. -/
theorem JobsReady.store_grow {a b : parse.Input} (h : JobsReady a) (hdead : ∀ j ∈ a.jobs.val, j.context.live = false)
    (hb : b = { a with t := b.t }) (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes) :
    JobsReady b ∧ ∀ j ∈ b.jobs.val, j.context.live = false := by
  have hjobs : b.jobs = a.jobs := by rw [hb]
  exact ⟨h.transport hjobs hx hdead, fun j hj => hdead j (by rw [← hjobs]; exact hj)⟩

/-- A name interning keeps the store and the queue, so it keeps the queued jobs ready. -/
theorem JobsReady.env_step {a b : parse.Input} {ev : env.Environment} (h : JobsReady a)
    (hdead : ∀ j ∈ a.jobs.val, j.context.live = false) (hb : b = { a with env := ev }) :
    JobsReady b ∧ ∀ j ∈ b.jobs.val, j.context.live = false := by
  have hjobs : b.jobs = a.jobs := by rw [hb]
  have ht : b.t = a.t := by rw [hb]
  exact ⟨h.transport hjobs (by rw [ht]; exact ArenaExtends.refl _) hdead,
    fun j hj => hdead j (by rw [← hjobs]; exact hj)⟩

theorem level_jobsReady {inp out : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.level inp lv = Result.ok (idx, out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false :=
  hj.store_grow hdead (level_frame h) (level_baseFrame hok hlw hinst h).2.1

theorem node_jobsReady {inp out : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.node inp nd = Result.ok (idx, out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false :=
  hj.store_grow hdead (node_frame h) (node_baseFrame hok h).2.1

theorem str_name_jobsReady {inp out : parse.Input} {pre n : U32} {part : Str}
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.str_name inp pre part = Result.ok (n, out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨_, _, -, hout⟩ := str_name_intern h
  exact hj.env_step hdead hout

theorem num_name_jobsReady {inp out : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.num_name inp pre part = Result.ok (n, out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨_, _, -, hout⟩ := num_name_intern h
  exact hj.env_step hdead hout

/-- An accepted `install` names a row of the name arena: its first check walks the name's keys from `d.name`
(`env.rs:610-618`). -/
theorem install_named {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (hnt : NameTablesOK inp.env)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) (hr : r = .Ok ()) :
    d.name.val < arenaLen inp.env.names := by
  subst hr
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0
  case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b0, hb0, -⟩ := bind_eq_ok h
  unfold env.Environment.has_root at hb0
  rw [env.Environment.has_root_loop] at hb0
  obtain ⟨i, hi, hb0⟩ := bind_eq_ok hb0
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨nk, hnk, -⟩ := bind_eq_ok hb0
  have hc := arena_index_cell hnt.2.1 hnk
  rw [cast_usize_val] at hc
  rw [hnt.2.2.1]
  exact arenaCell_some_lt hnt.2.1 hc

/-- An accepted `install` keeps the queued jobs ready, whichever its row's flags. -/
theorem install_any_jobsReady {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows) (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hkr : KnownResolutions inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  cases hu : d.unsafe_
  · cases hp : d.«partial»
    · exact install_jobsReady hok hnt hE hlive hknOK hkr hNoLoc ⟨hu, hp⟩ hKind (install_named hnt h rfl) hj hdead h
    · exact install_flagged_jobsReady (.inr hp) hj hdead h
  · exact install_flagged_jobsReady (.inl hu) hj hdead h

/-- `quotient::declare` at a session input only grows the store: its checks and the validation of the primitive's
row extend the cells and keep the store's invariants. -/
theorem quotient_grows {inp out : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hroot : inp.root = false) (hk : d.kind = .Quot k) (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), out)) :
    ArenaExtends inp.t.scope.nodes out.t.scope.nodes ∧ StoreOK out.t.u.levels out.t.scope ∧ out.jobs = inp.jobs := by
  have hELive := envOK_live_of_nameTablesOK henv hnt
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hsig, -⟩ :=
    quotient_declare_sound hok hlw hinst hELive hk hks hroot h
  obtain ⟨spelling, quot, mk, eq, ctor, eA, eB, eC, checked, t, envOut, -, -, -, pick, foundMk, foundEq, -, -, -, -, -,
    primitive, -, validate, -, returned⟩ := quotient_declare_nonroot_calls hroot h
  have stepA : NameStep inp.env eA := by
    rcases pick with ⟨-, -, rfl⟩ | ⟨-, found⟩
    · exact NameStep.refl hnt
    · exact env_name_step hnt found
  have stepB := stepA.trans (env_name_step stepA.2.2.1 foundMk)
  have stepC := stepB.trans (env_name_step stepB.2.2.1 foundEq)
  have hrowsC : EnvRows eC rows := henv.table.kept stepC.1
  obtain ⟨xP, okP, lwP, instP⟩ := check_primitive_grows (input := { inp with env := eC }) primitive hok hlw hinst
    (fun key row hget => by
      obtain ⟨raw, hraw, -⟩ := henv.tyClosed key row ((env_get_rows hrowsC key row).mp hget)
      exact ⟨raw, hraw⟩) hsig
  obtain ⟨okV, -, -, xV, -⟩ := builtinsValidateFrame _ _ _ _ _ _ validate okP lwP instP
  have hcP := quotient_primitive_frame primitive
  have hjobs : out.jobs = inp.jobs := by rw [returned, hcP]
  subst returned
  exact ⟨xP.trans xV, okV, hjobs⟩

/-- `quotient::declare` at a session input keeps the queued jobs ready: it queues no job, and its checks and the
validation of the primitive's row only grow the store. -/
theorem quotient_jobsReady {inp out : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hroot : inp.root = false) (hk : d.kind = .Quot k) (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨hx, -, hjobs⟩ := quotient_grows hnt hok hlw hinst henv hroot hk hks h
  exact ⟨hj.transport hjobs hx hdead, fun j hj' => hdead j (by rw [← hjobs]; exact hj')⟩

/-- `Input::declare` of a constant or a quotient primitive at an idle session input keeps the queued jobs ready: an
installed constant through `install_any_jobsReady`, a quotient primitive through `quotient_jobsReady` and
`finish_package`, which keeps the queue and the store. -/
theorem declare_jobsReady {inp out : parse.Input} {d : declaration.Declaration} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env inp.context rows) (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hkr : KnownResolutions inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hroot : inp.root = false) (hidle : inp.views.current = none)
    (hnotInd : ∀ blk, d ≠ .Inductive blk) (hnotMut : ∀ defs safety, d ≠ .MutualDefinitions defs safety)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨checked, -, inner, registration⟩ := declare_success_calls h
  have hv := (declare_inner_views_frame (fun r t t' hh => (settle_map_err_ok hh).1) inner).1
  have hout : out = checked := by
    rcases registration with rfl | ⟨_, _, -, hin, -⟩
    · rfl
    · unfold parse.views.Input.in_module at hin
      rw [hv, hidle] at hin
      simp [core.option.Option.is_some] at hin
  subst hout
  rcases declare_inner_arms inner with ⟨-, rfl⟩ | ⟨-, arm⟩
  · exact ⟨hj, hdead⟩
  · cases d with
    | Axiom sig uns =>
      obtain ⟨decl, hdecl, hi⟩ := arm
      exact install_any_jobsReady hok hnt hE hlive hknOK hkr hNoLoc
        (.inl (signature_into_decl_ok hdecl).2.2.2.1) hj hdead hi
    | Definition sig val hints safety =>
      obtain ⟨-, decl, hdecl, hi⟩ := arm
      exact install_any_jobsReady hok hnt hE hlive hknOK hkr hNoLoc
        (.inr (.inl ⟨val, hints, (signature_into_decl_ok hdecl).2.2.2.1, rfl⟩)) hj hdead hi
    | Theorem sig val =>
      obtain ⟨-, decl, hdecl, hi⟩ := arm
      exact install_any_jobsReady hok hnt hE hlive hknOK hkr hNoLoc
        (.inr (.inr (signature_into_decl_ok hdecl).2.2.2.1)) hj hdead hi
    | Opaque sig val uns =>
      obtain ⟨-, decl, hdecl, hi⟩ := arm
      exact install_any_jobsReady hok hnt hE hlive hknOK hkr hNoLoc
        (.inr (.inr (signature_into_decl_ok hdecl).2.2.2.1)) hj hdead hi
    | Inductive block => exact absurd rfl (hnotInd block)
    | Quotient sig kind =>
      obtain ⟨kindStr, s, decl, inp1, -, hinto, hdecl, hq, hf⟩ := arm
      have hStr : StdModel.strOfString s = Result.ok kindStr := by
        unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
          alloc.string.String.Insts.CoreConvertFromShared0Str.from at hinto
        exact strOfString_stringOfStr hinto
      obtain ⟨a, b⟩ := quotient_jobsReady hnt hok hlw hinst hE hroot (signature_into_decl_ok hdecl).2.2.2.1
        ⟨kindStr, hStr⟩ hj hdead hq
      obtain ⟨-, ht, -, hjobs, -⟩ := finish_package_ok hf
      exact ⟨a.transport hjobs (by rw [ht]; exact ArenaExtends.refl _) b,
        fun j hj' => b j (by rw [← hjobs]; exact hj')⟩
    | MutualDefinitions defs safety => exact absurd rfl (hnotMut defs safety)


/-- `Input::declare` of an inductive block at an idle session input (`declaration.rs:223-245`) keeps the queued jobs
ready once `inductive::add_typed`'s output extends the input's nodes: an identical redeclaration keeps the input, and
otherwise `add_typed` and `finish_package` keep the queue, with `finish_package` keeping the terms. Only a successful
`add_typed` is covered: an error poisons the input and these facts are not carried past it. -/
theorem declare_inductive_jobsReady {inp out : parse.Input} {blk : declaration.InductiveBlock}
    (hidle : inp.views.current = none)
    (hx : ∀ inp1, inductive.add_typed inp blk = Result.ok (.Ok (), inp1) →
      ArenaExtends inp.t.scope.nodes inp1.t.scope.nodes)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : declaration.Input.declare inp (.Inductive blk) = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨checked, -, inner, registration⟩ := declare_success_calls h
  have hv := (declare_inner_views_frame (fun r t t' hh => (settle_map_err_ok hh).1) inner).1
  have hout : out = checked := by
    rcases registration with rfl | ⟨_, _, -, hin, -⟩
    · rfl
    · unfold parse.views.Input.in_module at hin
      rw [hv, hidle] at hin
      simp [core.option.Option.is_some] at hin
  subst hout
  rcases declare_inner_arms inner with ⟨-, rfl⟩ | ⟨-, inp1, ha, hf⟩
  · exact ⟨hj, hdead⟩
  · obtain ⟨-, ht, -, hjobs, -⟩ := finish_package_ok hf
    have hjobs' : out.jobs = inp.jobs := hjobs.trans (inductive_add_typed_outer_eq ha).1
    exact ⟨hj.transport hjobs' (by rw [ht]; exact hx inp1 ha) hdead,
      fun j hj' => hdead j (by rw [← hjobs']; exact hj')⟩

end Layered.Check
