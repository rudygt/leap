import Layered.Check.WorkerEpilogue
import Layered.Check.InputNewWorld
import Layered.Check.WorkerCalls
import Layered.Builtins.Validate
import Layered.Check.CheckSoundness
import Layered.Check.DeclStreamSoundness
import Layered.Check.GenerateInner
import Layered.Nbe.Sound.NatOpEquations
import Layered.Check.KernelConsistent

/-!
# Checking-result conclusions and iterator facts for `parse.rs`

`DeclMetaleanSound`, the closed `Metalean` typing and `EnvWF` conclusion of a checked declaration; `all_true`, the
`Iterator::all` fact the settlement code reads; and the worker side of a flush: a checked job (`check_one_ok`), a
worker's coverage of its claimed ranges (`cover_spec`, `check_positions_ok`, `worker_loop_ok`, `worker_run_ok`) and the
settlement of one worker outcome (`keep_earliest_spec`, `settle_worker_outcome_ok`, `retire_snapshot_framing`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable denoteCoord ExprDenotes fixedSpellings
   litC litN)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- Closed `Metalean` typing and single-step `EnvWF` soundness conclusion for a checked declaration
`(d, value, thm)` at world `W` and generation context `g`. -/
abbrev DeclMetaleanSound (W : World) (g : GenContextC) (d : env.Decl)
    (value : Option U32) (thm : Bool) : Prop :=
  ∀ (L : LogicalWorld),
    WorldAgreesC W g (DeclInputNames W d value) L →
    L.ps = d.params.val → L.unsafe_ = false →
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      EnvWF (L.E.snoc (.axiom ty')) ∧
      (∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          ExprProjTeleOK L.E L.B L.nodes v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          EnvWF (L.E.snoc (.def ty' v')) ∧
          EnvWF (L.E.snoc (.opaque ty')) ∧
          (∀ v₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
            L.E[.nil] ⊢ v' ≡ v₂ : ty'))

/-- Dual of `Iter.any_false`: `StdModel.all` with a stateless predicate answering `true` only on
elements satisfying `Q` returns `true` only when every remaining element satisfies `Q`. -/
theorem all_true {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {pred : core.ops.function.FnMut P T Bool} {Q : T → Prop} {p0 : P}
    (hq : ∀ x b p', pred.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ (self : I) (p : P) (r : I), StdModel.all it pred self p = Result.ok (true, r) → p = p0 →
      ∀ x ∈ rest self, Q x := by
  partial_induct StdModel.all
  intro loop ih self p r h hp x hx
  subst hp
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil => rw [hr] at hx; cases hx
  | cons y ys =>
    rw [hr] at ho hrest hx
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hQ⟩ := hq y keep p1 hk
    cases keep with
    | false => simp [Aeneas.Std.uncurry_apply_pair] at h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hQ rfl
      · exact ih _ _ _ h rfl x (by rw [hrest]; exact hx)

/-- An accepted job keeps its result or trims its store and rewinds the terms to the worker's checkpoint. -/
theorem check_one_budget {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {job : parse.Job} {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    (h : parse.check_one t env1 store job base budget = Result.ok ((t', store', .Ok ()), budget')) :
    ∃ t1 store1,
      parse.check_job t env1 store job = Result.ok (t1, store1, .Ok ()) ∧
      ((t' = t1 ∧ store' = store1) ∨
        ((nbe.Store.release_values store1 = Result.ok store' ∨ nbe.Store.clear store1 = Result.ok store') ∧
          term.Terms.rewind t1 base = Result.ok t')) := by
  obtain ⟨next, keep, jobRun, exit⟩ := check_one_checkpoint h
  exact ⟨next, keep, jobRun, exit.imp (fun ⟨terms, storeEq, _⟩ => ⟨terms, storeEq⟩) And.symm⟩

/-- `parse::check_one` (`parse.rs:2609-2636`) returns `.Ok ()` only when `parse::check_job`
returns `.Ok ()` (the post-check memory-budget rewind/release cannot turn an `Err` into `Ok`). -/
theorem check_one_ok {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {job : parse.Job} {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    (h : parse.check_one t env1 store job base budget = Result.ok ((t', store', .Ok ()), budget')) :
    ∃ t1 store1,
      parse.check_job t env1 store job = Result.ok (t1, store1, .Ok ()) := by
  obtain ⟨t1, store1, run, _⟩ := check_one_budget h
  exact ⟨t1, store1, run⟩

/-- A worker returns its threaded store on acceptance and the default store on refusal. -/
def WorkerStorePost (accepted : Prop) (s : nbe.Store) {ε : Type} : core.result.Result Unit ε → Prop
  | .Ok () => accepted
  | .Err _ => nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s

/-- A refused check reports the failing job and returns a fresh store, regardless of the budget. -/
theorem check_one_err_store {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {job : parse.Job} {base : term.TermsCheckpoint} {err}
    {budget budget' : parse.CheckingBudget}
    (h : parse.check_one t env1 store job base budget = Result.ok ((t', store', .Err err), budget')) :
    nbe.Store.Insts.CoreDefaultDefault.default = Result.ok store' := by
  sorry

private theorem vec_push_val' {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem usize_wrapping_succ_le (x : Usize) :
    (x.wrapping_add 1#usize).val ≤ x.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_le _ _

/-- `parse::cover` (`parse.rs:2373-2378`) extends the covered interval list by `position` only:
every index `p` inside any interval `r ∈ covered'` either equals `position` or was already inside
some interval `r0 ∈ covered`. -/
theorem cover_spec {covered covered' : alloc.vec.Vec (Usize × Usize)} {position : Usize}
    (h : parse.cover covered position = Result.ok covered') :
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
      p = position.val ∨
      ∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val := by
  unfold parse.cover at h
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at h
  obtain ⟨⟨o, last_mut_back⟩, hlast, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.last_mut at hlast
  split at hlast
  · rename_i hrev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlast)
    dsimp only at h
    have hsucc := usize_wrapping_succ_le position
    have hpush := vec_push_val' h
    have hcov_nil : covered.val = [] := by
      have h1 : covered.slice.val = [] := by
        have := congrArg List.reverse hrev
        simpa using this
      exact h1
    intro r p hr hlo hhi
    rw [hpush, hcov_nil] at hr
    simp only [List.nil_append, List.mem_singleton] at hr
    subst hr
    dsimp only at hlo hhi
    left; omega
  · rename_i seg revInit hrev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlast)
    have hcov_eq : covered.val = revInit.reverse ++ [seg] := by
      have h1 : covered.slice.val = revInit.reverse ++ [seg] := by
        have := congrArg List.reverse hrev
        simpa using this
      exact h1
    rcases seg with ⟨st, en⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    by_cases heq : en = position
    · subst heq
      simp only [↓reduceIte] at h
      have hsucc := usize_wrapping_succ_le en
      cases Result.ok_injective h
      intro r p hr hlo hhi
      have hval : ∀ {α : Type} (l : List α) (hl : l.length ≤ Usize.max),
          ({ slice := Slice.from l hl } : alloc.vec.Vec α).val = l := fun l hl => Slice.from_val l hl
      rw [hval] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr_init | rfl
      · exact .inr ⟨r, by rw [hcov_eq]; exact List.mem_append_left _ hr_init, hlo, hhi⟩
      · dsimp only at hlo hhi
        by_cases hp : p = en.val
        · exact .inl hp
        · exact .inr ⟨(st, en), by rw [hcov_eq]; exact List.mem_append_right _ (.head _),
            hlo, by dsimp only; omega⟩
    · simp only [heq, ↓reduceIte] at h
      have hsucc := usize_wrapping_succ_le position
      have hpush := vec_push_val' h
      intro r p hr hlo hhi
      rw [hpush] at hr
      have hval : ∀ {α : Type} (l : List α) (hl : l.length ≤ Usize.max),
          ({ slice := Slice.from l hl } : alloc.vec.Vec α).val = l := fun l hl => Slice.from_val l hl
      rw [hval] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr_init | rfl) | rfl
      · exact .inr ⟨r, by rw [hcov_eq]; exact List.mem_append_left _ hr_init, hlo, hhi⟩
      · exact .inr ⟨(st, en), by rw [hcov_eq]; exact List.mem_append_right _ (.head _), hlo, hhi⟩
      · dsimp only at hlo hhi; left; omega

/-- Inner loop of `parse::check_positions` (`parse.rs:2594-2605`): threads a step invariant
`I : term.Terms → nbe.Store → Prop` preserved across every `.Ok ()` `parse::check_one` call on jobs
in `jobs`. Returns `res = .Ok () → I t' store'`, and certifies that every position `p` covered by
`covered'` either was already covered by `covered` or corresponds to a job `jobs[order[p]]` that
passed `parse::check_one` with `.Ok ()` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem check_positions_loop_ok (jobs : Slice parse.Job) (order : Slice Usize)
    (env1 : env.Environment) (base : term.TermsCheckpoint) (end_ : Usize)
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1) :
    ∀ (t : term.Terms) (store : nbe.Store) (covered : alloc.vec.Vec (Usize × Usize))
      (budget : parse.CheckingBudget) (position : Usize)
      (t' : term.Terms) (store' : nbe.Store)
      (res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic)))
      (covered' : alloc.vec.Vec (Usize × Usize)) (budget' : parse.CheckingBudget),
      I t store →
      parse.check_positions_loop jobs order t env1 store covered base budget end_ position =
        Result.ok (t', store', res, covered', budget') →
      WorkerStorePost (I t' store') store' res ∧
      ∀ (r : Usize × Usize) (p : Nat),
        r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
        (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
        (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
           (bud0 bud1 : parse.CheckingBudget),
          I t0 st0 ∧
          order.val[p]? = some orig_idx ∧
          jobs.val[orig_idx.val]? = some job ∧
          parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  partial_induct parse.check_positions_loop
  intro loop ih t store covered budget position t' store' res covered' budget' hI h
  beta_reduce at h
  split at h
  · obtain ⟨orig_idx, horig, h⟩ := bind_eq_ok h
    obtain ⟨job, hjob, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨t1, st1, r1⟩, bud1⟩, hco, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨-, rfl, rfl, rfl, -⟩ := hinj
      exact ⟨check_one_err_store hco, fun r p hr hlo hhi => .inl ⟨r, hr, hlo, hhi⟩⟩
    | Ok u =>
      cases u
      obtain ⟨cov1, hcov1, h⟩ := bind_eq_ok h
      obtain ⟨pos1, _, h⟩ := bind_eq_ok h
      have hjobEq : jobs.val[orig_idx.val]? = some job := Layered.Nbe.slice_index_usize_eq hjob
      have hI1 : I t1 st1 := hStep t t1 store st1 job budget bud1 hI (List.mem_of_getElem? hjobEq) hco
      obtain ⟨hIend, hcovEnd⟩ := ih t1 st1 cov1 bud1 pos1 t' store' res covered' budget' hI1 h
      refine ⟨hIend, fun r p hr hlo hhi => ?_⟩
      rcases hcovEnd r p hr hlo hhi with ⟨r1, hr1, hlo1, hhi1⟩ | hchecked
      · rcases cover_spec hcov1 r1 p hr1 hlo1 hhi1 with rfl | hold
        · exact .inr ⟨orig_idx, job, t, t1, store, st1, budget, bud1, hI,
            Layered.Nbe.slice_index_usize_eq horig, hjobEq, hco⟩
        · exact .inl hold
      · exact .inr hchecked
  · have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hinj
    exact ⟨hI, fun r p hr hlo hhi => .inl ⟨r, hr, hlo, hhi⟩⟩

/-- `parse::check_positions` (`parse.rs:2582-2605`): threads step invariant `I` across all checked
positions in `range` and certifies every newly covered position `p` in `covered'` passed
`parse::check_one` with `.Ok ()` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem check_positions_ok {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {jobs : Slice parse.Job} {order : Slice Usize}
    {range : Usize × Usize} {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {base : term.TermsCheckpoint} {budget budget' : parse.CheckingBudget}
    {res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))}
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1)
    (hI : I t store)
    (h : parse.check_positions t env1 store jobs order range covered base budget =
      Result.ok ((t', store', res), covered', budget')) :
    WorkerStorePost (I t' store') store' res ∧
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
      (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
      (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
         (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        order.val[p]? = some orig_idx ∧
        jobs.val[orig_idx.val]? = some job ∧
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  unfold parse.check_positions at h
  rcases range with ⟨st, en⟩
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨t1, s1, r1, cov1, bud1⟩, hloop, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := hinj
  exact check_positions_loop_ok jobs order env1 base en I hStep t store covered budget st
    t1 s1 r1 cov1 bud1 hI hloop

/-- `parse::worker_loop` loop (`parse.rs:2503-2512`): threads step invariant `I` across all claimed
ranges and certifies every newly covered position `p` in `covered'` passed `parse::check_one` with
`.Ok ()` on `jobs[order[p]]` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem worker_loop_loop_ok {T0 : Type} (RangesInst : parse.Ranges T0)
    (jobs : Slice parse.Job) (order : Slice Usize) (env1 : env.Environment)
    (base : term.TermsCheckpoint) (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1) :
    ∀ (ranges : T0) (terms : term.Terms) (store : nbe.Store)
      (progress : parse.Progress) (covered : alloc.vec.Vec (Usize × Usize))
      (terms' : term.Terms) (store' : nbe.Store)
      (res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic)))
      (ranges' : T0) (progress' : parse.Progress) (covered' : alloc.vec.Vec (Usize × Usize)),
      I terms store →
      parse.worker_loop_loop RangesInst jobs order ranges terms env1 store base progress covered =
        Result.ok (terms', store', res, ranges', progress', covered') →
      WorkerStorePost (I terms' store') store' res ∧
      ∀ (r : Usize × Usize) (p : Nat),
        r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
        (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
        (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
           (bud0 bud1 : parse.CheckingBudget),
          I t0 st0 ∧
          order.val[p]? = some orig_idx ∧
          jobs.val[orig_idx.val]? = some job ∧
          parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  partial_induct parse.worker_loop_loop
  intro loop ih ranges terms store progress covered terms' store' res ranges' progress' covered'
    hI h
  beta_reduce at h
  obtain ⟨⟨o, ranges1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, rfl, rfl, -, -, rfl⟩ := hinj
    exact ⟨hI, fun r p hr hlo hhi => .inl ⟨r, hr, hlo, hhi⟩⟩
  | some range =>
    rcases range with ⟨i, j⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨t1, st1, r1⟩, cov1, cb⟩, hcp, h⟩ := bind_eq_ok h
    obtain ⟨hI1_ok, hcov1⟩ := check_positions_ok I hStep hI hcp
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl, rfl, -, -, rfl⟩ := hinj
      exact ⟨hI1_ok, hcov1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hr1Ok : r1 = .Ok () := by
        cases r1 with
        | Err _ => simp [core.result.Result.is_err] at hb
        | Ok u => cases u; rfl
      have hI1 : I t1 st1 := by simpa only [hr1Ok, WorkerStorePost] using hI1_ok
      obtain ⟨hIend, hcovEnd⟩ := ih ranges1 t1 st1 { «at» := i1, budget := cb } cov1
        terms' store' res ranges' progress' covered' hI1 h
      refine ⟨hIend, fun r p hr hlo hhi => ?_⟩
      rcases hcovEnd r p hr hlo hhi with ⟨r1, hr1, hlo1, hhi1⟩ | hchecked
      · exact hcov1 r1 p hr1 hlo1 hhi1
      · exact .inr hchecked

/-- `parse::worker_loop` (`parse.rs:2492-2512`): threads step invariant `I` and certifies every
newly covered position `p` in `covered'` passed `parse::check_one` with `.Ok ()` on
`jobs[order[p]]` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem worker_loop_ok {T0 : Type} (RangesInst : parse.Ranges T0)
    {terms terms' : term.Terms} {env1 : env.Environment} {store store' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges ranges' : T0}
    {base : term.TermsCheckpoint} {progress progress' : parse.Progress}
    {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))}
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1)
    (hI : I terms store)
    (h : parse.worker_loop RangesInst terms env1 store jobs order ranges base progress covered =
      Result.ok ((terms', store', res), ranges', progress', covered')) :
    WorkerStorePost (I terms' store') store' res ∧
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
      (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
      (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
         (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        order.val[p]? = some orig_idx ∧
        jobs.val[orig_idx.val]? = some job ∧
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  unfold parse.worker_loop at h
  obtain ⟨⟨t1, s1, r1, rg1, p1, cov1⟩, hloop, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hinj
  exact worker_loop_loop_ok RangesInst jobs order env1 base I hStep ranges terms store progress
    covered t1 s1 r1 rg1 p1 cov1 hI hloop

/-- `parse::worker_run` (`parse.rs:2538-2555`): starts from an empty `covered` vector and threads
step invariant `I` from `(state.terms, state.store)`, so EVERY position `p` inside any interval
`r ∈ covered` passed `parse::check_one` with `.Ok ()` on `state.jobs[state.order[p]]` from a state
`(t0, st0)` satisfying `I t0 st0`. -/
theorem worker_run_ok {R : Type} (RangesInst : parse.Ranges R)
    {state : parse.WorkerState R} {progress progress' : parse.Progress}
    {res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))}
    {store' : nbe.Store} {covered : alloc.vec.Vec (Usize × Usize)}
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ state.jobs.val →
      parse.check_one t0 state.env st0 job state.base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1)
    (hI : I state.terms state.store)
    (h : parse.worker_run RangesInst state progress =
      Result.ok ((res, store', covered), progress')) :
    WorkerStorePost (∃ terms', I terms' store') store' res ∧
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered.val → r.1.val ≤ p → p < r.2.val →
      ∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        state.order.val[p]? = some orig_idx ∧
        state.jobs.val[orig_idx.val]? = some job ∧
        parse.check_one t0 state.env st0 job state.base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) := by
  unfold parse.worker_run at h
  obtain ⟨⟨⟨t1, s1, r1⟩, rg1, p1, cov1⟩, hloop, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hinj
  obtain ⟨hIend, hcov⟩ := worker_loop_ok RangesInst I hStep hI hloop
  refine ⟨by cases r1 with | Ok u => cases u; exact ⟨t1, hIend⟩ | Err _ => exact hIend, fun r p hr hlo hhi => ?_⟩
  rcases hcov r p hr hlo hhi with ⟨r0, hr0, _, _⟩ | hchecked
  · simp [alloc.vec.Vec.new] at hr0
  · exact hchecked

/-- `parse::keep_earliest` (`parse.rs:2407-2411`) never drops a failure: its output is always
`some best` with `best.1.val ≤ failure.1.val` (and `≤ s.1.val` if `slot = some s`). -/
theorem keep_earliest_spec
    {slot out : Option (Usize × (error_ast.Error error.Diagnostic))}
    {failure : Usize × (error_ast.Error error.Diagnostic)}
    (h : parse.keep_earliest slot failure = Result.ok out) :
    ∃ best, out = some best ∧
      best.1.val ≤ failure.1.val ∧
      (∀ s, slot = some s → best.1.val ≤ s.1.val) := by
  unfold parse.keep_earliest at h
  rcases failure with ⟨fi, fe⟩
  simp only [core.option.Option.as_ref, Aeneas.Std.uncurry_apply_pair, bind_ok] at h
  cases slot with
  | none =>
    simp only [core.option.Option.is_none_or, bind_ok, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨(fi, fe), rfl, Nat.le_refl _, fun _ h' => by cases h'⟩
  | some s =>
    rcases s with ⟨si, se⟩
    simp only [core.option.Option.is_none_or,
      parse.keep_earliest.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairUsizeErrorDiagnosticBool.call_once,
      Aeneas.Std.uncurry_apply_pair, bind_ok] at h
    by_cases hlt : fi < si
    · simp only [hlt, decide_true, ↓reduceIte] at h
      cases Result.ok_injective h
      refine ⟨(fi, fe), rfl, Nat.le_refl _, fun s' hs => ?_⟩
      cases hs
      exact Nat.le_of_lt (by simpa using hlt)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      refine ⟨(si, se), rfl, ?_, fun s' hs => by cases hs; exact Nat.le_refl _⟩
      exact Nat.le_of_not_lt (by simpa [UScalar.lt_equiv] using hlt)

/-- `parse::settle_worker_outcome` (`parse.rs:2397-2404`) returns `failure = none` only when the
worker completed normally (`received = some (.Ok (), store, ...)`). A missing/panicked worker
(`none`) or an error worker (`some (.Err e, ...)`) always yields `failure = some _`. -/
theorem settle_worker_outcome_ok
    {received : Option ((core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))) ×
      nbe.Store × Bool × Bool × (alloc.vec.Vec (Usize × Usize)))}
    {maybe_store : Option nbe.Store} {large_release lost : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (h : parse.settle_worker_outcome received =
      Result.ok (none, maybe_store, large_release, lost, covered)) :
    ∃ store,
      received = some (.Ok (), store, large_release, lost, covered) ∧
      maybe_store = some store := by
  unfold parse.settle_worker_outcome at h
  cases received with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some t =>
    rcases t with ⟨r, store, lr, pan, cov⟩
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.err] at h
    cases r with
    | Ok u =>
      cases u
      simp only [bind_ok] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hinj
      exact ⟨store, rfl, rfl⟩
    | Err e =>
      simp only [bind_ok] at h
      cases Result.ok_injective h

private theorem retire_snapshot_framing {e e' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot e lease = Result.ok e') :
    e'.decls = e.decls ∧ e'.name_map = e.name_map ∧ e'.checking_cache = e.checking_cache := by
  unfold env.Environment.retire_snapshot at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

end Layered.Check
