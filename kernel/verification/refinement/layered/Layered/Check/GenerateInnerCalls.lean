import Layered.Check.PackageVerdicts
import Layered.Check.FreshEngine
import Layered.Check.Iter

/-! # Context and store selection at the checker binds of inductive generation -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Nbe.Physical
namespace Layered.Check

/-- Inputs on both sides of the context capture and the package-store selection. -/
structure PackageCapture (entry : parse.Input) where
  ctx : synthetic.Context
  captured : parse.Input
  selected : nbe.Store
  taken : parse.Input
  capture : parse.views.Input.context entry = ok (ctx, captured)
  selectStore : parse.Input.package_store captured ctx = ok (selected, taken)

/-- The selected map is justified at this checker, including a generation change between stages. -/
theorem PackageCapture.checker_native {entry : parse.Input} (p : PackageCapture entry) {ck : check.Checker}
    (cache : KnownResolutions entry.env entry.context entry.context.known)
    (checks : HolderOK entry.t entry.env entry.checks.verdict_known entry.checks.native)
    (base : HolderOK entry.t entry.env entry.base_verdicts.1 entry.base_verdicts.2)
    (ht : ck.en.t = p.taken.t) (he : ck.en.env = p.taken.env) (hc : ck.en.context = p.ctx) :
    VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native ∧
    NativeOK (engineWorld ck.en) ⟨p.selected, p.taken.env⟩ := by
  obtain ⟨shape, _, known, _⟩ := input_context_fields cache p.capture
  have ht0 : p.captured.t = entry.t := by rw [shape]
  have he0 : p.captured.env = entry.env := by rw [shape]
  have hs0 : p.captured.checks = entry.checks := by rw [shape]
  have hb0 : p.captured.base_verdicts = entry.base_verdicts := by rw [shape]
  obtain ⟨_, _, _, take, _, _, _, valid, _⟩ := package_store_frame known
    (by simpa only [ht0, he0, hs0] using checks) (by simpa only [ht0, he0, hb0] using base) p.selectStore
  have v : VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native := by
    rw [ht, he, hc, take]; exact valid
  exact ⟨v, v.nativeOK_for⟩

/-- The terms, environment and checks of a stage capture are those of its entry. -/
theorem PackageCapture.fields {entry : parse.Input} (p : PackageCapture entry) :
    p.taken.t = entry.t ∧ p.taken.env = entry.env ∧ p.captured.checks = entry.checks := by
  obtain ⟨shape, -⟩ := input_context_progress p.capture
  obtain ⟨_, _, _, htk, _⟩ := package_store_fields p.selectStore
  rw [htk, shape]
  exact ⟨rfl, rfl, rfl⟩

/-- At a capture from an idle input with a clean cache, the live environment invariant holds at the
captured context, over any terms. -/
theorem PackageCapture.envCtx {entry : parse.Input} (p : PackageCapture entry) (cache : CachedContextOK entry)
    (unpacked : entry.env.name_map.flat = none) (route : SpellingRouteTotal entry) :
    ∀ (t' : term.Terms) (rows' : U32 → Option env.Decl),
      EnvOK t' p.taken.env synthetic.Context.LIVE rows' → EnvOK t' p.taken.env p.ctx rows' := by
  intro t' rows' live
  obtain ⟨-, he, -⟩ := p.fields
  rw [he] at live ⊢
  exact input_context_envOK live cache unpacked route p.capture

/-- The locals a checker saves before handing back its parts are the engine's locals. -/
theorem saved_locals_eq {en : nbe.Engine} {s : Slice (U32 × Option U32)} {sl : alloc.vec.Vec (U32 × Option U32)}
    (hs : nbe.Engine.impl.locals en = ok s)
    (hsl : alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s = ok sl) : sl = en.locals := by
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) (alloc.vec.Vec.deref en.locals)
    (fun _ _ => rfl)
  rw [hsl, WP.spec_ok] at hsp
  exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using (congrArg Slice.val hsp).symm)

/-- Successful generation takes four checker stores. Dependencies use a fifth context capture. -/
theorem generate_inner_calls {inp out : parse.Input} {inds ctors names decls recursive reflexive result indexLevels}
    (run : inductive.generate_inner inp inds ctors names =
      ok (.Ok (decls, recursive, reflexive, result, indexLevels), out)) :
    ∃ t i ps levels formerParams local1 binders1 local2 binders2 formCtorNames shapes onlyProp
      k recPs elim, ∃ p1 : PackageCapture {inp with t}, ∃ ck1 end1 before2, ∃ p2 : PackageCapture before2, ∃
      ck2 end2 before3, ∃ p3 : PackageCapture before3, ∃ ck3, ∃ end3 : check.Checker, ∃ t4 e4, ∃
      p4 : PackageCapture {p3.taken with t := t4, env := e4, checks := end3.en.s}, ∃ ck4 end4
      depCtx depInput known without declared checked,
      Slice.index_usize inds 0#usize = ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      local2 = end2.en.locals ∧ binders2 = end2.en.local_binders ∧ term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = ok (levels, t) ∧
      check.Checker.with_safety p1.taken.t p1.taken.env p1.ctx p1.selected ps i.d.unsafe_ = ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        ok (.Ok (result, indexLevels), end1, formerParams) ∧
      inductive.has_recursive_ctor end1.en.t p1.taken.env ctors (alloc.vec.Vec.deref formCtorNames) = ok recursive ∧
      inductive.declare_checked_inductives {p1.taken with t := end1.en.t, checks := end1.en.s}
        inds ctors (alloc.vec.Vec.deref formCtorNames) recursive result (alloc.vec.Vec.deref indexLevels) = ok (.Ok (), before2) ∧
      check.Checker.continuing p2.taken.t p2.taken.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 = ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result (alloc.vec.Vec.deref formCtorNames) .Positive = ok (.Ok (reflexive, shapes), end2) ∧
      inductive.declare_constructors {p2.taken with t := end2.en.t, checks := end2.en.s}
        ctors i.params = ok (.Ok (), before3) ∧
      check.Checker.continuing p3.taken.t p3.taken.env p3.ctx p3.selected ps i.d.unsafe_ local2 binders2 = ok ck3 ∧
      inductive.eliminates_only_into_prop ck3 inds ctors (alloc.vec.Vec.deref formerParams) result = ok (.Ok onlyProp, end3) ∧
      (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq end3.en.t result 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let ctor ← Slice.index_usize ctors 0#usize
              ok (end3, decide (ctor.fields = 0#usize))
            else ok (end3, false)
          else ok (end3, false)
        else ok (end3, false)) = ok (end3, k) ∧
      (if onlyProp then ok (end3.en.t, p3.taken.env, ps, 0#u32) else do
          let (freshName, nextEnv) ← inductive.fresh_universe p3.taken.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level end3.en.t (.Param freshName)
          ok (nextTerms, nextEnv, recParams, elimLevel)) = ok (t4, e4, recPs, elim) ∧
      check.Checker.with_safety p4.taken.t p4.taken.env p4.ctx p4.selected recPs i.d.unsafe_ = ok ck4 ∧
      inductive.recursor_declarations ck4 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) k elim = ok (.Ok decls, end4) ∧
      parse.views.Input.context {p4.taken with t := end4.en.t, checks := end4.en.s} = ok (depCtx, depInput) ∧
      synthetic.Context.impl.known depCtx = ok known ∧
      inductive.dependencies.check depInput known inds ctors (alloc.vec.Vec.deref decls) = ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = ok without ∧
      inductive.declare depInput (alloc.vec.Vec.deref without) = ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared (alloc.vec.Vec.deref decls) = ok (.Ok (), checked) ∧
      inductive.install_rules checked (alloc.vec.Vec.deref decls) = ok out := by
  unfold inductive.generate_inner at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default, check.Checker.into_parts, nbe.Engine.into_parts] at run
  obtain ⟨table, collectEq, run⟩ := bind_eq_ok run
  obtain ⟨i, at0, run⟩ := bind_eq_ok run
  simp only [at0, bind_ok] at run
  obtain ⟨ps, clone0, run⟩ := bind_eq_ok run
  obtain ⟨⟨levels, t⟩, paramsEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨ctx1, cap1⟩, capEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨store1, take1⟩, sel1, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms1, empty1⟩, termsEq1, run⟩ := bind_eq_ok run
  have termsSame1 := take_terms termsEq1
  subst terms1
  obtain ⟨vp1, clone1, run⟩ := bind_eq_ok run
  simp only [clone1, bind_ok] at run
  obtain ⟨ck1, open1, run⟩ := bind_eq_ok run
  obtain ⟨⟨r1, end1, params⟩, formers, run⟩ := bind_eq_ok run
  obtain ⟨ls, lsEq1, run⟩ := bind_eq_ok run
  obtain ⟨local1, localEq1, run⟩ := bind_eq_ok run
  obtain ⟨bs1, bsEq1, run⟩ := bind_eq_ok run
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok v =>
  rcases v with ⟨res, ils⟩
  dsimp only at run
  obtain ⟨rec, recursiveEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d2, before2⟩, declare2, run⟩ := bind_eq_ok run
  cases d2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨ctx2, cap2⟩, capEq2, run⟩ := bind_eq_ok run
  obtain ⟨⟨store2, take2⟩, sel2, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms2, empty2⟩, termsEq2, run⟩ := bind_eq_ok run
  have termsSame2 := take_terms termsEq2
  subst terms2
  obtain ⟨ck2, open2, run⟩ := bind_eq_ok run
  obtain ⟨⟨r2, end2⟩, ctorsEq, run⟩ := bind_eq_ok run
  obtain ⟨ls2, lsEq2, run⟩ := bind_eq_ok run
  obtain ⟨local2, localEq2, run⟩ := bind_eq_ok run
  obtain ⟨bs2, bsEq2, run⟩ := bind_eq_ok run
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok v =>
  rcases v with ⟨refl, shapes⟩
  dsimp only at run
  obtain ⟨⟨d3, before3⟩, declare3, run⟩ := bind_eq_ok run
  cases d3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨ctx3, cap3⟩, capEq3, run⟩ := bind_eq_ok run
  obtain ⟨⟨store3, take3⟩, sel3, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms3, empty3⟩, termsEq3, run⟩ := bind_eq_ok run
  have termsSame3 := take_terms termsEq3
  subst terms3
  obtain ⟨ck3, open3, run⟩ := bind_eq_ok run
  obtain ⟨⟨r3, end3⟩, elimProp, run⟩ := bind_eq_ok run
  obtain ⟨⟨post3, k⟩, flag, run⟩ := bind_eq_ok run
  have peer : post3 = end3 := by
    split at flag
    · obtain ⟨b, _, flag⟩ := bind_eq_ok flag
      split at flag
      · split at flag
        · obtain ⟨c, _, flag⟩ := bind_eq_ok flag
          exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
        · exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
      · exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
    · exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
  subst post3
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok prop =>
  obtain ⟨⟨t4, e4, rps, elim⟩, branch, run⟩ := bind_eq_ok run
  obtain ⟨⟨ctx4, cap4⟩, capEq4, run⟩ := bind_eq_ok run
  obtain ⟨⟨store4, take4⟩, sel4, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms4, empty4⟩, termsEq4, run⟩ := bind_eq_ok run
  have termsSame4 := take_terms termsEq4
  subst terms4
  obtain ⟨vp4, clone4, run⟩ := bind_eq_ok run
  obtain ⟨ck4, open4, run⟩ := bind_eq_ok run
  obtain ⟨⟨r4, end4⟩, recs, run⟩ := bind_eq_ok run
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok ds =>
  obtain ⟨⟨depCtx, depInput⟩, depCapture, run⟩ := bind_eq_ok run
  obtain ⟨known, key, run⟩ := bind_eq_ok run
  obtain ⟨dep, deps, run⟩ := bind_eq_ok run
  cases dep with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨without, withoutEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d, declared⟩, declareD, run⟩ := bind_eq_ok run
  cases d with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨cr, checked⟩, checkD, run⟩ := bind_eq_ok run
  cases cr with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨last, install, run⟩ := bind_eq_ok run
  obtain ⟨ret, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have fields := core.result.Result.Ok.inj ret
  simp only [Prod.mk.injEq] at fields
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fields
  rw [vec_clone_ok (fun _ => rfl) rps] at clone4
  cases Result.ok_injective clone4
  rw [vec_clone_ok (fun _ => rfl) ps] at clone1
  cases Result.ok_injective clone1
  rw [vec_clone_ok (fun _ => rfl) i.d.params] at clone0
  rw [vec_clone_ok (fun _ => rfl) end1.en.local_binders] at bsEq1
  rw [vec_clone_ok (fun _ => rfl) end2.en.local_binders] at bsEq2
  have namesEq : table.val = inds.val.map (·.d.name) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at collectEq
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collectEq
    obtain ⟨l, hl, collectEq⟩ := bind_eq_ok collectEq
    have hl' := iterToList_spec (map_pops
      (f := inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
      (g := fun _ (x : inductive.Ind) => x.d.name)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
        (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
    split at collectEq
    · cases Result.ok_injective collectEq
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest]
    · simp at collectEq
  exact ⟨t, i, ps, levels, params, local1, bs1, local2, bs2, table, shapes, prop, k, rps, elim,
    ⟨_, _, _, _, capEq1, sel1⟩, ck1, end1, before2, ⟨_, _, _, _, capEq2, sel2⟩, ck2, end2, before3,
    ⟨_, _, _, _, capEq3, sel3⟩, ck3, end3, t4, e4, ⟨_, _, _, _, capEq4, sel4⟩, ck4, end4,
    depCtx, depInput, known, without, declared, checked, at0, (Result.ok_injective clone0).symm, namesEq,
    saved_locals_eq lsEq1 localEq1, (Result.ok_injective bsEq1).symm, saved_locals_eq lsEq2 localEq2,
    (Result.ok_injective bsEq2).symm, paramsEq, open1, formers, recursiveEq, declare2, open2, ctorsEq,
    declare3, open3, elimProp, flag, branch, open4, recs, depCapture, key, deps, withoutEq, declareD, checkD, install⟩

/-- The state returned by checking computation rules, including captures between recursors. -/
structure RuleCheckFrame (entry out : parse.Input) : Prop where
  fields : out = { entry with
    t := out.t
    checks := out.checks
    context := out.context
    context_source := out.context_source
    context_reset := out.context_reset
    generations := out.generations }
  generations : entry.generations.val ≤ out.generations.val
  cached : CachedContextOK entry → CachedContextOK out
  reuseOrFresh : out.context = entry.context ∨ entry.generations.val < out.context.generation.val

private theorem RuleCheckFrame.trans {a b c} (ab : RuleCheckFrame a b) (bc : RuleCheckFrame b c) :
    RuleCheckFrame a c := by
  refine ⟨?_, ab.generations.trans bc.generations, bc.cached ∘ ab.cached, ?_⟩
  · rw [bc.fields, ab.fields]
  · rcases bc.reuseOrFresh with same | fresh
    · rw [same]; exact ab.reuseOrFresh
    · exact .inr (Nat.lt_of_le_of_lt ab.generations fresh)

theorem check_recursor_rules_frame {entry out : parse.Input} {d r}
    (h : inductive.check_recursor_rules entry d = ok (r, out)) :
    RuleCheckFrame entry out := by
  unfold inductive.check_recursor_rules at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, check.Checker.into_parts, nbe.Engine.into_parts] at h
  obtain ⟨⟨ctx, captured⟩, cap, h⟩ := bind_eq_ok h
  obtain ⟨⟨selected, taken⟩, store, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, ck⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨shape, same, _, count, choice⟩ := input_context_progress cap
  obtain ⟨_, _, _, take, _⟩ := package_store_fields store
  rw [take]
  refine ⟨?_, count, fun cache => (input_context_cached cache cap).2.2, ?_⟩
  · rw [shape]
  · exact same ▸ choice

private theorem check_computation_rules_loop_frame :
    ∀ it inp res, inductive.check_computation_rules_loop it inp = ok res →
      RuleCheckFrame inp res.2 := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih it inp res run
  obtain ⟨⟨o, it'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, Nat.le_refl _, id, .inl rfl⟩
  | some d =>
    obtain ⟨⟨r, checked⟩, hr, run⟩ := bind_eq_ok run
    have step := check_recursor_rules_frame hr
    cases r with
    | Err _ => cases Result.ok_injective run; exact step
    | Ok _ => exact step.trans (ih _ _ _ run)

theorem check_computation_rules_frame {inp out : parse.Input} {recs r}
    (run : inductive.check_computation_rules inp recs = ok (r, out)) :
    RuleCheckFrame inp out := by
  unfold inductive.check_computation_rules at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  exact check_computation_rules_loop_frame _ _ _ run

#print axioms check_computation_rules_frame

end Layered.Check
