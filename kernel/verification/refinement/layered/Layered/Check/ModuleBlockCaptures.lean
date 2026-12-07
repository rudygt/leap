import Layered.Check.ModuleReceiverRows
import Layered.Check.GenerateInnerCalls
import ModuleTheory.BlockTransport

/-! # Physical captures for inductive block transport -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.SessionTheory Leap.ModuleTheory Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Terms

/-- Physical captures supply rule-spine fuel by decoding the occupied cells
on both sides of the actual placement. -/
private theorem physical_ruleSpinesPlaced
    {L L' : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} (store : StoreOK L s) (targetStore : StoreOK L' s')
    {a b : Cells Nat} {ρ : Reloc} {rhs : Nat}
    (source : ∀ i, a.node i = (arenaCell s.nodes i).map physicalNodeV)
    (target : ∀ i, b.node i = (arenaCell s'.nodes i).map physicalNodeV)
    (sourceCount : a.nodeCount = arenaLen s.nodes)
    (targetCount : b.nodeCount = arenaLen s'.nodes)
    (root : (a.node rhs).isSome) (tree : TreePlaced a b ρ rhs) :
    RuleSpinesPlaced a b ρ (ruleRank s.nodes) (ruleRank s'.nodes) rhs := by
  obtain ⟨occupied, app, _, bounded⟩ :=
    store.terms.physicalRuleRanks a source sourceCount root
  obtain ⟨cell, atRoot⟩ := Option.isSome_iff_exists.mp root
  have targetRoot : (b.node (ρ.node rhs)).isSome :=
    Option.isSome_iff_exists.mpr ⟨_, tree.node .root atRoot⟩
  obtain ⟨_, targetApp, _, _⟩ :=
    targetStore.terms.physicalRuleRanks b target targetCount targetRoot
  refine ⟨occupied, app, fun h => (targetApp h).1, bounded, ?_⟩
  intro i below
  obtain ⟨cell, read⟩ := Option.isSome_iff_exists.mp (occupied below)
  have placed := tree.node below read
  rw [target] at placed
  obtain ⟨raw, atRaw, _⟩ := Option.map_eq_some_iff.mp placed
  rw [targetCount]
  exact targetStore.terms.ruleRank_spec.2.2 atRaw

end Layered.Terms

namespace Layered.Check.ModuleCodec

open Layered.Terms Leap.Refinement.Terms

/-- The selected checker store does not change captured cells or the view
that resolved the package's operands. -/
theorem _root_.Layered.Check.PackageCapture.module_view {entry : parse.Input}
    (capture : PackageCapture entry) :
    artifactCells capture.taken = artifactCells entry ∧ capture.taken.views = entry.views := by
  obtain ⟨actual, _, _⟩ := input_context_progress capture.capture
  obtain ⟨_, _, _, taken, _, _⟩ := package_store_fields capture.selectStore
  rw [taken, actual]
  exact ⟨rfl, rfl⟩

/-- Fixed support at a flat block stage reads the owner and visibility route
of the very package consumed by the checker. -/
theorem _root_.Layered.Check.PackageCapture.module_scope {entry : parse.Input}
    (capture : PackageCapture entry) {rows : U32 → Option env.Decl} (table : EnvRows entry.env rows)
    (cache : CachedContextOK entry) (nameMap : entry.env.name_map.flat = none)
    (route : SpellingRouteTotal entry) :
    ScopedContextAt capture.taken rows capture.ctx := by
  have scope := context_scoped table cache
    (fun _ fixed => spelling_returns table nameMap route fixed) capture.capture
  have envAt := capture.fields.2.1
  have viewAt := capture.module_view.2
  simpa only [ScopedContextAt, ViewSpellingAt, envAt, viewAt, show
    parse.views.Input.visible_constant capture.taken = parse.views.Input.visible_constant entry from by
      funext key
      unfold parse.views.Input.visible_constant
      rw [viewAt]] using scope

/-- The selected checker reports the spelling at its own capture. A
preceding frame may preserve the view and table while opening new term cells. -/
theorem _root_.Layered.Check.PackageCapture.checker_spelling {entry source : parse.Input}
    (capture : PackageCapture entry) {rows : U32 → Option env.Decl} (table : EnvRows source.env rows)
    (cache : CachedContextOK entry) (nameMap : source.env.name_map.flat = none)
    (route : SpellingRouteTotal source) (envFrame : entry.env = source.env)
    (viewFrame : entry.views = source.views) {ck : check.Checker}
    (envAt : ck.en.env = capture.taken.env) (ctxAt : ck.en.context = capture.ctx) :
    ∀ text, SpellingText text → ∀ key,
      synthetic.resolve ck.en.env ck.en.context text = Result.ok (some key) ↔
        ViewSpellingAt source rows text key := by
  have scope := capture.module_scope (envFrame.symm ▸ table) cache (envFrame.symm ▸ nameMap)
    (route.of_frame viewFrame (fun _ _ => by rw [envFrame]))
  intro text spelling key
  rw [envAt, ctxAt, scope text spelling key]
  have envSame := capture.fields.2.1.trans envFrame
  have viewsSame := capture.module_view.2.trans viewFrame
  have visible : parse.views.Input.visible_constant capture.taken key =
      parse.views.Input.visible_constant source key := by
    unfold parse.views.Input.visible_constant
    rw [viewsSame]
  simp only [ViewSpellingAt, envSame, viewsSame, visible]

/-- Discovery opens the former's parameters in the checker at the
actual package capture. The returned state keeps that capture's environment
and view, with the terms and store from parameter opening. -/
theorem nested_new_capture {entry output : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {nested : inductive.Nested}
    (call : inductive.Nested.new entry inds ctors = Result.ok (.Ok nested, output)) :
    ∃ (former : inductive.Ind) (terms : term.Terms)
      (capture : PackageCapture { entry with t := terms }) (start opened : check.Checker),
      Slice.index_usize inds 0#usize = Result.ok former ∧
      term.Terms.param_levels entry.t (alloc.vec.Vec.deref former.d.params) =
        Result.ok (nested.levels, terms) ∧
      check.Checker.with_safety capture.taken.t capture.taken.env capture.ctx capture.selected former.d.params
        former.d.unsafe_ = Result.ok start ∧
      inductive.param_locals start former.d.ty former.params = Result.ok (.Ok nested.params, opened) ∧
      nested.ps = former.d.params ∧ nested.locals = opened.en.locals ∧
      nested.local_binders = opened.en.local_binders ∧ nested.mapping.val = [] ∧
      output = { capture.taken with t := opened.en.t, checks := opened.en.s } ∧
      output.env = entry.env ∧ output.views = entry.views := by
  unfold inductive.Nested.new at call
  simp only [lift, alloc.sync.Arc.deref, bind_ok, check.Checker.into_parts, nbe.Engine.into_parts] at call
  obtain ⟨former, first, call⟩ := bind_eq_ok call
  simp only [first, bind_ok, uncurry_apply_pair] at call
  obtain ⟨params, copied, call⟩ := bind_eq_ok call
  obtain ⟨⟨levels, terms⟩, parameterLevels, call⟩ := bind_eq_ok call
  obtain ⟨⟨ctx, captured⟩, atContext, call⟩ := bind_eq_ok call
  obtain ⟨⟨selected, taken⟩, selectedStore, call⟩ := bind_eq_ok call
  obtain ⟨⟨savedTerms, _⟩, taking, call⟩ := bind_eq_ok call
  obtain ⟨params', copiedAgain, call⟩ := bind_eq_ok call
  obtain ⟨start, checker, call⟩ := bind_eq_ok call
  obtain ⟨⟨status, opened⟩, opening, call⟩ := bind_eq_ok call
  obtain ⟨slice, localsAt, call⟩ := bind_eq_ok call
  obtain ⟨locals, copyingLocals, call⟩ := bind_eq_ok call
  obtain ⟨binders, copyingBinders, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
    iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨statusAt, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    cases core.result.Result.Ok.inj statusAt
    have paramsAt := Result.ok_injective
      ((vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) former.d.params).symm.trans copied)
    have recopy := Result.ok_injective
      ((vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) params).symm.trans copiedAgain)
    have bindersAt := Result.ok_injective
      ((vec_clone_ok (inst := BuiltinClone (U32 × U32)) (fun _ => rfl) opened.en.local_binders).symm.trans copyingBinders)
    let capture : PackageCapture { entry with t := terms } :=
      ⟨ctx, captured, selected, taken, atContext, selectedStore⟩
    refine ⟨former, terms, capture, start, opened, first, ?_, ?_, opening, paramsAt.symm,
      saved_locals_eq localsAt copyingLocals, bindersAt.symm, rfl, rfl, capture.fields.2.1, capture.module_view.2⟩
    · simpa only [← paramsAt] using parameterLevels
    · change check.Checker.with_safety taken.t taken.env ctx selected former.d.params former.d.unsafe_ = _
      simpa only [take_terms taking, ← recopy, ← paramsAt] using checker

/-- Discovery's parameter opening reads fixed spellings in the checker
selected by the actual nested constructor, at its own package capture. -/
theorem nested_new_spelling {entry output : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nested : inductive.Nested}
    (call : inductive.Nested.new entry inds ctors = Result.ok (.Ok nested, output))
    {rows : U32 → Option env.Decl} (table : EnvRows entry.env rows)
    (cache : CachedContextOK entry) (nameMap : entry.env.name_map.flat = none)
    (route : SpellingRouteTotal entry) :
    ∃ (former : inductive.Ind) (terms : term.Terms)
      (capture : PackageCapture { entry with t := terms }) (start opened : check.Checker),
      Slice.index_usize inds 0#usize = Result.ok former ∧
      term.Terms.param_levels entry.t (alloc.vec.Vec.deref former.d.params) = Result.ok (nested.levels, terms) ∧
      check.Checker.with_safety capture.taken.t capture.taken.env capture.ctx capture.selected former.d.params
        former.d.unsafe_ = Result.ok start ∧
      inductive.param_locals start former.d.ty former.params = Result.ok (.Ok nested.params, opened) ∧
      output = { capture.taken with t := opened.en.t, checks := opened.en.s } ∧
      ∀ text, SpellingText text → ∀ key,
        synthetic.resolve start.en.env start.en.context text = Result.ok (some key) ↔
          ViewSpellingAt entry rows text key := by
  obtain ⟨former, terms, capture, start, opened, first, levels, started, params, _, _, _, _, after, _, _⟩ :=
    nested_new_capture call
  obtain ⟨_, envAt, ctxAt, _⟩ := checker_with_safety_fields started
  exact ⟨former, terms, capture, start, opened, first, levels, started, params, after,
    capture.checker_spelling table cache nameMap route rfl rfl envAt ctxAt⟩

/-- Discovery returns the same spelling route with the opened parameters. -/
theorem nested_new_keeps_route {entry output : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {nested : inductive.Nested}
    (route : SpellingRouteTotal entry)
    (call : inductive.Nested.new entry inds ctors = Result.ok (.Ok nested, output)) :
    SpellingRouteTotal output := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, envAt, views⟩ := nested_new_capture call
  exact route.of_frame views (fun text _ => by rw [envAt])

/-- Closing a nested constructor or auxiliary type takes its own package
and reinstalls the discovery locals before binding the saved parameters. -/
theorem nested_bind_capture {input output : parse.Input} {nested : inductive.Nested}
    {expr bound : U32} {lambda : Bool}
    (call : nested.bind input expr lambda = Result.ok (bound, output)) :
    ∃ (capture : PackageCapture input) (start closed : check.Checker) (locals : nbe.Engine),
      check.Checker.new capture.taken.t capture.taken.env capture.ctx capture.selected nested.ps =
        Result.ok start ∧
      nbe.Engine.initialize_locals start.en nested.locals = Result.ok locals ∧
      check.Checker.bind { start with en := { locals with local_binders := nested.local_binders } }
        nested.params.deref expr lambda = Result.ok (bound, closed) ∧
      output = { capture.taken with t := closed.en.t, checks := closed.en.s } := by
  unfold inductive.Nested.bind at call
  simp only [lift, alloc.sync.Arc.deref, bind_ok, check.Checker.into_parts, nbe.Engine.into_parts] at call
  obtain ⟨⟨ctx, captured⟩, atContext, call⟩ := bind_eq_ok call
  obtain ⟨⟨selected, taken⟩, atStore, call⟩ := bind_eq_ok call
  obtain ⟨⟨terms, _⟩, taking, call⟩ := bind_eq_ok call
  obtain ⟨params, copiedParams, call⟩ := bind_eq_ok call
  obtain ⟨start, atChecker, call⟩ := bind_eq_ok call
  obtain ⟨savedLocals, copiedLocals, call⟩ := bind_eq_ok call
  obtain ⟨locals, selectedLocals, call⟩ := bind_eq_ok call
  obtain ⟨binders, copiedBinders, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, closed⟩, atBind, call⟩ := bind_eq_ok call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have paramsAt := Result.ok_injective
    ((vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) nested.ps).symm.trans copiedParams)
  have localsAt := Result.ok_injective
    ((vec_clone_ok (inst := BuiltinClone (U32 × Option U32)) (fun _ => rfl) nested.locals).symm.trans copiedLocals)
  have bindersAt := Result.ok_injective
    ((vec_clone_ok (inst := BuiltinClone (U32 × U32)) (fun _ => rfl) nested.local_binders).symm.trans copiedBinders)
  let capture : PackageCapture input := ⟨ctx, captured, selected, taken, atContext, atStore⟩
  refine ⟨capture, start, closed, locals, ?_, ?_, ?_, rfl⟩
  · simpa only [capture, take_terms taking, ← paramsAt] using atChecker
  · simpa only [← localsAt] using selectedLocals
  · simpa only [← bindersAt] using atBind

/-- The binder keeps the declaration and visibility tables of its entry,
and its returned cache comes from the actual context capture. -/
theorem nested_bind_keeps_scope {input output : parse.Input} {nested : inductive.Nested}
    {expr bound : U32} {lambda : Bool}
    (call : nested.bind input expr lambda = Result.ok (bound, output)) :
    output.env = input.env ∧ output.views = input.views ∧
      (CachedContextOK input → CachedContextOK output) := by
  obtain ⟨capture, _, _, _, _, _, _, returned⟩ := nested_bind_capture call
  refine ⟨by rw [returned]; exact capture.fields.2.1, by rw [returned]; exact capture.module_view.2, ?_⟩
  intro cache
  have cached := (input_context_cached cache capture.capture).2.2
  obtain ⟨_, _, _, taken, _, _⟩ := package_store_fields capture.selectStore
  rw [returned, taken]
  exact cached

/-- Fixed spelling at the binder is read from the package used at that
discovery stage, where auxiliary name allocation may have advanced the table. -/
theorem nested_bind_spelling {input output : parse.Input} {nested : inductive.Nested}
    {expr bound : U32} {lambda : Bool} {rows : U32 → Option env.Decl}
    (call : nested.bind input expr lambda = Result.ok (bound, output))
    (table : EnvRows input.env rows) (cache : CachedContextOK input)
    (nameMap : input.env.name_map.flat = none) (route : SpellingRouteTotal input) :
    ∃ (capture : PackageCapture input) (start closed : check.Checker) (locals : nbe.Engine),
      check.Checker.new capture.taken.t capture.taken.env capture.ctx capture.selected nested.ps =
        Result.ok start ∧
      nbe.Engine.initialize_locals start.en nested.locals = Result.ok locals ∧
      check.Checker.bind { start with en := { locals with local_binders := nested.local_binders } }
        nested.params.deref expr lambda = Result.ok (bound, closed) ∧
      output = { capture.taken with t := closed.en.t, checks := closed.en.s } ∧
      ∀ text, SpellingText text → ∀ key,
        synthetic.resolve locals.env locals.context text = Result.ok (some key) ↔
          ViewSpellingAt input rows text key := by
  obtain ⟨capture, start, closed, locals, started, initialized, bound, returned⟩ := nested_bind_capture call
  obtain ⟨_, envAt, ctxAt, _⟩ := checker_with_safety_fields started
  have initializedFrame : locals.env = start.en.env ∧ locals.context = start.en.context := by
    unfold nbe.Engine.initialize_locals at initialized
    obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
    obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
    cases Result.ok_injective initialized
    exact ⟨rfl, rfl⟩
  refine ⟨capture, start, closed, locals, started, initialized, bound, returned, ?_⟩
  intro text fixed key
  rw [initializedFrame.1, initializedFrame.2]
  exact capture.checker_spelling table cache nameMap route rfl rfl envAt ctxAt text fixed key

/-- The successful constructor-discovery walk records each opened type,
its nested replacement and the binder that closes the replacement. -/
inductive ConstructorDiscovery :
    Usize → inductive.Nested → parse.Input → inductive.Nested → parse.Input → Prop
  | done {idx nested input} (endOfCtors : ¬idx < nested.ctors.len) :
      ConstructorDiscovery idx nested input nested input
  | step {idx nested input nextNested nextInput finalNested finalInput}
      {ctor cloned target : inductive.Ctor} {arity : Usize} {opened replaced bound : U32}
      {openInput replaceInput : parse.Input} {replaceNested : inductive.Nested}
      {writeBack : inductive.Ctor → alloc.vec.Vec inductive.Ctor}
      (within : idx < nested.ctors.len)
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice inductive.Ctor)
        nested.ctors idx = Result.ok ctor)
      (copy : inductive.Ctor.Insts.CoreCloneClone.clone ctor = Result.ok cloned)
      (arityAt : inductive.pi_arity input.t cloned.d.ty = Result.ok arity)
      (enoughParameters : ¬arity < nested.params.len)
      (openType : nested.instantiate_params input cloned.d.ty nested.params.deref =
        Result.ok (.Ok opened, openInput))
      (replace : nested.replace openInput opened = Result.ok (.Ok replaced, replaceNested, replaceInput))
      (bindType : replaceNested.bind replaceInput replaced false = Result.ok (bound, nextInput))
      (targetAt : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice inductive.Ctor)
        replaceNested.ctors idx = Result.ok (target, writeBack))
      (updated : nextNested = { replaceNested with ctors := writeBack { target with d := { target.d with ty := bound } } })
      (later : ConstructorDiscovery (idx.wrapping_add 1#usize) nextNested nextInput finalNested finalInput) :
      ConstructorDiscovery idx nested input finalNested finalInput

private theorem constructor_discovery_loop :
    ∀ nested input idx finalNested finalInput,
      inductive.Nested.replace_ctors_loop nested input idx = Result.ok (.Ok (), finalNested, finalInput) →
      ConstructorDiscovery idx nested input finalNested finalInput := by
  partial_induct inductive.Nested.replace_ctors_loop
  intro loop ih nested input idx finalNested finalInput run
  dsimp only at run
  split at run
  · rename_i within
    obtain ⟨ctor, read, run⟩ := bind_eq_ok run
    obtain ⟨cloned, copy, run⟩ := bind_eq_ok run
    obtain ⟨arity, arityAt, run⟩ := bind_eq_ok run
    split at run
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases (Result.ok_injective run)
    · rename_i enough
      obtain ⟨⟨opened, openInput⟩, openType, run⟩ := bind_eq_ok run
      cases opened with
      | Err _ => cases (Result.ok_injective run)
      | Ok opened =>
        obtain ⟨⟨replaced, replaceNested, replaceInput⟩, replace, run⟩ := bind_eq_ok run
        cases replaced with
        | Err _ => cases (Result.ok_injective run)
        | Ok replaced =>
          obtain ⟨⟨bound, nextInput⟩, bindType, run⟩ := bind_eq_ok run
          obtain ⟨⟨target, writeBack⟩, targetAt, run⟩ := bind_eq_ok run
          simp only [lift, bind_ok] at run
          exact .step within read copy arityAt enough openType replace bindType targetAt rfl (ih _ _ _ _ _ run)
  · rename_i endOfCtors
    cases Result.ok_injective run
    exact .done endOfCtors

theorem nested_replace_ctors_discovery {entry output : parse.Input} {nested finalNested : inductive.Nested}
    (call : nested.replace_ctors entry = Result.ok (.Ok (), finalNested, output)) :
    ConstructorDiscovery 0#usize nested entry finalNested output :=
  constructor_discovery_loop nested entry 0#usize finalNested output call

/-- The first checker of an accepted generation reads former signatures
in the spelling scope of its actual package. Parameter levels have already
been allocated in that package's cells. -/
theorem generate_inner_former_scope {input output : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recursors : Slice U32}
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {result : U32} {indexLevels : alloc.vec.Vec U32}
    (run : inductive.generate_inner input inds ctors recursors =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), output))
    {rows : U32 → Option env.Decl} (table : EnvRows input.env rows)
    (cache : CachedContextOK input) (nameMap : input.env.name_map.flat = none)
    (route : SpellingRouteTotal input) :
    ∃ (terms : term.Terms) (former : inductive.Ind) (levels : alloc.vec.Vec U32)
      (capture : PackageCapture { input with t := terms }) (ck endCheck : check.Checker)
      (formerParams : alloc.vec.Vec U32),
      Slice.index_usize inds 0#usize = Result.ok former ∧
      term.Terms.param_levels input.t (alloc.vec.Vec.deref former.d.params) = Result.ok (levels, terms) ∧
      check.Checker.with_safety capture.taken.t capture.taken.env capture.ctx capture.selected former.d.params
        former.d.unsafe_ = Result.ok ck ∧
      inductive.check_formers_and_domains ck inds ctors former.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), endCheck, formerParams) ∧
      artifactCells capture.taken = artifactCells { input with t := terms } ∧
      ck.en.t = terms ∧
      ∀ text, SpellingText text → ∀ key,
        synthetic.resolve ck.en.env ck.en.context text = Result.ok (some key) ↔
          ViewSpellingAt input rows text key := by
  obtain ⟨terms, former, params, levels, formerParams, _, _, _, _, _, _, _, _, _, _, capture, ck, endCheck,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, paramsAt, _, _, _, _, _, levelsAt,
    started, checked, _⟩ := generate_inner_calls run
  subst params
  obtain ⟨termAt, envAt, ctxAt, _⟩ := checker_with_safety_fields started
  exact ⟨terms, former, levels, capture, ck, endCheck, formerParams, first, levelsAt, started, checked,
    capture.module_view.1, termAt.trans capture.fields.1,
    capture.checker_spelling table cache nameMap route rfl rfl envAt ctxAt⟩

/-- At each row, the rule checker takes its own package before reading the
recursor. Its result supplies the next row's input. -/
inductive ComputationRuleCalls : List env.Decl → parse.Input → parse.Input → Prop
  | nil (input : parse.Input) : ComputationRuleCalls [] input input
  | cons {row : env.Decl} {rows : List env.Decl} {input next output : parse.Input}
      (call : inductive.check_recursor_rules input row = Result.ok (.Ok (), next))
      (rest : ComputationRuleCalls rows next output) :
      ComputationRuleCalls (row :: rows) input output

private theorem computation_rule_calls_loop :
    ∀ (it : core.slice.iter.Iter env.Decl) (input output : parse.Input),
      inductive.check_computation_rules_loop it input = Result.ok (.Ok (), output) →
      ComputationRuleCalls (sliceRest it) input output := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih it input output run
  obtain ⟨⟨row, tail⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨head, rest⟩ := slice_next_rest step
  cases remaining : sliceRest it with
  | nil =>
    simp only [remaining, List.head?_nil] at head
    cases head
    cases (Prod.mk.inj (Result.ok_injective run)).2
    exact .nil _
  | cons first later =>
    simp only [remaining, List.head?_cons, List.tail_cons] at head rest
    cases head
    obtain ⟨⟨result, next⟩, checked, run⟩ := bind_eq_ok run
    cases result with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok value =>
      cases value
      exact .cons checked (rest ▸ ih tail next output run)

theorem computation_rule_calls {input output : parse.Input} {rows : Slice env.Decl}
    (call : inductive.check_computation_rules input rows = Result.ok (.Ok (), output)) :
    ComputationRuleCalls rows.val input output := by
  unfold inductive.check_computation_rules at call
  obtain ⟨it, iterator, call⟩ := bind_eq_ok call
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iterator
  cases Result.ok_injective iterator
  exact computation_rule_calls_loop _ _ _ call

/-- The ordered rule checks preserve the declaration table and visibility
route at every recursor boundary. -/
theorem ComputationRuleCalls.keeps_scope {rows : List env.Decl} {input output : parse.Input}
    (calls : ComputationRuleCalls rows input output) :
    output.env = input.env ∧ output.views = input.views ∧
      (CachedContextOK input → CachedContextOK output) := by
  induction calls with
  | nil => exact ⟨rfl, rfl, id⟩
  | cons call _ ih =>
    have step := check_recursor_rules_frame call
    refine ⟨ih.1.trans ?_, ih.2.1.trans ?_, ih.2.2 ∘ step.cached⟩
    · rw [step.fields]
    · rw [step.fields]

private theorem ComputationRuleCalls.call_at
    {rows : List env.Decl} {input output : parse.Input} (calls : ComputationRuleCalls rows input output)
    {row : env.Decl} {index : Nat} (selected : rows[index]? = some row) :
    ∃ before after, ComputationRuleCalls (rows.take index) input before ∧
      inductive.check_recursor_rules before row = Result.ok (.Ok (), after) ∧
      ComputationRuleCalls (rows.drop (index + 1)) after output := by
  induction calls generalizing index with
  | nil => simp at selected
  | cons call rest ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      exact ⟨_, _, .nil _, selected ▸ call, rest⟩
    | succ i =>
      obtain ⟨before, after, prior, selected, following⟩ := ih selected
      exact ⟨before, after, .cons call prior, selected, following⟩

/-- The returned terms and checks at an accepted recursor-rule stage come
from the actual checker selected at that row's physical package. -/
theorem ComputationRuleCalls.capture_at
    {rows : List env.Decl} {input output : parse.Input} (calls : ComputationRuleCalls rows input output)
    {row : env.Decl} {index : Nat} (selected : rows[index]? = some row) :
    ∃ before after, ∃ capture : PackageCapture before, ∃ opened checked : check.Checker,
      ComputationRuleCalls (rows.take index) input before ∧
      inductive.check_recursor_rules before row = Result.ok (.Ok (), after) ∧
      ComputationRuleCalls (rows.drop (index + 1)) after output ∧
      check.Checker.with_safety capture.taken.t capture.taken.env capture.ctx capture.selected
        row.params row.unsafe_ = Result.ok opened ∧
      inductive.recursor_rules_preserve_types opened row = Result.ok (.Ok (), checked) ∧
      after = { capture.taken with t := checked.en.t, checks := checked.en.s } ∧
      opened.en.env = input.env ∧ capture.taken.views = input.views := by
  obtain ⟨before, after, prior, call, following⟩ := calls.call_at selected
  have returned := call
  unfold inductive.check_recursor_rules at returned
  simp only [lift, alloc.sync.Arc.deref, bind_ok, check.Checker.into_parts, nbe.Engine.into_parts] at returned
  obtain ⟨⟨ctx, captured⟩, context, returned⟩ := bind_eq_ok returned
  obtain ⟨⟨store, taken⟩, package, returned⟩ := bind_eq_ok returned
  obtain ⟨⟨terms, _⟩, takenTerms, returned⟩ := bind_eq_ok returned
  obtain ⟨params, copied, returned⟩ := bind_eq_ok returned
  obtain ⟨opened, start, returned⟩ := bind_eq_ok returned
  obtain ⟨⟨status, checked⟩, checkRules, returned⟩ := bind_eq_ok returned
  obtain ⟨rfl, final⟩ := Prod.mk.inj (Result.ok_injective returned)
  have termsAt := take_terms takenTerms
  have paramsAt := Result.ok_injective ((vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) row.params).symm.trans copied)
  let capture : PackageCapture before := ⟨ctx, captured, store, taken, context, package⟩
  have started : check.Checker.with_safety capture.taken.t capture.taken.env capture.ctx capture.selected
      row.params row.unsafe_ = Result.ok opened := by
    change check.Checker.with_safety taken.t taken.env ctx store row.params row.unsafe_ = _
    simpa only [← termsAt, ← paramsAt] using start
  have scope := prior.keeps_scope
  have envAt := (checker_with_safety_fields started).2.1.trans (capture.fields.2.1.trans scope.1)
  exact ⟨before, after, capture, opened, checked, prior, call, following, started, checkRules, final.symm,
    envAt, capture.module_view.2.trans scope.2.1⟩

/-- Each accepted rule package reads fixed spellings in its captured
context, with the physical table and route framed by the earlier rule calls. -/
theorem ComputationRuleCalls.spelling_at
    {rows : List env.Decl} {input output : parse.Input} (calls : ComputationRuleCalls rows input output)
    {row : env.Decl} {index : Nat} (selected : rows[index]? = some row)
    {table : U32 → Option env.Decl} (physical : EnvRows input.env table)
    (cache : CachedContextOK input) (nameMap : input.env.name_map.flat = none)
    (route : SpellingRouteTotal input) :
    ∃ before after, ∃ capture : PackageCapture before, ∃ opened checked : check.Checker,
      ComputationRuleCalls (rows.take index) input before ∧
      inductive.check_recursor_rules before row = Result.ok (.Ok (), after) ∧
      ComputationRuleCalls (rows.drop (index + 1)) after output ∧
      check.Checker.with_safety capture.taken.t capture.taken.env capture.ctx capture.selected
        row.params row.unsafe_ = Result.ok opened ∧
      inductive.recursor_rules_preserve_types opened row = Result.ok (.Ok (), checked) ∧
      after = { capture.taken with t := checked.en.t, checks := checked.en.s } ∧
      ∀ text, SpellingText text → ∀ key,
        synthetic.resolve opened.en.env opened.en.context text = Result.ok (some key) ↔
          ViewSpellingAt input table text key := by
  obtain ⟨before, after, capture, opened, checked, prior, call, following, started, rules, returned, _, _⟩ :=
    calls.capture_at selected
  obtain ⟨environment, views, cached⟩ := prior.keeps_scope
  obtain ⟨_, envAt, ctxAt, _⟩ := checker_with_safety_fields started
  exact ⟨before, after, capture, opened, checked, prior, call, following, started, rules, returned,
    capture.checker_spelling physical (cached cache) nameMap route environment views envAt ctxAt⟩

/-- The order and checker states of the rule checks for one recursor. -/
inductive RecursorRuleCalls (application : inductive.RecursorApp) :
    List env.Rule → check.Checker → check.Checker → Prop
  | nil (checker : check.Checker) : RecursorRuleCalls application List.nil checker checker
  | cons {rule : env.Rule} {rules : List env.Rule} {before next after : check.Checker}
      (call : application.check_rule before rule = Result.ok (.Ok (), next))
      (rest : RecursorRuleCalls application rules next after) :
      RecursorRuleCalls application (rule :: rules) before after

private theorem recursor_rule_calls_loop :
    ∀ (application : inductive.RecursorApp)
      (it : core.slice.iter.Iter env.Rule) (start : check.Checker) result,
      inductive.recursor_rules_preserve_types_loop it start application = Result.ok result →
      match result with
      | .inl after => RecursorRuleCalls application (sliceRest it) start after
      | .inr (status, _) => ∃ err, status = .Err err := by
  intro application
  partial_induct inductive.recursor_rules_preserve_types_loop
  intro loop ih it start result run
  obtain ⟨⟨rule, tail⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨head, rest⟩ := slice_next_rest step
  cases remaining : sliceRest it with
  | nil =>
    simp only [remaining, List.head?_nil] at head
    cases head
    cases Result.ok_injective run
    exact .nil _
  | cons first later =>
    simp only [remaining, List.head?_cons, List.tail_cons] at head rest
    cases head
    obtain ⟨⟨status, next⟩, checked, run⟩ := bind_eq_ok run
    cases status with
    | Err err =>
      cases Result.ok_injective run
      exact ⟨err, rfl⟩
    | Ok value =>
      cases value
      have following := ih tail next result run
      cases result with
      | inl after => exact .cons checked (rest ▸ following)
      | inr result => exact following

/-- Acceptance supplies the generated recursor application and the exact
checker state immediately before the first rule. -/
theorem recursor_rule_calls {row : env.Decl} {start after : check.Checker}
    {params indices motives minors : Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {owner : U32}
    (kind : row.kind = .Recursor params indices motives minors rules k owner)
    (call : inductive.recursor_rules_preserve_types start row = Result.ok (.Ok (), after)) :
    ∃ application before,
      RecursorRuleCalls application rules.val before after ∧
      application.name = row.name := by
  unfold inductive.recursor_rules_preserve_types at call
  rw [kind] at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨sort, _⟩, _, call⟩ := bind_eq_ok call
  cases sort with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨leading, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨telescope, _⟩, _, call⟩ := bind_eq_ok call
    cases telescope with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
    | Ok info =>
      rcases info with ⟨leadingBinders, tail⟩
      change (if leadingBinders.len < leading then _ else _) =
        Result.ok (core.result.Result.Ok (), after) at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases (Prod.mk.inj (Result.ok_injective call)).1
      · iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨arrow, check⟩, _, call⟩ := bind_eq_ok call
        cases arrow with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
        | Ok info =>
          rcases info with ⟨_, _, _⟩
          obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
          iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨node, _, call⟩ := bind_eq_ok call
          cases node <;> try
            (obtain ⟨_, _, refused⟩ := bind_eq_ok call
             cases (Prod.mk.inj (Result.ok_injective refused)).1)
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨it, iteration, call⟩ := bind_eq_ok call
          obtain ⟨run, trace, call⟩ := bind_eq_ok call
          have steps := recursor_rule_calls_loop _ _ _ _ trace
          cases run with
          | inl finished =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
            simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
              core.slice.Slice.iter] at iteration
            cases Result.ok_injective iteration
            exact ⟨_, _, steps, rfl⟩
          | inr result =>
            rcases result with ⟨status, endCheck⟩
            cases Result.ok_injective call
            obtain ⟨_, impossible⟩ := steps
            cases impossible

/-- Split the computation at the physical rule ordinal, keeping both sides
of the ordered trace. -/
theorem RecursorRuleCalls.call_at {application : inductive.RecursorApp}
    {rules : List env.Rule} {input output : check.Checker}
    (calls : RecursorRuleCalls application rules input output)
    {rule : env.Rule} {index : Nat} (selected : rules[index]? = some rule) :
    ∃ before after, RecursorRuleCalls application (rules.take index) input before ∧
      application.check_rule before rule = Result.ok (.Ok (), after) ∧
      RecursorRuleCalls application (rules.drop (index + 1)) after output := by
  induction calls generalizing index with
  | nil => simp at selected
  | cons call rest ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      exact ⟨_, _, .nil _, selected ▸ call, rest⟩
    | succ i =>
      obtain ⟨before, after, prior, selected, following⟩ := ih selected
      exact ⟨before, after, .cons call prior, selected, following⟩

/-- An occupied rule RHS in the captured source arena supplies the two
physical rank functions used to inspect its relocated head spine. -/
theorem artifact_ruleSpinesPlaced {before after : parse.Input}
    (source : StoreOK before.t.u.levels before.t.scope)
    (target : StoreOK after.t.u.levels after.t.scope)
    {ρ : Reloc} {rhs : U32} {raw : Leap.Refinement.Terms.RawTerm}
    (read : Leap.Refinement.Terms.RawTermDenotes (arenaCell before.t.scope.nodes) rhs raw)
    (tree : TreePlaced (artifactCells before) (artifactCells after) ρ rhs.val) :
    RuleSpinesPlaced (artifactCells before) (artifactCells after) ρ
      (ruleRank before.t.scope.nodes) (ruleRank after.t.scope.nodes) rhs.val := by
  apply physical_ruleSpinesPlaced source target (fun _ => rfl) (fun _ => rfl) rfl rfl ?_ tree
  cases read <;> simp [artifactCells, *]

/-- The rule reader's RHS lookup supplies the source root in the physical
arena. Its accepted metadata access bounds the slot in the parallel node arena. -/
theorem RuleReadAt.rhs_denotes {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {wire : ModuleWire.RuleRec} {rule : env.Rule}
    (read : RuleReadAt block input wire rule) (store : StoreOK input.t.u.levels input.t.scope) :
    ∃ raw, Leap.Refinement.Terms.RawTermDenotes (arenaCell input.t.scope.nodes) rule.rhs raw := by
  obtain ⟨_, _, _, _, _, _, rhs⟩ := read
  obtain ⟨_, _, metadata, derefAt, indexed, _, _⟩ := block_term_fields rhs
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at derefAt
  cases Result.ok_injective derefAt
  have cell := arena_index_cell store.terms.metasWF indexed
  have index : (UScalar.cast .Usize rule.rhs).val = rule.rhs.val := by scalar_tac
  rw [index] at cell
  apply store.terms.decodes
  rw [← store.terms.len]
  exact arenaCell_some_lt store.terms.metasWF cell

/-- An accepted decoded rule supplies its physical spine ranks at the two
captures used by the relocation. -/
theorem RuleReadAt.spines_placed {block : parse.artifact.decls.BlockReader} {before after : parse.Input}
    {wire : ModuleWire.RuleRec} {rule : env.Rule}
    (read : RuleReadAt block before wire rule)
    (source : StoreOK before.t.u.levels before.t.scope)
    (target : StoreOK after.t.u.levels after.t.scope) {ρ : Reloc}
    (tree : TreePlaced (artifactCells before) (artifactCells after) ρ rule.rhs.val) :
    RuleSpinesPlaced (artifactCells before) (artifactCells after) ρ
      (ruleRank before.t.scope.nodes) (ruleRank after.t.scope.nodes) rule.rhs.val := by
  obtain ⟨_, decoded⟩ := read.rhs_denotes source
  exact artifact_ruleSpinesPlaced source target decoded tree

end Layered.Check.ModuleCodec
