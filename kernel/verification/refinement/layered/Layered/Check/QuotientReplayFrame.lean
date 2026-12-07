import Layered.Check.EnvOKSteps
import Layered.Check.QuotientCalls
import Layered.Check.Unwind

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem quotient_checker_terms {t : term.Terms} {ev : env.Environment} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {ck : check.Checker}
    (call : check.Checker.new t ev synthetic.Context.LIVE s params = ok ck) :
    ck.en.t = t := by
  unfold check.Checker.new check.Checker.with_safety at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨en, made, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact (engine_new_fields made).1

private theorem quotient_checker_result_terms {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    (call : check.Checker.into_parts ck = ok (t, s)) : t = ck.en.t := by
  unfold check.Checker.into_parts nbe.Engine.into_parts at call
  exact (Prod.mk.inj (Result.ok_injective call)).1.symm

private theorem quotient_eq_terms {t t' start : term.Terms} {e : env.Environment}
    {eq eu param a b : U32} {former ctor : env.Decl} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {ck checked : check.Checker} {rest : nbe.Store}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (read : ∀ key row, env.Environment.get e key = ok (.Ok row) →
      ∃ T, RawTermDenotes (arenaCell t.scope.nodes) row.ty T)
    (family : env.Environment.get e a = ok (.Ok former))
    (constructor : env.Environment.get e b = ok (.Ok ctor))
    (level : term.Terms.level t (.Param param) = ok (eu, start))
    (fresh : check.Checker.new start e synthetic.Context.LIVE s params = ok ck)
    (accepted : quotient.check_eq ck eq eu former ctor = ok (.Ok (), checked))
    (returned : check.Checker.into_parts checked = ok (t', rest)) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.u.levels t'.u.levels := by
  obtain ⟨shape, store', levels', inst', levelGrow, levelCell⟩ := terms_level_ok store levels inst level
  have scope : start.scope = t.scope := by rw [shape]
  have terms := quotient_checker_terms fresh
  obtain ⟨TI, hI⟩ := read a former family
  obtain ⟨TC, hC⟩ := read b ctor constructor
  obtain ⟨_, nodes, univs, ok', wf', memo', _⟩ := check_eq_frame
    (terms ▸ store') (terms ▸ levels') (terms ▸ inst')
    (by rw [terms, scope]; exact hI) (by rw [terms, scope]; exact hC)
    (by rw [terms]; exact LvlEval.param levelCell) accepted
  rw [quotient_checker_result_terms returned]
  exact ⟨ok', wf', memo', fun i x cell => nodes i x (by rw [terms, scope]; exact cell),
    levelGrow.trans (fun i x cell => univs i x (by rw [terms]; exact cell))⟩

open Lean.Parser.Tactic in
local macro "accept_quotient_guard " h:ident r:ident " unless " p:term : tactic => `(tactic|
  (by_cases wrong : $p = true
   · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at $h:ident
     obtain ⟨_, _, rejected⟩ := bind_eq_ok $h
     exact ($r _ _ (Result.ok_injective rejected).symm).elim
   rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at $h:ident))

set_option maxHeartbeats 2500000 in
-- The equality check inlines its nested row and safety guards.
/-- A successful primitive check reaches the signature's actual sort checker
with intact physical stores, including after the optional equality check. -/
theorem quotient_primitive_sort_entry {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32}
    (run : quotient.check_primitive input d kind quot mk eq = ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = ok (.Ok row) →
      ∃ T, RawTermDenotes (arenaCell input.t.scope.nodes) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (arenaCell input.t.scope.nodes) d.ty T) :
    ∃ start s ps base stage checked l,
      nbe.Store.Insts.CoreDefaultDefault.default = ok s ∧
      check.Checker.new start input.env synthetic.Context.LIVE s ps = ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      ArenaExtends input.t.scope.nodes stage.en.t.scope.nodes ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (arenaCell stage.en.t.scope.nodes) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  unfold quotient.check_primitive at run
  obtain ⟨_, liftFlag, run⟩ := bind_eq_ok run
  simp only [liftFlag, bind_ok] at run
  obtain ⟨count, _, run⟩ := bind_eq_ok run
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨u, t⟩, levelU, run⟩ := bind_eq_ok run
  obtain ⟨⟨t1, v⟩, levelV, run⟩ := bind_eq_ok run
  have levelSteps : LevelSteps input.t t1 := by
    split at levelV
    · obtain ⟨_, _, levelV⟩ := bind_eq_ok levelV
      obtain ⟨⟨_, _⟩, found, levelV⟩ := bind_eq_ok levelV
      cases Result.ok_injective levelV
      exact .step (.step (.refl) levelU) found
    · cases Result.ok_injective levelV
      exact .step (.refl) levelU
  obtain ⟨scope1, store1, levels1, inst1, grow1⟩ := levelSteps.ok store levels inst
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨first, guardQ, run⟩ := bind_eq_ok run
  cases first with
  | inr p =>
    cases Result.ok_injective run
    unwind guardQ <;> cases Result.ok_injective guardQ
  | inl _ =>
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨second, guardMk, run⟩ := bind_eq_ok run
  cases second with
  | inr p =>
    cases Result.ok_injective run
    unwind guardMk <;> cases Result.ok_injective guardMk
  | inl _ =>
  obtain ⟨third, guardEq, run⟩ := bind_eq_ok run
  have noError (err : error_ast.Error error.Diagnostic) (state : parse.Input) :
      third ≠ .inr (.Err err, state) := by
    intro rejected
    rw [rejected] at run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  have eqStage : ∃ t2 eqKey, third = .inl (t2, eqKey) ∧
      StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ InstOK t2 ∧
      ArenaExtends input.t.scope.nodes t2.scope.nodes ∧ ArenaExtends input.t.u.levels t2.u.levels := by
    cases eq with
    | none =>
      cases Result.ok_injective guardEq
      exact ⟨t1, none, rfl, store1, levels1, inst1,
        fun i x cell => by rwa [scope1], grow1⟩
    | some eq =>
      obtain ⟨found, family, guardEq⟩ := bind_eq_ok guardEq
      cases found with
      | Err _ => exact (noError _ _ (Result.ok_injective guardEq).symm).elim
      | Ok former =>
      cases tag : former.kind <;> simp only [tag] at guardEq
      all_goals try (obtain ⟨_, _, rejected⟩ := bind_eq_ok guardEq; exact (noError _ _ (Result.ok_injective rejected).symm).elim)
      rename_i np ni ctors recursive reflexive nested all result index
      split at guardEq
      case h_2 => obtain ⟨_, _, rejected⟩ := bind_eq_ok guardEq; exact (noError _ _ (Result.ok_injective rejected).symm).elim
      split at guardEq
      case h_2 => obtain ⟨_, _, rejected⟩ := bind_eq_ok guardEq; exact (noError _ _ (Result.ok_injective rejected).symm).elim
      obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨wrongBlock, _, guardEq⟩ := bind_eq_ok guardEq
      accept_quotient_guard guardEq noError unless wrongBlock
      accept_quotient_guard guardEq noError unless (nested != 0#usize)
      accept_quotient_guard guardEq noError unless (alloc.vec.Vec.len former.params != 1#usize)
      accept_quotient_guard guardEq noError unless (alloc.vec.Vec.len ctors != 1#usize)
      obtain ⟨ctorKey, _, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨found, ctor, guardEq⟩ := bind_eq_ok guardEq
      cases found with
      | Err _ => exact (noError _ _ (Result.ok_injective guardEq).symm).elim
      | Ok con =>
      obtain ⟨⟨row, good⟩, rowCheck, guardEq⟩ := bind_eq_ok guardEq
      have actual : row = con := by
        split at rowCheck
        · split at rowCheck
          · split at rowCheck
            · split at rowCheck <;> exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
        · exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
      subst row
      change (if good = true then _ else _) = _ at guardEq
      split at guardEq
      swap
      · obtain ⟨_, _, rejected⟩ := bind_eq_ok guardEq
        exact (noError _ _ (Result.ok_injective rejected).symm).elim
      accept_quotient_guard guardEq noError unless former.unsafe_
      accept_quotient_guard guardEq noError unless former.partial
      accept_quotient_guard guardEq noError unless con.unsafe_
      accept_quotient_guard guardEq noError unless con.partial
      obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨⟨_, _⟩, level, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨⟨_, _⟩, took, guardEq⟩ := bind_eq_ok guardEq
      cases take_terms took
      obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨_, fresh, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨⟨status, _⟩, accepted, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨⟨_, _⟩, returned, guardEq⟩ := bind_eq_ok guardEq
      cases status with
      | Err _ => exact (noError _ _ (Result.ok_injective guardEq).symm).elim
      | Ok done =>
      cases done
      cases Result.ok_injective guardEq
      have inRows key row (found : env.Environment.get input.env key = ok (.Ok row)) :
          ∃ T, RawTermDenotes (arenaCell t1.scope.nodes) row.ty T := by
        rw [scope1]
        exact rows key row found
      obtain ⟨store2, levels2, inst2, nodes2, univs2⟩ :=
        quotient_eq_terms store1 levels1 inst1 inRows family ctor level fresh accepted returned
      exact ⟨_, _, rfl, store2, levels2, inst2,
        fun i x cell => nodes2 i x (by rwa [scope1]), grow1.trans univs2⟩
  obtain ⟨t2, eqKey, rfl, store2, levels2, inst2, nodes2, univs2⟩ := eqStage
  obtain ⟨⟨start, _⟩, took, run⟩ := bind_eq_ok run
  cases take_terms took
  obtain ⟨s, defaultAt, run⟩ := bind_eq_ok run
  obtain ⟨ps, _, run⟩ := bind_eq_ok run
  obtain ⟨base, baseAt, run⟩ := bind_eq_ok run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨checkedStatus, checked⟩, checkedAt, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, returned, run⟩ := bind_eq_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have terms := quotient_checker_terms baseAt
  have typeAt : RawTermDenotes (arenaCell base.en.t.scope.nodes) d.ty T := by
    rw [terms]
    exact type.mono nodes2
  obtain ⟨stage, grew, locals, nodes, scope, storeAt, typeAt, accepted⟩ :=
    check_quotient_type_frame (terms ▸ store2) typeAt checkedAt
  rcases accepted with ⟨_, err, rejected⟩ | ⟨_, status, sortAt, accept⟩
  · cases rejected
  obtain ⟨l, rfl⟩ := accept rfl
  have stageU := congrArg term.Terms.u scope
  simp only [] at stageU
  refine ⟨_, s, ps, base, stage, checked, l, defaultAt, baseAt, grew, scope, locals, storeAt, ?_,
    (terms ▸ inst2).scope_grow scope nodes, ?_, ?_, typeAt, sortAt, quotient_checker_result_terms returned⟩
  · rw [stageU, terms]
    exact levels2
  · exact nodes2.trans (by rwa [terms] at nodes)
  · rw [stageU, terms]
    exact univs2

/-- The replay wrapper can intern a spelling before checking an eliminator.
That step keeps the declaration reads and the same term operands. -/
theorem replayed_quotient_sort_entry {input output : parse.Input} {d : env.Decl} {display : U32}
    {prior : U32 → Option env.Decl}
    (call : quotient.check_replayed input d display = ok (.Ok (), output))
    (table : EnvRows input.env prior)
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, prior key = some row →
      ∃ T, RawTermDenotes (arenaCell input.t.scope.nodes) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (arenaCell input.t.scope.nodes) d.ty T) :
    ∃ e start s ps base stage checked l,
      nbe.Store.Insts.CoreDefaultDefault.default = ok s ∧
      check.Checker.new start e synthetic.Context.LIVE s ps = ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      ArenaExtends input.t.scope.nodes stage.en.t.scope.nodes ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (arenaCell stage.en.t.scope.nodes) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _, named, _, primitive, _⟩ := quotient_replayed_calls call
  have namedTable : EnvRows e prior := by
    rcases named with ⟨_, _, nameAt, _⟩ | ⟨_, _, rfl, _⟩
    · exact table.kept (name_kept nameAt)
    · exact table
  obtain ⟨start, s, ps, base, stage, checked, l, facts⟩ :=
    quotient_primitive_sort_entry primitive store levels inst
      (fun key row found => rows key row ((env_get_rows namedTable key row).mp found)) type
  exact ⟨e, start, s, ps, base, stage, checked, l, facts⟩

/-- Successful sort inference runs inference and weak-head normalization before
its final universe writes. The accepted diagnostic conversions retain their engines. -/
theorem infer_sort_level_steps {ck checked : check.Checker} {e l : U32}
    (call : check.Checker.infer_sort ck e true = ok (.Ok l, checked)) :
    ∃ (inferred normalized : nbe.Engine) (type whnf : nbe.V),
      nbe.Engine.infer ck.en true nbe.ROOT e = ok (.Ok type, inferred) ∧
      nbe.Engine.whnf inferred type = ok (.Ok whnf, normalized) ∧
      LevelSteps normalized.t checked.en.t := by
  unfold check.Checker.infer_sort at call
  obtain ⟨⟨_, _⟩, inferCall, call⟩ := bind_eq_ok call
  unfold nbe.Engine.infer_term at inferCall
  obtain ⟨⟨result, inferred⟩, infer, inferCall⟩ := bind_eq_ok inferCall
  cases result with
  | Err _ =>
    obtain ⟨_, rfl⟩ := verdict_err inferCall
    cases Result.ok_injective call
  | Ok type =>
    obtain ⟨rfl, rfl⟩ := verdict_ok inferCall
    obtain ⟨⟨_, _⟩, asSort, call⟩ := bind_eq_ok call
    unfold nbe.Engine.level_of_sort at asSort
    obtain ⟨⟨raw, normalized⟩, sortAt, asSort⟩ := bind_eq_ok asSort
    obtain ⟨_, converted, call⟩ := bind_eq_ok call
    cases raw with
    | Err _ =>
      obtain ⟨_, rfl⟩ := verdict_err asSort
      unfold core.result.Result.map_err at converted
      obtain ⟨_, _, converted⟩ := bind_eq_ok converted
      cases Result.ok_injective converted
      cases Result.ok_injective call
    | Ok value =>
      obtain ⟨rfl, rfl⟩ := verdict_ok asSort
      unfold core.result.Result.map_err at converted
      cases Result.ok_injective converted
      obtain ⟨⟨_, _⟩, exported, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rw [nbe.Engine.sort_level.eq_def] at sortAt
      obtain ⟨⟨out, en⟩, whnfAt, sortAt⟩ := bind_eq_ok sortAt
      cases out with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective sortAt)).1
      | Ok whnf =>
        obtain ⟨_, _, sortAt⟩ := bind_eq_ok sortAt
        obtain ⟨shape, _, sortAt⟩ := bind_eq_ok sortAt
        cases shape <;> simp only at sortAt
        case «Sort» =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective sortAt)
          obtain ⟨_, terms, steps⟩ := export_level_frame _ _ _ exported
          exact ⟨_, _, type, whnf, infer, whnfAt, (congrArg nbe.Engine.t terms).symm ▸ steps⟩
        all_goals
          obtain ⟨_, _, sortAt⟩ := bind_eq_ok sortAt
          cases (Prod.mk.inj (Result.ok_injective sortAt)).1

end Layered.Check
