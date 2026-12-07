import Layered.Check.EnvOK
import Layered.Terms.Spine

/-! Definition bodies and application arguments read by the native bitwise and fixpoint schemas. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem bitwise_function_row {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {op bitwise f : U32} (table : EnvRows ev rows) (wf : InMemoryArenaWF t.scope.nodes)
    (call : native.bitwise_function t ev op bitwise = ok (some f)) :
    ∃ d v hints head us, rows op = some d ∧ d.kind = .Definition v hints ∧
      arenaCell t.scope.nodes v.val = some (.App head f) ∧
      arenaCell t.scope.nodes head.val = some (.Const bitwise us) := by
  unfold native.bitwise_function at call
  simp only [env.Environment.impl.decls, bind_ok] at call
  obtain ⟨entry, found, call⟩ := bind_eq_ok call
  have row : rows op = entry := Result.ok_injective ((table.map op).symm.trans found)
  cases entry with
  | none => cases Result.ok_injective call
  | some d =>
    simp only [lift, bind_ok, alloc.sync.Arc.deref] at call
    cases kind : d.kind <;> simp only [kind] at call <;> try exact nomatch Result.ok_injective call
    rename_i v hints
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
    obtain ⟨node, read, call⟩ := bind_eq_ok call
    have body := arena_index_cell wf read
    rw [cast_usize_val] at body
    cases node <;> dsimp only at call <;> try exact nomatch Result.ok_injective call
    rename_i head fn
    obtain ⟨node, read, call⟩ := bind_eq_ok call
    have named := arena_index_cell wf read
    rw [cast_usize_val] at named
    cases node <;> dsimp only at call <;> try exact nomatch Result.ok_injective call
    rename_i c us
    by_cases same : c = bitwise
    · subst c
      simp only [↓reduceIte] at call
      have fnEq := Option.some.inj (Result.ok_injective call)
      exact ⟨d, v, hints, head, us, row, kind, fnEq ▸ body, named⟩
    · simp [same] at call

theorem fix_functional_row {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {unary f : U32} {over : Bool} {domain : Option U32}
    (table : EnvRows ev rows) (wf : InMemoryArenaWF t.scope.nodes)
    (call : native.fix_functional t ev unary over = ok (some (domain, f))) :
    ∃ d v hints body head args sl, rows unary = some d ∧ d.kind = .Definition v hints ∧
      ((over = false ∧ domain = none ∧ body = v) ∨
       (over = true ∧ ∃ dom, domain = some dom ∧ arenaCell t.scope.nodes v.val = some (.Lam dom body))) ∧
      term.Terms.spine t body = ok (head, args) ∧
      small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok sl ∧
      sl.val.length = 4 ∧ sl.val[3]? = some f := by
  unfold native.fix_functional at call
  simp only [env.Environment.impl.decls, bind_ok] at call
  obtain ⟨entry, found, call⟩ := bind_eq_ok call
  have row : rows unary = entry := Result.ok_injective ((table.map unary).symm.trans found)
  cases entry with
  | none => cases Result.ok_injective call
  | some d =>
    simp only [lift, bind_ok, alloc.sync.Arc.deref] at call
    cases kind : d.kind <;> simp only [kind] at call <;> try exact nomatch Result.ok_injective call
    rename_i v hints
    obtain ⟨route, routed, call⟩ := bind_eq_ok call
    have routed' : (∃ dp body, route = Sum.inl (dp, body) ∧
          ((over = false ∧ dp = none ∧ body = v) ∨
           (over = true ∧ ∃ dom, dp = some dom ∧ arenaCell t.scope.nodes v.val = some (.Lam dom body)))) ∨
        route = Sum.inr none := by
      cases over with
      | false =>
        cases Result.ok_injective routed
        exact .inl ⟨none, v, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      | true =>
        simp only [↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at routed
        obtain ⟨node, read, routed⟩ := bind_eq_ok routed
        have body := arena_index_cell wf read
        rw [cast_usize_val] at body
        cases node <;> cases Result.ok_injective routed <;> try exact .inr rfl
        exact .inl ⟨_, _, rfl, .inr ⟨rfl, _, rfl, body⟩⟩
    rcases routed' with ⟨dp, body, rfl, arm⟩ | rfl
    · obtain ⟨⟨head, args⟩, spine, call⟩ := bind_eq_ok call
      obtain ⟨sl, sliced, call⟩ := bind_eq_ok call
      simp only [sliced, bind_ok] at call
      split at call <;> try (solve | cases Result.ok_injective call)
      rename_i four
      obtain ⟨x, idx, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      have size : sl.val.length = 4 := by simpa using four
      exact ⟨d, v, hints, body, head, args, sl, row, kind, arm, spine, sliced,
        size, slice_index_val idx⟩
    · cases Result.ok_injective call

private theorem fourth_spine_argument {t : term.Terms} {body f head : U32}
    {args : small_args.Arguments} {sl : Slice U32} {raw : RawTerm}
    (wf : InMemoryArenaWF t.scope.nodes)
    (value : RawTermDenotes (arenaCell t.scope.nodes) body raw)
    (spine : term.Terms.spine t body = ok (head, args))
    (sliced : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok sl)
    (four : sl.val.length = 4) (last : sl.val[3]? = some f) :
    ∃ left right, raw = .app left right ∧ RawTermDenotes (arenaCell t.scope.nodes) f right := by
  obtain ⟨okArgs, headRead, all⟩ := terms_spine_spec wf value spine
  clear headRead
  rw [← args_deref okArgs sliced] at all
  have length := all.length_eq
  rw [four] at length
  cases raw <;> simp only [RawTerm.spine, List.length_append, List.length_cons, List.length_nil] at length
  all_goals try omega
  rename_i fn arg
  refine ⟨fn, arg, rfl, ?_⟩
  have offset : (RawTerm.spine fn).2.length = 3 := by omega
  obtain ⟨hi, atIdx⟩ := List.getElem?_eq_some_iff.mp last
  have rhsLen : 3 < ((RawTerm.spine fn).2 ++ [arg]).length := by simp [offset]
  have atArg := (List.forall₂_iff_get.mp all).2 3 hi rhsLen
  change RawTermDenotes _ sl.val[3] ((RawTerm.spine fn).2 ++ [arg])[3] at atArg
  rw [atIdx] at atArg
  simpa [List.getElem_append_right, offset] using atArg

/-- At the boolean-function parameter, the fourth argument is read under the row's lambda.
The bitwise verifier wraps that domain and argument together before applying them. -/
theorem fix_functional_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {unary f : U32} {over : Bool} {domain : Option U32}
    (envOK : EnvOK t ev ctx rows) (wf : InMemoryArenaWF t.scope.nodes)
    (call : native.fix_functional t ev unary over = ok (some (domain, f))) :
    ∃ d v hints left right, rows unary = some d ∧ d.kind = .Definition v hints ∧
      RawTermDenotes (arenaCell t.scope.nodes) f right ∧
      ((over = false ∧ domain = none ∧ RawTermDenotes (arenaCell t.scope.nodes) v (.app left right)) ∨
       (over = true ∧ ∃ dom rd, domain = some dom ∧ RawTermDenotes (arenaCell t.scope.nodes) dom rd ∧
          RawTermDenotes (arenaCell t.scope.nodes) v (.lam rd (.app left right)))) := by
  obtain ⟨d,v,hints,body,head,args,sl,row,kind,arm,spine,sliced,four,last⟩ :=
    fix_functional_row envOK.table wf call
  obtain ⟨rv, val, _⟩ := envOK.valueClosed unary d v hints row kind
  rcases arm with ⟨rfl,rfl,rfl⟩ | ⟨rfl, dom, rfl, lam⟩
  · obtain ⟨left, right, rfl, selected⟩ := fourth_spine_argument wf val spine sliced four last
    exact ⟨d,_,hints,left,right,row,kind,selected,.inl ⟨rfl,rfl,val⟩⟩
  · obtain ⟨rd, rb, rfl, hd, hb⟩ := raw_inv lam val
    obtain ⟨left, right, rfl, selected⟩ := fourth_spine_argument wf hb spine sliced four last
    exact ⟨d,v,hints,left,right,row,kind,selected,.inr ⟨rfl,dom,rd,rfl,hd,val⟩⟩

theorem bitwise_function_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {op bitwise f : U32}
    (envOK : EnvOK t ev ctx rows) (wf : InMemoryArenaWF t.scope.nodes)
    (call : native.bitwise_function t ev op bitwise = ok (some f)) :
    ∃ d v hints us rf, rows op = some d ∧ d.kind = .Definition v hints ∧
      RawTermDenotes (arenaCell t.scope.nodes) v (.app (.const bitwise us) rf) ∧
      RawTermDenotes (arenaCell t.scope.nodes) f rf := by
  obtain ⟨d,v,hints,head,us,row,kind,app,named⟩ := bitwise_function_row envOK.table wf call
  obtain ⟨rv,val,_⟩ := envOK.valueClosed op d v hints row kind
  obtain ⟨rc,rf,rfl,hc,hf⟩ := raw_inv app val
  have eq := raw_inv named hc
  change rc = .const bitwise (UniverseArgs.toList us) at eq
  subst rc
  exact ⟨d,v,hints,_,rf,row,kind,val,hf⟩

end Layered.Check
