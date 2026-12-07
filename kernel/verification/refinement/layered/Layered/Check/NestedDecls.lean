import Layered.Check.GenerateNested

/-!
# Declarations across the nested pass

`generate_nested`'s nested pass (`Nested::new`, `replace_ctors`, `recursor_names`) interns names and rebuilds terms but
writes no declaration: the input's declarations stay, and the checking cache stays or is cleared.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Environment::num_name` interns a numeric component: the declarations stay. -/
theorem num_name_decls {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) : DeclsKept ev ev' := by
  unfold env.Environment.num_name at h
  exact intern_name_kept h

/-- `Environment::name`'s loop interns the components of a dotted name: the declarations stay. -/
theorem env_name_loop_decls (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (out : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok out → DeclsKept ev out.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact DeclsKept.refl _)
    | exact ih _ _ _ _ _ h
    | exact (str_name_interns ‹_›).1.trans (ih _ _ _ _ _ h)

/-- `Environment::name` interns a dotted name: the declarations stay. -/
theorem env_name_decls {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : DeclsKept ev ev' := by
  unfold env.Environment.name at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact DeclsKept.refl _)
    | exact env_name_loop_decls s _ ev 0#u32 0#usize 0#usize (n, ev') h

/-- `Environment::replace_prefix` re-interns a name over a new prefix: the declarations stay. -/
theorem replace_prefix_decls (ev : env.Environment) (old new : U32) :
    ∀ (n : U32) (out : Option U32 × env.Environment),
      env.Environment.replace_prefix ev n old new = Result.ok out → DeclsKept ev out.2 := by
  partial_induct env.Environment.replace_prefix
  intro loop ih n out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact DeclsKept.refl _)
    | (cases Result.ok_injective h; exact ih _ _ ‹_›)
    | (cases Result.ok_injective h; exact (ih _ _ ‹_›).trans (str_name_interns ‹_›).1)
    | (cases Result.ok_injective h; exact (ih _ _ ‹_›).trans (num_name_decls ‹_›))

theorem replace_prefix_decls' {ev ev' : env.Environment} {n old new : U32} {o : Option U32}
    (h : env.Environment.replace_prefix ev n old new = Result.ok (o, ev')) : DeclsKept ev ev' :=
  replace_prefix_decls ev old new n (o, ev') h

/-- `Environment::append_after` interns a suffixed name: the declarations stay. -/
theorem append_after_decls {ev ev' : env.Environment} {n : U32} {suffix : Str} {out : U32}
    (h : env.Environment.append_after ev n suffix = Result.ok (out, ev')) : DeclsKept ev ev' := by
  unfold env.Environment.append_after at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact (str_name_interns ‹_›).1)
    | (cases Result.ok_injective h; exact (str_name_interns ‹_›).1.trans (replace_prefix_decls' ‹_›))

/-- The input `Nested::add_auxiliary`'s loop leaves. -/
abbrev addAuxInput
    (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) : parse.Input :=
  match out with | .inl p => p.2.1 | .inr p => p.2.2

/-- Close a step's declaration frame from the frames of its sub-steps. -/
macro "decls_close" : tactic =>
  `(tactic| (clear_steps; (try simp only [DeclsKept, addAuxInput] at *); (try casesm* _ ∧ _); (try casesm* _ ∨ _) <;> simp_all))

/-- A capture of the input's context keeps its environment. -/
theorem input_context_env {inp out : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok (ctx, out)) : out.env = inp.env := by
  rw [input_context_shape h]

/-- Selecting a package store keeps the environment. -/
theorem package_store_env {inp taken : parse.Input} {ctx : synthetic.Context} {store : nbe.Store}
    (h : parse.Input.package_store inp ctx = Result.ok (store, taken)) : taken.env = inp.env := by
  obtain ⟨_, _, _, rfl, _⟩ := package_store_fields h
  rfl

theorem nested_auxiliary_name_loop_decls (j : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (out : U32 × inductive.Nested × parse.Input),
      inductive.Nested.auxiliary_name_loop self input j = Result.ok out → DeclsKept input.env out.2.2.env := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih self input out h
  unwind h using [env_name_decls, replace_prefix_decls', append_after_decls]
  all_goals first
    | (cases Result.ok_injective h; decls_close)
    | (have h1 := ih _ _ _ h; decls_close)

theorem nested_auxiliary_name_loop_decls' {self : inductive.Nested} {input : parse.Input}
    {j : U32} {out : U32 × inductive.Nested × parse.Input}
    (h : inductive.Nested.auxiliary_name_loop self input j = Result.ok out) :
    DeclsKept input.env out.2.2.env :=
  nested_auxiliary_name_loop_decls j self input out h

theorem nested_instantiate_params_decls {ns : inductive.Nested} {s s' : parse.Input}
    {e : U32} {ps : Slice U32} {r0}
    (hi : inductive.Nested.instantiate_params ns s e ps = Result.ok (r0, s')) :
    DeclsKept s.env s'.env := by
  have hLoop : ∀ (it : core.slice.iter.Iter U32) (s0 : parse.Input) (e0 : U32) (out),
      inductive.Nested.instantiate_params_loop it s0 e0 = Result.ok out → DeclsKept s0.env out.2.env := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih it s0 e0 out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact DeclsKept.refl _)
      | (have h1 := ih _ _ _ _ hl; exact h1)
  unfold inductive.Nested.instantiate_params at hi
  unwind hi
  exact hLoop _ s e (r0, s') hi

theorem nested_bind_decls {ns : inductive.Nested} {s s' : parse.Input} {e : U32} {b : Bool} {r0}
    (hb : inductive.Nested.bind ns s e b = Result.ok (r0, s')) : DeclsKept s.env s'.env := by
  unfold inductive.Nested.bind at hb
  unwind hb using [input_context_env, package_store_env]
  all_goals (cases Result.ok_injective hb; decls_close)

theorem nested_add_auxiliary_ctor_decls {self : inductive.Nested} {input : parse.Input}
    {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (hc : inductive.Nested.add_auxiliary_ctor self input j aux idx cn us params = Result.ok out) :
    DeclsKept input.env out.2.2.env := by
  unfold inductive.Nested.add_auxiliary_ctor at hc
  unwind hc using [nested_instantiate_params_decls, nested_bind_decls, replace_prefix_decls']
  all_goals (cases Result.ok_injective hc; decls_close)

theorem nested_add_auxiliary_loop_decls (us params : Slice U32) (j aux : U32) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (input : parse.Input) (auxctors : alloc.vec.Vec U32)
      (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
        (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)),
      inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = Result.ok out →
      DeclsKept input.env (addAuxInput out).env := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih iter self input auxctors out hl
  unwind hl using [nested_add_auxiliary_ctor_decls]
  all_goals first
    | (cases Result.ok_injective hl; decls_close)
    | (have h1 := ih _ _ _ _ _ hl; decls_close)

theorem nested_add_auxiliary_loop_decls' {us params : Slice U32} {j aux : U32}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {self : inductive.Nested} {input : parse.Input} {auxctors : alloc.vec.Vec U32}
    {out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)}
    (hl : inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = Result.ok out) :
    DeclsKept input.env (addAuxInput out).env :=
  nested_add_auxiliary_loop_decls us params j aux iter self input auxctors out hl

theorem nested_add_auxiliary_decls {ns0 ns1 : inductive.Nested} {s0 s1 : parse.Input}
    {j : U32} {us params : Slice U32} {r0 : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ha : inductive.Nested.add_auxiliary ns0 s0 j us params = Result.ok (r0, ns1, s1)) :
    DeclsKept s0.env s1.env := by
  unfold inductive.Nested.add_auxiliary inductive.Nested.auxiliary_name at ha
  unwind ha using [nested_auxiliary_name_loop_decls', nested_add_auxiliary_loop_decls',
    nested_instantiate_params_decls, nested_bind_decls]
  all_goals (cases Result.ok_injective ha; decls_close)

theorem replace_uncached_loop_decls (e f : U32) (args : small_args.Arguments)
    (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs) (d : alloc.sync.Arc env.Decl)
    (params i : Usize) (v : alloc.vec.Vec U32) (b b1 : Bool) (i1 : Usize)
    (all : alloc.vec.Vec U32) (i2 i3 i4 : U32) (v1 : alloc.vec.Vec U32) (i5 : U32)
    (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity)) (np : Usize)
    (names : alloc.vec.Vec U32) (nested : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input),
      inductive.Nested.replace_uncached_loop self input e f args n n1 us d params i v b b1 i1
        all i2 i3 i4 v1 i5 b2 b3 o np names nested result «at» = Result.ok out →
      DeclsKept input.env out.2.2.env := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self input result «at» out h
  unwind h using [nested_add_auxiliary_decls]
  all_goals first
    | (cases Result.ok_injective h; decls_close)
    | (have h1 := ih _ _ _ _ _ h; decls_close)

theorem replace_uncached_loop_decls' {self : inductive.Nested} {input : parse.Input}
    {e f : U32} {args : small_args.Arguments} {n n1 : U32} {us : expr_ast.universe_args.UniverseArgs}
    {d : alloc.sync.Arc env.Decl} {params i : Usize} {v : alloc.vec.Vec U32} {b b1 : Bool}
    {i1 : Usize} {all : alloc.vec.Vec U32} {i2 i3 i4 : U32} {v1 : alloc.vec.Vec U32} {i5 : U32}
    {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)} {np : Usize}
    {names : alloc.vec.Vec U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (h : inductive.Nested.replace_uncached_loop self input e f args n n1 us d params i v b b1 i1
        all i2 i3 i4 v1 i5 b2 b3 o np names nested result «at» = Result.ok out) :
    DeclsKept input.env out.2.2.env :=
  replace_uncached_loop_decls e f args n n1 us d params i v b b1 i1 all i2 i3 i4 v1 i5
    b2 b3 o np names nested self input result «at» out h

theorem nested_new_decls {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {r0}
    (hn : inductive.Nested.new s is0 cs0 = Result.ok (r0, s')) :
    DeclsKept s.env s'.env := by
  unfold inductive.Nested.new at hn
  unwind hn using [input_context_env, package_store_env]
  all_goals (cases Result.ok_injective hn; decls_close)

theorem nested_replace_decls {ns ns' : inductive.Nested} {s s' : parse.Input}
    {e : U32} {r0}
    (hr : inductive.Nested.replace ns s e = Result.ok (r0, ns', s')) :
    DeclsKept s.env s'.env := by
  let P1 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) → Prop :=
    fun f => ∀ ns s e r0 ns' s', f ns s e = Result.ok (r0, ns', s') → DeclsKept s.env s'.env
  let P2 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) → Prop :=
    fun f => ∀ ns s e r0 ns' s', f ns s e = Result.ok (r0, ns', s') → DeclsKept s.env s'.env
  have hMain : P1 inductive.Nested.replace := by
    refine inductive.Nested.replace.fixpoint_induct P1 P2
      (by unfold P1; admissible_call_eq_ok) (by unfold P2; admissible_call_eq_ok) ?_ ?_
    · intro repU ih2 ns s e r0 ns' s' h0
      dsimp only at h0
      unwind h0
      all_goals first
        | (cases Result.ok_injective h0; exact DeclsKept.refl _)
        | (cases Result.ok_injective h0; exact ih2 _ _ _ _ _ _ ‹_›)
    · intro rep ih1 ns s e r0 ns' s' h0
      dsimp only at h0
      obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨s1, hs1, h0⟩ := bind_eq_ok h0
      obtain ⟨s2, hs2, h0⟩ := bind_eq_ok h0
      have hs1O : match s1 with
          | Sum.inr (Sum.inl p) => DeclsKept s.env p.2.2.env
          | _ => True := by
        unwind hs1 using [replace_uncached_loop_decls']
        all_goals (cases Result.ok_injective hs1; first | trivial | decls_close)
      cases s2 with
      | inr t =>
        cases Result.ok_injective h0
        cases s1 with
        | inl _ => cases Result.ok_injective hs2
        | inr s3 =>
          cases s3 with
          | inr _ => cases Result.ok_injective hs2
          | inl p => cases Sum.inr.inj (Result.ok_injective hs2); exact hs1O
      | inl self1 =>
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨n3, _, h0⟩ := bind_eq_ok h0
        cases n3 with
        | App a b | Lam a b | Pi a b =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨r2, self3, input2⟩, h2, h0⟩ := bind_eq_ok h0
            have hO2 := hO1.trans (ih1 _ _ _ _ _ _ h2)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO2
            | Ok _ =>
              obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
              cases Result.ok_injective h0; exact hO2
        | Let a b c =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨r2, self3, input2⟩, h2, h0⟩ := bind_eq_ok h0
            have hO2 := hO1.trans (ih1 _ _ _ _ _ _ h2)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO2
            | Ok _ =>
              obtain ⟨⟨r3, self4, input3⟩, h3, h0⟩ := bind_eq_ok h0
              have hO3 := hO2.trans (ih1 _ _ _ _ _ _ h3)
              cases r3 with
              | Err _ => cases Result.ok_injective h0; exact hO3
              | Ok _ =>
                obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
                cases Result.ok_injective h0; exact hO3
        | Proj _ _ a =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
            cases Result.ok_injective h0; exact hO1
        | _ =>
          obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
          cases Result.ok_injective h0; exact DeclsKept.refl _
  exact hMain ns s e r0 ns' s' hr

theorem nested_replace_ctors_decls {ns ns' : inductive.Nested} {s s' : parse.Input} {r0}
    (hr : inductive.Nested.replace_ctors ns s = Result.ok (r0, ns', s')) :
    DeclsKept s.env s'.env := by
  have hLoop : ∀ (ns : inductive.Nested) (s : parse.Input) (idx : Usize) (out),
      inductive.Nested.replace_ctors_loop ns s idx = Result.ok out → DeclsKept s.env out.2.2.env := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih ns s idx out hl
    unwind hl using [nested_instantiate_params_decls, nested_replace_decls, nested_bind_decls]
    all_goals first
      | (cases Result.ok_injective hl; decls_close)
      | (have h1 := ih _ _ _ _ hl; decls_close)
  exact hLoop ns s 0#usize (r0, ns', s') hr

theorem nested_recursor_names_decls {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {rn : Slice U32} {r0}
    (hr : inductive.Nested.recursor_names ns s is0 rn = Result.ok (r0, s')) :
    DeclsKept s.env s'.env := by
  have hLoop : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (s : parse.Input) (v1 : alloc.vec.Vec U32) (v2 : alloc.vec.Vec (U32 × U32)) (out),
      inductive.Nested.recursor_names_loop is0 it ns s v1 v2 = Result.ok out → DeclsKept s.env out.2.env := by
    partial_induct inductive.Nested.recursor_names_loop
    intro loop ih it s v1 v2 out hl
    unwind hl using [str_name_interns]
    all_goals first
      | (cases Result.ok_injective hl; decls_close)
      | (have h1 := ih _ _ _ _ _ hl; decls_close)
  unfold inductive.Nested.recursor_names at hr
  unwind hr
  exact hLoop _ s _ _ (r0, s') hr



/-! ### The checker steps of the nested tail

`check_original_ctors`, `check_occurrences` and `check_all_restored` run checkers over the input's environment and put
back only the terms and the checking store. -/

theorem check_original_ctors_env {nst : inductive.Nested} {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {result : U32} {r}
    (h : inductive.Nested.check_original_ctors nst inp inds ctors result = Result.ok (r, out)) :
    out.env = inp.env := by
  unfold inductive.Nested.check_original_ctors at h
  unwind h using [input_context_env, package_store_env]
  all_goals (cases Result.ok_injective h; clear_steps; simp_all)

theorem check_occurrences_loop_input :
    ∀ (n : inductive.Nested) (i : parse.Input) (context : alloc.sync.Arc synthetic.Context) (ck : check.Checker)
      (iter : core.slice.iter.Iter (U32 × U32)) (c : synthetic.Context) (s : Slice expr_ast.Node)
      (s1 : Slice scope_backend.Meta) (e : env.Environment) (c1 : synthetic.Context) (s2 : Slice expr_ast.Node)
      (s3 : Slice scope_backend.Meta) (e1 : env.Environment) (c2 : synthetic.Context) out,
      inductive.Nested.check_occurrences_loop n i context ck iter c s s1 e c1 s2 s3 e1 c2 = Result.ok out →
      out.1 = i := by
  partial_induct inductive.Nested.check_occurrences_loop
  intro loop ih n i context ck iter c s s1 e c1 s2 s3 e1 c2 out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem check_occurrences_env {nst : inductive.Nested} {inp out : parse.Input} {r}
    (h : inductive.Nested.check_occurrences nst inp = Result.ok (r, out)) : out.env = inp.env := by
  unfold inductive.Nested.check_occurrences at h
  unwind h using [input_context_env, package_store_env]
  all_goals
    have h1 := check_occurrences_loop_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›
    cases Result.ok_injective h
    clear_steps
    simp_all

theorem check_restored_env {inp out : parse.Input} {d : env.Decl} {r}
    (h : inductive.check_restored inp d = Result.ok (r, out)) : out.env = inp.env := by
  unfold inductive.check_restored at h
  unwind h using [input_context_env, package_store_env]
  all_goals (cases Result.ok_injective h; clear_steps; simp_all)

theorem check_all_restored_env {inp out : parse.Input} {restored : Slice env.Decl} {r}
    (h : inductive.check_all_restored inp restored = Result.ok (r, out)) : out.env = inp.env := by
  have hLoop : ∀ (iter : core.slice.iter.Iter env.Decl) (input : parse.Input) out,
      inductive.check_all_restored_loop iter input = Result.ok out → out.2.env = input.env := by
    partial_induct inductive.check_all_restored_loop
    intro loop ih iter input out hl
    unwind hl using [check_restored_env]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all)
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all)
  unfold inductive.check_all_restored at h
  unwind h
  exact hLoop _ _ (r, out) h

end Layered.Check
