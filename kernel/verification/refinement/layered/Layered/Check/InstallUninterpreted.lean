import Layered.Check.InstallFrame
import Layered.Check.EnvOKSteps
import Layered.Check.QuotientDeclare
import Layered.Builtins.Validate
import Layered.Check.AddTyped
import Layered.Check.Iter

/-!
# Installing Unsafe and Partial Declarations (`parse.rs:1187-1309`, `declaration.rs:310-338`)

`install` checks an unsafe or partial declaration structurally and installs it uninterpreted, without a
typing job; `mutual_definition_block` does the same for an unsafe or partial mutual block, checking every
member before inserting any. The checks keep the input's core fields, `builtins::validate` accepts each
row, and `Environment::insert` writes it. The rows written are admissible for the environment invariant:
`validate` rejects reserved names for unsafe and partial rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms Layered.Builtins

namespace Layered.Check

private theorem err_ne_ok {α β : Type} {e : β} {x : α} : (core.result.Result.Err e : core.result.Result α β) ≠ .Ok x :=
  fun h => by cases h

private theorem install_unsafe_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} (hU : d.unsafe_ = true)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    ∃ (self2 self3 : parse.Input) (ctx : synthetic.Context) (d' : env.Decl) (t1 : term.Terms),
      inp' = { self3 with count := inp'.count } ∧ InputInstallCoreEq self2 inp ∧
      parse.views.Input.context self2 = Result.ok ctx ∧
      parse.Input.check_closed inp d.name d.ty = Result.ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = Result.ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      parse.validate_signature self2.t self2.env ctx d' = Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl { self2 with t := t1 } d' = Result.ok (.Ok (), self3) := by
  sorry

private theorem install_partial_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} (hU : d.unsafe_ = false) (hP : d.«partial» = true)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    ∃ (self2 self3 : parse.Input) (ctx : synthetic.Context) (d' : env.Decl) (t1 : term.Terms),
      inp' = { self3 with count := inp'.count } ∧ InputInstallCoreEq self2 inp ∧
      parse.views.Input.context self2 = Result.ok ctx ∧
      parse.Input.check_closed inp d.name d.ty = Result.ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = Result.ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      parse.validate_signature self2.t self2.env ctx d' = Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl { self2 with t := t1 } d' = Result.ok (.Ok (), self3) := by
  sorry

/-- `install` on an unsafe or partial declaration (`parse.rs`): the type and value are closed in the input's
store, and the row, the declaration with its kind and an identity, has its signature validated and is inserted
after passes that keep the input's core fields. -/
theorem install_uninterpreted_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hu : d.unsafe_ = true ∨ d.«partial» = true)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    ∃ (self2 self3 : parse.Input) (ctx : synthetic.Context) (d' : env.Decl) (t1 : term.Terms),
      inp' = { self3 with count := inp'.count } ∧ InputInstallCoreEq self2 inp ∧
      parse.views.Input.context self2 = Result.ok ctx ∧
      parse.Input.check_closed inp d.name d.ty = Result.ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = Result.ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      parse.validate_signature self2.t self2.env ctx d' = Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl { self2 with t := t1 } d' = Result.ok (.Ok (), self3) := by
  sorry

/-- `validate` accepts a row with a reserved name only when it is safe. -/
theorem validate_reserved_row {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    (hw : ArenaWF ev.names) (hv : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    ∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false := by
  sorry

/-- `install` on an unsafe or partial constant (`parse.rs:1187-1250`) writes an admissible row: the
declaration with its kind, closed type and value, validated, in the input's term store; the name tables
and every other core field of the input stay. -/
theorem install_uninterpreted_ok {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hu : d.unsafe_ = true ∨ d.«partial» = true) (hnamed : d.name.val < arenaLen inp.env.names)
    (hk : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    rows d.name = none ∧ ∃ (inp1 : parse.Input) (ctx' : synthetic.Context) (d' : env.Decl),
      InputInstallCoreEq inp1 inp ∧ parse.views.Input.context inp1 = Result.ok ctx' ∧
      inp' = { inp1 with
        t := inp'.t
        env := inp'.env
        count := inp'.count
        context := inp'.context
        generations := inp'.generations } ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      parse.validate_signature inp.t inp.env ctx' d' = Result.ok (.Ok (), inp'.t) ∧
      EnvOK inp.t inp'.env ctx (Function.update rows d.name (some d')) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern := by
  sorry

#print axioms install_uninterpreted_ok

/-! ### Mutual definition blocks -/

/-- `mutual_definitions` insertion loop (`parse.rs:1306-1309`): every member is inserted, each an admissible
row, keeping the name tables. -/
theorem mutual_insert_loop_ok {t : term.Terms} {ctx : synthetic.Context} (names : alloc.vec.Vec U32)
    (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok out →
      ∀ rows, EnvOK t self.env ctx rows → (∀ p ∈ iter.val, RowOK t self.env p.1) →
      ∀ inp', out = .inl inp' →
        inp' = { self with env := inp'.env, count := inp'.count, context := inp'.context,
                           generations := inp'.generations } ∧
        EnvOK t inp'.env ctx (iter.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows) ∧
        (EnvOK t self.env self.context rows → EnvOK t self.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (iter.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows)) ∧
        inp'.env.names = self.env.names ∧ inp'.env.name_map = self.env.name_map ∧
        inp'.env.name_keys = self.env.name_keys ∧ inp'.env.name_intern = self.env.name_intern ∧
        ∀ (n : U32) (d : env.Decl), rows n = some d → (iter.val.foldl (fun (r : U32 → Option env.Decl) p => Function.update r p.1.name (some p.1)) rows) n = some d := by
  sorry

theorem mutual_insert_loop_err (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok out → ∀ x, out ≠ .inr (.Ok (), x) := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self out h x hx
  subst hx
  unwind h
  all_goals first
    | cases Result.ok_injective h
    | exact ih _ _ _ h x rfl

/-- `a` is `b` up to its string-package flag. -/
def SPOnly (a b : parse.Input) : Prop := ∃ sp, a = { b with string_package := sp }

theorem SPOnly.refl (a : parse.Input) : SPOnly a a := ⟨a.string_package, rfl⟩

theorem SPOnly.trans {a b c : parse.Input} (h1 : SPOnly a b) (h2 : SPOnly b c) : SPOnly a c := by
  obtain ⟨s1, rfl⟩ := h1
  obtain ⟨s2, rfl⟩ := h2
  exact ⟨s1, rfl⟩

/-- The input up to its string-package flag and the context fields a refresh changes. -/
def SPCapture (a b : parse.Input) : Prop :=
  ∃ sp cx gen, a = { b with
    string_package := sp
    context := cx
    generations := gen }

theorem SPCapture.refl (a : parse.Input) : SPCapture a a :=
  ⟨a.string_package, a.context, a.generations, rfl⟩

theorem SPCapture.trans {a b c : parse.Input} (h1 : SPCapture a b) (h2 : SPCapture b c) : SPCapture a c := by
  obtain ⟨sp, cx, gen, rfl⟩ := h1
  obtain ⟨sp', cx', gen', rfl⟩ := h2
  exact ⟨sp, cx, gen, rfl⟩

theorem SPCapture.of_sp {a b : parse.Input} (h : SPOnly a b) : SPCapture a b := by
  obtain ⟨sp, rfl⟩ := h
  exact ⟨sp, b.context, b.generations, rfl⟩

theorem SPCapture.of_refresh {a b : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context b force = Result.ok a) : SPCapture a b := by
  sorry

theorem string_literal_support_sp {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : SPOnly self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨_, rfl⟩)

theorem check_uninterpreted_expr_loop0_sp (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      SPOnly (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  unwind h using [string_literal_support_sp, check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, ueOut]; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h; obtain ⟨sp1, rfl⟩ := ‹SPOnly _ _›; exact ⟨_, rfl⟩)
    | (obtain ⟨sp, hsp⟩ := ih _ _ _ _ h; exact ⟨sp, hsp⟩)
    | (obtain ⟨sp, hsp⟩ := ih _ _ _ _ h; obtain ⟨sp1, rfl⟩ := ‹SPOnly _ _›; exact ⟨sp, hsp⟩)
    | (obtain ⟨sp, hsp⟩ := ih _ _ _ _ h; clear_steps; simp_all only [litOut, ueOut]; exact ⟨sp, rfl⟩)

theorem check_uninterpreted_expr_sp {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    SPOnly self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_sp params scope root rejects_unsafe _ _ _ _ _ ‹_›)

#print axioms check_uninterpreted_expr_sp


/-- `mutual_definitions` checking loop (`parse.rs:1291-1305`): every member, a definition of its value
with an interned name, is checked closed and validated against the input's term store and environment,
which the checks keep; the members are then inserted. -/
theorem mutual_check_loop_ok {t0 : term.Terms} {env0 : env.Environment}
    (hok : StoreOK t0.u.levels t0.scope) (hw : ArenaWF env0.names)
    (decls : alloc.vec.Vec (env.Decl × U32)) (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize))
    (hdecl : ∀ p ∈ decls.val, (∃ hints, p.1.kind = .Definition p.2 hints) ∧ p.1.name.val < arenaLen env0.names) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = Result.ok res →
      self.t = t0 → self.env = env0 → (∀ p ∈ sliceRest iter, p ∈ decls.val) →
      (∀ p ∈ decls.val, p ∈ sliceRest iter ∨ RowOK t0 env0 p.1) →
      ∀ inp', (res = .inr inp' ∨ res = .inl (.Ok (), inp')) →
      ∃ (selfE : parse.Input) (iter2 : alloc.vec.into_iter.IntoIter (env.Decl × U32)),
        SPCapture selfE self ∧ (∀ p ∈ decls.val, RowOK t0 env0 p.1) ∧
        alloc.vec.IntoIteratorVec.into_iter decls = Result.ok iter2 ∧
        parse.Input.mutual_definitions_loop0_loop0 iter2 selfE names scope = Result.ok (.inl inp') := by
  sorry

#print axioms mutual_insert_loop_ok

/-- `Input::mutual_definitions` (`parse.rs:1284-1309`): members that are definitions of their values with
interned names are written as admissible rows in the input's term store, after checks that keep the
input's core fields; the name tables stay. -/
theorem mutual_definitions_ok {inp inp' : parse.Input} {decls : alloc.vec.Vec (env.Decl × U32)}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hdecl : ∀ p ∈ decls.val, (∃ hints, p.1.kind = .Definition p.2 hints) ∧ p.1.name.val < arenaLen inp.env.names)
    (h : parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), inp')) :
    ∃ selfE : parse.Input, SPCapture selfE inp ∧
      inp' = { selfE with env := inp'.env, count := inp'.count, context := inp'.context,
                          generations := inp'.generations } ∧
      EnvOK inp.t inp'.env ctx (decls.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows) ∧
      (EnvOK inp.t inp.env inp.context rows → EnvOK inp.t inp.env synthetic.Context.LIVE rows →
          EnvOK inp.t inp'.env inp'.context
        (decls.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows)) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      ∀ (n : U32) (d : env.Decl), rows n = some d → (decls.val.foldl (fun (r : U32 → Option env.Decl) p => Function.update r p.1.name (some p.1)) rows) n = some d := by
  sorry

#print axioms mutual_definitions_ok

/-- The member of a mutual block that `mutual_definition_block` builds from the record `m`: its
signature as a definition of `m`'s value, with the block's flags and an interned name. -/
def FromDef (ev : env.Environment) (u p : Bool) (m : declaration.MutualDefinition) (q : env.Decl × U32) : Prop :=
  q.1.name = m.signature.name ∧ q.1.params = m.signature.params ∧ q.1.ty = m.signature.ty ∧
    q.1.kind = .Definition m.value m.hints ∧ q.1.unsafe_ = u ∧ q.1.«partial» = p ∧ q.2 = m.value ∧
    ∃ x, arenaCell ev.names q.1.name.val = some x

theorem mutual_block_loop_err :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (s : parse.Input) (sf : declaration.Safety)
      (u p : Bool) (ds : alloc.vec.Vec (env.Decl × U32)) res,
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = Result.ok res → ∀ r, res = .inr r → r ≠ .Ok () := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter s sf u p ds res h r hr
  subst hr
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact err_ne_ok)
    | cases Result.ok_injective h
    | exact ih _ _ _ _ _ _ _ h r rfl

theorem mutual_block_loop_ok :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (s : parse.Input) (sf : declaration.Safety)
      (u p : Bool) (ds : alloc.vec.Vec (env.Decl × U32)) res,
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = Result.ok res →
      ∀ inp', res = .inl (.Ok (), inp') →
      ∃ (ds' : alloc.vec.Vec (env.Decl × U32)) (new : List (env.Decl × U32)), ds'.val = ds.val ++ new ∧
        List.Forall₂ (FromDef s.env u p) iter.val new ∧
        parse.Input.mutual_definitions s ds' = Result.ok (.Ok (), inp') := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter s sf u p ds res h inp' hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next hn with ⟨rfl, he⟩ | ⟨m, rfl, he⟩
  · simp only at h
    obtain ⟨⟨r, self1⟩, hmd, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    cases hres
    exact ⟨ds, [], by simp, by rw [he]; exact .nil, hmd⟩
  · simp only at h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      cases Result.ok_injective hsv
      simp only at h
      cases Result.ok_injective h
      cases hres
    | Ok _ =>
      simp only at hsv
      obtain ⟨r1, hr1, hsv⟩ := bind_eq_ok hsv
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hsv
        simp only at h
        cases Result.ok_injective h
        cases hres
      | Ok val =>
        simp only at hsv
        obtain ⟨ds1, hpush, hsv⟩ := bind_eq_ok hsv
        cases Result.ok_injective hsv
        simp only at h
        obtain ⟨ds', new, heq, hf, hmd⟩ := ih _ _ _ _ _ _ _ h inp' hres
        obtain ⟨hn1, hp1, hty1, hk1, hu1, hpa1, -, hcell, -, -⟩ := signature_into_decl_ok hr1
        refine ⟨ds', (val, m.value) :: new, by rw [heq, Layered.Nbe.vec_push hpush]; simp, ?_, hmd⟩
        rw [he]
        exact .cons ⟨hn1, hp1, hty1, hk1, hu1, hpa1, rfl, hcell⟩ hf

/-- `Input::mutual_definition_block` (`declaration.rs:310-338`): an unsafe or partial block writes every
member, built from its record, as an admissible row after checks that keep the input's core fields; the
name tables stay. -/
theorem mutual_definition_block_ok {inp inp' : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), inp')) :
    ∃ (u p : Bool) (decls : alloc.vec.Vec (env.Decl × U32)) (selfE : parse.Input),
      ((sf = .Unsafe ∧ u = true ∧ p = false) ∨ (sf = .Partial ∧ u = false ∧ p = true)) ∧
      List.Forall₂ (FromDef inp.env u p) defs.val decls.val ∧
      SPCapture selfE inp ∧ inp' = { selfE with env := inp'.env, count := inp'.count, context := inp'.context,
                                                generations := inp'.generations } ∧
      EnvOK inp'.t inp'.env ctx (decls.val.foldl (fun r q => Function.update r q.1.name (some q.1)) rows) ∧
      (EnvOK inp.t inp.env inp.context rows → EnvOK inp.t inp.env synthetic.Context.LIVE rows →
          EnvOK inp'.t inp'.env inp'.context
        (decls.val.foldl (fun r q => Function.update r q.1.name (some q.1)) rows)) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      ∀ (n : U32) (d : env.Decl), rows n = some d → (decls.val.foldl (fun (r : U32 → Option env.Decl) q => Function.update r q.1.name (some q.1)) rows) n = some d := by
  sorry

#print axioms mutual_definition_block_ok

/-- `mutual_definition_block` (`declaration.rs:310-338`) changes only the environment, the package count,
the string-package flag and the context fields its refreshes change: every other part of the input, the term
store, the views, the dependency tables and the ingest tables among them, stays. -/
theorem mutual_definition_block_frame {inp inp' : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), inp')) :
    inp' = { inp with
      env := inp'.env
      count := inp'.count
      string_package := inp'.string_package
      context := inp'.context
      generations := inp'.generations } := by
  sorry

#print axioms mutual_definition_block_frame

end Layered.Check
