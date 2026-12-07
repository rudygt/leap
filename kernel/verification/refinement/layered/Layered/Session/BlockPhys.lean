import Layered.Session.BlockEntry
import Layered.Check.DeclareFrames
import Layered.Session.InstallFrames
import Layered.Session.Install
import Layered.Check.StageTrack

/-!
# The physical frame of a declared inductive block: the route through `declare`

`Input::declare` (`declaration.rs:223-245`) on an input that is no import root and has no current view: the
transaction is ready on an unfailed input, the root check is skipped, `screen_copy_names` only reads, the
visibility loop of a repeated name only reads, and `register_installed` runs only in a module. So the returned
input is the input itself or `declare_inner`'s output, with the failure flag set exactly on an error
(`transaction_result`, `parse/transaction.rs:486-491`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `transaction_result` sets the failure flag exactly on an error. -/
def failOn (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (inp : parse.Input) : parse.Input :=
  match r with
  | .Ok _ => inp
  | .Err _ => { inp with transaction_failed := true }

theorem transaction_result_eq {inp out : parse.Input}
    {r r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.transaction_result inp r = Result.ok (r', out)) : r' = r ∧ out = failOn r inp := by
  unfold parse.transaction.Input.transaction_result core.result.Result.is_err at h
  cases r <;> simp only [bind_ok, ↓reduceIte, Bool.false_eq_true] at h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h) <;> exact ⟨rfl, rfl⟩

theorem declare_visibility_loop_err (v : alloc.vec.Vec U32) (inp : parse.Input) :
    ∀ (i : Usize) (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
        v inp i = Result.ok (Sum.inl r) →
      ∃ e, r = .Err e := by
  partial_induct
    declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
  intro loop ih i r h
  beta_reduce at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok u =>
      obtain ⟨i4, _, h⟩ := bind_eq_ok h
      exact ih i4 r h
    | Err e =>
      cases Sum.inl.inj (Result.ok_injective h)
      exact ⟨e, rfl⟩
  · cases Result.ok_injective h

/-- The declaring closure returns its input with an error, or runs `declare_inner`. -/
theorem declare_closure_route {b : Bool} {v : alloc.vec.Vec U32} {inp : parse.Input} {d : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {b' : Bool} {v' : alloc.vec.Vec U32}
    {i' : parse.Input} {d' : declaration.Declaration}
    (h : declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
      (b, v, inp, d) () = Result.ok (r, (b', v', i', d'))) :
    (i' = inp ∧ ∃ e, r = .Err e) ∨ declaration.Input.declare_inner inp d = Result.ok (r, i') := by
  unfold declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
    at h
  unwind h
  all_goals
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨-, h2⟩ := Prod.mk.inj h2
    obtain ⟨-, h2⟩ := Prod.mk.inj h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj h2
    subst h1
    first
      | exact .inr ‹_›
      | exact .inl ⟨rfl, declare_visibility_loop_err v inp 0#usize _ ‹_›⟩

/-- `and_then` with the declaring closure: a screening error returns the closure's input, and otherwise the
closure runs. -/
theorem and_then_declare_route {r1 : core.result.Result Unit (error_ast.Error error.Diagnostic)} {b : Bool}
    {v : alloc.vec.Vec U32} {inp : parse.Input} {d : declaration.Declaration}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)} {cb : Bool} {cv : alloc.vec.Vec U32}
    {ci : parse.Input} {cd : declaration.Declaration}
    (h : core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 r1 (b, v, inp, d) =
      Result.ok (result, (cb, cv, ci, cd))) :
    (ci = inp ∧ ∃ e, result = .Err e) ∨ declaration.Input.declare_inner inp d = Result.ok (result, ci) := by
  unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at h
  unwind h
  all_goals first
    | exact absurd ‹false = true› Bool.false_ne_true
    | exact absurd trivial ‹¬True›
    | (obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
       obtain ⟨-, h2⟩ := Prod.mk.inj h2
       obtain ⟨-, h2⟩ := Prod.mk.inj h2
       obtain ⟨rfl, -⟩ := Prod.mk.inj h2
       exact .inl ⟨rfl, _, h1.symm⟩)
    | (rcases ‹declaration.Input.declare.closure_1› with ⟨c1, c2, c3, c4⟩
       obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
       obtain ⟨-, h2⟩ := Prod.mk.inj h2
       obtain ⟨-, h2⟩ := Prod.mk.inj h2
       obtain ⟨h3, -⟩ := Prod.mk.inj h2
       subst h1 h3
       exact declare_closure_route ‹_›)

/-- `declare_inner` on a fresh inductive block runs `add_typed` and finishes the package. -/
theorem declare_inner_inductive_route {inp mid : parse.Input} {blk : declaration.InductiveBlock}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfresh : declaration.identical.Input.identical_redeclaration inp (.Inductive blk) = Result.ok (.Ok false))
    (h : declaration.Input.declare_inner inp (.Inductive blk) = Result.ok (res, mid)) :
    ∃ r0 temp, inductive.add_typed inp blk = Result.ok (r0, temp) ∧ parse.Input.finish_package temp r0 = Result.ok (res, mid) := by
  unfold declaration.Input.declare_inner at h
  rw [hfresh] at h
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨r0, temp⟩, ha, h⟩ := bind_eq_ok h
  exact ⟨r0, temp, ha, h⟩

/-- `finish_package` resets the checking store's values, keeping its verdicts, and counts a returned package. -/
theorem finish_package_shape {inp out : parse.Input} {r r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (r', out)) :
    r' = r ∧ ∃ s c, nbe.Store.reset_keeping_verdicts inp.checks = Result.ok s ∧ out = { inp with checks := s, count := c } := by
  unfold parse.Input.finish_package at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Ok u =>
    cases u
    obtain ⟨c, -, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, s, c, hs, rfl⟩
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, s, inp.count, hs, rfl⟩

/-- The route of `declare` on a fresh inductive block, from an input that is no import root and has no current
view, with an unfailed transaction: the returned input is the input itself on a screening or visibility error,
or the finished package of `add_typed`'s run, with the failure flag set exactly on an error. -/
theorem declare_inductive_route {inp inp' : parse.Input} {blk : declaration.InductiveBlock}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hroot : inp.root = false) (hcur : inp.views.current = none) (htf : inp.transaction_failed = false)
    (hfresh : declaration.identical.Input.identical_redeclaration inp (.Inductive blk) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive blk) = Result.ok (res, inp')) :
    ∃ mid, ((mid = inp ∧ ∃ e, res = .Err e) ∨
      ∃ r0 temp, inductive.add_typed inp blk = Result.ok (r0, temp) ∧ parse.Input.finish_package temp r0 = Result.ok (res, mid)) ∧
      inp' = failOn res mid := by
  unfold declaration.Input.declare at h
  unfold parse.transaction.Input.transaction_ready at h
  simp only [htf, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨names, types⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨it, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨b, _⟩, -, h⟩ := bind_eq_ok h
  unfold parse.Input.is_root at h
  simp only [hroot, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨r1, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨result, c⟩, hand, h⟩ := bind_eq_ok h
  rcases c with ⟨cb, cv, cself, cd⟩
  have hroute := and_then_declare_route hand
  have hcur' : cself.views.current = none := by
    rcases hroute with ⟨rfl, -⟩ | hdi
    · exact hcur
    · obtain ⟨r0, temp, ha, hf⟩ := declare_inner_inductive_route hfresh hdi
      obtain ⟨-, s, c, -, rfl⟩ := finish_package_shape hf
      exact (congrArg (·.current) (Layered.Check.inductive_add_typed_outer_eq ha).2.2.2.2.1).trans hcur
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  have hmid : res = result ∧ inp' = failOn result cself := by
    split at h
    · split at h
      · obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
        unfold parse.views.Input.in_module at hb3
        rw [hcur'] at hb3
        cases Result.ok_injective hb3
        simp only [core.option.Option.is_some] at h
        exact transaction_result_eq h
      · exact transaction_result_eq h
    · exact transaction_result_eq h
  obtain ⟨rfl, rfl⟩ := hmid
  refine ⟨cself, ?_, rfl⟩
  rcases hroute with hl | hdi
  · exact .inl hl
  · exact .inr (declare_inner_inductive_route hfresh hdi)

/-! ### What the returned input keeps of `add_typed`'s output -/

theorem spelling_congr {a b : parse.Input} (he : b.env = a.env) (hv : b.views = a.views) (text : Str) :
    parse.views.Input.spelling b text = parse.views.Input.spelling a text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  rw [he, hv]

/-- The cached context reads the environment, the context fields and the views. -/
theorem CachedContextOK.congr {a b : parse.Input} (h : CachedContextOK a) (he : b.env = a.env)
    (hc : b.context = a.context) (hg : b.generations = a.generations) (hr : b.context_reset = a.context_reset)
    (hs : b.context_source = a.context_source) (hv : b.views = a.views) : CachedContextOK b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [he, hc]; exact h1, by rw [hc]; exact h2, by rw [hc, hg]; exact h3, fun hr' hs' text sp o ho => ?_⟩
  rw [spelling_congr he hv] at ho
  rw [he, hc]
  exact h4 (by rw [← hr]; exact hr') (by rw [← hs, ← he, ← hv]; exact hs') text sp o ho

/-- The fields the returned input shares with the input that `finish_package` and `transaction_result` start from:
everything but the checking store, the package count and the failure flag. -/
structure SameBody (a b : parse.Input) : Prop where
  t : b.t = a.t
  env : b.env = a.env
  views : b.views = a.views
  root : b.root = a.root
  fingerprints : b.fingerprints = a.fingerprints
  context : b.context = a.context
  generations : b.generations = a.generations
  contextReset : b.context_reset = a.context_reset
  contextSource : b.context_source = a.context_source
  base : b.base_verdicts = a.base_verdicts
  transaction : b.transaction = a.transaction
  jobs : b.jobs = a.jobs
  pending : b.pending = a.pending
  pendingBatch : b.pending_batch = a.pending_batch
  stores : b.stores = a.stores
  deferSubmit : b.defer_submit = a.defer_submit
  dependencies : b.dependencies = a.dependencies
  dependencyUndo : b.dependency_undo = a.dependency_undo

theorem SameBody.refl (a : parse.Input) : SameBody a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameBody.of_failOn (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (a : parse.Input) :
    SameBody a (Layered.Session.failOn r a) := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameBody.finish {a : parse.Input} (s : nbe.Store) (c : Usize) :
    SameBody a { a with checks := s, count := c } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameBody.trans {a b c : parse.Input} (h₁ : SameBody a b) (h₂ : SameBody b c) : SameBody a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2, h₂.3.trans h₁.3, h₂.4.trans h₁.4, h₂.5.trans h₁.5, h₂.6.trans h₁.6,
    h₂.7.trans h₁.7, h₂.8.trans h₁.8, h₂.9.trans h₁.9, h₂.10.trans h₁.10, h₂.11.trans h₁.11, h₂.12.trans h₁.12,
    h₂.13.trans h₁.13, h₂.14.trans h₁.14, h₂.15.trans h₁.15, h₂.16.trans h₁.16, h₂.17.trans h₁.17,
    h₂.18.trans h₁.18⟩

theorem TermsPrefix.refl (t : term.Terms) : TermsPrefix t t :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem NamesPrefix.refl (e : env.Environment) : NamesPrefix e e := ⟨List.prefix_refl _, List.prefix_refl _⟩

/-- What a step of `add_typed` keeps on every outcome from an input with a physical core over `k` frames: a core with
the same frames, the outer fields and base verdicts, a progressing context whose cache has `C'` when the input's has
`C`, grown term and name arenas, every row outside the names `U`, the open journal and every frame's dependency
undo. -/
structure StepPost (C C' : parse.Input → Prop) (U : U32 → Prop) (temp inp : parse.Input) (k : Nat) : Prop where
  core : ∃ rows', InputCore temp rows' k
  outer : InputOuterEq temp inp
  base : temp.base_verdicts = inp.base_verdicts
  progress : ContextProgress temp inp
  cached : C inp → C' temp
  terms : TermsPrefix inp.t temp.t
  names : NamesPrefix inp.env temp.env
  keeps : ∀ m d, lookupDeclInMap inp.env.decls m = Result.ok (some d) → ¬ U m →
    lookupDeclInMap temp.env.decls m = Result.ok (some d)
  journaled : ∀ snaps, EnvJournaled inp.env snaps → EnvJournaled temp.env snaps
  depUndo : Aeneas.Std.core.option.Option.is_some inp.transaction = true → ∀ s, DepUndoOK inp s → DepUndoOK temp s

/-- A step of `add_typed` from any input with a physical core. -/
def StepFrame (C C' : parse.Input → Prop) (U : U32 → Prop) (temp inp : parse.Input) : Prop :=
  ∀ rows k, InputCore inp rows k → StepPost C C' U temp inp k

/-- A step keeping the clean cached context and writing rows only at the names `U`. -/
abbrev TypedFrameOn (U : U32 → Prop) : parse.Input → parse.Input → Prop := StepFrame CachedContextOK CachedContextOK U

/-- A step keeping the clean cached context and every row. -/
abbrev TypedFrame : parse.Input → parse.Input → Prop := TypedFrameOn fun _ => False

/-- A step keeping the cache tracked from a fresh capture and writing rows only at the names `U`. -/
abbrev TrackedFrame (U : U32 → Prop) : parse.Input → parse.Input → Prop := StepFrame CacheTracked CacheTracked U

theorem StepFrame.refl {C : parse.Input → Prop} {U : U32 → Prop} (a : parse.Input) : StepFrame C C U a a :=
  fun rows _ hc =>
  ⟨⟨rows, hc⟩, InputOuterEq.refl a, rfl, ContextProgress.refl a, id,
    ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩, ⟨List.prefix_refl _, List.prefix_refl _⟩,
    fun _ _ h _ => h, fun _ h => h, fun _ _ h => h⟩

theorem TypedFrame.refl (a : parse.Input) : TypedFrame a a := StepFrame.refl a

theorem StepFrame.trans {C₁ C₂ C₃ : parse.Input → Prop} {U : U32 → Prop} {a b c : parse.Input}
    (h₁ : StepFrame C₁ C₂ U b a) (h₂ : StepFrame C₂ C₃ U c b) : StepFrame C₁ C₃ U c a :=
  fun rows k hc =>
    let p₁ := h₁ rows k hc
    let p₂ := h₂ p₁.core.choose k p₁.core.choose_spec
    ⟨p₂.core, p₂.outer.trans p₁.outer, p₂.base.trans p₁.base, p₂.progress.trans p₁.progress, p₂.cached ∘ p₁.cached,
      ⟨p₁.terms.1.trans p₂.terms.1, p₁.terms.2.1.trans p₂.terms.2.1, p₁.terms.2.2.trans p₂.terms.2.2⟩,
      ⟨p₁.names.1.trans p₂.names.1, p₁.names.2.trans p₂.names.2⟩,
      fun m d h hu => p₂.keeps m d (p₁.keeps m d h hu) hu,
      fun snaps h => p₂.journaled snaps (p₁.journaled snaps h),
      fun ht s h => p₂.depUndo (by rw [p₁.outer.2.2.2.2.2.1]; exact ht) s (p₁.depUndo ht s h)⟩

theorem StepPost.trans {C₁ C₂ C₃ : parse.Input → Prop} {U : U32 → Prop} {a b c : parse.Input} {k : Nat}
    (p₁ : StepPost C₁ C₂ U b a k) (p₂ : StepPost C₂ C₃ U c b k) : StepPost C₁ C₃ U c a k :=
  ⟨p₂.core, p₂.outer.trans p₁.outer, p₂.base.trans p₁.base, p₂.progress.trans p₁.progress, p₂.cached ∘ p₁.cached,
    ⟨p₁.terms.1.trans p₂.terms.1, p₁.terms.2.1.trans p₂.terms.2.1, p₁.terms.2.2.trans p₂.terms.2.2⟩,
    ⟨p₁.names.1.trans p₂.names.1, p₁.names.2.trans p₂.names.2⟩,
    fun m d h hu => p₂.keeps m d (p₁.keeps m d h hu) hu,
    fun snaps h => p₂.journaled snaps (p₁.journaled snaps h),
    fun ht s h => p₂.depUndo (by rw [p₁.outer.2.2.2.2.2.1]; exact ht) s (p₁.depUndo ht s h)⟩

theorem TypedFrame.trans {a b c : parse.Input} (h₁ : TypedFrame b a) (h₂ : TypedFrame c b) : TypedFrame c a :=
  StepFrame.trans h₁ h₂

/-- A step writing rows at the names `U` writes rows only at any larger set of names. -/
theorem StepFrame.mono {C C' : parse.Input → Prop} {U V : U32 → Prop} {a b : parse.Input} (hUV : ∀ m, U m → V m)
    (h : StepFrame C C' U b a) : StepFrame C C' V b a :=
  fun rows k hc => let p := h rows k hc
    ⟨p.core, p.outer, p.base, p.progress, p.cached, p.terms, p.names,
      fun m d hd hv => p.keeps m d hd fun hu => hv (hUV m hu), p.journaled, p.depUndo⟩

/-- Writing rows only at names the step's input does not have keeps every row of the input. -/
theorem StepFrame.close {C C' : parse.Input → Prop} {U : U32 → Prop} {a b : parse.Input} (h : StepFrame C C' U b a)
    (hU : ∀ m, U m → lookupDeclInMap a.env.decls m = Result.ok none) : StepFrame C C' (fun _ => False) b a :=
  fun rows k hc => let p := h rows k hc
    ⟨p.core, p.outer, p.base, p.progress, p.cached, p.terms, p.names,
      fun m d hd _ => p.keeps m d hd fun hu => (by rw [hU m hu] at hd; cases Result.ok_injective hd),
      p.journaled, p.depUndo⟩

/-- The cache property a step's output has may be weakened. -/
theorem StepFrame.weaken {C C' C'' : parse.Input → Prop} {U : U32 → Prop} {a b : parse.Input}
    (hw : ∀ x, C' x → C'' x) (h : StepFrame C C' U b a) : StepFrame C C'' U b a :=
  fun rows k hc => let p := h rows k hc
    ⟨p.core, p.outer, p.base, p.progress, fun c => hw _ (p.cached c), p.terms, p.names, p.keeps, p.journaled,
      p.depUndo⟩

/-- A step keeping every row and a cache property keeps any cache property its input-side fields determine. -/
theorem StepFrame.recache {C C' D D' : parse.Input → Prop} {U : U32 → Prop} {a b : parse.Input}
    (hc : D a → D' b) (h : StepFrame C C' U b a) : StepFrame D D' U b a :=
  fun rows k hcore => let p := h rows k hcore
    ⟨p.core, p.outer, p.base, p.progress, hc, p.terms, p.names, p.keeps, p.journaled, p.depUndo⟩

/-- A cache property that only the environment, context fields and views decide. -/
def CacheCongr (C : parse.Input → Prop) : Prop :=
  ∀ {a b : parse.Input}, b.env = a.env → b.context = a.context → b.views = a.views →
    b.context_reset = a.context_reset → b.context_source = a.context_source → b.generations = a.generations → C a → C b

theorem cachedContextOK_congr : CacheCongr CachedContextOK := fun he hc hg' hr hs hg h => h.congr he hc hg hr hs hg'

theorem cacheTracked_congr : CacheCongr CacheTracked := fun he hc hv hr hs hg h => h.congr he hc hv hr hs hg

/-- A step that changes only the terms, keeping them well formed, every cell and the unpacked level map. -/
theorem StepFrame.ofTerms {C : parse.Input → Prop} {U : U32 → Prop} (hC : CacheCongr C) {inp : parse.Input}
    {t' : term.Terms}
    (h : StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      inp.t.u.map.base.flat = none →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
        ArenaExtends inp.t.scope.nodes t'.scope.nodes ∧ ArenaExtends inp.t.scope.«meta» t'.scope.«meta» ∧
        ArenaExtends inp.t.u.levels t'.u.levels ∧ t'.u.map.base.flat = none) :
    StepFrame C C U { inp with t := t' } inp := fun rows _ hc => by
  obtain ⟨hok, hlw, hinst, hxN, hxM, hxL, hmap⟩ := h hc.store hc.levels hc.inst hc.unpacked.2.2.2.1
  exact ⟨⟨rows, hc.ofTerms hok hlw hinst hxN hxL hmap⟩, InputOuterEq.refl inp, rfl, ContextProgress.refl inp,
    hC rfl rfl rfl rfl rfl rfl,
    ⟨arenaVals_prefix_of_extends hc.store.terms.nodesWF hok.terms.nodesWF hxN,
      arenaVals_prefix_of_extends hc.store.terms.metasWF hok.terms.metasWF hxM,
      arenaVals_prefix_of_extends hc.levels.mem hlw.mem hxL⟩,
    NamesPrefix.refl _, fun _ _ h _ => h, fun _ h => h, fun _ _ h => h⟩

theorem TypedFrame.ofTerms {inp : parse.Input} {t' : term.Terms}
    (h : StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      inp.t.u.map.base.flat = none →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
        ArenaExtends inp.t.scope.nodes t'.scope.nodes ∧ ArenaExtends inp.t.scope.«meta» t'.scope.«meta» ∧
        ArenaExtends inp.t.u.levels t'.u.levels ∧ t'.u.map.base.flat = none) :
    TypedFrame { inp with t := t' } inp :=
  StepFrame.ofTerms cachedContextOK_congr h

/-- The core of an input carries to one with the same body. -/
theorem InputCore.sameBody {a b : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (hb : SameBody a b) : InputCore b rows k :=
  hc.congr hb.env hb.t hb.views hb.root hb.fingerprints

/-- The frame conjuncts of `BlockCalls` that hold on every outcome. -/
structure ReturnFrame (inp inp' : parse.Input) (frames : List SavedFrame) : Prop where
  terms : TermsPrefix inp.t inp'.t
  names : NamesPrefix inp.env inp'.env
  keeps : MapKeeps inp inp'
  journaled : EnvJournaled inp'.env (frames.reverse.map (·.e0))
  depUndo : ∀ s ∈ frames, DepUndoOK inp' s
  transaction : inp'.transaction = inp.transaction
  jobs : inp'.jobs = inp.jobs
  pending : inp'.pending = inp.pending
  pendingBatch : inp'.pending_batch = inp.pending_batch
  stores : inp'.stores = inp.stores
  base : inp'.base_verdicts = inp.base_verdicts
  generations : inp.generations.val ≤ inp'.generations.val
  cached : CachedContextOK inp'
  context : inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val
  deferSubmit : inp'.defer_submit = inp.defer_submit

theorem ReturnFrame.of_body {inp mid : parse.Input} {frames : List SavedFrame}
    (hj : EnvJournaled inp.env (frames.reverse.map (·.e0))) (hdu : ∀ s ∈ frames, DepUndoOK inp s)
    (hcached : CachedContextOK inp) (hb : SameBody inp mid) : ReturnFrame inp mid frames := by
  have hdu' : ∀ s ∈ frames, DepUndoOK mid s := fun s hs => by
    unfold DepUndoOK; rw [hb.dependencies, hb.dependencyUndo]; exact hdu s hs
  exact ⟨by rw [hb.t]; exact TermsPrefix.refl _, by rw [hb.env]; exact NamesPrefix.refl _,
    fun k d h => by rw [hb.env]; exact h, by rw [hb.env]; exact hj, hdu', hb.transaction, hb.jobs, hb.pending,
    hb.pendingBatch, hb.stores, hb.base, by rw [hb.generations],
    hcached.congr hb.env hb.context hb.generations hb.contextReset hb.contextSource hb.views, .inl hb.context,
    hb.deferSubmit⟩

theorem ReturnFrame.of_typed {inp temp mid : parse.Input} {frames : List SavedFrame}
    (hj : EnvJournaled inp.env (frames.reverse.map (·.e0))) (hdu : ∀ s ∈ frames, DepUndoOK inp s)
    (hcached : CachedContextOK inp) (htrs : frames ≠ [] → core.option.Option.is_some inp.transaction = true) {k : Nat}
    (tf : StepPost CachedContextOK CachedContextOK (fun _ => False) temp inp k) (hb : SameBody temp mid) :
    ReturnFrame inp mid frames := by
  obtain ⟨o1, o2, o3, o4, -, o6, -, -, -, -, -, o12⟩ := tf.outer
  have hdu' : ∀ s ∈ frames, DepUndoOK mid s := fun s hs => by
    have h := tf.depUndo (htrs (List.ne_nil_of_mem hs)) s (hdu s hs)
    unfold DepUndoOK at h ⊢; rw [hb.dependencies, hb.dependencyUndo]; exact h
  exact ⟨by rw [hb.t]; exact tf.terms, by rw [hb.env]; exact tf.names,
    fun k d h => by rw [hb.env]; exact tf.keeps k d h id, by rw [hb.env]; exact tf.journaled _ hj, hdu',
    hb.transaction.trans o6, hb.jobs.trans o1, hb.pending.trans o2, hb.pendingBatch.trans o3, hb.stores.trans o4,
    hb.base.trans tf.base, by rw [hb.generations]; exact tf.progress.1,
    (tf.cached hcached).congr hb.env hb.context hb.generations hb.contextReset hb.contextSource hb.views,
    by rw [hb.context]; exact tf.progress.2, hb.deferSubmit.trans o12.1⟩

/-- Every-outcome frame of `declare` on a fresh inductive block, from the frame of each `add_typed` run. -/
theorem declare_inductive_frame {inp inp' : parse.Input} {blk : declaration.InductiveBlock}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)} {frames : List SavedFrame}
    (hroot : inp.root = false) (hcur : inp.views.current = none) (htf : inp.transaction_failed = false)
    (hfresh : declaration.identical.Input.identical_redeclaration inp (.Inductive blk) = Result.ok (.Ok false))
    (hj : EnvJournaled inp.env (frames.reverse.map (·.e0))) (hdu : ∀ s ∈ frames, DepUndoOK inp s)
    (hcached : CachedContextOK inp) (htrs : frames ≠ [] → core.option.Option.is_some inp.transaction = true)
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore inp rows k)
    (hTF : ∀ r0 temp, inductive.add_typed inp blk = Result.ok (r0, temp) → TypedFrame temp inp)
    (h : declaration.Input.declare inp (.Inductive blk) = Result.ok (res, inp')) :
    (∃ rows', InputCore inp' rows' k) ∧ ReturnFrame inp inp' frames ∧
      inp'.transaction_failed = (match res with | .Ok _ => false | .Err _ => true) := by
  obtain ⟨mid, hroute, rfl⟩ := declare_inductive_route hroot hcur htf hfresh h
  rcases hroute with ⟨rfl, e, rfl⟩ | ⟨r0, temp, ha, hf⟩
  · exact ⟨⟨rows, hc.sameBody (SameBody.of_failOn _ _)⟩,
      ReturnFrame.of_body hj hdu hcached (SameBody.of_failOn _ _), rfl⟩
  · obtain ⟨hres, s, c, -, rfl⟩ := finish_package_shape hf
    have tf := hTF _ _ ha rows k hc
    have hb : SameBody temp (failOn res { temp with checks := s, count := c }) :=
      (SameBody.finish s c).trans (SameBody.of_failOn _ _)
    refine ⟨?_, ReturnFrame.of_typed hj hdu hcached htrs tf hb, ?_⟩
    · obtain ⟨rows', hc'⟩ := tf.core
      exact ⟨rows', hc'.sameBody hb⟩
    · cases r0 with
      | Ok u => cases hres; exact tf.outer.2.2.2.2.2.2.1.trans htf
      | Err e => cases hres; rfl

end Layered.Session
