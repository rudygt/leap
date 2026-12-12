import Layered.Check.DeclareFrames
import Layered.Session.InstallFrames
import Layered.Session.Install
import Layered.Check.StageTrack
import Layered.Session.Reach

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

/-! ### What the returned input keeps of `add_typed`'s output -/

theorem spelling_congr {a b : parse.Input} (he : b.env = a.env) (hv : b.views = a.views) (text : Str) :
    parse.views.Input.spelling b text = parse.views.Input.spelling a text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  rw [he, hv]

/-- The cached context reads the environment, the context fields and the views. -/
theorem CachedContextOK.congr {a b : parse.Input} (h : CachedContextOK a) (he : b.env = a.env)
    (hc : b.context = a.context) (hg : b.generations = a.generations) (hv : b.views = a.views) :
    CachedContextOK b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [he, hc]; exact h1, by rw [hc]; exact h2, by rw [hc, hg]; exact h3,
    fun text sp o ho => ?_⟩
  rw [spelling_congr he hv] at ho
  rw [he, hc]
  exact h4 text sp o ho

/-- The fields the returned input shares with the input that `finish_package` and `transaction_result` start from:
everything but the package count and the failure flag. -/
structure SameBody (a b : parse.Input) : Prop where
  t : b.t = a.t
  env : b.env = a.env
  views : b.views = a.views
  root : b.root = a.root
  fingerprints : b.fingerprints = a.fingerprints
  context : b.context = a.context
  generations : b.generations = a.generations
  base : b.base_verdicts = a.base_verdicts
  transaction : b.transaction = a.transaction
  jobs : b.jobs = a.jobs
  stores : b.stores = a.stores
  dependencies : b.dependencies = a.dependencies
  dependencyUndo : b.dependency_undo = a.dependency_undo

theorem SameBody.refl (a : parse.Input) : SameBody a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameBody.of_failOn (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (a : parse.Input) :
    SameBody a (Layered.Session.failOn r a) := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameBody.finish {a : parse.Input} (c : Usize) :
    SameBody a { a with count := c } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameBody.trans {a b c : parse.Input} (h₁ : SameBody a b) (h₂ : SameBody b c) : SameBody a c :=
  ⟨h₂.t.trans h₁.t, h₂.env.trans h₁.env, h₂.views.trans h₁.views, h₂.root.trans h₁.root,
    h₂.fingerprints.trans h₁.fingerprints, h₂.context.trans h₁.context,
    h₂.generations.trans h₁.generations, h₂.base.trans h₁.base, h₂.transaction.trans h₁.transaction,
    h₂.jobs.trans h₁.jobs, h₂.stores.trans h₁.stores, h₂.dependencies.trans h₁.dependencies,
    h₂.dependencyUndo.trans h₁.dependencyUndo⟩

theorem TermsPrefix.refl (t : term.Terms) : TermsPrefix t t := Layered.Check.TermsPrefix.refl t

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
    ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
      List.prefix_refl _, List.prefix_refl _⟩,
    ⟨List.prefix_refl _, List.prefix_refl _⟩,
    fun _ _ h _ => h, fun _ h => h, fun _ _ h => h⟩

theorem TypedFrame.refl (a : parse.Input) : TypedFrame a a := StepFrame.refl a

theorem StepFrame.trans {C₁ C₂ C₃ : parse.Input → Prop} {U : U32 → Prop} {a b c : parse.Input}
    (h₁ : StepFrame C₁ C₂ U b a) (h₂ : StepFrame C₂ C₃ U c b) : StepFrame C₁ C₃ U c a :=
  fun rows k hc =>
    let p₁ := h₁ rows k hc
    let p₂ := h₂ p₁.core.choose k p₁.core.choose_spec
    ⟨p₂.core, p₂.outer.trans p₁.outer, p₂.base.trans p₁.base, p₂.progress.trans p₁.progress,
      p₂.cached ∘ p₁.cached, p₁.terms.trans p₂.terms,
      ⟨p₁.names.1.trans p₂.names.1, p₁.names.2.trans p₂.names.2⟩,
      fun m d h hu => p₂.keeps m d (p₁.keeps m d h hu) hu,
      fun snaps h => p₂.journaled snaps (p₁.journaled snaps h),
      fun ht s h => p₂.depUndo (by rw [p₁.outer.2.2.2.1]; exact ht) s (p₁.depUndo ht s h)⟩

theorem StepPost.trans {C₁ C₂ C₃ : parse.Input → Prop} {U : U32 → Prop} {a b c : parse.Input} {k : Nat}
    (p₁ : StepPost C₁ C₂ U b a k) (p₂ : StepPost C₂ C₃ U c b k) : StepPost C₁ C₃ U c a k :=
  ⟨p₂.core, p₂.outer.trans p₁.outer, p₂.base.trans p₁.base, p₂.progress.trans p₁.progress,
    p₂.cached ∘ p₁.cached, p₁.terms.trans p₂.terms,
    ⟨p₁.names.1.trans p₂.names.1, p₁.names.2.trans p₂.names.2⟩,
    fun m d h hu => p₂.keeps m d (p₁.keeps m d h hu) hu,
    fun snaps h => p₂.journaled snaps (p₁.journaled snaps h),
    fun ht s h => p₂.depUndo (by rw [p₁.outer.2.2.2.1]; exact ht) s (p₁.depUndo ht s h)⟩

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
    b.generations = a.generations → C a → C b

theorem cachedContextOK_congr : CacheCongr CachedContextOK :=
  fun he hc hv hg h => Layered.Session.CachedContextOK.congr h he hc hg hv

/-- A step that changes only the terms keeps the tracked cache: the cache reads the environment, the context
fields, the views and the generation counter, none of which a term write touches. -/
theorem cacheTracked_congr : CacheCongr CacheTracked :=
  fun he hc hv hg h => Layered.Check.CacheTracked.congr h he hc hv hg

/-- A step that changes only the terms, keeping them well formed, every cell and every arena backing. -/
theorem StepFrame.ofTerms {C : parse.Input → Prop} {U : U32 → Prop} (hC : CacheCongr C) {inp : parse.Input}
    {t' : term.Terms}
    (h : StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      inp.t.u.map.base.flat = none →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
        TermArenasExtend inp.t.scope t'.scope ∧ ArenaExtends inp.t.u.levels t'.u.levels ∧
        TermsBackingKept inp.t t') :
    StepFrame C C U { inp with t := t' } inp := fun rows k hc => by
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := hc.unpacked
  obtain ⟨hok, hlw, hinst, hxN, hxL, hbk⟩ := h hc.store hc.levels hc.inst u9
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hbk
  have hcl : InputCellsLe inp { inp with t := t' } :=
    ⟨fun i y hy => hxN.cells i y hy, fun i y hy => hxL i y hy, fun _ _ h => h, fun _ d hd => ⟨d, hd⟩⟩
  refine ⟨⟨rows, ?_⟩, InputOuterEq.refl inp, rfl, ContextProgress.refl inp, hC rfl rfl rfl rfl,
    ⟨arenaVals_prefix_of_extends hc.store.terms.store.packed hok.terms.store.packed hxN.packed,
      arenaVals_prefix_of_extends hc.store.terms.store.extra hok.terms.store.extra hxN.extra,
      arenaVals_prefix_of_extends hc.store.terms.store.level_args hok.terms.store.level_args hxN.level_args,
      arenaVals_prefix_of_extends hc.store.terms.store.wide_masks hok.terms.store.wide_masks hxN.wide_masks,
      arenaVals_prefix_of_extends hc.store.terms.store.nats hok.terms.store.nats hxN.nats,
      arenaVals_prefix_of_extends hc.store.terms.store.strs hok.terms.store.strs hxN.strs,
      arenaVals_prefix_of_extends hc.levels.mem hlw.mem hxL⟩,
    NamesPrefix.refl _, fun _ _ h _ => h, fun _ h => h, fun _ _ h => h⟩
  exact
    { rows := hc.rows
      partialShape := hc.partialShape
      keys := hc.keys
      compactNone := hc.compactNone
      store := hok
      levels := hlw
      inst := hinst
      unpacked := ⟨by rw [b1]; exact u1, by rw [b2]; exact u2, by rw [b3]; exact u3, by rw [b4]; exact u4,
        by rw [b5]; exact u5, by rw [b6]; exact u6, by rw [b7]; exact u7, by rw [b8]; exact u8,
        by rw [b9]; exact u9, u10, u11, u12, u13, u14⟩
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprintsTo hcl rfl (hc.views.congr rfl rfl) hok hlw hc.keys.tables.2.1 }

theorem TypedFrame.ofTerms {inp : parse.Input} {t' : term.Terms}
    (h : StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      inp.t.u.map.base.flat = none →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
        TermArenasExtend inp.t.scope t'.scope ∧ ArenaExtends inp.t.u.levels t'.u.levels ∧
        TermsBackingKept inp.t t') :
    TypedFrame { inp with t := t' } inp :=
  StepFrame.ofTerms cachedContextOK_congr h

end Layered.Session
