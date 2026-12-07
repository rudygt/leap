import Layered.Check.ArcLaw
import Layered.Check.VerdictProvenance
import Layered.Check.Instantiate

/-!
# The World of an Engine

`engineWorld en` reads every component of the physical world off the engine: nodes and source
levels from its term arena, levels by evaluation, declarations and names from its environment, and
native authorization from the displayed operation name and its verifier receipt. The fields of `WorldMatches` that depend only
on the engine and its term store hold for it outright.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The view an engine exposes (`nbe.rs:1140`). -/
def engineView (en : nbe.Engine) : nbe.View :=
  ⟨en.t, en.s, en.nodes, en.«meta», en.env, en.context, en.known⟩

theorem view_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = ok vw) :
    vw = engineView en := by
  unfold nbe.Engine.view at h
  exact (Result.ok_injective h).symm

def SameFork {α : Type} (a a' : verified_arena.Arena α) : Prop :=
  a.«private» = true → a'.«private» = true ∧ a'.base = a.base

/-- `t'` keeps the packing of `t`'s arena bases and, under the `Arc::get_mut` law, of its level map's base. -/
def PackingKeep (t t' : term.Terms) : Prop :=
  t'.scope.nodes.base.flat = t.scope.nodes.base.flat ∧ t'.scope.«meta».base.flat = t.scope.«meta».base.flat ∧
    t'.u.levels.base.flat = t.u.levels.base.flat ∧ (ArcGetMutLaw → t'.u.map.base.flat = t.u.map.base.flat)

theorem PackingKeep.refl (t : term.Terms) : PackingKeep t t := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem PackingKeep.trans {a b c : term.Terms} (h : PackingKeep a b) (h' : PackingKeep b c) : PackingKeep a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun hArc => (h'.2.2.2 hArc).trans (h.2.2.2 hArc)⟩

/-- The structural obligation for a returning native authorization, including a private fork. -/
def VerifierFrame : Prop :=
  ∀ (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl)
      (kn : nbe.Known) (vs : NativeVerdicts) (n : U32) (b : Bool) (t' : term.Terms) (vs' : NativeVerdicts),
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
    nbe.Known.new ev ctx = ok kn → KnownResolutions ev ctx kn → DeclsClosed t ev → VerdictsOK t ev ctx vs →
    native.authorized t ev ctx vs n = ok (b, t', vs') →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    arenaVals t'.scope.nodes = arenaVals t.scope.nodes ∧
    arenaVals t'.scope.«meta» = arenaVals t.scope.«meta» ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
    SameFork t.scope.nodes t'.scope.nodes ∧ SameFork t.scope.«meta» t'.scope.«meta» ∧
    SameFork t.u.levels t'.u.levels ∧ PackingKeep t t'

/-- The world read off an engine. -/
noncomputable def engineWorld (en : nbe.Engine) : World := by
  classical exact
  { node := fun e => arenaCell en.t.scope.nodes e.val
    srcLevel := fun l => arenaCell en.t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell en.t.u.levels) l u then some h.choose else none
    decl := fun n => if h : ∃ d, nbe.View.decl (engineView en) n = ok (.Ok d) then some (declInfo h.choose)
      else none
    known := en.known
    natOp := fun n => if h : ∃ op s, nbe.View.name (engineView en) n = ok s ∧ native.Op.of s = ok (some op)
      then some h.choose else none
    authorized := fun n => (∃ op s, nbe.View.name (engineView en) n = ok s ∧ native.Op.of s = ok (some op)) ∧
      NativeMatch en.t en.env en.context n }

/-- An owner can pass every recognized positive entry to the evaluator. -/
theorem VerdictsOK.nativeOK_for {en : nbe.Engine} {s : nbe.Store} {ev : env.Environment}
    (hv : VerdictsOK en.t en.env en.context s.native) : NativeOK (engineWorld en) ⟨s, ev⟩ := by
  intro n yes hmem hy op hop
  subst yes
  refine ⟨?_, hv n hmem⟩
  simp only [engineWorld] at hop
  split at hop
  · assumption
  · cases hop

theorem VerdictsOK.nativeOK {en : nbe.Engine}
    (hv : VerdictsOK en.t en.env en.context en.s.native) : NativeOK (engineWorld en) (EngineRd en) :=
  hv.nativeOK_for

variable {en : nbe.Engine}

theorem engineWorld_level {l : U32} {u : Lvl} :
    (engineWorld en).level l = some u ↔ LvlEval (arenaCell en.t.u.levels) l u := by
  classical
  simp only [engineWorld]
  split
  · rename_i h
    constructor
    · intro he; cases he; exact h.choose_spec
    · intro hu; rw [LvlEval.functional h.choose_spec hu]
  · rename_i h
    exact ⟨fun he => (by cases he), fun hu => absurd ⟨u, hu⟩ h⟩

theorem engineWorld_srcLevels (hw : InMemoryArenaWF en.t.u.levels) :
    SourceLevelsMatch (engineWorld en) en.t :=
  ⟨hw, fun _ _ => engineWorld_level.mpr, fun _ _ _ => engineWorld_level.mp⟩

/-- The engine's node overlay agrees with its term arena. -/
def NodeOverlayOK (en : nbe.Engine) : Prop :=
  ∀ k x, en.nodes.val[k]? = some x → arenaCell en.t.scope.nodes k = some x

private theorem slice_get_eq' {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

theorem engineWorld_node (hwf : InMemoryArenaWF en.t.scope.nodes) (hnb : NodeOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (n : expr_ast.Node),
      nbe.Engine.view en = ok vw → nbe.View.node vw e = ok n → (engineWorld en).node e = some n := by
  intro vw e n hvw h
  rw [view_eq hvw] at h
  unfold nbe.View.node at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ho' := slice_get_eq' ho
  rw [cast_usize_val] at ho'
  cases o with
  | none =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    have := arena_index_cell hwf h
    rwa [cast_usize_val] at this
  | some x =>
    cases Result.ok_injective h
    exact hnb _ _ ho'.symm

theorem engineWorld_decl :
    ∀ (vw : nbe.View) (n : U32) (d : env.Decl),
      nbe.Engine.view en = ok vw → nbe.View.decl vw n = ok (.Ok d) →
      ∃ di, (engineWorld en).decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
        di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» := by
  classical
  intro vw n d hvw hd
  rw [view_eq hvw] at hd
  have hex : ∃ d, nbe.View.decl (engineView en) n = ok (.Ok d) := ⟨d, hd⟩
  have hch : hex.choose = d := by
    have h2 := hex.choose_spec.symm.trans hd
    have := Result.ok_injective h2
    cases this
    rfl
  refine ⟨declInfo d, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [engineWorld, hex, ↓reduceDIte, hch]

theorem engineWorld_levelZero (hw : LevelArenaWF en.t.u.levels) :
    (engineWorld en).level 0#u32 = some Lvl.zero :=
  engineWorld_level.mpr (.zero hw.zeroAt0)

theorem engineWorld_levelDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e l : U32), (engineWorld en).node e = some (.«Sort» l) → ((engineWorld en).level l).isSome := by
  intro e l hn
  have hin := hok.terms.levelsIn e.val _ hn
  obtain ⟨u, hu⟩ := lvlEval_exists hw _ l rfl hin
  rw [engineWorld_level.mpr hu]; rfl

theorem engineWorld_argsDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e n : U32) (us : expr_ast.universe_args.UniverseArgs),
      (engineWorld en).node e = some (.Const n us) → ((engineWorld en).args us).isSome := by
  intro e n us hn
  have hin := hok.terms.levelsIn e.val _ hn
  unfold World.args
  have key : ∀ (xs : List U32), (∀ l ∈ xs, l.val < arenaLen en.t.u.levels) →
      (xs.mapM (engineWorld en).level).isSome := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      obtain ⟨u, hu⟩ := lvlEval_exists hw _ x rfl (hx x (.head _))
      obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (ih (fun l hl => hx l (.tail _ hl)))
      simp [List.mapM_cons, engineWorld_level.mpr hu, hls]
  exact key _ hin

theorem engineWorld_natOp :
    ∀ (vw : nbe.View) (n : U32) (s : Str) (op : native.Op),
      nbe.Engine.view en = ok vw → nbe.View.name vw n = ok s → native.Op.of s = ok (some op) →
      (engineWorld en).natOp n = some op := by
  classical
  intro vw n s op hvw hs hop
  rw [view_eq hvw] at hs
  have hex : ∃ op s, nbe.View.name (engineView en) n = ok s ∧ native.Op.of s = ok (some op) :=
    ⟨op, s, hs, hop⟩
  simp only [engineWorld, hex, ↓reduceDIte]
  obtain ⟨s', hs', hop'⟩ := hex.choose_spec
  have hsEq := Result.ok_injective (hs'.symm.trans hs)
  subst hsEq
  have := Result.ok_injective (hop'.symm.trans hop)
  simpa using this

/-- Static world determined solely by `(t, ev, ctx, kn)`, equal to `engineWorld en` for every
engine constructed over those four static components. -/
noncomputable def staticWorld (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (kn : nbe.Known) : World := by
  classical exact
  { node := fun e => arenaCell t.scope.nodes e.val
    srcLevel := fun l => arenaCell t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell t.u.levels) l u then some h.choose else none
    decl := fun n =>
      if h : ∃ d : env.Decl, (do
        let r ← env.Environment.get ev n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) =
        Result.ok (core.result.Result.Ok d)
      then some (declInfo h.choose) else none
    known := kn
    natOp := fun n =>
      if h : ∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)
      then some h.choose else none
    authorized := fun n =>
      (∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)) ∧
      NativeMatch t ev ctx n }

theorem engineWorld_eq_staticWorld {en : nbe.Engine} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (ht : en.t = t) (henv : en.env = ev) (hctx : en.context = ctx) (hkn : en.known = kn) :
    engineWorld en = staticWorld t ev ctx kn := by
  subst ht henv hctx hkn
  unfold engineWorld staticWorld nbe.View.decl nbe.View.name engineView
  rfl

/-- Use the transported receipts of the selected map at the checking context. -/
theorem VerdictsOK.nativeOK_static {t ev ctx kn} {s : nbe.Store} {reader : env.Environment}
    (receipts : VerdictsOK t ev ctx s.native) : NativeOK (staticWorld t ev ctx kn) ⟨s, reader⟩ := by
  intro n yes hm hy op hop
  subst yes
  refine ⟨?_, receipts n hm⟩
  simp only [staticWorld] at hop
  split at hop
  · assumption
  · cases hop

end Layered.Check
