import Layered.Check.VerifierFrameOperations
import Layered.Check.VerifierCalls
import Layered.Check.VerifierRewind
import Layered.Check.HoldsRefusal

/-!
# The verifier frame

A returning native authorization returns a valid store (`StoreOK`, `LevelArenaWF`, `InstOK`) whose
node, metadata and level arenas have the input's values, and whose arenas stay private with the same
base wherever the input's are private (`TermsFrame`, the conclusion of `VerifierFrame`). The proof is an induction over the mutual fixed point of
`authorized`, `verify` and `verify_loop`: dependency authorizations chain the frame, and the
operation's verifier runs over a checkpoint that `rewind` restores. The verifier's methods keep the
verifier state by `VF.op`, given the frame of a refused schema check (`HoldsRefusalFrame`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- What a returning authorization keeps: the conclusion of `VerifierFrame`. -/
def TermsFrame (t t' : term.Terms) : Prop :=
  StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    arenaVals t'.scope.nodes = arenaVals t.scope.nodes ∧
    arenaVals t'.scope.«meta» = arenaVals t.scope.«meta» ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
    SameFork t.scope.nodes t'.scope.nodes ∧ SameFork t.scope.«meta» t'.scope.«meta» ∧
    SameFork t.u.levels t'.u.levels ∧ PackingKeep t t'

/-- The store and environment an authorization starts from. -/
structure FrameIn (rows : U32 → Option env.Decl) (ev : env.Environment) (ctx : synthetic.Context)
    (t : term.Terms) : Prop where
  store : StoreOK t.u.levels t.scope
  levels : LevelArenaWF t.u.levels
  inst : InstOK t
  envOK : EnvOK t ev ctx rows

theorem SameFork.refl {α : Type} (a : verified_arena.Arena α) : SameFork a a := fun h => ⟨h, rfl⟩

theorem SameFork.trans {α : Type} {a b c : verified_arena.Arena α} (h : SameFork a b) (h' : SameFork b c) :
    SameFork a c := fun p => ⟨(h' (h p).1).1, (h' (h p).1).2.trans (h p).2⟩

theorem TermsFrame.refl {rows ev ctx} {t : term.Terms} (h : FrameIn rows ev ctx t) : TermsFrame t t :=
  ⟨h.store, h.levels, h.inst, rfl, rfl, rfl, .refl _, .refl _, .refl _, .refl _⟩

theorem TermsFrame.trans {t u v : term.Terms} (a : TermsFrame t u) (b : TermsFrame u v) : TermsFrame t v :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, a.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.1,
    a.2.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.2.2.1,
    a.2.2.2.2.2.2.2.2.2.trans b.2.2.2.2.2.2.2.2.2⟩

theorem FrameIn.frame {rows ev ctx} {t t' : term.Terms} (h : FrameIn rows ev ctx t) (f : TermsFrame t t') :
    FrameIn rows ev ctx t' :=
  ⟨f.1, f.2.1, f.2.2.1, h.envOK.agree (arenaCell_agree h.store.terms.nodesWF f.1.terms.nodesWF f.2.2.2.1)
    (arenaLen_agree h.levels.mem f.2.1.mem f.2.2.2.2.2.1) (EnvAgrees.refl ev) (Or.inr rfl) h.envOK.namesWF⟩

/-- The operation's verifier, run over a checkpoint of the terms its dependencies returned. -/
theorem op_step_frame (arc : ArcBaseGetMutLaw) {rows : U32 → Option env.Decl} (hF : HoldsRefusalFrame rows)
    {ev : env.Environment} {ctx : synthetic.Context} {kn0 : nbe.Known}
    (hkn0 : nbe.Known.new ev ctx = Result.ok kn0) (hres : KnownResolutions ev ctx kn0)
    {t out : term.Terms} {vs after : NativeVerdicts} {declName : U32} {op : native.Op}
    {closure : native.Closure} {deps : Slice native.Op} {i : Usize} {answer : Bool}
    (hin : FrameIn rows ev ctx t) (done_ : ¬ i < Slice.len deps)
    (call : native.verify_loop t ev ctx vs declName op closure deps i = Result.ok (.inr (answer, out, after))) :
    TermsFrame t out := by
  obtain ⟨kn, nat, zero, succ, mark, hb, en, one, built, boolean, r, v, hkn, -, -, -, checkpoint, -, engine,
    levelCall, -, opCall, -, rewind, -⟩ := verify_loop_op_calls done_ call
  rw [hkn0] at hkn
  cases Result.ok_injective hkn
  obtain ⟨G, Δ, st, -, -, -, -, -, ht, -, -, -⟩ :=
    verifier_state_new hin.store hin.levels hin.inst hin.envOK hkn0 hres engine
  subst ht
  obtain ⟨st1, growth, scope, -, -, -⟩ := verifier_one st levelCall
  have oneMap : ArcGetMutLaw → built.u.map.base.flat = en.t.u.map.base.flat :=
    fun hArc => Layered.Session.terms_succ_map_flat hArc levelCall
  have hv : VS rows Δ ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ := ⟨G, st1⟩
  have he : EnvAt rows ev ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ :=
    ⟨ctx, hin.envOK.grow growth.nodesExt hin.levels.mem growth.2.1.mem growth.levelsExt⟩
  obtain ⟨g, -⟩ := VF.op hv opCall hF he
  have metaExt : ArenaExtends en.t.scope.«meta» v.en.t.scope.«meta» := by
    have m := g.metas
    dsimp only at m
    rwa [scope] at m
  obtain ⟨so, lo, io, nv, mv, lv, nb, np, mb, mp, lb, lp⟩ :=
    verifier_rewind_frame arc hin.store hin.levels checkpoint (growth.trans g.ext) metaExt rewind
  exact ⟨so, lo, io, nv, mv, lv, fun p => ⟨by rw [np]; exact p, nb⟩, fun p => ⟨by rw [mp]; exact p, mb⟩,
    fun p => ⟨by rw [lp]; exact p, lb⟩, by rw [nb], by rw [mb], by rw [lb], fun hArc =>
      (Layered.Session.terms_rewind_map_flat hArc rewind).trans ((g.map hArc).trans (oneMap hArc))⟩

/-- The frame of a returning authorization or verification. -/
def AuthorizedFrame (rows : U32 → Option env.Decl) (ev : env.Environment) (ctx : synthetic.Context)
    (f : term.Terms → NativeVerdicts → U32 → Result (Bool × term.Terms × NativeVerdicts)) : Prop :=
  ∀ t vs n b t' vs', f t vs n = Result.ok (b, t', vs') → FrameIn rows ev ctx t → TermsFrame t t'

/-- The frame of a returning verification loop, at the terms it returns either way. -/
def LoopFrame (rows : U32 → Option env.Decl) (ev : env.Environment) (ctx : synthetic.Context)
    (f : term.Terms → NativeVerdicts → U32 → native.Op → native.Closure → Slice native.Op → Usize →
      Result (Sum (term.Terms × NativeVerdicts) (Bool × term.Terms × NativeVerdicts))) : Prop :=
  ∀ t vs n op c deps i r, f t vs n op c deps i = Result.ok r → FrameIn rows ev ctx t →
    TermsFrame t (match r with | .inl p => p.1 | .inr p => p.2.1)

section
open Lean Meta Elab Tactic

set_option hygiene false

/-- Walk a verification body in `h` to its returns: each gives back the starting terms, or the terms
a call of the verification loop returned, whose frame the induction hypothesis `ih` gives. -/
partial def frun : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "frun: no h"
    let some (_, lhs, _) := (← instantiateMVars hd.type).eq? | throwError "frun: h is not an equation"
    if lhs.isAppOf ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| (cases Result.ok_injective h <;> exact TermsFrame.refl hin)))
      return
    let x? := if lhs.isAppOfArity ``Bind.bind 6 then some lhs.getAppArgs[4]!
      else if lhs.isAppOfArity ``Aeneas.Std.bind 4 then some lhs.getAppArgs[2]! else none
    if let some x := x? then
      let isMatch ← match x.getAppFn.constName? with
        | some n => isMatcher n
        | none => pure false
      if x.getAppFn.isFVar then
        evalTactic (← `(tactic| (
          obtain ⟨r, call, h⟩ := bind_eq_ok h
          have P := ih _ _ _ _ _ _ _ r call hin
          rcases r with ⟨t1, vs1⟩ | ⟨b1, t1, vs1⟩ <;> (try simp only [uncurry_apply_pair] at h) <;>
            (try dsimp only at h) <;> (try dsimp only at P) <;> cases Result.ok_injective h <;> exact P)))
      else if x.isAppOf ``Aeneas.Std.Result.ok then
        evalTactic (← `(tactic| ((first | rw [Aeneas.Std.bind_ok] at h | rw [bind_tc_ok] at h); try dsimp only at h)))
      else if isMatch || x.isAppOf ``ite || x.isAppOf ``dite then
        evalTactic (← `(tactic| split at h))
      else
        evalTactic (← `(tactic| (obtain ⟨_, -, h⟩ := bind_eq_ok h; try dsimp only at h)))
    else if ← vcasesDiscrs then pure ()
    else evalTactic (← `(tactic| split at h))
  let gs ← getGoals
  let mut rest := []
  for gl in gs do
    setGoals [gl]
    frun
    rest := rest ++ (← getGoals)
  setGoals rest

elab "frun" : tactic => frun

end

theorem authorized_frame (arc : ArcBaseGetMutLaw) {rows : U32 → Option env.Decl} (hF : HoldsRefusalFrame rows)
    {ev : env.Environment} {ctx : synthetic.Context} {kn0 : nbe.Known}
    (hkn0 : nbe.Known.new ev ctx = Result.ok kn0) (hres : KnownResolutions ev ctx kn0) :
    AuthorizedFrame rows ev ctx (fun t => native.authorized t ev ctx) := by
  refine native.authorized.fixpoint_induct ev ctx (AuthorizedFrame rows ev ctx) (AuthorizedFrame rows ev ctx)
    (LoopFrame rows ev ctx) (by unfold AuthorizedFrame; admissible_call_eq_ok)
    (by unfold AuthorizedFrame; admissible_call_eq_ok) (by unfold LoopFrame; admissible_call_eq_ok) ?_ ?_ ?_
  · intro verify ih t vs n b t' vs' h hin
    dsimp only at h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨verdict, t1, vs1⟩, call, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, vs2⟩, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ih _ _ _ _ _ _ call hin
    · cases Result.ok_injective h
      exact TermsFrame.refl hin
  · intro verify_loop ih t vs n b t' vs' h hin
    dsimp only at h
    frun
  · intro authorized verify_loop iha ihl t vs n op c deps i r h hin
    dsimp only at h
    split at h
    · rename_i lt
      obtain ⟨dep, -, h⟩ := bind_eq_ok h
      obtain ⟨s, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · cases Result.ok_injective h
        exact TermsFrame.refl hin
      · obtain ⟨⟨b1, t1, vs1⟩, call, h⟩ := bind_eq_ok h
        have f1 := iha _ _ _ _ _ _ call hin
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨i2, -, h⟩ := bind_eq_ok h
          exact f1.trans (ihl _ _ _ _ _ _ _ _ h (hin.frame f1))
        · cases Result.ok_injective h
          exact f1
    · rename_i done_
      rcases r with ⟨t1, vs1⟩ | ⟨answer, out, after⟩
      · frun
      · have call : native.verify_loop t ev ctx vs n op c deps i = Result.ok (.inr (answer, out, after)) := by
          rw [native.verify_loop.eq_def]
          simp only [done_, ↓reduceIte]
          exact h
        exact op_step_frame arc hF hkn0 hres hin done_ call

/-- `VerifierFrame`, given the frame of a refused schema check. -/
theorem verifierFrame (arc : ArcBaseGetMutLaw) (hF : ∀ rows, HoldsRefusalFrame rows) : VerifierFrame := by
  intro t ev ctx rows kn vs n b t' vs' store levels inst envOK known resolutions _ _ call
  exact authorized_frame arc (hF rows) known resolutions t vs n b t' vs' call ⟨store, levels, inst, envOK⟩

/-- The verifier frame from the `Arc::get_mut` contract at `storage.Base` alone: a refusing schema check
keeps the frame (`holds_refusal_frame`). -/
theorem verifierFrame_of_base (arc : ArcBaseGetMutLaw) : VerifierFrame :=
  verifierFrame arc fun _ => by
    intro _ _ _ _ _ _ _ _ state ht hl hr hctx call
    exact holds_refusal_frame state ht hl hr hctx call

end Layered.Check

#print axioms Layered.Check.verifierFrame_of_base
