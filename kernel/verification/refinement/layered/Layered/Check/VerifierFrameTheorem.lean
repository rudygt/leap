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
    TermArenasEq t'.scope t.scope ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
    TermsSameFork t t' ∧ PackingKeep t t'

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
  ⟨h.store, h.levels, h.inst, TermArenasEq.refl _, rfl,
    ⟨SameFork.refl _, SameFork.refl _, SameFork.refl _, SameFork.refl _, SameFork.refl _, SameFork.refl _,
      SameFork.refl _, SameFork.refl _⟩, PackingKeep.refl t⟩

theorem TermsFrame.trans {t u v : term.Terms} (a : TermsFrame t u) (b : TermsFrame u v) : TermsFrame t v := by
  obtain ⟨-, -, -, ea, la, ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩, pa⟩ := a
  obtain ⟨sb, wb, ib, eb, lb, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, pb⟩ := b
  exact ⟨sb, wb, ib, eb.trans ea, lb.trans la,
    ⟨f1.trans g1, f2.trans g2, f3.trans g3, f4.trans g4, f5.trans g5, f6.trans g6, f7.trans g7, f8.trans g8⟩,
    pa.trans pb⟩

theorem FrameIn.frame {rows ev ctx} {t t' : term.Terms} (h : FrameIn rows ev ctx t) (f : TermsFrame t t') :
    FrameIn rows ev ctx t' := by
  obtain ⟨hs, hw, hi, he, hl, -, -⟩ := f
  have hcN : termCell t'.scope = termCell t.scope := he.cells_eq hs.terms.store h.store.terms.store
  have hlL : arenaLen t'.u.levels = arenaLen t.u.levels := by
    rw [← arenaVals_length hs.terms.levelsWF, ← arenaVals_length h.store.terms.levelsWF, hl]
  exact ⟨hs, hw, hi, EnvOK.agree h.envOK hcN hlL (EnvAgrees.refl _) (.inr rfl) h.envOK.namesWF⟩

/-- The operation's verifier, run over a checkpoint of the terms its dependencies returned. -/
theorem op_step_frame (arc : ArcBaseGetMutLaw) {rows : U32 → Option env.Decl} (hF : HoldsRefusalFrame rows)
    {ev : env.Environment} {ctx : synthetic.Context} {kn0 : nbe.Known}
    (hkn0 : nbe.Known.new ev ctx = Result.ok kn0) (hres : KnownResolutions ev ctx kn0)
    {t out : term.Terms} {vs after : NativeVerdicts} {declName : U32} {op : native.Op}
    {closure : native.Closure} {deps : Slice native.Op} {i : Usize} {answer : Bool}
    (hin : FrameIn rows ev ctx t) (done_ : ¬ i < Slice.len deps)
    (call : native.verify_loop t ev ctx vs declName op closure deps i = Result.ok (.inr (answer, out, after))) :
    TermsFrame t out := by
  obtain ⟨kn, nat, zero, succ, mark, hb, en, one, built, boolean, r, v, hknew, -, -, -, hcp, -, hen, hsucc, -, hop,
    -, hrw, -⟩ := verify_loop_op_calls done_ call
  obtain rfl : kn = kn0 := Result.ok_injective (hknew.symm.trans hkn0)
  obtain ⟨G, Δ, st, -, -, -, -, -, het, heenv, -, -⟩ :=
    verifier_state_new hin.store hin.levels hin.inst hin.envOK hknew hres hen
  obtain ⟨st1, ext1, -, -, -, -⟩ := verifier_one st hsucc
  have hvs : VS rows Δ ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ := ⟨G, st1⟩
  have henvAt : EnvAt rows ev ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ := by
    have h1 : EnvOK built en.env en.context rows := st1.envOK
    rw [heenv] at h1
    exact ⟨en.context, h1⟩
  obtain ⟨step, -⟩ := VF.op hvs hop hF henvAt
  rw [het] at ext1 hsucc
  have ext : TermsPrivExt t v.en.t := ext1.trans step.ext
  obtain ⟨hs, hw, hi, heq, hvals, ⟨f1, f2, f3, f4, f5, f6, f7⟩, fl⟩ :=
    verifier_rewind_frame arc hin.store hin.levels hin.inst hcp ext hrw
  have sf : ∀ {α : Type} {a b : verified_arena.Arena α}, ArenaForkKeep a b → SameFork a b :=
    fun k p => ⟨k.2 ▸ p, k.1⟩
  refine ⟨hs, hw, hi, heq, hvals, ⟨sf f1, sf f2, sf f3, sf f4, sf f5, sf f6, sf f7, sf fl⟩,
    ⟨by rw [f1.1], by rw [f2.1], by rw [f3.1], by rw [f4.1], by rw [f5.1], by rw [f6.1], by rw [f7.1],
      by rw [fl.1], fun hArc => ?_⟩⟩
  exact (Layered.Session.terms_rewind_map_flat hArc hrw).trans
    ((step.map hArc).trans (Layered.Session.terms_succ_map_flat hArc hsucc))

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
  intro t ev ctx rows kn vs n b t' vs' hok hlw hinst hE hkn hres _ _ h
  exact authorized_frame arc (hF rows) hkn hres t vs n b t' vs' h ⟨hok, hlw, hinst, hE⟩

/-- The verifier frame from the `Arc::get_mut` contract at `storage.Base` alone: a refusing schema check
keeps the frame (`holds_refusal_frame`). -/
theorem verifierFrame_of_base (arc : ArcBaseGetMutLaw) : VerifierFrame :=
  verifierFrame arc fun _ => by
    intro _ _ _ _ _ _ _ _ state ht hl hr hctx call
    exact holds_refusal_frame state ht hl hr hctx call

end Layered.Check

#print axioms Layered.Check.verifierFrame_of_base
