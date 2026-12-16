import Layered.Stateful.EvalPollSimBind
import Layered.Stateful.EvalPollSimExt
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.UniverseSubstitute
import LeapRefinement.Transfer.Twin.FixedInputReplay
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Transfer.Twin.Synthetic
import LeapRefinement.Transfer.Twin.InductiveFront
import LeapRefinement.Host.Transfer.Initialization
import LeapRefinement.Host.Twin.Bodies.L003_0
import LeapRefinement.Host.Twin.Bodies.L004_0
import LeapRefinement.Host.Twin.Bodies.L005_1
import LeapRefinement.Host.Twin.Bodies.L006_0
import LeapRefinement.Host.Twin.Bodies.L019_0
import LeapRefinement.Host.Twin.Bodies.L020_0

/-! Flat-base source replay for term substitution, diagnostic attachment,
`Checker.is_whnf`, and `inductive.unannotated` under `EvalTransferWF` / `TermsFlatWF`. -/

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Layered.Session Layered.Stateful Layered.Check

/-! ### 1. Level-arena extension for `term.Terms.subst_level` -/

private theorem bind_ok_and {α β : Type} {f : Result α} {g : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q : Prop}
    (h1 : f = Result.ok a ∧ P a) (h2 : P a → g a = Result.ok b ∧ Q) :
    (Aeneas.Std.bind f g) = Result.ok b ∧ Q := by
  rw [h1.1, bind_ok]; exact h2 h1.2

private theorem verified_level_store_intern_extends
    {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {node : level_ast.Univ} {r : Option U32}
    (hw : ArenaWF source)
    (h : verified_level_store.intern source hints node = Result.ok (r, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.intern at h
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  have hlen' := arena_len_of_bounded hw.bounded hl
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  have hpush_branch :
      ((if length = core.num.Usize.MAX then Result.ok (none, source, hints)
        else do
          let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
          if length > i then Result.ok (none, source, hints)
          else do
            let index ← lift (UScalar.cast .U32 length)
            let source1 ← verified_arena.Arena.push source node
            let hints1 ← verified_interner.Interner.insert
              level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
              level_ast.Univ.Insts.Leap_kernelStorageStableHash
              level_ast.Univ.Insts.CoreCloneClone
              PairUnivU32.Insts.Leap_kernelStoragePageRecord hints node index
            Result.ok (some index, source1, hints1)) :
        Result (Option U32 × verified_arena.Arena level_ast.Univ × verified_interner.Interner level_ast.Univ U32)) =
      Result.ok (r, source', hints') →
      ArenaWF source' ∧ ArenaExtends source source' := by
    intro hp
    by_cases hm : length = core.num.Usize.MAX
    · rw [ite_eq_left hm] at hp
      cases Result.ok_injective hp
      exact ⟨hw, ArenaExtends.refl _⟩
    · rw [ite_eq_right hm] at hp
      obtain ⟨i, _, hp⟩ := bind_eq_ok hp
      by_cases hg : length > i
      · rw [ite_eq_left hg] at hp
        cases Result.ok_injective hp
        exact ⟨hw, ArenaExtends.refl _⟩
      · rw [ite_eq_right hg] at hp
        obtain ⟨_, _, hp⟩ := bind_eq_ok hp
        obtain ⟨source1, hpush, hp⟩ := bind_eq_ok hp
        obtain ⟨_, _, hp⟩ := bind_eq_ok hp
        cases Result.ok_injective hp
        have hlt : arenaLen source < Usize.max := by
          rw [← hlen']
          have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
          have hle : length.val ≤ Usize.max := by scalar_tac
          have hne : length.val ≠ Usize.max := fun heq =>
            hm (UScalar.eq_of_val_eq (heq.trans hmax.symm))
          omega
        have hres := arena_push_wf hw hlt hpush
        exact ⟨hres.1, hres.2.1⟩
  by_cases hc : b = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ =>
        simp only at h
        exact hpush_branch h
      | inr _ => simp at hs
    | some _ =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ =>
        simp only at h
        exact hpush_branch h
      | inr v =>
        simp only at h
        cases Result.ok_injective h
        have hv : source' = source := by
          simp only [lift, bind_ok] at hs
          obtain ⟨o1, -, hs⟩ := bind_eq_ok hs
          cases o1 with
          | none => simp at hs
          | some old =>
            simp only [Aeneas.Std.bind_assoc] at hs
            obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
            by_cases hb1 : b1 = true
            · simp only [hb1, ↓reduceIte, bind_ok] at hs
              cases Result.ok_injective hs
              rfl
            · simp [hb1] at hs
        subst hv
        exact ⟨hw, ArenaExtends.refl _⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨hw, ArenaExtends.refl _⟩

private theorem make_max_extends {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32} (hw : ArenaWF source)
    (h : verified_level_store.make_max source hints a b = Result.ok (o, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.make_max at h
  repeat' split at h
  all_goals first
    | exact verified_level_store_intern_extends hw h
    | (cases Result.ok_injective h; exact ⟨hw, ArenaExtends.refl _⟩)

theorem universes_max_extends {u u' : term.Universes} {a b r : U32} (hw : ArenaWF u.levels)
    (h : term.Universes.max u a b = Result.ok (r, u')) : ArenaExtends u.levels u'.levels := by
  unfold term.Universes.max at h
  obtain ⟨⟨o, src', hnt'⟩, hmx, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (make_max_extends hw hmx).2

private theorem make_imax_extends {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32} (hw : ArenaWF source)
    (h : verified_level_store.make_imax source hints a b = Result.ok (o, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.make_imax at h
  repeat' split at h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨hw, ArenaExtends.refl _⟩)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h
       repeat' split at h
       all_goals first
         | exact verified_level_store_intern_extends hw h
         | exact make_max_extends hw h)

private theorem verified_level_subst_substitute_extends
    {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {index : U32} {params args : Slice U32} {o : Option U32}
    (hw : ArenaWF source)
    (h : verified_level_subst.substitute source hints index params args =
      Result.ok (o, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  have hgen : ∀ source hints index o source' hints',
      ArenaWF source →
      verified_level_subst.substitute source hints index params args =
        Result.ok (o, source', hints') →
      ArenaWF source' ∧ ArenaExtends source source' := by
    partial_induct verified_level_subst.substitute
    intro f ih source hints index o source' hints' hw h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hs_ext :
        (∀ v, s = Sum.inr v → ArenaWF v.2.1 ∧ ArenaExtends source v.2.1) ∧
        (∀ t, s = Sum.inl t → ArenaWF source) := by
      cases node with
      | Zero =>
        cases Result.ok_injective hs
        exact ⟨fun _ hv => by cases hv; exact ⟨hw, ArenaExtends.refl _⟩, fun _ ht => by cases ht⟩
      | Param _ =>
        obtain ⟨res, _, hs⟩ := bind_eq_ok hs
        cases res with
        | none =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact ⟨hw, ArenaExtends.refl _⟩, fun _ ht => by cases ht⟩
        | some _ =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact ⟨hw, ArenaExtends.refl _⟩, fun _ ht => by cases ht⟩
      | Succ child =>
        obtain ⟨⟨o1, src1, hnt1⟩, hsub, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        have h1 := ih source hints child o1 src1 hnt1 hw hsub
        cases o1 with
        | none =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact h1, fun _ ht => by cases ht⟩
        | some a =>
          obtain ⟨⟨res, src2, hnt2⟩, hint, hs⟩ := bind_eq_ok hs
          simp only [Aeneas.Std.uncurry_apply_pair] at hs
          cases Result.ok_injective hs
          have h2 := verified_level_store_intern_extends h1.1 hint
          exact ⟨fun _ hv => by cases hv; exact ⟨h2.1, h1.2.trans h2.2⟩, fun _ ht => by cases ht⟩
      | Max _ _ =>
        cases Result.ok_injective hs
        exact ⟨(fun _ hv => by cases hv), fun _ _ => hw⟩
      | IMax _ _ =>
        cases Result.ok_injective hs
        exact ⟨(fun _ hv => by cases hv), fun _ _ => hw⟩
    cases s with
    | inr v =>
      cases Result.ok_injective h
      exact hs_ext.1 _ rfl
    | inl t =>
      obtain ⟨node1, left, right⟩ := t
      obtain ⟨⟨o1, src1, hnt1⟩, hsub1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h1 := ih source hints left o1 src1 hnt1 hw hsub1
      cases o1 with
      | none =>
        cases Result.ok_injective h
        exact h1
      | some a =>
        obtain ⟨⟨o2, src2, hnt2⟩, hsub2, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have h2 := ih src1 hnt1 right o2 src2 hnt2 h1.1 hsub2
        cases o2 with
        | none =>
          cases Result.ok_injective h
          exact ⟨h2.1, h1.2.trans h2.2⟩
        | some b =>
          dsimp only at h
          cases node1 with
          | Max _ _ =>
            have h3 := make_max_extends h2.1 h
            exact ⟨h3.1, h1.2.trans (h2.2.trans h3.2)⟩
          | IMax _ _ =>
            have h3 := make_imax_extends h2.1 h
            exact ⟨h3.1, h1.2.trans (h2.2.trans h3.2)⟩
          | _ =>
            have h3 := make_imax_extends h2.1 h
            exact ⟨h3.1, h1.2.trans (h2.2.trans h3.2)⟩
  exact hgen source hints index o source' hints' hw h

private theorem terms_subst_level_extends {t t' : term.Terms} {l r : U32} {ps us : Slice U32}
    (hw : ArenaWF t.u.levels)
    (h : term.Terms.subst_level t l ps us = Result.ok (r, t')) :
    ArenaExtends t.u.levels t'.u.levels := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨r1, u1⟩, hsub, hret⟩ := bind_eq_ok h
  cases Result.ok_injective hret
  unfold term.Universes.subst_level at hsub
  dsimp only at hsub
  split at hsub
  · obtain ⟨⟨o, src', hnt'⟩, hs, hsub⟩ := bind_eq_ok hsub
    obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    cases Result.ok_injective hsub
    exact (verified_level_subst_substitute_extends hw hs).2
  · obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    exact absurd hsub (by simp)

private theorem termsPrefix_of_scope_eq_levels_extend {t t' : term.Terms}
    (hscope : t'.scope = t.scope) (hl : ArenaWF t.u.levels) (hl' : ArenaWF t'.u.levels)
    (hext : ArenaExtends t.u.levels t'.u.levels) : TermsPrefix t t' :=
  ⟨by rw [hscope], by rw [hscope], by rw [hscope], by rw [hscope], by rw [hscope], by rw [hscope],
   Layered.Check.arenaVals_prefix_of_extends hl hl' hext⟩

/-! ### 2. `terms_instantiate_levels_flat_src` and `terms_subst_many_flat_src` -/

private abbrev LevelHintsOK (t : term.Terms) : Prop :=
  ∀ fm, t.u.map.base.deref.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev UniverseReplayOK (t : term.Terms) : Prop :=
  ArenaWF t.u.levels ∧ LevelHintsOK t

private theorem term.Terms.instantiate_levels.subst_levels_loop_src_with_wf
    {ps us : Slice U32} {iter : core.slice.iter.Iter U32} {t : term.Terms}
    {out : alloc.vec.Vec U32} {r : term.Terms × alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : UniverseReplayOK t) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = Result.ok r ∧
      r.1.scope = t.scope ∧ UniverseReplayOK r.1 ∧ ArenaExtends t.u.levels r.1.u.levels := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter U32 × term.Terms × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (r : term.Terms × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (UniverseReplayOK p.2.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        term.Terms.instantiate_levels.subst_levels_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = Result.ok r ∧
          r.1.scope = p.2.2.2.1.scope ∧ UniverseReplayOK r.1 ∧ ArenaExtends p.2.2.2.1.u.levels r.1.u.levels)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (ps, us, iter, t, out) q r rest run).2 wf legal
  intro _ ⟨ps, us, iter, t, out⟩ calls ih start value finish run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [term.Terms.instantiate_levels.subst_levels_loop.eq_def]
  obtain ⟨⟨current, iter'⟩, next, run⟩ := bind_lift_ok run
  rw [next, bind_ok]
  cases current with
  | none =>
    have result := (MBody.evalWith_lift_ok run).1
    refine ⟨result, ?_⟩
    cases Result.ok_injective result
    exact ⟨rfl, wf, ArenaExtends.refl _⟩
  | some l =>
    obtain ⟨⟨i, t'⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨source, scope, wf'⟩ := term.Terms.subst_level_src_with_wf wf.1 wf.2 legal step
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    obtain ⟨out', pushed, run⟩ := bind_lift_ok run
    dsimp only at source pushed ⊢
    change (do
      let (i, t') ← t.subst_level l ps us
      let out' ← out.push i
      term.Terms.instantiate_levels.subst_levels_loop ps us iter' t' out') = Result.ok value ∧ _
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [pushed, bind_ok]
    have hExt1 : ArenaExtends t.u.levels t'.u.levels := terms_subst_level_extends wf.1 source
    obtain ⟨source, resultScope, resultWF, hExt2⟩ :=
      (ih () (ps, us, iter', t', out') mid _ finish (MBody.evalWith_call_ok run)).2
        wf' (allReplies_suffix (pre ▸ legal))
    exact ⟨source, resultScope.trans scope, resultWF, hExt1.trans hExt2⟩

private theorem term.Terms.instantiate_levels.subst_levels_src_with_wf
    {t : term.Terms} {ls ps us : Slice U32} {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : UniverseReplayOK t) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r ∧ r.2.scope = t.scope ∧
      UniverseReplayOK r.2 ∧ ArenaExtends t.u.levels r.2.u.levels := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels.eq_body] at run
  unfold term.Terms.instantiate_levels.subst_levels
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t', out⟩, _, loop, finish⟩ := body_bind_ok run
  obtain ⟨source, scope, resultWF, resultExt⟩ :=
    term.Terms.instantiate_levels.subst_levels_loop_src_with_wf wf legal loop
  rw [iter, bind_ok, source, bind_ok]
  have result := (body_lift_ok finish).1
  refine ⟨result, ?_⟩
  obtain ⟨ua, _, result⟩ := bind_eq_ok result
  cases Result.ok_injective result
  exact ⟨scope, resultWF, resultExt⟩

private abbrev InstantiationWF (t₀ t : term.Terms) : Prop :=
  TermStoreWF t.scope ∧ HintBasesFlatOK t.scope.hints ∧ UniverseReplayOK t ∧ TermsPrefix t₀ t

private abbrev InstantiateCache :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev InstantiateResult := U32 × term.Terms × InstantiateCache

private abbrev InstantiateSelection := (term.Terms × InstantiateCache × expr_ast.Node) ⊕ InstantiateResult

private def instantiateSelectionWF (t₀ : term.Terms) : InstantiateSelection → Prop
  | .inl (t, _, _) => InstantiationWF t₀ t
  | .inr p => InstantiationWF t₀ p.2.1

private theorem substitute_bind {A B : Type} {first : Result A} {next : A → Result B}
    {a : A} {b : B} {P : A → Prop} {Q : B → Prop}
    (source : first = Result.ok a ∧ P a)
    (finish : P a → next a = Result.ok b ∧ Q b) :
    Std.bind first next = Result.ok b ∧ Q b := by
  rw [source.1, bind_ok]
  exact finish source.2

private theorem InstantiationWF.of_scope_eq {t₀ t t' : term.Terms} (wf : InstantiationWF t₀ t)
    (scope : t'.scope = t.scope) (levels : UniverseReplayOK t')
    (ext : ArenaExtends t.u.levels t'.u.levels) : InstantiationWF t₀ t' :=
  ⟨scope.symm ▸ wf.1, scope.symm ▸ wf.2.1, levels,
    wf.2.2.2.trans (termsPrefix_of_scope_eq_levels_extend scope wf.2.2.1.1 levels.1 ext)⟩

set_option hygiene false in
local macro "instantiate_child " value:ident : tactic => `(tactic| (
  obtain ⟨⟨$value, _, _⟩, mid, child, step⟩ := bind_call_ok step
  obtain ⟨⟨_, pre⟩, replay⟩ := ih () _ _ _ _ child
  obtain ⟨source, childWF⟩ := replay wf stepLegal
  dsimp only at source
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at step ⊢
  replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
  replace wf := childWF
))

-- Agreement follows the node-view dispatch and carries the updated store through each child.
private theorem term.Terms.instantiate_levels.go_src_with_wf
    {t₀ t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstantiateCache}
    {r : InstantiateResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : InstantiationWF t₀ t) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.go t e ps us cache = Result.ok r ∧ InstantiationWF t₀ r.2.1 := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.go.eq_body] at run
  let spec (_ : Unit) (p : term.Terms × U32 × Slice U32 × Slice U32 × InstantiateCache)
      (start : Cursor pureSignature) (r : InstantiateResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (InstantiationWF t₀ p.1 → AllReplies (LegalReply pureClosures own) start →
        term.Terms.instantiate_levels.go p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = Result.ok r ∧
          InstantiationWF t₀ r.2.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (t, e, ps, us, cache) q r rest run).2 wf legal
  intro _ ⟨t, e, ps, us, cache⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [term.Terms.instantiate_levels.go.eq_def]
  obtain ⟨s, deref, run⟩ := bind_lift_ok run
  change Result.ok t.scope = Result.ok s at deref
  cases Result.ok_injective deref
  obtain ⟨poly, mid, isPoly, run⟩ := bind_body_ok run
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok,
    scope_backend.Storage.polymorphic_at_src wf.1.packed legal isPoly, bind_ok]
  by_cases polyYes : poly = true
  · rw [ite_eq_left polyYes]
    replace run := (evalWith_dite_pos polyYes).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ isPoly
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    rw [lookup, bind_ok]
    cases cached with
    | some index =>
      have result := (MBody.evalWith_lift_ok run).1
      refine ⟨result, ?_⟩
      cases Result.ok_injective result
      exact wf
    | none =>
      dsimp only at run ⊢
      obtain ⟨s, deref, run⟩ := bind_lift_ok run
      change Result.ok t.scope = Result.ok s at deref
      cases Result.ok_injective deref
      simp only [bind_ok]
      obtain ⟨node, mid, read, run⟩ := bind_body_ok run
      rw [scope_backend.Storage.view_node_src wf.1.packed wf.1.extra legal read, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨selection, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
      have stepLegal := legal
      replace legal := allReplies_suffix (pre ▸ legal)
      refine substitute_bind (a := selection) (P := instantiateSelectionWF t₀)
        (Q := fun p : InstantiateResult => InstantiationWF t₀ p.2.1) ?_ ?_
      · cases node
        all_goals dsimp only at step ⊢
        all_goals try
          (have result := (MBody.evalWith_lift_ok step).1
           refine ⟨result, ?_⟩
           cases Result.ok_injective result
           exact wf)
        case «Sort» l =>
          obtain ⟨⟨_, t'⟩, _, call, step⟩ := bind_body_ok step
          obtain ⟨source, scope, levels⟩ :=
            term.Terms.subst_level_src_with_wf wf.2.2.1.1 wf.2.2.1.2 stepLegal call
          rw [source, bind_ok]
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf.of_scope_eq scope levels (terms_subst_level_extends wf.2.2.1.1 source)
        case Const n empty =>
          obtain ⟨⟨t', ls⟩, mid, arguments, step⟩ := MBody.evalWith_bind_ok step
          refine substitute_bind (a := (t', ls)) (P := fun p => InstantiationWF t₀ p.1) ?_ ?_
          · by_cases isEmpty : empty = true
            · rw [ite_eq_left isEmpty]
              replace arguments := (evalWith_dite_pos isEmpty).symm.trans arguments
              have result := (MBody.evalWith_lift_ok arguments).1
              refine ⟨result, ?_⟩
              obtain ⟨_, _, out⟩ := bind_eq_ok result
              cases Result.ok_injective out
              exact wf
            · rw [ite_eq_right isEmpty]
              replace arguments := (evalWith_dite_neg isEmpty).symm.trans arguments
              obtain ⟨s, deref, arguments⟩ := bind_lift_ok arguments
              change Result.ok t.scope = Result.ok s at deref
              cases Result.ok_injective deref
              obtain ⟨args, mid, read, arguments⟩ := bind_body_ok arguments
              rw [scope_backend.Storage.const_universe_args_src wf.1.packed wf.1.level_args stepLegal read, bind_ok]
              obtain ⟨_, pre⟩ := body_prefix _ _ read
              replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
              obtain ⟨_, slice, arguments⟩ := bind_lift_ok arguments
              rw [slice, bind_ok]
              obtain ⟨⟨_, _⟩, _, substRun, arguments⟩ := bind_body_ok arguments
              obtain ⟨source, scope, levels, lext⟩ :=
                term.Terms.instantiate_levels.subst_levels_src_with_wf wf.2.2.1 stepLegal substRun
              rw [source, bind_ok]
              have result := (MBody.evalWith_lift_ok arguments).1
              refine ⟨result, ?_⟩
              cases Result.ok_injective result
              exact wf.of_scope_eq scope levels lext
          · intro wf
            have result := (MBody.evalWith_lift_ok step).1
            refine ⟨result, ?_⟩
            cases Result.ok_injective result
            exact wf
        case App | Lam | Pi =>
          instantiate_child lhs
          instantiate_child rhs
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        case Let =>
          instantiate_child domain
          instantiate_child val
          instantiate_child body
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        case Proj =>
          instantiate_child arg
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
      · intro wf
        cases selection with
        | inr saved =>
          have result := (MBody.evalWith_lift_ok run).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        | inl selected =>
          obtain ⟨termStore, cache, node⟩ := selected
          dsimp only [instantiateSelectionWF] at wf
          dsimp only at run ⊢
          obtain ⟨s, deref, run⟩ := bind_lift_ok run
          change Result.ok termStore.scope = Result.ok s at deref
          cases Result.ok_injective deref
          simp only [Aeneas.Std.uncurry_apply_pair]
          rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref termStore = Result.ok termStore.scope from rfl,
            bind_ok]
          obtain ⟨same, mid, compare, run⟩ := bind_body_ok run
          rw [scope_backend.Storage.same_node_src wf.1.packed.base wf.1.extra.base wf.1.level_args.base
            wf.1.nats.base wf.1.strs.base legal compare, bind_ok]
          by_cases equal : same = true
          · rw [ite_eq_left equal]
            replace run := (evalWith_dite_pos equal).symm.trans run
            have result := (MBody.evalWith_lift_ok run).1
            refine ⟨result, ?_⟩
            obtain ⟨_, _, result⟩ := bind_eq_ok result
            cases Result.ok_injective result
            exact wf
          · rw [ite_eq_right equal]
            replace run := (evalWith_dite_neg equal).symm.trans run
            obtain ⟨_, pre⟩ := body_prefix _ _ compare
            obtain ⟨⟨_, _⟩, _, made, run⟩ := bind_body_ok run
            obtain ⟨source, htNew, huNew, hpreNew⟩ := term_node_flat_src
              ⟨wf.1, wf.2.2.1.1, wf.2.1⟩ (allReplies_suffix (pre ▸ legal)) made
            rw [source, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            have result := (MBody.evalWith_lift_ok run).1
            refine ⟨result, ?_⟩
            obtain ⟨_, _, result⟩ := bind_eq_ok result
            cases Result.ok_injective result
            exact ⟨htNew.storeWF, htNew.hints,
              ⟨htNew.levelsWF, fun fm hfm => wf.2.2.1.2 fm (by rw [← huNew]; exact hfm)⟩,
              wf.2.2.2.trans hpreNew⟩
  · rw [ite_eq_right polyYes]
    replace run := (evalWith_dite_neg polyYes).symm.trans run
    have result := (MBody.evalWith_lift_ok run).1
    refine ⟨result, ?_⟩
    cases Result.ok_injective result
    exact wf

set_option hygiene false in
local macro "instantiate_cache_finish" : tactic => `(tactic| (
  repeat' (obtain ⟨_, stepSource, run⟩ := body_bind_lift_ok run
           rw [stepSource, bind_ok]
           try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢)
  obtain ⟨⟨_, _, _⟩, _, go, run⟩ := body_bind_ok run
  obtain ⟨source, postWF⟩ := term.Terms.instantiate_levels.go_src_with_wf (run := go)
    (legal := legal) (t₀ := t) (wf := by exact ⟨wf.1, wf.2.1, wf.2.2.1,
      ⟨wf.2.2.2.packed, wf.2.2.2.extra, wf.2.2.2.level_args, wf.2.2.2.wide_masks,
       wf.2.2.2.nats, wf.2.2.2.strs, wf.2.2.2.levels⟩⟩)
  erw [source, bind_ok]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨⟨postWF.1, postWF.2.2.1.1, postWF.2.1⟩, postWF.2.2.1.2,
    ⟨postWF.2.2.2.packed, postWF.2.2.2.extra, postWF.2.2.2.level_args, postWF.2.2.2.wide_masks,
     postWF.2.2.2.nats, postWF.2.2.2.strs, postWF.2.2.2.levels⟩⟩
))
/-- Flat-base replay of `term.Terms.instantiate_levels` with `TermsFlatWF`, `LevelMapFlatOK`, and `TermsPrefix`. -/
theorem terms_instantiate_levels_flat_src
    {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermsFlatWF t) (hlm : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = Result.ok (r, rest)) :
    t.instantiate_levels e ps us = Result.ok r ∧
      TermsFlatWF r.2 ∧ Layered.Nbe.LevelMapFlatOK r.2.u ∧ TermsPrefix t r.2 := by
  have wf : InstantiationWF t t := ⟨ht.storeWF, ht.hints, ⟨ht.levelsWF, hlm⟩, TermsPrefix.refl t⟩
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.eq_body] at run
  unfold term.Terms.instantiate_levels
  obtain ⟨empty, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  by_cases noParams : empty = true
  · rw [ite_eq_left noParams]
    have fin := (body_lift_ok ((body_dite_pos noParams).symm.trans run)).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact ⟨ht, hlm, TermsPrefix.refl t⟩
  · rw [ite_eq_right noParams]
    replace run := (body_dite_neg noParams).symm.trans run
    obtain ⟨s, deref, run⟩ := body_bind_lift_ok run
    change Result.ok t.scope = Result.ok s at deref
    cases Result.ok_injective deref
    rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
    obtain ⟨poly, mid, read, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.polymorphic_at_src ht.storeWF.packed legal read, bind_ok]
    by_cases isPoly : poly = true
    · rw [ite_eq_left isPoly]
      replace run := (body_dite_pos isPoly).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨identical, mid, check, run⟩ := body_bind_ok run
      rw [verified_level_subst.identity_src ht.levelsWF.base legal check, bind_ok]
      by_cases identity : identical = true
      · rw [ite_eq_left identity]
        have fin := (body_lift_ok ((body_dite_pos identity).symm.trans run)).1
        refine ⟨fin, ?_⟩
        cases Result.ok_injective fin
        exact ⟨ht, hlm, TermsPrefix.refl t⟩
      · rw [ite_eq_right identity]
        replace run := (body_dite_neg identity).symm.trans run
        obtain ⟨_, pre⟩ := body_prefix _ _ check
        replace legal := allReplies_suffix (pre ▸ legal)
        obtain ⟨⟨memo, emptyMemo⟩, take, run⟩ := body_bind_lift_ok run
        rw [take, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨newParams, compare, run⟩ := body_bind_lift_ok run
        erw [compare, bind_ok]
        by_cases paramsChanged : newParams = true
        · rw [ite_eq_left paramsChanged]
          replace run := (body_dite_pos paramsChanged).symm.trans run
          instantiate_cache_finish
        · rw [ite_eq_right paramsChanged]
          replace run := (body_dite_neg paramsChanged).symm.trans run
          obtain ⟨newLevels, compare, run⟩ := body_bind_lift_ok run
          erw [compare, bind_ok]
          by_cases levelsChanged : newLevels = true
          · rw [ite_eq_left levelsChanged]
            replace run := (body_dite_pos levelsChanged).symm.trans run
            instantiate_cache_finish
          · rw [ite_eq_right levelsChanged]
            replace run := (body_dite_neg levelsChanged).symm.trans run
            instantiate_cache_finish
    · rw [ite_eq_right isPoly]
      have fin := (body_lift_ok ((body_dite_neg isPoly).symm.trans run)).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin
      exact ⟨ht, hlm, TermsPrefix.refl t⟩

section ScopeSubstitution

open Layered.Terms
local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

private abbrev ScopeReplayOK (s₀ s : scope_backend.Storage) : Prop :=
  TermStoreWF s ∧ HintBasesFlatOK s.hints ∧ TermArenasExtend s₀ s

private abbrev ScopeResult := Option U32 × scope_backend.Storage
private abbrev ScopeSelection := (scope_backend.Storage × scope_store.Shape) ⊕ ScopeResult

private def ScopeSelectionOK (s₀ : scope_backend.Storage) : ScopeSelection → Prop
  | .inl p => ScopeReplayOK s₀ p.1
  | .inr p => ScopeReplayOK s₀ p.2

set_option hygiene false in
local macro "scope_return " step:ident : tactic => `(tactic| (
  have result := (MBody.evalWith_lift_ok $step).1
  refine ⟨result, ?_⟩
  cases Result.ok_injective result
  exact wf
))

set_option hygiene false in
local macro "scope_child " result:ident : tactic => `(tactic| (
  obtain ⟨⟨$result, _⟩, mid, child, step⟩ := bind_call_ok step
  obtain ⟨⟨_, pre⟩, replay⟩ := ih () _ _ _ _ child
  obtain ⟨source, childWF⟩ := replay wf stepLegal
  dsimp only at source
  rw [source]
  simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at step ⊢
  replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
  replace wf := childWF
))

set_option hygiene false in
local macro "scope_more" : tactic => `(tactic| (
  scope_child childResult
  cases childResult
  on_goal 1 => scope_return step
))

set_option hygiene false in
local macro "scope_enter_binder" : tactic => `(tactic| (
  obtain ⟨increased, arity, step⟩ := bind_lift_ok step
  rw [arity, bind_ok]
  cases increased
  on_goal 1 => scope_return step
))

set_option hygiene false in
local macro "scope_structural_cases" : tactic => `(tactic| (
  case Rigid =>
    scope_return step
  case App =>
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Bind =>
    scope_enter_binder
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Let =>
    scope_enter_binder
    scope_more
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Proj =>
    scope_child finalResult
    cases finalResult <;> scope_return step
))

set_option hygiene false in
local macro "scope_read_bound" : tactic => `(tactic| (
  obtain ⟨bound, mid, read, run⟩ := bind_body_ok run
  have source : scope_store.Store.bound SI s e = Result.ok bound :=
    scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound_src wf.1.packed.base wf.1.wide_masks.base legal read
  rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨threshold, cast, run⟩ := bind_lift_ok run
  rw [cast, bind_ok]
))

set_option hygiene false in
local macro "scope_read_shape" : tactic => `(tactic| (
  obtain ⟨shape, mid, read, run⟩ := bind_body_ok run
  have direct := scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape_src
    wf.1.packed.base wf.1.extra.base legal read
  have source : scope_store.Store.shape SI s e = Result.ok shape := direct
  first | rw [direct, bind_ok] | rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨selection, mid, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
  have stepLegal := legal
  replace legal := allReplies_suffix (pre ▸ legal)
  refine substitute_bind (a := selection) (P := ScopeSelectionOK s₀)
    (Q := fun p : ScopeResult => ScopeReplayOK s₀ p.2) ?_ ?_
))

set_option hygiene false in
local macro "scope_intern" : tactic => `(tactic| (
  obtain ⟨s, shape⟩ := selected
  dsimp only [ScopeSelectionOK] at wf
  simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  obtain ⟨⟨result, store'⟩, mid, internRun, run⟩ := bind_body_ok run
  obtain ⟨source, postScope, postExt⟩ := scope_intern_flat_src ⟨wf.1, wf.2.1⟩ legal internRun
  rw [source, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  replace wf : ScopeReplayOK s₀ store' := ⟨postScope.storeWF, postScope.hints, wf.2.2.trans postExt⟩
))

-- The recursive calls may extend the arenas before the parent interns its shifted node.
private theorem verified_scope_engine.shift_src_with_wf
    {s₀ s : scope_backend.Storage} {e cutoff amount : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : ScopeReplayOK s₀ s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.shift.Storage s e cutoff amount).eval
      (Twin.Body.Kernel.verified_scope_engine.shift.Storage s e cutoff amount).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.shift SI s e cutoff amount = Result.ok r ∧ ScopeReplayOK s₀ r.2 := by
  rw [Twin.Body.Kernel.verified_scope_engine.shift.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK s₀ p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.shift SI p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok r ∧ ScopeReplayOK s₀ r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, cutoff, amount) q r rest run).2 wf legal
  intro _ ⟨s, e, cutoff, amount⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.shift.eq_def]
  by_cases zero : amount = 0#u32
  · rw [ite_eq_left zero]
    replace run := (evalWith_dite_pos zero).symm.trans run
    scope_return run
  · rw [ite_eq_right zero]
    replace run := (evalWith_dite_neg zero).symm.trans run
    scope_read_bound
    by_cases small : bound ≤ threshold
    · rw [ite_eq_left small]
      replace run := (evalWith_dite_pos small).symm.trans run
      scope_return run
    · rw [ite_eq_right small]
      replace run := (evalWith_dite_neg small).symm.trans run
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          have source := (MBody.evalWith_lift_ok step).1
          refine ⟨source, ?_⟩
          obtain ⟨shifted, _, source⟩ := bind_eq_ok source
          cases shifted <;> (cases Result.ok_injective source; exact wf)
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result <;> scope_return run

private theorem scope_save_subst_wf {s₀ s s' : scope_backend.Storage} {e value depth r : U32}
    (wf : ScopeReplayOK s₀ s) (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth r = Result.ok s') :
    ScopeReplayOK s₀ s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at source
  unwind source
  all_goals
    cases Result.ok_injective source
    have terms := wf.1
    cases terms
    exact ⟨by constructor <;> assumption, wf.2.1, ⟨wf.2.2.packed, wf.2.2.extra, wf.2.2.level_args, wf.2.2.wide_masks, wf.2.2.nats, wf.2.2.strs⟩⟩

private theorem scope_save_block_wf {s₀ s s' : scope_backend.Storage} {e depth r : U32}
    (wf : ScopeReplayOK s₀ s) (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e depth r = Result.ok s') :
    ScopeReplayOK s₀ s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at source
  obtain ⟨_, _, source⟩ := bind_eq_ok source
  cases Result.ok_injective source
  have terms := wf.1
  cases terms
  exact ⟨by constructor <;> assumption, wf.2.1, ⟨wf.2.2.packed, wf.2.2.extra, wf.2.2.level_args, wf.2.2.wide_masks, wf.2.2.nats, wf.2.2.strs⟩⟩

set_option hygiene false in
local macro "scope_shift_argument" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, shiftRun, step⟩ := bind_body_ok step
  obtain ⟨source, shiftedWF⟩ := verified_scope_engine.shift_src_with_wf wf stepLegal shiftRun
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace wf := shiftedWF
  scope_return step
))

-- The traversal carries the returned storage through recursive calls and the cache write.
private theorem verified_scope_engine.subst_src_with_wf
    {s₀ s : scope_backend.Storage} {e argument depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : ScopeReplayOK s₀ s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.subst.Storage s e argument depth).eval
      (Twin.Body.Kernel.verified_scope_engine.subst.Storage s e argument depth).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.subst SI s e argument depth = Result.ok r ∧ ScopeReplayOK s₀ r.2 := by
  rw [Twin.Body.Kernel.verified_scope_engine.subst.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK s₀ p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.subst SI p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok r ∧ ScopeReplayOK s₀ r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, argument, depth) q r rest run).2 wf legal
  intro _ ⟨s, e, argument, depth⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.subst.eq_def]
  scope_read_bound
  by_cases small : bound ≤ threshold
  · rw [ite_eq_left small]
    replace run := (evalWith_dite_pos small).symm.trans run
    scope_return run
  · rw [ite_eq_right small]
    replace run := (evalWith_dite_neg small).symm.trans run
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    have lookupSource : scope_store.Store.cached_subst SI s e argument depth = Result.ok cached := lookup
    rw [lookupSource, bind_ok]
    cases cached with
    | some index => scope_return run
    | none =>
      dsimp only at run ⊢
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          obtain ⟨⟨replaceIndex, index⟩, find, step⟩ := bind_lift_ok step
          rw [find, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          by_cases replaceIt : replaceIndex = true
          · rw [ite_eq_left replaceIt]
            replace step := (evalWith_dite_pos replaceIt).symm.trans step
            scope_shift_argument
          · rw [ite_eq_right replaceIt]
            replace step := (evalWith_dite_neg replaceIt).symm.trans step
            scope_return step
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result with
          | none => scope_return run
          | some index =>
            dsimp only at run ⊢
            obtain ⟨_, saved, run⟩ := bind_lift_ok run
            rw [saved, bind_ok]
            have done := (MBody.evalWith_lift_ok run).1
            cases Result.ok_injective done
            exact ⟨rfl, scope_save_subst_wf wf saved⟩

-- The traversal carries the returned storage through recursive calls and the cache write.
private theorem verified_scope_engine.block_src_with_wf
    {s₀ s : scope_backend.Storage} {e depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : ScopeReplayOK s₀ s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.block.Storage s e depth).eval
      (Twin.Body.Kernel.verified_scope_engine.block.Storage s e depth).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.block SI s e depth = Result.ok r ∧ ScopeReplayOK s₀ r.2 := by
  rw [Twin.Body.Kernel.verified_scope_engine.block.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK s₀ p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.block SI p.1 p.2.1 p.2.2 = Result.ok r ∧ ScopeReplayOK s₀ r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, depth) q r rest run).2 wf legal
  intro _ ⟨s, e, depth⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.block.eq_def]
  scope_read_bound
  by_cases small : bound ≤ threshold
  · rw [ite_eq_left small]
    replace run := (evalWith_dite_pos small).symm.trans run
    scope_return run
  · rw [ite_eq_right small]
    replace run := (evalWith_dite_neg small).symm.trans run
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    have lookupSource : scope_store.Store.cached_block SI s e depth = Result.ok cached := lookup
    rw [lookupSource, bind_ok]
    cases cached with
    | some index => scope_return run
    | none =>
      dsimp only at run ⊢
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          obtain ⟨countValue, count, step⟩ := bind_lift_ok step
          rw [count, bind_ok]
          obtain ⟨limit, cast, step⟩ := bind_lift_ok step
          rw [cast, bind_ok]
          by_cases oversized : countValue > limit
          · rw [ite_eq_left oversized]
            replace step := (evalWith_dite_pos oversized).symm.trans step
            scope_return step
          · rw [ite_eq_right oversized]
            replace step := (evalWith_dite_neg oversized).symm.trans step
            obtain ⟨_, cast, step⟩ := bind_lift_ok step
            rw [cast, bind_ok]
            obtain ⟨⟨replaceIndex, index⟩, find, step⟩ := bind_lift_ok step
            rw [find, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            by_cases replaceIt : replaceIndex = true
            · rw [ite_eq_left replaceIt]
              replace step := (evalWith_dite_pos replaceIt).symm.trans step
              obtain ⟨_, cast, step⟩ := bind_lift_ok step
              rw [cast, bind_ok]
              obtain ⟨_, argument, step⟩ := bind_lift_ok step
              rw [argument, bind_ok]
              scope_shift_argument
            · rw [ite_eq_right replaceIt]
              replace step := (evalWith_dite_neg replaceIt).symm.trans step
              scope_return step
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result with
          | none => scope_return run
          | some index =>
            dsimp only at run ⊢
            obtain ⟨_, saved, run⟩ := bind_lift_ok run
            rw [saved, bind_ok]
            have done := (MBody.evalWith_lift_ok run).1
            cases Result.ok_injective done
            exact ⟨rfl, scope_save_block_wf wf saved⟩

private theorem scope_set_arguments_wf {s₀ s s' : scope_backend.Storage} {values : alloc.vec.Vec U32}
    (wf : ScopeReplayOK s₀ s) (source : s.set_arguments values = Result.ok s') :
    ScopeReplayOK s₀ s' := by
  unfold scope_backend.Storage.set_arguments at source
  unwind source
  all_goals
    cases Result.ok_injective source
    have terms := wf.1
    cases terms
    exact ⟨by constructor <;> assumption, wf.2.1, ⟨wf.2.2.packed, wf.2.2.extra, wf.2.2.level_args, wf.2.2.wide_masks, wf.2.2.nats, wf.2.2.strs⟩⟩

private theorem scope_backend.Storage.single_flat_src
    {s₀ s : scope_backend.Storage} {e value depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : ScopeReplayOK s₀ s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.single s e value depth).eval
      (Twin.Body.Kernel.scope_backend.Storage.single s e value depth).entry q = Result.ok (r, rest)) :
    s.single e value depth = Result.ok r ∧ ScopeReplayOK s₀ r.2 := by
  rw [Twin.Body.Kernel.scope_backend.Storage.single.eq_body] at run
  exact verified_scope_engine.subst_src_with_wf wf legal run

private theorem scope_backend.Storage.many_flat_src
    {s₀ s : scope_backend.Storage} {e : U32} {values : alloc.vec.Vec U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : ScopeReplayOK s₀ s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.many s e values).eval
      (Twin.Body.Kernel.scope_backend.Storage.many s e values).entry q = Result.ok (r, rest)) :
    s.many e values = Result.ok r ∧ ScopeReplayOK s₀ r.2 := by
  rw [Twin.Body.Kernel.scope_backend.Storage.many.eq_body] at run
  unfold scope_backend.Storage.many
  obtain ⟨empty, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  by_cases noValues : empty = true
  · rw [ite_eq_left noValues]
    have fin := (body_lift_ok ((body_dite_pos noValues).symm.trans run)).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact wf
  · rw [ite_eq_right noValues]
    replace run := (body_dite_neg noValues).symm.trans run
    obtain ⟨bound, mid, read, run⟩ := body_bind_ok run
    have boundSource := scope_backend.Storage.short_bound_at_src wf.1.packed legal read
    rw [boundSource, bind_ok]
    by_cases closed : bound = 0#u16
    · rw [ite_eq_left closed]
      have fin := (body_lift_ok ((body_dite_pos closed).symm.trans run)).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin
      exact wf
    · rw [ite_eq_right closed]
      replace run := (body_dite_neg closed).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨bound', mid, read, run⟩ := body_bind_ok run
      have same := Result.ok_injective
        (boundSource.symm.trans (scope_backend.Storage.short_bound_at_src wf.1.packed legal read))
      subst bound'
      simp only [bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      by_cases one : bound = 1#u16
      · rw [ite_eq_left one]
        replace run := (body_dite_pos one).symm.trans run
        obtain ⟨_, offset, run⟩ := body_bind_lift_ok run
        rw [offset, bind_ok]
        obtain ⟨_, index, run⟩ := body_bind_lift_ok run
        rw [index, bind_ok]
        exact scope_backend.Storage.single_flat_src wf legal run
      · rw [ite_eq_right one]
        replace run := (body_dite_neg one).symm.trans run
        obtain ⟨_, args, run⟩ := body_bind_lift_ok run
        rw [args, bind_ok]
        exact verified_scope_engine.block_src_with_wf (scope_set_arguments_wf wf args) legal run

private theorem term.scope_adapter.single_flat_src
    {t : term.Terms} {e value depth : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : ScopeReplayOK t.scope t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.scope_adapter.single t e value depth).eval
      (Twin.Body.Kernel.term.scope_adapter.single t e value depth).entry q = Result.ok (r, rest)) :
    term.scope_adapter.single t e value depth = Result.ok r ∧
      ScopeReplayOK t.scope r.2.scope ∧ r.2.u = t.u := by
  rw [Twin.Body.Kernel.term.scope_adapter.single.eq_body] at run
  unfold term.scope_adapter.single
  obtain ⟨⟨out, s'⟩, _, single, finish⟩ := body_bind_ok run
  obtain ⟨src, wf'⟩ := scope_backend.Storage.single_flat_src wf legal single
  rw [src, bind_ok]
  have fin := (body_lift_ok finish).1
  refine ⟨fin, ?_⟩
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  cases Result.ok_injective fin
  exact ⟨wf', rfl⟩

/-- Flat-base replay of `term.Terms.subst_many` with `TermsFlatWF`, unchanged `.u`, and `TermsPrefix`. -/
theorem terms_subst_many_flat_src
    {t : term.Terms} {e : U32} {values : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermsFlatWF t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many t e values).entry q = Result.ok (r, rest)) :
    t.subst_many e values = Result.ok r ∧
      TermsFlatWF r.2 ∧ r.2.u = t.u ∧ TermsPrefix t r.2 := by
  have wf : ScopeReplayOK t.scope t.scope := ⟨ht.storeWF, ht.hints, TermArenasExtend.refl _⟩
  rw [Twin.Body.Kernel.term.Terms.subst_many.eq_body, Twin.Body.Kernel.term.scope_adapter.many.eq_body] at run
  unfold term.Terms.subst_many term.scope_adapter.many
  by_cases one : values.len = 1#usize
  · rw [ite_eq_left one]
    replace run := (body_dite_pos one).symm.trans run
    obtain ⟨_, value, run⟩ := body_bind_lift_ok run
    rw [value, bind_ok]
    obtain ⟨src, wf', hu⟩ := term.scope_adapter.single_flat_src wf legal run
    exact ⟨src, ⟨wf'.1, hu ▸ ht.levelsWF, wf'.2.1⟩, hu,
      termsPrefix_of_extend ht.storeWF wf'.1 wf'.2.2 hu⟩
  · rw [ite_eq_right one]
    replace run := (body_dite_neg one).symm.trans run
    obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
    rw [copied, bind_ok]
    obtain ⟨⟨out, s'⟩, _, many, finish⟩ := body_bind_ok run
    obtain ⟨src, wf'⟩ := scope_backend.Storage.many_flat_src wf legal many
    rw [src, bind_ok]
    have fin := (body_lift_ok finish).1
    refine ⟨fin, ?_⟩
    obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    cases Result.ok_injective fin
    exact ⟨⟨wf'.1, ht.levelsWF, wf'.2.1⟩, rfl,
      termsPrefix_of_extend ht.storeWF wf'.1 wf'.2.2 rfl⟩

/-- Flat-base replay of `term.Terms.subst` with `TermsFlatWF`, unchanged `.u`, and `TermsPrefix`. -/
theorem terms_subst_flat_src
    {t : term.Terms} {e value : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermsFlatWF t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst t e value).eval
      (Twin.Body.Kernel.term.Terms.subst t e value).entry q = Result.ok (r, rest)) :
    t.subst e value = Result.ok r ∧
      TermsFlatWF r.2 ∧ r.2.u = t.u ∧ TermsPrefix t r.2 := by
  have wf : ScopeReplayOK t.scope t.scope := ⟨ht.storeWF, ht.hints, TermArenasExtend.refl _⟩
  rw [Twin.Body.Kernel.term.Terms.subst.eq_body, Twin.Body.Kernel.term.Terms.subst_at.eq_body] at run
  unfold term.Terms.subst term.Terms.subst_at
  obtain ⟨src, wf', hu⟩ := term.scope_adapter.single_flat_src wf legal run
  exact ⟨src, ⟨wf'.1, hu ▸ ht.levelsWF, wf'.2.1⟩, hu,
    termsPrefix_of_extend ht.storeWF wf'.1 wf'.2.2 hu⟩

end ScopeSubstitution

/-! ### 3. Flat-base replay of `error.ErrorDiagnostic.attach` -/

section ErrorAttach

private abbrev ImporterFlatOK (src : term.Terms) (i : error.Importer) : Prop :=
  i.source = src ∧ TermsFlatWF i.target ∧ Layered.Nbe.LevelMapFlatOK i.target.u

private theorem importer_expr_loop0_loop0_flat_src
    {src : term.Terms} {iter : core.slice.iter.Iter U32}
    {i : error.Importer} {root : U32} {todo : alloc.vec.Vec (U32 × Bool)}
    {e : U32} {ready : Bool} {e1 : U32} {ready1 : Bool} {n n1 : U32}
    {us : expr_ast.universe_args.UniverseArgs} {out : alloc.vec.Vec U32}
    {sl : Slice U32} {t t1 : term.Terms}
    {r : error.Importer × alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Importer.expr_loop0_loop0 iter i root todo e ready e1 ready1 n n1 us out sl t t1).eval
      (Twin.Body.Kernel.error.Importer.expr_loop0_loop0 iter i root todo e ready e1 ready1 n n1 us out sl t t1).entry q = Result.ok (r, rest)) :
    error.Importer.expr_loop0_loop0 iter i root todo e ready e1 ready1 n n1 us out sl t t1 = Result.ok r ∧
      ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.Importer.expr_loop0_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : core.slice.iter.Iter U32 × error.Importer × U32 × alloc.vec.Vec (U32 × Bool) × U32 × Bool ×
        U32 × Bool × U32 × U32 × expr_ast.universe_args.UniverseArgs × alloc.vec.Vec U32 ×
        Slice U32 × term.Terms × term.Terms)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.Importer.expr_loop0_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = Result.ok res ∧
          ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (iter, i, root, todo, e, ready, e1, ready1, n, n1, us, out, sl, t, t1) q r rest run).2 hi legal
  intro _ ⟨it, imp, root, todo, e, ready, e1, ready1, n, n1, us, acc, sl, t, t1⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.Importer.expr_loop0_loop0.eq_def]
  obtain ⟨⟨cur, it'⟩, hnext, run⟩ := bind_lift_ok run
  rw [hnext, bind_ok]
  cases cur with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some l =>
    obtain ⟨⟨lv, imp'⟩, mid, lrun, run⟩ := bind_body_ok run
    have lsrc := error.Importer.level_src (hi.1 ▸ hs) hi.2.1.levelsWF hi.2.2 legal lrun
    have lwf : ImporterFlatOK src imp' := by
      unfold error.Importer.level at lsrc
      obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
      obtain ⟨imp1, hloop, lsrc⟩ := bind_eq_ok lsrc
      obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
      cases Result.ok_injective lsrc
      have hgen : ∀ todo (x y : error.Importer),
          error.Importer.level_loop todo x = Result.ok y →
          ImporterFlatOK src x → ImporterFlatOK src y := by
        partial_induct error.Importer.level_loop
        intro _ ihL todo x y hlp hx
        obtain ⟨⟨e0, td⟩, _, hlp⟩ := bind_eq_ok hlp
        cases e0 with
        | none => cases Result.ok_injective hlp; exact hx
        | some p =>
          rcases p with ⟨l0, r0⟩
          obtain ⟨cached, _, hlp⟩ := bind_eq_ok hlp
          by_cases hc : cached = true
          · rw [ite_eq_left hc] at hlp; exact ihL td x y hlp hx
          · rw [ite_eq_right hc] at hlp
            obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
            obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
            by_cases hr : r0 = true
            · rw [ite_eq_left hr] at hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              obtain ⟨⟨_, u'⟩, hlv, hlp⟩ := bind_eq_ok hlp
              obtain ⟨⟨_, _⟩, _, hlp⟩ := bind_eq_ok hlp
              have hu := term.Universes.level_wf hx.2.1.levelsWF hx.2.2 hlv
              exact ihL _ _ y hlp ⟨hx.1, ⟨hx.2.1.storeWF, hu.1, hx.2.1.hints⟩, hu.2⟩
            · rw [ite_eq_right hr] at hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              exact ihL _ x y hlp hx
      exact hgen _ imp imp' hloop hi
    obtain ⟨_, pre⟩ := body_prefix _ _ lrun
    obtain ⟨acc', hpush, run⟩ := bind_lift_ok run
    dsimp only at lsrc hpush ⊢
    change (do
      let (i1, i2) ← imp.level l
      let out1 ← acc.push i1
      error.Importer.expr_loop0_loop0 it' i2 root todo e ready e1 ready1 n n1 us out1 sl t t1) = Result.ok value ∧ _
    rw [lsrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hpush, bind_ok]
    exact (ih () (it', imp', root, todo, e, ready, e1, ready1, n, n1, us, acc', sl, t, t1) mid value finish
      (MBody.evalWith_call_ok run)).2 lwf (allReplies_suffix (pre ▸ legal))

private theorem importer_expr_loop0_flat_src
    {src : term.Terms} {todo : alloc.vec.Vec (U32 × Bool)} {i : error.Importer}
    {root : U32} {t : term.Terms} {out : error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Importer.expr_loop0 todo i root t).eval
      (Twin.Body.Kernel.error.Importer.expr_loop0 todo i root t).entry q = Result.ok (out, rest)) :
    error.Importer.expr_loop0 todo i root t = Result.ok out ∧ ImporterFlatOK src out := by
  rw [Twin.Body.Kernel.error.Importer.expr_loop0.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.Vec (U32 × Bool) × error.Importer × U32 × term.Terms)
      (start : Cursor pureSignature) (res : error.Importer) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.Importer.expr_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok res ∧ ImporterFlatOK src res)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (todo, i, root, t) q out rest run).2 hi legal
  intro _ ⟨todo, imp, root, t⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.Importer.expr_loop0.eq_def]
  obtain ⟨⟨entry, td⟩, hpop, run⟩ := bind_lift_ok run
  rw [hpop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases entry with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some p =>
    rcases p with ⟨e, ready⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
    obtain ⟨cached, hchk, run⟩ := bind_lift_ok run
    rw [hchk, bind_ok]
    obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
    have stepLegal := legal
    replace legal := allReplies_suffix (pre ▸ legal)
    refine substitute_bind (a := next)
      (P := fun nx => match nx with
        | .inl (imp', _) => ImporterFlatOK src imp'
        | .inr (imp', _, _, _) => ImporterFlatOK src imp')
      (Q := fun v => ImporterFlatOK src v) ?_ (fun hok => ?_)
    · by_cases hc : cached = true
      · rw [ite_eq_left hc]
        have fin := (MBody.evalWith_lift_ok ((evalWith_dite_pos hc).symm.trans step)).1
        refine ⟨fin, ?_⟩
        cases Result.ok_injective fin
        exact hi
      · rw [ite_eq_right hc]
        replace step := (evalWith_dite_neg hc).symm.trans step
        obtain ⟨sc, hsc, step⟩ := bind_lift_ok step
        change Result.ok imp.source.scope = Result.ok sc at hsc
        cases Result.ok_injective hsc
        rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref imp.source = Result.ok imp.source.scope from rfl,
          bind_ok]
        obtain ⟨node, mid1, hup, step⟩ := bind_body_ok step
        have hupSrc := scope_backend.Storage.unpack_src
          (hi.1 ▸ hs).packed (hi.1 ▸ hs).extra (hi.1 ▸ hs).level_args (hi.1 ▸ hs).nats (hi.1 ▸ hs).strs
          stepLegal hup
        rw [hupSrc, bind_ok]
        obtain ⟨_, pre1⟩ := body_prefix _ _ hup
        replace stepLegal := allReplies_suffix (pre1 ▸ stepLegal)
        obtain ⟨sel, mid2, select, finishStep⟩ := MBody.evalWith_bind_ok step
        obtain ⟨_, pre2⟩ := member_prefix consumed _ _ select
        have finStep := (MBody.evalWith_lift_ok finishStep).1
        refine bind_ok_and (a := sel)
          (P := fun sl => match sl with
            | Sum.inl (imp', _) => ImporterFlatOK src imp'
            | Sum.inr (imp', _, _, _) => ImporterFlatOK src imp') ?_ (fun hselOK => ?_)
        · by_cases hr : ready = true
          · rw [ite_eq_left hr]
            replace select := (evalWith_dite_pos hr).symm.trans select
            obtain ⟨nr, mid3, rebuild, write⟩ := MBody.evalWith_bind_ok select
            obtain ⟨_, pre3⟩ := member_prefix consumed _ _ rebuild
            have writeLegal := allReplies_suffix (pre3 ▸ stepLegal)
            refine bind_ok_and (a := nr)
              (P := fun n => match n with
                | .inl (imp', _, _) => ImporterFlatOK src imp'
                | .inr (imp', _) => ImporterFlatOK src imp') ?_ (fun hnrOK => ?_)
            · cases node <;> dsimp only at rebuild ⊢
              case «Sort» l =>
                obtain ⟨⟨lv, imp'⟩, _, lrun, done⟩ := bind_body_ok rebuild
                have lsrc := error.Importer.level_src (hi.1 ▸ hsl) hi.2.1.levelsWF hi.2.2 stepLegal lrun
                rw [lsrc, bind_ok]
                have hdone := (MBody.evalWith_lift_ok done).1
                refine ⟨hdone, ?_⟩
                cases Result.ok_injective hdone
                unfold error.Importer.level at lsrc
                obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
                obtain ⟨imp1, hloop, lsrc⟩ := bind_eq_ok lsrc
                obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
                cases Result.ok_injective lsrc
                have hgen : ∀ todo (x y : error.Importer),
                    error.Importer.level_loop todo x = Result.ok y →
                    ImporterFlatOK src x → ImporterFlatOK src y := by
                  partial_induct error.Importer.level_loop
                  intro _ ihL todo x y hlp hx
                  obtain ⟨⟨e0, td0⟩, _, hlp⟩ := bind_eq_ok hlp
                  cases e0 with
                  | none => cases Result.ok_injective hlp; exact hx
                  | some p0 =>
                    rcases p0 with ⟨l0, r0⟩
                    obtain ⟨c0, _, hlp⟩ := bind_eq_ok hlp
                    by_cases hc0 : c0 = true
                    · rw [ite_eq_left hc0] at hlp; exact ihL td0 x y hlp hx
                    · rw [ite_eq_right hc0] at hlp
                      obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                      obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                      by_cases hr0 : r0 = true
                      · rw [ite_eq_left hr0] at hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨⟨_, u'⟩, hlv, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨⟨_, _⟩, _, hlp⟩ := bind_eq_ok hlp
                        have hu := term.Universes.level_wf hx.2.1.levelsWF hx.2.2 hlv
                        exact ihL _ _ y hlp ⟨hx.1, ⟨hx.2.1.storeWF, hu.1, hx.2.1.hints⟩, hu.2⟩
                      · rw [ite_eq_right hr0] at hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        exact ihL _ x y hlp hx
                exact hgen _ imp imp' hloop hi
              case Const nm us =>
                obtain ⟨s1, hs1, rebuild⟩ := bind_lift_ok rebuild
                obtain ⟨s2, hs2, rebuild⟩ := bind_lift_ok rebuild
                cases Result.ok_injective (hs1.symm.trans hs2)
                obtain ⟨it, hit, rebuild⟩ := bind_lift_ok rebuild
                rw [hs1, bind_ok, bind_ok, hit, bind_ok]
                obtain ⟨⟨imp', args⟩, mid4, lrun, rebuild⟩ := bind_body_ok rebuild
                obtain ⟨lsrc, hi'⟩ := importer_expr_loop0_loop0_flat_src hsl hi stepLegal lrun
                rw [lsrc, bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                obtain ⟨_, pre4⟩ := body_prefix _ _ lrun
                obtain ⟨⟨id, t'⟩, _, crun, done⟩ := bind_body_ok rebuild
                obtain ⟨csrc, ht', hu', _⟩ := term_constant_flat_src hi'.2.1 (allReplies_suffix (pre4 ▸ stepLegal)) crun
                rw [csrc, bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                have hdone := (MBody.evalWith_lift_ok done).1
                refine ⟨hdone, ?_⟩
                obtain ⟨⟨_, _⟩, _, hdone⟩ := bind_eq_ok hdone
                cases Result.ok_injective hdone
                exact ⟨hi'.1, ht', hu'.symm ▸ hi'.2.2⟩
              all_goals
                have hdone := (MBody.evalWith_lift_ok rebuild).1
                refine ⟨hdone, ?_⟩
                repeat
                  first
                  | (cases Result.ok_injective hdone; exact hi)
                  | obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            · cases nr with
              | inl payload =>
                rcases payload with ⟨imp', td', nd⟩
                dsimp only at write hnrOK ⊢
                obtain ⟨⟨id, t'⟩, _, nrun, done⟩ := bind_body_ok write
                obtain ⟨nsrc, ht', hu', _⟩ := term_node_flat_src hnrOK.2.1 writeLegal nrun
                rw [nsrc, bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                have hdone := (MBody.evalWith_lift_ok done).1
                refine ⟨hdone, ?_⟩
                obtain ⟨⟨_, _⟩, _, hdone⟩ := bind_eq_ok hdone
                cases Result.ok_injective hdone
                exact ⟨hnrOK.1, ht', hu'.symm ▸ hnrOK.2.2⟩
              | inr payload =>
                have hdone := (MBody.evalWith_lift_ok write).1
                refine ⟨hdone, ?_⟩
                cases Result.ok_injective hdone
                exact hnrOK
          · rw [ite_eq_right hr]
            replace select := (evalWith_dite_neg hr).symm.trans select
            have hdone := (MBody.evalWith_lift_ok select).1
            refine ⟨hdone, ?_⟩
            obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            cases Result.ok_injective hdone
            exact hi
        · cases sel with
          | inl p =>
            refine ⟨finStep, ?_⟩
            cases Result.ok_injective finStep
            exact hselOK
          | inr p =>
            refine ⟨finStep, ?_⟩
            cases Result.ok_injective finStep
            exact hselOK
    · cases next with
      | inl nx =>
        rcases nx with ⟨imp', td'⟩
        exact (ih () (td', imp', root, t) mid value finish (MBody.evalWith_call_ok run)).2 hok legal
      | inr nx =>
        rcases nx with ⟨imp', r', td', t'⟩
        exact (ih () (td', imp', r', t') mid value finish (MBody.evalWith_call_ok run)).2 hok legal

private theorem importer_expr_flat_src
    {src : term.Terms} {i : error.Importer} {root : U32} {r : U32 × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Importer.expr i root).eval
      (Twin.Body.Kernel.error.Importer.expr i root).entry q = Result.ok (r, rest)) :
    error.Importer.expr i root = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.Importer.expr.eq_body] at run
  unfold error.Importer.expr
  obtain ⟨sl, hsl1, run⟩ := body_bind_lift_ok run
  rw [hsl1, bind_ok]
  dsimp only
  obtain ⟨imp', _, lrun, run⟩ := body_bind_ok run
  obtain ⟨lsrc, hi'⟩ := importer_expr_loop0_flat_src hs hsl hi legal lrun
  erw [lsrc, bind_ok]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  cases Result.ok_injective fin
  exact hi'

private theorem local_decl_import_exprs_flat_src
    {src : term.Terms} {decl : error.LocalDeclaration} {i : error.Importer}
    {r : error.LocalDeclaration × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalDeclaration.import_exprs decl i).eval
      (Twin.Body.Kernel.error.LocalDeclaration.import_exprs decl i).entry q = Result.ok (r, rest)) :
    error.LocalDeclaration.import_exprs decl i = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.LocalDeclaration.import_exprs.eq_body] at run
  unfold error.LocalDeclaration.import_exprs
  obtain ⟨⟨ty, imp1⟩, _, tyRun, run⟩ := body_bind_ok run
  obtain ⟨tySrc, hi1⟩ := importer_expr_flat_src hs hsl hi legal tyRun
  rw [tySrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, pre1⟩ := body_prefix _ _ tyRun
  have legal1 := allReplies_suffix (pre1 ▸ legal)
  obtain ⟨⟨imp2, val⟩, _, valRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre2⟩ := body_prefix _ _ valRun
  have legal2 := allReplies_suffix (pre2 ▸ legal1)
  refine substitute_bind (a := (imp2, val)) (P := fun p => ImporterFlatOK src p.1)
    (Q := fun (res : error.LocalDeclaration × error.Importer) => ImporterFlatOK src res.2) ?_ (fun hi2 => ?_)
  · cases hdv : decl.value with
    | none =>
      rw [hdv] at valRun; dsimp only at valRun ⊢
      have hval := (body_lift_ok valRun).1
      refine ⟨hval, ?_⟩
      cases Result.ok_injective hval; exact hi1
    | some v =>
      rw [hdv] at valRun; dsimp only at valRun ⊢
      obtain ⟨⟨v1, imp2'⟩, _, vRun, vDone⟩ := body_bind_ok valRun
      obtain ⟨vSrc, hi2⟩ := importer_expr_flat_src hs hsl hi1 legal1 vRun
      erw [vSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have hval := (body_lift_ok vDone).1
      refine ⟨hval, ?_⟩
      cases Result.ok_injective hval; exact hi2
  · simp only [Aeneas.Std.uncurry_apply_pair] at hi2 ⊢
    cases hdb : decl.binder with
    | none =>
      rw [hdb] at run; dsimp only at run ⊢
      have fin := (body_lift_ok run).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin; exact hi2
    | some b =>
      rw [hdb] at run; dsimp only at run ⊢
      obtain ⟨⟨b1, imp3⟩, _, bRun, bDone⟩ := body_bind_ok run
      obtain ⟨bSrc, hi3⟩ := importer_expr_flat_src hs hsl hi2 legal2 bRun
      erw [bSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have fin := (body_lift_ok bDone).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin; exact hi3

private theorem local_context_import_loop0_flat_src
    {src : term.Terms} {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    {i : error.Importer} {locals : alloc.vec.Vec error.LocalDeclaration}
    {r : error.Importer × alloc.vec.Vec error.LocalDeclaration}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalContext.import_exprs_loop0 iter i locals).eval
      (Twin.Body.Kernel.error.LocalContext.import_exprs_loop0 iter i locals).entry q = Result.ok (r, rest)) :
    error.LocalContext.import_exprs_loop0 iter i locals = Result.ok r ∧ ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : alloc.vec.into_iter.IntoIter error.LocalDeclaration × error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.LocalContext.import_exprs_loop0 p.1 p.2.1 p.2.2 = Result.ok res ∧ ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (iter, i, locals) q r rest run).2 hi legal
  intro _ ⟨it, imp, acc⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.LocalContext.import_exprs_loop0.eq_def]
  obtain ⟨⟨cur, it'⟩, hnext, run⟩ := bind_lift_ok run
  rw [hnext, bind_ok]
  cases cur with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some decl =>
    obtain ⟨⟨d', imp'⟩, mid, dRun, run⟩ := bind_body_ok run
    obtain ⟨dSrc, hi'⟩ := local_decl_import_exprs_flat_src hs hsl hi legal dRun
    obtain ⟨_, pre⟩ := body_prefix _ _ dRun
    obtain ⟨acc', hpush, run⟩ := bind_lift_ok run
    dsimp only at dSrc hpush ⊢
    change (do
      let (d', imp') ← error.LocalDeclaration.import_exprs decl imp
      let acc' ← acc.push d'
      error.LocalContext.import_exprs_loop0 it' imp' acc') = Result.ok value ∧ _
    rw [dSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hpush, bind_ok]
    exact (ih () (it', imp', acc') mid value finish (MBody.evalWith_call_ok run)).2
      hi' (allReplies_suffix (pre ▸ legal))

private theorem local_context_import_loop1_flat_src
    {src : term.Terms} {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    {i : error.Importer} {locals : alloc.vec.Vec error.LocalDeclaration}
    {r : error.Importer × alloc.vec.Vec error.LocalDeclaration}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalContext.import_exprs_loop1 iter i locals).eval
      (Twin.Body.Kernel.error.LocalContext.import_exprs_loop1 iter i locals).entry q = Result.ok (r, rest)) :
    error.LocalContext.import_exprs_loop1 iter i locals = Result.ok r ∧ ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs_loop1.eq_body] at run
  let spec (_ : Unit)
      (p : alloc.vec.into_iter.IntoIter error.LocalDeclaration × error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.LocalContext.import_exprs_loop1 p.1 p.2.1 p.2.2 = Result.ok res ∧ ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (iter, i, locals) q r rest run).2 hi legal
  intro _ ⟨it, imp, acc⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.LocalContext.import_exprs_loop1.eq_def]
  obtain ⟨⟨cur, it'⟩, hnext, run⟩ := bind_lift_ok run
  rw [hnext, bind_ok]
  cases cur with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some decl =>
    obtain ⟨⟨d', imp'⟩, mid, dRun, run⟩ := bind_body_ok run
    obtain ⟨dSrc, hi'⟩ := local_decl_import_exprs_flat_src hs hsl hi legal dRun
    obtain ⟨_, pre⟩ := body_prefix _ _ dRun
    obtain ⟨acc', hpush, run⟩ := bind_lift_ok run
    dsimp only at dSrc hpush ⊢
    change (do
      let (d', imp') ← error.LocalDeclaration.import_exprs decl imp
      let acc' ← acc.push d'
      error.LocalContext.import_exprs_loop1 it' imp' acc') = Result.ok value ∧ _
    rw [dSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hpush, bind_ok]
    exact (ih () (it', imp', acc') mid value finish (MBody.evalWith_call_ok run)).2
      hi' (allReplies_suffix (pre ▸ legal))

private theorem local_context_import_exprs_flat_src
    {src : term.Terms} {ctx : error.LocalContext} {i : error.Importer}
    {r : error.LocalContext × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalContext.import_exprs ctx i).eval
      (Twin.Body.Kernel.error.LocalContext.import_exprs ctx i).entry q = Result.ok (r, rest)) :
    error.LocalContext.import_exprs ctx i = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs.eq_body] at run
  unfold error.LocalContext.import_exprs
  obtain ⟨it1, hit1, run⟩ := body_bind_lift_ok run
  rw [hit1, bind_ok]
  obtain ⟨⟨imp1, l1⟩, _, lRun1, run⟩ := body_bind_ok run
  obtain ⟨lSrc1, hi1⟩ := local_context_import_loop0_flat_src hs hsl hi legal lRun1
  rw [lSrc1, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, pre1⟩ := body_prefix _ _ lRun1
  have legal1 := allReplies_suffix (pre1 ▸ legal)
  obtain ⟨it2, hit2, run⟩ := body_bind_lift_ok run
  rw [hit2, bind_ok]
  obtain ⟨⟨imp2, l2⟩, _, lRun2, run⟩ := body_bind_ok run
  obtain ⟨lSrc2, hi2⟩ := local_context_import_loop1_flat_src hs hsl hi1 legal1 lRun2
  erw [lSrc2, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact hi2

set_option hygiene false in
local macro "attach_import_child " lem:ident : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, subRun, run⟩ := body_bind_ok run
  obtain ⟨subSrc, hi'⟩ := $lem hs hsl hi legal subRun
  erw [subSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, pre⟩ := body_prefix _ _ subRun
  replace legal := allReplies_suffix (pre ▸ legal)
  replace hi := hi'
))

private theorem kernel_exception_import_exprs_flat_src
    {src : term.Terms} {exc : error.KernelException} {i : error.Importer}
    {r : error.KernelException × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.KernelException.import_exprs exc i).eval
      (Twin.Body.Kernel.error.KernelException.import_exprs exc i).entry q = Result.ok (r, rest)) :
    error.KernelException.import_exprs exc i = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.KernelException.import_exprs.eq_body] at run
  unfold error.KernelException.import_exprs
  cases exc <;> dsimp only at run ⊢
  case' DeclTypeMismatch decl e =>
    cases decl <;> dsimp only at run ⊢
  all_goals
    try attach_import_child local_context_import_exprs_flat_src
    repeat attach_import_child importer_expr_flat_src
    have fin := (body_lift_ok run).1
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at fin ⊢
    refine ⟨fin, ?_⟩
    first | (cases Result.ok_injective fin; exact hi) | (simp at fin)

private theorem attach_loop0_flat_src
    {src : term.Terms} {i : error.Importer}
    {provs : alloc.vec.Vec declaration.Signature} {idx : Usize}
    {r : error.Importer × alloc.vec.Vec declaration.Signature × Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Diagnostic.attach_loop0 i provs idx).eval
      (Twin.Body.Kernel.error.Diagnostic.attach_loop0 i provs idx).entry q = Result.ok (r, rest)) :
    error.Diagnostic.attach_loop0 i provs idx = Result.ok r ∧ ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.Diagnostic.attach_loop0.eq_body] at run
  let spec (_ : Unit) (p : error.Importer × alloc.vec.Vec declaration.Signature × Usize)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec declaration.Signature × Usize)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.1 → AllReplies (LegalReply pureClosures own) start →
        error.Diagnostic.attach_loop0 p.1 p.2.1 p.2.2 = Result.ok res ∧ ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (i, provs, idx) q r rest run).2 hi legal
  intro _ ⟨imp, provs, idx⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.Diagnostic.attach_loop0.eq_def]
  by_cases hlt : idx < provs.len
  · rw [ite_eq_left hlt]
    replace run := (evalWith_dite_pos hlt).symm.trans run
    obtain ⟨s0, hs0, run⟩ := bind_lift_ok run
    rw [hs0, bind_ok]
    obtain ⟨⟨ty', imp'⟩, mid, eRun, run⟩ := bind_body_ok run
    obtain ⟨eSrc, hi'⟩ := importer_expr_flat_src hs hsl hi legal eRun
    rw [eSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre⟩ := body_prefix _ _ eRun
    obtain ⟨⟨s1, back⟩, hs1, run⟩ := bind_lift_ok run
    rw [hs1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨idx', hidx, run⟩ := bind_lift_ok run
    rw [hidx, bind_ok]
    exact (ih () (imp', back { s1 with ty := ty' }, idx') mid value finish
      (MBody.evalWith_call_ok run)).2 hi' (allReplies_suffix (pre ▸ legal))
  · rw [ite_eq_right hlt]
    replace run := (evalWith_dite_neg hlt).symm.trans run
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi

private theorem attach_closure_call_mut_src
    {ev : env.Environment} {idx : Usize} {r : alloc.sync.Arc Str × env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hn : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut ev idx).eval
      (Twin.Body.Kernel.error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut ev idx).entry q =
        Result.ok (r, rest)) :
    error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut ev idx = Result.ok r ∧
      r.2 = ev := by
  rw [Twin.Body.Kernel.error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut.eq_body] at run
  unfold error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut
  obtain ⟨nm, hnm, run⟩ := body_bind_lift_ok run
  rw [hnm, bind_ok]
  change Result.ok ev.names = Result.ok nm at hnm
  cases Result.ok_injective hnm
  obtain ⟨s, _, irun, run⟩ := body_bind_ok run
  have isrc : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names idx = Result.ok s :=
    arena_index_transfer .ArcStr hn.base legal irun
  rw [isrc, bind_ok]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  cases Result.ok_injective fin
  rfl

private theorem attach_names_iterToList_src
    {it : core.iter.adapters.map.Map (core.ops.range.Range Usize) error.Diagnostic.attach.closure}
    {acc out : List (alloc.sync.Arc Str)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hn : ArenaWF it.f.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1119723768.LeapRefinement.Host.Twin.Bodies.L019_0 it acc).eval
      (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1119723768.LeapRefinement.Host.Twin.Bodies.L019_0 it acc).entry q =
        Result.ok (out, rest)) :
    alloc.vec.FromIteratorVec.iterToList
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr)
      it acc = Result.ok out := by
  rw [Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1119723768.LeapRefinement.Host.Twin.Bodies.L019_0.eq_body] at run
  let inst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr
  let spec (_ : Unit)
      (p : core.iter.adapters.map.Map (core.ops.range.Range Usize) error.Diagnostic.attach.closure × List (alloc.sync.Arc Str))
      (start : Cursor pureSignature) (res : List (alloc.sync.Arc Str)) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ArenaWF p.1.f.names → AllReplies (LegalReply pureClosures own) start →
        alloc.vec.FromIteratorVec.iterToList inst p.1 p.2 = Result.ok res)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (it, acc) q out rest run).2 hn legal
  intro _ ⟨it, acc⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hn legal
  dsimp only at run ⊢
  rw [alloc.vec.FromIteratorVec.iterToList.eq_def]
  obtain ⟨⟨mo, itNext⟩, mid1, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨ro, rng'⟩, hrng, step⟩ := bind_lift_ok step
  have hmap : inst.next it = Result.ok (mo, itNext) ∧ itNext.f = it.f ∧
      AllReplies (LegalReply pureClosures own) mid1 := by
    dsimp only [inst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator]
    unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next StdModel.mapIterator StdModel.mapNext
    dsimp only
    rw [hrng, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    cases ro with
    | none =>
      dsimp only at step ⊢
      obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok step
      refine ⟨fin, ?_, legal⟩
      cases Result.ok_injective fin
      rfl
    | some idx =>
      dsimp only at step ⊢
      obtain ⟨⟨y, f'⟩, mid2, crun, done⟩ := bind_body_ok step
      obtain ⟨csrc, hf'⟩ := attach_closure_call_mut_src hn legal crun
      rw [csrc, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ crun
      obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok done
      refine ⟨fin, ?_, allReplies_suffix (pre ▸ legal)⟩
      cases Result.ok_injective fin
      exact hf'
  rw [hmap.1, bind_ok]
  cases mo with
  | none =>
    exact (MBody.evalWith_lift_ok run).1
  | some y =>
    exact (ih () (itNext, y :: acc) mid1 value finish (MBody.evalWith_call_ok run)).2
      (hmap.2.1.symm ▸ hn) hmap.2.2

private theorem diagnostic_attach_flat_src
    {d d' : error.Diagnostic} {t : term.Terms} {ev : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope) (hl : ArenaWF t.u.levels) (hn : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Diagnostic.attach d t ev).eval
      (Twin.Body.Kernel.error.Diagnostic.attach d t ev).entry q = Result.ok (d', rest)) :
    error.Diagnostic.attach d t ev = Result.ok d' := by
  rw [Twin.Body.Kernel.error.Diagnostic.attach.eq_body] at run
  unfold error.Diagnostic.attach
  by_cases hsome : core.option.Option.is_some d.storage = true
  · rw [ite_eq_left hsome]
    exact (body_lift_ok ((body_dite_pos hsome).symm.trans run)).1
  · rw [ite_eq_right hsome]
    replace run := (body_dite_neg hsome).symm.trans run
    obtain ⟨tNew, _, newRun, run⟩ := body_bind_ok run
    have newSrc := Leap.Host.Transfer.terms_new_src legal newRun
    rw [newSrc, bind_ok]
    obtain ⟨_, pre0⟩ := body_prefix _ _ newRun
    replace legal := allReplies_suffix (pre0 ▸ legal)
    have hNewPhys := terms_new_phys_ok (names := ev.names) newSrc
    have hNewFlat : TermsFlatWF tNew ∧ Layered.Nbe.LevelMapFlatOK tNew.u := by
      refine ⟨⟨hNewPhys.1.store.terms.store, hNewPhys.1.levels.mem, ⟨?_, ?_⟩⟩, ?_⟩
      · intro fm hfm; dsimp only [alloc.sync.Arc.deref] at hfm; rw [hNewPhys.1.store.hints.headsFlat] at hfm; cases hfm
      · intro fm hfm; dsimp only [alloc.sync.Arc.deref] at hfm; rw [hNewPhys.1.store.hints.prevFlat] at hfm; cases hfm
      · intro fm hfm
        dsimp only [alloc.sync.Arc.deref] at hfm
        rw [Layered.Session.terms_new_map_flat newSrc] at hfm
        cases hfm
    obtain ⟨hm, hhm, run⟩ := body_bind_lift_ok run
    obtain ⟨hm1, hhm1, run⟩ := body_bind_lift_ok run
    obtain ⟨ke, hke, run⟩ := body_bind_lift_ok run
    have hhmEq := Result.ok_injective (hhm.symm.trans hhm1)
    subst hhmEq
    rw [hhm, bind_ok, bind_ok, hke, bind_ok]
    obtain ⟨⟨exc1, imp1⟩, _, impRun, run⟩ := body_bind_ok run
    have hi0 : ImporterFlatOK t { source := t, target := tNew, exprs := hm, levels := hm } :=
      ⟨rfl, hNewFlat.1, hNewFlat.2⟩
    obtain ⟨impSrc, hi1⟩ := kernel_exception_import_exprs_flat_src ht hl hi0 legal impRun
    rw [impSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre1⟩ := body_prefix _ _ impRun
    replace legal := allReplies_suffix (pre1 ▸ legal)
    obtain ⟨provs, hprovs, run⟩ := body_bind_lift_ok run
    rw [hprovs, bind_ok]
    obtain ⟨⟨imp2, provs1, idx1⟩, _, l0Run, run⟩ := body_bind_ok run
    obtain ⟨l0Src, _⟩ := attach_loop0_flat_src ht hl hi1 legal l0Run
    rw [l0Src, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre2⟩ := body_prefix _ _ l0Run
    replace legal := allReplies_suffix (pre2 ▸ legal)
    obtain ⟨leg, hleg, run⟩ := body_bind_lift_ok run
    rw [hleg, bind_ok]
    obtain ⟨⟨pres, leg1⟩, _, presRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre3⟩ := body_prefix _ _ presRun
    refine (substitute_bind (a := (pres, leg1)) (P := fun _ => True) (Q := fun _ => True) ?_ (fun _ => ?_)).1
    · cases hp : d.presentation with
      | Text s =>
        rw [hp] at presRun; dsimp only at presRun ⊢
        exact ⟨(body_lift_ok presRun).1, trivial⟩
      | Application app arg dom aty i1 =>
        rw [hp] at presRun; dsimp only at presRun ⊢
        obtain ⟨y, hy, presRun⟩ := body_bind_lift_ok presRun
        rw [hy, bind_ok]
        obtain ⟨leg2, _, l1Run, presRun⟩ := body_bind_ok presRun
        have l1Src := error.Diagnostic.attach_loop1_src ht.packed.base ht.extra.base
          ht.level_args.base ht.nats.base ht.strs.base legal l1Run
        rw [l1Src, bind_ok]
        exact ⟨(body_lift_ok presRun).1, trivial⟩
    · replace legal := allReplies_suffix (pre3 ▸ legal)
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨a, ha, run⟩ := body_bind_lift_ok run
      obtain ⟨len1, hlen1, run⟩ := body_bind_lift_ok run
      obtain ⟨m, hm2, run⟩ := body_bind_lift_ok run
      rw [ha, bind_ok, hlen1, bind_ok]
      change Result.ok { iter := { start := 0#usize, «end» := len1 }, f := ev } = Result.ok m at hm2
      cases Result.ok_injective hm2
      rw [show core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr
        { start := 0#usize, «end» := len1 } ev =
        Result.ok { iter := { start := 0#usize, «end» := len1 }, f := ev } from rfl, bind_ok]
      obtain ⟨v, _, colRun, run⟩ := body_bind_ok run
      have hcol : core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
            error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr)
          (core.iter.traits.collect.FromIteratorVec (alloc.sync.Arc Str))
          { iter := { start := 0#usize, «end» := len1 }, f := ev } = Result.ok v := by
        unfold core.iter.traits.iterator.Iterator.collect.default
          core.iter.traits.collect.FromIteratorVec
          alloc.vec.FromIteratorVec.from_iter
          core.iter.traits.collect.IntoIterator.Blanket
          core.iter.traits.collect.IntoIterator.Blanket.into_iter
        dsimp only
        obtain ⟨w, hw, colRun⟩ := body_bind_lift_ok colRun
        change Result.ok { iter := { start := 0#usize, «end» := len1 }, f := ev } = Result.ok w at hw
        cases Result.ok_injective hw
        obtain ⟨xs, _, ilRun, colRun⟩ := body_bind_ok colRun
        have ilSrc := attach_names_iterToList_src hn legal ilRun
        rw [bind_ok, ilSrc, bind_ok]
        exact (body_lift_ok colRun).1
      rw [hcol, bind_ok]
      exact ⟨(body_lift_ok run).1, trivial⟩

/-- Flat-base replay of `error.ErrorDiagnostic.attach`. -/
theorem error_attach_flat_src
    {err err' : error_ast.Error error.Diagnostic} {t : term.Terms} {ev : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope) (hl : ArenaWF t.u.levels) (hn : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.ErrorDiagnostic.attach err t ev).eval
      (Twin.Body.Kernel.error.ErrorDiagnostic.attach err t ev).entry q = Result.ok (err', rest)) :
    error.ErrorDiagnostic.attach err t ev = Result.ok err' := by
  rw [Twin.Body.Kernel.error.ErrorDiagnostic.attach.eq_body] at run
  unfold error.ErrorDiagnostic.attach
  obtain ⟨⟨d, back⟩, hd, run⟩ := body_bind_lift_ok run
  rw [hd, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨d', _, aRun, run⟩ := body_bind_ok run
  rw [diagnostic_attach_flat_src ht hl hn legal aRun, bind_ok]
  exact (body_lift_ok run).1

end ErrorAttach

/-! ### 4. Flat-base replay of `check.Checker.is_whnf` and `inductive.unannotated` -/

/-- Flat-base replay of `check.Checker.is_whnf` under `EvalTransferWF`. -/
theorem checker_is_whnf_flat_src
    {ck : check.Checker} {e : U32} {b : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.is_whnf ck e).eval
      (Twin.Body.Kernel.check.Checker.is_whnf ck e).entry q = Result.ok (b, rest)) :
    check.Checker.is_whnf ck e = Result.ok b := by
  rw [Twin.Body.Kernel.check.Checker.is_whnf.eq_body] at run
  unfold check.Checker.is_whnf
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  change Result.ok ck.en.t.scope = Result.ok s at hs
  cases Result.ok_injective hs
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck.en.t = Result.ok ck.en.t.scope from rfl, bind_ok]
  obtain ⟨nv, _, vRun, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.view_node_src hwf.storeWF.packed hwf.storeWF.extra legal vRun, bind_ok]
  obtain ⟨_, pre1⟩ := body_prefix _ _ vRun
  replace legal := allReplies_suffix (pre1 ▸ legal)
  obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
  rw [hs1, bind_ok]
  cases s1 with
  | inr b0 =>
    exact (body_lift_ok run).1
  | inl u =>
    obtain ⟨⟨hd, ar⟩, _, haRun, run⟩ := body_bind_ok run
    rw [term.Terms.head_arity_src hwf.storeWF.packed.base hwf.storeWF.extra.base legal haRun, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre2⟩ := body_prefix _ _ haRun
    replace legal := allReplies_suffix (pre2 ▸ legal)
    obtain ⟨s2, hs2, run⟩ := body_bind_lift_ok run
    change Result.ok ck.en.t.scope = Result.ok s2 at hs2
    cases Result.ok_injective hs2
    simp only [bind_ok]
    obtain ⟨nv1, _, v1Run, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.view_node_src hwf.storeWF.packed hwf.storeWF.extra legal v1Run, bind_ok]
    obtain ⟨_, pre3⟩ := body_prefix _ _ v1Run
    replace legal := allReplies_suffix (pre3 ▸ legal)
    cases nv1 <;> dsimp only at run ⊢
    case Const n _ =>
      obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
      rw [hm, bind_ok]
      obtain ⟨o, _, gRun, run⟩ := body_bind_ok run
      have hm' : env.Environment.impl.decls ck.en.env = Result.ok m := hm
      have hfm : ∀ fm, m.flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
        unfold env.Environment.impl.decls at hm'
        cases Result.ok_injective hm'
        exact hwf.declsFlat
      have gSrc := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm legal gRun
      rw [gSrc, bind_ok]
      exact (body_lift_ok run).1
    all_goals
      exact (body_lift_ok run).1

private abbrev UnannotatedLoopIn :=
  term.Terms × env.Environment × synthetic.Context × nbe.Store × alloc.vec.Vec U32 ×
  alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) × table.Table nbe.V ×
  table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known × Option Bool ×
  Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
  Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation × Option U32 × Bool × Option nbe.Failure ×
  inductive.Gadgets × U32 × inductive.Gadgets × U32

private theorem inductive_unannotated_loop_flat_src
    (t : term.Terms) (e : env.Environment) (c : synthetic.Context) (s : nbe.Store)
    (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V))
    (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool) (b1 : Bool) (n : nbe.Native)
    (o1 : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission)
    (b3 : Bool) (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o2 : Option U32)
    (b4 : Bool) (o3 : Option nbe.Failure) (g : inductive.Gadgets) (ty : U32)
    (gadgets : inductive.Gadgets) (e1 : U32) {out : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1
      i1 i2 i3 b2 a b3 i4 v4 o2 b4 o3 g ty gadgets e1).eval
      (Twin.Body.Kernel.inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1
        i1 i2 i3 b2 a b3 i4 v4 o2 b4 o3 g ty gadgets e1).entry q = Result.ok (out, rest)) :
    inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1
      i1 i2 i3 b2 a b3 i4 v4 o2 b4 o3 g ty gadgets e1 = Result.ok out := by
  rw [Twin.Body.Kernel.inductive.unannotated_loop.eq_body] at run
  let spec (_ : Unit) (p : UnannotatedLoopIn) (start : Cursor pureSignature) (res : U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (TermStoreWF p.1.scope → AllReplies (LegalReply pureClosures own) start →
        inductive.unannotated_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = Result.ok res)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4, v4, o2, b4, o3, g, ty, gadgets, e1)
    q out rest run).2 ht legal
  intro _ p calls ih start value finish run
  rcases p with ⟨t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4, v4, o2, b4, o3, g, ty, gadgets, e1⟩
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro ht legal
  dsimp only at run ⊢
  rw [inductive.unannotated_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
  obtain ⟨nv, _, vRun, run⟩ := bind_body_ok run
  rw [scope_backend.Storage.view_node_src ht.packed ht.extra legal vRun, bind_ok]
  obtain ⟨_, pre0⟩ := body_prefix _ _ vRun
  replace legal := allReplies_suffix (pre0 ▸ legal)
  obtain ⟨s2, mid2, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre2⟩ := member_prefix consumed _ _ step
  have stepLegal := legal
  replace legal := allReplies_suffix (pre2 ▸ legal)
  refine (substitute_bind (a := s2) (P := fun x => ∀ t3, x = Sum.inr t3 → t3.1 = t)
      (Q := fun _ => True) ?_ (fun hs2 => ?_)).1
  · cases nv with
    | App f a1 =>
      dsimp only at step ⊢
      obtain ⟨sc1, hsc1, step⟩ := bind_lift_ok step
      change Result.ok t.scope = Result.ok sc1 at hsc1; cases Result.ok_injective hsc1
      simp only [bind_ok]
      obtain ⟨nv1, _, v1Run, step⟩ := bind_body_ok step
      rw [scope_backend.Storage.view_node_src ht.packed ht.extra stepLegal v1Run, bind_ok]
      obtain ⟨_, pre3⟩ := body_prefix _ _ v1Run
      replace stepLegal := allReplies_suffix (pre3 ▸ stepLegal)
      obtain ⟨s4, _, step4, step⟩ := MBody.evalWith_bind_ok step
      refine (fun {α β : Type} {f : Result α} {g : α → Result β} {a : α} {b : β} {Q : Prop}
          (h1 : f = Result.ok a) (h2 : g a = Result.ok b ∧ Q) =>
          show (Aeneas.Std.bind f g) = Result.ok b ∧ Q by rw [h1, bind_ok]; exact h2)
        (a := s4) ?_ ?_
      · cases nv1 with
        | Const n1 _ =>
          dsimp only at step4 ⊢
          exact (MBody.evalWith_lift_ok step4).1
        | App g1 b5 =>
          dsimp only at step4 ⊢
          obtain ⟨sc2, hsc2, step4⟩ := bind_lift_ok step4
          change Result.ok t.scope = Result.ok sc2 at hsc2; cases Result.ok_injective hsc2
          obtain ⟨nv2, _, v2Run, step4⟩ := bind_body_ok step4
          rw [scope_backend.Storage.view_node_src ht.packed ht.extra stepLegal v2Run, bind_ok]
          exact (MBody.evalWith_lift_ok step4).1
        | _ =>
          dsimp only at step4 ⊢
          exact (MBody.evalWith_lift_ok step4).1
      · have fin := (MBody.evalWith_lift_ok step).1
        refine ⟨fin, fun t3 h3 => ?_⟩
        subst h3
        obtain ⟨s5, hs5, hfin⟩ := bind_eq_ok fin
        cases s5 with
        | inl _ => cases Result.ok_injective hfin
        | inr p5 =>
          cases Result.ok_injective hfin
          cases s4 with
          | inl p4 => cases Result.ok_injective hs5; rfl
          | inr _ => cases Result.ok_injective hs5
    | _ =>
      dsimp only at step ⊢
      have fin := (MBody.evalWith_lift_ok step).1
      exact ⟨fin, fun t3 h3 => by subst h3; cases Result.ok_injective fin⟩
  · cases s2 with
    | inl _ => exact ⟨(MBody.evalWith_lift_ok run).1, trivial⟩
    | inr t3 =>
      exact ⟨(ih () t3 mid2 value finish (MBody.evalWith_call_ok run)).2 ((hs2 t3 rfl).symm ▸ ht) legal, trivial⟩

/-- Flat-base replay of `inductive.unannotated` under `EvalTransferWF`. -/
theorem inductive_unannotated_flat_src
    {ck : check.Checker} {ty : U32} {r : U32 × check.Checker}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.unannotated ck ty).eval
      (Twin.Body.Kernel.inductive.unannotated ck ty).entry q = Result.ok (r, rest)) :
    inductive.unannotated ck ty = Result.ok r ∧ r.2.en = ck.en := by
  rw [Twin.Body.Kernel.inductive.unannotated.eq_body] at run
  unfold inductive.unannotated
  obtain ⟨⟨g, gadgets⟩, _, gRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ gRun
  obtain ⟨eOut, _, lRun, run⟩ := body_bind_ok run
  have hl := inductive_unannotated_loop_flat_src _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hwf.storeWF (allReplies_suffix (pre ▸ legal)) lRun
  have fin := (body_lift_ok run).1
  cases hck : ck.gadgets with
  | some g1 =>
    rw [hck] at gRun; dsimp only at gRun ⊢
    have hg := (body_lift_ok gRun).1
    erw [hg, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [hl, bind_ok]
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    rfl
  | none =>
    rw [hck] at gRun; dsimp only at gRun ⊢
    obtain ⟨g1, _, fRun, gRun⟩ := body_bind_ok gRun
    have hf := inductive.Gadgets.find_src hwf.storeWF.packed hwf.storeWF.extra hwf.termLevelsWF hwf.declsFlat hwf.nameMapFlat legal fRun
    erw [hf, bind_ok]
    have hg := (body_lift_ok gRun).1
    erw [hg, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [hl, bind_ok]
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    rfl

end Layered.Stateful.EvalPollSim
