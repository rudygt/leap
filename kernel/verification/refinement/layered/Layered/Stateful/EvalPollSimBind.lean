import Model.ProofParts
import Layered.Stateful.EvalPollSim
import Layered.Stateful.DeclareNodeP
import Layered.Stateful.CallFrames
import LeapRefinement.Transfer.Twin.TermLevels
import Layered.Check.InputPrefix

/-! Row-T transfer proofs for `term.Terms.{node, constant, abstract_range, abstract_free}`
and `check.Checker.{local, bind}` under `EvalTransferWF` (`FlatBaseOK` on mutable hint maps),
generalizing `DeclareNodeP` / `DeclareExpectedP` from `HintBasesUnpacked` to `HintBasesFlatOK`. -/

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Transfer Layered.Stateful Layered.Check
open scoped Model.ProofParts

/-- Flat-base well-formedness on the two mutable hint interners of `scope_backend.TermHints`. -/
structure HintBasesFlatOK (th : scope_backend.TermHints) : Prop where
  heads : ∀ fm, (alloc.sync.Arc.deref th.heads.base).flat = some fm →
    FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  previous : ∀ fm, (alloc.sync.Arc.deref th.previous.base).flat = some fm →
    FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- Minimal physical store WF for replaying expression-storage writes under flat hint bases. -/
structure ScopeFlatWF (s : scope_backend.Storage) : Prop where
  storeWF : TermStoreWF s
  hints : HintBasesFlatOK s.hints

/-- Minimal physical `term.Terms` WF for replaying `Terms.{node, constant, abstract_range, abstract_free}`. -/
structure TermsFlatWF (t : term.Terms) : Prop where
  storeWF : TermStoreWF t.scope
  levelsWF : ArenaWF t.u.levels
  hints : HintBasesFlatOK t.scope.hints

theorem TermsFlatWF.of_evalTransferWF {en : nbe.Engine} (h : EvalTransferWF en) :
    TermsFlatWF en.t :=
  ⟨h.storeWF, h.termLevelsWF, ⟨h.hintHeadsFlat, h.hintPrevFlat⟩⟩

theorem EvalTransferWF.withTerms {en : nbe.Engine} {t' : term.Terms}
    (h : EvalTransferWF en) (ht' : TermsFlatWF t') (hu : t'.u = en.t.u) :
    EvalTransferWF { en with t := t' } :=
  { h with
    storeWF := ht'.storeWF
    termLevelsWF := ht'.levelsWF
    termLevelMapFlat := hu ▸ h.termLevelMapFlat
    hintHeadsFlat := ht'.hints.heads
    hintPrevFlat := ht'.hints.previous }

theorem termsPrefix_of_extend {t t' : term.Terms}
    (hw : TermStoreWF t.scope) (hw' : TermStoreWF t'.scope) (hx : TermArenasExtend t.scope t'.scope)
    (hu : t'.u = t.u) : TermsPrefix t t' :=
  ⟨Layered.Check.arenaVals_prefix_of_extends hw.packed hw'.packed hx.packed,
   Layered.Check.arenaVals_prefix_of_extends hw.extra hw'.extra hx.extra,
   Layered.Check.arenaVals_prefix_of_extends hw.level_args hw'.level_args hx.level_args,
   Layered.Check.arenaVals_prefix_of_extends hw.wide_masks hw'.wide_masks hx.wide_masks,
   Layered.Check.arenaVals_prefix_of_extends hw.nats hw'.nats hx.nats,
   Layered.Check.arenaVals_prefix_of_extends hw.strs hw'.strs hx.strs,
   by rw [hu]⟩

/-! ### Hint-base `.flat` preservation across storage writes -/

private theorem termHints_insert_flat_eq {th th' : scope_backend.TermHints} {tag id : U32}
    (h : scope_backend.TermHints.insert th tag id = Result.ok th') :
    th'.heads.base.flat = th.heads.base.flat ∧
      th'.previous.base.flat = th.previous.base.flat := by
  unfold scope_backend.TermHints.insert at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨verified_interner.Interner.insert_flat hi1, rfl⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨verified_interner.Interner.insert_flat hi2, verified_interner.Interner.insert_flat hi1⟩

private theorem HintBasesFlatOK.of_eq {th th' : scope_backend.TermHints}
    (h1 : th'.heads.base.flat = th.heads.base.flat)
    (h2 : th'.previous.base.flat = th.previous.base.flat)
    (hb : HintBasesFlatOK th) : HintBasesFlatOK th' :=
  ⟨fun fm hf => hb.heads fm (h1 ▸ hf), fun fm hf => hb.previous fm (h2 ▸ hf)⟩

private theorem bind_ok_and {A B : Type} {P : Prop} {m : Result A} {k : A → Result B}
    {a : A} {b : B} (hm : m = Result.ok a) (hk : k a = Result.ok b ∧ P) :
    Aeneas.Std.bind m k = Result.ok b ∧ P :=
  ⟨by rw [hm, bind_ok]; exact hk.1, hk.2⟩

private theorem bind_nested_inv {A B C : Type} {P : A → Prop} {Q : Prop}
    {step : Result A} {a : A} {first : A → Result B} {second : B → Result C} {out : C}
    (h1 : step = Result.ok a ∧ P a) (h2 : P a → Aeneas.Std.bind (first a) second = Result.ok out ∧ Q) :
    Aeneas.Std.bind (Aeneas.Std.bind step first) second = Result.ok out ∧ Q := by
  rw [h1.1, bind_ok]; exact h2 h1.2

private theorem sourceBindInv {A B : Type} {P : A → Prop} {step : Result A} {next : A → Result B}
    {a : A} {b : B} {Q : Prop}
    (hStep : step = Result.ok a ∧ P a) (hNext : P a → next a = Result.ok b ∧ Q) :
    Aeneas.Std.bind step next = Result.ok b ∧ Q := by
  rw [hStep.1, bind_ok]; exact hNext hStep.2

/-! ### `Storage.node`, `Terms.node`, and `Terms.constant` under `HintBasesFlatOK` -/

set_option hygiene false in
local macro "nodeInsertFlat " bases:term : tactic => `(tactic| (
  dsimp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨_, _, insert, run⟩ := body_bind_ok run
  have source := scope_backend.TermHints.insert_src ($bases).heads ($bases).previous legal insert
  rw [source, bind_ok]
  have finish := (body_lift_ok run).1
  have hfl := termHints_insert_flat_eq source
  exact ⟨finish, by cases Result.ok_injective finish; exact ($bases).of_eq hfl.1 hfl.2⟩
))

set_option hygiene false in
local macro "prepareNodeLookupFlat" : tactic => `(tactic| (
  obtain ⟨_, len, run⟩ := body_bind_lift_ok run
  rw [len, bind_ok]
  obtain ⟨valid, children, run⟩ := body_bind_lift_ok run
  rw [children, bind_ok]
  by_cases childrenBefore : valid = true
  on_goal 2 =>
    rw [ite_eq_right childrenBefore]
    have finish := (body_lift_ok ((body_dite_neg childrenBefore).symm.trans run)).1
    exact ⟨finish, by cases Result.ok_injective finish; exact bases⟩
  rw [ite_eq_left childrenBefore]
  replace run := (body_dite_pos childrenBefore).symm.trans run
  obtain ⟨_, hashRun, run⟩ := body_bind_lift_ok run
  rw [hashRun, bind_ok]
  obtain ⟨lookup, _, search, run⟩ := body_bind_ok run
  refine sourceBindInv (a := lookup) (P := fun l => ∀ p, l = .inr p → p.2 = s) ?_ ?_
  on_goal 1 =>
    obtain ⟨_, includeRun, search⟩ := body_bind_lift_ok search
    refine bind_ok_and includeRun ?_
    obtain ⟨hit, _, find, search⟩ := body_bind_ok search
    refine bind_ok_and (scope_backend.Storage.find_hinted_src wf.packed wf.extra wf.level_args wf.nats wf.strs legal find) ?_
    have hfin := (body_lift_ok search).1
    refine ⟨hfin, fun p hp => ?_⟩
    cases hit <;> (cases Result.ok_injective hfin; cases hp; try rfl)
  intro hlookup
  obtain ⟨_, preLookup⟩ := body_prefix _ _ search
  replace legal := allReplies_suffix (preLookup ▸ legal)
  cases lookup
  swap
  · rename_i p
    have hp := hlookup p rfl
    have finish := (body_lift_ok run).1
    exact ⟨finish, by cases Result.ok_injective finish; rw [hp]; exact bases⟩
))

private noncomputable def storageNodePhase (node : expr_ast.Node) (leaf : Bool)
    (result : Option (Option U32) × scope_backend.Storage) :
    Body pureSignature (Sum (scope_backend.Storage × U32) (Option U32 × scope_backend.Storage)) :=
    Option.casesOn result.1
      ((Twin.Body.Kernel.scope_backend.Storage.push_node_slow result.2 node leaf).bind fun result =>
        Body.lift (let (found, out) := result
          match found with
          | some index => .ok (.inl (out, index))
          | none => .ok (.inr (none, out))))
      (fun resultValue => Body.lift (match resultValue with
        | some index => .ok (.inl (result.2, index))
        | none => .ok (.inr (none, result.2))))

private noncomputable def storageNodeWithHints (s : scope_backend.Storage) (node : expr_ast.Node) (leaf : Bool) :
    Body pureSignature (Option U32 × scope_backend.Storage) :=
  (Body.lift (verified_arena.Arena.len s.packed)).bind fun len =>
    (Body.lift (verified_node_eq.children_before node len)).bind fun valid =>
      if _ : valid = true then
        (Body.lift (verified_node_eq.fingerprint node)).bind fun hash =>
          ((Body.lift (if s.base_len = 0#usize then .ok true
            else verified_node_eq.children_before node s.base_len)).bind fun includeBase =>
              (Twin.Body.Kernel.scope_backend.Storage.find_hinted s hash includeBase node leaf).bind fun hit =>
                Body.lift (match hit with
                  | none => .ok (Sum.inl ())
                  | some _ => .ok (Sum.inr (hit, s)))).bind fun lookup =>
            Sum.casesOn lookup (fun _ => (Twin.Body.Kernel.scope_backend.Storage.try_push_inline s node leaf).bind fun result =>
              (storageNodePhase node leaf result).bind fun phase =>
              Sum.casesOn phase
                (fun pair => (Body.lift (lift (UScalar.cast .U32 hash))).bind fun key =>
                  (Twin.Body.Kernel.scope_backend.TermHints.insert pair.1.hints key pair.2).bind fun hints =>
                    Body.lift (.ok (some pair.2, { pair.1 with hints })))
                (fun out => Body.lift (.ok out)))
              (fun out => Body.lift (.ok out))
      else Body.lift (.ok (none, s))

private noncomputable def storageNodeSourceWithHints (s : scope_backend.Storage) (node : expr_ast.Node) (leaf : Bool) :
    Result (Option U32 × scope_backend.Storage) := do
  let len ← verified_arena.Arena.len s.packed
  let valid ← verified_node_eq.children_before node len
  if valid then
    let hash ← verified_node_eq.fingerprint node
    let lookup : Sum Unit (Option U32 × scope_backend.Storage) ← do
      let includeBase ← if s.base_len = 0#usize then .ok true
        else verified_node_eq.children_before node s.base_len
      let hit ← s.find_hinted hash includeBase node leaf
      match hit with
      | none => .ok (Sum.inl ())
      | some _ => .ok (Sum.inr (hit, s))
    match lookup with
    | .inl _ =>
      let (inlineResult, sc) ← s.try_push_inline node leaf
      let phase : Sum (scope_backend.Storage × U32) (Option U32 × scope_backend.Storage) ← match inlineResult with
        | none => do
          let (found, out) ← sc.push_node_slow node leaf
          match found with
          | some index => .ok (Sum.inl (out, index))
          | none => .ok (Sum.inr (none, out))
        | some found =>
          match found with
          | some index => .ok (Sum.inl (sc, index))
          | none => .ok (Sum.inr (none, sc))
      match phase with
      | .inl entry =>
        let sc := entry.1
        let index := entry.2
        let key ← lift (UScalar.cast .U32 hash)
        let hints ← sc.hints.insert key index
        .ok (some index, { sc with hints })
      | .inr out => .ok out
    | .inr out => .ok out
  else .ok (none, s)

private theorem storageNodeWithHints_flat_src
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s) (bases : HintBasesFlatOK s.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (storageNodeWithHints s node leaf).eval (storageNodeWithHints s node leaf).entry q = Result.ok (out, rest)) :
    storageNodeSourceWithHints s node leaf = Result.ok out ∧ HintBasesFlatOK out.2.hints := by
  unfold storageNodeWithHints at run
  unfold storageNodeSourceWithHints
  prepareNodeLookupFlat
  unfold storageNodePhase at run
  dsimp only at run ⊢
  obtain ⟨⟨inlineResult, sc⟩, midInline, pushInline, run⟩ := body_bind_ok run
  have inlineSource := scope_backend.Storage.try_push_inline_src
    wf.packed wf.wide_masks wf.free_bounds legal pushInline
  rw [inlineSource, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, preInline⟩ := body_prefix _ _ pushInline
  replace legal := allReplies_suffix (preInline ▸ legal)
  obtain ⟨phase, midPhase, push, run⟩ := body_bind_ok run
  cases inlineResult with
  | none =>
    have same : sc = s := Layered.Terms.try_push_inline_spec wf inlineSource
    subst sc
    dsimp only at push ⊢
    obtain ⟨⟨result, sc⟩, midSlow, pushSlow, push⟩ := body_bind_ok push
    have slowSource := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal pushSlow
    simp only [Aeneas.Std.bind_assoc]
    rw [slowSource, bind_ok]
    obtain ⟨_, prePhase⟩ := body_prefix _ _ pushSlow
    replace legal := allReplies_suffix (prePhase ▸ legal)
    have slowHints : HintBasesFlatOK sc.hints := (Layered.Terms.push_node_slow_hints slowSource).1.symm ▸ bases
    cases result
    all_goals
      simp only [Aeneas.Std.uncurry_apply_pair] at push ⊢
      obtain ⟨resultEq, rfl⟩ := body_lift_ok push
      have phaseEq := (Result.ok_injective resultEq).symm
      subst phase
      simp only [bind_ok]
    · have finish := (body_lift_ok run).1
      exact ⟨finish, by cases Result.ok_injective finish; exact slowHints⟩
    · nodeInsertFlat slowHints
  | some res =>
    dsimp only at push ⊢
    have inlineHints : HintBasesFlatOK sc.hints := (Layered.Terms.try_push_inline_hints inlineSource).1.symm ▸ bases
    cases res
    all_goals
      obtain ⟨resultEq, rfl⟩ := body_lift_ok push
      have phaseEq := (Result.ok_injective resultEq).symm
      subst phase
      simp only [bind_ok]
    · have finish := (body_lift_ok run).1
      exact ⟨finish, by cases Result.ok_injective finish; exact inlineHints⟩
    · nodeInsertFlat inlineHints

private theorem storageNodeWithHints_body (s : scope_backend.Storage) (node : expr_ast.Node) (leaf : Bool) :
    Twin.Body.Kernel.scope_backend.Storage.node s node leaf true =
      (match node with
        | .Free var => Twin.Body.Kernel.scope_backend.Storage.free_variable s var
        | _ => storageNodeWithHints s node leaf) := by
  rw [Twin.Body.Kernel.scope_backend.Storage.node.eq_body]
  cases node <;> rfl

private theorem storageNodeWithHints_source (s : scope_backend.Storage) (node : expr_ast.Node) (leaf : Bool) :
    s.node node leaf true =
      (match node with
        | .Free var => s.free_variable var
        | _ => storageNodeSourceWithHints s node leaf) := by
  rw [scope_backend.Storage.node.eq_def]
  cases node <;> rfl

-- Replay the shared write path for every constructor except `Free`.
private theorem storage_node_flat_src_aux
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s) (bases : HintBasesFlatOK s.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).entry q = Result.ok (out, rest)) :
    s.node node leaf true = Result.ok out ∧ HintBasesFlatOK out.2.hints := by
  rw [storageNodeWithHints_body] at run
  rw [storageNodeWithHints_source]
  cases node
  case Free _ =>
    have hf := scope_backend.Storage.free_variable_src wf.packed legal run
    exact ⟨hf, (Layered.Terms.free_variable_hints hf).1.symm ▸ bases⟩
  all_goals exact storageNodeWithHints_flat_src wf bases legal run

private theorem storage_node_flat_src
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (pre : ScopeFlatWF s) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).entry q = Result.ok (out, rest)) :
    s.node node leaf true = Result.ok out ∧ ScopeFlatWF out.2 ∧ TermArenasExtend s out.2 := by
  obtain ⟨source, hhints⟩ := storage_node_flat_src_aux pre.storeWF pre.hints legal run
  have hspec := Layered.Terms.storage_node_spec pre.storeWF source
  obtain ⟨idx, s'⟩ := out
  cases idx with
  | none =>
    have heq : s' = s := hspec
    subst heq
    exact ⟨source, pre, TermArenasExtend.refl _⟩
  | some i =>
    exact ⟨source, ⟨hspec.1, hhints⟩, hspec.2.1⟩

private theorem storage_construct_flat_src {s : scope_backend.Storage} {node : expr_ast.Node}
    {source : verified_arena.Arena level_ast.Univ}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (pre : ScopeFlatWF s) (levels : ArenaWF source)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.construct s node source).eval
      (Twin.Body.Kernel.scope_backend.Storage.construct s node source).entry q = Result.ok (out, rest)) :
    s.construct node source = Result.ok out ∧ ScopeFlatWF out.2 ∧ TermArenasExtend s out.2 := by
  rw [Twin.Body.Kernel.scope_backend.Storage.construct.eq_body] at run
  rw [scope_backend.Storage.construct.eq_def]
  obtain ⟨_, length, run⟩ := body_bind_lift_ok run
  obtain ⟨valid, bounds, run⟩ := body_bind_lift_ok run
  rw [length, bind_ok, bounds, bind_ok]
  by_cases inRange : valid = true
  · rw [ite_eq_left inRange]
    replace run := (body_dite_pos inRange).symm.trans run
    obtain ⟨_, _, params, run⟩ := body_bind_ok run
    rw [verified_leaf_scope.parameters_src levels legal params, bind_ok]
    obtain ⟨_, preParams⟩ := body_prefix _ _ params
    exact storage_node_flat_src pre (allReplies_suffix (preParams ▸ legal)) run
  · rw [ite_eq_right inRange]
    have finish := (body_lift_ok ((body_dite_neg inRange).symm.trans run)).1
    exact ⟨finish, by cases Result.ok_injective finish; exact pre,
      by cases Result.ok_injective finish; exact TermArenasExtend.refl _⟩

/-- Replay `term.Terms.node` under `TermsFlatWF`, preserving `TermsFlatWF`, `u`, and `TermsPrefix`. -/
theorem term_node_flat_src {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    t.node node = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.node.eq_body] at run
  rw [term.Terms.node.eq_def]
  obtain ⟨⟨opt, sc⟩, _, construct, run⟩ := body_bind_ok run
  obtain ⟨hcon, hsc, hext⟩ := storage_construct_flat_src ⟨pre.storeWF, pre.hints⟩ pre.levelsWF legal construct
  rw [hcon, bind_ok]
  have finish := (body_lift_ok run).1
  obtain ⟨i, hi, hret⟩ := bind_eq_ok finish
  cases Result.ok_injective hret
  exact ⟨finish, ⟨hsc.storeWF, pre.levelsWF, hsc.hints⟩, rfl,
    termsPrefix_of_extend pre.storeWF hsc.storeWF hext rfl⟩

/-- Replay `term.Terms.constant` under `TermsFlatWF`, preserving `TermsFlatWF`, `u`, and `TermsPrefix`. -/
theorem term_constant_flat_src {t : term.Terms} {nm : U32} {us : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.constant t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant t nm us).entry q = Result.ok (out, rest)) :
    t.constant nm us = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.constant.eq_body] at run
  rw [term.Terms.constant.eq_def]
  obtain ⟨_, args, run⟩ := body_bind_lift_ok run
  rw [args, bind_ok]
  exact term_node_flat_src pre legal run

/-- Replay both verdicts of a named constant lookup, including mapped name, declaration and hint reads. -/
theorem _root_.Leap.Host.Transfer.check.Checker.named_const_flat_src
    {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ck.en.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref ck.en.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref ck.en.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermStoreWF ck.en.t.scope) (levels : ArenaWF ck.en.t.u.levels)
    (heads : ∀ fm, (alloc.sync.Arc.deref ck.en.t.scope.hints.heads.base).flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (previous : ∀ fm, (alloc.sync.Arc.deref ck.en.t.scope.hints.previous.base).flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.named_const ck nm us).eval
      (Twin.Body.Kernel.check.Checker.named_const ck nm us).entry q = Result.ok (out, rest)) :
    ck.named_const nm us = Result.ok out ∧ TermsFlatWF out.2.en.t ∧ out.2.en.t.u = ck.en.t.u ∧
      EngineStepFrame ck.en out.2.en ∧ out.2.en.s = ck.en.s := by
  let pre : TermsFlatWF ck.en.t := ⟨terms, levels, ⟨heads, previous⟩⟩
  rw [Twin.Body.Kernel.check.Checker.named_const.eq_body] at run
  rw [check.Checker.named_const.eq_def]
  obtain ⟨resolved, _, resolve, run⟩ := body_bind_ok run
  rw [synthetic.require_src (fun m get fm flat => by
    have eq : m = ck.en.env.name_map := (Result.ok_injective get).symm
    subst m
    exact nameMap fm flat) names legal resolve, bind_ok]
  cases resolved with
  | Err err =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, pre, rfl, ⟨rfl, rfl, TermsPrefix.refl _⟩, rfl⟩
  | Ok resolved =>
    dsimp only
    obtain ⟨_, preResolve⟩ := body_prefix _ _ resolve
    have legalResolve := allReplies_suffix (preResolve ▸ legal)
    obtain ⟨decl, _, lookup, run⟩ := body_bind_ok run
    rw [env.Environment.get_src decls names legalResolve lookup, bind_ok]
    cases decl with
    | Err err =>
      cases Result.ok_injective (body_lift_ok run).1
      exact ⟨rfl, pre, rfl, ⟨rfl, rfl, TermsPrefix.refl _⟩, rfl⟩
    | Ok decl =>
      dsimp only
      obtain ⟨_, preDecl⟩ := body_prefix _ _ lookup
      obtain ⟨⟨_, _⟩, _, constant, run⟩ := body_bind_ok run
      obtain ⟨source, post, universes, hPrefix⟩ :=
        term_constant_flat_src pre (allReplies_suffix (preDecl ▸ legalResolve)) constant
      rw [source, bind_ok]
      cases Result.ok_injective (body_lift_ok run).1
      exact ⟨rfl, post, universes, ⟨rfl, rfl, hPrefix⟩, rfl⟩

/-! ### `Storage.Insts.Leap_kernelScope_storeStore.intern` under `ScopeFlatWF` -/

set_option hygiene false in
local macro "record_bound_hint_flat " bases:term : tactic => `(tactic| (
  obtain ⟨_, _, record, run⟩ := bind_body_ok run
  have source := scope_backend.TermHints.insert_src ($bases).heads ($bases).previous legal record
  have hfl := termHints_insert_flat_eq source
  have finish := (MBody.evalWith_lift_ok run).1
  exact ⟨Layered.Check.bind_ok_of source finish,
    by cases Result.ok_injective finish; exact ($bases).of_eq hfl.1 hfl.2⟩
))

private theorem intern_bound_loop0_loop0_same (s : scope_backend.Storage) (i : U32)
    (hash : U64) (tag : U32) (ph : alloc.sync.Arc hint_index.HintIndex) (i1 : U32)
    (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi =
      Result.ok out → ∀ id s', out = .inr (id, s') → s' = s := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out h id s' heq
  wind_using h []
  all_goals first
    | exact ih _ _ h id s' heq
    | (subst heq
       first
       | (solve | cases Result.ok_injective h)
       | (cases Result.ok_injective h; rfl))

private theorem intern_binary_loop0_loop0_same (s : scope_backend.Storage)
    (kind : scope_backend.PackedKind) (binder : Bool) (tw : U64) (a b : U32) (len : Usize)
    (hash : U64) (tag : U32) (ib : Bool) (ph : alloc.sync.Arc hint_index.HintIndex)
    (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib ph nd hi =
      Result.ok out → ∀ id s', out = .inr (id, s') → s' = s := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out h id s' heq
  wind_using h []
  all_goals first
    | exact ih _ _ h id s' heq
    | (subst heq
       first
       | (solve | cases Result.ok_injective h)
       | (cases Result.ok_injective h; rfl))

-- Replay covers candidate scans and all three bound-node write paths.
private theorem intern_bound_loop_flat_src {s : scope_backend.Storage} {next : Option U32}
    {i tag : U32} {hash : U64} {out : Option U32 × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (bases : HintBasesFlatOK s.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0 next s i hash tag).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0 next s i hash tag).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok out ∧
      HintBasesFlatOK out.2.hints := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0.eq_body] at run
  let spec (_ : Unit) (p : Option U32 × scope_backend.Storage × U32 × U64 × U32)
      (q : Cursor pureSignature) (out : Option U32 × scope_backend.Storage) (finish : Cursor pureSignature) :=
    let (next, s, i, hash, tag) := p
    (∃ used, q = used ++ finish) ∧
      (TermStoreWF s → HintBasesFlatOK s.hints →
        AllReplies (LegalReply pureClosures o) q →
        scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok out ∧
          HintBasesFlatOK out.2.hints)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (next, s, i, hash, tag) q out rest run).2 wf bases legal
  intro _ ⟨next, s, i, hash, tag⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf bases legal
  rw [scope_backend.Storage.intern_bound_loop0.eq_def]
  cases next with
  | some id =>
    dsimp only at run ⊢
    obtain ⟨j, cast, run⟩ := bind_lift_ok run
    rw [cast, bind_ok]
    obtain ⟨cell, _, read, run⟩ := bind_body_ok run
    have readSource : verified_arena.Arena.try_get
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed j = Result.ok cell :=
      arena_try_get_transfer .PackedNode wf.packed.base legal read
    rw [readSource, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨matchResult, source, run⟩ := bind_lift_ok run
    rw [source, bind_ok]
    cases matchResult with
    | inr p =>
      have hp : p.2 = s := by
        cases cell with
        | none => cases Result.ok_injective source
        | some pn =>
          obtain ⟨b, _, source⟩ := bind_eq_ok source
          obtain ⟨s2, hs2, source⟩ := bind_eq_ok source
          split at hs2
          · split at hs2
            · cases Result.ok_injective hs2
              cases Result.ok_injective source; rfl
            · cases Result.ok_injective hs2
              cases Result.ok_injective source
          · cases Result.ok_injective hs2
            cases Result.ok_injective source
      have finish := (MBody.evalWith_lift_ok run).1
      exact ⟨finish, by cases Result.ok_injective finish; rw [hp]; exact bases⟩
    | inl _ =>
      obtain ⟨_, _, previous, run⟩ := bind_body_ok run
      rw [verified_interner.Interner.get_U32_src legal previous, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ previous
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨next, copied, run⟩ := bind_lift_ok run
      rw [copied, bind_ok]
      exact (ih () (next, s, i, hash, tag) _ _ _ (MBody.evalWith_call_ok run)).2 wf bases legal
  | none =>
    dsimp only at run ⊢
    obtain ⟨hints, loaded, run⟩ := bind_lift_ok run
    rw [loaded, bind_ok]
    obtain ⟨route, mid, inspect, run⟩ := MBody.evalWith_bind_ok run
    refine sourceBindInv (a := route) (P := fun r => ∀ p, r = .inr p → p.2 = s) ?_ ?_
    · cases hints with
      | none =>
        have h1 := (MBody.evalWith_lift_ok inspect).1
        exact ⟨h1, fun _ hr => by cases Result.ok_injective h1; cases hr⟩
      | some packedHints =>
        dsimp only at inspect ⊢
        obtain ⟨_, deref, inspect⟩ := bind_lift_ok inspect
        rw [deref, bind_ok]
        obtain ⟨_, candidates, inspect⟩ := bind_lift_ok inspect
        rw [candidates, bind_ok]
        obtain ⟨hit, _, scan, inspect⟩ := bind_body_ok inspect
        have hscan := scope_backend.Storage.intern_bound_loop0_loop0_src wf.packed.base legal scan
        rw [hscan, bind_ok]
        cases hit with
        | inl _ =>
          have h1 := (MBody.evalWith_lift_ok inspect).1
          exact ⟨h1, fun _ hr => by cases Result.ok_injective h1; cases hr⟩
        | inr p =>
          have h1 := (MBody.evalWith_lift_ok inspect).1
          exact ⟨h1, fun q hr => by
            cases Result.ok_injective h1
            cases hr
            exact intern_bound_loop0_loop0_same s i hash tag packedHints i _ _ _ hscan p.1 p.2 rfl⟩
    · intro hroute
      obtain ⟨_, pre⟩ := member_prefix
        (fun i x q w mid call => (ih i x q w mid call).1) _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases route with
      | inr out' =>
        have hout' := hroute out' rfl
        have finish := (MBody.evalWith_lift_ok run).1
        exact ⟨finish, by cases Result.ok_injective finish; rw [hout']; exact bases⟩
      | inl _ =>
        by_cases small : i < 31#u32
        · rw [ite_eq_left small]
          replace run := (evalWith_dite_pos small).symm.trans run
          obtain ⟨_, r1, run⟩ := bind_lift_ok run; rw [r1, bind_ok]
          obtain ⟨idx, slot, run⟩ := bind_lift_ok run; rw [slot, bind_ok]
          cases idx with
          | none =>
            have finish := (MBody.evalWith_lift_ok run).1
            exact ⟨finish, by cases Result.ok_injective finish; exact bases⟩
          | some index =>
            dsimp only at run ⊢
            iterate 4
              obtain ⟨_, rx, run⟩ := bind_lift_ok run; rw [rx, bind_ok]
            record_bound_hint_flat bases
        · rw [ite_eq_right small]
          replace run := (evalWith_dite_neg small).symm.trans run
          by_cases wide : i < 64#u32
          · rw [ite_eq_left wide]
            replace run := (evalWith_dite_pos wide).symm.trans run
            obtain ⟨_, r1, run⟩ := bind_lift_ok run; rw [r1, bind_ok]
            obtain ⟨idx, slot, run⟩ := bind_lift_ok run; rw [slot, bind_ok]
            cases idx with
            | none =>
              have finish := (MBody.evalWith_lift_ok run).1
              exact ⟨finish, by cases Result.ok_injective finish; exact bases⟩
            | some index =>
              dsimp only at run ⊢
              iterate 2
                obtain ⟨_, rx, run⟩ := bind_lift_ok run; rw [rx, bind_ok]
              obtain ⟨wid, cast, run⟩ := bind_lift_ok run; rw [cast, bind_ok]
              cases wid with
              | none =>
                have finish := (MBody.evalWith_lift_ok run).1
                exact ⟨finish, by cases Result.ok_injective finish; exact bases⟩
              | some w =>
                dsimp only at run ⊢
                obtain ⟨_, rx, run⟩ := bind_lift_ok run
                refine bind_ok_and rx ?_
                obtain ⟨limit, compute, run⟩ := bind_lift_ok run
                refine bind_ok_and compute ?_
                by_cases full : w ≥ limit
                · rw [ite_eq_left full]
                  have finish := (MBody.evalWith_lift_ok ((evalWith_dite_pos full).symm.trans run)).1
                  exact ⟨finish, by cases Result.ok_injective finish; exact bases⟩
                · rw [ite_eq_right full]
                  replace run := (evalWith_dite_neg full).symm.trans run
                  iterate 7
                    obtain ⟨_, rx, run⟩ := bind_lift_ok run
                    refine bind_ok_and rx ?_
                  record_bound_hint_flat bases
          · rw [ite_eq_right wide]
            replace run := (evalWith_dite_neg wide).symm.trans run
            obtain ⟨_, rx, run⟩ := bind_lift_ok run
            refine bind_ok_and rx ?_
            obtain ⟨limit, compute, run⟩ := bind_lift_ok run
            refine bind_ok_and compute ?_
            by_cases inline : i < limit
            · rw [ite_eq_left inline]
              replace run := (evalWith_dite_pos inline).symm.trans run
              obtain ⟨_, r1, run⟩ := bind_lift_ok run; rw [r1, bind_ok]
              obtain ⟨idx, slot, run⟩ := bind_lift_ok run; rw [slot, bind_ok]
              cases idx with
              | none =>
                have finish := (MBody.evalWith_lift_ok run).1
                exact ⟨finish, by cases Result.ok_injective finish; exact bases⟩
              | some index =>
                dsimp only at run ⊢
                iterate 3
                  obtain ⟨_, rx, run⟩ := bind_lift_ok run; rw [rx, bind_ok]
                record_bound_hint_flat bases
            · rw [ite_eq_right inline]
              replace run := (evalWith_dite_neg inline).symm.trans run
              obtain ⟨⟨idx, storage⟩, _, slow, run⟩ := bind_body_ok run
              have source := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal slow
              rw [source, bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              obtain ⟨_, pre⟩ := body_prefix _ _ slow
              replace legal := allReplies_suffix (pre ▸ legal)
              have slowHints : HintBasesFlatOK storage.hints := (Layered.Terms.push_node_slow_hints source).1.symm ▸ bases
              cases idx with
              | none =>
                have finish := (MBody.evalWith_lift_ok run).1
                exact ⟨finish, by cases Result.ok_injective finish; exact slowHints⟩
              | some index =>
                dsimp only at run ⊢
                record_bound_hint_flat slowHints

private theorem intern_bound_flat_src {s : scope_backend.Storage} {i : U32}
    {out : Option U32 × scope_backend.Storage} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (bases : HintBasesFlatOK s.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_bound s i).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_bound s i).entry q = Result.ok (out, rest)) :
    s.intern_bound i = Result.ok out ∧ HintBasesFlatOK out.2.hints := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_bound.eq_body] at run
  rw [scope_backend.Storage.intern_bound.eq_def]
  iterate 3
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨_, _, heads, run⟩ := body_bind_ok run
  rw [verified_interner.Interner.get_U32_src legal heads, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ heads
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
  rw [copied, bind_ok]
  exact intern_bound_loop_flat_src wf bases legal run

private abbrev BinaryScanArgs :=
  scope_backend.Storage × scope_backend.PackedKind × Bool × U64 × U32 × U32 × Usize × U64 × U32 × Bool × Option U32

private abbrev BinaryScanOut := Sum (Option U32 × scope_backend.Storage) (U32 × scope_backend.Storage)

private abbrev BinaryPush := Sum (scope_backend.Storage × U32) (Option U32 × scope_backend.Storage)

private noncomputable def binaryPush (kind : scope_backend.PackedKind) (a b : U32)
    (inlineResult : Option (Option U32)) (store : scope_backend.Storage) : Result BinaryPush := do
  match inlineResult with
  | none =>
    let node : expr_ast.Node ← match kind with
      | .App => Result.ok (.App a b)
      | .Lam => Result.ok (.Lam a b)
      | _ => Result.ok (.Pi a b)
    let (found, store') ← store.push_node_slow node false
    match found with
    | some index => Result.ok (.inl (store', index))
    | none => Result.ok (.inr (none, store'))
  | some found =>
    match found with
    | some index => Result.ok (.inl (store, index))
    | none => Result.ok (.inr (none, store))

private def binaryOutHints : BinaryScanOut → scope_backend.TermHints
  | .inl (_, s) => s.hints
  | .inr (_, s) => s.hints

-- Replay covers packed candidate scan and inline/slow binary writes.
private theorem intern_binary_loop_flat_src {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {word hash : U64} {a b tag : U32} {len : Usize} {inc : Bool} {next : Option U32}
    {out : BinaryScanOut} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (bases : HintBasesFlatOK s.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0 s kind binder word a b len hash tag inc next).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0 s kind binder word a b len hash tag inc next).entry q =
        Result.ok (out, rest)) :
    s.intern_binary_loop0 kind binder word a b len hash tag inc next = Result.ok out ∧
      HintBasesFlatOK (binaryOutHints out) := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0.eq_body] at run
  let spec (_ : Unit) (p : BinaryScanArgs) (q : Cursor pureSignature) (out : BinaryScanOut) (finish : Cursor pureSignature) :=
    let (s, kind, binder, word, a, b, len, hash, tag, inc, next) := p
    (∃ used, q = used ++ finish) ∧
      (TermStoreWF s → HintBasesFlatOK s.hints →
        AllReplies (LegalReply pureClosures o) q →
        s.intern_binary_loop0 kind binder word a b len hash tag inc next = Result.ok out ∧
          HintBasesFlatOK (binaryOutHints out))
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, kind, binder, word, a, b, len, hash, tag, inc, next)
    q out rest run).2 wf bases legal
  intro _ ⟨s, kind, binder, word, a, b, len, hash, tag, inc, next⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf bases legal
  rw [scope_backend.Storage.intern_binary_loop0.eq_def]
  obtain ⟨route, _, work, finish⟩ := MBody.evalWith_bind_ok run
  cases next with
  | some id =>
    dsimp only at work ⊢
    obtain ⟨idx, cast, work⟩ := bind_lift_ok work
    rw [cast, bind_ok]
    obtain ⟨cell, _, read, work⟩ := bind_body_ok work
    have readSource : verified_arena.Arena.try_get
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed idx = Result.ok cell :=
      arena_try_get_transfer .PackedNode wf.packed.base legal read
    rw [readSource, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨matched, cmp, work⟩ := bind_lift_ok work
    rw [bind_bind_ok_of cmp]
    cases matched with
    | inr p =>
      have hp : p.2 = s := by
        wind_using cmp []
        all_goals first
          | (solve | cases Result.ok_injective cmp)
          | (cases Result.ok_injective cmp; rfl)
      dsimp only at work ⊢
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
      rw [eq, bind_ok]
      cases Result.ok_injective eq
      have hf := (MBody.evalWith_lift_ok finish).1
      exact ⟨hf, by cases Result.ok_injective hf; dsimp only [binaryOutHints]; rw [hp]; exact bases⟩
    | inl _ =>
      dsimp only at work ⊢
      obtain ⟨_, _, prev, work⟩ := bind_body_ok work
      rw [verified_interner.Interner.get_U32_src legal prev, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ prev
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
      obtain ⟨next, _, routeEq⟩ := bind_eq_ok eq
      rw [eq, bind_ok]
      cases Result.ok_injective routeEq
      exact (ih () (s, kind, binder, word, a, b, len, hash, tag, inc, next) _ _ _
        (MBody.evalWith_call_ok finish)).2 wf bases legal
  | none =>
    dsimp only at work ⊢
    obtain ⟨cache, afterLookup, lookup, afterCache⟩ := MBody.evalWith_bind_ok work
    refine bind_nested_inv (a := cache) (P := fun c => ∀ o0 s3, c = .inr (o0, s3) → s3 = s) ?_ ?_
    · by_cases useBase : inc = true
      · rw [ite_eq_left useBase]
        replace lookup := (evalWith_dite_pos useBase).symm.trans lookup
        obtain ⟨opts, view, lookup⟩ := bind_lift_ok lookup
        refine bind_ok_and view ?_
        cases opts with
        | none =>
          have h1 := (MBody.evalWith_lift_ok lookup).1
          exact ⟨h1, fun _ _ hr => by cases Result.ok_injective h1; cases hr⟩
        | some packedHints =>
          dsimp only at lookup ⊢
          obtain ⟨_, node, lookup⟩ := bind_lift_ok lookup
          refine bind_ok_and node ?_
          obtain ⟨_, deref, lookup⟩ := bind_lift_ok lookup
          refine bind_ok_and deref ?_
          obtain ⟨_, candidates, lookup⟩ := bind_lift_ok lookup
          refine bind_ok_and candidates ?_
          obtain ⟨hit, _, scan, lookup⟩ := bind_body_ok lookup
          have hscan := scope_backend.Storage.intern_binary_loop0_loop0_src wf.packed.base legal scan
          refine bind_ok_and hscan ?_
          cases hit with
          | inl _ =>
            have h1 := (MBody.evalWith_lift_ok lookup).1
            exact ⟨h1, fun _ _ hr => by cases Result.ok_injective h1; cases hr⟩
          | inr p =>
            have h1 := (MBody.evalWith_lift_ok lookup).1
            exact ⟨h1, fun o0 s3 hr => by
              cases Result.ok_injective h1
              cases hr
              exact intern_binary_loop0_loop0_same s kind binder word a b len hash tag inc packedHints _ _ _ _ hscan p.1 p.2 rfl⟩
      · rw [ite_eq_right useBase]
        have h1 := (MBody.evalWith_lift_ok ((evalWith_dite_neg useBase).symm.trans lookup)).1
        exact ⟨h1, fun _ _ hr => by cases Result.ok_injective h1; cases hr⟩
    · intro hlookup
      obtain ⟨_, pre⟩ := member_prefix
        (fun i x q w mid call => (ih i x q w mid call).1) _ _ lookup
      replace legal := allReplies_suffix (pre ▸ legal)
      cases cache with
      | inr hit =>
        have hhit := hlookup hit.1 hit.2 rfl
        dsimp only at afterCache ⊢
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok afterCache
        rw [eq, bind_ok]
        cases Result.ok_injective eq
        have hf := (MBody.evalWith_lift_ok finish).1
        exact ⟨hf, by cases Result.ok_injective hf; dsimp only [binaryOutHints]; rw [hhit]; exact bases⟩
      | inl chosenKind =>
        dsimp only at afterCache ⊢
        obtain ⟨⟨inlineResult, sc⟩, _, pushed, work⟩ := bind_body_ok afterCache
        have source := scope_backend.Storage.push_binary_inline_src
          wf.packed wf.wide_masks wf.free_bounds legal pushed
        rw [source, bind_ok]
        have keepHint := (Layered.Terms.push_binary_inline_hints source).1
        obtain ⟨_, pre⟩ := body_prefix _ _ pushed
        replace legal := allReplies_suffix (pre ▸ legal)
        obtain ⟨stage, afterChoice, choose, work⟩ := MBody.evalWith_bind_ok work
        have advance : binaryPush chosenKind a b inlineResult sc = Result.ok stage ∧
            (∀ (storage : scope_backend.Storage) (index : U32),
              stage = .inl (storage, index) → HintBasesFlatOK storage.hints) ∧
            (∀ (o0 : Option U32) (storage : scope_backend.Storage),
              stage = .inr (o0, storage) → HintBasesFlatOK storage.hints) ∧
            AllReplies (LegalReply pureClosures o) afterChoice := by
          cases inlineResult with
          | some found =>
            cases found with
            | none =>
              obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok choose
              obtain rfl := Result.ok_injective source
              refine ⟨source, (fun _ _ h => by cases h), (fun _ _ h => ?_), legal⟩
              cases h; exact keepHint.symm ▸ bases
            | some index =>
              obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok choose
              obtain rfl := Result.ok_injective source
              refine ⟨source, (fun _ _ h => ?_), (fun _ _ h => by cases h), legal⟩
              cases h; exact keepHint.symm ▸ bases
          | none =>
            have sameStorage : sc = s := Layered.Terms.push_binary_inline_none source
            subst sc
            dsimp only at choose
            obtain ⟨_, nodeRun, choose⟩ := bind_lift_ok choose
            obtain ⟨⟨found, storage⟩, _, slow, choose⟩ := bind_body_ok choose
            have slowSource := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal slow
            obtain ⟨_, pre⟩ := body_prefix _ _ slow
            replace legal := allReplies_suffix (pre ▸ legal)
            have slowHints : HintBasesFlatOK storage.hints := (Layered.Terms.push_node_slow_hints slowSource).1.symm ▸ bases
            cases found
            all_goals
              obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok choose
              obtain rfl := Result.ok_injective source
              refine ⟨?_, ?_, ?_, legal⟩
              · dsimp only [binaryPush]
                exact Layered.Check.bind_ok_of nodeRun (Layered.Check.bind_ok_of slowSource source)
              · intro storage' index h; first | (cases h; exact slowHints) | cases h
              · intro o0 storage' h; first | (cases h; exact slowHints) | cases h
        obtain ⟨sourceChoice, goodInl, goodInr, legal⟩ := advance
        simp only [Aeneas.Std.uncurry_apply_pair]
        erw [bind_bind_ok_of sourceChoice]
        obtain ⟨committed, _, commit, work⟩ := MBody.evalWith_bind_ok work
        cases stage with
        | inr out' =>
          obtain ⟨o0, storage⟩ := out'
          have hst := goodInr o0 storage rfl
          dsimp only at commit ⊢
          obtain ⟨commitEq, rfl⟩ := MBody.evalWith_lift_ok commit
          rw [bind_bind_ok_of commitEq]
          cases Result.ok_injective commitEq
          dsimp only at work ⊢
          obtain ⟨phaseEq, rfl⟩ := MBody.evalWith_lift_ok work
          rw [phaseEq, bind_ok]
          cases Result.ok_injective phaseEq
          have hf := (MBody.evalWith_lift_ok finish).1
          exact ⟨hf, by cases Result.ok_injective hf; exact hst⟩
        | inl out' =>
          obtain ⟨storage, index⟩ := out'
          have valid := goodInl storage index rfl
          dsimp only at commit ⊢
          obtain ⟨th', _, ins, commit⟩ := bind_body_ok commit
          have sourceIns := scope_backend.TermHints.insert_src valid.heads valid.previous legal ins
          have hfl := termHints_insert_flat_eq sourceIns
          have hth' : HintBasesFlatOK th' := valid.of_eq hfl.1 hfl.2
          simp only [Aeneas.Std.uncurry_apply_pair]
          rw [bind_bind_bind_ok_of sourceIns]
          obtain ⟨commitEq, rfl⟩ := MBody.evalWith_lift_ok commit
          rw [bind_bind_ok_of commitEq]
          cases Result.ok_injective commitEq
          dsimp only at work ⊢
          obtain ⟨phaseEq, rfl⟩ := MBody.evalWith_lift_ok work
          rw [phaseEq, bind_ok]
          cases Result.ok_injective phaseEq
          have hf := (MBody.evalWith_lift_ok finish).1
          exact ⟨hf, by cases Result.ok_injective hf; exact hth'⟩

private theorem intern_binary_flat_src {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {word : U64} {a b : U32} {out : Option U32 × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (bases : HintBasesFlatOK s.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_binary s kind binder word a b).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_binary s kind binder word a b).entry q = Result.ok (out, rest)) :
    s.intern_binary kind binder word a b = Result.ok out ∧ HintBasesFlatOK out.2.hints := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_binary.eq_body] at run
  rw [scope_backend.Storage.intern_binary.eq_def]
  obtain ⟨len, lengthRun, run⟩ := body_bind_lift_ok run
  rw [lengthRun, bind_ok]
  obtain ⟨aIdx, aCast, run⟩ := body_bind_lift_ok run
  rw [aCast, bind_ok]
  by_cases aOutside : aIdx ≥ len
  · rw [ite_eq_left aOutside]
    have hf := (body_lift_ok ((body_dite_pos aOutside).symm.trans run)).1
    exact ⟨hf, by cases Result.ok_injective hf; exact bases⟩
  rw [ite_eq_right aOutside]
  replace run := (body_dite_neg aOutside).symm.trans run
  obtain ⟨bIdx, bCast, run⟩ := body_bind_lift_ok run
  rw [bCast, bind_ok]
  by_cases bOutside : bIdx ≥ len
  · rw [ite_eq_left bOutside]
    have hf := (body_lift_ok ((body_dite_pos bOutside).symm.trans run)).1
    exact ⟨hf, by cases Result.ok_injective hf; exact bases⟩
  rw [ite_eq_right bOutside]
  replace run := (body_dite_neg bOutside).symm.trans run
  iterate 4
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨tag, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨inc, includeBase, run⟩ := body_bind_lift_ok run
  rw [aCast, bCast] at includeBase
  rw [includeBase, bind_ok]
  obtain ⟨next, _, heads, run⟩ := body_bind_ok run
  have source :
      (if inc then do
        let hit ← verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads tag
        core.option.OptionShared0T.copied core.marker.CopyU32 hit
      else do
        let hit ← verified_interner.Interner.get_local U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 s.hints.heads tag
        core.option.OptionShared0T.copied core.marker.CopyU32 hit) = Result.ok next := by
    by_cases included : inc = true
    · replace heads := (body_dite_pos included).symm.trans heads
      obtain ⟨_, _, entry, heads⟩ := body_bind_ok heads
      have eq := verified_interner.Interner.get_U32_src legal entry
      rw [ite_eq_left included, eq, bind_ok]
      exact (body_lift_ok heads).1
    · rw [ite_eq_right included]
      exact (body_lift_ok ((body_dite_neg included).symm.trans heads)).1
  rw [source, bind_ok]
  obtain ⟨_, before⟩ := body_prefix _ _ heads
  replace legal := allReplies_suffix (before ▸ legal)
  obtain ⟨phase, _, loop, run⟩ := body_bind_ok run
  obtain ⟨hloop, hph⟩ := intern_binary_loop_flat_src wf bases legal loop
  rw [hloop, bind_ok]
  cases phase with
  | inl p =>
    have hf := (body_lift_ok run).1
    exact ⟨hf, by cases Result.ok_injective hf; exact hph⟩
  | inr p =>
    have hf := (body_lift_ok run).1
    exact ⟨hf, by cases Result.ok_injective hf; exact hph⟩

private theorem nodeSpec_wf_extend {s : scope_backend.Storage} {node : expr_ast.Node}
    {out : Option U32 × scope_backend.Storage} (wf : TermStoreWF s)
    (spec : Layered.Terms.NodeSpec s node out) : TermStoreWF out.2 ∧ TermArenasExtend s out.2 := by
  obtain ⟨index, next⟩ := out
  cases index with
  | none =>
    have heq : next = s := spec
    subst heq
    exact ⟨wf, TermArenasExtend.refl _⟩
  | some _ => exact ⟨spec.1, spec.2.1⟩

theorem scope_intern_flat_src
    {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32 × scope_backend.Storage} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : ScopeFlatWF s) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).eval
      (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok out ∧
      ScopeFlatWF out.2 ∧ TermArenasExtend s out.2 := by
  have haux : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok out ∧
      HintBasesFlatOK out.2.hints := by
    rw [Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern.eq_body] at run
    rw [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern.eq_def]
    cases shape <;> dsimp only at run ⊢
    case Bound => exact intern_bound_flat_src pre.storeWF pre.hints legal run
    case App => exact intern_binary_flat_src pre.storeWF pre.hints legal run
    case Bind lambda a b =>
      by_cases isLambda : lambda = true
      · rw [ite_eq_left isLambda]
        exact intern_binary_flat_src pre.storeWF pre.hints legal
          ((body_dite_pos isLambda).symm.trans run)
      · rw [ite_eq_right isLambda]
        exact intern_binary_flat_src pre.storeWF pre.hints legal
          ((body_dite_neg isLambda).symm.trans run)
    case Rigid =>
      obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
      rw [cast, bind_ok]
      obtain ⟨cell, _, read, run⟩ := body_bind_ok run
      have readSource := arena_try_get_transfer .PackedNode pre.storeWF.packed.base legal read
      erw [readSource, bind_ok]
      cases cell with
      | none =>
        have hf := (body_lift_ok run).1
        exact ⟨hf, by cases Result.ok_injective hf; exact pre.hints⟩
      | some _ =>
        have hf := (body_lift_ok run).1
        refine ⟨hf, ?_⟩
        obtain ⟨b, _, hf'⟩ := bind_eq_ok hf
        split at hf' <;> (cases Result.ok_injective hf'; exact pre.hints)
    all_goals
      obtain ⟨candidate, made, run⟩ := body_bind_lift_ok run
      rw [made, bind_ok]
      cases candidate with
      | none =>
        have hf := (body_lift_ok run).1
        exact ⟨hf, by cases Result.ok_injective hf; exact pre.hints⟩
      | some _ => exact storage_node_flat_src_aux pre.storeWF pre.hints legal run
  obtain ⟨call, hhints⟩ := haux
  have hwfExt : TermStoreWF out.2 ∧ TermArenasExtend s out.2 := by
    cases shape with
    | Rigid key =>
      obtain ⟨idx, next⟩ := out
      rw [Layered.Terms.intern_rigid_same call]
      exact ⟨pre.storeWF, TermArenasExtend.refl _⟩
    | Bound index =>
      exact nodeSpec_wf_extend pre.storeWF (Layered.Terms.intern_bound_spec pre.storeWF call)
    | App a b =>
      exact nodeSpec_wf_extend pre.storeWF (Layered.Terms.intern_binary_spec (.inl rfl) pre.storeWF call)
    | Bind lambda a b =>
      cases lambda
      · exact nodeSpec_wf_extend pre.storeWF (Layered.Terms.intern_binary_spec (.inr (.inr rfl)) pre.storeWF call)
      · exact nodeSpec_wf_extend pre.storeWF (Layered.Terms.intern_binary_spec (.inr (.inl rfl)) pre.storeWF call)
    | Let a v b =>
      unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
      simp only [scope_backend.make_node, bind_ok] at call
      exact nodeSpec_wf_extend pre.storeWF (Layered.Terms.storage_node_spec pre.storeWF call)
    | Proj n i a =>
      unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
      simp only [scope_backend.make_node, bind_ok] at call
      exact nodeSpec_wf_extend pre.storeWF (Layered.Terms.storage_node_spec pre.storeWF call)
  exact ⟨call, ⟨hwfExt.1, hhints⟩, hwfExt.2⟩

/-! ### `Terms.abstract_range` and `Terms.abstract_free` under `TermsFlatWF` -/

private theorem free_at_flat_src {s : scope_backend.Storage}
    {e out : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.free_at s e).eval
      (Twin.Body.Kernel.scope_backend.Storage.free_at s e).entry q = Result.ok (out, rest)) :
    s.free_at e = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.free_at.eq_body] at run
  rw [scope_backend.Storage.free_at.eq_def]
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨_, _, read, run⟩ := body_bind_ok run
  erw [arena_index_transfer .PackedNode wf.packed.base legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  exact FixedInputReplay.scope_backend.Storage.free_from_packed_src wf.free_bounds.base (allReplies_suffix (pre ▸ legal)) run

private abbrev RangeMemoFlat :=
  std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev RangeArgs := term.Terms × U32 × (U32 × U32) × U32 × RangeMemoFlat
private abbrev RangeOutput := U32 × term.Terms × RangeMemoFlat
private abbrev RangeMember := MBody pureSignature Unit (fun _ => RangeArgs) (fun _ => RangeOutput) RangeOutput

private def abstractRangeSpec (o : Option InputId) (_ : Unit) (args : RangeArgs)
    (q : Cursor pureSignature) (out : RangeOutput) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (TermsFlatWF args.1 → AllReplies (LegalReply pureClosures o) q →
      term.Terms.abstract_range.go args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 = Result.ok out ∧
        TermsFlatWF out.2.1 ∧ out.2.1.u = args.1.u ∧ TermsPrefix args.1 out.2.1)

open Lean Meta Elab Term in
local elab "abstract_range_node% " mode:ident t:term:max e:term:max lo:term:max hi:term:max
    depth:term:max cache:term:max node:term:max : term => do
  let t ← elabTermEnsuringType t (mkConst ``term.Terms)
  let e ← elabTermEnsuringType e (mkConst ``U32)
  let lo ← elabTermEnsuringType lo (mkConst ``U32)
  let hi ← elabTermEnsuringType hi (mkConst ``U32)
  let depth ← elabTermEnsuringType depth (mkConst ``U32)
  let cache ← elabTermEnsuringType cache (mkConst ``RangeMemoFlat)
  let node ← elabTermEnsuringType node (mkConst ``scope_backend.NodeView)
  let bounds ← mkAppM ``Prod.mk #[lo, hi]
  let scope := mkApp (mkConst ``term.Terms.scope) t
  unless mode.getId == `twin || mode.getId == `source do
    throwErrorAt mode "expected twin or source"
  let twin := mode.getId == `twin
  let eqName := if twin then ``Twin.Body.Kernel.term.Terms.abstract_range.go.eq_body
    else ``term.Terms.abstract_range.go.eq_def
  let eqTerm := mkAppN (mkConst eqName) #[t, e, bounds, depth, cache]
  let some (_, _, body) := (← inferType eqTerm).eq? | throwError "expected the range recursion equation"
  let simplify (expr : Expr) : MetaM Expr := do
    let rules ← SimpTheorems.addDeclToUnfold {} ``Aeneas.Std.uncurry
    let ctx ← Simp.mkContext (simpTheorems := #[rules])
    return (← Meta.dsimp expr ctx).1.cleanupAnnotations.headBeta
  let body ← if twin then do
    unless body.isAppOf ``Body.mutual do throwError "expected the Twin range recursion"
    let args ← mkAppM ``Prod.mk #[depth, cache]
    let args ← mkAppM ``Prod.mk #[bounds, args]
    let args ← mkAppM ``Prod.mk #[e, args]
    let args ← mkAppM ``Prod.mk #[t, args]
    pure (mkApp2 body.getAppArgs[4]! (mkConst ``Unit.unit) args).headBeta
  else simplify body
  let advance (body value : Expr) : MetaM Expr := do
    let body := body.cleanupAnnotations.headBeta
    unless (if twin then body.isAppOf ``MBody.bind else body.isAppOf ``Aeneas.Std.bind || body.isAppOf ``Bind.bind) do
      throwError "expected a range bind, found {body.getAppFn}"
    return (mkApp body.appArg! value).cleanupAnnotations.headBeta
  let free ← advance body scope
  let freeBound ← mkFreshExprMVar (mkConst ``U32)
  let branch ← advance free freeBound
  let cacheMiss ← if branch.isAppOfArity ``ite 5 then pure branch.appArg! else do
    unless branch.isAppOfArity ``dite 5 && branch.appArg!.isLambda do
      throwError "expected the range free-bound conditional, found {branch.getAppFn}"
    let tail := branch.appArg!.bindingBody!
    if tail.hasLooseBVars then throwError "range cache lookup depends on the free-bound proof"
    pure tail
  let miss ← mkAppOptM ``Option.none #[some (mkConst ``U32)]
  let view ← simplify (← advance cacheMiss miss)
  let nodeStep ← advance view scope
  let result ← advance nodeStep node
  if result.hasExprMVar then throwError "the range node branch depends on the free-bound argument"
  return result

private noncomputable def abstractRangeNodeTwin (t : term.Terms) (e lo hi depth : U32)
    (cache : RangeMemoFlat) (node : scope_backend.NodeView) : RangeMember :=
  abstract_range_node% twin t e lo hi depth cache node

private noncomputable def abstractRangeNodeSource (t : term.Terms) (e lo hi depth : U32)
    (cache : RangeMemoFlat) (node : scope_backend.NodeView) : Result RangeOutput :=
  abstract_range_node% source t e lo hi depth cache node

set_option hygiene false in
local macro "rangeRecFlat" : tactic => `(tactic| (
  obtain ⟨⟨_, _, _⟩, _, call, run⟩ := bind_call_ok run
  have ⟨before, transfer⟩ := ih () _ _ _ _ call
  obtain ⟨_, preCall⟩ := before
  dsimp only at transfer
  have ⟨source, post, huStep, hpreStep⟩ := transfer pre legal
  refine bind_ok_and source ?_
  dsimp (config := { failIfUnchanged := false }) only [Aeneas.Std.uncurry_apply_pair]
  replace legal := allReplies_suffix (preCall ▸ legal)
  replace hpreAcc := TermsPrefix.trans hpreAcc hpreStep
  replace huAcc := huStep.trans huAcc
  clear pre
  have pre := post
  clear * - t run ih legal pre huAcc hpreAcc
))

set_option hygiene false in
local macro "rangeNodeFlat" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
  have ⟨source, post, huStep, hpreStep⟩ := term_node_flat_src pre legal node
  refine bind_ok_and source ?_
  dsimp (config := { failIfUnchanged := false }) only [Aeneas.Std.uncurry_apply_pair]
  have finish := (MBody.evalWith_lift_ok run).1
  refine ⟨finish, ?_⟩
  clear * - finish post huStep huAcc hpreAcc hpreStep
  obtain ⟨_, _, returned⟩ := bind_eq_ok finish
  cases Result.ok_injective returned
  exact ⟨post, huStep.trans huAcc, TermsPrefix.trans hpreAcc hpreStep⟩
))

private theorem abstractRange_node_flat_src {t : term.Terms} {e lo hi depth : U32}
    {cache : RangeMemoFlat} {node : scope_backend.NodeView} {out : RangeOutput}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {calls : (_ : Unit) → RangeArgs → Core pureSignature RangeOutput}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (ih : ∀ i a q v m, calls i a q = Result.ok (v, m) → abstractRangeSpec o i a q v m)
    (run : (abstractRangeNodeTwin t e lo hi depth cache node).evalWith calls
      (abstractRangeNodeTwin t e lo hi depth cache node).entry q = Result.ok (out, rest)) :
    abstractRangeNodeSource t e lo hi depth cache node = Result.ok out ∧
      TermsFlatWF out.2.1 ∧ out.2.1.u = t.u ∧ TermsPrefix t out.2.1 := by
  have huAcc : t.u = t.u := rfl
  have hpreAcc : TermsPrefix t t := TermsPrefix.refl t
  unfold abstractRangeNodeTwin at run
  unfold abstractRangeNodeSource
  cases node <;> dsimp only at run ⊢
  case Bound | «Sort» | Const | Nat | Str =>
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  case Free i =>
    by_cases eligible : i ≤ hi
    · rw [ite_eq_left eligible]
      replace run := (evalWith_dite_pos eligible).symm.trans run
      obtain ⟨_, offset, run⟩ := bind_lift_ok run
      obtain ⟨_, add, run⟩ := bind_lift_ok run
      obtain ⟨_, index, run⟩ := bind_lift_ok run
      refine bind_ok_and offset ?_
      refine bind_ok_and add ?_
      refine bind_ok_and index ?_
      rangeNodeFlat
    · rw [ite_eq_right eligible]
      have finish := (MBody.evalWith_lift_ok ((evalWith_dite_neg eligible).symm.trans run)).1
      cases Result.ok_injective finish
      exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  case App =>
    rangeRecFlat
    rangeRecFlat
    rangeNodeFlat
  case Lam | Pi =>
    rangeRecFlat
    obtain ⟨_, add, run⟩ := bind_lift_ok run
    obtain ⟨_, index, run⟩ := bind_lift_ok run
    refine bind_ok_and add ?_
    refine bind_ok_and index ?_
    rangeRecFlat
    rangeNodeFlat
  case Let =>
    rangeRecFlat
    rangeRecFlat
    obtain ⟨_, add, run⟩ := bind_lift_ok run
    obtain ⟨_, index, run⟩ := bind_lift_ok run
    refine bind_ok_and add ?_
    refine bind_ok_and index ?_
    rangeRecFlat
    rangeNodeFlat
  case Proj =>
    rangeRecFlat
    rangeNodeFlat

-- Mutual recursion over expression constructors.
private theorem terms_abstract_range_go_flat_src {t : term.Terms} {e : U32}
    {bounds : U32 × U32} {depth : U32} {cache : RangeMemoFlat} {out : U32 × term.Terms × RangeMemoFlat}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).eval
      (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).entry q = Result.ok (out, rest)) :
    term.Terms.abstract_range.go t e bounds depth cache = Result.ok out ∧
      TermsFlatWF out.2.1 ∧ out.2.1.u = t.u ∧ TermsPrefix t out.2.1 := by
  rw [Twin.Body.Kernel.term.Terms.abstract_range.go.eq_body] at run
  refine (Body.mutual_spec (spec := abstractRangeSpec o) _ ?_ ()
    (t, e, bounds, depth, cache) q out rest run).2 pre legal
  clear * - o
  intro _ ⟨t, e, ⟨lo, hi⟩, depth, cache⟩ calls ih cursor out tail run
  refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
  intro pre legal
  dsimp only at run pre ⊢
  rw [term.Terms.abstract_range.go.eq_def]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨s, derefRun, run⟩ := bind_lift_ok run
  have same : t.scope = s := Result.ok_injective derefRun
  subst s
  refine bind_ok_and derefRun ?_
  let wf := pre.storeWF
  obtain ⟨bound, _, free, run⟩ := bind_body_ok run
  refine bind_ok_and (free_at_flat_src wf legal free) ?_
  obtain ⟨_, preFree⟩ := body_prefix _ _ free
  replace legal := allReplies_suffix (preFree ▸ legal)
  by_cases closed : bound ≤ lo
  · rw [ite_eq_left closed]
    have finish := (MBody.evalWith_lift_ok ((evalWith_dite_pos closed).symm.trans run)).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  rw [ite_eq_right closed]
  replace run := (evalWith_dite_neg closed).symm.trans run
  obtain ⟨hit, get, run⟩ := bind_lift_ok run
  refine bind_ok_and get ?_
  cases hit
  all_goals dsimp only at run ⊢
  case some _ =>
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  case none =>
    obtain ⟨s, derefRun, run⟩ := bind_lift_ok run
    have same : t.scope = s := Result.ok_injective derefRun
    subst s
    refine bind_ok_and derefRun ?_
    obtain ⟨node, _, view, run⟩ := bind_body_ok run
    refine bind_ok_and (scope_backend.Storage.view_node_src wf.packed wf.extra legal view) ?_
    obtain ⟨_, preView⟩ := body_prefix _ _ view
    replace legal := allReplies_suffix (preView ▸ legal)
    exact abstractRange_node_flat_src pre legal ih run

/-- Replay `term.Terms.abstract_range` under `TermsFlatWF`. -/
theorem terms_abstract_range_flat_src {t : term.Terms} {e lo hi : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).eval
      (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).entry q = Result.ok (out, rest)) :
    t.abstract_range e lo hi = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.abstract_range.eq_body] at run
  rw [term.Terms.abstract_range.eq_def]
  obtain ⟨_, defaultRun, run⟩ := body_bind_lift_ok run
  rw [defaultRun, bind_ok]
  obtain ⟨⟨_, _, _⟩, _, go, run⟩ := body_bind_ok run
  have ⟨source, post, hu, hpre⟩ := terms_abstract_range_go_flat_src pre legal go
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have finish := (body_lift_ok run).1
  cases Result.ok_injective finish
  exact ⟨rfl, post, hu, hpre⟩

/-- Replay `term.Terms.abstract_free` under `TermsFlatWF`. -/
theorem terms_abstract_free_flat_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).entry q = Result.ok (out, rest)) :
    t.abstract_free e var depth = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.abstract_free.eq_body] at run
  rw [term.Terms.abstract_free.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨bound, _, probe, run⟩ := body_bind_ok run
  rw [free_at_flat_src pre.storeWF legal probe, bind_ok]
  by_cases absent : bound ≤ var
  · rw [ite_eq_left absent]
    have finish := (body_lift_ok ((body_dite_pos absent).symm.trans run)).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  rw [ite_eq_right absent]
  replace run := (body_dite_neg absent).symm.trans run
  obtain ⟨_, before⟩ := body_prefix _ _ probe
  replace legal := allReplies_suffix (before ▸ legal)
  rw [Twin.Body.Kernel.term.scope_adapter.close.eq_body] at run
  rw [term.scope_adapter.close.eq_def]
  obtain ⟨⟨target, t1⟩, _, node, run⟩ := body_bind_ok run
  obtain ⟨hnode, ht1, hu1, hpre1⟩ := term_node_flat_src pre legal node
  simp only [hnode, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, before⟩ := body_prefix _ _ node
  replace legal := allReplies_suffix (before ▸ legal)
  obtain ⟨⟨resOpt, s2⟩, _, abstract, run⟩ := body_bind_ok run
  let Inv : scope_backend.Storage → Prop := fun s => ScopeFlatWF s ∧ TermArenasExtend t1.scope s
  obtain ⟨hclose, hs2, hext2⟩ := close_atom_of_intern_src (Inv := Inv)
    (fun s h => ⟨h.1.storeWF.packed, h.1.storeWF.extra, h.1.storeWF.free_bounds⟩)
    (fun {s shape x q rest} hInv hleg hrun => by
      obtain ⟨hsrc, hwf', hext'⟩ := scope_intern_flat_src hInv.1 hleg hrun
      exact ⟨hsrc, hwf', TermArenasExtend.trans hInv.2 hext'⟩)
    (fun {s s' e0 target0 depth0 x0} hInv hsave => by
      unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at hsave
      obtain ⟨_, _, hret⟩ := bind_eq_ok hsave
      cases Result.ok_injective hret
      exact ⟨⟨{ hInv.1.storeWF with }, hInv.1.hints⟩, { hInv.2 with }⟩)
    ⟨⟨ht1.storeWF, ht1.hints⟩, TermArenasExtend.refl _⟩ legal abstract
  simp only [hclose, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have finish := (body_lift_ok run).1
  obtain ⟨idx, hidx, hret⟩ := bind_eq_ok finish
  cases Result.ok_injective hret
  have hpre2 : TermsPrefix t1 { t1 with scope := s2 } :=
    termsPrefix_of_extend ht1.storeWF hs2.storeWF hext2 rfl
  exact ⟨finish, ⟨hs2.storeWF, ht1.levelsWF, hs2.hints⟩, hu1, TermsPrefix.trans hpre1 hpre2⟩

/-! ### `check.Checker.local` and `check.Checker.bind` transfers -/

private theorem checker_free_flat_src {ck : check.Checker} {e out : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF ck.en.t.scope) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.free ck e).eval
      (Twin.Body.Kernel.check.Checker.free ck e).entry q = Result.ok (out, rest)) :
    ck.free e = Result.ok out := by
  rw [Twin.Body.Kernel.check.Checker.free.eq_body] at run
  rw [check.Checker.free.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : ck.en.t.scope = store := Result.ok_injective derefRun
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨_, _, view, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
  exact (body_lift_ok run).1

-- Loop replay for consecutive free-variable check.
private theorem checker_consecutive_flat_src {ck : check.Checker} {vars : Slice U32}
    {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF ck.en.t.scope) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.consecutive ck vars).eval
      (Twin.Body.Kernel.check.Checker.consecutive ck vars).entry q = Result.ok (out, rest)) :
    ck.consecutive vars = Result.ok out := by
  rw [Twin.Body.Kernel.check.Checker.consecutive.eq_body,
    Twin.Body.Kernel.check.Checker.consecutive_loop.eq_body] at run
  rw [check.Checker.consecutive.eq_def]
  let spec (_ : Unit) :
      check.Checker × Slice U32 × term.Terms × nbe.Store × alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) × table.Table nbe.V ×
        table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known ×
        Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget ×
        nbe.reduction.Admission × Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
        Option U32 × Bool × Option nbe.Failure × Option inductive.Gadgets × Usize →
      Cursor pureSignature → Bool → Cursor pureSignature → Prop :=
    fun p cursor out _ =>
      let (self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known, string,
        eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
        trials, probe, aborted, failure, gadgets, index) := p
      TermStoreWF t.scope → AllReplies (LegalReply pureClosures o) cursor →
        check.Checker.consecutive_loop self vs t st ps locals binders infer eval values scope unsafeFlag
          known string eager native wanted diagnostic depth depthLimit budget admission whnf trial trials
          probe aborted failure gadgets index = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (ck, vars, ck.en.t, ck.en.s, ck.en.params, ck.en.locals, ck.en.local_binders, ck.en.local_infer,
      ck.en.local_eval, ck.en.local_values, ck.en.scope, ck.en.unsafe_, ck.en.known,
      ck.en.string_expansion_supported, ck.en.eager, ck.en.native, ck.en.wanted, ck.en.d, ck.en.depth,
      ck.en.depth_limit, ck.en.budget, ck.en.admission, ck.en.in_whnf, ck.en.first_trial_env,
      ck.en.trial_evals, ck.en.probe, ck.en.aborted, ck.en.failure, ck.gadgets, 1#usize) q out rest run wf legal
  intro _ ⟨self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known, string,
    eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
    trials, probe, aborted, failure, gadgets, index⟩ _ ih cursor out rest run wf legal
  dsimp only at run wf ⊢
  rw [check.Checker.consecutive_loop.eq_def]
  by_cases inRange : index < vs.len
  · rw [ite_eq_left inRange]
    replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, latest, run⟩ := bind_lift_ok run
    rw [latest, bind_ok]
    obtain ⟨n, _, read, run⟩ := bind_body_ok run
    rw [checker_free_flat_src wf legal read, bind_ok]
    obtain ⟨_, preRead⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (preRead ▸ legal)
    obtain ⟨_, pred, run⟩ := bind_lift_ok run
    obtain ⟨_, previous, run⟩ := bind_lift_ok run
    rw [pred, bind_ok, previous, bind_ok]
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    rw [checker_free_flat_src wf legal read, bind_ok]
    obtain ⟨_, preRead⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (preRead ▸ legal)
    obtain ⟨n', successor, run⟩ := bind_lift_ok run
    rw [successor, bind_ok]
    by_cases different : (n != n') = true
    · rw [ite_eq_left different]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos different).symm.trans run)).1
    rw [ite_eq_right different]
    replace run := (evalWith_dite_neg different).symm.trans run
    obtain ⟨next, increment, run⟩ := bind_lift_ok run
    rw [increment, bind_ok]
    exact ih () (self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known,
      string, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, probe, aborted, failure, gadgets, next) _ _ _ (MBody.evalWith_call_ok run) wf legal
  · rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg inRange).symm.trans run)).1

-- Loop replay over contiguous binder range.
start_proof checker_bind_loop0_flat_src
    {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32}
    {locals : alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)}
    {infer : table.Table nbe.V} {evCache : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)}
    {scope : U32} {unsafeFlag : Bool} {known : nbe.Known} {strings : Option Bool} {eager : Bool}
    {native : nbe.Native} {wanted : Option U32} {diagnostic : U32} {depth : U32} {depthLimit : U32}
    {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf : Bool} {trial : U32}
    {trials : alloc.vec.Vec nbe.reduction.Evaluation} {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {gadgets : Option inductive.Gadgets}
    {body : U32} {lam : Bool} {first last firstRaw lastRaw lo : U32}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).eval
      (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧
      TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1 := by
  rw [Twin.Body.Kernel.check.Checker.bind_loop0.eq_body] at run
  let spec (_ : Unit) : (check.Checker × core.iter.adapters.rev.Rev (core.ops.range.Range U32) × term.Terms × env.Environment ×
      synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32
      × U32) × table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known ×
      Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
      Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation × Option U32 × Bool × Option nbe.Failure × Option
      inductive.Gadgets × U32 × Bool × U32 × U32 × U32 × U32 × U32) →
      Cursor pureSignature → term.Terms × U32 → Cursor pureSignature → Prop :=
    fun p cursor out tail =>
      let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) := p
      (∃ front, cursor = front ++ tail) ∧
        (TermsFlatWF t → AllReplies (LegalReply pureClosures owner) cursor →
          check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧
          TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1)
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
      (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) q out rest run).2 pre legal
  intro _ ⟨self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
    probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo⟩ callCore ih cursor out rest run
  refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
  intro pre legal
  dsimp only at run pre ⊢
  rw [check.Checker.bind_loop0.eq_def]
  obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next
  case none =>
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  case' some i =>
    obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
    obtain ⟨_, cast, run⟩ := bind_lift_ok run
    obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
    simp only [localsRun, cast, index, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨domainTerms, domain⟩, mid, openDomain, run⟩ := MBody.evalWith_bind_ok run
    have ⟨domainSource, opened, hu1, hpre1⟩ :
        (if i > lo then do
          let hi ← lift (U32.wrapping_sub i 1#u32)
          let (ty', t') ← t.abstract_range ty lo hi
          Result.ok (t', ty')
        else Result.ok (t, ty)) = Result.ok (domainTerms, domain) ∧
        TermsFlatWF domainTerms ∧ domainTerms.u = t.u ∧ TermsPrefix t domainTerms := by
      by_cases needsOpening : i > lo
      · rw [ite_eq_left needsOpening]
        replace openDomain := (evalWith_dite_pos needsOpening).symm.trans openDomain
        obtain ⟨_, upper, openDomain⟩ := bind_lift_ok openDomain
        rw [upper, bind_ok]
        obtain ⟨⟨_, _⟩, _, abstract, openDomain⟩ := bind_body_ok openDomain
        have ⟨source, post, hu, hpre⟩ := terms_abstract_range_flat_src pre legal abstract
        simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
        have finish := (MBody.evalWith_lift_ok openDomain).1
        cases Result.ok_injective finish
        exact ⟨rfl, post, hu, hpre⟩
      · rw [ite_eq_right needsOpening]
        have finish := (MBody.evalWith_lift_ok ((evalWith_dite_neg needsOpening).symm.trans openDomain)).1
        cases Result.ok_injective finish
        exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
    simp only [domainSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, beforeDomain⟩ := member_prefix
      (fun i a q v m call => (ih i a q v m call).1) _ _ openDomain
    replace legal := allReplies_suffix (beforeDomain ▸ legal)
    clear * - ih run legal opened hu1 hpre1 self iter' ev ctx st params locals binders infer evCache values scope
      unsafeFlag known strings eager native wanted diagnostic depth depthLimit budget admission whnf trial trials
      probe aborted failure gadgets lam first last firstRaw lastRaw lo

finish_proof checker_bind_loop0_flat_src := by
  obtain ⟨_, shape, run⟩ := bind_lift_ok run
  rw [shape, bind_ok]
  obtain ⟨⟨nextBody, nextTerms⟩, _, node, run⟩ := bind_body_ok run
  have ⟨source, post, hu2, hpre2⟩ := term_node_flat_src opened legal node
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, beforeNode⟩ := body_prefix _ _ node
  have ⟨hrec, hwfRec, huRec, hpreRec⟩ :=
    (ih () (self, iter', nextTerms, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag,
      known, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, probe, aborted, failure, gadgets, nextBody, lam, first, last, firstRaw, lastRaw, lo) _ _ _
      (MBody.evalWith_call_ok run)).2 post (allReplies_suffix (beforeNode ▸ legal))
  exact ⟨hrec, hwfRec, huRec.trans (hu2.trans hu1), TermsPrefix.trans (TermsPrefix.trans hpre1 hpre2) hpreRec⟩

-- Loop replay over arbitrary binder slice.
private theorem checker_bind_loop1_flat_src
    {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32}
    {locals : alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)}
    {infer : table.Table nbe.V} {evCache : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)}
    {scope : U32} {unsafeFlag : Bool} {known : nbe.Known} {strings : Option Bool} {eager : Bool}
    {native : nbe.Native} {wanted : Option U32} {diagnostic : U32} {depth : U32} {depthLimit : U32}
    {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf : Bool} {trial : U32}
    {trials : alloc.vec.Vec nbe.reduction.Evaluation} {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {body : U32} {lam : Bool}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam).eval
      (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam = Result.ok out ∧ TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1 := by
  rw [Twin.Body.Kernel.check.Checker.bind_loop1.eq_body] at run
  let spec (_ : Unit) : (check.Checker × core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) × term.Terms × env.Environment ×
      synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32
      × U32) × table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known ×
      Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
      Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation × Option U32 × Bool × Option nbe.Failure × U32 × Bool) →
      Cursor pureSignature → term.Terms × U32 → Cursor pureSignature → Prop :=
    fun p cursor out tail =>
      let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, body, lam) := p
      (∃ front, cursor = front ++ tail) ∧
        (TermsFlatWF t → AllReplies (LegalReply pureClosures owner) cursor →
          check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam = Result.ok out ∧ TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1)
  exact (Body.mutual_spec (spec := spec) _ (by
    intro _ ⟨self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
    probe, aborted, failure, body, lam⟩ callCore ih cursor out rest run
    refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
    intro pre legal
    dsimp only at run pre ⊢
    rw [check.Checker.bind_loop1.eq_def]
    obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_lift_ok run
    rw [pop, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases next with
    | none =>
      have finish := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
    | some e =>
      dsimp only at run ⊢
      obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
      have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
      subst store
      rw [derefRun, bind_ok]
      obtain ⟨view, _, inspect, run⟩ := bind_body_ok run
      erw [scope_backend.Storage.view_node_src pre.storeWF.packed pre.storeWF.extra legal inspect, bind_ok]
      obtain ⟨_, preInspect⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (preInspect ▸ legal)
      cases view <;> dsimp only at run ⊢
      all_goals try (have failed := (MBody.evalWith_lift_ok run).1; simp [fail] at failed)
      obtain ⟨⟨body1, t1⟩, _, absRun, run⟩ := bind_body_ok run
      obtain ⟨habs, ht1, hu1, hpre1⟩ := terms_abstract_free_flat_src pre legal absRun
      simp only [habs, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, preAbs⟩ := body_prefix _ _ absRun
      replace legal := allReplies_suffix (preAbs ▸ legal)
      obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
      obtain ⟨_, cast, run⟩ := bind_lift_ok run
      obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
      obtain ⟨_, shape, run⟩ := bind_lift_ok run
      simp only [localsRun, cast, index, shape, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨nextBody, nextTerms⟩, _, nodeRun, run⟩ := bind_body_ok run
      obtain ⟨hnode, ht2, hu2, hpre2⟩ := term_node_flat_src ht1 legal nodeRun
      simp only [hnode, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, preNode⟩ := body_prefix _ _ nodeRun
      have ⟨hrec, hwfRec, huRec, hpreRec⟩ :=
        (ih () (self, iter', nextTerms, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag,
        known, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
        trials, probe, aborted, failure, nextBody, lam) _ _ _ (MBody.evalWith_call_ok run)).2 ht2
        (allReplies_suffix (preNode ▸ legal))
      exact ⟨hrec, hwfRec, huRec.trans (hu2.trans hu1), TermsPrefix.trans (TermsPrefix.trans hpre1 hpre2) hpreRec⟩) ()
      (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, body, lam) q out rest run).2 pre legal

/-- Row-T transfer for `check.Checker.local` under `EvalTransferWF`. -/
theorem checker_local_transfer : CheckerLocalTransferSpec := by
  intro own used ck ck' ty val binder out hwf hleg hrun
  rw [Twin.Body.Kernel.check.Checker.local.eq_body] at hrun
  rw [check.Checker.local.eq_def]
  obtain ⟨⟨i, e⟩, hpush, hrun⟩ := body_bind_lift_ok hrun
  rw [hpush, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at hrun ⊢
  -- `push_local` preserves `t`, `env`, `context`, and `s`
  have hpushFields : e.t = ck.en.t ∧ e.env = ck.en.env ∧ e.context = ck.en.context ∧ e.s = ck.en.s := by
    unfold nbe.Engine.push_local at hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hwfE : EvalTransferWF e :=
    { storeWF := hpushFields.1 ▸ hwf.storeWF
      termLevelsWF := hpushFields.1 ▸ hwf.termLevelsWF
      termLevelMapFlat := hpushFields.1 ▸ hwf.termLevelMapFlat
      hintHeadsFlat := hpushFields.1 ▸ hwf.hintHeadsFlat
      hintPrevFlat := hpushFields.1 ▸ hwf.hintPrevFlat
      namesWF := hpushFields.2.1 ▸ hwf.namesWF
      declsFlat := hpushFields.2.1 ▸ hwf.declsFlat
      nameMapFlat := hpushFields.2.1 ▸ hwf.nameMapFlat
      storeLevelsWF := hpushFields.2.2.2 ▸ hwf.storeLevelsWF
      storeLevelMapFlat := hpushFields.2.2.2 ▸ hwf.storeLevelMapFlat }
  cases binder with
  | none =>
    dsimp only at hrun ⊢
    obtain ⟨⟨i1, t'⟩, _, hnode, hrun⟩ := body_bind_ok hrun
    obtain ⟨hnsrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwfE) hleg hnode
    rw [hnsrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun ⊢
    have hf := (body_lift_ok hrun).1
    cases Result.ok_injective hf
    exact ⟨rfl, hwfE.withTerms ht' hu', ⟨hpushFields.2.1, hpushFields.2.2.1, hpushFields.1 ▸ hpre'⟩⟩
  | some binder1 =>
    dsimp only at hrun ⊢
    obtain ⟨v, hv, hrun⟩ := body_bind_lift_ok hrun
    rw [hv, bind_ok]
    obtain ⟨⟨i1, t'⟩, _, hnode, hrun⟩ := body_bind_ok hrun
    obtain ⟨hnsrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwfE) hleg hnode
    rw [hnsrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun ⊢
    have hf := (body_lift_ok hrun).1
    cases Result.ok_injective hf
    exact ⟨rfl,
      { storeWF := ht'.storeWF
        termLevelsWF := ht'.levelsWF
        termLevelMapFlat := hu' ▸ hwfE.termLevelMapFlat
        hintHeadsFlat := ht'.hints.heads
        hintPrevFlat := ht'.hints.previous
        namesWF := hwfE.namesWF
        declsFlat := hwfE.declsFlat
        nameMapFlat := hwfE.nameMapFlat
        storeLevelsWF := hwfE.storeLevelsWF
        storeLevelMapFlat := hwfE.storeLevelMapFlat },
      ⟨hpushFields.2.1, hpushFields.2.2.1, hpushFields.1 ▸ hpre'⟩⟩

private def FlatBindChoiceOK (ck : check.Checker) :
    Sum Unit (U32 × check.Checker) → Prop
  | .inl _ => True
  | .inr (_, ck') => EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en

/-- Row-T transfer for `check.Checker.bind` under `EvalTransferWF`. -/
theorem checker_bind_transfer : CheckerBindTransferSpec := by
  intro own used ck ck' vars body lam out hwf hleg hrun
  have pre : TermsFlatWF ck.en.t := TermsFlatWF.of_evalTransferWF hwf
  rw [Twin.Body.Kernel.check.Checker.bind.eq_body] at hrun
  rw [check.Checker.bind.eq_def]
  obtain ⟨first, getFirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨last, getLast, hrun⟩ := body_bind_lift_ok hrun
  rw [getFirst, bind_ok, getLast, bind_ok]
  obtain ⟨choice, _, select, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preSelect⟩ := body_prefix _ _ select
  refine sourceBindInv (a := choice) (P := FlatBindChoiceOK ck) ?_ ?_
  · cases first with
    | none =>
      have finish := (body_lift_ok select).1
      cases Result.ok_injective finish
      exact ⟨rfl, trivial⟩
    | some first =>
      dsimp only at select ⊢
      obtain ⟨fast, _, build, wrap⟩ := body_bind_ok select
      refine sourceBindInv (a := fast) (P := FlatBindChoiceOK ck) ?_ ?_
      · cases last with
        | none =>
          have finish := (body_lift_ok build).1
          cases Result.ok_injective finish
          exact ⟨rfl, trivial⟩
        | some last =>
          dsimp only at build ⊢
          obtain ⟨yes, _, test, build⟩ := body_bind_ok build
          rw [checker_consecutive_flat_src pre.storeWF hleg test, bind_ok]
          by_cases contiguous : yes = true
          · rw [ite_eq_left contiguous]
            replace build := (body_dite_pos contiguous).symm.trans build
            obtain ⟨_, before⟩ := body_prefix _ _ test
            replace hleg := allReplies_suffix (before ▸ hleg)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [checker_free_flat_src pre.storeWF hleg read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace hleg := allReplies_suffix (before ▸ hleg)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [checker_free_flat_src pre.storeWF hleg read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace hleg := allReplies_suffix (before ▸ hleg)
            obtain ⟨⟨_, _⟩, _, abstractRange, build⟩ := body_bind_ok build
            have ⟨source, opened, hu1, hpre1⟩ := terms_abstract_range_flat_src pre hleg abstractRange
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            obtain ⟨_, before⟩ := body_prefix _ _ abstractRange
            replace hleg := allReplies_suffix (before ▸ hleg)
            iterate 3
              obtain ⟨_, lifted, build⟩ := body_bind_lift_ok build
              rw [lifted, bind_ok]
            obtain ⟨⟨tFin, resFin⟩, _, runLoop, build⟩ := body_bind_ok build
            have ⟨source, post, hu2, hpre2⟩ := checker_bind_loop0_flat_src opened hleg runLoop
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            have finish := (body_lift_ok build).1
            cases Result.ok_injective finish
            exact ⟨rfl, hwf.withTerms post (hu2.trans hu1), ⟨rfl, rfl, TermsPrefix.trans hpre1 hpre2⟩⟩
          · rw [ite_eq_right contiguous]
            have finish := (body_lift_ok ((body_dite_neg contiguous).symm.trans build)).1
            cases Result.ok_injective finish
            exact ⟨rfl, trivial⟩
      · intro buildOK
        cases fast <;> dsimp only at wrap ⊢
        all_goals
          have finish := (body_lift_ok wrap).1
          cases Result.ok_injective finish
          exact ⟨rfl, buildOK⟩
  · intro choiceOK
    cases choice with
    | inr ready =>
      have finish := (body_lift_ok hrun).1
      cases Result.ok_injective finish
      exact ⟨rfl, choiceOK⟩
    | inl empty =>
      dsimp only at hrun ⊢
      have hleg := allReplies_suffix (preSelect ▸ hleg)
      iterate 2
        obtain ⟨_, lifted, hrun⟩ := body_bind_lift_ok hrun
        rw [lifted, bind_ok]
      obtain ⟨⟨tFin, resFin⟩, _, runLoop, hrun⟩ := body_bind_ok hrun
      have ⟨source, post, hu, hpre⟩ := checker_bind_loop1_flat_src pre hleg runLoop
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      have finish := (body_lift_ok hrun).1
      cases Result.ok_injective finish
      exact ⟨rfl, hwf.withTerms post hu, ⟨rfl, rfl, hpre⟩⟩

end Layered.Stateful.EvalPollSim
