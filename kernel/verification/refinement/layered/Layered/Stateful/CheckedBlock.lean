import Layered.Stateful.DeclareInstallP
import Layered.Stateful.EvalPollSimInductive
import Layered.Stateful.InductiveFrontP
import Layered.Stateful.PackedPhys
import Layered.Check.AddTyped
import Layered.Check.AddTypedRecords
import LeapRefinement.Transfer.Twin.InductiveHeader
import LeapRefinement.Transfer.Twin.InductiveInstall

/-!
# The checked inductive block without the idle views (m3-inductive §1.8)

`inductive::add_typed` writes none of `views`, `root`, `root_view` and `transaction`. The checker proof is stated once,
over the generated run of `add_typed`, from an input that admits both storage representations and takes the reads of
the views as premises. `inductive_add_typed_runP` is its specialization under `Rep`, through `BlockInputNeutral.of_rep`.
The module declaration's generated run consumes it under `RepM`, through `BlockInputNeutral.of_repM`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Accessors
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-- The lowered input differs from the entry only in its terms, so the block frame from the lowered input is one from
the entry. -/
private theorem BlockFrame.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockFrame s₁ s') : BlockFrame s s' := by
  rw [shape] at h
  exact h

private theorem BlockMarksKept.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockMarksKept s₁ s') : BlockMarksKept s s' := by
  rw [shape] at h
  exact h

private theorem NeutralFailCore.of_lowered {s s₁ s' : parse.Input} {g : RepGhost} {rows : List Model.Row}
    (shape : s₁ = { s with t := s₁.t }) (grow : ArenasExtend s s₁) (h : NeutralFailCore s₁ s' g rows) :
    NeutralFailCore s s' g rows :=
  ⟨h.unpoisoned, grow.trans h.grow, h.table, h.caches, h.marks, BlockMarksKept.of_lowered shape h.kept,
    BlockFrame.of_lowered shape h.frame⟩

/-- Consecutive failed cores compose. -/
private theorem NeutralFailCore.trans {s a b : parse.Input} {g : RepGhost} {rows : List Model.Row}
    (h₁ : NeutralFailCore s a g rows) (h₂ : NeutralFailCore a b g rows) : NeutralFailCore s b g rows :=
  ⟨h₂.unpoisoned, h₁.grow.trans h₂.grow, h₂.table, h₂.caches, h₂.marks,
    ⟨h₂.kept.1.trans h₁.kept.1, h₂.kept.2.trans h₁.kept.2⟩,
    ⟨h₂.frame.1.trans h₁.frame.1, h₂.frame.2.1.trans h₁.frame.2.1, h₂.frame.2.2.1.trans h₁.frame.2.2.1,
      h₂.frame.2.2.2.1.trans h₁.frame.2.2.2.1, h₂.frame.2.2.2.2.trans h₁.frame.2.2.2.2⟩⟩

/-- Writing the package verdicts back keeps the failed core and the packed frame. -/
private theorem NeutralFailCore.packageVerdicts {s a : parse.Input} {g : RepGhost} {rows : List Model.Row} {pv}
    (h : NeutralFailCore s a g rows) : NeutralFailCore s { a with package_verdicts := pv } g rows :=
  ⟨h.unpoisoned, h.grow.trans arenasExtend_of_packageVerdicts,
    let ⟨rows', store, forward⟩ := h.table
    ⟨rows', { store with }, fun r mem => let ⟨n, raw, row, den⟩ := forward r mem; ⟨n, raw, row, den.mono arenasExtend_of_packageVerdicts⟩⟩,
    { h.caches with }, { h.marks with }, h.kept, h.frame⟩

private theorem BlockResolutionWitness.of_lowered {s s₁ out : parse.Input} {rows : U32 → Option env.Decl}
    {b : Model.BlockDecl} {sp : List Model.Name} {rs : List Model.Row} (shape : s₁ = { s with t := s₁.t })
    (declared : ∀ h, Declared s₁ h ↔ Declared s h) (w : BlockResolutionWitness s₁ out rows b sp rs) :
    BlockResolutionWitness s out rows b sp rs := by
  have views : s₁.views = s.views := by rw [shape]
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun hn nm hnm => ?_, fun hn nm hnm => ?_⟩
  · obtain ⟨fixed, spelled, h, den, dec⟩ := w.spelled n hn
    exact ⟨fixed, spelled, h, den, (declared h).mp dec⟩
  · rcases w.deps n hn with mem | ⟨h, den, dec⟩
    · exact .inl mem
    · exact .inr ⟨h, den, (declared h).mp dec⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.natLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.strLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩

/-- m3-inductive §1.7: the records a successful lowering of `block` at `s` builds (`inductive.rs:724-759`). Each type
gives an `Ind` whose declaration is `Signature::into_decl` of its signature, with the block's parameters, the type's
indices, its constructor names in submission order and the names of all the block's types; each constructor, in
submission order, gives a `Ctor` whose declaration is `Signature::into_decl` of its signature, with its type's name
and its position among that type's constructors. `block_header` gives the header and the input `s₁` with the header's
levels interned; `ordered_ctors` orders the constructors by family. -/
structure LoweredBlock (s : parse.Input) (block : declaration.InductiveBlock) (inds : alloc.vec.Vec inductive.Ind)
    (ctors0 ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) (s₁ : parse.Input) : Prop where
  types : List.Forall₂ (fun (tyb : declaration.Inductive) (ind : inductive.Ind) =>
      declaration.Signature.into_decl tyb.signature s .Axiom tyb.unsafe_ false = .ok (.Ok ind.d) ∧
      ind.params.val = block.params.val ∧ ind.indices.val = tyb.indices.val ∧
      ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧ ind.nested.val = 0 ∧
      ind.recursive = false ∧ ind.reflexive = false ∧ ind.all.val = block.types.val.map (·.signature.name))
    block.types.val inds.val
  submitted : List.Forall₂
    (fun (p : declaration.Inductive × Nat × declaration.Constructor) (c : inductive.Ctor) =>
      declaration.Signature.into_decl p.2.2.signature s .Axiom p.2.2.unsafe_ false = .ok (.Ok c.d) ∧
      c.induct = p.1.signature.name ∧ c.index.val = p.2.1 ∧ c.params.val = block.params.val ∧
      c.fields.val = p.2.2.fields.val)
    (block.types.val.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb)) ctors0.val
  header : inductive.block_header s (alloc.vec.Vec.deref inds) = .ok (.Ok header, s₁)
  ordered : inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors0 = .ok (.Ok ctors)

/-- The `Ind` the lowering builds from the type `tyb` at `s`, in a block with `np` parameters whose types are named
`names`. -/
private def LoweredInd (s : parse.Input) (np : U32) (names : List U32) (tyb : declaration.Inductive)
    (ind : inductive.Ind) : Prop :=
  declaration.Signature.into_decl tyb.signature s .Axiom tyb.unsafe_ false = .ok (.Ok ind.d) ∧
    ind.params.val = np.val ∧ ind.indices.val = tyb.indices.val ∧
    ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧ ind.nested.val = 0 ∧
    ind.recursive = false ∧ ind.reflexive = false ∧ ind.all.val = names

/-- The `Ctor` the lowering builds at `s` from the constructor `p.2.2` at position `p.2.1` of the type `p.1`. -/
private def LoweredSubmitted (s : parse.Input) (np : U32)
    (p : declaration.Inductive × Nat × declaration.Constructor) (c : inductive.Ctor) : Prop :=
  declaration.Signature.into_decl p.2.2.signature s .Axiom p.2.2.unsafe_ false = .ok (.Ok c.d) ∧
    c.induct = p.1.signature.name ∧ c.index.val = p.2.1 ∧ c.params.val = np.val ∧ c.fields.val = p.2.2.fields.val

/-- The constructors of `types` in submission order, each with its type and position. -/
private def submittedOf (types : List declaration.Inductive) :
    List (declaration.Inductive × Nat × declaration.Constructor) :=
  types.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb)

/-- The outcome of the generated type loop of `add_typed` at `s` over the remaining `types`, after the records
`inds` and `ctors`: a refusal that leaves the input, or the records of the remaining types with the header
`block_header` gives, and either the refusal of `ordered_ctors` or the generated `check_block` run on a legal suffix
of the cursor `q`. -/
private def LoopOutcome (s : parse.Input) (np : U32) (names : List U32) (types : List declaration.Inductive)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (o : Option InputId)
    (q : Cursor pureSignature) (result : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (s' : parse.Input) : Prop :=
  (∃ err, result = .Err err ∧ s' = s) ∨
  ∃ (indsA : List inductive.Ind) (ctorsA : List inductive.Ctor) (inds' : alloc.vec.Vec inductive.Ind)
    (ctors' : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) (s₁ : parse.Input),
    inds'.val = inds.val ++ indsA ∧ ctors'.val = ctors.val ++ ctorsA ∧
    List.Forall₂ (LoweredInd s np names) types indsA ∧
    List.Forall₂ (LoweredSubmitted s np) (submittedOf types) ctorsA ∧
    inductive.block_header s (alloc.vec.Vec.deref inds') = .ok (.Ok header, s₁) ∧
    ((∃ err, inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors' = .ok (.Err err) ∧
        result = .Err err ∧ s' = s₁) ∨
      ∃ ctorsO q₁, inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors' = .ok (.Ok ctorsO) ∧
        (∃ used, q = used ++ q₁) ∧ AllReplies (LegalReply pureClosures o) q₁ ∧
        bodyAt (Twin.Body.Kernel.inductive.check_block s₁ inds' ctorsO header .Generated) q₁ = .ok (result, s'))

/-- `block_header` returns its input unchanged when it refuses. -/
private theorem block_header_err_input {s s' : parse.Input} {inds : Slice inductive.Ind}
    {err : error_ast.Error error.Diagnostic}
    (call : inductive.block_header s inds = .ok (.Err err, s')) : s' = s := by
  unfold inductive.block_header at call
  obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    exact (Prod.mk.inj (Result.ok_injective call)).2.symm
  · iterate 5 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1

private abbrev TypeLoopArgs :=
  alloc.vec.into_iter.IntoIter declaration.Inductive × parse.Input × U32 × alloc.vec.Vec U32 ×
    alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor

/-- The generated type loop of `add_typed` on a legal cursor: a refusal that leaves the input, or the records of the
remaining types, the header, and the `ordered_ctors` refusal or the `check_block` run on a legal suffix. -/
private theorem add_typed_loop_run {rows : U32 → Option env.Decl} {o : Option InputId}
    {iter : alloc.vec.into_iter.IntoIter declaration.Inductive} {s : parse.Input} {np : U32}
    {names : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {q rest : Cursor pureSignature} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {s' : parse.Input}
    (store : RepStoreCore s rows) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.add_typed_loop0 iter s np names inds ctors).eval
      (Twin.Body.Kernel.inductive.add_typed_loop0 iter s np names inds ctors).entry q = .ok ((result, s'), rest)) :
    LoopOutcome s np names.val iter.val inds ctors o q result s' := by
  rw [Twin.Body.Kernel.inductive.add_typed_loop0.eq_body] at run
  let spec (_ : Unit) (p : TypeLoopArgs) (cursor : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)
      (_ : Cursor pureSignature) : Prop :=
    let (iter, s, np, names, inds, ctors) := p
    RepStoreCore s rows → AllReplies (LegalReply pureClosures o) cursor →
      LoopOutcome s np names.val iter.val inds ctors o cursor out.1 out.2
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, np, names, inds, ctors) q (result, s') rest run
    store legal
  intro _ ⟨iter, s, np, names, inds, ctors⟩ cc ih cursor out tail run store legal
  have wf := store.terms.store.terms.store
  obtain ⟨⟨item, nextIter⟩, iterRun, run⟩ := bind_lift_ok run
  rcases intoIter_next iterRun with ⟨rfl, empty⟩ | ⟨tyb, rfl, order⟩
  · obtain ⟨⟨r, s₁⟩, mid, headerRun, run⟩ := bind_body_ok run
    have header := Leap.Host.Transfer.inductive.block_header_src store.terms.levels.mem store.levelMap legal headerRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ headerRun
    cases r with
    | Err err =>
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      obtain rfl := Result.ok_injective eq
      exact .inl ⟨err, rfl, block_header_err_input header⟩
    | Ok hdr =>
      obtain ⟨r1, orderRun, run⟩ := bind_lift_ok run
      cases r1 with
      | Err err =>
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        obtain rfl := Result.ok_injective eq
        exact .inr ⟨[], [], inds, ctors, hdr, s₁, by simp, by simp, by simp [empty],
          by simp [empty, submittedOf], header, .inl ⟨err, orderRun, rfl, rfl⟩⟩
      | Ok ctorsO =>
        exact .inr ⟨[], [], inds, ctors, hdr, s₁, by simp, by simp, by simp [empty],
          by simp [empty, submittedOf], header,
          .inr ⟨ctorsO, mid, orderRun, ⟨used, rfl⟩, allReplies_suffix legal,
            bodyAt_of (MBody.evalWith_ofBody_ok run)⟩⟩
  · obtain ⟨sl, slRun, run⟩ := bind_lift_ok run
    obtain ⟨m, mapRun, run⟩ := bind_lift_ok run
    obtain ⟨ctorNames, collectRun, run⟩ := bind_lift_ok run
    obtain ⟨decl, mid, declRun, run⟩ := bind_body_ok run
    have lowered := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src store.keys.tables.1 wf.packed.base wf.extra.base
      wf.wide_masks.base wf.free_bounds.base legal declRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ declRun
    have legalMid := allReplies_suffix legal
    cases decl with
    | Err err =>
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      obtain rfl := Result.ok_injective eq
      exact .inl ⟨err, rfl, rfl⟩
    | Ok d =>
      obtain ⟨i3, cast1, run⟩ := bind_lift_ok run
      obtain ⟨i4, cast2, run⟩ := bind_lift_ok run
      obtain ⟨all, cloneRun, run⟩ := bind_lift_ok run
      obtain ⟨inds1, push, run⟩ := bind_lift_ok run
      obtain ⟨ii, intoRun, run⟩ := bind_lift_ok run
      obtain ⟨iter2, enumRun, run⟩ := bind_lift_ok run
      obtain ⟨branch, mid2, ctorRun, run⟩ := bind_body_ok run
      obtain ⟨ctorSrc, used2, rfl⟩ := Leap.Host.Transfer.inductive.add_typed_loop0_loop0_src store.keys.tables.1 wf.packed.base
        wf.extra.base wf.wide_masks.base wf.free_bounds.base legalMid ctorRun
      have legalMid2 := allReplies_suffix legalMid
      simp only [lift] at cast1 cast2
      cases Result.ok_injective cast1
      cases Result.ok_injective cast2
      rw [vec_clone_ok (fun _ => rfl)] at cloneRun
      cases Result.ok_injective cloneRun
      unfold alloc.vec.IntoIteratorVec.into_iter at intoRun
      cases Result.ok_injective intoRun
      simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default] at enumRun
      cases Result.ok_injective enumRun
      unfold core.slice.Slice.iter at slRun
      cases Result.ok_injective slRun
      simp only [core.iter.traits.iterator.Iterator.map.default] at mapRun
      cases Result.ok_injective mapRun
      have namesEq := collect_map_slice (g := fun c : declaration.Constructor => c.signature.name)
        (fun _ _ => ⟨(), rfl⟩) collectRun
      cases branch with
      | inr r =>
        obtain ⟨err, rfl⟩ := add_typed_ctors_err _ _ _ _ _ _ _ _ _ _ _ ctorSrc
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        obtain rfl := Result.ok_injective eq
        exact .inl ⟨err, rfl, rfl⟩
      | inl v1 =>
        obtain ⟨added, addedEq, records⟩ := add_typed_ctors_records _ _ _ _ _ _ _ _ _ _ _ ctorSrc
        have next := ih () (nextIter, s, np, names, inds1, v1) _ _ _ (MBody.evalWith_call_ok run) store legalMid2
        rcases next with refused | ⟨indsA, ctorsA, inds', ctors', hdr, s₁, indsEq, ctorsEq, indRows, ctorRows,
          header, finish⟩
        · exact .inl refused
        rw [order]
        let ind : inductive.Ind :=
          { d := d, params := UScalar.cast .Usize np, indices := UScalar.cast .Usize tyb.indices,
            ctors := ctorNames, nested := 0#usize, recursive := false, reflexive := false, all := names }
        refine .inr ⟨ind :: indsA, added ++ ctorsA, inds', ctors', hdr, s₁, ?_, ?_,
          .cons ⟨lowered, Layered.Terms.cast_usize_val np, Layered.Terms.cast_usize_val tyb.indices,
            by simpa [sliceRest, vec_deref_val] using namesEq, rfl, rfl, rfl, rfl⟩ indRows, ?_, header, ?_⟩
        · rw [indsEq, Layered.Nbe.vec_push push, List.append_assoc]
          rfl
        · rw [ctorsEq, addedEq, List.append_assoc]
        · simp only [submittedOf, List.flatMap_cons] at ctorRows ⊢
          exact List.rel_append (List.forall₂_map_left_iff.mpr (records.imp fun ⟨_, _⟩ _ h => h)) ctorRows
        · rcases finish with refusal | ⟨ctorsO, q₁, orderRun, ⟨used3, rfl⟩, legal₁, check⟩
          · exact .inl refusal
          · exact .inr ⟨ctorsO, q₁, orderRun, ⟨used ++ used2 ++ used3, by simp⟩, legal₁, check⟩

/-- m3-inductive §1.7: interning the header's parameter levels (`block_header`) changes only the terms, and keeps the
neutral block input, the packed storage and the session's physical facts. -/
theorem BlockInputNeutral.param_levels {s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {ps : Slice U32} {levels : alloc.vec.Vec U32} {t : term.Terms}
    (hin : BlockInputNeutral s k g rows) (names : ∀ p ∈ ps.val, p.val < arenaLen s.env.names)
    (call : term.Terms.param_levels s.t ps = .ok (levels, t)) :
    BlockInputNeutral { s with t } k g rows ∧ ArenasExtend s { s with t } ∧ BlockPackedFrame s { s with t } ∧
      (RepPhys s g.rows → RepPhys { s with t } g.rows) := by
  obtain ⟨terms, termNames, termPrefix, -⟩ :=
    terms_param_levels_frame hin.store.terms hin.store.termNames names call
  obtain ⟨scopeEq, -, -, -, -⟩ := (terms_param_levels_steps call).ok
    hin.store.terms.store hin.store.terms.levels hin.store.terms.inst
  have backing := termsParamLevelsBacking call
  have bases := termsParamLevelsPackedBacking call
  have utf8 : StrsUtf8 s.t → StrsUtf8 t := by
    intro valid
    unfold StrsUtf8 at valid ⊢
    rw [scopeEq]
    exact valid
  have grow : ArenasExtend s { s with t } := arenasExtend_terms_of_prefix hin.store.terms terms termPrefix
  have store : RepStoreCore { s with t } g.rows :=
    hin.store.of_terms_growth terms termNames termPrefix backing bases.2.2.2.2.2.2.2.2
  have frame := BlockPackedFrame.of_terms_growth (s := s) hin.store.terms terms termPrefix backing bases utf8
  have envGrow : ∀ {ctx : synthetic.Context}, EnvOK s.t s.env ctx g.rows → EnvOK t s.env ctx g.rows :=
    fun h => h.grow grow.2.2.1 hin.store.terms.store.terms.levelsWF terms.store.terms.levelsWF grow.2.2.2.1
  obtain ⟨caches, jobs⟩ :=
    term_growth_caches_jobs hin.live hin.store.terms terms hin.caches hin.jobs grow
  have live := envGrow hin.live
  refine ⟨{ hin with
      store, live, caches, jobs
      checkers := envGrow hin.checkers
      marks := ⟨hin.marks.holders, hin.marks.savedUndo, hin.marks.journaled, hin.marks.readers,
        hin.marks.transaction, hin.marks.depUndo, hin.marks.outermost⟩
      views := ⟨hin.views.localMap, hin.views.closures⟩
      identity := hin.identity.of_arenasExtend grow
      forward := fun r mem => by
        obtain ⟨h, raw, row, den⟩ := hin.forward r mem
        exact ⟨h, raw, row, den.mono grow⟩
      backward := fun h raw row => by
        obtain ⟨r, mem, den⟩ := hin.backward h raw row
        exact ⟨r, mem, den.mono grow⟩ }, grow, frame, fun phys => ⟨phys.core.of_core_frame store frame,
      phys.partialShape, live⟩⟩

/-- The entry refusing: the input is unchanged and keeps the failed core. -/
private theorem BlockInputNeutral.failCore {s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    (hin : BlockInputNeutral s k g rows) : NeutralFailCore s s g rows :=
  ⟨hin.unpoisoned, ArenasExtend.refl _, ⟨g.rows, hin.store, hin.forward⟩,
    ⟨hin.caches.baseHolder, hin.caches.constant⟩, hin.marks, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- m3-inductive §1.7, §1.8: the lowering of a generated `add_typed` run on a legal cursor. Either it refuses before
`check_block`, with the failed core, or it reaches `check_block` on a legal suffix of the cursor at the lowered input
`s₁`, which differs from `s` only in its terms (the header's universe levels), with the source facts of the lowering
(`LoweredBlock`). -/
theorem add_typed_lowering_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (∃ err, result = .Err err ∧ NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) ∨
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors0 ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (s₁ : parse.Input) (q₁ : Cursor pureSignature),
      (∃ used, q = used ++ q₁) ∧ AllReplies (LegalReply pureClosures o) q₁ ∧
      bodyAt (Twin.Body.Kernel.inductive.check_block s₁ inds ctors header .Generated) q₁ = .ok (result, s') ∧
      LoweredBlock s block inds ctors0 ctors header s₁ ∧
      s₁ = { s with t := s₁.t } ∧ (∀ h, Declared s₁ h ↔ Declared s h) ∧
      BlockInputNeutral s₁ k g rows ∧ ArenasExtend s s₁ ∧ BlockPackedFrame s s₁ ∧
      (RepPhys s g.rows → RepPhys s₁ g.rows) := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.inductive.add_typed.eq_body] at run
  obtain ⟨it, itRun, run⟩ := body_bind_lift_ok run
  obtain ⟨m, mapRun, run⟩ := body_bind_lift_ok run
  obtain ⟨names, namesRun, run⟩ := body_bind_lift_ok run
  obtain ⟨iter, iterRun, run⟩ := body_bind_lift_ok run
  unfold core.slice.Slice.iter at itRun
  cases Result.ok_injective itRun
  simp only [core.iter.traits.iterator.Iterator.map.default] at mapRun
  cases Result.ok_injective mapRun
  have namesEq : names.val = block.types.val.map (·.signature.name) := by
    simpa [sliceRest, vec_deref_val] using collect_map_slice (g := fun t : declaration.Inductive => t.signature.name)
      (fun _ _ => ⟨(), rfl⟩) namesRun
  unfold alloc.vec.IntoIteratorVec.into_iter at iterRun
  cases Result.ok_injective iterRun
  rcases add_typed_loop_run hin.store hq run with ⟨err, rfl, hs⟩ |
    ⟨indsA, ctorsA, inds, ctors0, header, s₁, indsEq, ctorsEq, indRows, ctorRows, headerRun, finish⟩
  · subst s'
    exact .inl ⟨err, rfl, hin.failCore, BlockPackedFrame.refl s, fun phys => ⟨g.rows, phys.core, hin.forward⟩⟩
  have indsVal : inds.val = indsA := by simpa [alloc.vec.Vec.new] using indsEq
  have ctorsVal : ctors0.val = ctorsA := by simpa [alloc.vec.Vec.new] using ctorsEq
  obtain ⟨-, i0, first, -, psEq, levelsRun, shape⟩ := block_header_ok headerRun
  have i0mem : i0 ∈ indsA := by
    rw [← indsVal]
    exact List.mem_of_getElem? (by simpa [vec_deref_val] using first)
  obtain ⟨tyb, -, lowered, -⟩ := HostBridge.forall₂_mem_right indRows i0mem
  obtain ⟨-, -, -, -, -, -, -, hparams, -, -⟩ := into_decl_ok lowered
  have namesBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s.env.names := by
    intro p hp
    rw [psEq, vec_deref_val] at hp
    obtain ⟨_, cell⟩ := hparams p hp
    exact hin.store.keys.tables.1.some_lt cell
  obtain ⟨hin₁, grow, packed, physStep⟩ := BlockInputNeutral.param_levels hin namesBound levelsRun
  rw [← shape] at hin₁ grow packed physStep
  rcases finish with ⟨err, -, rfl, hs⟩ | ⟨ctors, q₁, orderRun, used, legal₁, check⟩
  · subst s'
    exact .inl ⟨err, rfl, NeutralFailCore.of_lowered shape grow hin₁.failCore, packed,
      fun phys => ⟨g.rows, (physStep phys).core, hin₁.forward⟩⟩
  refine .inr ⟨inds, ctors0, ctors, header, s₁, q₁, used, legal₁, check, ⟨?_, ?_, headerRun, orderRun⟩, shape,
    fun h => ?_, hin₁, grow, packed, physStep⟩
  · rw [indsVal]
    exact indRows.imp fun _ _ ⟨a, b, c, d, e, f, g', h'⟩ => ⟨a, b, c, d, e, f, g', h'.trans namesEq⟩
  · rw [ctorsVal]
    exact ctorRows
  · rw [shape]
    exact Iff.rfl

/-- m3-inductive §1.8: the lowered records and the header are well formed at the input with the header's levels. -/
private theorem LoweredBlock.inputsWF {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    (keys : NameKeysOK s₀.env) (terms : TermsPhysOK s₀.t) (termNames : TermNamesIn s₀.t s₀.env.names)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) :
    BlockInputsWF s inds.val ctors.val ∧ BlockHeaderWF s header := by
  obtain ⟨namesEq, i0, first, -, psEq, levelsRun, shape⟩ := block_header_ok lowered.header
  have env : s.env = s₀.env := by rw [shape]
  -- Each type's record and its name bound at the entry.
  have typeOf : ∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val,
      DeclHandlesIn s₀.t ind.d ∧ DeclNamesIn (arenaLen s₀.env.names) ind.d ∧ ind.d.name = tyb.signature.name ∧
      ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧
      ind.all.val = block.types.val.map (·.signature.name) := by
    intro ind mem
    obtain ⟨tyb, tybMem, rel⟩ := HostBridge.forall₂_mem_right lowered.types mem
    obtain ⟨h, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact ⟨tyb, tybMem, h, n, nm, rel.2.2.2.1, rel.2.2.2.2.2.2.2⟩
  have typeName : ∀ tyb ∈ block.types.val, tyb.signature.name.val < arenaLen s₀.env.names := by
    intro tyb mem
    obtain ⟨ind, -, rel⟩ := HostBridge.forall₂_mem_right lowered.types.flip mem
    obtain ⟨-, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact nm ▸ n.1
  have submittedOf : ∀ c ∈ ctors0.val, ∃ tyb ∈ block.types.val,
      DeclHandlesIn s₀.t c.d ∧ DeclNamesIn (arenaLen s₀.env.names) c.d ∧ c.induct = tyb.signature.name := by
    intro c mem
    obtain ⟨p, pMem, rel⟩ := HostBridge.forall₂_mem_right lowered.submitted mem
    obtain ⟨tyb, tybMem, inner⟩ := List.mem_flatMap.mp pMem
    obtain ⟨⟨cb, j⟩, -, rfl⟩ := List.mem_map.mp inner
    obtain ⟨h, n, -, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact ⟨tyb, tybMem, h, n, rel.2.1⟩
  have ctorName : ∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val,
      cb.signature.name.val < arenaLen s₀.env.names := by
    intro tyb tybMem cb cbMem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp cbMem
    have zmem : (cb, j) ∈ tyb.constructors.val.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [hj, hget])
    have pMem : (tyb, j, cb) ∈ block.types.val.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb) :=
      List.mem_flatMap.mpr ⟨tyb, tybMem, List.mem_map.mpr ⟨(cb, j), zmem, rfl⟩⟩
    obtain ⟨c, -, rel⟩ := HostBridge.forall₂_mem_right lowered.submitted.flip pMem
    obtain ⟨-, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact nm ▸ n.1
  -- The header's parameter levels.
  have i0Mem : i0 ∈ inds.val := List.mem_of_getElem? (by simpa [vec_deref_val] using first)
  obtain ⟨-, -, -, i0Names, -⟩ := typeOf i0 i0Mem
  have psBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s₀.env.names := by
    intro p hp
    rw [psEq, vec_deref_val] at hp
    exact i0Names.2.1 p hp
  obtain ⟨terms', -, pre, levelBounds⟩ := terms_param_levels_frame terms termNames psBound levelsRun
  obtain ⟨termLe, levelLe⟩ := terms_prefix_lens terms terms' pre
  refine ⟨⟨fun ind mem => ?_, fun c mem => ?_⟩, ⟨fun n mem => ?_, fun p mem => ?_, fun l mem => levelBounds l mem⟩⟩
  · obtain ⟨tyb, tybMem, h, n, -, ctorsEq, allEq⟩ := typeOf ind mem
    rw [env]
    refine ⟨DeclHandlesIn.grow_bounds termLe levelLe h, n, fun c cm => ?_, fun a am => ?_⟩
    · rw [ctorsEq] at cm
      obtain ⟨cb, cbMem, rfl⟩ := List.mem_map.mp cm
      exact ctorName tyb tybMem cb cbMem
    · rw [allEq] at am
      obtain ⟨tyb', tybMem', rfl⟩ := List.mem_map.mp am
      exact typeName tyb' tybMem'
  · obtain ⟨tyb, tybMem, h, n, induct⟩ := submittedOf c (ordered_ctors_mem lowered.ordered c mem)
    rw [env]
    exact ⟨DeclHandlesIn.grow_bounds termLe levelLe h, n, induct ▸ typeName tyb tybMem⟩
  · rw [namesEq] at mem
    obtain ⟨ind, indMem, rfl⟩ := List.mem_map.mp (by simpa [vec_deref_val] using mem)
    obtain ⟨-, -, -, n, -⟩ := typeOf ind indMem
    rw [env]; exact n.1
  · rw [env]; exact psBound p (by simpa [vec_deref_val] using mem)

/-- m3-inductive §1.7, §2.1: an accepting generated `check_block_with_store` run (`.Generated`) splits into the
actual sub-runs of its stages, on consecutive segments of the cursor, in the order of `inductive.rs:774-819`. The
stage bodies are kept as runs: the front stages, `install_inductive_metadata` and `validate_all` never poll and are
source calls through their transfers, while `generate_nested` reaches the cancellation poll. -/
private theorem check_block_with_store_accepted_runs {s s' : parse.Input} {checks checks' : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {q rest : Cursor pureSignature}
    (hrun : (Twin.Body.Kernel.inductive.check_block_with_store s checks inds ctors header .Generated).eval
      (Twin.Body.Kernel.inductive.check_block_with_store s checks inds ctors header .Generated).entry q =
        .ok ((.Ok (), s', checks'), rest)) :
    ∃ (first : inductive.Ind) (input1 input3 input4 input5 : parse.Input) (used : NameSet)
      (recnames : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize)
      (result : U32) (idx : alloc.vec.Vec U32) (used' : NameSet) (recs : Slice inductive.Rec)
      (q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉ : Cursor pureSignature),
      inds.val[0]? = some first ∧ recs.val = List.nil ∧
      (Twin.Body.Kernel.inductive.check_block_closed s inds.deref ctors.deref .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_closed s inds.deref ctors.deref .Generated).entry q =
          .ok (.Ok (), q₁) ∧
      (Twin.Body.Kernel.inductive.check_block_literals s inds.deref ctors.deref .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_literals s inds.deref ctors.deref .Generated).entry q₁ =
          .ok ((.Ok (), input1), q₂) ∧
      (Twin.Body.Kernel.inductive.reserve_names input1 inds.deref ctors.deref recs).eval
        (Twin.Body.Kernel.inductive.reserve_names input1 inds.deref ctors.deref recs).entry q₂ =
          .ok (.Ok used, q₃) ∧
      inductive.check_ind_metadata inds.deref header.np header.ps.deref header.names.deref first.d.unsafe_ =
        .ok (.Ok ()) ∧
      (Twin.Body.Kernel.inductive.check_ctor_params input1 ctors.deref header.ps.deref header.np header.names.deref
          header.levels.deref first.d.unsafe_).eval
        (Twin.Body.Kernel.inductive.check_ctor_params input1 ctors.deref header.ps.deref header.np header.names.deref
          header.levels.deref first.d.unsafe_).entry q₃ = .ok (.Ok (), q₄) ∧
      (Twin.Body.Kernel.inductive.reject_block_nested_names input1 inds.deref ctors.deref).eval
        (Twin.Body.Kernel.inductive.reject_block_nested_names input1 inds.deref ctors.deref).entry q₄ =
          .ok (.Ok (), q₅) ∧
      (Twin.Body.Kernel.inductive.reserved_recursor_names input1 header.names.deref).eval
        (Twin.Body.Kernel.inductive.reserved_recursor_names input1 header.names.deref).entry q₅ =
          .ok ((recnames, input3), q₆) ∧
      (Twin.Body.Kernel.inductive.check_recursor_names input3 recnames.deref header.names.deref ctors.deref).eval
        (Twin.Body.Kernel.inductive.check_recursor_names input3 recnames.deref header.names.deref ctors.deref).entry
          q₆ = .ok (.Ok (), q₇) ∧
      (Twin.Body.Kernel.inductive.generate_nested input3 checks inds.deref ctors.deref recnames.deref
          .Generated).eval
        (Twin.Body.Kernel.inductive.generate_nested input3 checks inds.deref ctors.deref recnames.deref
          .Generated).entry q₇ =
          .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), input4, checks'), q₈) ∧
      (∀ n, used'.Mem n ↔ used.Mem n ∨ ∃ d ∈ generated.val, d.«name» = n) ∧
      (Twin.Body.Kernel.inductive.install_inductive_metadata input4 inds.deref recursive reflexive nested result
          idx.deref).eval
        (Twin.Body.Kernel.inductive.install_inductive_metadata input4 inds.deref recursive reflexive nested result
          idx.deref).entry q₈ = .ok (input5, q₉) ∧
      (Twin.Body.Kernel.inductive.validate_all input5 used').eval
        (Twin.Body.Kernel.inductive.validate_all input5 used').entry q₉ = .ok ((.Ok (), s'), rest) := by
  rw [Twin.Body.Kernel.inductive.check_block_with_store.eq_body] at hrun
  obtain ⟨rClosed, q₁, closed, hrun⟩ := body_bind_ok hrun
  cases rClosed with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨rLit, input1⟩, q₂, lit, hrun⟩ := body_bind_ok hrun
  cases rLit with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨s4, q₃, front, hrun⟩ := body_bind_ok hrun
  obtain ⟨recs, hrecs, front⟩ := body_bind_lift_ok front
  obtain ⟨rNames, q₃', names, front⟩ := body_bind_ok front
  obtain ⟨hs4, hq₃⟩ := body_lift_ok front
  subst hq₃
  cases rNames with
  | Err _ =>
    cases Result.ok_injective hs4
    obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok used =>
  cases Result.ok_injective hs4
  dsimp only at hrun
  obtain ⟨first, hfirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨rMeta, hmeta, hrun⟩ := body_bind_lift_ok hrun
  cases rMeta with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨rParams, q₄, params, hrun⟩ := body_bind_ok hrun
  cases rParams with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨rNested, q₅, noNested, hrun⟩ := body_bind_ok hrun
  cases rNested with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨recnames, input3⟩, q₆, recRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨rRec, q₇, validRec, hrun⟩ := body_bind_ok hrun
  cases rRec with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨answer, input4, outChecks⟩, q₈, generate, hrun⟩ := body_bind_ok hrun
  cases answer with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok package =>
  obtain ⟨generated, recursive, reflexive, nested, result, idx⟩ := package
  dsimp only at hrun
  obtain ⟨iter, startIter, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨used', extend, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨input5, q₉, install, hrun⟩ := body_bind_ok hrun
  obtain ⟨⟨answer, out⟩, q₁₀, validate, hrun⟩ := body_bind_ok hrun
  obtain ⟨mapped, q₁₁, map, hrun⟩ := body_bind_ok hrun
  obtain ⟨h, hq⟩ := body_lift_ok hrun
  subst hq
  cases Result.ok_injective h
  cases answer with
  | Err _ =>
    obtain ⟨_, _, _, map⟩ := body_bind_ok map
    obtain ⟨h, -⟩ := body_lift_ok map; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨h, hq⟩ := body_lift_ok map
  subst hq
  cases Result.ok_injective h
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at startIter
  cases Result.ok_injective startIter
  refine ⟨first, input1, input3, input4, input5, used, recnames, generated, recursive, reflexive, nested, result,
    idx, used', recs, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, Layered.Check.vec_index_usize_val hfirst, ?_, closed, lit,
    names, hmeta, params, noNested, recRun, validRec, generate, ?_, install, validate⟩
  · unfold lift at hrecs
    cases Result.ok_injective hrecs
    rfl
  · intro n
    have mem (set : NameSet) : set.Mem n ↔ SetMem set n := by
      simp only [NameSet.Mem, SetMem, KernelModel.FiniteMap.lookup, Option.isSome_map,
        List.find?_isSome, decide_eq_true_eq, List.mem_map]
    rw [mem used', mem used]
    have hn := check_block_with_store_loop_mem _ _ _ extend n
    simpa only [sliceRest, List.drop_zero, alloc.vec.Vec.val, List.mem_map] using hn

/-- m3-inductive §1.8, §2.3: a generated `generate_nested` run (`.Generated`) on a legal cursor, from the block stage,
keeps the neutral failed core and the packed storage on every result, cancellation included. On success it also keeps
the cache track, every lookup of the entry table and a row for every former, and bounds the generated rows and levels. -/
theorem generate_nested_run_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, ∀ row ∈ rows, ¬ DenotesName s ind.d.«name» row.name) ∧
      (∀ c ∈ ctors.val, ∀ row ∈ rows, ¬ DenotesName s c.d.«name» row.name) ∧
      (∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName s n row.name))
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((r, s', checks'), rest)) :
    ArenasExtend s s' ∧ NeutralFailCore s₀ s' g rows ∧ BlockPackedFrame s₀ s' ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      CacheTracked s' ∧ (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap s'.env.decls ind.d.«name» = .ok (some x)) ∧
      (∀ n d, g.rows n = some d → lookupDeclInMap s'.env.decls n = .ok (some d)) ∧
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧ ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- m3-inductive §1.8: an accepted legal generated `generate_nested` run on the flat branch (`may_have_nested = false`)
replays to `generateNestedReply deviceReply`, using only the §6.1 stage and store invariants. -/
private theorem generate_nested_accepted_replay_flat {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hflat : inductive.may_have_nested s inds ctors .Generated = .ok false)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), s', checks'), rest)) :
    ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
      generateNestedReply reply s checks inds ctors recnames .Generated =
        .ok (.Ok (generated, recursive, reflexive, nested, result, idx), s', checks') := by
  refine ⟨deviceReply, deviceReply_arcReplyOK, ?_⟩
  rw [generate_nested_eq_deviceReply]
  have hterms : EvalPollSim.TermsFlatWF s.t :=
    ⟨hstage.store.terms.store.terms.store, hstage.store.terms.levels.mem,
      ⟨fun fm h => (by rw [hstage.store.hintBasesUnpacked.1] at h; cases h),
       fun fm h => (by rw [hstage.store.hintBasesUnpacked.2] at h; cases h)⟩⟩
  exact EvalPollSim.inductive_generate_nested_flat_accepted hterms hstage.store.levelMap hstage.store.keys.tables.1
    hstage.store.keys.tables.2.1.base hstage.store.nameIntern hstage.store.declMap hstage.store.nameMap
    hstage.views.localMap hstage.views.closures hstoreLevels hstoreMap hflat hq hrun

/-- m3-inductive §2.2 S0: the recorded input of the package-store split is the block's entry stage, with no rows
declared yet. -/
theorem BlockStageCore.of_split {s taken : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {rowsFn : U32 → Option env.Decl} {checks : nbe.Store}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks) :
    BlockStageCore taken g rows List.nil taken checks := by
  obtain ⟨empty, shape⟩ := hsplit.shape
  have core := hsplit.core
  have sameEnv : taken.env = s.env := hsplit.env_eq
  have sameViews : taken.views = s.views := by rw [shape]
  obtain ⟨rows', store, forward⟩ := core.table
  have rowEq : rows' = g.rows := by
    funext n
    exact Result.ok_injective ((store.envRows.map n).symm.trans
      ((congrArg (fun ev => lookupDeclInMap ev.decls n) sameEnv).trans (hin.store.envRows.map n)))
  subst rowEq
  exact
    { unpoisoned := core.unpoisoned
      arenas := ArenasExtend.refl taken
      store := store
      packed := BlockPackedFrame.refl taken
      forward := forward
      caches := core.caches
      frame := ⟨rfl, rfl, rfl, rfl, rfl⟩
      kept := ⟨rfl, rfl⟩
      marks := core.marks
      views := ⟨fun len => sameViews ▸ hin.views.localMap len,
        fun current => sameViews ▸ hin.views.closures current⟩
      nameMapTotal := sameEnv ▸ hin.nameMapTotal
      spellingRoute := hin.spellingRoute.of_frame sameViews (fun text _ => by rw [sameEnv])
      context := CachedContextOK.congr hin.caches.cached sameEnv (by rw [shape]) (by rw [shape]) sameViews
      checksPhys := hsplit.store }

/-- m3-inductive §2.2 S0: the literal check flips only the string-package flag, so it keeps the stage on both
verdicts. -/
theorem BlockStageCore.check_block_literals {s₀ s s' : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {ds : List env.Decl} {checks : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    BlockStageCore s₀ g rows ds s' checks := by
  obtain ⟨sp, rfl⟩ := check_block_literals_spk hcall
  exact
    { unpoisoned := hstage.unpoisoned
      arenas := hstage.arenas
      store := { hstage.store with }
      packed := { hstage.packed with
        extending := fun img base => let ⟨witness⟩ := hstage.packed.extending img base; ⟨{ witness with }⟩ }
      forward := fun row mem => by
        obtain ⟨h, raw, present, den⟩ := hstage.forward row mem
        exact ⟨h, raw, present, DenotesRow.mono (s := { s with string_package := sp }) (ArenasExtend.refl s) den⟩
      caches := { hstage.caches with }
      frame := hstage.frame
      kept := hstage.kept
      marks := { hstage.marks with }
      views := { hstage.views with }
      nameMapTotal := hstage.nameMapTotal
      spellingRoute := hstage.spellingRoute
      context := { hstage.context with }
      checksPhys := hstage.checksPhys }

private theorem reservedRecursorNamesLoop {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {ds : List env.Decl} {checks : nbe.Store} :
    ∀ (iter : core.slice.iter.Iter U32) (cur : parse.Input) (acc : alloc.vec.Vec U32) out,
      inductive.reserved_recursor_names_loop iter cur acc = .ok out →
      BlockStageCore s₀ g rows ds cur checks → ArenasExtend s cur →
      (∀ n ∈ sliceRest iter, n.val < arenaLen cur.env.names) →
      (∀ n ∈ acc.val, n.val < arenaLen cur.env.names) →
      ArenasExtend s out.2 ∧ BlockStageCore s₀ g rows ds out.2 checks ∧
        ∀ n ∈ out.1.val, n.val < arenaLen out.2.env.names := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter cur acc out run stage grow names accBound
  obtain ⟨⟨next, iter1⟩, step, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  obtain ⟨head, rest⟩ := slice_next_rest step
  cases next with
  | none =>
    cases Result.ok_injective run
    exact ⟨grow, stage, accBound⟩
  | some n =>
    obtain ⟨⟨i, e⟩, intern, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    obtain ⟨acc1, push, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    have parentBound : n.val < arenaLen cur.env.names :=
      names n (List.mem_of_mem_head? head.symm)
    obtain ⟨growStep, store, packed, namesLe, made⟩ :=
      str_name_store_core stage.store parentBound ⟨_, rec_utf8⟩ intern
    have pass : NestedInputNames cur { cur with env := e } :=
      ⟨rfl, reservedRecNameFrame stage.store.keys.tables stage.store.compactNone intern⟩
    refine ih iter1 _ acc1 out run (stage.of_input_names store packed pass growStep) (grow.trans growStep)
      (fun m mem => (names m (sliceRest_tail_mem rest mem)).trans_le namesLe) ?_
    intro m mem
    rw [vec_push_val_phys push, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact (accBound m old).trans_le namesLe
    · exact made

/-- m3-inductive §2.2 S0: interning the reserved recursor names grows only the name tables, keeping the stage and
bounding the returned names. -/
theorem BlockStageCore.reserved_recursor_names {s₀ s s' : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {ds : List env.Decl} {checks : nbe.Store} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hnames : ∀ n ∈ names.val, n.val < arenaLen s.env.names)
    (hcall : inductive.reserved_recursor_names s names = .ok (recnames, s')) :
    ArenasExtend s s' ∧ BlockStageCore s₀ g rows ds s' checks ∧
      ∀ n ∈ recnames.val, n.val < arenaLen s'.env.names := by
  unfold inductive.reserved_recursor_names at hcall
  obtain ⟨iter, start, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at start
  cases Result.ok_injective start
  exact reservedRecursorNamesLoop _ _ _ _ hcall hstage (ArenasExtend.refl s)
    (by simpa only [sliceRest, List.drop_zero] using hnames)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])

/-- m3-inductive §2.2 S0: accepted name reservation leaves the formers and constructors untaken, so no caller row
denotes or holds them. -/
theorem BlockStageCore.reserve_names_fresh {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {checks : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : Slice inductive.Rec}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hcall : inductive.reserve_names s inds ctors recs = .ok (.Ok used)) :
    (∀ ind ∈ inds.val, ∀ row ∈ rows, ¬ DenotesName s ind.d.«name» row.name) ∧
    (∀ c ∈ ctors.val, ∀ row ∈ rows, ¬ DenotesName s c.d.«name» row.name) ∧
    (∀ n d, g.rows n = some d → n ∉ inds.val.map (·.d.«name»)) := by
  obtain ⟨_, untaken, _⟩ := reserve_names_sound hcall
  have absent : ∀ n ∈ blockNames inds.val ctors.val recs.val, g.rows n = none :=
    fun n mem => taken_false_rows hstage.store.envRows (untaken n mem)
  have fresh : ∀ n ∈ blockNames inds.val ctors.val recs.val, ∀ row ∈ rows, ¬ DenotesName s n row.name := by
    intro n mem row rowMem den
    obtain ⟨h, raw, present, rowDen⟩ := hstage.forward row rowMem
    change g.rows h = some raw at present
    have named : DenotesName s h row.name := hstage.store.envRows.names h raw present ▸ rowDen.name
    have same := DenotesName.inj hstage.store.keys den named
    subst same
    rw [absent n mem] at present
    cases present
  refine ⟨fun ind mem => fresh _ (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨ind, mem, rfl⟩))))),
    fun c mem => fresh _ (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨c, mem, rfl⟩))))),
    fun n d present mem => ?_⟩
  rw [absent n (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))] at present
  cases present

/-- m3-inductive §2.2 S0: an accepted recursor-name check leaves the primary recursor names untaken, so no caller row
denotes them. -/
theorem BlockStageCore.check_recursor_names_fresh {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {checks : nbe.Store} {recnames names : Slice U32} {ctors : Slice inductive.Ctor}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hcall : inductive.check_recursor_names s recnames names ctors = .ok (.Ok ())) :
    ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName s n row.name := by
  intro n mem row rowMem den
  have absent := taken_false_rows hstage.store.envRows (check_recursor_names_sound hcall n mem).1
  obtain ⟨h, raw, present, rowDen⟩ := hstage.forward row rowMem
  have named : DenotesName s h row.name := hstage.store.envRows.names h raw present ▸ rowDen.name
  have same := DenotesName.inj hstage.store.keys den named
  subst same
  rw [absent] at present
  cases present

/-- m3-inductive §1.6, §1.8: on every result, cancellation included, the generated `check_block_with_store` run
(`.Generated`) from the recorded input of the split keeps the failed core without the views and the packed storage. -/
private theorem check_block_with_store_run_frame {s taken checked : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.check_block_with_store taken checks inds ctors header .Generated
      body.eval body.entry q = .ok ((result, checked, checks'), rest)) :
    NeutralFailCore taken checked g rows ∧ BlockPackedFrame taken checked := by
  have entry := BlockStageCore.of_split hin hsplit
  have exit {cur : parse.Input} (stage : BlockStageCore taken g rows List.nil cur checks) :
      NeutralFailCore taken cur g rows ∧ BlockPackedFrame taken cur :=
    ⟨stage.neutralFailCore, stage.packed⟩
  have wf0 : BlockInputsWF taken (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val := by
    simpa only [vec_deref_val] using hwf.extend hin.store entry.store hsplit.core.grow
  have headerNames : ∀ n ∈ header.names.val, n.val < arenaLen taken.env.names := by
    intro n mem
    rw [hsplit.env_eq]
    exact hhdr.1 n mem
  dsimp only at hrun
  rw [Twin.Body.Kernel.inductive.check_block_with_store.eq_body] at hrun
  obtain ⟨rClosed, q₁, closed, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₁⟩ := body_prefix _ _ closed
  have hq₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (cut₁ ▸ hq)
  cases rClosed with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit entry
  | Ok _ =>
  obtain ⟨⟨rLit, input1⟩, q₂, lit, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₂⟩ := body_prefix _ _ lit
  have hq₂ : AllReplies (LegalReply pureClosures o) q₂ := allReplies_suffix (cut₂ ▸ hq₁)
  have litSrc := check_block_literals_src entry.store entry.views hq₁ lit
  have stage1 := entry.check_block_literals litSrc
  obtain ⟨sp, litShape⟩ := check_block_literals_spk litSrc
  have env1 : input1.env = taken.env := by rw [litShape]
  cases rLit with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨s4, q₃, front, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, -, front⟩ := body_bind_lift_ok front
  obtain ⟨rNames, q₃', names, front⟩ := body_bind_ok front
  obtain ⟨hs4, hq₃⟩ := body_lift_ok front
  subst hq₃
  obtain ⟨_, cut₃⟩ := body_prefix _ _ names
  have hq₃ := allReplies_suffix (cut₃ ▸ hq₂)
  cases rNames with
  | Err _ =>
    cases Result.ok_injective hs4
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok used =>
  cases Result.ok_injective hs4
  dsimp only at hrun
  have namesSrc := Leap.Host.Transfer.inductive.reserve_names_src stage1.store.declMap
    stage1.store.keys.tables.2.1.base stage1.store.keys.tables.1.base hq₂ names
  obtain ⟨formersFresh, ctorsFresh, baseFresh⟩ := stage1.reserve_names_fresh namesSrc
  obtain ⟨first, hfirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨rMeta, hmeta, hrun⟩ := body_bind_lift_ok hrun
  cases rMeta with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨rParams, q₄, params, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₄⟩ := body_prefix _ _ params
  have hq₄ : AllReplies (LegalReply pureClosures o) q₄ := allReplies_suffix (cut₄ ▸ hq₃)
  cases rParams with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨rNested, q₅, noNested, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₅⟩ := body_prefix _ _ noNested
  have hq₅ : AllReplies (LegalReply pureClosures o) q₅ := allReplies_suffix (cut₅ ▸ hq₄)
  cases rNested with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨⟨recnames, input3⟩, q₆, recRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₆⟩ := body_prefix _ _ recRun
  have hq₆ : AllReplies (LegalReply pureClosures o) q₆ := allReplies_suffix (cut₆ ▸ hq₅)
  have recSrc := Leap.Host.Transfer.inductive.reserved_recursor_names_src stage1.store.keys.tables.1.base
    stage1.store.keys.tables.2.1.base stage1.store.nameIntern stage1.store.nameMap hq₅ recRun
  obtain ⟨grow3, stage3, recBound⟩ := stage1.reserved_recursor_names
    (by intro n mem; rw [env1]; exact headerNames n (by simpa only [vec_deref_val] using mem)) recSrc
  have wf1 := wf0.extend entry.store stage1.store stage1.arenas
  have wf3 := wf1.extend stage1.store stage3.store grow3
  obtain ⟨rRec, q₇, validRec, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₇⟩ := body_prefix _ _ validRec
  have hq₇ : AllReplies (LegalReply pureClosures o) q₇ := allReplies_suffix (cut₇ ▸ hq₆)
  cases rRec with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage3
  | Ok _ =>
  have recOk := Leap.Host.Transfer.inductive.check_recursor_names_src stage3.store.declMap
    stage3.store.keys.tables.2.1.base hq₆ validRec
  have recFresh := stage3.check_recursor_names_fresh recOk
  have formers3 : ∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input3 ind.d.«name» row.name :=
    fun ind mem => fresh_names_extend (formersFresh ind mem) stage1.store.keys ((wf1.1 ind mem).2.1.1) grow3
  have ctors3 : ∀ c ∈ (alloc.vec.Vec.deref ctors).val, ∀ row ∈ rows, ¬ DenotesName input3 c.d.«name» row.name :=
    fun c mem => fresh_names_extend (ctorsFresh c mem) stage1.store.keys ((wf1.2 c mem).2.1.1) grow3
  obtain ⟨⟨answer, input4, outChecks⟩, q₈, generate, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₈⟩ := body_prefix _ _ generate
  have hq₈ : AllReplies (LegalReply pureClosures o) q₈ := allReplies_suffix (cut₈ ▸ hq₇)
  obtain ⟨grow4, core4, packed4, accepted⟩ := generate_nested_run_frame stage3 wf3
    (by simpa only [vec_deref_val] using recBound)
    ⟨formers3, ctors3, by simpa only [vec_deref_val] using recFresh⟩ hq₇ generate
  cases answer with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact ⟨core4, packed4⟩
  | Ok package =>
  obtain ⟨generated, recursive, reflexive, nested, result, idx⟩ := package
  dsimp only at hrun
  obtain ⟨track4, present4, kept4, -, resultBound, idxBound⟩ := accepted _ _ _ _ _ _ rfl
  obtain ⟨_, store4, _⟩ := core4.table
  obtain ⟨iter, startIter, hrun⟩ := body_bind_lift_ok hrun
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at startIter
  cases Result.ok_injective startIter
  obtain ⟨_, -, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨input5, q₉, install, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₉⟩ := body_prefix _ _ install
  have hq₉ : AllReplies (LegalReply pureClosures o) q₉ := allReplies_suffix (cut₉ ▸ hq₈)
  have installSrc := Leap.Host.Transfer.inductive.install_inductive_metadata_src store4.declMap hq₈ install
  have wf4 := wf3.extend stage3.store store4 grow4
  obtain ⟨grow5, core5, packed5⟩ := install_inductive_metadata_core core4 entry.caches entry.store.envRows
    core4.kept.1 core4.grow kept4 baseFresh wf4.1
    resultBound (by simpa only [vec_deref_val] using idxBound)
    (fun ind mem => fresh_names_extend (formers3 ind mem) stage3.store.keys ((wf3.1 ind mem).2.1.1) grow4)
    installSrc
  obtain ⟨_, store5, _⟩ := core5.table
  have track5 := install_inductive_metadata_trackP cacheTracked_trackPred installSrc track4 present4
  have views5 : BlockViewReads input5 := by
    have same : input5.views = taken.views := core5.frame.1
    exact ⟨fun len => same ▸ entry.views.localMap len, fun current => same ▸ entry.views.closures current⟩
  obtain ⟨⟨answer, out⟩, q₁₀, validate, hrun⟩ := body_bind_ok hrun
  have validateSrc := Leap.Host.Transfer.inductive.validate_all_src store5 views5.localMap views5.closures hq₉ validate
  obtain ⟨-, -, core6, packed6⟩ := validate_all_neutral_frame core5 track5 validateSrc
  obtain ⟨mapped, q₁₁, map, hrun⟩ := body_bind_ok hrun
  obtain ⟨h, -⟩ := body_lift_ok hrun
  cases Result.ok_injective h
  exact ⟨core6, packed4.trans (packed5.trans packed6)⟩

/-- m3-inductive §1.6, §1.8: on every result, cancellation included, the generated `check_block` run (`.Generated`)
from the neutral block input keeps the failed core without the views and the packed storage frame. -/
private theorem check_block_run_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (result, s')) :
    NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' := by
  obtain ⟨rest, run0⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.inductive.check_block.eq_body] at run0
  obtain ⟨⟨checks, taken⟩, mid, takeRun, run1⟩ := body_bind_ok run0
  have split := package_store_split_runP (g := g) (modelRows := rows) hin.store hin.unpoisoned hin.forward hin.marks
    ⟨hin.caches.baseHolder, hin.caches.constant⟩ hin.checkers hin.caches.cached hin.caches.declsClosed
    hin.caches.packageHolder hq takeRun
  obtain ⟨used, rfl⟩ := body_prefix _ _ takeRun
  obtain ⟨⟨r, checked, checks'⟩, mid₂, contRun, run2⟩ := body_bind_ok run1
  obtain ⟨cont, contPacked⟩ := check_block_with_store_run_frame hin split hwf hhdr (allReplies_suffix hq) contRun
  obtain ⟨writeback, -⟩ := body_lift_ok run2
  obtain ⟨s₃, returned, eq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok writeback
  cases Result.ok_injective eq
  rw [return_package_verdicts_eq returned]
  exact ⟨(split.core.trans cont).packageVerdicts, split.packed.trans (contPacked.trans { BlockPackedFrame.refl checked with
      extending := fun _ base => let ⟨witness⟩ := base; ⟨{ witness with }⟩ })⟩

/-- m3-inductive §1.4, §1.7, §1.8: a generated `check_block` run (`.Generated`) on a legal cursor, from the neutral
input before and after the lowering, accepts with the checked block or refuses with the failed core without the views,
cancellation included. On acceptance the submitted block denotes the checked model block; a refusal carries no
denotation. Validation (S7) is part of this run. On acceptance the declaration map grows by the installed rows
when it has room (the `mapLen` conjunct), which the module route uses for its declaration count. -/
theorem check_block_neutral_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {s₀ : parse.Input} {block : declaration.InductiveBlock} {ctors0 : alloc.vec.Vec inductive.Ctor}
    (hin₀ : BlockInputNeutral s₀ k g rows) (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) (shape : s = { s₀ with t := s.t })
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s₀ block b ∧
        sp ⊆ Model.spelledNames ∧
        s'.transaction_failed = false ∧
        List.Forall₂ (DenotesRow s') raws rs ∧
        (∀ d ∈ raws, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h)) ∧
        (raws.map (·.«name»)).Nodup ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        StringPackageOK s' ∧ CachedContextOK s' ∧
        ArenasExtend s s' ∧ BlockFrame s s' ∧ BlockMarksReads s' g ∧ BlockMarksKept s s' ∧
        BlockPackedFrame s s' ∧
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r))  := by
  have wf := LoweredBlock.inputsWF hin₀.store.keys hin₀.store.terms hin₀.store.termNames lowered
  obtain ⟨core, packed⟩ := check_block_run_frame hin wf.1 wf.2 hq hrun
  refine ⟨fun accepted => ?_, fun _ _ => ⟨core, packed, fun phys => ?_⟩⟩
  · sorry
  · obtain ⟨rows', store, forward⟩ := core.table
    exact ⟨rows', phys.core.of_core_frame store packed, forward⟩

/-- m3-inductive §1.8: a generated `add_typed` run on a legal cursor, from the neutral input, accepts with the checked
block or refuses with the failed core without the views, cancellation included, from the lowering (`add_typed_lowering_runP`) and the check-block run
(`check_block_neutral_runP`). On a session input (`RepPhys`) the output keeps `RepPhys` on acceptance and `RepPhysFailed` on refusal. On both exits `BlockPackedFrame` gives what
the module caller needs to keep `RepPacked`. -/
theorem inductive_checked_block_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s block b ∧
        sp ⊆ Model.spelledNames ∧
        s'.transaction_failed = false ∧
        List.Forall₂ (DenotesRow s') raws rs ∧
        (∀ d ∈ raws, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h)) ∧
        (raws.map (·.«name»)).Nodup ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        StringPackageOK s' ∧ CachedContextOK s' ∧
        ArenasExtend s s' ∧ BlockFrame s s' ∧ BlockMarksReads s' g ∧ BlockMarksKept s s' ∧
        BlockPackedFrame s s' ∧
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) := by
  rcases add_typed_lowering_runP hin hq hrun with ⟨err, rfl, fail, packed, phys⟩ |
    ⟨inds, ctors0, ctors, header, s₁, q₁, -, hq₁, hrun₁, lowered, shape, declared, hin₁, grow₁, packed₁, phys₁⟩
  · refine ⟨(fun bad => by cases bad), fun e he => ?_⟩
    cases he
    exact ⟨fail, packed, phys⟩
  have post := check_block_neutral_runP hin hin₁ hinv lowered shape hq₁ hrun₁
  have env : s₁.env = s.env := by rw [shape]
  refine ⟨fun accepted => ?_, fun err refused => ?_⟩
  · obtain ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks, cone,
      safeRefs, mentions, witness, store, partialShape, live, caches, jobs, identity, spk, cached, grow, frame,
      reads, kept, packed, count, physKeep⟩ := post.1 accepted
    refine ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks,
      cone, safeRefs, mentions, BlockResolutionWitness.of_lowered shape declared witness, store, partialShape, live,
      caches, jobs, identity, spk, cached, grow₁.trans grow, BlockFrame.of_lowered shape frame, reads,
      BlockMarksKept.of_lowered shape kept, packed₁.trans packed, fun n hn room => count n (by rw [env]; exact hn) room,
      fun p => physKeep (phys₁ p)⟩
  · obtain ⟨fail, packed, phys⟩ := post.2 err refused
    exact ⟨NeutralFailCore.of_lowered shape grow₁ fail, packed₁.trans packed, fun p => phys (phys₁ p)⟩


end Layered.Stateful
