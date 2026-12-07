module

public import LeapRefinement.Host.Generated
public import LeapRefinement.EndStatement.ModuleCalls
public meta import LeapRefinement.Host.Derive

/-! The wrapper cores consume the replies of their actual embedded checkpoint,
flush and rollback calls. -/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel
open Leap.Host Leap.Host.Generated Leap.Refinement.Fixpoint

abbrev checkpointBody (input : parse.Input) :
    Implementation (σ := signature) sourceCall (parse.transaction.Input.checkpoint input) :=
  ⟨(checkpointCore input).core, checkpointCore_factors input⟩

theorem checkpointBody_return {input after : parse.Input}
    {verdict : core.result.Result parse.transaction.Checkpoint KernelError}
    {q rest : Cursor signature}
    (run : (checkpointBody input).core q = Result.ok ((verdict, after), rest)) :
    (∃ error, verdict = .Err error ∧
        (flushCore input).core q = Result.ok ((.Err error, after), rest)) ∨
    (∃ settled mid counter owner ticket tail,
      (flushCore input).core q = Result.ok ((.Ok (), settled), mid) ∧
      parse.transaction.CHECKPOINTS = Result.ok counter ∧
      mid = ⟨.draw_parse_transaction_Input_checkpoint, counter, owner, ticket⟩ :: tail ∧
      (afterFlushBody settled owner).implementation.core tail = Result.ok ((verdict, after), rest)) := by
  change Std.bind ((flushCore input).core q) _ = _ at run
  obtain ⟨⟨⟨flushVerdict, settled⟩, mid⟩, flushed, run⟩ := bind_eq_ok run
  cases flushVerdict with
  | Err error =>
    dsimp only at run
    change (liftCore (Result.ok ((.Err error : core.result.Result parse.transaction.Checkpoint KernelError), settled)) mid) =
      Result.ok ((verdict, after), rest) at run
    simp only [liftCore, bind_ok] at run
    cases Result.ok_injective run
    exact .inl ⟨error, rfl, flushed⟩
  | Ok accepted =>
    cases accepted
    dsimp only at run
    change Std.bind (liftCore parse.transaction.CHECKPOINTS mid) _ = _ at run
    obtain ⟨⟨counter, next⟩, readCounter, run⟩ := bind_eq_ok run
    obtain ⟨_, staticCounter, readCounter⟩ := bind_eq_ok readCounter
    cases Result.ok_injective readCounter
    change Std.bind (takeReply (σ := signature) .draw_parse_transaction_Input_checkpoint counter mid) _ = _ at run
    obtain ⟨⟨owner, tail⟩, readOwner, returned⟩ := bind_eq_ok run
    obtain ⟨ticket, cursorAt⟩ := (takeReply_ok_iff ..).mp readOwner
    exact .inr ⟨settled, mid, counter, owner, ticket, tail, flushed, staticCounter, cursorAt, returned⟩

theorem afterFlushBody_owner {input after : parse.Input} {owner : Option U64}
    {cp : parse.transaction.Checkpoint} {q rest : Cursor signature}
    (call : (afterFlushBody input owner).implementation.core q = Result.ok ((core.result.Result.Ok cp, after), rest)) :
    owner = some cp.owner := by
  change Std.bind (liftCore (core.option.Option.ok_or owner (toStr "checkpoint identities exhausted")) q) _ = _ at call
  cases owner with
  | none =>
    have step : liftCore (σ := signature) (core.option.Option.ok_or (none : Option U64)
        (toStr "checkpoint identities exhausted")) q = Result.ok (.Err (toStr "checkpoint identities exhausted"), q) := by
      simp [liftCore, core.option.Option.ok_or, bind_ok]
    rw [step, bind_ok] at call
    obtain ⟨_, refusal, done_⟩ := bind_eq_ok call
    cases Result.ok_injective done_
    obtain ⟨_, _, refusal⟩ := bind_eq_ok refusal
    cases (Prod.mk.inj (Result.ok_injective refusal)).1
  | some value =>
    have step : liftCore (σ := signature) (core.option.Option.ok_or (some value)
        (toStr "checkpoint identities exhausted")) q = Result.ok (.Ok value, q) := by
      simp [liftCore, core.option.Option.ok_or, bind_ok]
    rw [step, bind_ok] at call
    obtain ⟨⟨t, mid⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨⟨r, env⟩, tail⟩, _, call⟩ := bind_eq_ok call
    cases r with
    | Err err =>
      obtain ⟨_, refused, done_⟩ := bind_eq_ok call
      cases Result.ok_injective refused
      cases Result.ok_injective done_
    | Ok ledger =>
      obtain ⟨⟨status, out⟩, allocate, done_⟩ := bind_eq_ok call
      cases Result.ok_injective done_
      iterate 7 obtain ⟨_, _, allocate⟩ := bind_eq_ok allocate
      cases (Prod.mk.inj (Result.ok_injective allocate)).1
      rfl
/-- A successful checkpoint's draw lies between its flush instructions and its allocation instructions. -/
theorem checkpointBody_owner_between {input after : parse.Input} {cp : parse.transaction.Checkpoint}
    {q rest : Cursor signature} (run : (checkpointBody input).core q = Result.ok ((.Ok cp, after), rest)) :
    ∃ (before afterDraw : Cursor signature) (arg : Generated.Arg .draw_parse_transaction_Input_checkpoint)
      (ticket : Nat), q = before ++ ⟨.draw_parse_transaction_Input_checkpoint, arg, some cp.owner, ticket⟩ ::
        (afterDraw ++ rest) := by
  rcases checkpointBody_return run with ⟨_, impossible, _⟩ |
    ⟨settled, mid, counter, owner, ticket, tail, flush, _, atDraw, allocate⟩
  · cases impossible
  · obtain ⟨before, atFlush, _⟩ := (flushCore input).factors.recover _ _ _ flush
    obtain ⟨afterDraw, atEnd, _⟩ := (afterFlushBody settled owner).implementation.factors.recover _ _ _ allocate
    exact ⟨before, afterDraw, counter, ticket, by rw [atFlush, atDraw, atEnd, afterFlushBody_owner allocate]⟩

def rollbackModuleBody :
    host_impl% signature sourceCall for parse.artifact.Input.rollback_module_artifact := by
  intros
  unfold parse.artifact.Input.rollback_module_artifact
  derive_host_body [parse.transaction.Input.rollback := rollbackCore]

def commitArtifactCheckpointBody :
    host_impl% signature sourceCall for parse.artifact.Input.commit_artifact_checkpoint := by
  intros
  unfold parse.artifact.Input.commit_artifact_checkpoint
  derive_host_body [parse.transaction.Input.commit_checkpoint := commitCore,
    parse.transaction.Input.rollback := rollbackCore]

def openArtifactBody :
    host_impl% signature sourceCall for parse.artifact.Input.open_module_artifact := by
  intros
  unfold parse.artifact.Input.open_module_artifact
  derive_host_body [parse.transaction.Input.checkpoint := checkpointBody,
    parse.transaction.Input.rollback := rollbackCore,
    parse.artifact.Input.rollback_module_artifact := rollbackModuleBody]

def beginArtifactBody :
    host_impl% signature sourceCall for parse.artifact.Input.begin_module_artifact := by
  intros
  unfold parse.artifact.Input.begin_module_artifact
  derive_host_body [parse.artifact.Input.open_module_artifact := openArtifactBody]

private def openArtifactEquation
  (self : parse.Input) (module : parse.artifact.Module)
  (imports : parse.artifact.ResolvedImports) :
  Equation (σ := signature) sourceCall
    (core.result.Result parse.artifact.ModuleCheckpoint KernelError × parse.Input)
  := do
  let r ← parse.transaction.Input.transaction_ready self
  match r with
  | core.result.Result.Ok _ =>
    let b ← parse.views.Input.in_module self
    if b
    then
      let e ←
        core.convert.IntoFrom.into
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
          "kernel artifact entry requires no active module")
      pure (core.result.Result.Err e, self)
    else
      let o ← parse.views.Input.native_module_name self module.index
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) o (some
          module.name)
      if b1
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
            "kernel artifact entry requires its registered module name")
        pure (core.result.Result.Err e, self)
      else
        let b2 ← parse.views.Input.has_unowned_declarations self
        if b2
        then
          let e ←
            core.convert.IntoFrom.into
              error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
              "kernel artifact input contains unowned declarations; import a bootstrap section first")
          pure (core.result.Result.Err e, self)
        else
          let (r1, self1) ← (checkpointBody self).equation
          match r1 with
          | core.result.Result.Ok val =>
            let (r2, self2) ← (checkpointBody self1).equation
            match r2 with
            | core.result.Result.Ok checkpoint =>
              let s := alloc.vec.Vec.deref imports.direct
              let (r3, self3) ←
                parse.views.Input.enter_module_view self2 module.index
                  module.name s module.partial_axioms
              match r3 with
              | core.result.Result.Ok _ =>
                pure (core.result.Result.Ok
                  {
                    module := checkpoint,
                    publication := val,
                    toolchain := module.toolchain
                  }, self3)
              | core.result.Result.Err error1 =>
                let (r4, self4) ←
                  (rollbackModuleBody self3
                    {
                      module := checkpoint,
                      publication := val,
                      toolchain := module.toolchain
                    }).equation
                match r4 with
                | core.result.Result.Ok _ =>
                  pure (core.result.Result.Err error1, self4)
                | core.result.Result.Err e =>
                  pure (core.result.Result.Err e, self4)
            | core.result.Result.Err error1 =>
              let (r3, self3) ← (rollbackCore self2 val).equation
              match r3 with
              | core.result.Result.Ok _ =>
                pure (core.result.Result.Err error1, self3)
              | core.result.Result.Err e =>
                pure (core.result.Result.Err e, self3)
          | core.result.Result.Err e => pure (core.result.Result.Err e, self1)
  | core.result.Result.Err e => pure (core.result.Result.Err e, self)

private theorem liftCore_bind {α β : Type} (f : Result α) (g : α → Result β) :
    liftCore (σ := signature) (Std.bind f g) = bindCore (liftCore f) (fun x => liftCore (g x)) := by
  funext q
  simp only [liftCore, bindCore, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  rfl

private theorem equation_core_bind {α β} (f : Equation (σ := signature) sourceCall α)
    (g : α → Equation (σ := signature) sourceCall β) :
    (f >>= g).core = bindCore f.core (fun a => (g a).core) := rfl

private theorem equation_core_lift {α} (f : Result α) :
    (monadLift f : Equation (σ := signature) sourceCall α).core = liftCore f := rfl

private theorem equation_core_pure {α} (v : α) :
    (pure v : Equation (σ := signature) sourceCall α).core = pureCore v := by
  change liftCore (Result.ok v) = pureCore v
  funext q
  simp only [liftCore, pureCore, bind_ok]

private theorem bindCore_congr_right {α β : Type} {f : Core signature α} {g₁ g₂ : α → Core signature β}
    (h : ∀ x, g₁ x = g₂ x) : bindCore f g₁ = bindCore f g₂ :=
  congrArg (bindCore f) (funext h)

private theorem openArtifactBody_core_eq (input : parse.Input) (arg : parse.artifact.Module)
    (imports : parse.artifact.ResolvedImports) :
    (openArtifactBody input arg imports).core = (openArtifactEquation input arg imports).core := by
  unfold openArtifactBody openArtifactEquation
  simp only [equation_core_bind, equation_core_lift]
  refine bindCore_congr_right fun ready => ?_
  cases ready with
  | Err _ => rfl
  | Ok _ =>
    simp only [equation_core_bind, equation_core_lift]
    refine bindCore_congr_right fun active => ?_
    cases active with
    | true =>
      simp only [↓reduceIte, equation_core_bind, equation_core_lift]
      exact liftCore_bind _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, equation_core_bind, equation_core_lift]
      refine bindCore_congr_right fun found => ?_
      refine bindCore_congr_right fun differs => ?_
      cases differs with
      | true =>
        simp only [↓reduceIte, equation_core_bind, equation_core_lift]
        exact liftCore_bind _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, equation_core_bind, equation_core_lift]
        refine bindCore_congr_right fun unowned => ?_
        cases unowned with
        | true =>
          simp only [↓reduceIte, equation_core_bind, equation_core_lift]
          exact liftCore_bind _ _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, equation_core_bind]
          refine bindCore_congr_right fun ⟨pub, promoted⟩ => ?_
          cases pub with
          | Err _ => rfl
          | Ok pub =>
            simp only [equation_core_bind]
            refine bindCore_congr_right fun ⟨mark, marked⟩ => ?_
            cases mark with
            | Err _ =>
              simp only [equation_core_bind]
              refine bindCore_congr_right fun ⟨rb, restored⟩ => ?_
              cases rb <;> rfl
            | Ok mark =>
              simp only [equation_core_bind, equation_core_lift]
              refine bindCore_congr_right fun ⟨entered, opened⟩ => ?_
              cases entered with
              | Ok _ => rfl
              | Err _ =>
                simp only [equation_core_bind]
                refine bindCore_congr_right fun ⟨rb, restored⟩ => ?_
                cases rb <;> rfl

private theorem equation_pure_return {α : Type} {v x : α} {q rest : Cursor signature}
    (h : (pure v : Equation (σ := signature) sourceCall α).core q = Result.ok (x, rest)) :
    (v, q) = (x, rest) := by
  change liftCore (Result.ok v) q = Result.ok (x, rest) at h
  simp only [liftCore, bind_ok] at h
  exact Result.ok_injective h

private theorem lift_bind_return {α β : Type} {f : Result α} {g : α → Core signature β}
    {q rest : Cursor signature} {value : β}
    (run : bindCore (liftCore f) g q = Result.ok (value, rest)) :
    ∃ a, f = Result.ok a ∧ g a q = Result.ok (value, rest) := by
  obtain ⟨⟨a, mid⟩, lifted, continued⟩ := bind_eq_ok run
  obtain ⟨_, value, lifted⟩ := bind_eq_ok lifted
  cases Result.ok_injective lifted
  exact ⟨a, value, continued⟩

theorem openArtifactBody_success {input after : parse.Input} {arg : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports} {pair : parse.artifact.ModuleCheckpoint}
    {q rest : Cursor signature}
    (run : (openArtifactBody input arg imports).core q = Result.ok ((.Ok pair, after), rest)) :
    ∃ promoted marked publicationRest,
      (checkpointBody input).core q = Result.ok ((.Ok pair.publication, promoted), publicationRest) ∧
      (checkpointBody promoted).core publicationRest = Result.ok ((.Ok pair.module, marked), rest) ∧
      parse.views.Input.enter_module_view marked arg.index arg.name imports.direct.deref arg.partial_axioms =
        Result.ok (.Ok (), after) ∧
      pair.toolchain = arg.toolchain := by
  rw [openArtifactBody_core_eq] at run
  unfold openArtifactEquation at run
  simp only [equation_core_bind, equation_core_lift] at run
  obtain ⟨ready, _, run⟩ := lift_bind_return run
  cases ready with
  | Err _ =>
    cases equation_pure_return run
  | Ok _ =>
    simp only [equation_core_bind, equation_core_lift] at run
    obtain ⟨active, _, run⟩ := lift_bind_return run
    cases active with
    | true =>
      simp only [↓reduceIte, equation_core_bind, equation_core_lift] at run
      obtain ⟨_, _, run⟩ := lift_bind_return run
      cases equation_pure_return run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, equation_core_bind, equation_core_lift] at run
      obtain ⟨found, _, run⟩ := lift_bind_return run
      obtain ⟨differs, _, run⟩ := lift_bind_return run
      cases differs with
      | true =>
        simp only [↓reduceIte, equation_core_bind, equation_core_lift] at run
        obtain ⟨_, _, run⟩ := lift_bind_return run
        cases equation_pure_return run
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, equation_core_bind, equation_core_lift] at run
        obtain ⟨unowned, _, run⟩ := lift_bind_return run
        cases unowned with
        | true =>
          simp only [↓reduceIte, equation_core_bind, equation_core_lift] at run
          obtain ⟨_, _, run⟩ := lift_bind_return run
          cases equation_pure_return run
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, equation_core_bind] at run
          obtain ⟨⟨⟨pub, promoted⟩, publicationRest⟩, published, run⟩ := bind_eq_ok run
          cases pub with
          | Err _ =>
            cases equation_pure_return run
          | Ok pub =>
            obtain ⟨⟨⟨mark, marked⟩, moduleRest⟩, allocated, run⟩ := bind_eq_ok run
            cases mark with
            | Err _ =>
              obtain ⟨⟨⟨rollback, _⟩, _⟩, _, run⟩ := bind_eq_ok run
              cases rollback <;> cases equation_pure_return run
            | Ok mark =>
              obtain ⟨⟨entered, opened⟩, entry, run⟩ := lift_bind_return run
              cases entered with
              | Err _ =>
                obtain ⟨⟨⟨rollback, _⟩, _⟩, _, run⟩ := bind_eq_ok run
                cases rollback <;> cases equation_pure_return run
              | Ok _ =>
                simp only [equation_core_pure, pureCore] at run
                obtain ⟨values, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                obtain ⟨result, rfl⟩ := Prod.mk.inj values
                cases core.result.Result.Ok.inj result
                exact ⟨promoted, marked, publicationRest, published, allocated, entry, rfl⟩

private def beginArtifactEquation (input : parse.Input) (arg : parse.artifact.Module) :
    Equation (σ := signature) sourceCall
      (core.result.Result parse.artifact.ModuleCheckpoint KernelError × parse.Input) := do
  let guard ← parse.Input.ensure_publishes input
  match guard with
  | .Err error => pure (.Err error, input)
  | .Ok _ =>
    let resolved ← parse.artifact.Module.resolve_imports arg input
    match resolved with
    | .Err error => pure (.Err error, input)
    | .Ok imports => openArtifactEquation input arg imports

private theorem beginArtifactBody_core_eq (input : parse.Input) (arg : parse.artifact.Module) :
    (beginArtifactBody input arg).core = (beginArtifactEquation input arg).core := by
  unfold beginArtifactBody beginArtifactEquation
  simp only [equation_core_bind, equation_core_lift]
  refine bindCore_congr_right fun guard => ?_
  cases guard with
  | Err _ => rfl
  | Ok _ =>
    simp only [equation_core_bind, equation_core_lift]
    refine bindCore_congr_right fun resolved => ?_
    cases resolved with
    | Err _ => rfl
    | Ok imports => exact openArtifactBody_core_eq input arg imports

/-- A successful public begin enters the module only after both checkpoint
calls have completed, carrying the exact suffix between their bodies. -/
theorem beginArtifactBody_success {input after : parse.Input} {arg : parse.artifact.Module}
    {pair : parse.artifact.ModuleCheckpoint} {q rest : Cursor signature}
    (run : (beginArtifactBody input arg).core q = Result.ok ((.Ok pair, after), rest)) :
    parse.Input.ensure_publishes input = Result.ok (.Ok ()) ∧
    ∃ imports, parse.artifact.Module.resolve_imports arg input = Result.ok (.Ok imports) ∧
      (openArtifactBody input arg imports).core q = Result.ok ((.Ok pair, after), rest) := by
  rw [beginArtifactBody_core_eq] at run
  unfold beginArtifactEquation at run
  simp only [equation_core_bind, equation_core_lift] at run
  obtain ⟨guard, guardAt, run⟩ := lift_bind_return run
  cases guard with
  | Err _ => cases equation_pure_return run
  | Ok u =>
    cases u
    simp only [equation_core_bind, equation_core_lift] at run
    obtain ⟨resolved, importsAt, run⟩ := lift_bind_return run
    cases resolved with
    | Err _ => cases equation_pure_return run
    | Ok imports =>
      rw [← openArtifactBody_core_eq] at run
      exact ⟨guardAt, imports, importsAt, run⟩

def commitHashedBody (H : Type) (dict : parse.artifact.SectionHasher H) :
    host_impl% signature sourceCall for (parse.artifact.Input.commit_hashed_artifact dict) := by
  intros
  unfold parse.artifact.Input.commit_hashed_artifact
  derive_host_body [parse.artifact.Input.rollback_module_artifact := rollbackModuleBody,
    parse.artifact.Input.commit_artifact_checkpoint := commitArtifactCheckpointBody,
    parse.transaction.Input.rollback := rollbackCore]

def importHashedBody (H : Type) (dict : parse.artifact.SectionHasher H) :
    host_impl% signature sourceCall for (parse.artifact.Input.import_hashed_artifact dict) := by
  intros
  unfold parse.artifact.Input.import_hashed_artifact
  derive_host_body [parse.artifact.Input.open_module_artifact := openArtifactBody,
    parse.artifact.Input.commit_artifact_checkpoint := commitArtifactCheckpointBody,
    parse.artifact.Input.rollback_module_artifact := rollbackModuleBody,
    parse.transaction.Input.rollback := rollbackCore]

def commitModuleBody {b : BuildIdentity} (I : ArtifactInterpretation b)
    (input : parse.Input) (pair : parse.artifact.ModuleCheckpoint) (arg : parse.artifact.Module)
    (tag : parse.artifact.manifest.Provenance) :
    Implementation (σ := signature) sourceCall (I.commit input pair arg tag) := by
  unfold ArtifactInterpretation.commit
  derive_host_body [parse.artifact.Input.commit_hashed_artifact := commitHashedBody I.Hasher I.dictionary]

def importModuleBody {b : BuildIdentity} (I : ArtifactInterpretation b)
    (input : parse.Input) (arg : parse.artifact.Module) (bytes : Slice U8) (hash : Array U8 32#usize) :
    Implementation (σ := signature) sourceCall (I.importSection input arg bytes hash) :=
  importHashedBody I.Hasher I.dictionary input arg bytes hash I.hasher

def publicCommitModuleBody :
    host_impl% signature sourceCall for parse.artifact.io.Input.commit_module_artifact := by
  intros
  unfold parse.artifact.io.Input.commit_module_artifact
  derive_host_body [parse.artifact.Input.commit_hashed_artifact :=
    commitHashedBody parse.artifact.io.Blake3 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher]

def publicImportModuleBody :
    host_impl% signature sourceCall for parse.artifact.io.Input.import_module_artifact := by
  intros
  unfold parse.artifact.io.Input.import_module_artifact
  derive_host_body [parse.artifact.Input.import_hashed_artifact :=
    importHashedBody parse.artifact.io.Blake3 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher]

end Leap.EndStatement
