import Kernel.Funs
import LeapRefinement.Models.Host

/-! # Module opening at the two actual checkpoint binds -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

structure OpenPreflight (inp : parse.Input) (arg : parse.artifact.Module) : Prop where
  ready : parse.transaction.Input.transaction_ready inp = Result.ok (.Ok ())
  inactive : parse.views.Input.in_module inp = Result.ok false
  registered : parse.views.Input.native_module_name inp arg.index = Result.ok (some arg.name)
  owned : parse.views.Input.has_unowned_declarations inp = Result.ok false

/-- Empty import lists return the empty resolved vectors without reading an artifact. -/
theorem resolve_imports_empty {arg : parse.artifact.Module} (input : parse.Input)
    (empty : arg.imports.val = []) :
    arg.resolve_imports input = Result.ok (.Ok
      ⟨alloc.vec.Vec.new (alloc.sync.Arc parse.artifact.Installed), alloc.vec.Vec.new U32⟩) := by
  unfold parse.artifact.Module.resolve_imports parse.artifact.ResolvedImports.new
  have size : (Slice.len arg.imports).val = 0 := by simp only [Slice.len_val, Slice.length, empty, List.length_nil]
  have stop : ¬ (0#usize) < Slice.len arg.imports := by
    change ¬ (0 : Nat) < (Slice.len arg.imports).val
    rw [size]
    exact Nat.not_lt_zero 0
  unfold parse.artifact.ResolvedImports.new_loop
  simp only [stop, ↓reduceIte]
  rfl

structure OpenBinds (before after : parse.Input) (arg : parse.artifact.Module)
    (imports : parse.artifact.ResolvedImports) (pair : parse.artifact.ModuleCheckpoint) where
  preflight : OpenPreflight before arg
  promoted : parse.Input
  marked : parse.Input
  publication : parse.transaction.Input.checkpoint before = Result.ok (.Ok pair.publication, promoted)
  moduleMark : parse.transaction.Input.checkpoint promoted = Result.ok (.Ok pair.module, marked)
  enter : parse.views.Input.enter_module_view marked arg.index arg.name imports.direct.deref
    arg.partial_axioms = Result.ok (.Ok (), after)
  toolchain : pair.toolchain = arg.toolchain

theorem registered_name {arg : parse.artifact.Module} {found : Option Str}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) found (some arg.name) = Result.ok false) :
    found = some arg.name := by
  cases found with
  | none =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  | some text =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqShared.eq,
      Str.Insts.CoreCmpPartialEqStr.eq] at h
    exact congrArg some h

theorem open_module_binds {before after : parse.Input} {arg : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports} {pair : parse.artifact.ModuleCheckpoint}
    (h : parse.artifact.Input.open_module_artifact before arg imports = Result.ok (.Ok pair, after)) :
    Nonempty (OpenBinds before after arg imports pair) := by
  unfold parse.artifact.Input.open_module_artifact at h
  obtain ⟨ready, hReady, h⟩ := bind_eq_ok h
  cases ready with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨active, hActive, h⟩ := bind_eq_ok h
    cases active with
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | false =>
      obtain ⟨found, hFound, h⟩ := bind_eq_ok h
      obtain ⟨differs, hDiffers, h⟩ := bind_eq_ok h
      cases differs with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      | false =>
        have hRegistered := hFound.trans (congrArg Result.ok (registered_name hDiffers))
        obtain ⟨unowned, hUnowned, h⟩ := bind_eq_ok h
        cases unowned with
        | true =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
        | false =>
          obtain ⟨⟨published, promoted⟩, hPublished, h⟩ := bind_eq_ok h
          cases published with
          | Err _ => cases Result.ok_injective h
          | Ok publication =>
            obtain ⟨⟨moduleResult, marked⟩, hMarked, h⟩ := bind_eq_ok h
            cases moduleResult with
            | Err _ =>
              obtain ⟨⟨rollback, _⟩, _, h⟩ := bind_eq_ok h
              cases rollback <;> cases Result.ok_injective h
            | Ok moduleMark =>
              obtain ⟨⟨enterResult, entered⟩, hEnter, h⟩ := bind_eq_ok h
              cases enterResult with
              | Err _ =>
                obtain ⟨⟨rollback, _⟩, _, h⟩ := bind_eq_ok h
                cases rollback <;> cases Result.ok_injective h
              | Ok _ =>
                obtain ⟨hPair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                cases core.result.Result.Ok.inj hPair
                exact ⟨⟨⟨hReady, hActive, hRegistered, hUnowned⟩, promoted, marked,
                  hPublished, hMarked, hEnter, rfl⟩⟩

theorem begin_module_binds {before after : parse.Input} {arg : parse.artifact.Module}
    {pair : parse.artifact.ModuleCheckpoint}
    (h : parse.artifact.Input.begin_module_artifact before arg = Result.ok (.Ok pair, after)) :
    parse.Input.ensure_publishes before = Result.ok (.Ok ()) ∧
    ∃ imports, parse.artifact.Module.resolve_imports arg before = Result.ok (.Ok imports) ∧
      Nonempty (OpenBinds before after arg imports pair) := by
  unfold parse.artifact.Input.begin_module_artifact at h
  obtain ⟨canPublish, hPublish, h⟩ := bind_eq_ok h
  cases canPublish with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨resolved, hResolve, h⟩ := bind_eq_ok h
    cases resolved with
    | Err _ => cases Result.ok_injective h
    | Ok imports => exact ⟨hPublish, imports, hResolve, open_module_binds h⟩

/-- The state-changing operations reached before a module opening refuses. -/
inductive OpenRefusal (before : parse.Input) (arg : parse.artifact.Module) :
    parse.Input → Prop where
  | unchanged : OpenRefusal before arg before
  | publication {error output} :
      parse.transaction.Input.checkpoint before = Result.ok (.Err error, output) →
      OpenRefusal before arg output
  | moduleMark {publication promoted refused error verdict output} :
      parse.transaction.Input.checkpoint before = Result.ok (.Ok publication, promoted) →
      parse.transaction.Input.checkpoint promoted = Result.ok (.Err error, refused) →
      parse.transaction.Input.rollback refused publication = Result.ok (verdict, output) →
      OpenRefusal before arg output
  | enter {publication moduleMark promoted marked refused imports error verdict output} :
      parse.transaction.Input.checkpoint before = Result.ok (.Ok publication, promoted) →
      parse.transaction.Input.checkpoint promoted = Result.ok (.Ok moduleMark, marked) →
      parse.views.Input.enter_module_view marked arg.index arg.name imports arg.partial_axioms =
        Result.ok (.Err error, refused) →
      parse.artifact.Input.rollback_module_artifact refused
        { module := moduleMark, publication := publication, toolchain := arg.toolchain } =
        Result.ok (verdict, output) →
      OpenRefusal before arg output

theorem open_module_refusal {before after : parse.Input} {arg : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports} {error : error_ast.Error error.Diagnostic}
    (call : parse.artifact.Input.open_module_artifact before arg imports = Result.ok (.Err error, after)) :
    OpenRefusal before arg after := by
  unfold parse.artifact.Input.open_module_artifact at call
  obtain ⟨ready, _, call⟩ := bind_eq_ok call
  cases ready with
  | Err _ =>
    cases Result.ok_injective call
    exact .unchanged
  | Ok _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact .unchanged
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .unchanged
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact .unchanged
        · obtain ⟨⟨pub, promoted⟩, pubAt, call⟩ := bind_eq_ok call
          cases pub with
          | Err _ =>
            cases Result.ok_injective call
            exact .publication pubAt
          | Ok pub =>
            obtain ⟨⟨mark, marked⟩, markAt, call⟩ := bind_eq_ok call
            cases mark with
            | Err _ =>
              obtain ⟨⟨rollback, _⟩, undone, call⟩ := bind_eq_ok call
              cases rollback <;> cases Result.ok_injective call <;> exact .moduleMark pubAt markAt undone
            | Ok mark =>
              obtain ⟨⟨entered, _⟩, enterAt, call⟩ := bind_eq_ok call
              cases entered with
              | Ok _ => cases (Prod.mk.inj (Result.ok_injective call)).1
              | Err _ =>
                obtain ⟨⟨rollback, _⟩, undone, call⟩ := bind_eq_ok call
                cases rollback <;> cases Result.ok_injective call <;> exact .enter pubAt markAt enterAt undone

theorem begin_module_refusal {before after : parse.Input} {arg : parse.artifact.Module}
    {error : error_ast.Error error.Diagnostic}
    (call : parse.artifact.Input.begin_module_artifact before arg = Result.ok (.Err error, after)) :
    OpenRefusal before arg after := by
  unfold parse.artifact.Input.begin_module_artifact at call
  obtain ⟨ready, _, call⟩ := bind_eq_ok call
  cases ready with
  | Err _ =>
    cases Result.ok_injective call
    exact .unchanged
  | Ok _ =>
    obtain ⟨resolved, _, call⟩ := bind_eq_ok call
    cases resolved with
    | Err _ =>
      cases Result.ok_injective call
      exact .unchanged
    | Ok _ => exact open_module_refusal call

end Layered.Check
