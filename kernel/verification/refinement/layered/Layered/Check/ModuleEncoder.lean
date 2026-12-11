import Layered.Check.ModuleCodec
import Layered.Check.ModuleArtifactReady

/-! # Declaration operands at the section encoder -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val)

namespace Layered.Check.ModuleCodec

private noncomputable abbrev encoderGet {α : Type}
    (m : std.collections.hash.map.HashMap U32 α rustc_hash.FxBuildHasher alloc.alloc.Global)
    (key : U32) : Result (Option α) :=
  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m key

/-- A previously assigned declaration operand keeps its reference without advancing the encoder. -/
theorem encoder_declaration_hit {e e' : parse.artifact.arena.Encoder} {key : U32}
    {ref old : parse.artifact.wire.Row}
    (seen : encoderGet e.declarations key = Result.ok (some old))
    (h : e.declaration key = Result.ok (.Ok ref, e')) :
    ref = old ∧ e' = e := by
  unfold parse.artifact.arena.Encoder.declaration at h
  unfold encoderGet at seen
  rw [seen, bind_ok] at h
  obtain ⟨hRef, state⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨(core.result.Result.Ok.inj hRef).symm, state.symm⟩

/-- A new section reference uses the exact declaration row of a dependency. A new sparse slot
appends that dependency, and an existing sparse slot retains the installed list. -/
theorem encoder_section_declaration_miss {e e' : parse.artifact.arena.Encoder} {key : U32}
    {ref : parse.artifact.wire.Row} (miss : encoderGet e.declarations key = Result.ok none)
    (sectionMode : e.addresses = none)
    (h : e.declaration key = Result.ok (.Ok ref, e')) :
    ∃ dep installed, parse.artifact.imported_declaration e.input e.module key =
      Result.ok (some (dep, ref.index, installed)) ∧
      (encoderGet e.import_slots dep = Result.ok (some ref.slot) ∧ e'.imported = e.imported ∨
        encoderGet e.import_slots dep = Result.ok none ∧
        parse.artifact.wire.index32 e.imported.len = Result.ok (.Ok ref.slot) ∧
        e'.imported.val = e.imported.val ++ [installed]) ∧
      e' = { e with declarations := e'.declarations, imported := e'.imported, import_slots := e'.import_slots } := by
  unfold parse.artifact.arena.Encoder.declaration at h
  unfold encoderGet at miss
  rw [miss, bind_ok, sectionMode] at h
  obtain ⟨depResult, hDep, h⟩ := bind_eq_ok h
  cases depResult with
  | none =>
    simp only [core.option.Option.ok_or, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some depResult =>
    obtain ⟨dep, index, installed⟩ := depResult
    simp only [core.option.Option.ok_or, bind_ok] at h
    obtain ⟨slot, hSlot, h⟩ := bind_eq_ok h
    cases slot with
    | some slot =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨hRef, hState⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hRef
      cases hState
      exact ⟨dep, installed, hDep, .inl ⟨hSlot, rfl⟩, by rw [sectionMode]⟩
    | none =>
      obtain ⟨ordinal, hOrdinal, h⟩ := bind_eq_ok h
      cases ordinal with
      | Err _ => cases Result.ok_injective h
      | Ok slot =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
        obtain ⟨imports, hImports, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨hRef, hState⟩ := Prod.mk.inj (Result.ok_injective h)
        cases core.result.Result.Ok.inj hRef
        cases hState
        exact ⟨dep, installed, hDep, .inr ⟨hSlot, hOrdinal, vec_push_val hImports⟩, by rw [sectionMode]⟩

/-- Section declaration operands leave the three syntax tables and source input unchanged. -/
theorem encoder_section_declaration_frame {e e' : parse.artifact.arena.Encoder} {key : U32}
    {ref : parse.artifact.wire.Row} (sectionMode : e.addresses = none)
    (call : e.declaration key = Result.ok (.Ok ref, e')) :
    e' = { e with
      declarations := e'.declarations, imported := e'.imported, import_slots := e'.import_slots } := by
  have observed := call
  unfold parse.artifact.arena.Encoder.declaration at observed
  obtain ⟨hit, selected, _⟩ := bind_eq_ok observed
  cases hit with
  | none =>
    obtain ⟨_, _, _, _, frame⟩ := encoder_section_declaration_miss selected sectionMode call
    exact frame
  | some old =>
    obtain ⟨_, rfl⟩ := encoder_declaration_hit selected call
    rfl

/-- Each sparse entry added by a declaration operand is the installed
dependency selected by that operand in the encoder module's import closure. -/
theorem encoder_section_sparse_entries {e e' : parse.artifact.arena.Encoder} {key : U32}
    {ref : parse.artifact.wire.Row} (sectionMode : e.addresses = none)
    (call : e.declaration key = Result.ok (.Ok ref, e')) :
    e'.module = e.module ∧
    ∀ entry ∈ e'.imported.val, entry ∈ e.imported.val ∨
      ∃ dependency, parse.views.Input.artifact_imports e.input e.module dependency = Result.ok true ∧
        moduleMapGet e.input.views.artifacts dependency = Result.ok (some entry) := by
  have frame := encoder_section_declaration_frame sectionMode call
  refine ⟨congrArg (·.module) frame, ?_⟩
  have observed := call
  unfold parse.artifact.arena.Encoder.declaration at observed
  obtain ⟨hit, selected, _⟩ := bind_eq_ok observed
  cases hit with
  | none =>
    obtain ⟨dep, installed, matched, reused | added, _⟩ :=
      encoder_section_declaration_miss selected sectionMode call
    · rw [reused.2]
      exact fun _ found => .inl found
    · intro entry found
      rw [added.2.2] at found
      rcases List.mem_append.mp found with before | new
      · exact .inl before
      · obtain rfl := List.mem_singleton.mp new
        obtain ⟨_, _, _, imports, registered, _⟩ := imported_declaration_fields matched
        exact .inr ⟨dep, imports, registered⟩
  | some old =>
    obtain ⟨_, rfl⟩ := encoder_declaration_hit selected call
    exact fun _ found => .inl found

end Layered.Check.ModuleCodec
