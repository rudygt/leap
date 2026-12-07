import Layered.Session.BlockMeta
import Layered.Session.TermsGrow

/-!
# Validating the block's names

`inductive::validate_all` (`inductive.rs:820-836`) checks, for each name it revisits, the dependencies of its type
and of its recursor rules' right-hand sides, captures the context and validates the row's signature on the terms.
On every outcome it writes only dependency fields, the context fields and grown terms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- A dependency step keeps the recording flag. -/
theorem UndoStep.recording {a b : parse.Input} (h : UndoStep b a) : b.recording_deps = a.recording_deps := by
  obtain ⟨_, _, _, _, e⟩ := h.shape; rw [e]

/-- The rule loop of `validate_all` checks each rule's right-hand side's dependencies. -/
theorem validate_rules_undo (n0 : U32)
    (iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
    (name1 : U32) (decl : alloc.sync.Arc env.Decl) (i i1 i2 i3 : Usize)
    (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 i5 : U32) (v : alloc.vec.Vec U32) (i6 : U32)
    (b1 b2 : Bool) (o : Option (alloc.sync.Arc env.Identity)) :
    ∀ iter (input : parse.Input) s,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o
        = Result.ok s → input.recording_deps = false → UndoStep (litOut s) input := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input s h hrec
  obtain ⟨⟨o1, iter2⟩, _, h⟩ := bind_eq_ok h
  cases o1 with
  | none => cases Result.ok_injective h; exact UndoStep.refl _
  | some rule =>
    obtain ⟨⟨r, input1⟩, hcd, h⟩ := bind_eq_ok h
    have st := check_dependencies_undo hrec hcd
    cases r with
    | Ok _ => exact st.trans (ih _ _ _ h (by rw [st.recording]; exact hrec))
    | Err _ => cases Result.ok_injective h; exact st

/-- One revisited name: its dependency checks, a context capture and its signature's validation. -/
theorem validate_all_loop_step (hArc : ArcGetMutLaw) {U : U32 → Prop} :
    ∀ (iter : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (input : parse.Input) res,
      inductive.validate_all_loop0 iter input = Result.ok res → input.recording_deps = false →
      TrackedFrame U res.2 input := by
  partial_induct inductive.validate_all_loop0
  intro loop ih iter input res h hrec
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact StepFrame.refl _
  | some nm =>
    obtain ⟨m, _, h⟩ := bind_eq_ok h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    obtain ⟨r, _, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact StepFrame.refl _
    | Ok val =>
      obtain ⟨decl, _, h⟩ := bind_eq_ok h
      obtain ⟨d, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, input1⟩, hcd, h⟩ := bind_eq_ok h
      have st1 := check_dependencies_undo hrec hcd
      have f1 : TrackedFrame U input1 input := st1.step cacheTracked_congr
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact f1
      | Ok _ =>
        obtain ⟨d1, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        -- The rules' dependency checks, or none.
        have hS : (∃ input2 iter2, s = .inl (input2, iter2) ∧ UndoStep input2 input1) ∨
            (∃ p, s = .inr p ∧ UndoStep p.2 input1) := by
          split at hs
          · obtain ⟨iter2, _, hs⟩ := bind_eq_ok hs
            obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
            have st := validate_rules_undo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs1
              (by rw [st1.recording]; exact hrec)
            cases s1 with
            | inl i5 => exact .inl ⟨i5, _, (Result.ok_injective hs).symm, st⟩
            | inr p => exact .inr ⟨p, (Result.ok_injective hs).symm, st⟩
          · exact .inl ⟨input1, _, (Result.ok_injective hs).symm, UndoStep.refl _⟩
        rcases hS with ⟨input2, iter2, rfl, st2⟩ | ⟨p, rfl, st2⟩
        · have f2 : TrackedFrame U input2 input := f1.trans (st2.step cacheTracked_congr)
          have hrec2 : input2.recording_deps = false := by rw [st2.recording, st1.recording]; exact hrec
          obtain ⟨⟨ctx, input3⟩, hctx, h⟩ := bind_eq_ok h
          have f3 : TrackedFrame U input3 input := f2.trans (context_step hctx fun T => T.capture hctx)
          have hrec3 : input3.recording_deps = false := by
            obtain ⟨shape, -⟩ := input_context_progress hctx
            rw [shape]; exact hrec2
          obtain ⟨c, _, h⟩ := bind_eq_ok h
          obtain ⟨d2, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨r2, t⟩, hval, h⟩ := bind_eq_ok h
          have f4 : TrackedFrame U { input3 with t } input :=
            f3.trans (StepFrame.ofTerms cacheTracked_congr fun hok hlw hinst hmap =>
              let run := TermsRun.validate hArc hok hlw hinst hval
              ⟨run.store, run.levels, run.inst, run.xN, run.xM, run.xL,
                (show t.u.map.base.flat = input3.t.u.map.base.flat from run.map).trans hmap⟩)
          cases r2 with
          | Ok _ => exact f4.trans (ih _ _ _ h (by exact hrec3))
          | Err _ => cases Result.ok_injective h; exact f4
        · cases Result.ok_injective h; exact f1.trans (st2.step cacheTracked_congr)

/-- `inductive::validate_all` (`inductive.rs:820-836`) outside recording writes only dependency fields, the context
fields and grown terms, on every outcome. -/
theorem validate_all_step (hArc : ArcGetMutLaw) {U : U32 → Prop} {inp inp' : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : inp.recording_deps = false) (h : inductive.validate_all inp used = Result.ok (r, inp')) :
    TrackedFrame U inp' inp := by
  unfold inductive.validate_all at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact validate_all_loop_step hArc _ inp (r, inp') h hrec

end Layered.Session
