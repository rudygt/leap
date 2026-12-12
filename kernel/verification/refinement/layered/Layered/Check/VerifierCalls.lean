import Layered.Check.VerifierStart
import Layered.Check.VerdictProvenance

/-! Ordered dependency authorizations and the operation run by a returning native verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models

namespace Layered.Check

/-- Each named dependency starts with the terms and verdict map returned by its predecessor. -/
inductive DependencyCalls (ev : env.Environment) (ctx : synthetic.Context) (closure : native.Closure) :
    List native.Op → term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop
  | nil {t vs} : DependencyCalls ev ctx closure ([] : List _) t vs t vs
  | cons {dep deps t vs t1 vs1 entry after text d} :
      native.Op.spelling dep = Result.ok text → native.Closure.get closure text = Result.ok (some d) →
      native.authorized t ev ctx vs d = Result.ok (true, t1, vs1) →
      DependencyCalls ev ctx closure deps t1 vs1 entry after →
      DependencyCalls ev ctx closure (dep :: deps) t vs entry after

theorem verify_loop_dependencies {ev ctx declName op closure deps answer out after}
    (i : Usize) (t : term.Terms) (vs : NativeVerdicts)
    (call : native.verify_loop t ev ctx vs declName op closure deps i = Result.ok (.inr (answer, out, after))) :
    ∃ j entry maps, ¬ j < Slice.len deps ∧ DependencyCalls ev ctx closure (deps.val.drop i.val) t vs entry maps ∧
      native.verify_loop entry ev ctx maps declName op closure deps j = Result.ok (.inr (answer, out, after)) := by
  by_cases lt : i < Slice.len deps
  · rw [native.verify_loop.eq_def] at call
    simp only [lt, ↓reduceIte] at call
    obtain ⟨dep, indexed, call⟩ := bind_eq_ok call
    obtain ⟨text, spelled, call⟩ := bind_eq_ok call
    obtain ⟨found, lookup, call⟩ := bind_eq_ok call
    cases found with
    | none => exact nomatch Result.ok_injective call
    | some d =>
      obtain ⟨⟨yes, t1, vs1⟩, authorized, call⟩ := bind_eq_ok call
      cases yes with
      | false => exact nomatch Result.ok_injective call
      | true =>
        simp only [lift, bind_ok] at call
        obtain ⟨bound, value⟩ := slice_index_val indexed
        have step := usize_wrapping_succ_val i bound deps.property
        obtain ⟨j, entry, maps, last, rest, done_⟩ := verify_loop_dependencies _ _ _ call
        refine ⟨j, entry, maps, last, ?_, done_⟩
        rw [List.drop_eq_getElem_cons bound, ← value]
        exact .cons spelled lookup authorized (by simpa only [step] using rest)
  · refine ⟨i, t, vs, lt, ?_, call⟩
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt lt)]
    exact .nil
termination_by deps.val.length - i.val
decreasing_by simp only [step]; omega

/-- A positive verification reaches a safe definition and checks the requested operation on the
terms returned by its last dependency. The checkpoint belongs to those terms. -/
theorem verify_calls {t ev ctx before declName out after}
    (call : native.verify t ev ctx before declName = Result.ok (true, out, after)) :
    ∃ spelling text op d body hints closure deps entry kn nat zero succ mark hb en one built boolean v,
      native.spelling ev declName = Result.ok spelling ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref spelling = Result.ok text ∧ native.Op.of text = Result.ok (some op) ∧
      storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord ev.decls declName = Result.ok (some d) ∧
      d.params.val = [] ∧ d.unsafe_ = false ∧ d.partial = false ∧ d.kind = .Definition body hints ∧
      native.Closure.of t ev declName = Result.ok (some closure) ∧ native.Op.dependencies op = Result.ok deps ∧
      DependencyCalls ev ctx closure deps.val t before entry after ∧
      nbe.Known.new ev ctx = Result.ok kn ∧ kn.nat = some nat ∧ kn.nat_zero = some zero ∧ kn.nat_succ = some succ ∧
      term.Terms.checkpoint entry = Result.ok mark ∧ native.HEARTBEATS = Result.ok hb ∧
      nbe.Engine.without_native entry ev ctx hb native.DEPTH = Result.ok en ∧ term.Terms.succ en.t 0#u32 = Result.ok (one, built) ∧
      native.boolean ev kn = Result.ok boolean ∧
      native.Verifier.op ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ op declName ev closure =
        Result.ok (some (), v) ∧ term.Terms.rewind v.en.t mark = Result.ok out := by
  rw [native.verify.eq_def] at call
  obtain ⟨spelling, spelled, call⟩ := bind_eq_ok call
  obtain ⟨text, deref, call⟩ := bind_eq_ok call
  obtain ⟨selected, parsed, call⟩ := bind_eq_ok call
  cases selected with
  | none => exact nomatch Result.ok_injective call
  | some op =>
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at call
    obtain ⟨row, found, call⟩ := bind_eq_ok call
    cases row with
    | none => exact nomatch Result.ok_injective call
    | some d =>
      simp only [lift, bind_ok, alloc.vec.Vec.is_empty] at call
      split at call <;> try exact nomatch Result.ok_injective call
      next empty =>
        have params : d.params.val = [] := by simpa using empty
        cases safe : d.unsafe_ <;> simp only [safe, Bool.false_eq_true, ↓reduceIte] at call <;>
          try exact nomatch Result.ok_injective call
        cases total : d.partial <;> simp only [total, Bool.false_eq_true, ↓reduceIte] at call <;>
          try exact nomatch Result.ok_injective call
        cases kind : d.kind <;> simp only [kind, bind_ok, Bool.false_eq_true, ↓reduceIte] at call <;>
          try exact nomatch Result.ok_injective call
        rename_i body hints
        obtain ⟨cl, closed, call⟩ := bind_eq_ok call
        cases cl with
        | none => exact nomatch Result.ok_injective call
        | some closure =>
          obtain ⟨deps, dependencies, call⟩ := bind_eq_ok call
          obtain ⟨result, loopCall, call⟩ := bind_eq_ok call
          rcases result with ⟨_, _⟩ | ⟨answer, _, _⟩
          · exact nomatch Result.ok_injective call
          · cases Result.ok_injective call
            obtain ⟨j, entry, maps, last, ordered, finalCall⟩ := verify_loop_dependencies _ _ _ loopCall
            obtain ⟨kn, nat, zero, succ, mark, hb, en, one, built, boolean, r, v, known, hn, hz, hs,
              checkpoint, heartbeats, engine, levelCall, booleanCall, checked, accepted, rewind, rfl⟩ :=
              verify_loop_op_calls last finalCall
            cases r with
            | none => cases accepted
            | some u =>
              cases u
              exact ⟨spelling, text, op, d, body, hints, closure, deps, entry, kn, nat, zero, succ, mark, hb, en,
                one, built, boolean, v, spelled, deref, parsed, found, params, safe, total, kind, closed,
                dependencies, by simpa using ordered, known, hn, hz, hs, checkpoint, heartbeats, engine,
                levelCall, booleanCall, checked, rewind⟩

end Layered.Check
