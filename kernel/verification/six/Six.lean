import Layered.Check.FootprintRustBridge
import Layered.Check.Transaction
import Layered.Check.FootprintConsistent
import Layered.Check.KernelConsistent
import LeapRefinement
import ReleaseAudit.Check

set_option linter.unusedVariables false
namespace Layered.Check
section

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

#audit_export nested_transaction_trace :
    ∀ (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {i0 i1 i2 i3 i4 i5 i6 i7 : parse.Input} {cp cq : parse.transaction.Checkpoint} {kn0 kn : nbe.Known}
    (hnew : parse.Input.new threads = Result.ok i0) (hkn0 : nbe.Known.new i0.env i0.context = Result.ok kn0)
    (hc1 : parse.transaction.Input.checkpoint i0 = Result.ok (.Ok cp, i1)) (hb1 : BuilderRun i1 i2)
    (hc2 : parse.transaction.Input.checkpoint i2 = Result.ok (.Ok cq, i3)) (hb2 : BuilderRun i3 i4)
    (hcm : parse.transaction.Input.commit_checkpoint i4 cq = Result.ok (.Ok (), i5)) (hb3 : BuilderRun i5 i6)
    (hrb : parse.transaction.Input.rollback i6 cp = Result.ok (.Ok (), i7))
    (hkn : nbe.Known.new i1.env synthetic.Context.LIVE = Result.ok kn),
    staticWorld i7.t i7.env synthetic.Context.LIVE kn = staticWorld i1.t i1.env synthetic.Context.LIVE kn ∧
      nbe.Known.new i7.env synthetic.Context.LIVE = Result.ok kn ∧
      EnvOK i7.t i7.env synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK i7.env ∧
      StoreOK i7.t.u.levels i7.t.scope ∧ LevelArenaWF i7.t.u.levels ∧ InstOK i7.t ∧
      EnvJournaled i7.env List.nil ∧ i7.transaction = none ∧ i7.transaction_failed = false ∧
      i7.pending.val = [] ∧ i7.pending_batch = none ∧ i7.jobs.val = []

end
section

open CategoryTheory
open Aeneas Aeneas.Std Kernel
open Metalean Metalean.Checker.Value
open Leap.EndStatement hiding World
open Layered.Nbe

#audit_export rust_input_footprint_sound_and_consistent :
    ∀ (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {S₁ : RustRawState}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁)
    (Keep : Occurrence → Bool)
    (hClosed : PreErasureClosed
      (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1 Keep)
    (hSupp' :
      let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1
      let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      PreModeledOn R.pre'),
    let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
      (input_new_rustRawStateInv hnew) tr).1
    let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
    (∀ n occ, R.B'.resolve n = some occ ↔ R.B.resolve n = some occ ∧ Keep occ = true) ∧
    (∀ {n : U32} {occ : Occurrence} {d : DeclInfo},
      S₁.toRawState.W.decl n = some d → S₁.resOcc n = some occ → d.Safe → Keep occ = true →
      ∃ rc' : RoleCoord (ζ := R.ζ'),
        R.B'.resolve n = some occ ∧
        R.B'.coord occ = some rc' ∧
        R.B.resolve n = some occ ∧
        R.B.coord occ = some (roleCoordMapHead R.ι.toHeadRen rc'))


#audit_export footprint_relative_soundness_and_consistency :
    ∀ {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep)
    (m₀ : Env.Model.{0} seed'.E₀')
    (hSupp : PreModeledOn (footprint_structural_restriction tr Keep seed' hClosed).pre'),
    let R := footprint_structural_restriction tr Keep seed' hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![])

end
end Layered.Check
namespace Leap.EndStatement

open Metalean CategoryTheory

#audit_conditional kernel_sound_of_obligations :
  ∀ {b : BuildIdentity} {A : Call → Prop} (obl : OpenObligations true b A), KernelSound b A

#audit_conditional positional_sound_of_obligations :
  ∀ {b : BuildIdentity} {A : Call → Prop} (obl : OpenObligations false b A), PositionalInductiveOnlySound b A

#audit_export Layered.Check.kernel_consistent :
  ∀ {p : RustPrefix} {J : Selection p} {D : WorldFamily p J}
    (_hD : FamilyOK D)
    (h : HistoryCut) (hh : requiredCompletedCuts J h)
    (S : Support) (ext : Extend S)
    (m₀ : Env.Model.{0} (D.diagram.world h (D.coversReq h hh)).seedEnv)
    (_hm : Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ (D.diagram.world h (D.coversReq h hh)).aboveSeed m)),
    (D.diagram.world h (D.coversReq h hh)).E.Con ∧
    ¬ ∃ e : Expr (D.diagram.world h (D.coversReq h hh)).ζ 0 0,
      (D.diagram.world h (D.coversReq h hh)).E[.nil] ⊢ e : Expr.falseTy

end Leap.EndStatement

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let f ← IO.FS.Handle.mk ".lake/build/six.jsonl" .write
  ReleaseAudit.writeContracts env (ReleaseAudit.claimRoots.getState env) f

#print axioms Layered.Check.rust_input_footprint_sound_and_consistent
#print axioms Layered.Check.nested_transaction_trace
#print axioms Layered.Check.footprint_relative_soundness_and_consistency
#print axioms Layered.Check.kernel_consistent
#print axioms Leap.EndStatement.kernel_sound_of_obligations
#print axioms Leap.EndStatement.positional_sound_of_obligations

open Lean Elab Command in
run_cmd do
  let f ← IO.FS.Handle.mk ".lake/build/six-axioms.tsv" .write
  for n in ReleaseAudit.claimRoots.getState (← getEnv) do
    let axs ← liftCoreM (Lean.collectAxioms n)
    for ax in axs.qsort Name.lt do
      f.putStrLn (toString n ++ "\t" ++ toString ax)
  f.flush
