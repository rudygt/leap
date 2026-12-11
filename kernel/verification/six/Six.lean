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
      i7.jobs.val = []

end
section

open CategoryTheory
open Aeneas Aeneas.Std Kernel
open Metalean Metalean.Checker.Value
open Leap.EndStatement hiding World
open Layered.Nbe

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
