import Layered.Nbe.Physical.GateCheck
import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.ApplySpine
import Layered.Nbe.Physical.EvalApp

/-!
# Batch A1 Summary & Axiom Verification

Verifies the Batch A1 `Proof.Core` step theorems (`scoped_eval` + closure, `eval`,
`eval_compound`, `eval_let` + loop, `apply_many` + loop, `apply_spine`,
`eval_lam_args` + loop, `eval_app` + `eval_app_loop0..5` + the four inner loops of `eval_app_loop5`)
together with the physical-gate components (`GateCheck`) and standalone `eval_term_spec`, with
clean axioms.
-/

set_option autoImplicit false

namespace Layered.Nbe.Physical

theorem batch_a1_eval_core_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ScopedEvalSpec W
      (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval (Proof.Core.body fs)) ∧
    EvalClosurePackedSpec W
      (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once (Proof.Core.body fs)) ∧
    EvalFnSpec W
      (Proof.Core.eval (Proof.Core.body fs)) ∧
    EvalCompoundSpec W
      (Proof.Core.eval_compound (Proof.Core.body fs)) ∧
    EvalLetLoopSpec W
      (Proof.Core.eval_let_loop (Proof.Core.body fs)) ∧
    EvalLetSpec W
      (Proof.Core.eval_let (Proof.Core.body fs)) ∧
    ApplyManyLoopSpec W
      (Proof.Core.apply_many_loop0 (Proof.Core.body fs)) ∧
    ApplyManySpec W
      (Proof.Core.apply_many (Proof.Core.body fs)) ∧
    ApplySpineSpec W
      (Proof.Core.apply_spine (Proof.Core.body fs)) ∧
    EvalLamArgsLoopSpec W
      (Proof.Core.eval_lam_args_loop0 (Proof.Core.body fs)) ∧
    EvalLamArgsSpec W
      (Proof.Core.eval_lam_args (Proof.Core.body fs)) ∧
    EvalAppSpec W
      (Proof.Core.eval_app (Proof.Core.body fs)) :=
  ⟨scoped_eval_step hc,
   scoped_eval_closure_step hc,
   eval_step hc,
   eval_compound_step hc,
   eval_let_loop_step hc,
   eval_let_step hc,
   apply_many_loop_step hc,
   apply_many_step hc,
   apply_spine_step hc,
   eval_lam_args_loop_step hc,
   eval_lam_args_step hc,
   eval_app_step hc⟩

theorem batch_a1_eval_app_loops_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop0Spec W
      (Proof.Core.eval_app_loop0 (Proof.Core.body fs)) ∧
    EvalAppLoop1Spec W
      (Proof.Core.eval_app_loop1 (Proof.Core.body fs)) ∧
    EvalAppLoop2Spec W
      (Proof.Core.eval_app_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoop3Spec W
      (Proof.Core.eval_app_loop3 (Proof.Core.body fs)) ∧
    EvalAppLoop4Spec W
      (Proof.Core.eval_app_loop4 (Proof.Core.body fs)) ∧
    EvalAppLoop5Spec W
      (Proof.Core.eval_app_loop5 (Proof.Core.body fs)) ∧
    EvalAppLoop5Inner0Spec W
      (Proof.Core.eval_app_loop5_loop0 (Proof.Core.body fs)) ∧
    EvalAppLoop5Inner1Spec W
      (Proof.Core.eval_app_loop5_loop1 (Proof.Core.body fs)) ∧
    EvalAppLoop5Inner2Spec W
      (Proof.Core.eval_app_loop5_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoop5Inner3Spec W
      (Proof.Core.eval_app_loop5_loop3 (Proof.Core.body fs)) :=
  ⟨eval_app_loop0_step hc,
   eval_app_loop1_step hc,
   eval_app_loop2_step hc,
   eval_app_loop3_step hc,
   eval_app_loop4_step hc,
   eval_app_loop5_step hc,
   eval_app_loop5_loop0_step hc,
   eval_app_loop5_loop1_step hc,
   eval_app_loop5_loop2_step hc,
   eval_app_loop5_loop3_step hc⟩

#print axioms CoreContract_admissible
#print axioms physical_gate_six_steps
#print axioms batch_a1_eval_core_steps
#print axioms batch_a1_eval_app_loops_steps
#print axioms eval_term_spec

end Layered.Nbe.Physical
