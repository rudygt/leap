#!/usr/bin/env python3
"""Regression tests for scripts/RunContracts.lean direct-run and callback extraction.

Run from kernel/verification/refinement on a warm Boat VM:
    python3 scripts/test_run_contracts.py
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REFINEMENT_DIR = HERE.parent

LEAN_TESTS = r'''
import Lean.Util.CollectAxioms
import Layered.Stateful.SaveDeclsBorrow
import Layered.Nbe.Physical.KnotDefs
import Layered.Check.VerdictProvenance

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement

namespace CallbackTests

-- 1. Direct indexed run (top-level Fin binder is a binder, not a callback)
theorem t_direct_indexed (i : Fin 147) (x : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i)
    (q rest : Cursor pureSignature) (out : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)
    (_hrun : (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).eval
      (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).entry q = .ok (out, rest)) :
    True := trivial

-- 2. Indexed callback (quantified index inside forall)
theorem t_indexed_cb
    (_hcb : ∀ (i : Fin 147) (x : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i)
      (q rest : Cursor pureSignature) (out : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i),
      (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).eval
        (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).entry q = .ok (out, rest) → True) :
    True := trivial

-- 3. Indexed callback with unresolved index
theorem t_indexed_unresolved (f : Nat → Fin 147)
    (_hcb : ∀ (n : Nat) (x : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In (f n))
      (q rest : Cursor pureSignature) (out : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out (f n)),
      (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members (f n) x).eval
        (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members (f n) x).entry q = .ok (out, rest) → True) :
    True := trivial

-- 4. hgenRun: forall whose conclusion is `Exists q rest, legal ∧ run`
theorem t_hgenRun
    (_hgenRun : ∀ (s : parse.Input) (checks : nbe.Store)
      (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (recnames : Slice U32),
      ∃ q rest out,
        AllReplies (LegalReply pureClosures none) q ∧
        (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).eval
          (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).entry q = .ok (out, rest)) :
    True := trivial

-- 5. Callback-free composite
theorem t_composite (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (q rest : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).entry q =
      .ok (out, rest)) :
    True := trivial

-- 6. Plain wrapper `def` wrapping a forall over a run
def AuxCallbackDef (s : parse.Input) (cap : inductive.generate_nested.closure_1) : Prop :=
  ∀ q rest out,
    (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
      (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
      .ok (out, rest) → True

theorem t_wrapper_def (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_hw : AuxCallbackDef s cap) : True := trivial

-- 7. Structure-of-propositions field (1 level deep) wrapping a forall over a run
structure AuxCallbackStruct (s : parse.Input) (cap : inductive.generate_nested.closure_1) : Prop where
  trivialField : True
  cbField : AuxCallbackDef s cap

theorem t_struct_field (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_hs : AuxCallbackStruct s cap) : True := trivial

-- 8. Non-callback structure (NativeVerifierRun has a plain Eq field, not a forall)
theorem t_noncb_struct {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : Layered.Check.NativeVerdicts} {n : U32} {owner : Option Leap.EndStatement.InputId} {used : Cursor pureSignature}
    (_h : Layered.Check.NativeVerifierRun t ev ctx vs n out after owner used) : True := trivial

-- 9. Deep conjunction (15 right-nested ∧s inside ∀) with a run at the bottom
theorem t_deep_conj (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q rest out,
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) :
    True := trivial

-- 10. Callback over a Body.bind run (must fail closed as callback-unresolved)
theorem t_body_bind (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q rest out,
      let b := (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).bind
        (fun x => Body.lift (σ := pureSignature) (.ok x))
      b.eval b.entry q = .ok (out, rest) → True) :
    True := trivial

-- 11. Callback over a parameter body (must fail closed as callback-unresolved)
theorem t_param_body (b : Body pureSignature Unit)
    (_h : ∀ q rest out, b.eval b.entry q = .ok (out, rest) → True) :
    True := trivial

-- 12. Callback run with a variable result (not `.ok _`)
theorem t_var_result (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q r,
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q = r → True) :
    True := trivial

-- 13. Callback run under disjunction (`∨`)
theorem t_under_or (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q rest out,
      False ∨
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) :
    True := trivial

-- 14. Top-level existential around a ∀-run
theorem t_top_exists (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∃ (_ : Nat), ∀ q rest out,
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) :
    True := trivial

-- 15. ∀-premise with only source equations (must report nothing)
theorem t_source_eq_only
    (_h : ∀ (s s' : parse.Input) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
      (recs : inductive.BlockRecords) (res : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.check_block_literals s inds ctors recs = .ok (res, s') → True) :
    True := trivial

end CallbackTests
'''

DECLS = [
    "CallbackTests.t_direct_indexed",
    "CallbackTests.t_indexed_cb",
    "CallbackTests.t_indexed_unresolved",
    "Layered.Stateful.with_saved_decls_gen_aux_of_twin",
    "CallbackTests.t_hgenRun",
    "CallbackTests.t_composite",
    "CallbackTests.t_wrapper_def",
    "CallbackTests.t_struct_field",
    "CallbackTests.t_noncb_struct",
    "CallbackTests.t_deep_conj",
    "CallbackTests.t_body_bind",
    "CallbackTests.t_param_body",
    "CallbackTests.t_var_result",
    "CallbackTests.t_under_or",
    "CallbackTests.t_top_exists",
    "CallbackTests.t_source_eq_only",
]


def main():
    with tempfile.TemporaryDirectory(prefix="leap-cb-test-") as td:
        tdp = Path(td)
        probe = tdp / "TestProbe.lean"
        decls_file = tdp / "decls.txt"
        rc_body = "\n".join(
            line for line in (HERE / "RunContracts.lean").read_text().splitlines()
            if not line.startswith("import ")
        )
        probe.write_text(LEAN_TESTS + "\n" + rc_body + "\n")
        decls_file.write_text("\n".join(DECLS) + "\n")
        res = subprocess.run(
            ["lake", "env", "lean", "-DmaxHeartbeats=20000", str(probe)],
            cwd=REFINEMENT_DIR,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            env={**os.environ, "LEAP_RUN_CONTRACT_DECLARATIONS": str(decls_file)},
        )
        if res.returncode != 0:
            print("LEAN FAILED:", res.returncode)
            print(res.stdout)
            sys.exit(1)

    results = {}
    for line in res.stdout.splitlines():
        if line.startswith("CONTRACT\t"):
            name, status, axioms, runs, callbacks = json.loads(line.split("\t", 1)[1])
            results[name] = (status, axioms, runs, callbacks)

    for d in DECLS:
        st, _, runs, cbs = results[d]
        r_preview = runs[0] if runs else None
        c_preview = cbs[0] if cbs else None
        print(f"TEST\t{d}\t{st}\truns={len(runs)}({r_preview})\tcbs={len(cbs)}({c_preview})")

    aux = "Leap.Host.Twin.Body.Kernel.inductive.generate_auxiliary"
    inner = "Leap.Host.Twin.Body.Kernel.inductive.generate_inner"
    saved = "Leap.Host.Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1"

    assert len(results["CallbackTests.t_direct_indexed"][2]) == 147
    assert all(m == "indexed" for _, m in results["CallbackTests.t_direct_indexed"][2])
    assert results["CallbackTests.t_direct_indexed"][3] == []

    assert results["CallbackTests.t_indexed_cb"][2] == []
    assert len(results["CallbackTests.t_indexed_cb"][3]) == 147
    assert all(m == "indexed-callback" for _, m in results["CallbackTests.t_indexed_cb"][3])

    assert results["CallbackTests.t_indexed_unresolved"][2] == []
    assert results["CallbackTests.t_indexed_unresolved"][3] == [
        ["Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members", "indexed-unresolved"]
    ]

    assert results["Layered.Stateful.with_saved_decls_gen_aux_of_twin"][2] == [[saved, "direct"]]
    assert results["Layered.Stateful.with_saved_decls_gen_aux_of_twin"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_hgenRun"][2] == []
    assert results["CallbackTests.t_hgenRun"][3] == [[inner, "callback"]]

    assert results["CallbackTests.t_composite"][2] == [[saved, "direct"]]
    assert results["CallbackTests.t_composite"][3] == []

    assert results["CallbackTests.t_wrapper_def"][2] == []
    assert results["CallbackTests.t_wrapper_def"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_struct_field"][2] == []
    assert results["CallbackTests.t_struct_field"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_noncb_struct"][2] == []
    assert results["CallbackTests.t_noncb_struct"][3] == []

    assert results["CallbackTests.t_deep_conj"][2] == []
    assert results["CallbackTests.t_deep_conj"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_body_bind"][2] == []
    assert results["CallbackTests.t_body_bind"][3] == [
        ["Leap.Host.Occurrence.Body.bind", "callback-unresolved"]
    ]

    assert results["CallbackTests.t_param_body"][2] == []
    assert results["CallbackTests.t_param_body"][3] == [["[anonymous]", "callback-unresolved"]]

    assert results["CallbackTests.t_var_result"][2] == []
    assert results["CallbackTests.t_var_result"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_under_or"][2] == []
    assert results["CallbackTests.t_under_or"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_top_exists"][2] == []
    assert results["CallbackTests.t_top_exists"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_source_eq_only"][2] == []
    assert results["CallbackTests.t_source_eq_only"][3] == []

    print(f"ALL {len(DECLS)} CALLBACK TESTS PASSED!")


if __name__ == "__main__":
    main()
