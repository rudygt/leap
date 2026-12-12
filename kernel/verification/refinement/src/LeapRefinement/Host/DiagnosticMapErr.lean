module

public import Kernel.Funs

@[expose] public section

open Aeneas Aeneas.Std Result Kernel

namespace Leap.Host

theorem mapErrDiag_ok {T : Type} (x : T) (t : term.Terms) :
    core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 (.Ok x) t = ok (.Ok x, t) := by
  simp [core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1, bind_ok]

theorem mapErrDiag_err {T : Type} (e : error_ast.Error error.Diagnostic) (t : term.Terms) :
    core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 (T0 := T) (.Err e) t = (do
      let (e', t') ← error.ErrorDiagnostic.import e t
      pure (.Err e', t')) := by
  simp only [core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1,
    parse.Input.settle_batch.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once,
    Aeneas.Std.bind_assoc]
  congr 1
  funext pair
  rcases pair with ⟨_, _⟩
  simp [bind_ok]
  rfl

end Leap.Host
