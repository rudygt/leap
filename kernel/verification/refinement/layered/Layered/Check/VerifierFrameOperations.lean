import Layered.Check.VerifierFrameLoops

/-! Frames of the verifier's methods that run its loops, up to the operation check `op`, each from the
frames of the methods it calls. -/

set_option autoImplicit false
set_option maxErrors 2000
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check.VF

theorem bits_function_schemas {rows Δ} {self out : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.bits_function_schemas self b function values = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_function : Live self function := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.bits_function_schemas
  vrun

theorem decides_bool {rows Δ} {self out : native.Verifier} {l : native.Logic} {eq : Std.U32} {dec_eq_bool : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.decides_bool self l eq dec_eq_bool = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.decides_bool
  vrun

theorem dite_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.dite_schemas self l = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.dite_schemas
  vrun

theorem fix_common {rows Δ} {self out : native.Verifier} {c : native.Closure} {res : Option (native.Logic × native.Fuel × native.Fix)}
    (hv : VS rows Δ self) (call : native.Verifier.fix_common self c = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (∀ x, res = some x → VS rows Δ out) := by
  vstart native.Verifier.fix_common
  vrun

theorem bitwise {rows Δ} {self out : native.Verifier} {op : Std.U32} {env1 : env.Environment} {c : native.Closure} {values : Array Bool 4#usize} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.bitwise self op env1 c values = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.bitwise
  vrun

theorem gcd {rows Δ} {self out : native.Verifier} {op : Std.U32} {env1 : env.Environment} {c : native.Closure} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.gcd self op env1 c = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.gcd
  vrun

theorem decides_le {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {c : native.Closure} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.decides_le self l f c = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.decides_le
  vrun

theorem fuel_recursion {rows Δ} {self out : native.Verifier} {c : native.Closure} {r : native.Recursion} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_recursion self c r = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.fuel_recursion
  vrun

theorem modulo {rows Δ} {self out : native.Verifier} {op : Std.U32} {c : native.Closure} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.modulo self op c = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.modulo
  vrun

theorem op {rows Δ} {self out : native.Verifier} {op : native.Op} {n : Std.U32} {env1 : env.Environment} {c : native.Closure} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.op self op n env1 c = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.op
  vrun

end Layered.Check.VF
