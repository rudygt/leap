import Layered.Check.VerifierOpPrimP
import Layered.Check.VerifierFrameMethods

/-! Frames of the verifier's composite methods, each from the frames of the methods it calls. -/

set_option autoImplicit false
set_option maxErrors 2000

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors Leap.Statement

namespace Layered.Check.VFP

private abbrev SchemaFrame (rows : U32 → Option env.Decl) (Δ : Ctx) (self : native.Verifier)
    (body : Body pureSignature (Option Unit × native.Verifier)) : Prop :=
  ∀ {out : native.Verifier} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
    body.eval body.entry q = Result.ok ((res, out), rest) →
    Step self out ∧ (res = some () → VS rows Δ out)

theorem bool_arrow2 {rows Δ} {self out : native.Verifier} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bool_arrow2 self).eval (Twin.Body.Kernel.native.Verifier.bool_arrow2 self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  exact VF.bool_arrow2 hv (Leap.Host.Transfer.native.Verifier.bool_arrow2_src hv.store.terms.store hv.levels.mem legal call).1

theorem eq {rows Δ} {self out : native.Verifier} {eq : Std.U32} {alpha : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.eq self eq alpha x y).eval (Twin.Body.Kernel.native.Verifier.eq self eq alpha x y).entry q = Result.ok ((res, out), rest))
    (h_alpha : Live self alpha := by vlive) (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.eq hv (Leap.Host.Transfer.native.Verifier.eq_src hv.store.terms.store hv.levels.mem legal call).1 h_alpha h_x h_y

theorem impl.nat {rows Δ} {self out : native.Verifier} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.impl.nat self).eval (Twin.Body.Kernel.native.Verifier.impl.nat self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.impl.nat hv (Leap.Host.Transfer.native.Verifier.impl.nat_src hv.store.terms.store hv.levels.mem legal call).1

theorem eq_nat {rows Δ} {self out : native.Verifier} {x : native.Fix} {m : Std.U32} {n : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.eq_nat self x m n).eval (Twin.Body.Kernel.native.Verifier.eq_nat self x m n).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.eq_nat hv (Leap.Host.Transfer.native.Verifier.eq_nat_src hv.store.terms.store hv.levels.mem legal call).1 h_m h_n

theorem typed {rows Δ} {self out : native.Verifier} {ctx : Slice (Std.U32 × Std.U32)} {ty : Std.U32} {e : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.typed self ctx ty e).eval (Twin.Body.Kernel.native.Verifier.typed self ctx ty e).entry q = Result.ok ((res, out), rest))
    (h_ctx : ∀ q ∈ ctx.val, Live self q.2 := by vlive_slice) (h_ty : Live self ty := by vlive) (h_e : Live self e := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.typed.eq_body
  vrunP

theorem app2 {rows Δ} {self out : native.Verifier} {f : Std.U32} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.app2 self f a b).eval (Twin.Body.Kernel.native.Verifier.app2 self f a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.app2 hv (Leap.Host.Transfer.native.Verifier.app2_src hv.store.terms.store hv.levels.mem legal call).1 h_a h_b

theorem congruence {rows Δ} {self out : native.Verifier} {f : Std.U32} {ty : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.congruence self f ty).eval (Twin.Body.Kernel.native.Verifier.congruence self f ty).entry q = Result.ok ((res, out), rest))
    (h_ty : Live self ty := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.congruence.eq_body
  vrunP

theorem family {rows Δ} {self out : native.Verifier} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.family self).eval (Twin.Body.Kernel.native.Verifier.family self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.family hv (Leap.Host.Transfer.native.Verifier.family_src hv.store.terms.store hv.levels.mem legal call).1

theorem sig {rows Δ} {self out : native.Verifier} {x : native.Fix} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.sig self x).eval (Twin.Body.Kernel.native.Verifier.sig self x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.sig hv (Leap.Host.Transfer.native.Verifier.sig_src hv.store.terms.store hv.levels.mem legal call).1

theorem measure {rows Δ} {self out : native.Verifier} {x : native.Fix} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.measure self x).eval (Twin.Body.Kernel.native.Verifier.measure self x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.measure hv (Leap.Host.Transfer.native.Verifier.measure_src hv.store.terms.store hv.levels.mem legal call).1

theorem mu {rows Δ} {self out : native.Verifier} {x : native.Fix} {s : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mu self x s).eval (Twin.Body.Kernel.native.Verifier.mu self x s).entry q = Result.ok ((res, out), rest))
    (h_s : Live self s := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.mu hv (Leap.Host.Transfer.native.Verifier.mu_src hv.store.terms.store hv.levels.mem legal call).1 h_s

theorem le {rows Δ} {self out : native.Verifier} {f : native.Fuel} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.le self f a b).eval (Twin.Body.Kernel.native.Verifier.le self f a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.le hv (Leap.Host.Transfer.native.Verifier.le_src hv.store.terms.store hv.levels.mem legal call).1 h_a h_b

theorem impl.succ {rows Δ} {self out : native.Verifier} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.impl.succ self e).eval (Twin.Body.Kernel.native.Verifier.impl.succ self e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.impl.succ hv (Leap.Host.Transfer.native.Verifier.impl.succ_src hv.store.terms.store hv.levels.mem legal call).1 h_e

theorem lt {rows Δ} {self out : native.Verifier} {f : native.Fuel} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.lt self f a b).eval (Twin.Body.Kernel.native.Verifier.lt self f a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.lt hv (Leap.Host.Transfer.native.Verifier.lt_src hv.store.terms.store hv.levels.mem legal call).1 h_a h_b

theorem rec_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {s : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.rec_ty self x f s).eval (Twin.Body.Kernel.native.Verifier.rec_ty self x f s).entry q = Result.ok ((res, out), rest))
    (h_s : Live self s := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.rec_ty hv (Leap.Host.Transfer.native.Verifier.rec_ty_src hv.store.terms.store hv.levels.mem legal call).1 h_s

theorem pair {rows Δ} {self out : native.Verifier} {x : native.Fix} {m : Std.U32} {n : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.pair self x m n).eval (Twin.Body.Kernel.native.Verifier.pair self x m n).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.pair hv (Leap.Host.Transfer.native.Verifier.pair_src hv.store.terms.store hv.levels.mem legal call).1 h_m h_n

theorem step_context {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : Array (U32 × U32) 3#usize × Array U32 3#usize} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_context self x f).eval (Twin.Body.Kernel.native.Verifier.step_context self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  exact VF.step_context hv (Leap.Host.Transfer.native.Verifier.step_context_src hv.store.terms.store hv.levels.mem legal call).1

theorem bits_context {rows Δ} {self out : native.Verifier} {b : native.Bits} {res : Option (Array (U32 × U32) 4#usize × U32 × Array U32 3#usize)} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_context self b).eval (Twin.Body.Kernel.native.Verifier.bits_context self b).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ ∀ x, res = some x → LiveCtx out x.1 ∧ Live out x.2.1 ∧ LiveArr out x.2.2 := by
  exact VF.bits_context hv (Leap.Host.Transfer.native.Verifier.bits_context_src hv.store.terms.store hv.levels.mem legal call).1

theorem odd {rows Δ} {self out : native.Verifier} {b : native.Bits} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.odd self b e).eval (Twin.Body.Kernel.native.Verifier.odd self b e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.odd hv (Leap.Host.Transfer.native.Verifier.odd_src hv.store.terms.store hv.levels.mem legal call).1 h_e

theorem dite {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {t : Std.U32} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.dite self l p d t e).eval (Twin.Body.Kernel.native.Verifier.dite self l p d t e).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) (h_t : Live self t := by vlive) (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.dite hv (Leap.Host.Transfer.native.Verifier.dite_src hv.store.terms.store hv.levels.mem legal call).1 h_p h_d h_t h_e

theorem not {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.not self l p).eval (Twin.Body.Kernel.native.Verifier.not self l p).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.not hv (Leap.Host.Transfer.native.Verifier.not_src hv.store.terms.store hv.levels.mem legal call).1 h_p

theorem cdite {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.cdite self l p d x y).eval (Twin.Body.Kernel.native.Verifier.cdite self l p d x y).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.cdite hv (Leap.Host.Transfer.native.Verifier.cdite_src hv.store.terms.store hv.levels.mem legal call).1 h_p h_d h_x h_y

theorem if_true {rows Δ} {self out : native.Verifier} {l : native.Logic} {x : native.Fix} {t : Std.U32} {a : Std.U32} {b : Std.U32} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.if_true self l x t a b).eval (Twin.Body.Kernel.native.Verifier.if_true self l x t a b).entry q = Result.ok ((res, out), rest))
    (h_t : Live self t := by vlive) (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  exact VF.if_true hv (Leap.Host.Transfer.native.Verifier.if_true_src hv.store.terms.store hv.levels.mem legal call).1 h_t h_a h_b

theorem bits_step {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 4#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_step self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_step self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  exact VF.bits_step hv (Leap.Host.Transfer.native.Verifier.bits_step_src hv.store.terms.store hv.levels.mem legal call).1 h_g_ h_a

theorem bits_right {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 4#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_right self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_right self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  exact VF.bits_right hv (Leap.Host.Transfer.native.Verifier.bits_right_src hv.store.terms.store hv.levels.mem legal call).1 h_g_ h_a

theorem bits_on_false {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 3#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_on_false self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_on_false self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  exact VF.bits_on_false hv (Leap.Host.Transfer.native.Verifier.bits_on_false_src hv.store.terms.store hv.levels.mem legal call).1 h_g_ h_a

theorem bits_body {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 3#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_body self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_body self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  exact VF.bits_body hv (Leap.Host.Transfer.native.Verifier.bits_body_src hv.store.terms.store hv.levels.mem legal call).1 h_g_ h_a

theorem step_abstraction {rows Δ} {self out : native.Verifier} {vars : Array (Std.U32 × Std.U32) 3#usize} {body : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_abstraction self vars body).eval (Twin.Body.Kernel.native.Verifier.step_abstraction self vars body).entry q = Result.ok ((res, out), rest))
    (h_vars : LiveCtx self vars := by vlive_arr) (h_body : Live self body := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.step_abstraction hv (Leap.Host.Transfer.native.Verifier.step_abstraction_src hv.store.terms.store hv.levels.mem legal call).1 h_vars h_body

theorem bits_lam {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_lam self b g_).eval (Twin.Body.Kernel.native.Verifier.bits_lam self b g_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  exact VF.bits_lam hv (Leap.Host.Transfer.native.Verifier.bits_lam_src hv.store.terms.store hv.levels.mem legal call).1 h_g_

begin_verifier_frameP bits_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {b : native.Bits},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.bits_schemas self b) =>
  intro rows Δ self b out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.bits_schemas.eq_body

split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 4
split_verifier_frameP bits_schemas 4

theorem bits_schemas {rows Δ} {self out : native.Verifier} {b : native.Bits} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_schemas self b).eval (Twin.Body.Kernel.native.Verifier.bits_schemas self b).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP bits_schemas

theorem eager {rows Δ} {self out : native.Verifier} {x : native.Fix} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.eager self x e).eval (Twin.Body.Kernel.native.Verifier.eager self x e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.eager hv (Leap.Host.Transfer.native.Verifier.eager_src hv.store.terms.store hv.levels.mem legal call).1 h_e

theorem start {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {m : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.start self x f m).eval (Twin.Body.Kernel.native.Verifier.start self x f m).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.start hv (Leap.Host.Transfer.native.Verifier.start_src hv.store.terms.store hv.levels.mem legal call).1 h_m

theorem fix_go {rows Δ} {self out : native.Verifier} {x : native.Fix} {g_ : Std.U32} {fuel : Std.U32} {s : Std.U32} {h_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_go self x g_ fuel s h_).eval (Twin.Body.Kernel.native.Verifier.fix_go self x g_ fuel s h_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_fuel : Live self fuel := by vlive) (h_s : Live self s := by vlive) (h_h_ : Live self h_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.fix_go hv (Leap.Host.Transfer.native.Verifier.fix_go_src hv.store.terms.store hv.levels.mem legal call).1 h_g_ h_fuel h_s h_h_

theorem go_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.go_lam self x f g_).eval (Twin.Body.Kernel.native.Verifier.go_lam self x f g_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.go_lam hv (Leap.Host.Transfer.native.Verifier.go_lam_src hv.store.terms.store hv.levels.mem legal call).1 h_g_

theorem fuel_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_ty self x f).eval (Twin.Body.Kernel.native.Verifier.fuel_ty self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.fuel_ty hv (Leap.Host.Transfer.native.Verifier.fuel_ty_src hv.store.terms.store hv.levels.mem legal call).1

theorem step_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_ty self x f).eval (Twin.Body.Kernel.native.Verifier.step_ty self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.step_ty hv (Leap.Host.Transfer.native.Verifier.step_ty_src hv.store.terms.store hv.levels.mem legal call).1

theorem step_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_lam self x f g_).eval (Twin.Body.Kernel.native.Verifier.step_lam self x f g_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.step_lam hv (Leap.Host.Transfer.native.Verifier.step_lam_src hv.store.terms.store hv.levels.mem legal call).1 h_g_

theorem fun_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fun_ty self x f).eval (Twin.Body.Kernel.native.Verifier.fun_ty self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.fun_ty hv (Leap.Host.Transfer.native.Verifier.fun_ty_src hv.store.terms.store hv.levels.mem legal call).1

begin_verifier_frameP fix_step_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_step_schemas self f x) =>
  intro rows Δ self f x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_step_schemas.eq_body

split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8

theorem fix_step_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_step_schemas self f x).eval (Twin.Body.Kernel.native.Verifier.fix_step_schemas self f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_step_schemas

theorem decidable {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decidable self l p).eval (Twin.Body.Kernel.native.Verifier.decidable self l p).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.decidable hv (Leap.Host.Transfer.native.Verifier.decidable_src hv.store.terms.store hv.levels.mem legal call).1 h_p

begin_verifier_frameP fix_logic_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {l : native.Logic} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_logic_schemas self l x) =>
  intro rows Δ self l x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_logic_schemas.eq_body

split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4

theorem fix_logic_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_logic_schemas self l x).eval (Twin.Body.Kernel.native.Verifier.fix_logic_schemas self l x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_logic_schemas

begin_verifier_frameP fix_measure_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_measure_schemas self l f x) =>
  intro rows Δ self l f x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_measure_schemas.eq_body

split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8

theorem fix_measure_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_measure_schemas self l f x).eval (Twin.Body.Kernel.native.Verifier.fix_measure_schemas self l f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_measure_schemas

theorem fix_context {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : Array (U32 × U32) 4#usize × Array U32 4#usize} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_context self x f).eval (Twin.Body.Kernel.native.Verifier.fix_context self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  exact VF.fix_context hv (Leap.Host.Transfer.native.Verifier.fix_context_src hv.store.terms.store hv.levels.mem legal call).1

theorem descent {rows Δ} {self out : native.Verifier} {x : native.Fix} {args : Array Std.U32 5#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.descent self x args).eval (Twin.Body.Kernel.native.Verifier.descent self x args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.descent hv (Leap.Host.Transfer.native.Verifier.descent_src hv.store.terms.store hv.levels.mem legal call).1 h_args

theorem recursion {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {k : Std.U32} {s : Std.U32} {hs : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.recursion self x f g_ k s hs).eval (Twin.Body.Kernel.native.Verifier.recursion self x f g_ k s hs).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_k : Live self k := by vlive) (h_s : Live self s := by vlive) (h_hs : Live self hs := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.recursion hv (Leap.Host.Transfer.native.Verifier.recursion_src hv.store.terms.store hv.levels.mem legal call).1 h_g_ h_k h_s h_hs

begin_verifier_frameP fix_recursion_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas self f x) =>
  intro rows Δ self f x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_recursion_schemas.eq_body

split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2

theorem fix_recursion_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas self f x).eval (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas self f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_recursion_schemas

theorem fix_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_schemas self l f x).eval (Twin.Body.Kernel.native.Verifier.fix_schemas self l f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fix_schemas.eq_body
  vrunP

theorem fuel_lemma {rows Δ} {self out : native.Verifier} {f : native.Fuel} {args : Array Std.U32 6#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_lemma self f args).eval (Twin.Body.Kernel.native.Verifier.fuel_lemma self f args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.fuel_lemma hv (Leap.Host.Transfer.native.Verifier.fuel_lemma_src hv.store.terms.store hv.levels.mem legal call).1 h_args

theorem lt_succ_self {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.lt_succ_self self f x).eval (Twin.Body.Kernel.native.Verifier.lt_succ_self self f x).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.lt_succ_self hv (Leap.Host.Transfer.native.Verifier.lt_succ_self_src hv.store.terms.store hv.levels.mem legal call).1 h_x

theorem fuel_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_schemas self f).eval (Twin.Body.Kernel.native.Verifier.fuel_schemas self f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_schemas.eq_body
  vrunP

theorem reflects_decide {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.reflects_decide self l p d).eval (Twin.Body.Kernel.native.Verifier.reflects_decide self l p d).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.reflects_decide hv (Leap.Host.Transfer.native.Verifier.reflects_decide_src hv.store.terms.store hv.levels.mem legal call).1 h_p h_d

theorem reflects {rows Δ} {self out : native.Verifier} {l : native.Logic} {b : Std.U32} {p : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.reflects self l b p).eval (Twin.Body.Kernel.native.Verifier.reflects self l b p).entry q = Result.ok ((res, out), rest))
    (h_b : Live self b := by vlive) (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.reflects hv (Leap.Host.Transfer.native.Verifier.reflects_src hv.store.terms.store hv.levels.mem legal call).1 h_b h_p

theorem intro {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {b : Std.U32} {r : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.intro self l p b r).eval (Twin.Body.Kernel.native.Verifier.intro self l p b r).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_b : Live self b := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.intro hv (Leap.Host.Transfer.native.Verifier.intro_src hv.store.terms.store hv.levels.mem legal call).1 h_p h_b h_r

theorem relation {rows Δ} {self out : native.Verifier} {rel : native.Relation} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.relation self rel a b).eval (Twin.Body.Kernel.native.Verifier.relation self rel a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.relation hv (Leap.Host.Transfer.native.Verifier.relation_src hv.store.terms.store hv.levels.mem legal call).1 h_a h_b

theorem decides {rows Δ} {self out : native.Verifier} {l : native.Logic} {rel : native.Relation} {d : Std.U32} {op : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides self l rel d op).eval (Twin.Body.Kernel.native.Verifier.decides self l rel d op).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.decides.eq_body
  vrunP

theorem op_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {op : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.op_lam self x f op).eval (Twin.Body.Kernel.native.Verifier.op_lam self x f op).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.op_lam hv (Leap.Host.Transfer.native.Verifier.op_lam_src hv.store.terms.store hv.levels.mem legal call).1

theorem unfolds_to_fix {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {op : Std.U32} {g_ : Std.U32} {body : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.unfolds_to_fix self x f op g_ body).eval (Twin.Body.Kernel.native.Verifier.unfolds_to_fix self x f op g_ body).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_body : Live self body := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.unfolds_to_fix.eq_body
  vrunP

theorem euclid_call {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {h_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_call self e m n r h_).eval (Twin.Body.Kernel.native.Verifier.euclid_call self e m n r h_).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) (h_h_ : Live self h_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.euclid_call hv (Leap.Host.Transfer.native.Verifier.euclid_call_src hv.store.terms.store hv.levels.mem legal call).1 h_m h_n h_r h_h_

theorem euclid_on_false {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_on_false self e m n r).eval (Twin.Body.Kernel.native.Verifier.euclid_on_false self e m n r).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.euclid_on_false hv (Leap.Host.Transfer.native.Verifier.euclid_on_false_src hv.store.terms.store hv.levels.mem legal call).1 h_m h_n h_r

theorem euclid_body {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_body self e m n r).eval (Twin.Body.Kernel.native.Verifier.euclid_body self e m n r).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.euclid_body hv (Leap.Host.Transfer.native.Verifier.euclid_body_src hv.store.terms.store hv.levels.mem legal call).1 h_m h_n h_r

theorem euclid_lam {rows Δ} {self out : native.Verifier} {e : native.Euclid} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_lam self e).eval (Twin.Body.Kernel.native.Verifier.euclid_lam self e).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.euclid_lam hv (Leap.Host.Transfer.native.Verifier.euclid_lam_src hv.store.terms.store hv.levels.mem legal call).1

begin_verifier_frameP euclid_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {e : native.Euclid},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.euclid_schemas self e) =>
  intro rows Δ self e out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.euclid_schemas.eq_body

split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8

theorem euclid_schemas {rows Δ} {self out : native.Verifier} {e : native.Euclid} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_schemas self e).eval (Twin.Body.Kernel.native.Verifier.euclid_schemas self e).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP euclid_schemas

theorem mod_short {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_short self f l x y).eval (Twin.Body.Kernel.native.Verifier.mod_short self f l x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.mod_short hv (Leap.Host.Transfer.native.Verifier.mod_short_src hv.store.terms.store hv.levels.mem legal call).1 h_x h_y

theorem mod_fits {rows Δ} {self out : native.Verifier} {f : native.Fuel} {core1 : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_fits self f core1 x y).eval (Twin.Body.Kernel.native.Verifier.mod_fits self f core1 x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.mod_fits hv (Leap.Host.Transfer.native.Verifier.mod_fits_src hv.store.terms.store hv.levels.mem legal call).1 h_x h_y

begin_verifier_frameP mod_branch_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.mod_branch_schemas self f l core1) =>
  intro rows Δ self f l core1 out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.mod_branch_schemas.eq_body

split_verifier_frameP mod_branch_schemas 8
split_verifier_frameP mod_branch_schemas 8
split_verifier_frameP mod_branch_schemas 8

theorem mod_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_branch_schemas self f l core1).eval (Twin.Body.Kernel.native.Verifier.mod_branch_schemas self f l core1).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP mod_branch_schemas

theorem mod_branch {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_branch self f l core1 x y).eval (Twin.Body.Kernel.native.Verifier.mod_branch self f l core1 x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.mod_branch hv (Leap.Host.Transfer.native.Verifier.mod_branch_src hv.store.terms.store hv.levels.mem legal call).1 h_x h_y

theorem impl.zero {rows Δ} {self out : native.Verifier} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.impl.zero self).eval (Twin.Body.Kernel.native.Verifier.impl.zero self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.impl.zero hv (Leap.Host.Transfer.native.Verifier.impl.zero_src hv.store.terms.store hv.levels.mem legal call).1

theorem mod_unfold_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {op : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas self f l core1 op).eval (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas self f l core1 op).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.mod_unfold_schemas.eq_body
  vrunP

theorem fuel_context {rows Δ} {self out : native.Verifier} {f : native.Fuel} {res : Array (U32 × U32) 5#usize × Array U32 5#usize} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_context self f).eval (Twin.Body.Kernel.native.Verifier.fuel_context self f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  exact VF.fuel_context hv (Leap.Host.Transfer.native.Verifier.fuel_context_src hv.store.terms.store hv.levels.mem legal call).1

theorem base_case {rows Δ} {self out : native.Verifier} {r : native.Recursion} {x : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.base_case self r x).eval (Twin.Body.Kernel.native.Verifier.base_case self r x).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.base_case hv (Leap.Host.Transfer.native.Verifier.base_case_src hv.store.terms.store hv.levels.mem legal call).1 h_x

theorem on_short {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {y : Std.U32} {x : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_short self f l r y x).eval (Twin.Body.Kernel.native.Verifier.on_short self f l r y x).entry q = Result.ok ((res, out), rest))
    (h_y : Live self y := by vlive) (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.on_short hv (Leap.Host.Transfer.native.Verifier.on_short_src hv.store.terms.store hv.levels.mem legal call).1 h_y h_x

theorem step {rows Δ} {self out : native.Verifier} {r : native.Recursion} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step self r e).eval (Twin.Body.Kernel.native.Verifier.step self r e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.step hv (Leap.Host.Transfer.native.Verifier.step_src hv.store.terms.store hv.levels.mem legal call).1 h_e

theorem go {rows Δ} {self out : native.Verifier} {r : native.Recursion} {args : Array Std.U32 5#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.go self r args).eval (Twin.Body.Kernel.native.Verifier.go self r args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.go hv (Leap.Host.Transfer.native.Verifier.go_src hv.store.terms.store hv.levels.mem legal call).1 h_args

theorem on_fits {rows Δ} {self out : native.Verifier} {f : native.Fuel} {r : native.Recursion} {args : Array Std.U32 5#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_fits self f r args).eval (Twin.Body.Kernel.native.Verifier.on_fits self f r args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.on_fits hv (Leap.Host.Transfer.native.Verifier.on_fits_src hv.store.terms.store hv.levels.mem legal call).1 h_args

begin_verifier_frameP fuel_step_branch_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas self f l r) =>
  intro rows Δ self f l r out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas.eq_body

split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8

theorem fuel_step_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fuel_step_branch_schemas

theorem fuel_step_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_step_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_step_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_step_schemas.eq_body
  vrunP

theorem on_zero {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_zero self f l r x y).eval (Twin.Body.Kernel.native.Verifier.on_zero self f l r x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.on_zero hv (Leap.Host.Transfer.native.Verifier.on_zero_src hv.store.terms.store hv.levels.mem legal call).1 h_x h_y

theorem on_positive {rows Δ} {self out : native.Verifier} {f : native.Fuel} {r : native.Recursion} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_positive self f r x y).eval (Twin.Body.Kernel.native.Verifier.on_positive self f r x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  exact VF.on_positive hv (Leap.Host.Transfer.native.Verifier.on_positive_src hv.store.terms.store hv.levels.mem legal call).1 h_x h_y

theorem fuel_entry_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas.eq_body
  vrunP

theorem fuel_entry_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_entry_schemas.eq_body
  vrunP

theorem succ_succ {rows Δ} {self out : native.Verifier} {op : Std.U32} {ty : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.succ_succ self op ty).eval (Twin.Body.Kernel.native.Verifier.succ_succ self op ty).entry q = Result.ok ((res, out), rest))
    (h_ty : Live self ty := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.succ_succ.eq_body
  vrunP

theorem ble {rows Δ} {self out : native.Verifier} {ble : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.ble self ble).eval (Twin.Body.Kernel.native.Verifier.ble self ble).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.ble.eq_body
  vrunP

theorem beq {rows Δ} {self out : native.Verifier} {beq : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.beq self beq).eval (Twin.Body.Kernel.native.Verifier.beq self beq).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.beq.eq_body
  vrunP

theorem base {rows Δ} {self out : native.Verifier} {op : Std.U32} {rhs : Option Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.base self op rhs).eval (Twin.Body.Kernel.native.Verifier.base self op rhs).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.base.eq_body
  vrunP

theorem shift_right {rows Δ} {self out : native.Verifier} {shr : Std.U32} {div : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.shift_right self shr div).eval (Twin.Body.Kernel.native.Verifier.shift_right self shr div).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.shift_right.eq_body
  vrunP

theorem shift_left {rows Δ} {self out : native.Verifier} {shl : Std.U32} {mul : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.shift_left self shl mul).eval (Twin.Body.Kernel.native.Verifier.shift_left self shl mul).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.shift_left.eq_body
  vrunP

theorem power {rows Δ} {self out : native.Verifier} {op : Std.U32} {step : Std.U32} {unit : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.power self op step unit).eval (Twin.Body.Kernel.native.Verifier.power self op step unit).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.power.eq_body
  vrunP

theorem sub {rows Δ} {self out : native.Verifier} {sub : Std.U32} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.sub self sub c).eval (Twin.Body.Kernel.native.Verifier.sub self sub c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.sub.eq_body
  vrunP

theorem add {rows Δ} {self out : native.Verifier} {add : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.add self add).eval (Twin.Body.Kernel.native.Verifier.add self add).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.add.eq_body
  vrunP

end Layered.Check.VFP
