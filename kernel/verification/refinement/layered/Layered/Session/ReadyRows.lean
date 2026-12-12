import Layered.Session.DeclsCut
import Layered.Session.Transactions
import Layered.Check.HolderTransport
import Layered.Check.NestedRestore

/-!
# Rows of a ready input across the steps of a session

The base verdicts' holder moves along a step that keeps the base verdicts and grows the terms and the environment,
and across a step that keeps the cells and agrees on the environment: a checkpoint, and an owned rollback back to the
input its checkpoint returned. A job an install queues has its type and submitted value closed in the terms, and
stays so while the terms grow.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Terms

namespace Layered.Session

/-! ### Cells and environments that agree -/

theorem rowsKept_of_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) : RowsKept ev ev' :=
  fun m d hd => ⟨d, by rw [lookupDeclInMap_agree hE]; exact hd, RowKept.refl d⟩

theorem arenaExtends_of_vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (wa : ArenaWF a)
    (wb : ArenaWF b) (h : arenaVals a = arenaVals b) : ArenaExtends a b := fun i x hx => by
  rw [arenaCell_eq_vals wb, ← h, ← arenaCell_eq_vals wa]
  exact hx

/-- A holder at terms whose cells another's extend and at an environment another agrees with is a holder there. -/
theorem HolderOK.agree {t t' : term.Terms} {ev ev' : env.Environment} {key : nbe.Known} {vs : NativeVerdicts}
    (h : HolderOK t ev key vs) (hN : TermArenasExtend t.scope t'.scope)
    (hL : ArenaExtends t.u.levels t'.u.levels) (hE : EnvAgrees ev' ev) (wNm : ArenaWF ev.names)
    (wNm' : ArenaWF ev'.names) (wK : ArenaWF ev.name_keys) (wK' : ArenaWF ev'.name_keys) :
    HolderOK t' ev' key vs :=
  HolderOK.grow h hN hL (IndexExtends.of_extends (arenaExtends_of_vals wK wK' hE.2.2.2.2.2.2.2.symm))
    (IndexExtends.of_extends (arenaExtends_of_vals wNm wNm' hE.2.2.2.2.2.2.1.symm)) (rowsKept_of_agree hE)

/-! ### The base verdicts' holder -/

/-- The base verdicts' holder along a step that keeps the base verdicts and grows the terms and the environment. -/
theorem baseHolder_grow {inp inp' : parse.Input}
    (h : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hb : inp'.base_verdicts = inp.base_verdicts)
    (hxN : TermArenasExtend inp.t.scope inp'.t.scope) (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxK : IndexExtends inp.env.name_keys inp'.env.name_keys) (hxNm : IndexExtends inp.env.names inp'.env.names)
    (hRows : RowsKept inp.env inp'.env) : HolderOK inp'.t inp'.env inp'.base_verdicts.1 inp'.base_verdicts.2 := by
  rw [hb]
  exact HolderOK.grow h hxN hxL hxK hxNm hRows

/-! ### Closed jobs -/

/-- The job an install queues, with the installed row's type and the submitted value, is closed in the terms the
install read. -/
theorem jobClosed_of_install {t : term.Terms} {d d1 : env.Decl} {value : Option U32} {job : parse.Job}
    (hty : TermClosed t d.ty) (hval : ∀ v, value = some v → TermClosed t v) (hd1 : d1.ty = d.ty)
    (hdecl : job.decl = d1) (hvalue : job.value = value) :
    TermClosed t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed t e := by
  subst hdecl hvalue
  refine ⟨hd1 ▸ hty, fun e he => hval e ?_⟩
  simpa using he

/-- A closed job stays closed while the node arena grows. -/
theorem jobClosed_grow {t t' : term.Terms} {job : parse.Job}
    (h : TermClosed t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed t e)
    (hx : TermArenasExtend t.scope t'.scope) :
    TermClosed t' job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed t' e :=
  ⟨termClosed_mono h.1 hx, fun e he => termClosed_mono (h.2 e he) hx⟩

end Layered.Session
