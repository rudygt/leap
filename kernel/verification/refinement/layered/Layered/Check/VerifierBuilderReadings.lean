import Layered.Check.InductiveBridge
import Layered.Check.VerifierTelescope

/-! Metalean readings of the verifier's constants, literals and closed telescopes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement (LocalTele ExprDenotes UnivDenotes denoteCoord litN)
open Leap.Refinement.Terms Layered.Nbe

namespace Layered.Check

variable {L : LogicalWorld} {K : HeadRuleSet L.ζ} {n m : Nat}
  {Ξ : LocalTele L.ζ L.ps.length n m} {φ : U32 → Option (Var n)}

theorem verifier_prop_reading {e : U32}
    (built : RawTermDenotes L.nodes e (.sort 0#u32)) (zero : L.srcLevels 0 = some .Zero) :
    ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e (.sort .zero) ∧
      ExprProjTeleOK L.E L.B L.nodes e (.sort (n := n) (.zero : Level L.ps.length)) := by
  cases built with
  | sort node => exact ⟨.sort node ⟨.zero, .zero zero, rfl⟩, .sort node⟩

theorem verifier_const_reading {e head us ls occ rc body}
    (built : RawTermDenotes L.nodes e (.const head us)) (resolved : L.B.resolve head = some occ)
    (coord : L.B.coord occ = some rc) (levels : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us ls)
    (denoted : denoteCoord L.E L.B rc ls = some body) :
    ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e body.wkClosed ∧
      ExprProjTeleOK L.E L.B L.nodes e (body.wkClosed (n := n)) := by
  cases built with
  | const node => exact ⟨.const node resolved coord levels denoted, .const node⟩

/-- The levels passed by c1 are all the successor of zero, including the empty argument list. -/
theorem verifier_one_arguments {one : U32} (k : Nat) (zero : L.srcLevels 0 = some .Zero)
    (succ : L.srcLevels one.val = some (.Succ 0#u32)) :
    List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) (List.replicate k one)
      (List.replicate k (.succ .zero)) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .cons ⟨.succ .zero, .succ succ (.zero zero), rfl⟩ ih

theorem verifier_lit_reading {e k body} (built : RawTermDenotes L.nodes e (.natLit k))
    (lit : litN L.E L.B k = some body) :
    ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e body.wkClosed ∧
      ExprProjTeleOK L.E L.B L.nodes e (body.wkClosed (n := n)) := by
  cases built with
  | natLit node => exact ⟨.natLit node lit, .natLit node⟩

private theorem bound_placeholders_nodup {k m₀ m₁ : Nat} {free : U32 → Option (Var k)}
    {start finish : List U32} {ctx₀ : LocalTele L.ζ L.ps.length (k + start.length) m₀}
    {ctx₁ : LocalTele L.ζ L.ps.length (k + finish.length) m₁}
    {fields : List (U32 × RawTerm)} {Γ : Metalean.Ctx L.ζ L.ps.length (k + start.length) (k + finish.length)}
    (binders : BindRawDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup free start ctx₀ fields finish Γ ctx₁)
    (distinct : start.Nodup) : finish.Nodup := by
  induction binders with
  | nil => exact distinct
  | cons _ fresh _ _ _ _ ih => exact ih (List.nodup_cons.mpr ⟨fresh, distinct⟩)

/-- The reverse loop closes the same domains and body as the binding-table interpretation. -/
theorem verifier_telescope_reading (lam : Bool) {fields : List (U32 × U32)} {domain : U32 → RawTerm}
    {clos : List U32} {m' : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 (0 + clos.length)}
    {termCtx : LocalTele L.ζ L.ps.length (0 + clos.length) m'}
    (binders : BindRawDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup (fun _ => none) List.nil .nil
      (fields.map fun (p, ty) => (p, domain ty)) clos Γ termCtx)
    {e b : U32} {rb : RawTerm} {body : Expr L.ζ L.ps.length (0 + clos.length)}
    (raw : RawTermDenotes L.nodes b rb)
    (read : ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup termCtx (extendFreeStack (fun _ => none) clos) b body)
    (proj : ExprProjTeleOK L.E L.B L.nodes b body)
    (built : RawTermDenotes L.nodes e (verifierTelescope (binderRaw lam) domain fields rb)) :
    ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e
      (if lam then Γ.lam body else Γ.pi body) ∧
    ExprProjTeleOK L.E L.B L.nodes e (if lam then Γ.lam body else Γ.pi body) := by
  apply exprDenotes_bindRaw_closed lam binders (bound_placeholders_nodup binders .nil) raw read proj
  simpa [bindRaw, verifierTelescope, List.foldr_map] using built

end Layered.Check
