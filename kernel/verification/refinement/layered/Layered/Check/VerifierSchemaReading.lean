import Layered.Check.VerifierBuilderReadings
import Layered.Check.SchemaClosed

/-! A successful native schema check at the type and operands of its interpreted telescope. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement (arenaCell ExprDenotes LocalTele)
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem read_at_agreeing_nodes {src dst : Nat → Option expr_ast.Node}
    (keep : ∀ (i : U32) nd, src i.val = some nd → dst i.val = some nd)
    {e : U32} {r : RawTerm} (read : RawTermDenotes src e r) : RawTermDenotes dst e r := by
  induction read with
  | bound h => exact .bound (keep _ _ h)
  | free h => exact .free (keep _ _ h)
  | sort h => exact .sort (keep _ _ h)
  | const h => exact .const (keep _ _ h)
  | app h _ _ f a => exact .app (keep _ _ h) f a
  | lam h _ _ t b => exact .lam (keep _ _ h) t b
  | pi h _ _ t b => exact .pi (keep _ _ h) t b
  | letE h _ _ _ t v b => exact .letE (keep _ _ h) t v b
  | proj h _ s => exact .proj (keep _ _ h) s
  | natLit h => exact .natLit (keep _ _ h)
  | strLit h => exact .strLit (keep _ _ h)

/-- An unclosed schema term under the verifier's placeholders in the logical world of its check. -/
def VerifierBodyReads (L : LogicalWorld) {m : Nat} (clos : List U32)
    (Ξ : LocalTele L.ζ L.ps.length (0 + clos.length) m) (e : U32) (a : Expr L.ζ L.ps.length (0 + clos.length)) : Prop :=
  ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (extendFreeStack (fun _ => none) clos) e a ∧
  ExprProjTeleOK L.E L.B L.nodes e a

theorem holds_closed_telescope {v out : native.Verifier} {ctx : Slice (U32 × U32)}
    {ty lhs rhs : U32} {rp rl rr : RawTerm} {rows G Δ} (state : VerifierState rows G Δ v.en)
    (domain : U32 → RawTerm)
    (tp : RawTermDenotes (arenaCell v.en.t.scope.nodes) ty rp)
    (tl : RawTermDenotes (arenaCell v.en.t.scope.nodes) lhs rl)
    (tr : RawTermDenotes (arenaCell v.en.t.scope.nodes) rhs rr)
    (domains : ∀ pair ∈ ctx.val, RawTermDenotes (arenaCell v.en.t.scope.nodes) pair.2 (domain pair.2))
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out)) :
    ∃ G' pi l r, VerifierState rows G' Δ out.en ∧
      WorldExtends (natFree (engineWorld v.en)) (natFree (engineWorld out.en)) ∧
      RawTermDenotes (arenaCell out.en.t.scope.nodes) pi (verifierTelescope .pi domain ctx.val rp) ∧
      RawTermDenotes (arenaCell out.en.t.scope.nodes) l (verifierTelescope .lam domain ctx.val rl) ∧
      RawTermDenotes (arenaCell out.en.t.scope.nodes) r (verifierTelescope .lam domain ctx.val rr) ∧
      ∀ (L : LogicalWorld) (g : GenContextC), Δ.unsafe_ = false → L.ps = Δ.params → L.unsafe_ = false →
        WorldAgreesC (natFree (engineWorld out.en)) g (fun c =>
          CTermNames (engineWorld out.en).node pi c ∨ CTermNames (engineWorld out.en).node l c ∨
          CTermNames (engineWorld out.en).node r c) L →
        ∀ {clos : List U32} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 (0 + clos.length)}
          {Ξ : LocalTele L.ζ L.ps.length (0 + clos.length) m} {T a b : Expr L.ζ L.ps.length (0 + clos.length)},
          BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (fun _ => none) List.nil .nil
            (ctx.val.map fun (p, d) => (p, domain d)) clos Γ Ξ →
          VerifierBodyReads L clos Ξ ty T → VerifierBodyReads L clos Ξ lhs a → VerifierBodyReads L clos Ξ rhs b →
          (∃ u, L.E[.nil] ⊢ Γ.pi T : .sort u) ∧ (L.E[.nil] ⊢ Γ.lam a ≡ Γ.lam b : Γ.pi T) := by
  obtain ⟨G', pi, l, r, next, ext, growth, _, cert, pp, pl, pr⟩ :=
    holds_telescope_certificate state domain tp tl tr domains call
  refine ⟨G', pi, l, r, next, ext, pp, pl, pr, ?_⟩
  intro L g safe params lsafe agrees clos m Γ Ξ T a b binders hT ha hb
  have move {e raw} (rd : RawTermDenotes (arenaCell out.en.t.scope.nodes) e raw) :
      RawTermDenotes L.nodes e raw := read_at_agreeing_nodes agrees.nodesAgree rd
  have readPi := verifier_telescope_reading false binders (move (tp.mono growth.nodesExt)) hT.1 hT.2 (move pp)
  have readL := verifier_telescope_reading true binders (move (tl.mono growth.nodesExt)) ha.1 ha.2 (move pl)
  have readR := verifier_telescope_reading true binders (move (tr.mono growth.nodesExt)) hb.1 hb.2 (move pr)
  exact schemaCert_at_readings cert next.empty_table safe params lsafe agrees readPi.1 readL.1 readR.1

end Layered.Check
