import Layered.Check.VerifierBuilders
import Layered.Check.VerifierBinders

/-! The three raw terms built by the reverse telescope loop of a native schema. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Each physical placeholder is closed across the body built for the later binders. -/
def verifierTelescope (bind : RawTerm → RawTerm → RawTerm) (domain : U32 → RawTerm)
    (ctx : List (U32 × U32)) (body : RawTerm) : RawTerm :=
  ctx.foldr (fun (p, ty) b => bind (domain ty) (b.close p 0)) body

private theorem telescope_step {ctx : List (U32 × U32)} {j : Nat} {p dom : U32}
    (read : ctx[j]? = some (p, dom)) (bind : RawTerm → RawTerm → RawTerm)
    (domain : U32 → RawTerm) (body : RawTerm) :
    verifierTelescope bind domain (ctx.take (j + 1)) body =
      verifierTelescope bind domain (ctx.take j) (bind (domain dom) (body.close p 0)) := by
  obtain ⟨inRange, value⟩ := List.getElem?_eq_some_iff.mp read
  simp [verifierTelescope, List.take_succ_eq_append_getElem inRange, value]

theorem holds_loop_terms (ctx : Slice (U32 × U32)) (domain : U32 → RawTerm) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = ok out →
    ∀ rp rl rr, TermsPrivExt v.en.t v.en.t →
    RawTermDenotes (arenaCell v.en.t.scope.nodes) pi rp →
    RawTermDenotes (arenaCell v.en.t.scope.nodes) l rl →
    RawTermDenotes (arenaCell v.en.t.scope.nodes) r rr →
    (∀ pair ∈ ctx.val, RawTermDenotes (arenaCell v.en.t.scope.nodes) pair.2 (domain pair.2)) →
    let nodes := arenaCell out.1.en.t.scope.nodes
    let fields := ctx.val.take i.val
    RawTermDenotes nodes out.2.1 (verifierTelescope .pi domain fields rp) ∧
    RawTermDenotes nodes out.2.2.1 (verifierTelescope .lam domain fields rl) ∧
    RawTermDenotes nodes out.2.2.2 (verifierTelescope .lam domain fields rr) := by
  partial_induct native.Verifier.holds_loop
  intro loop ih v pi l r i out call rp rl rr base tp tl tr domains
  dsimp only at call ⊢
  split at call
  · rename_i positive
    obtain ⟨j, sub, call⟩ := bind_eq_ok call
    obtain ⟨⟨p, dom⟩, index, call⟩ := bind_eq_ok call
    simp only [index, bind_ok, uncurry_apply_pair] at call
    have read := slice_index_val index
    have hd := domains (p, dom) (List.mem_of_getElem? read)
    have prev : j.val = i.val - 1 := by
      rw [← Result.ok_injective sub]
      exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize positive
    have nonzero : 0 < i.val := positive
    have step : i.val = j.val + 1 := by omega
    obtain ⟨⟨pi', a⟩, mkPi, call⟩ := bind_eq_ok call
    obtain ⟨⟨l', b⟩, mkL, call⟩ := bind_eq_ok call
    obtain ⟨⟨r', c⟩, mkR, call⟩ := bind_eq_ok call
    have pa := (verifier_pi_term base hd tp mkPi).2
    have la := (verifier_lam_term (TermsPrivExt.of_base pa.growth.1 pa.growth.2.1 pa.growth.2.2.1)
      (hd.mono pa.growth.nodesExt) (tl.mono pa.growth.nodesExt) mkL).2
    have ab := pa.growth.trans la.growth
    have ra := (verifier_lam_term (TermsPrivExt.of_base ab.1 ab.2.1 ab.2.2.1)
      (hd.mono ab.nodesExt) (tr.mono ab.nodesExt) mkR).2
    have abc := ab.trans ra.growth
    rw [step, telescope_step read, telescope_step read, telescope_step read]
    exact ih c pi' l' r' j out call _ _ _ (TermsPrivExt.of_base abc.1 abc.2.1 abc.2.2.1)
      (pa.reads.mono (la.growth.trans ra.growth).nodesExt) (la.reads.mono ra.growth.nodesExt) ra.reads
      (fun pair mem => (domains pair mem).mono abc.nodesExt)
  · rename_i empty
    have zero : i.val = 0 := by
      change ¬ (0 < i.val) at empty
      omega
    cases Result.ok_injective call
    simpa [zero, verifierTelescope] using And.intro tp (And.intro tl tr)

/-- The certificate and all three physical readings use the same handles and returned verifier. -/
theorem holds_telescope_certificate {v out : native.Verifier} {ctx : Slice (U32 × U32)}
    {ty lhs rhs : U32} {rp rl rr : RawTerm} {rows G Δ} (state : VerifierState rows G Δ v.en)
    (domain : U32 → RawTerm)
    (tp : RawTermDenotes (arenaCell v.en.t.scope.nodes) ty rp)
    (tl : RawTermDenotes (arenaCell v.en.t.scope.nodes) lhs rl)
    (tr : RawTermDenotes (arenaCell v.en.t.scope.nodes) rhs rr)
    (domains : ∀ pair ∈ ctx.val, RawTermDenotes (arenaCell v.en.t.scope.nodes) pair.2 (domain pair.2))
    (call : native.Verifier.holds v ctx ty lhs rhs = ok (some (), out)) :
    ∃ G' pi l r, VerifierState rows G' Δ out.en ∧
      WorldExtends (natFree (engineWorld v.en)) (natFree (engineWorld out.en)) ∧
      TermsPrivExt v.en.t out.en.t ∧ ArenaExtends v.en.t.scope.«meta» out.en.t.scope.«meta» ∧
      SchemaCert (natFree (engineWorld out.en)) G'.locals Δ pi l r ∧
      RawTermDenotes (arenaCell out.en.t.scope.nodes) pi (verifierTelescope .pi domain ctx.val rp) ∧
      RawTermDenotes (arenaCell out.en.t.scope.nodes) l (verifierTelescope .lam domain ctx.val rl) ∧
      RawTermDenotes (arenaCell out.en.t.scope.nodes) r (verifierTelescope .lam domain ctx.val rr) := by
  have wf := state.store.terms.nodesWF
  obtain ⟨built, pi, l, r, G', loop, sameT, terms, metas, -, next, ext, cert⟩ := holds_verifier_state state
    (rawTermDenotes_lt wf tp) (rawTermDenotes_lt wf tl) (rawTermDenotes_lt wf tr)
    (fun pair h => rawTermDenotes_lt wf (domains pair h)) call
  refine ⟨G', pi, l, r, next, ext, terms, metas, cert, ?_⟩
  rw [sameT]
  simpa [Slice.len] using holds_loop_terms ctx domain v ty lhs rhs (Slice.len ctx) (built, pi, l, r)
    loop rp rl rr (TermsPrivExt.of_base state.store state.levels state.inst) tp tl tr domains

end Layered.Check
