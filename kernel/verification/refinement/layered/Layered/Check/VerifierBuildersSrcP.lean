import Layered.Stateful.DeclareNodeP
import LeapRefinement.Host.Twin.Bodies.L012_0
import LeapRefinement.Host.Twin.Bodies.L013_0
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.Twin.Bodies.L016_0
import LeapRefinement.Host.Twin.Bodies.L016_1
import LeapRefinement.Host.Twin.Bodies.L017_0
import LeapRefinement.Host.Twin.Bodies.L017_1
import LeapRefinement.Host.Twin.Bodies.L018_0
import LeapRefinement.Host.Twin.Bodies.L018_1
import LeapRefinement.Host.Twin.Bodies.L019_0
import LeapRefinement.Host.Twin.Bodies.L019_1
import LeapRefinement.Host.Twin.Bodies.L020_0
import LeapRefinement.Host.Twin.Bodies.L020_1
import LeapRefinement.Host.Twin.Bodies.L021_0
import LeapRefinement.Host.Twin.Bodies.L022_1
import LeapRefinement.Host.Twin.Bodies.L023_1

/-! Direct-premise source equations for the native verifier's term builders and `holds_loop`,
under `TermStoreWF self.en.t.scope` and `ArenaWF self.en.t.u.levels`. -/

set_option autoImplicit false

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

private theorem save_abstract_storeWF {s s' : scope_backend.Storage} {e target depth x : U32}
    (wf : TermStoreWF s)
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth x =
      Result.ok s') : TermStoreWF s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at call
  obtain ⟨_, _, fin⟩ := bind_eq_ok call
  cases Result.ok_injective fin
  exact { wf with }

private theorem close_atom_storeWF (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32)
      (out : Option U32 × scope_backend.Storage),
      TermStoreWF s →
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
        s e target depth = Result.ok out →
      TermStoreWF out.2 := by
  partial_induct verified_scope_engine.close_atom
  intro _ ih s e depth out wf call
  obtain ⟨b, _, call⟩ := bind_eq_ok call
  by_cases hb : b = true
  · rw [ite_eq_left hb] at call
    obtain ⟨cached, _, call⟩ := bind_eq_ok call
    cases cached with
    | some _ =>
      cases Result.ok_injective call
      exact wf
    | none =>
      obtain ⟨node, _, call⟩ := bind_eq_ok call
      obtain ⟨sel, hsel, call⟩ := bind_eq_ok call
      have hselWF :
          match sel with
          | .inl p => TermStoreWF p.1
          | .inr p => TermStoreWF p.2 := by
        cases node with
        | Bound _ =>
          cases Result.ok_injective hsel
          exact wf
        | Rigid tok =>
          by_cases hne : (tok != target) = true
          · simp only [hne, ↓reduceIte] at hsel
            cases Result.ok_injective hsel
            exact wf
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hsel
            cases Result.ok_injective hsel
            exact wf
        | App a b1 =>
          obtain ⟨⟨o1, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
          have wf1 := ih s a depth (o1, s1) wf h1
          cases o1 with
          | none => cases Result.ok_injective hsel; exact wf1
          | some _ =>
            obtain ⟨⟨o2, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
            have wf2 := ih s1 b1 depth (o2, s2) wf1 h2
            cases o2 <;> (cases Result.ok_injective hsel; exact wf2)
        | Bind k a b1 =>
          obtain ⟨o1, _, hsel⟩ := bind_eq_ok hsel
          cases o1 with
          | none => cases Result.ok_injective hsel; exact wf
          | some d1 =>
            obtain ⟨⟨o2, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
            have wf1 := ih s a depth (o2, s1) wf h1
            cases o2 with
            | none => cases Result.ok_injective hsel; exact wf1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
              have wf2 := ih s1 b1 d1 (o3, s2) wf1 h2
              cases o3 <;> (cases Result.ok_injective hsel; exact wf2)
        | Let a v b1 =>
          obtain ⟨o1, _, hsel⟩ := bind_eq_ok hsel
          cases o1 with
          | none => cases Result.ok_injective hsel; exact wf
          | some d1 =>
            obtain ⟨⟨o2, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
            have wf1 := ih s a depth (o2, s1) wf h1
            cases o2 with
            | none => cases Result.ok_injective hsel; exact wf1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
              have wf2 := ih s1 v depth (o3, s2) wf1 h2
              cases o3 with
              | none => cases Result.ok_injective hsel; exact wf2
              | some _ =>
                obtain ⟨⟨o4, s3⟩, h3, hsel⟩ := bind_eq_ok hsel
                have wf3 := ih s2 b1 d1 (o4, s3) wf2 h3
                cases o4 <;> (cases Result.ok_injective hsel; exact wf3)
        | Proj _ _ a =>
          obtain ⟨⟨o1, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
          have wf1 := ih s a depth (o1, s1) wf h1
          cases o1 <;> (cases Result.ok_injective hsel; exact wf1)
      cases sel with
      | inr p =>
        cases Result.ok_injective call
        exact hselWF
      | inl p =>
        obtain ⟨sNext, shape⟩ := p
        obtain ⟨⟨oRes, sInt⟩, hint, call⟩ := bind_eq_ok call
        have wfInt := (scope_intern_storeWF hselWF hint).1
        cases oRes with
        | none => cases Result.ok_injective call; exact wfInt
        | some idx =>
          obtain ⟨sSav, hsav, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact save_abstract_storeWF wfInt hsav
  · rw [ite_eq_right hb] at call
    cases Result.ok_injective call
    exact wf

private theorem abstract_free_storeWF {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} (wf : TermStoreWF t.scope)
    (call : t.abstract_free e var depth = Result.ok out) :
    TermStoreWF out.2.scope ∧ out.2.u = t.u := by
  unfold term.Terms.abstract_free at call
  obtain ⟨s, hs, call⟩ := bind_eq_ok call
  change Result.ok t.scope = Result.ok s at hs
  cases Result.ok_injective hs
  obtain ⟨bound, _, call⟩ := bind_eq_ok call
  by_cases hle : bound ≤ var
  · rw [ite_eq_left hle] at call
    cases Result.ok_injective call
    exact ⟨wf, rfl⟩
  · rw [ite_eq_right hle] at call
    unfold term.scope_adapter.close at call
    obtain ⟨⟨tgt, t1⟩, hnode, call⟩ := bind_eq_ok call
    obtain ⟨hu1, hspec1⟩ := Layered.Terms.terms_node_spec wf hnode
    obtain ⟨⟨o, s2⟩, hclose, call⟩ := bind_eq_ok call
    unfold scope_backend.Storage.close at hclose
    have wf2 := close_atom_storeWF tgt t1.scope e depth (o, s2) hspec1.1 hclose
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨wf2, hu1⟩

/-! ### 1. Primitive verifier builders and `holds_loop` -/

/-- Direct-premise source equation for `native.Verifier.c`. -/
theorem native.Verifier.c_src {v : native.Verifier} {n : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.c v n).eval
      (Twin.Body.Kernel.native.Verifier.c v n).entry q = Result.ok (out, rest)) :
    native.Verifier.c v n = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.c.eq_body] at call
  unfold native.Verifier.c
  obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨j, t⟩, _, hc, call⟩ := body_bind_ok call
  have hcEq := term.Terms.constant_src hstore hlevels legal hc
  unfold term.Terms.constant at hcEq
  obtain ⟨ua, hua, hnode⟩ := bind_eq_ok hcEq
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec hstore hnode
  rw [hs, bind_ok]
  change (do let (i, t) ← v.en.t.constant n s; Result.ok (i, _)) = Result.ok out ∧ _
  rw [show v.en.t.constant n s = Result.ok (j, t) from by unfold term.Terms.constant; rw [hua, bind_ok]; exact hnode, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec.1, hu⟩

/-- Direct-premise source equation for `native.Verifier.c1`. -/
theorem native.Verifier.c1_src {v : native.Verifier} {n : U32} {k : Usize}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.c1 v n k).eval
      (Twin.Body.Kernel.native.Verifier.c1 v n k).entry q = Result.ok (out, rest)) :
    native.Verifier.c1 v n k = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.c1.eq_body] at call
  unfold native.Verifier.c1
  obtain ⟨lv, hlv, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨j, t⟩, _, hc, call⟩ := body_bind_ok call
  have hcEq := term.Terms.constant_src hstore hlevels legal hc
  have hspec : TermStoreWF t.scope ∧ t.u = v.en.t.u := by
    unfold term.Terms.constant at hcEq
    obtain ⟨_, _, hnode⟩ := bind_eq_ok hcEq
    obtain ⟨hu, hs⟩ := Layered.Terms.terms_node_spec hstore hnode
    exact ⟨hs.1, hu⟩
  rw [hlv, bind_ok]
  simp only [hcEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact hspec

/-- Direct-premise source equation for `native.Verifier.hole`. -/
theorem native.Verifier.hole_src {v : native.Verifier} {out : (U32 × U32) × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.hole v).eval
      (Twin.Body.Kernel.native.Verifier.hole v).entry q = Result.ok (out, rest)) :
    native.Verifier.hole v = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.hole.eq_body] at call
  unfold native.Verifier.hole
  obtain ⟨j, hj, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨i1, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := term.Terms.node_src hstore hlevels legal hn
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec hstore hnEq
  rw [hj, bind_ok, hnEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec.1, hu⟩

/-- Direct-premise source equation for `native.Verifier.lit`. -/
theorem native.Verifier.lit_src {v : native.Verifier} {k : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.lit v k).eval
      (Twin.Body.Kernel.native.Verifier.lit v k).entry q = Result.ok (out, rest)) :
    native.Verifier.lit v k = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.lit.eq_body] at call
  unfold native.Verifier.lit
  obtain ⟨bu, hbu, call⟩ := body_bind_lift_ok call
  obtain ⟨a, ha, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := term.Terms.node_src hstore hlevels legal hn
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec hstore hnEq
  rw [hbu, bind_ok, ha, bind_ok, hnEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec.1, hu⟩

/-- Direct-premise source equation for `native.Verifier.prop`. -/
theorem native.Verifier.prop_src {v : native.Verifier} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.prop v).eval
      (Twin.Body.Kernel.native.Verifier.prop v).entry q = Result.ok (out, rest)) :
    native.Verifier.prop v = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.prop.eq_body] at call
  unfold native.Verifier.prop
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := term.Terms.node_src hstore hlevels legal hn
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec hstore hnEq
  rw [hnEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec.1, hu⟩

/-- Direct-premise source equation for `native.Verifier.app`. -/
theorem native.Verifier.app_src {v : native.Verifier} {f : U32} {args : Slice U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.app v f args).eval
      (Twin.Body.Kernel.native.Verifier.app v f args).entry q = Result.ok (out, rest)) :
    native.Verifier.app v f args = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.app.eq_body] at call
  unfold native.Verifier.app
  obtain ⟨⟨j, t⟩, _, ha, call⟩ := body_bind_ok call
  have haEq := term.Terms.apps_src hstore hlevels legal ha
  obtain ⟨hstore', hu⟩ := term.Terms.apps_preserve
    (Inv := fun t => TermStoreWF t.scope) (Rel := fun a b => b.u = a.u)
    (fun _ => rfl) (fun h1 h2 => h2.trans h1)
    (fun pre node => by
      obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec pre node
      exact ⟨hspec.1, hu⟩) hstore haEq
  rw [haEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hstore', hu⟩

/-- Direct-premise source equation for `native.Verifier.arrow`. -/
theorem native.Verifier.arrow_src {v : native.Verifier} {dom body : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.arrow v dom body).eval
      (Twin.Body.Kernel.native.Verifier.arrow v dom body).entry q = Result.ok (out, rest)) :
    native.Verifier.arrow v dom body = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.arrow.eq_body] at call
  unfold native.Verifier.arrow
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := term.Terms.node_src hstore hlevels legal hn
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec hstore hnEq
  rw [hnEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec.1, hu⟩

/-- Direct-premise source equation for `native.Verifier.konst`. -/
theorem native.Verifier.konst_src {v : native.Verifier} {dom body : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.konst v dom body).eval
      (Twin.Body.Kernel.native.Verifier.konst v dom body).entry q = Result.ok (out, rest)) :
    native.Verifier.konst v dom body = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.konst.eq_body] at call
  unfold native.Verifier.konst
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := term.Terms.node_src hstore hlevels legal hn
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec hstore hnEq
  rw [hnEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec.1, hu⟩

/-- Direct-premise source equation for `native.Verifier.pi`. -/
theorem native.Verifier.pi_src {v : native.Verifier} {p dom body : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.pi v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.pi v p dom body).entry q = Result.ok (out, rest)) :
    native.Verifier.pi v p dom body = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.pi.eq_body] at call
  unfold native.Verifier.pi
  obtain ⟨⟨b1, t1⟩, _, absRun, call⟩ := body_bind_ok call
  have absEq := term.Terms.abstract_free_src hstore hlevels legal absRun
  obtain ⟨_, cut⟩ := body_prefix _ _ absRun
  obtain ⟨hstore1, hu1⟩ := abstract_free_storeWF hstore absEq
  obtain ⟨⟨i, t2⟩, _, nodeRun, call⟩ := body_bind_ok call
  have nodeEq := term.Terms.node_src hstore1 (hu1.symm ▸ hlevels)
    (allReplies_suffix (cut ▸ legal)) nodeRun
  obtain ⟨hu2, hspec2⟩ := Layered.Terms.terms_node_spec hstore1 nodeEq
  rw [absEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [nodeEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec2.1, hu2.trans hu1⟩

/-- Direct-premise source equation for `native.Verifier.lam`. -/
theorem native.Verifier.lam_src {v : native.Verifier} {p dom body : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.lam v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.lam v p dom body).entry q = Result.ok (out, rest)) :
    native.Verifier.lam v p dom body = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.lam.eq_body] at call
  unfold native.Verifier.lam
  obtain ⟨⟨b1, t1⟩, _, absRun, call⟩ := body_bind_ok call
  have absEq := term.Terms.abstract_free_src hstore hlevels legal absRun
  obtain ⟨_, cut⟩ := body_prefix _ _ absRun
  obtain ⟨hstore1, hu1⟩ := abstract_free_storeWF hstore absEq
  obtain ⟨⟨i, t2⟩, _, nodeRun, call⟩ := body_bind_ok call
  have nodeEq := term.Terms.node_src hstore1 (hu1.symm ▸ hlevels)
    (allReplies_suffix (cut ▸ legal)) nodeRun
  obtain ⟨hu2, hspec2⟩ := Layered.Terms.terms_node_spec hstore1 nodeEq
  rw [absEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [nodeEq, bind_ok]
  have fin := (body_lift_ok call).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨hspec2.1, hu2.trans hu1⟩

/-- Direct-premise source equation for `native.Verifier.bool_lit`. -/
theorem native.Verifier.bool_lit_src {v : native.Verifier} {bit : Bool}
    {out : Option U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bool_lit v bit).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit v bit).entry q = Result.ok (out, rest)) :
    native.Verifier.bool_lit v bit = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.bool_lit.eq_body] at call
  unfold native.Verifier.bool_lit
  cases hb : v.boolean with
  | none =>
    rw [hb] at call
    have fin := (body_lift_ok call).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact ⟨hstore, rfl⟩
  | some val =>
    rw [hb] at call
    obtain ⟨b, no, yes⟩ := val
    cases bit with
    | true =>
      simp only [↓reduceIte]
      replace call := (body_dite_pos rfl).symm.trans call
      obtain ⟨⟨i, w1⟩, _, hc, call⟩ := body_bind_ok call
      obtain ⟨hsrc, hstore1, hu1⟩ := native.Verifier.c_src hstore hlevels legal hc
      dsimp only at hsrc ⊢
      simp only [Aeneas.Std.uncurry_apply_pair, hsrc, bind_ok]
      have fin := (body_lift_ok call).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin
      exact ⟨hstore1, hu1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      replace call := (body_dite_neg (by decide)).symm.trans call
      obtain ⟨⟨i, w1⟩, _, hc, call⟩ := body_bind_ok call
      obtain ⟨hsrc, hstore1, hu1⟩ := native.Verifier.c_src hstore hlevels legal hc
      dsimp only at hsrc ⊢
      simp only [Aeneas.Std.uncurry_apply_pair, hsrc, bind_ok]
      have fin := (body_lift_ok call).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin
      exact ⟨hstore1, hu1⟩

/-- Direct-premise source equation for `native.Verifier.holds_loop`. -/
theorem native.Verifier.holds_loop_src {ctx : Slice (U32 × U32)} {v : native.Verifier}
    {pi l r : U32} {i : Usize} {out : native.Verifier × U32 × U32 × U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF v.en.t.scope) (hlevels : ArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.holds_loop ctx v pi l r i).eval
      (Twin.Body.Kernel.native.Verifier.holds_loop ctx v pi l r i).entry q = Result.ok (out, rest)) :
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out ∧
      TermStoreWF out.1.en.t.scope ∧ out.1.en.t.u = v.en.t.u := by
  rw [Twin.Body.Kernel.native.Verifier.holds_loop.eq_body] at call
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice (U32 × U32) × native.Verifier × U32 × U32 × U32 × Usize)
      qc (out : native.Verifier × U32 × U32 × U32) tail =>
      (∃ pre, qc = pre ++ tail) ∧
      (TermStoreWF p.2.1.en.t.scope → ArenaWF p.2.1.en.t.u.levels →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        native.Verifier.holds_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = Result.ok out ∧
          TermStoreWF out.1.en.t.scope ∧ out.1.en.t.u = p.2.1.en.t.u))
    _ ?_ () (ctx, v, pi, l, r, i) q out rest call).2 hstore hlevels legal
  intro _ ⟨ctx, v, pi, l, r, i⟩ calls ih q out rest run
  refine ⟨member_prefix (fun j x q w mid call => (ih j x q w mid call).1) _ _ run, ?_⟩
  intro hstore hlevels legal
  rw [native.Verifier.holds_loop.eq_def]
  dsimp only at run ⊢
  by_cases hpos : i > 0#usize
  · rw [ite_eq_left hpos]
    replace run := (evalWith_dite_pos hpos).symm.trans run
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    obtain ⟨⟨p, x⟩, hpx, run⟩ := bind_lift_ok run
    obtain ⟨⟨y, dom⟩, hd, run⟩ := bind_lift_ok run
    obtain ⟨⟨pi1, v1⟩, q1, c1Run, run⟩ := bind_body_ok run
    obtain ⟨c1Eq, st1, hu1⟩ := native.Verifier.pi_src hstore hlevels legal c1Run
    obtain ⟨_, cut1⟩ := body_prefix _ _ c1Run
    have legal1 := allReplies_suffix (cut1 ▸ legal)
    obtain ⟨⟨l1, v2⟩, q2, c2Run, run⟩ := bind_body_ok run
    obtain ⟨c2Eq, st2, hu2⟩ := native.Verifier.lam_src st1 (hu1.symm ▸ hlevels) legal1 c2Run
    obtain ⟨_, cut2⟩ := body_prefix _ _ c2Run
    have legal2 := allReplies_suffix (cut2 ▸ legal1)
    obtain ⟨⟨r1, v3⟩, q3, c3Run, run⟩ := bind_body_ok run
    obtain ⟨c3Eq, st3, hu3⟩ := native.Verifier.lam_src st2 ((hu2.trans hu1).symm ▸ hlevels) legal2 c3Run
    obtain ⟨_, cut3⟩ := body_prefix _ _ c3Run
    have legal3 := allReplies_suffix (cut3 ▸ legal2)
    obtain ⟨tailEq, stEnd, huEnd⟩ :=
      (ih () (ctx, v3, pi1, l1, r1, i1) q3 out rest (MBody.evalWith_call_ok run)).2
        st3 ((hu3.trans (hu2.trans hu1)).symm ▸ hlevels) legal3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hpx.symm.trans hd))
    rw [hi1, bind_ok, hpx, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
    rw [c1Eq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [c2Eq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [c3Eq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨tailEq, stEnd, huEnd.trans (hu3.trans (hu2.trans hu1))⟩
  · rw [ite_eq_right hpos]
    replace run := (evalWith_dite_neg hpos).symm.trans run
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact ⟨hstore, rfl⟩

/-! ### 2. Lockstep `vsrcP` tactic for composite verifier builders -/

private theorem src_body_eval_congr {σ : Signature} {α : Type} {b₁ b₂ : Body σ α}
    {q rest : Cursor σ} {r : α} (heq : b₁ = b₂)
    (h : b₁.eval b₁.entry q = Result.ok (r, rest)) :
    b₂.eval b₂.entry q = Result.ok (r, rest) := by
  subst heq; exact h

private theorem src_body_eval_bind_assoc {α β γ : Type}
    {b1 : Body pureSignature α} {f : α → Body pureSignature β} {g : β → Body pureSignature γ}
    {q rest : Cursor pureSignature} {r : γ}
    (h : ((b1.bind f).bind g).eval ((b1.bind f).bind g).entry q = Result.ok (r, rest)) :
    (b1.bind fun x => (f x).bind g).eval (b1.bind fun x => (f x).bind g).entry q = Result.ok (r, rest) := by
  obtain ⟨y, q1, hab, hc⟩ := body_bind_ok h
  obtain ⟨x, q0, ha, hb⟩ := body_bind_ok hab
  rw [Body.bind_eval_ok_iff]
  show bindCore (b1.eval b1.entry) (fun x => ((f x).bind g).eval ((f x).bind g).entry) q = _
  unfold bindCore; rw [ha, bind_ok]; change ((f x).bind g).eval ((f x).bind g).entry q0 = _
  rw [Body.bind_eval_ok_iff]; unfold bindCore; rw [hb, bind_ok]; exact hc

private theorem src_bind_step {α β : Type} {m : Result α} {k : α → Result β}
    {a : α} {r : β} {P : Prop}
    (hm : m = Result.ok a) (hk : k a = Result.ok r ∧ P) :
    Aeneas.Std.bind m k = Result.ok r ∧ P :=
  ⟨by rw [hm, bind_ok]; exact hk.1, hk.2⟩

section VSrcTactic

open Lean Meta Elab Tactic

private def srcGetEvalBody? (ty : Expr) : Option Expr := do
  let (_, lhs, _) ← ty.eq?
  guard (lhs.isAppOfArity ``Leap.Host.Occurrence.Body.eval 5)
  pure lhs.getAppArgs[2]!

private def srcGetCaseDiscr? (e : Expr) : MetaM (Option Expr) := do
  let some fn := e.getAppFn.constName? | return none
  let args := e.getAppArgs
  if let some info ← getMatcherInfo? fn then
    if info.getFirstDiscrPos < args.size then
      return some args[info.getFirstDiscrPos]!
  if isCasesOnRecursor (← getEnv) fn then
    let indName := fn.getPrefix
    if let some (.inductInfo ind) := (← getEnv).find? indName then
      let idx := ind.numParams + 1 + ind.numIndices
      if idx < args.size then return some args[idx]!
  if let some (.recInfo rec) := (← getEnv).find? fn then
    let idx := rec.getMajorIdx
    if idx < args.size then return some args[idx]!
  return none

private def srcLemmaFor? (fn : Name) : Option Name := do
  let s := fn.toString
  let prefix_ := "Leap.Host.Twin.Body.Kernel."
  guard (s.startsWith prefix_)
  let tail := (s.drop prefix_.length).toString
  let mut nm := `Leap.Host.Transfer
  for part in tail.splitOn "." do
    nm := Name.str nm part
  pure (nm.appendAfter "_src")

private def vsrcReduceH : TacticM Unit := do
  let gs ← getGoals
  let mut out := []
  for gl in gs do
    setGoals [gl]
    withMainContext do
      let some hd := (← getLCtx).findFromUserName? `h | pure ()
      let ty ← instantiateMVars hd.type
      if let some b := srcGetEvalBody? ty then
        let ctx ← Simp.mkContext (config := { zeta := false, zetaDelta := false, beta := true, iota := true, proj := true })
          (simpTheorems := #[← ({} : SimpTheorems).addConst ``Aeneas.Std.uncurry_apply_pair])
        let (r, _) ← Simp.main b ctx
        if r.expr != b then
          let pf ← match r.proof? with
            | some p => pure p
            | none => mkExpectedTypeHint (← mkEqRefl r.expr) (← mkEq b r.expr)
          let hNew ← mkAppM ``src_body_eval_congr #[pf, hd.toExpr]
          let hNewTy ← inferType hNew
          let gl' ← (← getMainGoal).assert `h hNewTy hNew
          let (_, gl') ← gl'.intro1P
          let gl' ← gl'.clear hd.fvarId
          setGoals [gl']
    out := out ++ (← getGoals)
  setGoals out

private partial def vsrcSplitProd (v : Name) : TacticM Unit := withMainContext do
  let some vd := (← getLCtx).findFromUserName? v | return
  let ty ← whnfR (← instantiateMVars vd.type)
  if ty.isAppOf ``Prod then
    let gs ← (← getMainGoal).cases vd.fvarId
    replaceMainGoal (gs.map (·.mvarId)).toList
    vsrcReduceH
    evalTactic (← `(tactic| try simp only [Aeneas.Std.uncurry_apply_pair]))

private def vsrcSplitDiscr (e : Expr) : TacticM Bool := withMainContext do
  let some fn := e.getAppFn.constName? | return false
  if fn.getString! == "uncurry" then
    vsrcReduceH
    evalTactic (← `(tactic| try simp only [Aeneas.Std.uncurry_apply_pair]))
    return true
  let some discr ← srcGetCaseDiscr? e | return false
  let discr ← instantiateMVars discr
  if let .fvar fv := discr then
    let gs ← (← getMainGoal).cases fv
    replaceMainGoal (gs.map (·.mvarId)).toList
    vsrcReduceH
    evalTactic (← `(tactic| all_goals try dsimp only))
    return true
  else if let .proj ``Prod _ (.fvar fv) := discr then
    let gs ← (← getMainGoal).cases fv
    replaceMainGoal (gs.map (·.mvarId)).toList
    vsrcReduceH
    evalTactic (← `(tactic| all_goals try dsimp only))
    return true
  else
    let discrStx ← Term.exprToSyntax discr
    evalTactic (← `(tactic| (
      cases _hdiscr : $discrStx
      all_goals try simp only [_hdiscr] at h ⊢)))
    vsrcReduceH
    return true

set_option hygiene false in
private def vsrcFinishLift : Nat → TacticM Unit
  | 0 => throwError "vsrcP: finishLift out of fuel"
  | fuel + 1 => withMainContext do
    let some hd := (← getLCtx).findFromUserName? `_hfin | throwError "vsrcP: no _hfin"
    let ty ← instantiateMVars hd.type
    let some (_, lhs, _) := ty.eq? | throwError "vsrcP: _hfin not eq: {ty}"
    let lhs ← instantiateMVars lhs
    if lhs.isAppOf ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| (
        cases Result.ok_injective _hfin
        exact ⟨hstore, hu⟩)))
    else if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
      evalTactic (← `(tactic| (
        obtain ⟨_, _, _hfin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok _hfin
        try simp only [Aeneas.Std.uncurry_apply_pair] at _hfin
        try dsimp only at _hfin)))
      vsrcFinishLift fuel
    else
      evalTactic (← `(tactic| (
        simp only [Aeneas.Std.uncurry_apply_pair] at _hfin
        try dsimp only at _hfin)))
      vsrcFinishLift fuel

set_option hygiene false in
private def vsrcBindStep (lhs : Expr) : TacticM Unit := do
  if lhs.isAppOf ``Leap.Host.Occurrence.Body.lift then
    evalTactic (← `(tactic| (
      obtain ⟨_x, _hx, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
      refine src_bind_step _hx ?_
      clear _hx
      try simp only [Aeneas.Std.uncurry_apply_pair])))
    vsrcReduceH
    vsrcSplitProd `_x
    return
  if lhs.isAppOfArity ``Leap.Host.Occurrence.Body.bind 5 then
    evalTactic (← `(tactic| (
      replace h := src_body_eval_bind_assoc h
      try simp only [Aeneas.Std.bind_assoc])))
    return
  if lhs.isAppOf ``dite then
    let condStx ← Term.exprToSyntax lhs.getAppArgs[1]!
    evalTactic (← `(tactic| (
      by_cases _hc : $condStx <;>
        (first
        | replace h := src_body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (dite_eq_left _hc)) _) h
        | replace h := src_body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (dite_eq_right _hc)) _) h) <;>
        simp only [_hc, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])))
    return
  if lhs.isAppOf ``ite then
    let condStx ← Term.exprToSyntax lhs.getAppArgs[1]!
    evalTactic (← `(tactic| (
      by_cases _hc : $condStx <;>
        (first
        | replace h := src_body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (ite_eq_left _hc)) _) h
        | replace h := src_body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (ite_eq_right _hc)) _) h) <;>
        simp only [_hc, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])))
    return
  if ← vsrcSplitDiscr lhs then return
  let some fn := lhs.getAppFn.constName? | throwError "vsrcP: bind lhs not const: {lhs}"
  let some lem := srcLemmaFor? fn | throwError "vsrcP: no src lemma name for {fn}"
  unless (← getEnv).contains lem do throwError "vsrcP: missing lemma {lem}"
  let lemId := mkIdent lem
  evalTactic (← `(tactic| (
    obtain ⟨⟨_val, _w⟩, _mid, _hcall, h⟩ := Leap.Host.PureRun.body_bind_ok h
    obtain ⟨_hsrc, _hstore', _hu'⟩ := $lemId hstore hlevels legal _hcall
    refine src_bind_step _hsrc ?_
    try simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, _cut⟩ := Leap.Host.PureRun.body_prefix _ _ _hcall
    replace legal := Leap.Host.PureRun.allReplies_suffix (_cut ▸ legal)
    replace hlevels := _hu'.symm ▸ hlevels
    replace hu := _hu'.trans hu
    replace hstore := _hstore'
    clear _hsrc _hu' _hstore' _hcall _cut)))
  vsrcReduceH
  vsrcSplitProd `_val

set_option hygiene false in
private def vsrcOneStep : TacticM Bool := withMainContext do
  let some hd := (← getLCtx).findFromUserName? `h | throwError "vsrcP: no h"
  let ty ← instantiateMVars hd.type
  let some b := srcGetEvalBody? ty | throwError "vsrcP: h is not Body.eval: {ty}"
  let b ← instantiateMVars b
  if b.isAppOf ``Leap.Host.Occurrence.Body.lift then
    evalTactic (← `(tactic| (
      have _hfin := (Leap.Host.PureRun.body_lift_ok h).1
      refine ⟨_hfin, ?_⟩
      try simp only [Aeneas.Std.uncurry_apply_pair] at _hfin
      try dsimp only at _hfin)))
    vsrcFinishLift 20
    return true
  if b.isAppOfArity ``Leap.Host.Occurrence.Body.bind 5 then
    vsrcBindStep b.getAppArgs[3]!
    return false
  if b.isAppOf ``dite then
    let condStx ← Term.exprToSyntax b.getAppArgs[1]!
    evalTactic (← `(tactic| (
      by_cases _hc : $condStx <;>
        (first
        | replace h := src_body_eval_congr (dite_eq_left _hc) h
        | replace h := src_body_eval_congr (dite_eq_right _hc) h) <;>
        simp only [_hc, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])))
    return false
  if b.isAppOf ``ite then
    let condStx ← Term.exprToSyntax b.getAppArgs[1]!
    evalTactic (← `(tactic| (
      by_cases _hc : $condStx <;>
        (first
        | replace h := src_body_eval_congr (ite_eq_left _hc) h
        | replace h := src_body_eval_congr (ite_eq_right _hc) h) <;>
        simp only [_hc, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])))
    return false
  if ← vsrcSplitDiscr b then return false
  if let some fn := b.getAppFn.constName? then
    if let some lem := srcLemmaFor? fn then
      if (← getEnv).contains lem then
        let lemId := mkIdent lem
        evalTactic (← `(tactic| (
          obtain ⟨_hsrc, _hstore', _hu'⟩ := $lemId hstore hlevels legal h
          exact ⟨_hsrc, _hstore', _hu'.trans hu⟩)))
        return true
  throwError "vsrcP: unhandled body {b}"

private def vsrcStep : Nat → TacticM Unit
  | 0 => throwError "vsrcP: out of fuel"
  | fuel + 1 => do
    let done ← vsrcOneStep
    unless done do
      let gs ← getGoals
      let mut rest := []
      for gl in gs do
        setGoals [gl]
        vsrcStep fuel
        rest := rest ++ (← getGoals)
      setGoals rest

set_option hygiene false in
local elab "vsrc_run" : tactic => vsrcStep 120

set_option hygiene false in
local macro "vsrcP " eqb:ident defn:ident : tactic => `(tactic| (
  rw [$eqb:ident] at call
  unfold $defn:ident
  have hu : self.en.t.u = self.en.t.u := rfl
  have h := call
  clear call
  vsrc_run))

/-! ### 3. Composite verifier builders -/

/-- Direct-premise source equation for `native.Verifier.bool_arrow2`. -/
theorem native.Verifier.bool_arrow2_src {self : native.Verifier}
    {out : Option U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bool_arrow2 self).eval
      (Twin.Body.Kernel.native.Verifier.bool_arrow2 self).entry q = Result.ok (out, rest)) :
    native.Verifier.bool_arrow2 self = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.bool_arrow2.eq_body native.Verifier.bool_arrow2

/-- Direct-premise source equation for `native.Verifier.eq`. -/
theorem native.Verifier.eq_src {self : native.Verifier} {eq alpha x y : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.eq self eq alpha x y).eval
      (Twin.Body.Kernel.native.Verifier.eq self eq alpha x y).entry q = Result.ok (out, rest)) :
    native.Verifier.eq self eq alpha x y = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.eq.eq_body native.Verifier.eq

/-- Direct-premise source equation for `native.Verifier.impl.nat`. -/
theorem native.Verifier.impl.nat_src {self : native.Verifier}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.impl.nat self).eval
      (Twin.Body.Kernel.native.Verifier.impl.nat self).entry q = Result.ok (out, rest)) :
    native.Verifier.impl.nat self = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.impl.nat.eq_body native.Verifier.impl.nat

/-- Direct-premise source equation for `native.Verifier.eq_nat`. -/
theorem native.Verifier.eq_nat_src {self : native.Verifier} {x : native.Fix} {m n : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.eq_nat self x m n).eval
      (Twin.Body.Kernel.native.Verifier.eq_nat self x m n).entry q = Result.ok (out, rest)) :
    native.Verifier.eq_nat self x m n = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.eq_nat.eq_body native.Verifier.eq_nat

/-- Direct-premise source equation for `native.Verifier.app2`. -/
theorem native.Verifier.app2_src {self : native.Verifier} {f a b : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.app2 self f a b).eval
      (Twin.Body.Kernel.native.Verifier.app2 self f a b).entry q = Result.ok (out, rest)) :
    native.Verifier.app2 self f a b = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.app2.eq_body native.Verifier.app2

/-- Direct-premise source equation for `native.Verifier.family`. -/
theorem native.Verifier.family_src {self : native.Verifier}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.family self).eval
      (Twin.Body.Kernel.native.Verifier.family self).entry q = Result.ok (out, rest)) :
    native.Verifier.family self = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.family.eq_body native.Verifier.family

/-- Direct-premise source equation for `native.Verifier.sig`. -/
theorem native.Verifier.sig_src {self : native.Verifier} {x : native.Fix}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.sig self x).eval
      (Twin.Body.Kernel.native.Verifier.sig self x).entry q = Result.ok (out, rest)) :
    native.Verifier.sig self x = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.sig.eq_body native.Verifier.sig

/-- Direct-premise source equation for `native.Verifier.measure`. -/
theorem native.Verifier.measure_src {self : native.Verifier} {x : native.Fix}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.measure self x).eval
      (Twin.Body.Kernel.native.Verifier.measure self x).entry q = Result.ok (out, rest)) :
    native.Verifier.measure self x = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.measure.eq_body native.Verifier.measure

/-- Direct-premise source equation for `native.Verifier.mu`. -/
theorem native.Verifier.mu_src {self : native.Verifier} {x : native.Fix} {s : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.mu self x s).eval
      (Twin.Body.Kernel.native.Verifier.mu self x s).entry q = Result.ok (out, rest)) :
    native.Verifier.mu self x s = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.mu.eq_body native.Verifier.mu

/-- Direct-premise source equation for `native.Verifier.le`. -/
theorem native.Verifier.le_src {self : native.Verifier} {f : native.Fuel} {a b : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.le self f a b).eval
      (Twin.Body.Kernel.native.Verifier.le self f a b).entry q = Result.ok (out, rest)) :
    native.Verifier.le self f a b = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.le.eq_body native.Verifier.le

/-- Direct-premise source equation for `native.Verifier.impl.succ`. -/
theorem native.Verifier.impl.succ_src {self : native.Verifier} {e : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.impl.succ self e).eval
      (Twin.Body.Kernel.native.Verifier.impl.succ self e).entry q = Result.ok (out, rest)) :
    native.Verifier.impl.succ self e = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.impl.succ.eq_body native.Verifier.impl.succ

/-- Direct-premise source equation for `native.Verifier.lt`. -/
theorem native.Verifier.lt_src {self : native.Verifier} {f : native.Fuel} {a b : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.lt self f a b).eval
      (Twin.Body.Kernel.native.Verifier.lt self f a b).entry q = Result.ok (out, rest)) :
    native.Verifier.lt self f a b = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.lt.eq_body native.Verifier.lt

/-- Direct-premise source equation for `native.Verifier.rec_ty`. -/
theorem native.Verifier.rec_ty_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {s : U32} {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.rec_ty self x f s).eval
      (Twin.Body.Kernel.native.Verifier.rec_ty self x f s).entry q = Result.ok (out, rest)) :
    native.Verifier.rec_ty self x f s = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.rec_ty.eq_body native.Verifier.rec_ty

/-- Direct-premise source equation for `native.Verifier.pair`. -/
theorem native.Verifier.pair_src {self : native.Verifier} {x : native.Fix} {m n : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.pair self x m n).eval
      (Twin.Body.Kernel.native.Verifier.pair self x m n).entry q = Result.ok (out, rest)) :
    native.Verifier.pair self x m n = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.pair.eq_body native.Verifier.pair

/-- Direct-premise source equation for `native.Verifier.step_context`. -/
theorem native.Verifier.step_context_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {out : (Array (U32 × U32) 3#usize × Array U32 3#usize) × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.step_context self x f).eval
      (Twin.Body.Kernel.native.Verifier.step_context self x f).entry q = Result.ok (out, rest)) :
    native.Verifier.step_context self x f = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.step_context.eq_body native.Verifier.step_context

/-- Direct-premise source equation for `native.Verifier.bits_context`. -/
theorem native.Verifier.bits_context_src {self : native.Verifier} {b : native.Bits}
    {out : Option (Array (U32 × U32) 4#usize × U32 × Array U32 3#usize) × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bits_context self b).eval
      (Twin.Body.Kernel.native.Verifier.bits_context self b).entry q = Result.ok (out, rest)) :
    native.Verifier.bits_context self b = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.bits_context.eq_body native.Verifier.bits_context

/-- Direct-premise source equation for `native.Verifier.odd`. -/
theorem native.Verifier.odd_src {self : native.Verifier} {b : native.Bits} {e : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.odd self b e).eval
      (Twin.Body.Kernel.native.Verifier.odd self b e).entry q = Result.ok (out, rest)) :
    native.Verifier.odd self b e = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.odd.eq_body native.Verifier.odd

/-- Direct-premise source equation for `native.Verifier.dite`. -/
theorem native.Verifier.dite_src {self : native.Verifier} {l : native.Logic} {p d t e : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.dite self l p d t e).eval
      (Twin.Body.Kernel.native.Verifier.dite self l p d t e).entry q = Result.ok (out, rest)) :
    native.Verifier.dite self l p d t e = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.dite.eq_body native.Verifier.dite

/-- Direct-premise source equation for `native.Verifier.not`. -/
theorem native.Verifier.not_src {self : native.Verifier} {l : native.Logic} {p : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.not self l p).eval
      (Twin.Body.Kernel.native.Verifier.not self l p).entry q = Result.ok (out, rest)) :
    native.Verifier.not self l p = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.not.eq_body native.Verifier.not

/-- Direct-premise source equation for `native.Verifier.cdite`. -/
theorem native.Verifier.cdite_src {self : native.Verifier} {l : native.Logic} {p d x y : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.cdite self l p d x y).eval
      (Twin.Body.Kernel.native.Verifier.cdite self l p d x y).entry q = Result.ok (out, rest)) :
    native.Verifier.cdite self l p d x y = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.cdite.eq_body native.Verifier.cdite

/-- Direct-premise source equation for `native.Verifier.if_true`. -/
theorem native.Verifier.if_true_src {self : native.Verifier} {l : native.Logic} {x : native.Fix}
    {t a b : U32} {out : Option U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.if_true self l x t a b).eval
      (Twin.Body.Kernel.native.Verifier.if_true self l x t a b).entry q = Result.ok (out, rest)) :
    native.Verifier.if_true self l x t a b = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.if_true.eq_body native.Verifier.if_true

/-- Direct-premise source equation for `native.Verifier.bits_step`. -/
theorem native.Verifier.bits_step_src {self : native.Verifier} {b : native.Bits} {g : U32}
    {a : Array U32 4#usize} {out : Option U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bits_step self b g a).eval
      (Twin.Body.Kernel.native.Verifier.bits_step self b g a).entry q = Result.ok (out, rest)) :
    native.Verifier.bits_step self b g a = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.bits_step.eq_body native.Verifier.bits_step

/-- Direct-premise source equation for `native.Verifier.bits_right`. -/
theorem native.Verifier.bits_right_src {self : native.Verifier} {b : native.Bits} {g : U32}
    {a : Array U32 4#usize} {out : Option U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bits_right self b g a).eval
      (Twin.Body.Kernel.native.Verifier.bits_right self b g a).entry q = Result.ok (out, rest)) :
    native.Verifier.bits_right self b g a = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.bits_right.eq_body native.Verifier.bits_right

/-- Direct-premise source equation for `native.Verifier.bits_on_false`. -/
theorem native.Verifier.bits_on_false_src {self : native.Verifier} {b : native.Bits} {g : U32}
    {a : Array U32 3#usize} {out : Option U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bits_on_false self b g a).eval
      (Twin.Body.Kernel.native.Verifier.bits_on_false self b g a).entry q = Result.ok (out, rest)) :
    native.Verifier.bits_on_false self b g a = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.bits_on_false.eq_body native.Verifier.bits_on_false

/-- Direct-premise source equation for `native.Verifier.bits_body`. -/
theorem native.Verifier.bits_body_src {self : native.Verifier} {b : native.Bits} {g : U32}
    {a : Array U32 3#usize} {out : Option U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bits_body self b g a).eval
      (Twin.Body.Kernel.native.Verifier.bits_body self b g a).entry q = Result.ok (out, rest)) :
    native.Verifier.bits_body self b g a = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.bits_body.eq_body native.Verifier.bits_body

/-- Direct-premise source equation for `native.Verifier.step_abstraction`. -/
theorem native.Verifier.step_abstraction_src {self : native.Verifier}
    {vars : Array (U32 × U32) 3#usize} {body : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.step_abstraction self vars body).eval
      (Twin.Body.Kernel.native.Verifier.step_abstraction self vars body).entry q = Result.ok (out, rest)) :
    native.Verifier.step_abstraction self vars body = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.step_abstraction.eq_body native.Verifier.step_abstraction

/-- Direct-premise source equation for `native.Verifier.bits_lam`. -/
theorem native.Verifier.bits_lam_src {self : native.Verifier} {b : native.Bits} {g : U32}
    {out : Option U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bits_lam self b g).eval
      (Twin.Body.Kernel.native.Verifier.bits_lam self b g).entry q = Result.ok (out, rest)) :
    native.Verifier.bits_lam self b g = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.bits_lam.eq_body native.Verifier.bits_lam

/-- Direct-premise source equation for `native.Verifier.eager`. -/
theorem native.Verifier.eager_src {self : native.Verifier} {x : native.Fix} {e : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.eager self x e).eval
      (Twin.Body.Kernel.native.Verifier.eager self x e).entry q = Result.ok (out, rest)) :
    native.Verifier.eager self x e = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.eager.eq_body native.Verifier.eager

/-- Direct-premise source equation for `native.Verifier.start`. -/
theorem native.Verifier.start_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {m : U32} {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.start self x f m).eval
      (Twin.Body.Kernel.native.Verifier.start self x f m).entry q = Result.ok (out, rest)) :
    native.Verifier.start self x f m = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.start.eq_body native.Verifier.start

/-- Direct-premise source equation for `native.Verifier.fix_go`. -/
theorem native.Verifier.fix_go_src {self : native.Verifier} {x : native.Fix} {g fuel s h : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.fix_go self x g fuel s h).eval
      (Twin.Body.Kernel.native.Verifier.fix_go self x g fuel s h).entry q = Result.ok (out, rest)) :
    native.Verifier.fix_go self x g fuel s h = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.fix_go.eq_body native.Verifier.fix_go

/-- Direct-premise source equation for `native.Verifier.go_lam`. -/
theorem native.Verifier.go_lam_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {g : U32} {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.go_lam self x f g).eval
      (Twin.Body.Kernel.native.Verifier.go_lam self x f g).entry q = Result.ok (out, rest)) :
    native.Verifier.go_lam self x f g = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.go_lam.eq_body native.Verifier.go_lam

/-- Direct-premise source equation for `native.Verifier.fuel_ty`. -/
theorem native.Verifier.fuel_ty_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_ty self x f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_ty self x f).entry q = Result.ok (out, rest)) :
    native.Verifier.fuel_ty self x f = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.fuel_ty.eq_body native.Verifier.fuel_ty

/-- Direct-premise source equation for `native.Verifier.step_ty`. -/
theorem native.Verifier.step_ty_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.step_ty self x f).eval
      (Twin.Body.Kernel.native.Verifier.step_ty self x f).entry q = Result.ok (out, rest)) :
    native.Verifier.step_ty self x f = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.step_ty.eq_body native.Verifier.step_ty

/-- Direct-premise source equation for `native.Verifier.step_lam`. -/
theorem native.Verifier.step_lam_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {g : U32} {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.step_lam self x f g).eval
      (Twin.Body.Kernel.native.Verifier.step_lam self x f g).entry q = Result.ok (out, rest)) :
    native.Verifier.step_lam self x f g = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.step_lam.eq_body native.Verifier.step_lam

/-- Direct-premise source equation for `native.Verifier.fun_ty`. -/
theorem native.Verifier.fun_ty_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.fun_ty self x f).eval
      (Twin.Body.Kernel.native.Verifier.fun_ty self x f).entry q = Result.ok (out, rest)) :
    native.Verifier.fun_ty self x f = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.fun_ty.eq_body native.Verifier.fun_ty

/-- Direct-premise source equation for `native.Verifier.decidable`. -/
theorem native.Verifier.decidable_src {self : native.Verifier} {l : native.Logic} {p : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.decidable self l p).eval
      (Twin.Body.Kernel.native.Verifier.decidable self l p).entry q = Result.ok (out, rest)) :
    native.Verifier.decidable self l p = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.decidable.eq_body native.Verifier.decidable

/-- Direct-premise source equation for `native.Verifier.fix_context`. -/
theorem native.Verifier.fix_context_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {out : (Array (U32 × U32) 4#usize × Array U32 4#usize) × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.fix_context self x f).eval
      (Twin.Body.Kernel.native.Verifier.fix_context self x f).entry q = Result.ok (out, rest)) :
    native.Verifier.fix_context self x f = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.fix_context.eq_body native.Verifier.fix_context

/-- Direct-premise source equation for `native.Verifier.descent`. -/
theorem native.Verifier.descent_src {self : native.Verifier} {x : native.Fix}
    {args : Array U32 5#usize} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.descent self x args).eval
      (Twin.Body.Kernel.native.Verifier.descent self x args).entry q = Result.ok (out, rest)) :
    native.Verifier.descent self x args = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.descent.eq_body native.Verifier.descent

/-- Direct-premise source equation for `native.Verifier.recursion`. -/
theorem native.Verifier.recursion_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {g k s hs : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.recursion self x f g k s hs).eval
      (Twin.Body.Kernel.native.Verifier.recursion self x f g k s hs).entry q = Result.ok (out, rest)) :
    native.Verifier.recursion self x f g k s hs = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.recursion.eq_body native.Verifier.recursion

/-- Direct-premise source equation for `native.Verifier.fuel_lemma`. -/
theorem native.Verifier.fuel_lemma_src {self : native.Verifier} {f : native.Fuel}
    {args : Array U32 6#usize} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_lemma self f args).eval
      (Twin.Body.Kernel.native.Verifier.fuel_lemma self f args).entry q = Result.ok (out, rest)) :
    native.Verifier.fuel_lemma self f args = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.fuel_lemma.eq_body native.Verifier.fuel_lemma

/-- Direct-premise source equation for `native.Verifier.lt_succ_self`. -/
theorem native.Verifier.lt_succ_self_src {self : native.Verifier} {f : native.Fuel} {x : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.lt_succ_self self f x).eval
      (Twin.Body.Kernel.native.Verifier.lt_succ_self self f x).entry q = Result.ok (out, rest)) :
    native.Verifier.lt_succ_self self f x = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.lt_succ_self.eq_body native.Verifier.lt_succ_self

/-- Direct-premise source equation for `native.Verifier.reflects_decide`. -/
theorem native.Verifier.reflects_decide_src {self : native.Verifier} {l : native.Logic} {p d : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.reflects_decide self l p d).eval
      (Twin.Body.Kernel.native.Verifier.reflects_decide self l p d).entry q = Result.ok (out, rest)) :
    native.Verifier.reflects_decide self l p d = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.reflects_decide.eq_body native.Verifier.reflects_decide

/-- Direct-premise source equation for `native.Verifier.reflects`. -/
theorem native.Verifier.reflects_src {self : native.Verifier} {l : native.Logic} {b p : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.reflects self l b p).eval
      (Twin.Body.Kernel.native.Verifier.reflects self l b p).entry q = Result.ok (out, rest)) :
    native.Verifier.reflects self l b p = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.reflects.eq_body native.Verifier.reflects

/-- Direct-premise source equation for `native.Verifier.intro`. -/
theorem native.Verifier.intro_src {self : native.Verifier} {l : native.Logic} {p b r : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.intro self l p b r).eval
      (Twin.Body.Kernel.native.Verifier.intro self l p b r).entry q = Result.ok (out, rest)) :
    native.Verifier.intro self l p b r = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.intro.eq_body native.Verifier.intro

/-- Direct-premise source equation for `native.Verifier.relation`. -/
theorem native.Verifier.relation_src {self : native.Verifier} {rel : native.Relation} {a b : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.relation self rel a b).eval
      (Twin.Body.Kernel.native.Verifier.relation self rel a b).entry q = Result.ok (out, rest)) :
    native.Verifier.relation self rel a b = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.relation.eq_body native.Verifier.relation

/-- Direct-premise source equation for `native.Verifier.op_lam`. -/
theorem native.Verifier.op_lam_src {self : native.Verifier} {x : native.Fix} {f : native.Fuel}
    {op : U32} {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.op_lam self x f op).eval
      (Twin.Body.Kernel.native.Verifier.op_lam self x f op).entry q = Result.ok (out, rest)) :
    native.Verifier.op_lam self x f op = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.op_lam.eq_body native.Verifier.op_lam

/-- Direct-premise source equation for `native.Verifier.euclid_call`. -/
theorem native.Verifier.euclid_call_src {self : native.Verifier} {e : native.Euclid}
    {m n r h : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_call self e m n r h).eval
      (Twin.Body.Kernel.native.Verifier.euclid_call self e m n r h).entry q = Result.ok (out, rest)) :
    native.Verifier.euclid_call self e m n r h = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.euclid_call.eq_body native.Verifier.euclid_call

/-- Direct-premise source equation for `native.Verifier.euclid_on_false`. -/
theorem native.Verifier.euclid_on_false_src {self : native.Verifier} {e : native.Euclid}
    {m n r : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_on_false self e m n r).eval
      (Twin.Body.Kernel.native.Verifier.euclid_on_false self e m n r).entry q = Result.ok (out, rest)) :
    native.Verifier.euclid_on_false self e m n r = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.euclid_on_false.eq_body native.Verifier.euclid_on_false

/-- Direct-premise source equation for `native.Verifier.euclid_body`. -/
theorem native.Verifier.euclid_body_src {self : native.Verifier} {e : native.Euclid}
    {m n r : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_body self e m n r).eval
      (Twin.Body.Kernel.native.Verifier.euclid_body self e m n r).entry q = Result.ok (out, rest)) :
    native.Verifier.euclid_body self e m n r = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.euclid_body.eq_body native.Verifier.euclid_body

/-- Direct-premise source equation for `native.Verifier.euclid_lam`. -/
theorem native.Verifier.euclid_lam_src {self : native.Verifier} {e : native.Euclid}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_lam self e).eval
      (Twin.Body.Kernel.native.Verifier.euclid_lam self e).entry q = Result.ok (out, rest)) :
    native.Verifier.euclid_lam self e = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.euclid_lam.eq_body native.Verifier.euclid_lam

/-- Direct-premise source equation for `native.Verifier.mod_short`. -/
theorem native.Verifier.mod_short_src {self : native.Verifier} {f : native.Fuel}
    {l : native.Logic} {x y : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.mod_short self f l x y).eval
      (Twin.Body.Kernel.native.Verifier.mod_short self f l x y).entry q = Result.ok (out, rest)) :
    native.Verifier.mod_short self f l x y = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.mod_short.eq_body native.Verifier.mod_short

/-- Direct-premise source equation for `native.Verifier.mod_fits`. -/
theorem native.Verifier.mod_fits_src {self : native.Verifier} {f : native.Fuel}
    {core1 x y : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.mod_fits self f core1 x y).eval
      (Twin.Body.Kernel.native.Verifier.mod_fits self f core1 x y).entry q = Result.ok (out, rest)) :
    native.Verifier.mod_fits self f core1 x y = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.mod_fits.eq_body native.Verifier.mod_fits

/-- Direct-premise source equation for `native.Verifier.mod_branch`. -/
theorem native.Verifier.mod_branch_src {self : native.Verifier} {f : native.Fuel}
    {l : native.Logic} {core1 x y : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.mod_branch self f l core1 x y).eval
      (Twin.Body.Kernel.native.Verifier.mod_branch self f l core1 x y).entry q = Result.ok (out, rest)) :
    native.Verifier.mod_branch self f l core1 x y = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.mod_branch.eq_body native.Verifier.mod_branch

/-- Direct-premise source equation for `native.Verifier.impl.zero`. -/
theorem native.Verifier.impl.zero_src {self : native.Verifier}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.impl.zero self).eval
      (Twin.Body.Kernel.native.Verifier.impl.zero self).entry q = Result.ok (out, rest)) :
    native.Verifier.impl.zero self = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.impl.zero.eq_body native.Verifier.impl.zero

/-- Direct-premise source equation for `native.Verifier.fuel_context`. -/
theorem native.Verifier.fuel_context_src {self : native.Verifier} {f : native.Fuel}
    {out : (Array (U32 × U32) 5#usize × Array U32 5#usize) × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_context self f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_context self f).entry q = Result.ok (out, rest)) :
    native.Verifier.fuel_context self f = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.fuel_context.eq_body native.Verifier.fuel_context

/-- Direct-premise source equation for `native.Verifier.base_case`. -/
theorem native.Verifier.base_case_src {self : native.Verifier} {r : native.Recursion} {x : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.base_case self r x).eval
      (Twin.Body.Kernel.native.Verifier.base_case self r x).entry q = Result.ok (out, rest)) :
    native.Verifier.base_case self r x = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.base_case.eq_body native.Verifier.base_case

/-- Direct-premise source equation for `native.Verifier.on_short`. -/
theorem native.Verifier.on_short_src {self : native.Verifier} {f : native.Fuel}
    {l : native.Logic} {r : native.Recursion} {y x : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.on_short self f l r y x).eval
      (Twin.Body.Kernel.native.Verifier.on_short self f l r y x).entry q = Result.ok (out, rest)) :
    native.Verifier.on_short self f l r y x = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.on_short.eq_body native.Verifier.on_short

/-- Direct-premise source equation for `native.Verifier.step`. -/
theorem native.Verifier.step_src {self : native.Verifier} {r : native.Recursion} {e : U32}
    {out : U32 × native.Verifier} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.step self r e).eval
      (Twin.Body.Kernel.native.Verifier.step self r e).entry q = Result.ok (out, rest)) :
    native.Verifier.step self r e = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.step.eq_body native.Verifier.step

/-- Direct-premise source equation for `native.Verifier.go`. -/
theorem native.Verifier.go_src {self : native.Verifier} {r : native.Recursion}
    {args : Array U32 5#usize} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.go self r args).eval
      (Twin.Body.Kernel.native.Verifier.go self r args).entry q = Result.ok (out, rest)) :
    native.Verifier.go self r args = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.go.eq_body native.Verifier.go

/-- Direct-premise source equation for `native.Verifier.on_fits`. -/
theorem native.Verifier.on_fits_src {self : native.Verifier} {f : native.Fuel}
    {r : native.Recursion} {args : Array U32 5#usize} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.on_fits self f r args).eval
      (Twin.Body.Kernel.native.Verifier.on_fits self f r args).entry q = Result.ok (out, rest)) :
    native.Verifier.on_fits self f r args = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.on_fits.eq_body native.Verifier.on_fits

/-- Direct-premise source equation for `native.Verifier.on_zero`. -/
theorem native.Verifier.on_zero_src {self : native.Verifier} {f : native.Fuel}
    {l : native.Logic} {r : native.Recursion} {x y : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.on_zero self f l r x y).eval
      (Twin.Body.Kernel.native.Verifier.on_zero self f l r x y).entry q = Result.ok (out, rest)) :
    native.Verifier.on_zero self f l r x y = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.on_zero.eq_body native.Verifier.on_zero

/-- Direct-premise source equation for `native.Verifier.on_positive`. -/
theorem native.Verifier.on_positive_src {self : native.Verifier} {f : native.Fuel}
    {r : native.Recursion} {x y : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF self.en.t.scope) (hlevels : ArenaWF self.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.on_positive self f r x y).eval
      (Twin.Body.Kernel.native.Verifier.on_positive self f r x y).entry q = Result.ok (out, rest)) :
    native.Verifier.on_positive self f r x y = Result.ok out ∧
      TermStoreWF out.2.en.t.scope ∧ out.2.en.t.u = self.en.t.u := by
  vsrcP Twin.Body.Kernel.native.Verifier.on_positive.eq_body native.Verifier.on_positive

end VSrcTactic

end Leap.Host.Transfer
