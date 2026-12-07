import Layered.Check.TermsPrivExt
import Layered.Terms.Builders

/-! Physical readings of native verifier builders in the term store their call returns. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

structure BuiltTerm (before after : term.Terms) (e : U32) (raw : RawTerm) : Prop where
  growth : TermsPrivExt before after
  metas : ArenaExtends before.scope.«meta» after.scope.«meta»
  reads : RawTermDenotes (arenaCell after.scope.nodes) e raw
  u : after.u = before.u

theorem BuiltTerm.bound {a b : term.Terms} {e : U32} {raw : RawTerm} (h : BuiltTerm a b e raw) :
    e.val < arenaLen b.scope.nodes := rawTermDenotes_lt h.growth.1.terms.nodesWF h.reads

theorem BuiltTerm.before {a b c : term.Terms} {e : U32} {raw : RawTerm}
    (built : BuiltTerm b c e raw) (ab : TermsPrivExt a b)
    (metas : ArenaExtends a.scope.«meta» b.scope.«meta») (u : b.u = a.u) : BuiltTerm a c e raw :=
  ⟨ab.trans built.growth, metas.trans built.metas, built.reads, built.u.trans u⟩

theorem built_node {a b : term.Terms} {nd : expr_ast.Node} {e : U32} {raw : RawTerm}
    (base : TermsPrivExt a a) (call : term.Terms.node a nd = ok (e, b))
    (reads : RawOfNode (arenaCell a.scope.nodes) nd raw) : BuiltTerm a b e raw := by
  obtain ⟨growth, _⟩ := terms_node_priv_ext base call reads
  exact ⟨growth, terms_node_meta_ext base.1.terms.metasWF growth.1.terms.metasWF call,
    (node_raw base.1.terms.wf reads call).2.2.2, (terms_node_scope call).u⟩

private theorem built_constant {a b : term.Terms} {n i : U32} {us : Slice U32}
    (base : TermsPrivExt a a) (call : term.Terms.constant a n us = ok (i, b)) :
    BuiltTerm a b i (.const n us.val) := by
  unfold term.Terms.constant at call
  obtain ⟨args, array, node⟩ := bind_eq_ok call
  rw [← universe_args_toList array]
  exact built_node base node rfl

theorem verifier_c_term {v w : native.Verifier} {n i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.c v n = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.const n []) := by
  unfold native.Verifier.c at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨handle, t⟩, build, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_constant base build⟩

theorem verifier_hole_term {v w : native.Verifier} {p i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.hole v = ok ((p, i), w)) :
    p = v.next ∧ w = {v with en := {v.en with t := w.en.t}, next := U32.wrapping_add p 1#u32} ∧
    BuiltTerm v.en.t w.en.t i (.free p) := by
  unfold native.Verifier.hole at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨handle, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl, built_node base node rfl⟩

theorem verifier_lit_term {v w : native.Verifier} {k i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.lit v k = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.natLit k.val) := by
  unfold native.Verifier.lit at call
  simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from, lift, bind_ok] at call
  obtain ⟨⟨handle, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node rfl⟩

theorem verifier_prop_term {v w : native.Verifier} {i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.prop v = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.sort 0#u32) := by
  unfold native.Verifier.prop at call
  obtain ⟨⟨handle, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node rfl⟩

private theorem inputs_bounded {t : term.Terms} {xs : List U32} {rs : List RawTerm}
    (wf : InMemoryArenaWF t.scope.nodes)
    (args : List.Forall₂ (RawTermDenotes (arenaCell t.scope.nodes)) xs rs) :
    ∀ x ∈ xs, x.val < arenaLen t.scope.nodes := by
  induction args with
  | nil => simp
  | cons hd _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | tail
    · exact rawTermDenotes_lt wf hd
    · exact ih _ tail

theorem verifier_app_term {v w : native.Verifier} {f i : U32} {args : Slice U32}
    {head : RawTerm} {operands : List RawTerm} (base : TermsPrivExt v.en.t v.en.t)
    (hhead : RawTermDenotes (arenaCell v.en.t.scope.nodes) f head)
    (hargs : List.Forall₂ (RawTermDenotes (arenaCell v.en.t.scope.nodes)) args.val operands)
    (call : native.Verifier.app v f args = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧
    BuiltTerm v.en.t w.en.t i (operands.foldl .app head) := by
  unfold native.Verifier.app at call
  obtain ⟨⟨handle, t⟩, build, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨growth, _⟩ := terms_apps_priv_ext base (rawTermDenotes_lt base.1.terms.nodesWF hhead)
    (inputs_bounded base.1.terms.nodesWF hargs) build
  exact ⟨rfl, growth, terms_apps_meta_ext base.1.terms.metasWF growth.1.terms.metasWF build,
    (apps_raw base.1.terms.wf hhead hargs build).2.2.2, (apps_scope build).u⟩

theorem verifier_c1_term {v w : native.Verifier} {n i : U32} {k : Usize}
    (base : TermsPrivExt v.en.t v.en.t) (call : native.Verifier.c1 v n k = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧
    BuiltTerm v.en.t w.en.t i (.const n (List.replicate k.val v.one)) := by
  unfold native.Verifier.c1 at call
  obtain ⟨vec, copied, call⟩ := bind_eq_ok call
  have copies := alloc.vec.from_elem_spec core.clone.CloneU32 v.one k rfl
  rw [copied, WP.spec_ok] at copies
  obtain ⟨⟨handle, t⟩, build, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, by simpa only [alloc.vec.Vec.deref, Slice.from_val, copies.1] using built_constant base build⟩

theorem verifier_app2_term {v w : native.Verifier} {n a b i : U32} {ra rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t)
    (left : RawTermDenotes (arenaCell v.en.t.scope.nodes) a ra)
    (right : RawTermDenotes (arenaCell v.en.t.scope.nodes) b rb)
    (call : native.Verifier.app2 v n a b = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.app (.app (.const n []) ra) rb) := by
  unfold native.Verifier.app2 at call
  obtain ⟨⟨f, u⟩, buildName, call⟩ := bind_eq_ok call
  simp only [lift, bind_ok] at call
  obtain ⟨fu, head⟩ := verifier_c_term base buildName
  obtain ⟨fw, app⟩ := verifier_app_term (TermsPrivExt.of_base head.growth.1 head.growth.2.1 head.growth.2.2.1)
    head.reads (args := Array.to_slice (Array.make 2#usize [a, b] rfl)) (operands := [ra, rb]) (by
      simp only [Array.to_slice, Slice.from_val, Array.make]
      exact .cons (left.mono head.growth.nodesExt) (.cons (right.mono head.growth.nodesExt) .nil)) call
  exact ⟨by conv_lhs => rw [fw, fu], app.before head.growth head.metas head.u⟩

theorem verifier_succ_term {v w : native.Verifier} {a i : U32} {ra : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (arg : RawTermDenotes (arenaCell v.en.t.scope.nodes) a ra)
    (call : native.Verifier.impl.succ v a = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.app (.const v.succ []) ra) := by
  unfold native.Verifier.impl.succ at call
  obtain ⟨⟨f, u⟩, buildName, call⟩ := bind_eq_ok call
  simp only [lift, bind_ok] at call
  obtain ⟨fu, head⟩ := verifier_c_term base buildName
  obtain ⟨fw, app⟩ := verifier_app_term (TermsPrivExt.of_base head.growth.1 head.growth.2.1 head.growth.2.2.1)
    head.reads (args := Array.to_slice (Array.make 1#usize [a] rfl)) (operands := [ra]) (by
      simp only [Array.to_slice, Slice.from_val, Array.make]
      exact .cons (arg.mono head.growth.nodesExt) .nil) call
  exact ⟨by conv_lhs => rw [fw, fu], app.before head.growth head.metas head.u⟩

theorem verifier_bool_lit_term {v w : native.Verifier} {bit : Bool} {i : U32}
    (base : TermsPrivExt v.en.t v.en.t) (call : native.Verifier.bool_lit v bit = ok (some i, w)) :
    ∃ b no yes, v.boolean = some (b, no, yes) ∧ w = {v with en := {v.en with t := w.en.t}} ∧
      BuiltTerm v.en.t w.en.t i (.const (if bit then yes else no) []) := by
  unfold native.Verifier.bool_lit at call
  cases found : v.boolean with
  | none => simp [found] at call
  | some triple =>
    obtain ⟨b, no, yes⟩ := triple
    simp only [found] at call
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at call ⊢
    all_goals
      obtain ⟨⟨h, u⟩, build, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨b, no, yes, rfl, by simpa only [found] using verifier_c_term base build⟩

theorem verifier_arrow_term {v w : native.Verifier} {dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (arenaCell v.en.t.scope.nodes) dom rd)
    (term : RawTermDenotes (arenaCell v.en.t.scope.nodes) body rb)
    (call : native.Verifier.arrow v dom body = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.pi rd rb) := by
  unfold native.Verifier.arrow at call
  obtain ⟨⟨j, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node ⟨rd, rb, rfl, domain, term⟩⟩

theorem verifier_konst_term {v w : native.Verifier} {dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (arenaCell v.en.t.scope.nodes) dom rd)
    (term : RawTermDenotes (arenaCell v.en.t.scope.nodes) body rb)
    (call : native.Verifier.konst v dom body = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.lam rd rb) := by
  unfold native.Verifier.konst at call
  obtain ⟨⟨j, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node ⟨rd, rb, rfl, domain, term⟩⟩

private theorem verifier_abstract_body {t out : term.Terms} {body p j : U32} {rb : RawTerm}
    (base : TermsPrivExt t t) (term : RawTermDenotes (arenaCell t.scope.nodes) body rb)
    (call : Kernel.term.Terms.abstract_free t body p 0#u32 = ok (j, out)) : BuiltTerm t out j (rb.close p 0) := by
  obtain ⟨growth, _⟩ := terms_abstract_free_priv_ext base (rawTermDenotes_lt base.1.terms.nodesWF term) call
  exact ⟨growth, terms_abstract_free_meta_ext base.1.terms.metasWF growth.1.terms.metasWF call,
    (abstract_free_ok base.1 call).2.2.2 _ term, (abstract_free_scope call).u⟩

theorem verifier_pi_term {v w : native.Verifier} {p dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (arenaCell v.en.t.scope.nodes) dom rd)
    (term : RawTermDenotes (arenaCell v.en.t.scope.nodes) body rb)
    (call : native.Verifier.pi v p dom body = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.pi rd (rb.close p 0)) := by
  unfold native.Verifier.pi at call
  obtain ⟨⟨j, t⟩, ab, call⟩ := bind_eq_ok call
  obtain ⟨⟨i', t'⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have closed := verifier_abstract_body base term ab
  have post := built_node (TermsPrivExt.of_base closed.growth.1 closed.growth.2.1 closed.growth.2.2.1)
    (raw := .pi rd (rb.close p 0)) node ⟨rd, _, rfl, domain.mono closed.growth.nodesExt, closed.reads⟩
  exact ⟨rfl, post.before closed.growth closed.metas closed.u⟩

theorem verifier_lam_term {v w : native.Verifier} {p dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (arenaCell v.en.t.scope.nodes) dom rd)
    (term : RawTermDenotes (arenaCell v.en.t.scope.nodes) body rb)
    (call : native.Verifier.lam v p dom body = ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.lam rd (rb.close p 0)) := by
  unfold native.Verifier.lam at call
  obtain ⟨⟨j, t⟩, ab, call⟩ := bind_eq_ok call
  obtain ⟨⟨i', t'⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have closed := verifier_abstract_body base term ab
  have post := built_node (TermsPrivExt.of_base closed.growth.1 closed.growth.2.1 closed.growth.2.2.1)
    (raw := .lam rd (rb.close p 0)) node ⟨rd, _, rfl, domain.mono closed.growth.nodesExt, closed.reads⟩
  exact ⟨rfl, post.before closed.growth closed.metas closed.u⟩

end Layered.Check
