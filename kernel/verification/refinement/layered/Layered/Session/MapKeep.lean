import Layered.Session.Alloc
import Layered.Check.Instantiate

/-!
# The level map stays unpacked

Only interning writes the level map, and interning never packs its base (`level_store_intern_flat`). Every construction that writes levels (substitution, `instantiate_levels`, level interning in a checker) therefore keeps the map's base unpacked, and so do writes to the expression scope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Layered.Check

namespace Layered.Session

theorem make_max_flat (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {x y : U32} {o : Option U32}
    (h : verified_level_store.make_max a m x y = Result.ok (o, a', m')) : m'.base.flat = m.base.flat := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  exact level_store_intern_flat hArc h

theorem make_imax_flat (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {x y : U32} {o : Option U32}
    (h : verified_level_store.make_imax a m x y = Result.ok (o, a', m')) : m'.base.flat = m.base.flat := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · exact make_max_flat hArc h
  · exact level_store_intern_flat hArc h

theorem substitute_flat (hArc : ArcGetMutLaw) (params args : Slice U32) :
    ∀ (source : verified_arena.Arena level_ast.Univ) (hints : verified_interner.Interner level_ast.Univ U32)
      (index : U32) out, verified_level_subst.substitute source hints index params args = Result.ok out →
      out.2.2.base.flat = hints.base.flat := by
  partial_induct verified_level_subst.substitute
  intro loop ih source hints index out h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨node, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hS : ∀ t, s = Sum.inr t → t.2.2.base.flat = hints.base.flat := by
    intro t ht
    subst ht
    cases node with
    | Zero => cases Result.ok_injective hs; rfl
    | Param nm =>
      simp only at hs
      obtain ⟨res, -, hs⟩ := bind_eq_ok hs
      cases res <;> (cases Result.ok_injective hs; rfl)
    | Succ c =>
      simp only at hs
      obtain ⟨⟨o, s1, h1⟩, hsub, hs⟩ := bind_eq_ok hs
      cases o with
      | none => cases Result.ok_injective hs; exact ih _ _ _ _ hsub
      | some a =>
        obtain ⟨⟨res, s2, h2⟩, hint, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        exact (level_store_intern_flat hArc hint).trans (ih _ _ _ _ hsub)
    | Max l r => cases Result.ok_injective hs
    | IMax l r => cases Result.ok_injective hs
  cases s with
  | inr t =>
    cases Result.ok_injective h
    exact hS _ rfl
  | inl t =>
    obtain ⟨node1, left, right⟩ := t
    simp only at h
    obtain ⟨⟨o, s1, h1⟩, hl, h⟩ := bind_eq_ok h
    cases o with
    | none => cases Result.ok_injective h; exact ih _ _ _ _ hl
    | some a =>
      obtain ⟨⟨o1, s2, h2⟩, hr, h⟩ := bind_eq_ok h
      have e : h2.base.flat = hints.base.flat := (ih _ _ _ _ hr).trans (ih _ _ _ _ hl)
      cases o1 with
      | none => cases Result.ok_injective h; exact e
      | some b =>
        split at h
        · exact (make_max_flat hArc h).trans e
        · exact (make_imax_flat hArc h).trans e

theorem terms_subst_level_mapKeep (hArc : ArcGetMutLaw) {t t' : term.Terms} {l i : U32} {ps us : Slice U32}
    (h : term.Terms.subst_level t l ps us = Result.ok (i, t')) : MapKeep t t' := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨i0, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.subst_level at hu
  dsimp only at hu
  split at hu
  · obtain ⟨⟨o, a, m⟩, hsub, hu⟩ := bind_eq_ok hu
    obtain ⟨i1, -, hu⟩ := bind_eq_ok hu
    cases Result.ok_injective hu
    exact substitute_flat hArc ps us _ _ _ _ hsub
  · obtain ⟨_, _, hu⟩ := bind_eq_ok hu
    simp at hu

theorem subst_levels_loop_mapKeep (hArc : ArcGetMutLaw) (ps us : Slice U32) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (out : alloc.vec.Vec U32) res,
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = Result.ok res → MapKeep t res.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t out res h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact .refl _
  | some l =>
    obtain ⟨⟨i, t1⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨out1, -, h⟩ := bind_eq_ok h
    exact (terms_subst_level_mapKeep hArc hs).trans (ih _ _ _ _ h)

theorem subst_levels_mapKeep (hArc : ArcGetMutLaw) {t t' : term.Terms} {ls ps us : Slice U32}
    {ua : expr_ast.universe_args.UniverseArgs}
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok (ua, t')) : MapKeep t t' := by
  unfold term.Terms.instantiate_levels.subst_levels at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, out1⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨ua1, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact subst_levels_loop_mapKeep hArc ps us _ _ _ _ hl

theorem instantiate_go_mapKeep (hArc : ArcGetMutLaw) (ps us : Slice U32) :
    ∀ (t : term.Terms) (e : U32) (cache : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global) out,
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out → MapKeep t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro loop ih t e cache out h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | some r => cases Result.ok_injective h; exact .refl _
    | none =>
      simp only at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨i1, -, h⟩ := bind_eq_ok h
      obtain ⟨n, -, h⟩ := bind_eq_ok h
      obtain ⟨n1, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨t1, cache1, n2⟩, hn, h⟩ := bind_eq_ok h
      have h1 : MapKeep t t1 := by
        cases n1 with
        | «Sort» l =>
          obtain ⟨⟨i2, t2⟩, hs, hn⟩ := bind_eq_ok hn
          cases Result.ok_injective hn
          exact terms_subst_level_mapKeep hArc hs
        | Const n3 ls =>
          obtain ⟨s1, -, hn⟩ := bind_eq_ok hn
          obtain ⟨⟨ua, t2⟩, hs, hn⟩ := bind_eq_ok hn
          cases Result.ok_injective hn
          exact subst_levels_mapKeep hArc hs
        | App a b | Lam a b | Pi a b =>
          obtain ⟨⟨i2, t2, c2⟩, h2, hn⟩ := bind_eq_ok hn
          obtain ⟨⟨i3, t3, c3⟩, h3, hn⟩ := bind_eq_ok hn
          cases Result.ok_injective hn
          exact (ih _ _ _ _ h2).trans (ih _ _ _ _ h3)
        | Let a b c =>
          obtain ⟨⟨i2, t2, c2⟩, h2, hn⟩ := bind_eq_ok hn
          obtain ⟨⟨i3, t3, c3⟩, h3, hn⟩ := bind_eq_ok hn
          obtain ⟨⟨i4, t4, c4⟩, h4, hn⟩ := bind_eq_ok hn
          cases Result.ok_injective hn
          exact ((ih _ _ _ _ h2).trans (ih _ _ _ _ h3)).trans (ih _ _ _ _ h4)
        | Proj n3 i2 a =>
          obtain ⟨⟨i3, t2, c2⟩, h2, hn⟩ := bind_eq_ok hn
          cases Result.ok_injective hn
          exact ih _ _ _ _ h2
        | _ => cases Result.ok_injective hn; exact .refl _
      obtain ⟨s1, -, h⟩ := bind_eq_ok h
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨n3, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact h1
      · obtain ⟨⟨r, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact h1.trans (terms_node_mapKeep hnode)
  · cases Result.ok_injective h; exact .refl _

theorem instantiate_levels_mapKeep (hArc : ArcGetMutLaw) {t t' : term.Terms} {e r : U32} {ps us : Slice U32}
    (h : term.Terms.instantiate_levels t e ps us = Result.ok (r, t')) : MapKeep t t' := by
  unfold term.Terms.instantiate_levels at h
  unwind h
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact .refl _)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       exact instantiate_go_mapKeep hArc ps us _ _ _ _ ‹_›)

end Layered.Session
