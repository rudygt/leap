import Layered.Check.Instantiate

/-! Term and universe arena growth across private builder calls. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `t₁` privately extends `t₀`: preserves `StoreOK`, `LevelArenaWF`, `InstOK`, the `.base` and
`.private` fields of `nodes`/`meta`/`levels`, and monotonically extends `nodes` and `levels`. -/
def TermsPrivExt (t₀ t₁ : term.Terms) : Prop :=
  StoreOK t₁.u.levels t₁.scope ∧
  LevelArenaWF t₁.u.levels ∧
  InstOK t₁ ∧
  t₁.scope.nodes.base = t₀.scope.nodes.base ∧
  t₁.scope.«meta».base = t₀.scope.«meta».base ∧
  t₁.u.levels.base = t₀.u.levels.base ∧
  t₁.scope.nodes.private = t₀.scope.nodes.private ∧
  t₁.scope.«meta».private = t₀.scope.«meta».private ∧
  t₁.u.levels.private = t₀.u.levels.private ∧
  ArenaExtends t₀.scope.nodes t₁.scope.nodes ∧
  ArenaExtends t₀.u.levels t₁.u.levels

theorem TermsPrivExt.of_base {t : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) :
    TermsPrivExt t t :=
  ⟨hok, hlw, hinst, rfl, rfl, rfl, rfl, rfl, rfl, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem TermsPrivExt.nodesExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.scope.nodes t₁.scope.nodes :=
  h.2.2.2.2.2.2.2.2.2.1

theorem TermsPrivExt.levelsExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.u.levels t₁.u.levels :=
  h.2.2.2.2.2.2.2.2.2.2

theorem TermsPrivExt.trans {t₀ t₁ t₂ : term.Terms}
    (h1 : TermsPrivExt t₀ t₁) (h2 : TermsPrivExt t₁ t₂) : TermsPrivExt t₀ t₂ :=
  ⟨h2.1, h2.2.1, h2.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
    h1.nodesExt.trans h2.nodesExt,
    h1.levelsExt.trans h2.levelsExt⟩

structure ArenaGrowth {α : Type} (a b : verified_arena.Arena α) : Prop where
  base : b.base = a.base
  privacy : b.private = a.private
  tail : a.tail.val <+: b.tail.val

theorem ArenaGrowth.refl {α : Type} (a : verified_arena.Arena α) : ArenaGrowth a a :=
  ⟨rfl, rfl, ⟨[], List.append_nil _⟩⟩

theorem ArenaGrowth.trans {α : Type} {a b c : verified_arena.Arena α}
    (h : ArenaGrowth a b) (k : ArenaGrowth b c) : ArenaGrowth a c :=
  ⟨k.base.trans h.base, k.privacy.trans h.privacy, h.tail.trans k.tail⟩

private theorem arena_push_growth {α : Type} {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = ok b) : ArenaGrowth a b := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, pushed, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, [x], (Leap.Refinement.Models.vec_push_val pushed).symm⟩

theorem rawTermDenotes_lt {A : verified_arena.Arena expr_ast.Node} (hw : InMemoryArenaWF A)
    {e : U32} {r : RawTerm} (h : RawTermDenotes (arenaCell A) e r) : e.val < arenaLen A := by
  cases h <;> exact arenaCell_some_lt hw ‹_›

private theorem level_intern_growth {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    ArenaGrowth a a' := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); rfl
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; exact .refl _
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact .refl _
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact arena_push_growth ha1
    | inr p =>
      have hp := hsEq p rfl
      cases Result.ok_injective h
      dsimp only at hp
      rw [hp]; exact .refl _
  · cases Result.ok_injective h; exact .refl _

/-- The worker may append to the tails of its three arenas. -/
structure TermArenaGrowth (a b : term.Terms) : Prop where
  nodes : ArenaGrowth a.scope.nodes b.scope.nodes
  metas : ArenaGrowth a.scope.«meta» b.scope.«meta»
  levels : ArenaGrowth a.u.levels b.u.levels

theorem TermArenaGrowth.refl (a : term.Terms) : TermArenaGrowth a a :=
  ⟨.refl _, .refl _, .refl _⟩

theorem TermArenaGrowth.trans {a b c : term.Terms} (h : TermArenaGrowth a b) (k : TermArenaGrowth b c) :
    TermArenaGrowth a c := ⟨h.nodes.trans k.nodes, h.metas.trans k.metas, h.levels.trans k.levels⟩

theorem term_level_arena_growth {a b : term.Terms} {node i}
    (call : term.Terms.level a node = ok (i, b)) : TermArenaGrowth a b := by
  unfold term.Terms.level at call
  obtain ⟨⟨_, _⟩, level, call⟩ := bind_eq_ok call
  unfold term.Universes.level at level
  obtain ⟨⟨_, _, _⟩, intern, level⟩ := bind_eq_ok level
  obtain ⟨_, _, level⟩ := bind_eq_ok level
  cases Result.ok_injective level
  cases Result.ok_injective call
  exact ⟨.refl _, .refl _, level_intern_growth intern⟩

theorem terms_level_priv_ext {t₀ t₁ t₂ : term.Terms} {n : level_ast.Univ} {r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.level t₁ n = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  obtain ⟨ht2, hok2, hlw2, hinst2, hxL, _⟩ := terms_level_ok hExt.1 hExt.2.1 hExt.2.2.1 h
  have hbp := (term_level_arena_growth h).levels
  have hsc : t₂.scope = t₁.scope := by rw [ht2]
  exact hExt.trans ⟨hok2, hlw2, hinst2, by rw [hsc], by rw [hsc], hbp.base,
    by rw [hsc], by rw [hsc], hbp.privacy, by rw [hsc]; exact ArenaExtends.refl _, hxL⟩

theorem terms_succ_priv_ext {t₀ t₁ t₂ : term.Terms} {a r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.succ t₁ a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  unfold term.Terms.succ term.Universes.succ at h
  exact terms_level_priv_ext hExt h

theorem ArenaGrowth.cells {α : Type} {a b : verified_arena.Arena α}
    (h : ArenaGrowth a b) (wa : InMemoryArenaWF a) (wb : InMemoryArenaWF b) : ArenaExtends a b := by
  intro i x cell
  obtain ⟨suffix, hs⟩ := h.tail
  rw [arenaCell_eq_append wa] at cell
  have bound := (List.getElem?_eq_some_iff.mp cell).1
  rw [arenaCell_eq_append wb, h.base, ← hs, ← List.append_assoc, List.getElem?_append_left bound]
  exact cell

abbrev StorageGrowth (s t : scope_backend.Storage) : Prop :=
  ArenaGrowth s.nodes t.nodes ∧ ArenaGrowth s.«meta» t.«meta»

private theorem storage_free_variable_growth {s s' : scope_backend.Storage} {var : U32}
    {o : Option U32} (h : scope_backend.Storage.free_variable s var = Result.ok (o, s')) :
    StorageGrowth s s' := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o0, _, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0Eq : ∀ p, s0 = Sum.inr p → p.2 = s := by
    intro p hp
    cases o0 with
    | none => rw [hp] at hs0; cases Result.ok_injective hs0
    | some idx =>
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨o1, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
      cases s1 with
      | inl _ => rw [hp] at hs0; cases Result.ok_injective hs0
      | inr p1 =>
        have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs0).trans hp)
        subst hp1
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some nd =>
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr p2 =>
            have hp2 : p2 = p1 := Sum.inr.inj (Result.ok_injective hs1)
            subst hp2
            cases nd with
            | Free found =>
              by_cases hfv : found = var
              · simp only [hfv, ↓reduceIte] at hs2
                cases Sum.inr.inj (Result.ok_injective hs2); rfl
              · simp only [hfv, ↓reduceIte] at hs2
                cases Result.ok_injective hs2
            | _ => cases Result.ok_injective hs2
  cases s0 with
  | inl _ =>
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
    | some val =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨o2, _, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have h1 := arena_push_growth ha
        have h2 := arena_push_growth ha1
        exact ⟨h1, h2⟩
  | inr p =>
    have hp := hs0Eq p rfl
    cases Result.ok_injective h
    dsimp only at hp
    rw [hp]; exact ⟨.refl _, .refl _⟩

private theorem storage_node_growth {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {leaf useHints : Bool} {o : Option U32}
    (h : scope_backend.Storage.node s nd leaf useHints = Result.ok (o, s')) :
    StorageGrowth s s' := by
  unfold scope_backend.Storage.node at h
  cases nd with
  | Free var => exact storage_free_variable_growth h
  | _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
      have hs0Eq : ∀ p, s0 = Sum.inr p → p.2 = s := by
        intro p hp
        split at hs0
        · obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
          obtain ⟨o0, _, hs0⟩ := bind_eq_ok hs0
          cases o0 with
          | none => rw [hp] at hs0; cases Result.ok_injective hs0
          | some _ => rw [hp] at hs0; cases Sum.inr.inj (Result.ok_injective hs0); rfl
        · rw [hp] at hs0; cases Result.ok_injective hs0
      cases s0 with
      | inl _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨o1, _, h⟩ := bind_eq_ok h
        cases o1 with
        | none => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
        | some val =>
          obtain ⟨o2, _, h⟩ := bind_eq_ok h
          cases o2 with
          | none => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
          | some val1 =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            have h1 := arena_push_growth ha
            have h2 := arena_push_growth ha1
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨h1, h2⟩
            · cases Result.ok_injective h
              exact ⟨h1, h2⟩
      | inr p =>
        have hp := hs0Eq p rfl
        cases Result.ok_injective h
        dsimp only at hp
        rw [hp]; exact ⟨.refl _, .refl _⟩
    · cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩

private theorem terms_node_growth {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.node t nd = Result.ok (i, t')) :
    StorageGrowth t.scope t'.scope := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.construct at hc
  obtain ⟨_, _, hc⟩ := bind_eq_ok hc
  obtain ⟨b, _, hc⟩ := bind_eq_ok hc
  split at hc
  · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    exact storage_node_growth hc
  · cases Result.ok_injective hc; exact ⟨.refl _, .refl _⟩

theorem terms_node_priv_ext {t₀ t₁ t₂ : term.Terms} {nd : expr_ast.Node} {r : RawTerm} {i : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.node t₁ nd = Result.ok (i, t₂))
    (hr : RawOfNode (arenaCell t₁.scope.nodes) nd r) :
    TermsPrivExt t₀ t₂ ∧ i.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := terms_node_store_ok hExt.1 hr h
  have hsc := terms_node_scope h
  have hbp := terms_node_growth h
  refine ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1.base, hbp.2.base, by rw [hu2], hbp.1.privacy, hbp.2.privacy, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF hraw⟩

theorem terms_app_priv_ext {t₀ t₁ t₂ : term.Terms} {f a r : U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < arenaLen t₁.scope.nodes) (ha : a.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.app t₁ f a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.app at h
  obtain ⟨rf, hrf⟩ := hExt.1.terms.decodes f hf
  obtain ⟨ra, hra⟩ := hExt.1.terms.decodes a ha
  exact terms_node_priv_ext hExt h (r := .app rf ra) ⟨rf, ra, rfl, hrf, hra⟩

theorem terms_apps_loop_priv_ext (t₀ : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (t₁ : term.Terms) (f : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t₁ f = Result.ok res →
      TermsPrivExt t₀ t₁ → f.val < arenaLen t₁.scope.nodes →
      (∀ a ∈ iter.slice.val.drop iter.i, a.val < arenaLen t₁.scope.nodes) →
      TermsPrivExt t₀ res.2 ∧ res.1.val < arenaLen res.2.scope.nodes := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t₁ f res h hExt hf hargs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨⟨f1, t2⟩, happ, hloop⟩ := bind_eq_ok h
    have ha0 : (iter.slice.val[iter.i]'hlt').val < arenaLen t₁.scope.nodes :=
      hargs _ (by rw [hdrop]; exact .head _)
    obtain ⟨hExt2, hf1⟩ := terms_app_priv_ext (t₀ := t₁) (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) hf ha0 happ
    have hle : arenaLen t₁.scope.nodes ≤ arenaLen t2.scope.nodes :=
      arenaLen_le_of_extends hExt.1.terms.nodesWF hExt2.1.terms.nodesWF hExt2.nodesExt
    exact ih { iter with i := iter.i + 1 } t2 f1 res hloop (hExt.trans hExt2) hf1
      (fun a ha => Nat.lt_of_lt_of_le (hargs a (by rw [hdrop]; exact .tail _ ha)) hle)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨hExt, hf⟩

theorem terms_apps_priv_ext {t₀ t₁ t₂ : term.Terms} {f r : U32} {args : Slice U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < arenaLen t₁.scope.nodes)
    (hargs : ∀ a ∈ args.val, a.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.apps t₁ f args = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact terms_apps_loop_priv_ext t₀ _ t₁ f (r, t₂) h hExt hf (by simpa using hargs)

theorem terms_constant_priv_ext {t₀ t₁ t₂ : term.Terms} {n r : U32} {us : Slice U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.constant t₁ n us = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.constant at h
  obtain ⟨ua, _, h⟩ := bind_eq_ok h
  exact terms_node_priv_ext hExt h (r := .const n (UniverseArgs.toList ua)) rfl

private theorem abstract_range_go_growth (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = Result.ok out →
      StorageGrowth t.scope out.2.1.scope := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  obtain ⟨lo, hi⟩ := p
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  simp only [hs, bind_ok] at h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
  · obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
    | none =>
      obtain ⟨n, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      rw [node_clone] at hn1
      cases Result.ok_injective hn1
      cases n with
      | Free i2 =>
        dsimp only at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact terms_node_growth hnode
        · cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
      | App a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_growth hnode
        exact ⟨(b1.1.trans b2.1).trans b3.1, (b1.2.trans b2.2).trans b3.2⟩
      | Lam a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_growth hnode
        exact ⟨(b1.1.trans b2.1).trans b3.1, (b1.2.trans b2.2).trans b3.2⟩
      | Pi a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_growth hnode
        exact ⟨(b1.1.trans b2.1).trans b3.1, (b1.2.trans b2.2).trans b3.2⟩
      | Let a v b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3, c3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t4⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := ih _ _ _ _ _ h3
        have b4 := terms_node_growth hnode
        exact ⟨((b1.1.trans b2.1).trans b3.1).trans b4.1, ((b1.2.trans b2.2).trans b3.2).trans b4.2⟩
      | Proj _ _ a =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := terms_node_growth hnode
        exact ⟨b1.1.trans b2.1, b1.2.trans b2.2⟩
      | _ => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩

private theorem terms_abstract_range_growth {t₁ t₂ : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) : StorageGrowth t₁.scope t₂.scope := by
  unfold term.Terms.abstract_range at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact abstract_range_go_growth _ _ _ _ _ _ hgo

theorem terms_abstract_range_priv_ext {t₀ t₁ t₂ : term.Terms} {e lo hi r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := abstract_range_ok hExt.1 h
  have hsc := abstract_range_scope h
  have hbp := terms_abstract_range_growth h
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1.base, hbp.2.base, by rw [hu2], hbp.1.privacy, hbp.2.privacy, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF (hraw raw hraw0)⟩

theorem storage_intern_growth {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    StorageGrowth s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  cases sh with
  | Rigid key =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o0, _, h⟩ := bind_eq_ok h
    cases o0 with
    | none => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
    | some _ =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      split at h <;> (cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩)
  | _ =>
    obtain ⟨o0, _, h⟩ := bind_eq_ok h
    cases o0 with
    | none => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
    | some val => exact storage_node_growth h

theorem storage_intern_meta_ext {a b : scope_backend.Storage} {sh : scope_store.Shape} {o : Option U32}
    (wa : InMemoryArenaWF a.«meta») (wb : InMemoryArenaWF b.«meta»)
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern a sh = ok (o, b)) :
    ArenaExtends a.«meta» b.«meta» :=
  (storage_intern_growth call).2.cells wa wb

private theorem close_atom_growth (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (res : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom
        scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res →
      StorageGrowth s res.2 := by
  partial_induct verified_scope_engine.close_atom
  intro go ih s e depth res h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
    | none =>
      obtain ⟨nd, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hsmBP : ∀ s1 sh1, sm = Sum.inl (s1, sh1) →
          StorageGrowth s s1 := by
        intro s1 sh1 hEq
        cases nd with
        | Bound _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Rigid tok =>
          by_cases hne : (tok != target) = true
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Result.ok_injective hsm
          · simp only [hne] at hsm; rw [hEq] at hsm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm)); exact ⟨.refl _, .refl _⟩
        | App a b1 =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
              have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
              exact ⟨b1p.1.trans b2p.1, b1p.2.trans b2p.2⟩
        | Bind _ a b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none => rw [hEq] at hsm; cases Result.ok_injective hsm
              | some _ =>
                rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b1p.1.trans b2p.1, b1p.2.trans b2p.2⟩
        | Let a v b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none => rw [hEq] at hsm; cases Result.ok_injective hsm
              | some _ =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                cases o4 with
                | none => rw [hEq] at hsm; cases Result.ok_injective hsm
                | some _ =>
                  rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
                  have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2; have b3p := ih _ _ _ _ h3
                  exact ⟨(b1p.1.trans b2p.1).trans b3p.1, (b1p.2.trans b2p.2).trans b3p.2⟩
        | Proj _ _ a =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
            exact ih _ _ _ _ h1
      have hsmBPR : ∀ p, sm = Sum.inr p →
          StorageGrowth s p.2 := by
        intro p hEq
        cases nd with
        | Bound _ => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨.refl _, .refl _⟩
        | Rigid tok =>
          by_cases hne : (tok != target) = true
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨.refl _, .refl _⟩
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Result.ok_injective hsm
        | App a b1 =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
          | some _ =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none =>
              rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
              have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
              exact ⟨b1p.1.trans b2p.1, b1p.2.trans b2p.2⟩
            | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Bind _ a b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨.refl _, .refl _⟩
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none =>
                rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b1p.1.trans b2p.1, b1p.2.trans b2p.2⟩
              | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Let a v b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨.refl _, .refl _⟩
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none =>
                rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b1p.1.trans b2p.1, b1p.2.trans b2p.2⟩
              | some _ =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                cases o4 with
                | none =>
                  rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                  have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2; have b3p := ih _ _ _ _ h3
                  exact ⟨(b1p.1.trans b2p.1).trans b3p.1, (b1p.2.trans b2p.2).trans b3p.2⟩
                | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Proj _ _ a =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
          | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
      cases sm with
      | inl p =>
        obtain ⟨st1, sh1⟩ := p
        have bp1 := hsmBP st1 sh1 rfl
        obtain ⟨⟨o1, st2⟩, hint, h⟩ := bind_eq_ok h
        have bp2 := storage_intern_growth hint
        cases o1 with
        | none =>
          cases Result.ok_injective h
          exact ⟨bp1.1.trans bp2.1, bp1.2.trans bp2.2⟩
        | some _ =>
          obtain ⟨st3, hsave, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at hsave
          obtain ⟨_, _, hsave⟩ := bind_eq_ok hsave
          cases Result.ok_injective hsave
          exact ⟨bp1.1.trans bp2.1, bp1.2.trans bp2.2⟩
      | inr p =>
        have hp := hsmBPR p rfl
        cases Result.ok_injective h
        exact hp

private theorem terms_abstract_free_growth {t₁ t₂ : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) : StorageGrowth t₁.scope t₂.scope := by
  unfold term.Terms.abstract_free at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ⟨.refl _, .refl _⟩
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, t1'⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, s'⟩, hcl, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have bp1 := terms_node_growth hnode
    unfold scope_backend.Storage.close at hcl
    have bp2 := close_atom_growth target _ _ _ _ hcl
    exact ⟨bp1.1.trans bp2.1, bp1.2.trans bp2.2⟩

theorem terms_abstract_free_priv_ext {t₀ t₁ t₂ : term.Terms} {e var depth r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := abstract_free_ok hExt.1 h
  have hsc := abstract_free_scope h
  have hbp := terms_abstract_free_growth h
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1.base, hbp.2.base, by rw [hu2], hbp.1.privacy, hbp.2.privacy, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF (hraw raw hraw0)⟩

theorem terms_node_meta_ext {a b : term.Terms} {nd : expr_ast.Node} {i : U32}
    (wa : InMemoryArenaWF a.scope.«meta») (wb : InMemoryArenaWF b.scope.«meta»)
    (call : term.Terms.node a nd = ok (i, b)) : ArenaExtends a.scope.«meta» b.scope.«meta» :=
  (terms_node_growth call).2.cells wa wb

private theorem apps_loop_meta_growth :
    ∀ iter t f (out : U32 × term.Terms), term.Terms.apps_loop iter t f = ok out →
      ArenaGrowth t.scope.«meta» out.2.scope.«meta» := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some a =>
    obtain ⟨⟨i, t'⟩, node, call⟩ := bind_eq_ok call
    exact (terms_node_growth (nd := .App f a) node).2.trans (ih next t' i out call)

theorem terms_apps_meta_ext {a b : term.Terms} {f i : U32} {args : Slice U32}
    (wa : InMemoryArenaWF a.scope.«meta») (wb : InMemoryArenaWF b.scope.«meta»)
    (call : term.Terms.apps a f args = ok (i, b)) : ArenaExtends a.scope.«meta» b.scope.«meta» := by
  unfold term.Terms.apps at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  exact (apps_loop_meta_growth iter a f (i, b) call).cells wa wb

theorem terms_abstract_free_meta_ext {a b : term.Terms} {e var depth : U32} {i : U32}
    (wa : InMemoryArenaWF a.scope.«meta») (wb : InMemoryArenaWF b.scope.«meta»)
    (call : term.Terms.abstract_free a e var depth = ok (i, b)) : ArenaExtends a.scope.«meta» b.scope.«meta» :=
  (terms_abstract_free_growth call).2.cells wa wb

theorem terms_abstract_range_meta_ext {a b : term.Terms} {e lo hi : U32} {i : U32}
    (wa : InMemoryArenaWF a.scope.«meta») (wb : InMemoryArenaWF b.scope.«meta»)
    (call : term.Terms.abstract_range a e lo hi = ok (i, b)) : ArenaExtends a.scope.«meta» b.scope.«meta» :=
  (terms_abstract_range_growth call).2.cells wa wb

theorem term_node_arena_growth {a b : term.Terms} {node i}
    (call : term.Terms.node a node = ok (i, b)) : TermArenaGrowth a b :=
  let growth := terms_node_growth call
  ⟨growth.1, growth.2, by rw [terms_node_scope call]; exact .refl _⟩

theorem LevelSteps.arena_growth {a b : term.Terms} (steps : LevelSteps a b) : TermArenaGrowth a b := by
  induction steps with
  | refl => exact .refl _
  | step _ call ih => exact ih.trans (term_level_arena_growth call)

private theorem max_level_growth {a h x y o b k} (call : verified_level_store.make_max a h x y = ok (o, b, k)) :
    ArenaGrowth a b := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact level_intern_growth call | cases Result.ok_injective call; exact .refl _

private theorem imax_level_growth {a h x y o b k} (call : verified_level_store.make_imax a h x y = ok (o, b, k)) :
    ArenaGrowth a b := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact .refl _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact max_level_growth call
  · exact level_intern_growth call

private theorem level_substitute_growth (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = ok out → ArenaGrowth a out.2.1 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact .refl _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact .refl _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (level_intern_growth intern)
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have first := ih _ _ _ _ left
    cases v with
    | none => cases Result.ok_injective call; exact first
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have both := first.trans (ih _ _ _ _ right)
      cases w with
      | none => cases Result.ok_injective call; exact both
      | some v => first | exact both.trans (max_level_growth call) | exact both.trans (imax_level_growth call)

private theorem subst_level_growth {t b e ps us i} (call : term.Terms.subst_level t e ps us = ok (i, b)) :
    TermArenaGrowth t b := by
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective call
    exact ⟨.refl _, .refl _, level_substitute_growth _ _ _ _ _ _ run⟩
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

private theorem subst_levels_loop_growth (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = ok out →
      TermArenaGrowth t out.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (subst_level_growth sub).trans (ih next t' v' out call)

private theorem instantiate_go_growth (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = ok out →
      TermArenaGrowth t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out call
  obtain ⟨_, hs, call⟩ := bind_eq_ok call
  simp only [hs, lift, bind_ok] at call
  obtain ⟨m, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨hit, _, call⟩ := bind_eq_ok call
    cases hit with
    | some _ => cases Result.ok_injective call; exact .refl _
    | none =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨node, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨t', cache', node'⟩, step, call⟩ := bind_eq_ok call
      have growth : TermArenaGrowth t t' := by
        cases node with
        | «Sort» l =>
          obtain ⟨⟨_, _⟩, sub, step⟩ := bind_eq_ok step
          cases Result.ok_injective step
          exact subst_level_growth sub
        | Const n ls =>
          obtain ⟨_, _, step⟩ := bind_eq_ok step
          obtain ⟨⟨_, _⟩, sub, step⟩ := bind_eq_ok step
          unfold term.Terms.instantiate_levels.subst_levels at sub
          obtain ⟨iter, _, sub⟩ := bind_eq_ok sub
          obtain ⟨⟨t1, v1⟩, loop, sub⟩ := bind_eq_ok sub
          obtain ⟨_, _, sub⟩ := bind_eq_ok sub
          have growth := subst_levels_loop_growth ps us iter t _ (t1, v1) loop
          cases Result.ok_injective sub
          cases Result.ok_injective step
          exact growth
        | App _ _ | Lam _ _ | Pi _ _ =>
          obtain ⟨⟨_, _, _⟩, left, step⟩ := bind_eq_ok step
          obtain ⟨⟨_, _, _⟩, right, step⟩ := bind_eq_ok step
          cases Result.ok_injective step
          exact (ih _ _ _ _ left).trans (ih _ _ _ _ right)
        | Let _ _ _ =>
          obtain ⟨⟨_, _, _⟩, ty, step⟩ := bind_eq_ok step
          obtain ⟨⟨_, _, _⟩, val, step⟩ := bind_eq_ok step
          obtain ⟨⟨_, _, _⟩, body, step⟩ := bind_eq_ok step
          cases Result.ok_injective step
          exact ((ih _ _ _ _ ty).trans (ih _ _ _ _ val)).trans (ih _ _ _ _ body)
        | Proj _ _ _ =>
          obtain ⟨⟨_, _, _⟩, sub, step⟩ := bind_eq_ok step
          cases Result.ok_injective step
          exact ih _ _ _ _ sub
        | _ => cases Result.ok_injective step; exact .refl _
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨same, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact growth
      · obtain ⟨⟨_, _⟩, intern, call⟩ := bind_eq_ok call
        obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact growth.trans (term_node_arena_growth intern)
  · cases Result.ok_injective call; exact .refl _

theorem terms_instantiate_levels_growth {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = ok (i, b)) :
    TermArenaGrowth a b := by
  unfold term.Terms.instantiate_levels at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; exact .refl _
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  simp only [lift, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · cases Result.ok_injective call; exact .refl _
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _, _⟩, go, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      have growth := instantiate_go_growth ps us _ _ _ _ go
      exact ⟨growth.nodes, growth.metas, growth.levels⟩
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨_, _, _⟩, go, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have growth := instantiate_go_growth ps us _ _ _ _ go
        exact ⟨growth.nodes, growth.metas, growth.levels⟩
      · obtain ⟨⟨_, _, _⟩, go, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have growth := instantiate_go_growth ps us _ _ _ _ go
        exact ⟨growth.nodes, growth.metas, growth.levels⟩
  · cases Result.ok_injective call; exact .refl _

theorem terms_instantiate_levels_meta_ext {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (wa : InMemoryArenaWF a.scope.«meta») (wb : InMemoryArenaWF b.scope.«meta»)
    (call : term.Terms.instantiate_levels a e ps us = ok (i, b)) :
    ArenaExtends a.scope.«meta» b.scope.«meta» :=
  (terms_instantiate_levels_growth call).metas.cells wa wb

end Layered.Check
