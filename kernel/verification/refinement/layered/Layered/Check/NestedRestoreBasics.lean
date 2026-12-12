import Layered.Check.CheckBlockBasics

/-!
# Term-Scope Growth and Slice Lookups Around the Nested Pass

A step that replaces only the term scope, the parameter scope of the nested pass, and lookups in slices of
names.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Growing only the term scope -/

/-- `t'` replaces only the term scope of `t`, extends its nodes and keeps the store invariant. -/
def ScopeGrow (t t' : term.Terms) : Prop :=
  StoreOK t'.u.levels t'.scope ∧ TermArenasExtend t.scope t'.scope ∧ ScopeOnly t t'

theorem ScopeGrow.refl {t : term.Terms} (hok : StoreOK t.u.levels t.scope) : ScopeGrow t t := by
  exact ⟨hok, TermArenasExtend.refl _, ScopeOnly.refl _⟩

theorem ScopeGrow.trans {a b c : term.Terms} (h1 : ScopeGrow a b) (h2 : ScopeGrow b c) : ScopeGrow a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem ScopeGrow.termsGrow {t t' : term.Terms} (h : ScopeGrow t t') : TermsGrow t t' := by
  intro _ hlw hinst
  obtain ⟨hok', hx, hs⟩ := h
  have hu : t'.u = t.u := by rw [hs]
  refine ⟨hok', hu ▸ hlw, hinst.scope_grow hs hx, hx, by rw [hu]; exact ArenaExtends.refl _⟩

/-- `inp'` replaces only the terms of `inp`, and the terms grow in scope only. -/
def RestoreStep (inp inp' : parse.Input) : Prop :=
  inp' = { inp with t := inp'.t } ∧ ScopeGrow inp.t inp'.t

theorem RestoreStep.refl {inp : parse.Input} (hok : StoreOK inp.t.u.levels inp.t.scope) : RestoreStep inp inp :=
  ⟨rfl, ScopeGrow.refl hok⟩

theorem RestoreStep.trans {a b c : parse.Input} (h1 : RestoreStep a b) (h2 : RestoreStep b c) : RestoreStep a c := by
  obtain ⟨e1, g1⟩ := h1
  obtain ⟨e2, g2⟩ := h2
  refine ⟨?_, g1.trans g2⟩
  calc c = _ := e2
    _ = _ := by rw [e1]

theorem RestoreStep.terms {inp : parse.Input} {t : term.Terms} (h : ScopeGrow inp.t t) :
    RestoreStep inp { inp with t := t } :=
  ⟨rfl, h⟩

theorem RestoreStep.grow {inp inp' : parse.Input} (h : RestoreStep inp inp') : ScopeGrow inp.t inp'.t :=
  h.2

/-! ### The nested pass's parameters -/

/-- The allowed locals of a restored term: the nested pass's parameters. -/
def paramsF (pqs : List (U32 × RawTerm)) : Nat → Prop := addQs (fun _ => False) pqs

/-- The nested pass's parameters `pqs` over the nodes `nodes`: they are opened locals of its saved locals,
each parameter's type mentions only earlier parameters, and each container application it rewrites to
mentions only parameters. -/
def NestedRestoreAt (nodes : scope_backend.Storage) (nst : inductive.Nested)
    (pqs : List (U32 × RawTerm)) : Prop :=
  nst.params.val.length < 2 ^ 32 ∧ OpenedRun nodes nst.locals nst.params.val pqs ∧
    TeleScoped (fun _ => False) pqs ∧ ∀ p ∈ nst.mapping.val, RawScoped nodes p.2 (paramsF pqs)

theorem NestedRestoreAt.mono {a b : scope_backend.Storage} {nst : inductive.Nested}
    {pqs : List (U32 × RawTerm)} (h : NestedRestoreAt a nst pqs) (hx : TermArenasExtend a b) :
    NestedRestoreAt b nst pqs :=
  ⟨h.1, h.2.1.grow hx ⟨[], by simp⟩, h.2.2.1, fun p hp => (h.2.2.2 p hp).mono hx fun _ h => h⟩

/-! ### Helpers -/

theorem slice_find_mem {T P : Type} {inst : core.ops.function.FnMut P T Bool} {p : P} :
    ∀ {it it' : core.slice.iter.Iter T} {x : T},
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find inst it p = Result.ok (some x, it') →
      x ∈ sliceRest it := by
  intro it it' x h
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find at h
  revert h
  suffices ∀ (it it' : core.slice.iter.Iter T) (p : P) (o : Option T),
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter T) inst it p = Result.ok (o, it') →
      ∀ x, o = some x → x ∈ sliceRest it from fun h => this _ _ _ _ h x rfl
  intro it it' p o h
  revert h
  revert it it' p o
  partial_induct StdModel.find
  intro loop ih it it' p o h x hx
  dsimp only at h
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases item with
  | none => cases Result.ok_injective h; cases hx
  | some y =>
    obtain ⟨⟨keep, p1⟩, -, h⟩ := bind_eq_ok h
    have hy : y ∈ sliceRest it := List.mem_of_mem_head? ho.symm
    cases keep
    · have := ih _ _ _ _ h x hx
      rw [hrest] at this
      exact List.mem_of_mem_tail this
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hx
      exact hy

theorem forall₂_choose {α β : Type} {R : α → β → Prop} {Q : β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, R x y ∧ Q y) → ∃ ys, List.Forall₂ R l ys ∧ ∀ y ∈ ys, Q y
  | [], _ => ⟨[], .nil, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy, hq⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hqs⟩ := forall₂_choose (l := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, .cons hy hys, by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact hqs z hz⟩

theorem slice_index_from_mem {s sl : Slice U32} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s { start := a } = Result.ok sl) :
    ∀ x ∈ sl.val, x ∈ s.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeFromUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    intro x hx
    simp [Slice.drop, Slice.from_val] at hx
    exact List.mem_of_mem_drop hx
  · simp at h

theorem slice_index_to_mem {s sl : Slice U32} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s { «end» := a } = Result.ok sl) :
    ∀ x ∈ sl.val, x ∈ s.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    intro x hx
    have hx' : x ∈ s.val.slice 0 a.val := by simpa [Slice.from_val] using hx
    simp only [List.slice, List.drop_zero] at hx'
    exact List.mem_of_mem_take hx'
  · simp at h

theorem checker_new_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {s : nbe.Store}
    {ps : alloc.vec.Vec U32} {ck : check.Checker} (h : check.Checker.new t ev ctx s ps = Result.ok ck) : ck.en.t = t := by
  unfold check.Checker.new check.Checker.with_safety at h
  obtain ⟨s1, _, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (engine_new_fields hen).1

end Layered.Check
