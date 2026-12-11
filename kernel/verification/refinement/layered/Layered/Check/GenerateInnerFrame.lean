import Layered.Check.GenerateInnerCalls

/-! # The input fields carried through inductive generation -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
namespace Layered.Check

/-- An inductive stage can update terms, declarations, the store, and the context cache. -/
structure PackageProgress (a b : parse.Input) : Prop where
  fields : b = { a with
    env := b.env
    t := b.t
    checks := b.checks
    context := b.context
    context_source := b.context_source
    context_reset := b.context_reset
    generations := b.generations }
  generations : a.generations.val ≤ b.generations.val
  context : b.context = a.context ∨ a.generations.val < b.context.generation.val

private theorem fixed_fields {a b : parse.Input} (h : b = { a with t := b.t, env := b.env, checks := b.checks }) :
    PackageProgress a b := by rw [h]; exact ⟨rfl, Nat.le_refl _, .inl rfl⟩

private theorem PackageProgress.trans {a b c} (ab : PackageProgress a b) (bc : PackageProgress b c) :
    PackageProgress a c := by
  refine ⟨by rw [bc.fields, ab.fields], ab.generations.trans bc.generations, ?_⟩
  rcases bc.context with same | fresh
  · rw [same]; exact ab.context
  · exact .inr (Nat.lt_of_le_of_lt ab.generations fresh)

private theorem capture_progress {a b ctx} (h : parse.views.Input.context a = Result.ok (ctx, b)) :
    PackageProgress a b := by
  obtain ⟨shape, same, _, count, choice⟩ := input_context_progress h
  exact ⟨by rw [shape], count, same ▸ choice⟩

private theorem PackageCapture.progress {a : parse.Input} (p : PackageCapture a) :
    PackageProgress a p.taken := by
  obtain ⟨_, _, _, take, _⟩ := package_store_fields p.selectStore
  rw [take]
  exact (capture_progress p.capture).trans (fixed_fields rfl)

private theorem declare_progress_loop :
    ∀ it inp res, inductive.declare_loop it inp = Result.ok res → PackageProgress inp res.2 := by
  partial_induct inductive.declare_loop
  intro loop ih it inp res h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some d =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ev⟩, _, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h; exact fixed_fields rfl
    | Ok _ => exact (fixed_fields (a := inp) (b := {inp with env := ev}) rfl).trans (ih _ _ _ h)

private theorem ctor_progress_loop (np : Usize) :
    ∀ it inp res, inductive.declare_constructors_loop it inp np = Result.ok res → PackageProgress inp res.2 := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih it inp res h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some c =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ev⟩, _, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h; exact fixed_fields rfl
    | Ok _ => exact (fixed_fields (a := inp) (b := {inp with env := ev}) rfl).trans (ih _ _ _ h)

private theorem former_progress_loop (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (names : Slice U32) :
    ∀ it inp recursive result out,
      inductive.declare_checked_inductives_loop inds ctors names it inp recursive result = Result.ok out →
      PackageProgress inp (match out with | .inl i => i | .inr p => p.2) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih it inp recursive result out h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some p =>
    obtain ⟨i, idx⟩ := p
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨branch, hb, h⟩ := bind_eq_ok h
    cases branch with
    | inl pair =>
      obtain ⟨r, e⟩ := pair
      cases Result.ok_injective h
      exact fixed_fields rfl
    | inr tuple =>
      obtain ⟨nextInput, recFlag, u, z⟩ := tuple
      have step : PackageProgress inp nextInput := by
        unwind hb
        all_goals cases Result.ok_injective hb
        exact fixed_fields rfl
      exact step.trans (ih _ _ _ _ _ h)

private theorem former_progress {inp out inds ctors names recursive result levels r}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result levels = Result.ok (r, out)) :
    PackageProgress inp out := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fixed_fields rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    have progress := former_progress_loop _ _ _ _ _ _ _ _ hr
    cases res with
    | inl i => cases Result.ok_injective h; exact progress
    | inr p => cases Result.ok_injective h; exact progress

private theorem installed_progress_loop :
    ∀ it inp out, inductive.install_rules_loop it inp = Result.ok out → PackageProgress inp out := by
  partial_induct inductive.install_rules_loop
  intro loop ih it inp out h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some d =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, put, h⟩ := bind_eq_ok h
    have step : PackageProgress inp u := by
      unfold inductive.replace at put
      obtain ⟨_, _, put⟩ := bind_eq_ok put
      obtain ⟨_, _, put⟩ := bind_eq_ok put
      cases Result.ok_injective put
      exact fixed_fields rfl
    exact step.trans (ih _ _ _ h)

private theorem selection_progress {inp captured taken ctx store}
    (cap : parse.views.Input.context inp = Result.ok (ctx, captured))
    (sel : parse.Input.package_store captured ctx = Result.ok (store, taken)) :
    PackageProgress inp taken :=
  PackageCapture.progress ⟨ctx, captured, store, taken, cap, sel⟩

private theorem install_progress {inp recs out} (install : inductive.install_rules inp recs = Result.ok out) :
    PackageProgress inp out := by
  unfold inductive.install_rules at install
  obtain ⟨_, _, install⟩ := bind_eq_ok install
  obtain ⟨_, installed, install⟩ := bind_eq_ok install
  obtain ⟨_, _, install⟩ := bind_eq_ok install
  cases Result.ok_injective install
  exact (installed_progress_loop _ _ _ installed).trans (fixed_fields rfl)

/-- Each returning stage exposes the complete input frame, including an early Rust error. -/
theorem generate_inner_progress {inp out : parse.Input} {inds ctors names verdict}
    (run : inductive.generate_inner inp inds ctors names = Result.ok (verdict, out)) : PackageProgress inp out := by
  unfold inductive.generate_inner at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default, check.Checker.into_parts, nbe.Engine.into_parts] at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨i, firstInd, run⟩ := bind_eq_ok run
  simp only [firstInd, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, t⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, cap1, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, input1⟩, sel1, run⟩ := bind_eq_ok run
  have p1 := (fixed_fields (a := inp) (b := { inp with t }) rfl).trans (selection_progress cap1 sel1)
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨_, copiedParams, run⟩ := bind_eq_ok run
  simp only [copiedParams, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨r1, ck1, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  have e1 := p1.trans (fixed_fields (b := { input1 with t := ck1.en.t, checks := ck1.en.s }) rfl)
  cases r1 with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using e1
  | Ok v =>
  obtain ⟨_, _⟩ := v
  dsimp only at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨d2, _⟩, decl2, run⟩ := bind_eq_ok run
  have f := e1.trans (former_progress decl2)
  cases d2 with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using f
  | Ok _ =>
  obtain ⟨⟨_, _⟩, cap2, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, input2⟩, sel2, run⟩ := bind_eq_ok run
  have p2 := f.trans (selection_progress cap2 sel2)
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨r2, ck2⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  have e2 := p2.trans (fixed_fields (b := { input2 with t := ck2.en.t, checks := ck2.en.s }) rfl)
  cases r2 with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using e2
  | Ok v =>
  obtain ⟨_, _⟩ := v
  dsimp only at run
  obtain ⟨⟨d3, _⟩, decl3, run⟩ := bind_eq_ok run
  unfold inductive.declare_constructors at decl3
  obtain ⟨_, _, decl3⟩ := bind_eq_ok decl3
  have c := e2.trans (ctor_progress_loop _ _ _ _ decl3)
  cases d3 with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using c
  | Ok _ =>
  obtain ⟨⟨_, _⟩, cap3, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, input3⟩, sel3, run⟩ := bind_eq_ok run
  have p3 := c.trans (selection_progress cap3 sel3)
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨r3, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨ck3, _⟩, _, run⟩ := bind_eq_ok run
  cases r3 with
  | Err _ =>
    rw [← (Prod.mk.inj (Result.ok_injective run)).2]
    exact p3.trans (fixed_fields rfl)
  | Ok _ =>
  obtain ⟨⟨_, _, _, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, cap4, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, input4⟩, sel4, run⟩ := bind_eq_ok run
  have p4 := (p3.trans (fixed_fields rfl)).trans (selection_progress cap4 sel4)
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨r4, ck4⟩, _, run⟩ := bind_eq_ok run
  have e4 := p4.trans (fixed_fields (b := { input4 with t := ck4.en.t, checks := ck4.en.s }) rfl)
  cases r4 with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using e4
  | Ok _ =>
  obtain ⟨⟨_, _⟩, cap5, run⟩ := bind_eq_ok run
  have deps := e4.trans (capture_progress cap5)
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨dr, _, run⟩ := bind_eq_ok run
  cases dr with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using deps
  | Ok _ =>
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨rr, _⟩, decl, run⟩ := bind_eq_ok run
  unfold inductive.declare at decl
  obtain ⟨_, _, decl⟩ := bind_eq_ok decl
  have rows := deps.trans (declare_progress_loop _ _ _ decl)
  cases rr with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using rows
  | Ok _ =>
  obtain ⟨⟨cr, _⟩, rules, run⟩ := bind_eq_ok run
  have frame := check_computation_rules_frame rules
  have checked := rows.trans ⟨by rw [frame.fields], frame.generations, frame.reuseOrFresh⟩
  cases cr with
  | Err _ => simpa only [(Prod.mk.inj (Result.ok_injective run)).2] using checked
  | Ok _ =>
  obtain ⟨_, install, run⟩ := bind_eq_ok run
  rw [← (Prod.mk.inj (Result.ok_injective run)).2]
  exact checked.trans (install_progress install)

#print axioms generate_inner_progress
end Layered.Check
