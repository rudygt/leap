import Layered.Check.EnvInvariant
import Layered.Check.Iter
import LeapRefinement.Levels.Universe
import ModuleTheory.BlockReads

/-! # Raw literal-name observations in nested discovery -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Terms
open Leap.EndStatement Leap.ModuleTheory Leap.SessionTheory

namespace Layered.Check

private def literalHits (ev : env.Environment) (names : Slice U32) (texts : List Str) : Prop :=
  ∃ text ∈ texts, ∃ slot ∈ names.val, nameGet ev text = Result.ok (some slot)

private theorem literalHits_cons {ev : env.Environment} {names : Slice U32} {text : Str} {texts : List Str} :
    literalHits ev names (text :: texts) ↔
      (∃ slot ∈ names.val, nameGet ev text = Result.ok (some slot)) ∨ literalHits ev names texts := by
  constructor
  · rintro ⟨spelling, mem, slot, active, read⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact .inl ⟨slot, active, read⟩
    · exact .inr ⟨spelling, later, slot, active, read⟩
  · rintro (⟨slot, active, read⟩ | ⟨spelling, later, slot, active, read⟩)
    · exact ⟨text, .head _, slot, active, read⟩
    · exact ⟨spelling, .tail _ later, slot, active, read⟩

private theorem literal_has_occ_loop_at (ev : env.Environment) (names : Slice U32) :
    ∀ (iter : core.slice.iter.Iter Str) (hit : Bool),
      inductive.literal_has_occ_loop names iter ev = Result.ok hit →
      (hit = true ↔ literalHits ev names (sliceRest iter)) := by
  partial_induct inductive.literal_has_occ_loop
  intro loop ih iter hit call
  obtain ⟨⟨item, next⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨first, tail⟩ := slice_next_rest popped
  cases hs : sliceRest iter with
  | nil =>
    rw [hs] at first
    subst item
    cases Result.ok_injective call
    simp [literalHits]
  | cons text texts =>
    rw [hs] at first tail
    subst item
    simp only [env.Environment.impl.name_map, bind_ok] at call
    change (nameGet ev text >>= _) = _ at call
    obtain ⟨value, read, call⟩ := bind_eq_ok call
    have later (returned : loop next = Result.ok hit) : hit = true ↔ literalHits ev names texts := by
      simpa only [tail, List.tail_cons] using ih next hit returned
    rw [literalHits_cons]
    cases value with
    | none =>
      simpa only [read, Result.ok.injEq, reduceCtorEq, and_false, exists_false, false_or] using later call
    | some slot =>
      change (core.slice.Slice.contains core.cmp.PartialEqU32 names slot >>= _) = _ at call
      rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_tc_ok] at call
      by_cases active : slot ∈ names.val
      · simp only [active, decide_true, ↓reduceIte] at call
        cases Result.ok_injective call
        exact ⟨fun _ => .inl ⟨slot, active, read⟩, fun _ => rfl⟩
      · simp only [active, decide_false, Bool.false_eq_true, ↓reduceIte] at call
        have noHit : ¬ ∃ n ∈ names.val, nameGet ev text = Result.ok (some n) := by
          rintro ⟨n, mem, h⟩
          rw [read] at h
          cases Option.some.inj (Result.ok_injective h)
          exact active mem
        exact (later call).trans ((or_iff_right noHit).symm)

/-- Literal support uses the raw name-map slot, even if a separate owner or
visibility route would decline to resolve that slot. Both verdicts use this
same observation. -/
theorem literal_has_occ_at {ev : env.Environment} {literals : Slice Str} {names : Slice U32}
    {hit : Bool} (call : inductive.literal_has_occ ev literals names = Result.ok hit) :
    hit = true ↔ ∃ text ∈ literals.val, ∃ slot ∈ names.val, nameGet ev text = Result.ok (some slot) := by
  unfold inductive.literal_has_occ at call
  obtain ⟨iter, started, call⟩ := bind_eq_ok call
  have rest : sliceRest iter = literals.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at started
    cases Result.ok_injective started
    rfl
  simpa only [rest, literalHits] using literal_has_occ_loop_at ev names iter hit call

/-- The raw lookup and the meaning of its returned slot at the guard site.
A miss supplies no slot. The role equation classifies a returned slot before
any owner or visibility filter. -/
def LiteralSlotObservation (ev : env.Environment) (names : Slice U32) (sites : ModuleBlockSites Nat)
    (site : ModuleBlockSite) (active : ResolvedHead → Prop) (text : Str) (spelling : Lean.Name) : Prop :=
  ∃ slot, nameGet ev text = Result.ok slot ∧ sites.rawSpelling site spelling = slot.map UScalar.val ∧
    ∀ n, slot = some n → (n ∈ names.val ↔
      ∃ role, sites.roleSlot site n.val = some role ∧ active (ResolvedHead.ofSlot role))

private theorem exists_matched {A B : Type} {P : A → Prop} {Q : B → Prop} {xs : List A} {ys : List B}
    (paired : List.Forall₂ (fun x y => P x ↔ Q y) xs ys) :
    (∃ x ∈ xs, P x) ↔ (∃ y ∈ ys, Q y) := by
  induction paired with
  | nil => simp
  | @cons x y xs ys tests _ ih =>
    constructor
    · rintro ⟨a, mem, hit⟩
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact ⟨y, .head _, tests.mp hit⟩
      · obtain ⟨b, later, found⟩ := ih.mp ⟨a, earlier, hit⟩
        exact ⟨b, .tail _ later, found⟩
    · rintro ⟨b, mem, hit⟩
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨x, .head _, tests.mpr hit⟩
      · obtain ⟨a, earlier, found⟩ := ih.mpr ⟨b, later, hit⟩
        exact ⟨a, .tail _ earlier, found⟩

/-- The recorded guard agrees with the extracted literal test, including
a miss and a lookup that returns an inactive slot. -/
theorem literal_has_occ_capture {ev : env.Environment} {literals : Slice Str} {names : Slice U32}
    {hit natural : Bool} (call : inductive.literal_has_occ ev literals names = Result.ok hit)
    (C : CaptureData Nat) (block : Placement) (site : ModuleBlockSite) (active : ResolvedHead → Prop)
    (readings : List.Forall₂ (LiteralSlotObservation ev names (C.blockSites block) site active)
      literals.val (if natural then natLiteralNames else stringLiteralNames)) :
    hit = true ↔ ∃ head ∈ blockLiteralHeads C block site natural, active head := by
  let sites := C.blockSites block
  let spellings := if natural then natLiteralNames else stringLiteralNames
  let participates (text : Str) := ∃ slot ∈ names.val, nameGet ev text = Result.ok (some slot)
  let supports (spelling : Lean.Name) :=
    ∃ role, ((sites.rawSpelling site spelling).bind (sites.roleSlot site)) = some role ∧
      active (ResolvedHead.ofSlot role)
  have matched : List.Forall₂ (fun text spelling => participates text ↔ supports spelling)
      literals.val spellings := readings.imp (by
    intro text spelling observed
    obtain ⟨slot, read, recorded, roles⟩ := observed
    change (∃ n ∈ names.val, nameGet ev text = Result.ok (some n)) ↔
      ∃ role, ((sites.rawSpelling site spelling).bind (sites.roleSlot site)) = some role ∧
        active (ResolvedHead.ofSlot role)
    rw [read, recorded]
    cases slot with
    | none => simp
    | some n =>
      simp only [Result.ok.injEq, Option.some.injEq, Option.map_some, Option.bind_some]
      have role := roles n rfl
      change n ∈ names.val ↔ _ at role
      rw [← role]
      exact ⟨fun ⟨_, mem, e⟩ => e ▸ mem, fun mem => ⟨n, mem, rfl⟩⟩)
  rw [literal_has_occ_at call]
  refine (exists_matched matched).trans ?_
  constructor
  · rintro ⟨spelling, tested, role, bound, isActive⟩
    refine ⟨ResolvedHead.ofSlot role, List.mem_filterMap.mpr ⟨spelling, tested, ?_⟩, isActive⟩
    rw [bound]
    rfl
  · rintro ⟨head, appears, isActive⟩
    obtain ⟨spelling, tested, resolved⟩ := List.mem_filterMap.mp appears
    obtain ⟨role, bound, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact ⟨spelling, tested, role, bound, isActive⟩

end Layered.Check
