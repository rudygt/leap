module

public import KernelModel
public import LeapRefinement.Fixpoint

/-!
# The insertion sort of the standard-library model

`StdModel.insertionSortByKey`, under a comparison that is `compare` on a numeric reading of the
keys, returns a permutation of its input sorted by that reading (`insertionSortByKey_spec`).
-/

@[expose] public section

namespace Leap.Refinement.Models

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

variable {T K : Type} {g : K → Nat} {cmpK : K → K → Result Ordering}

theorem insertByKey_spec (hc : ∀ a b, cmpK a b = ok (compare (g a) (g b))) (item : T × K) :
    ∀ (l r : List (T × K)), l.Pairwise (fun x y => g x.2 ≤ g y.2) →
      StdModel.insertByKey cmpK item l = ok r →
      r.Pairwise (fun x y => g x.2 ≤ g y.2) ∧ r.Perm (item :: l)
  | [], r, _, h => by
    simp only [StdModel.insertByKey] at h
    cases Result.ok_injective h
    exact ⟨List.pairwise_singleton _ _, List.Perm.refl _⟩
  | x :: xs, r, hs, h => by
    simp only [StdModel.insertByKey, hc, bind_ok] at h
    rw [List.pairwise_cons] at hs
    obtain ⟨hx, hxs⟩ := hs
    cases hcmp : compare (g item.2) (g x.2) with
    | lt =>
      rw [hcmp] at h
      cases Result.ok_injective h
      have hlt : g item.2 < g x.2 := Nat.compare_eq_lt.mp hcmp
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨hx, hxs⟩⟩, List.Perm.refl _⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt.le
      · exact (hlt.trans_le (hx y hy)).le
    | eq =>
      rw [hcmp] at h
      obtain ⟨rest, hr, h1⟩ := bind_eq_ok h
      cases Result.ok_injective h1
      have heq : g item.2 = g x.2 := Nat.compare_eq_eq.mp hcmp
      obtain ⟨hsr, hpr⟩ := insertByKey_spec hc item xs rest hxs hr
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hsr⟩, (hpr.cons x).trans (List.Perm.swap _ _ _)⟩
      rcases List.mem_cons.mp (hpr.subset hy) with rfl | hy
      · exact heq.symm.le
      · exact hx y hy
    | gt =>
      rw [hcmp] at h
      obtain ⟨rest, hr, h1⟩ := bind_eq_ok h
      cases Result.ok_injective h1
      have hgt : g x.2 < g item.2 := Nat.compare_eq_gt.mp hcmp
      obtain ⟨hsr, hpr⟩ := insertByKey_spec hc item xs rest hxs hr
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hsr⟩, (hpr.cons x).trans (List.Perm.swap _ _ _)⟩
      rcases List.mem_cons.mp (hpr.subset hy) with rfl | hy
      · exact hgt.le
      · exact hx y hy

theorem insertionSortByKeyGo_spec (hc : ∀ a b, cmpK a b = ok (compare (g a) (g b))) :
    ∀ (l acc r : List (T × K)), acc.Pairwise (fun x y => g x.2 ≤ g y.2) →
      StdModel.insertionSortByKeyGo cmpK acc l = ok r →
      r.Pairwise (fun x y => g x.2 ≤ g y.2) ∧ r.Perm (acc ++ l)
  | [], acc, r, hs, h => by
    simp only [StdModel.insertionSortByKeyGo] at h
    cases Result.ok_injective h
    exact ⟨hs, by simp⟩
  | y :: ys, acc, r, hs, h => by
    simp only [StdModel.insertionSortByKeyGo] at h
    obtain ⟨acc', ha, h1⟩ := bind_eq_ok h
    obtain ⟨hsa, hpa⟩ := insertByKey_spec hc y acc acc' hs ha
    obtain ⟨hsr, hpr⟩ := insertionSortByKeyGo_spec hc ys acc' r hsa h1
    refine ⟨hsr, hpr.trans ?_⟩
    exact ((hpa.append_right ys).trans (by simp [List.perm_middle.symm]))

/-- The insertion sort returns its input sorted by the comparison's numeric reading. -/
theorem insertionSortByKey_spec (hc : ∀ a b, cmpK a b = ok (compare (g a) (g b)))
    {l r : List (T × K)} (h : StdModel.insertionSortByKey cmpK l = ok r) :
    r.Pairwise (fun x y => g x.2 ≤ g y.2) ∧ r.Perm l := by
  cases l with
  | nil =>
    simp only [StdModel.insertionSortByKey] at h
    cases Result.ok_injective h
    exact ⟨List.Pairwise.nil, List.Perm.refl _⟩
  | cons x xs =>
    simp only [StdModel.insertionSortByKey] at h
    simpa using insertionSortByKeyGo_spec hc xs [x] r (List.pairwise_singleton _ _) h

end Leap.Refinement.Models
