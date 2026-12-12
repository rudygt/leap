import Metalean.Checker.Value.PartialHead

/-!
# The Ordinary-Before-Recursive Field Permutation

A constructor's fields in source order are split by whether their positivity shape is recursive. The canonical
permutation lists the ordinary positions in order, then the recursive ones in order: canonical slot `o` sits at
source position `toLean o`, and the first slots are exactly the ordinary positions.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value

namespace Layered.Check

/-- The source positions `0 … k-1`, the non-recursive ones first, each class in order. -/
def partitionOrder (k : Nat) (rec : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter (fun j => !rec j) ++ (List.finRange k).filter rec

theorem partitionOrder_length (k : Nat) (rec : Fin k → Bool) : (partitionOrder k rec).length = k := by
  have h := List.length_eq_length_filter_add (l := List.finRange k) rec
  simp only [partitionOrder, List.length_append, List.length_finRange] at h ⊢
  omega

theorem mem_partitionOrder (k : Nat) (rec : Fin k → Bool) (j : Fin k) : j ∈ partitionOrder k rec := by
  cases h : rec j <;> simp [partitionOrder, h]

theorem partitionOrder_nodup (k : Nat) (rec : Fin k → Bool) : (partitionOrder k rec).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange k).filter _, (List.nodup_finRange k).filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_filter] at ha hb
  simp [hb.2] at ha

/-- The ordinary-before-recursive permutation of `k` fields whose recursive positions `rec` marks. -/
def partitionPerm (k : Nat) (rec : Fin k → Bool) : Perm k where
  toLean o := (partitionOrder k rec)[o.val]'(by rw [partitionOrder_length]; exact o.isLt)
  toMeta j := ⟨(partitionOrder k rec).idxOf j, by
    have := List.idxOf_lt_length_of_mem (mem_partitionOrder k rec j)
    rwa [partitionOrder_length] at this⟩
  left_inv j := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_partitionOrder k rec j))
  right_inv o := Fin.ext ((partitionOrder_nodup k rec).idxOf_getElem _ _)

/-- The number of non-recursive positions. -/
def partitionOrdCount (k : Nat) (rec : Fin k → Bool) : Nat :=
  ((List.finRange k).filter (fun j => !rec j)).length

theorem getElem_partitionOrder_left {k : Nat} {rec : Fin k → Bool} {o : Nat}
    (h : o < (partitionOrder k rec).length) (ho : o < ((List.finRange k).filter (fun j => !rec j)).length) :
    (partitionOrder k rec)[o]'h = ((List.finRange k).filter (fun j => !rec j))[o]'ho :=
  List.getElem_append_left ho

theorem getElem_partitionOrder_right {k : Nat} {rec : Fin k → Bool} {o : Nat}
    (h : o < (partitionOrder k rec).length) (ho : ((List.finRange k).filter (fun j => !rec j)).length ≤ o)
    (ho' : o - ((List.finRange k).filter (fun j => !rec j)).length < ((List.finRange k).filter rec).length) :
    (partitionOrder k rec)[o]'h =
      ((List.finRange k).filter rec)[o - ((List.finRange k).filter (fun j => !rec j)).length]'ho' :=
  List.getElem_append_right ho

/-- The first `partitionOrdCount` canonical slots sit at the non-recursive positions, the others at the recursive
ones. -/
theorem partitionPerm_rec (k : Nat) (rec : Fin k → Bool) (o : Fin k) :
    rec ((partitionPerm k rec).toLean o) = !decide (o.val < partitionOrdCount k rec) := by
  have hlen := List.length_eq_length_filter_add (l := List.finRange k) rec
  simp only [List.length_finRange] at hlen
  change rec ((partitionOrder k rec)[o.val]'(by rw [partitionOrder_length]; exact o.isLt)) = _
  unfold partitionOrdCount
  by_cases ho : o.val < ((List.finRange k).filter (fun j => !rec j)).length
  · rw [getElem_partitionOrder_left _ ho]
    have hm := List.getElem_mem ho
    simp only [List.mem_filter, Bool.not_eq_true'] at hm
    simp [hm.2, ho]
  · have ho' : o.val - ((List.finRange k).filter (fun j => !rec j)).length < ((List.finRange k).filter rec).length := by
      have := o.isLt; omega
    rw [getElem_partitionOrder_right _ (Nat.le_of_not_lt ho) ho']
    have hm := List.getElem_mem ho'
    simp only [List.mem_filter] at hm
    simp [hm.2, ho]

#print axioms partitionPerm_rec

end Layered.Check
