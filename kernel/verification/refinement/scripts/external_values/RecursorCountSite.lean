import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# The four recursor counts at `recursor_rules_preserve_types`

`params + motives + minors + indices` (`leading`) and `params + motives + minors` (the `prefix.truncate` length) are
computed with `usize + &usize` and `&usize + &usize`, which wrap in the kernel's arithmetic. Neither sum wraps at the
site's two call paths, both through `check_computation_rules`. Line numbers are those of `kernel/src/inductive.rs` at
the stamped Rust `1d988be105`.

* Generated recursors (`check_computation_rules(input, &generated)`, :1082). `recursor_declarations` builds each
  recursor `Decl` (count fields :1663–1666) only after these succeed: `params` is `inds[0].params`, for which
  `binder_locals` (:1469) has pushed one local per parameter into a `Vec<Expr>` (:1475); `indices` is `i.indices`,
  which `motive_info` (:1502) checks equal to the length of its `Vec<Expr>` of index locals (:1511; this covers nested
  auxiliary types, whose index count is read from the container's stored declaration); `motives` is `inds.len()` and
  `minors` is `self.minors.len()`.
* Restored nested recursors (`check_computation_rules(input, &restored)`, :2954). `restore_recursor` (:2779) copies
  the four counts of the auxiliary block's generated recursor (:2790–2794 into :2832ff), so they are the lengths above.

Each count is therefore the length of a Rust vector whose elements take at least four bytes (`Expr = u32`,
term.rs:7; `Ind` is larger). A Rust allocation spans at most `isize::MAX` bytes (`Layout::array`), so each count is at
most `isize::MAX / 4`. That is the premise `PhysicalLength`, stated here because the Lean `Vec` model bounds a length
only by `usize::MAX`. Under it both sums are exact.

`PhysicalLength` is not discharged here. The linked models agree with the kernel whether or not a sum wraps, so no
model relation rests on it; it concerns whether the kernel itself wraps at this site. A proof that uses it (of
`recursor_rules_preserve_types` or of the computation-rule frame) takes it as a premise backed by a
`host-refinement.md` row on Rust allocation sizes.
-/

open Aeneas Aeneas.Std Result Kernel

namespace RecursorCountSite

/-- The length of a Rust vector of elements of at least four bytes, on the pinned 64-bit target: at most
`isize::MAX / 4`. -/
def PhysicalLength (n : Usize) : Prop := n.val ≤ (2 ^ 63 - 1) / 4

/-- The site's additions, as the generated body performs them, give the natural sums. -/
theorem counts_exact (arch : System.Platform.numBits = 64) (params motives minors indices : Usize)
    (hp : PhysicalLength params) (hm : PhysicalLength motives) (hn : PhysicalLength minors)
    (hi : PhysicalLength indices) :
    ∃ i i1 leading i3,
      Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add params motives = ok i ∧
      Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add i minors = ok i1 ∧
      Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add i1 indices = ok leading ∧
      Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add i minors = ok i3 ∧
      leading.val = params.val + motives.val + minors.val + indices.val ∧
      i3.val = params.val + motives.val + minors.val := by
  unfold PhysicalLength at hp hm hn hi
  have hmax : Usize.max = 2 ^ 64 - 1 := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits, arch]
  have h1 := Leap.Refinement.Models.usize_wrapping_add_val params motives (by omega)
  have h2 := Leap.Refinement.Models.usize_wrapping_add_val (Usize.wrapping_add params motives) minors
    (by omega)
  have h3 := Leap.Refinement.Models.usize_wrapping_add_val
    (Usize.wrapping_add (Usize.wrapping_add params motives) minors) indices (by omega)
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> omega

/-- Without the premise the sum wraps: at `params = usize::MAX`, `motives = 1` the first addition gives `0`. -/
theorem wraps_without_bound (arch : System.Platform.numBits = 64) :
    ∃ p m : Usize, Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add p m = ok 0#usize ∧ 0 < p.val := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits, arch]
  refine ⟨⟨BitVec.ofNat _ (2 ^ 64 - 1)⟩, 1#usize, ?_, ?_⟩
  · simp only [Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    simp [UScalar.val, UScalarTy.numBits, Usize.numBits, arch, UScalar.size_UScalarTyUsize, Usize.size]
  · simp [UScalar.val, arch]

end RecursorCountSite
