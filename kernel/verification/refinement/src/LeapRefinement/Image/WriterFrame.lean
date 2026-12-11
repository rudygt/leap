module

public import LeapRefinement.Image.Writer

/-!
# The section view of a writer

`secView done cur j` is section `j` (zero-based) of a writer whose sections `done` have ended and
whose open section holds `cur`: an ended section, the open one, or empty. A finished writer's
sections are this view (`closedSecs_view`), and a `put` to section `id` at or after the open one
appends to section `id - 1` of the view and leaves the others (`secView_put`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

def secView (done : List (List U8)) (cur : List U8) (j : Nat) : List U8 :=
  if h : j < done.length then done[j] else if j = done.length then cur else List.nil

theorem secView_put {done : List (List U8)} {cur bytes : List U8} {id : Nat}
    (hid : done.length + 1 ≤ id) (j : Nat) :
    secView (openAt done cur id).1 ((openAt done cur id).2 ++ bytes) j =
      if j = id - 1 then secView done cur j ++ bytes else secView done cur j := by
  unfold openAt secView
  by_cases h1 : done.length + 1 < id
  · simp only [h1, ↓reduceIte, List.length_append, List.length_singleton, List.length_replicate,
      List.nil_append]
    by_cases hj1 : j < done.length
    · have : j ≠ id - 1 := by omega
      simp only [show j < done.length + 1 + (id - done.length - 2) by omega, ↓reduceDIte, hj1, this,
        ↓reduceIte, List.append_assoc, List.getElem_append_left hj1]
    · by_cases hj2 : j = done.length
      · subst hj2
        have : done.length ≠ id - 1 := by omega
        simp only [show done.length < done.length + 1 + (id - done.length - 2) by omega, ↓reduceDIte,
          hj1, this, ↓reduceIte]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · by_cases hj3 : j < done.length + 1 + (id - done.length - 2)
        · have : j ≠ id - 1 := by omega
          simp only [hj3, ↓reduceDIte, hj1, hj2, this, ↓reduceIte]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        · simp only [hj3, ↓reduceDIte, hj1, hj2, ↓reduceIte]
          by_cases hj4 : j = done.length + 1 + (id - done.length - 2)
          · have : j = id - 1 := by omega
            simp only [List.nil_append]
            split_ifs
            rfl
          · have : j ≠ id - 1 := by omega
            simp [hj4, this]
  · simp only [h1, ↓reduceIte]
    have hid' : id = done.length + 1 := by omega
    subst hid'
    by_cases hj1 : j < done.length
    · have : j ≠ done.length + 1 - 1 := by omega
      simp only [hj1, ↓reduceDIte, this, ↓reduceIte]
    · by_cases hj2 : j = done.length
      · subst hj2; simp
      · have : j ≠ done.length + 1 - 1 := by omega
        simp [hj1, hj2]


/-- A writer step that changes only the sections in `S`: from any state of `x0`, `x` has a state
that ends no fewer sections and keeps every other section of the view. -/
def SecFrame {W : Type} (abs : W → FileSink) (S : Nat → Prop) (x0 x : Kernel.flat.writer.Writer W) : Prop :=
  ∀ done0 cur0, WriterAt abs x0 done0 cur0 →
    ∃ done cur, WriterAt abs x done cur ∧ done0.length ≤ done.length ∧
      ∀ j, ¬ S j → secView done cur j = secView done0 cur0 j

theorem SecFrame.refl {W : Type} {abs : W → FileSink} (S : Nat → Prop) (x : Kernel.flat.writer.Writer W) :
    SecFrame abs S x x :=
  fun done cur h => ⟨done, cur, h, Nat.le_refl _, fun _ _ => rfl⟩

theorem SecFrame.trans {W : Type} {abs : W → FileSink} {S T : Nat → Prop}
    {x y z : Kernel.flat.writer.Writer W} (h : SecFrame abs S x y) (h' : SecFrame abs T y z) :
    SecFrame abs (fun j => S j ∨ T j) x z := by
  intro d0 c0 hx
  obtain ⟨d1, c1, hy, hl1, hv1⟩ := h d0 c0 hx
  obtain ⟨d2, c2, hz, hl2, hv2⟩ := h' d1 c1 hy
  refine ⟨d2, c2, hz, Nat.le_trans hl1 hl2, fun j hj => ?_⟩
  rw [hv2 j (fun t => hj (Or.inr t)), hv1 j (fun s => hj (Or.inl s))]

theorem SecFrame.mono {W : Type} {abs : W → FileSink} {S T : Nat → Prop}
    {x y : Kernel.flat.writer.Writer W} (h : SecFrame abs S x y) (hst : ∀ j, S j → T j) :
    SecFrame abs T x y := by
  intro d0 c0 hx
  obtain ⟨d1, c1, hy, hl, hv⟩ := h d0 c0 hx
  exact ⟨d1, c1, hy, hl, fun j hj => hv j (fun s => hj (hst j s))⟩

theorem openAt_length_ge {done : List (List U8)} {cur : List U8} {id : Nat} :
    done.length ≤ (openAt done cur id).1.length := by
  unfold openAt; split <;> simp

/-- `put` to section `id` changes only section `id - 1`, where it appends its bytes. -/
theorem put_frame {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {bytes : Slice U8} (h : Kernel.flat.writer.Writer.put wi si x id bytes = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_put hs hx h
  refine ⟨_, _, hx', openAt_length_ge, fun j hj => ?_⟩
  rw [secView_put hge, ite_eq_right hj]

theorem put_view {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {bytes : Slice U8} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.put wi si x id bytes = Result.ok (.Ok (), x')) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧ done.length ≤ done'.length ∧ done'.length + 1 = id.val ∧
      ∀ j, secView done' cur' j = if j = id.val - 1 then secView done cur j ++ bytes.val else secView done cur j := by
  obtain ⟨hge, -, hx'⟩ := writer_put hs hx h
  exact ⟨_, _, hx', openAt_length_ge, openAt_length hge, fun j => secView_put hge j⟩

end Leap.Image
