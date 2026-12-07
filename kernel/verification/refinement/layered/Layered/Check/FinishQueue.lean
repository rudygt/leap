import Layered.Check.FlushFrames

/-! A returned settlement leaves no batch in flight, on either verdict. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- A recheck of a reordered batch keeps the input's queue of handles and its batch. -/
theorem recheck_queue {a b : parse.Input} {batch : parse.PendingBatch} {seen : Slice Bool} {before : Usize}
    {o : Option (error_ast.Error error.Diagnostic)} (h : parse.Input.recheck a batch seen before = Result.ok (o, b)) :
    b.pending = a.pending ∧ b.pending_batch = a.pending_batch := by
  unfold parse.Input.recheck at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨_, lease⟩, t1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, self1⟩, hps, h⟩ := bind_eq_ok h
  obtain ⟨hrest, -, -⟩ := pooled_store_frame hps
  have hp : self1.pending = a.pending := by rw [hrest]
  have hb : self1.pending_batch = a.pending_batch := by rw [hrest]
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_eq_ok h
  cases r with
  | Ok p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨hp, hb⟩
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨hp, hb⟩

/-- A returned settlement took the batch and the handles, on either verdict. -/
theorem settle_batch_queue {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.settle_batch a = Result.ok (r, out)) : out.pending_batch = none ∧ out.pending.val = [] := by
  unfold parse.Input.settle_batch at h
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨v, v1⟩, take, h⟩ := bind_eq_ok h
  unfold core.mem.take at take
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at take
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, batch1, verdict⟩, hmatch, h⟩ := bind_eq_ok h
  have hS1 : self1.pending_batch = none ∧ self1.pending.val = [] := by
    rcases panic1 with _ | ⟨pi, pe⟩
    · rcases earliest with _ | ⟨ei, er⟩
      · simp only at hmatch
        obtain ⟨_, _, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
        cases ball with
        | false => simp [massert] at hmatch
        | true =>
          simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
          obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
          exact ⟨rfl, rfl⟩
      · simp only at hmatch
        obtain ⟨⟨self2, batch2, e⟩, hinner, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
        split at hinner
        · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
          exact ⟨rfl, rfl⟩
        · split at hinner
          · split at hinner
            · obtain ⟨⟨o2, self3⟩, hrc, hinner⟩ := bind_eq_ok hinner
              obtain ⟨_, _, hinner⟩ := bind_eq_ok hinner
              obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              obtain ⟨hp, hb⟩ := recheck_queue hrc
              exact ⟨hb, by rw [hp]; rfl⟩
            · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              exact ⟨rfl, rfl⟩
          · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
            exact ⟨rfl, rfl⟩
    · simp only at hmatch
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
      exact ⟨rfl, rfl⟩
  cases batch1 with
  | none =>
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hS1
  | some _ =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold parse.Input.release_batch at hrel
    simp only [core.mem.drop, bind_ok] at hrel
    obtain ⟨_, _, hrel⟩ := bind_eq_ok hrel
    cases Result.ok_injective hrel
    exact hS1

/-- A returned `finish` took the batch and the handles, on either verdict. -/
theorem finish_queue {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish a = Result.ok (r, out)) : out.pending_batch = none ∧ out.pending.val = [] := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, self1⟩, hset, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have queue := settle_batch_queue hset
  exact queue

end Layered.Check
