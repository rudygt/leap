module

public import LeapRefinement.Host.RunDraws

/-!
# Mutex cells along a run

The `std::sync::Mutex` cell counter never decreases along a run on a well-behaved host, so every `Mutex::new` a run
returns names a cell no earlier `Mutex::new` returned. In particular the result receivers of two checking-pool
handles (`Handle(Mutex::new(receiver))`) are distinct cells.
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

set_option maxHeartbeats 4000000 in
/-- No row lowers the mutex cell counter. -/
theorem cellEffect_mutexNext_le {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} (heff : CellEffect s l pos t preds) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨th, td, tt, tol, tm, tf⟩ := t
  obtain ⟨act, obs⟩ := l
  cases obs
  case envFile e =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  all_goals obtain ⟨tls, -, heff⟩ := heff
  all_goals try (rename_i r; obtain ⟨site, arg, val, tk⟩ := r; cases site)
  all_goals try (rename_i m; cases m)
  all_goals try unfold SiteEffect at heff
  all_goals aesop (add norm unfold [StdMutexState.alloc, StdMutexState.set])

/-- No reference row lowers the mutex cell counter. -/
theorem RefStep.mutexNext_le {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (h : RefStep atom pos s l t) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  split at heff
  · rw [heff.2.2.2.1]
  · exact cellEffect_mutexNext_le heff

/-- A pool handle's `Mutex::new` takes the counter's cell and advances the counter. -/
theorem RefStep.mutexNew_handle {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {act : Activation p} {a : Arg (.mutexNew .handle)} {m : Reply (.mutexNew .handle)} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.mutexNew .handle, a, m, tk⟩⟩ : Label A p) t) :
    m.cell = s.stdMutexes.nextId ∧ t.stdMutexes.nextId = s.stdMutexes.nextId + 1 := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  rw [if_neg (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, heff⟩ := heff
  unfold SiteEffect at heff
  obtain ⟨hm, ht, -⟩ := heff
  refine ⟨by rw [hm], ?_⟩
  have := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
  simpa [StdMutexState.alloc, StdMutexState.set] using this

variable {b : BuildIdentity} {H : Host sessionABI}

/-- The mutex cell counter never decreases along a run on a well-behaved host. -/
theorem Run.mutexNext_mono (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.log.length) :
    (r.states i).cells.stdMutexes.nextId ≤ (r.states j).cells.stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (hH.refStep (r.step j (by omega)).cells).mutexNext_le

/-- Two pool handles a run creates at different positions hold different mutex cells. -/
theorem Run.handle_cells_ne (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i < j)
    {act₁ act₂ : Activation r.p} {a₁ a₂ : Arg (.mutexNew .handle)} {m₁ m₂ : Reply (.mutexNew .handle)}
    {tk₁ tk₂ : Nat}
    (h₁ : r.log[i]? = some ⟨act₁, .returnSite ⟨.mutexNew .handle, a₁, m₁, tk₁⟩⟩)
    (h₂ : r.log[j]? = some ⟨act₂, .returnSite ⟨.mutexNew .handle, a₂, m₂, tk₂⟩⟩) : m₁.cell ≠ m₂.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := hH.refStep (r.step i hi).cells
  rw [hl₁] at s₁
  have s₂ := hH.refStep (r.step j hjl).cells
  rw [hl₂] at s₂
  obtain ⟨c₁, n₁⟩ := s₁.mutexNew_handle
  obtain ⟨c₂, -⟩ := s₂.mutexNew_handle
  have mono := r.mutexNext_mono hH (show i + 1 ≤ j by omega) (by omega)
  omega

end Leap.EndStatement
