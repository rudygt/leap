import Layered.Check.ModuleClosure
import Layered.Nbe.Motives

/-! # Captured checker footprints in a writer's import closure -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Layered.Nbe

namespace Layered.Check

/-- A physical key belongs to a row owned by the active module or an installed dependency. -/
def OwnedIn (views : parse.views.ModuleViews) (current key : U32) : Prop :=
  ∃ owner index, storage.packed.OwnerMap.lookup_entry views.owners key = Result.ok (some (owner, index)) ∧
    parse.views.ModuleViews.includes views current owner = Result.ok true

/-- At each row edge the introducing module's closure supplies the next owner.
A successful lookup of the target reaches a row in the original writer's closure. -/
theorem writer_footprint_in_imports {inp : parse.Input} {ctx : synthetic.Context} {current : U32}
    {rows : U32 → Option env.Decl} {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    (closure : ClosureOrder inp.views) (physical : EnvRows inp.env rows)
    (active : inp.views.current = some current)
    (owned : ∀ n d, rows n = some d → ∃ owner i,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok (some (owner, i)))
    (scope : ScopedContextAt inp rows ctx)
    (spellings : ∀ sp ∈ fixedSpellings, ∀ n, g.resolve sp = some n →
      ∃ text, SpellingText text ∧ synthetic.resolve inp.env ctx text = Result.ok (some n))
    (roots : ∀ n, K n → (∃ d, W.decl n = some d) → OwnedIn inp.views current n)
    (introduced : ∀ {n m owner i}, CRowEdge W n m →
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok (some (owner, i)) →
      (∃ d, W.decl m = some d) → OwnedIn inp.views owner m) :
    ∀ n, CFootprint W g K n → (∃ d, W.decl n = some d) → OwnedIn inp.views current n := by
  intro n footprint
  induction footprint with
  | ofKey h => exact roots _ h
  | ofSpelling h =>
    intro _
    obtain ⟨sp, hFixed, hFound⟩ := h
    obtain ⟨text, hText, hResolve⟩ := spellings sp hFixed _ hFound
    obtain ⟨_, owner, index, _, hOwner, hInc⟩ :=
      context_resolution_in_imports physical active owned scope hText hResolve
    exact ⟨owner, index, hOwner, hInc⟩
  | @step prior _ _ edge ih =>
    intro target
    have source : ∃ d, W.decl prior = some d := by cases edge <;> exact ⟨_, ‹_›⟩
    obtain ⟨owner, index, hOwner, hInc⟩ := ih source
    obtain ⟨dep, row, hDep, hDepInc⟩ := introduced edge hOwner target
    exact ⟨dep, row, hDep, closure.transitive hInc hDepInc⟩

end Layered.Check
