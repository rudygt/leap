import Kernel.Funs

/-! The `Arc::get_mut` contract the store's exclusive writes rely on. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel

namespace Layered.Check

/-- The `Arc::get_mut` contract: the only holder gets the contents and writes back what it is given. -/
def ArcGetMutLaw : Prop :=
  ∀ {T : Type} (x : alloc.sync.Arc T) (o : Option T) (back : Option T → alloc.sync.Arc T),
    alloc.sync.Arc.get_mut alloc.alloc.Global x = ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y)

/-- The `Arc::get_mut` contract at the arenas' bases, `storage.Base α`. -/
def ArcBaseGetMutLaw : Prop :=
  ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α)) (back : Option (storage.Base α) → storage.Base α),
    alloc.sync.Arc.get_mut alloc.alloc.Global x = ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y)

theorem ArcGetMutLaw.base (h : ArcGetMutLaw) : ArcBaseGetMutLaw := fun x o back hg => h x o back hg

/-- The contract holds of the extracted model. -/
theorem arcGetMutLaw : ArcGetMutLaw := fun x o back h => alloc.sync.Arc.get_mut.law _ x o back h

end Layered.Check
