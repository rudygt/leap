import LeapRefinement.Session.Queries
import LeapRefinement.Session.Declare
import Layered.Session.Core
import Layered.Check.StorePool
import Layered.Check.PooledNameRows
import Layered.Check.PoolRelease

/-!
# Calls that leave an input's reading alone

Releasing checking memory replaces the pooled stores by released copies that keep their verdicts (`PoolReleased.mem`), and a view call on idle views keeps them idle (`ViewCallOp.run_idle`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Session

section Release

open Layered.Check

variable {inp : parse.Input} {b : Bool}

end Release

section Stores

open Layered.Check

variable {inp : parse.Input} {v : alloc.vec.Vec nbe.Store}

theorem PoolReleased.mem (h : PoolReleased inp.stores v) {s : nbe.Store} (hs : s ∈ v.val) :
    ∃ old ∈ inp.stores.val, nbe.Store.release_values old = Result.ok s := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨old, hold, hrel⟩ := h.2 k _ (List.getElem?_eq_getElem hk)
  exact ⟨old, List.mem_of_getElem? hold, hrel⟩

end Stores

section Naming

open Layered.Check

/-- On an input with idle module views, both naming calls return their input. -/
theorem ViewCallOp.run_idle {inp inp' : parse.Input} {k : Nat} (hv : ViewsIdle inp k) {op : ViewCallOp} {r : U32}
    (h : op.run inp = Result.ok (r, inp')) : inp' = inp := by
  cases op with
  | declarationName n =>
    unfold ViewCallOp.run parse.views.Input.declaration_name parse.views.Input.view_declaration_name at h
    simp only [hv.current, core.option.Option.is_none] at h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  | displayName n =>
    unfold ViewCallOp.run parse.views.Input.display_name at h
    have hc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        inp.views.copy_of = Result.ok 0#usize := hv.copyOf.1
    have hm : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        inp.views.minted = Result.ok 0#usize := hv.minted.1
    simp only [hc, hm, bind_ok, ↓reduceIte] at h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm

end Naming

end Layered.Session
