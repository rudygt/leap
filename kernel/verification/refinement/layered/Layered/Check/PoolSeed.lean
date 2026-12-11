import Layered.Check.StorePool
import Layered.Session.CoreCalls

/-! Native verdicts and value caches of untagged checking stores. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A seeded store has default values in every reader. The cloned verdicts retain their
owner's key even at readers where that key would be cleared on selection. -/
theorem seed_pool_with_holder {t ev} {base copy : NativeVerdicts} {key : nbe.Known} {s : nbe.Store}
    (holder : HolderOK t ev key base)
    (clone : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32 core.clone.CloneBool
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal base = Result.ok copy)
    (seed : nbe.Store.with_verdicts key copy = Result.ok s) :
    s.generation = none ∧ HolderOK t ev s.verdict_known s.native ∧
      ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { s with native := vs } reader := by
  obtain ⟨_, cloned, same, _⟩ := Leap.Refinement.Models.hashMap_clone_spec core.clone.CloneU32 core.clone.CloneBool
    rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl) base
  cases Result.ok_injective (cloned.symm.trans clone)
  unfold nbe.Store.with_verdicts at seed
  obtain ⟨fresh, hdef, seed⟩ := bind_eq_ok seed
  cases Result.ok_injective seed
  refine ⟨(store_default_spec hdef).2.2.2, fun ctx heads m hit => holder ctx heads m (same ▸ hit), ?_⟩
  intro W reader
  have inv := (store_default_inv (W := W) (env := reader) hdef).1
  refine ⟨fresh.native, inv.transport (hnat := inv.native) (by cases inv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid⟩

/-- Releasing values copies the supplied verdict map to the released store. -/
theorem release_values_with_native {s out : nbe.Store} (vs : NativeVerdicts)
    (run : nbe.Store.release_values s = Result.ok out) :
    nbe.Store.release_values { s with native := vs } = Result.ok { out with native := vs } := by
  unfold nbe.Store.release_values core.mem.take at run ⊢
  obtain ⟨_, takeNative, run⟩ := bind_eq_ok run
  obtain ⟨_, defaultNative, takeNative⟩ := bind_eq_ok takeNative
  cases Result.ok_injective takeNative
  obtain ⟨_, takeSigs, run⟩ := bind_eq_ok run
  obtain ⟨_, defaultSigs, takeSigs⟩ := bind_eq_ok takeSigs
  cases Result.ok_injective takeSigs
  obtain ⟨_, fresh, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  dsimp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault] at defaultNative defaultSigs
  simp only [fresh, bind_ok]
  rw [defaultNative, defaultSigs]
  simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]

theorem release_pool_values {s out : nbe.Store}
    (values : ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { s with native := vs } reader)
    (run : nbe.Store.release_values s = Result.ok out) :
    ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { out with native := vs } reader := by
  intro W reader
  obtain ⟨vs, inv⟩ := values W reader
  exact ⟨vs, (store_release_values_inv inv (release_values_with_native vs run)).1⟩

end Layered.Check
