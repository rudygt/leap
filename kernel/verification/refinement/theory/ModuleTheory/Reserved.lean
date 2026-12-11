module

public import ModuleTheory.Coupling
public import ModuleTheory.ReadingTransport

/-! # Transport of reserved spelling judgments -/

@[expose] public section

namespace Leap.ModuleTheory

open Metalean Leap.SessionTheory Layered.Check

variable {H : Type}

/-- The spellings whose presence triggers a reserved judgment. -/
def reservedTriggers : List Lean.Name := [`Nat, `Nat.zero, `Nat.succ, `Bool, `Eq]

/-- The spellings used by the reserved literal judgments. -/
def reservedLiteralNames : List Lean.Name := natLitNames ++ [`Bool, `Bool.true, `Bool.false]

/-- A reserved judgment is transported when the target's triggers refer to
relocated bindings and the literals it uses have their corresponding support. -/
theorem reserved_mapHead {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {Bs : BindingTable H Ws.E Ws.pre} {Bt : BindingTable H Wt.E Wt.pre}
    (decor : DecorPlaced Bs Bt m.ρ) (support : SupportPlaced Bs Bt m.ρ reservedLiteralNames)
    (triggers : ∀ k ∈ reservedTriggers, ∀ o, Bt.support k = some o →
      ∃ p, Bs.support k = some p ∧ ∀ rc', Bt.coord o = some rc' →
        ∃ rc, Bs.coord p = some rc ∧ rc' = roleCoordMapHead m.ρ rc)
    (source : Reserved Ws Bs) : Reserved Wt Bt where
  nat o h := by
    obtain ⟨p, hp, _⟩ := triggers `Nat (by simp [reservedTriggers]) o h
    obtain ⟨T, hT, hs⟩ := source.nat p hp
    refine ⟨T.mapHead m.ρ, litC_mapHead m.env decor support (by simp [reservedLiteralNames, natLitNames]) hT, ?_⟩
    intro k
    obtain ⟨v, hv, hty⟩ := hs k
    have natSupport : SupportPlaced Bs Bt m.ρ natLitNames :=
      fun name hName => support name (List.mem_append_left _ hName)
    exact ⟨v.mapHead m.ρ, litN_mapHead m.env decor natSupport hv,
      by simpa using defeqR_mapHead m.env (MapsToHeadRen.all_right .all m.ρ) hty⟩
  zero o h := by
    obtain ⟨p, hp, _⟩ := triggers `Nat.zero (by simp [reservedTriggers]) o h
    obtain ⟨v, hv⟩ := source.zero p hp
    exact ⟨v.mapHead m.ρ, litC_mapHead m.env decor support (by simp [reservedLiteralNames, natLitNames]) hv⟩
  succ o h := by
    obtain ⟨p, hp, _⟩ := triggers `Nat.succ (by simp [reservedTriggers]) o h
    obtain ⟨v, hv⟩ := source.succ p hp
    exact ⟨v.mapHead m.ρ, litC_mapHead m.env decor support (by simp [reservedLiteralNames, natLitNames]) hv⟩
  bool o h := by
    obtain ⟨p, hp, _⟩ := triggers `Bool (by simp [reservedTriggers]) o h
    obtain ⟨T, t, f, hT, ht, hf, hTt, hTf⟩ := source.bool p hp
    refine ⟨T.mapHead m.ρ, t.mapHead m.ρ, f.mapHead m.ρ, ?_, ?_, ?_, ?_, ?_⟩
    · exact litC_mapHead m.env decor support (by simp [reservedLiteralNames]) hT
    · exact litC_mapHead m.env decor support (by simp [reservedLiteralNames]) ht
    · exact litC_mapHead m.env decor support (by simp [reservedLiteralNames]) hf
    · simpa using defeqR_mapHead m.env (MapsToHeadRen.all_right .all m.ρ) hTt
    · simpa using defeqR_mapHead m.env (MapsToHeadRen.all_right .all m.ρ) hTf
  eq o rc h hc := by
    obtain ⟨p, hp, roles⟩ := triggers `Eq (by simp [reservedTriggers]) o h
    obtain ⟨r, hr, rfl⟩ := roles rc hc
    obtain ⟨η, rfl, block⟩ := source.eq p r hp hr
    refine ⟨m.ρ.apply η, rfl, ?_⟩
    rw [EnvMap.get_block m.env η, block, eq_block_mapHead]

end Leap.ModuleTheory
