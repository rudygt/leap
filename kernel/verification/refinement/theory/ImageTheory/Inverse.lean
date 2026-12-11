module

public import ModuleTheory.Glue
public import ModuleTheory.Morphism

/-!
# Inverting a world morphism

Image theory B1b (`wmor_inverse`): a morphism whose head renaming is onto every signature, over a
placement map that is a bijection between the placements with a coordinate on either side, has an
inverse morphism over the inverse placement map.
-/

@[expose] public section

namespace Leap.ImageTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory
  Layered.Check Leap.ModuleTheory

/-- The inverse of an onto, injective head renaming. -/
noncomputable def _root_.Metalean.HeadRen.inv {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂)
    (onto : ∀ sig (η : Head ζ₂ sig), ∃ η₀ : Head ζ₁ sig, r.apply η₀ = η) : HeadRen ζ₂ ζ₁ :=
  ⟨fun {sig} η => Classical.choose (onto sig η)⟩

theorem _root_.Metalean.HeadRen.apply_inv {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂)
    (onto : ∀ sig (η : Head ζ₂ sig), ∃ η₀ : Head ζ₁ sig, r.apply η₀ = η) {sig : Sig}
    (η : Head ζ₂ sig) : r.apply ((r.inv onto).apply η) = η :=
  Classical.choose_spec (onto sig η)

theorem _root_.Metalean.HeadRen.inv_comp {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) (inj : r.Injective)
    (onto : ∀ sig (η : Head ζ₂ sig), ∃ η₀ : Head ζ₁ sig, r.apply η₀ = η) :
    (r.inv onto).comp r = HeadRen.id := by
  ext sig η
  exact inj (r.apply_inv onto (r.apply η))

theorem _root_.Metalean.HeadRen.comp_inv {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂)
    (onto : ∀ sig (η : Head ζ₂ sig), ∃ η₀ : Head ζ₁ sig, r.apply η₀ = η) :
    r.comp (r.inv onto) = HeadRen.id := by
  ext sig η
  exact r.apply_inv onto η

/-- B1b. -/
noncomputable def wmorInverse {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    (onto : ∀ sig (η : Head Wt.ζ sig), ∃ η₀ : Head Ws.ζ sig, m.ρ.apply η₀ = η)
    (ψ : Placement → Placement)
    (back : ∀ o rc, Wt.coord o = some rc → (∃ rc₀, Ws.coord (ψ o) = some rc₀) ∧ φ (ψ o) = o) :
    WMor Wt Ws ψ where
  ρ := m.ρ.inv onto
  env := by
    intro sig η
    have h := m.env ((m.ρ.inv onto).apply η)
    rw [m.ρ.apply_inv onto η] at h
    rw [h, entryMapHead_comp, m.ρ.inv_comp m.inj onto, entryMapHead_id]
  inj := by
    intro sig η₁ η₂ h
    rw [← m.ρ.apply_inv onto η₁, ← m.ρ.apply_inv onto η₂, h]
  seed := by
    rw [← m.seed]
    exact congrArg (fun r : HeadRen Ws.ζ Ws.ζ => r.apply _) (m.ρ.inv_comp m.inj onto)
  coord o rc h := by
    obtain ⟨⟨rc₀, h₀⟩, hφ⟩ := back o rc h
    have h₁ := m.coord (ψ o) rc₀ h₀
    rw [hφ, h] at h₁
    rw [h₀, Option.some.injEq] at *
    cases h₁
    rw [roleCoordMapHead_comp, m.ρ.inv_comp m.inj onto, roleCoordMapHead_id]
  decor η := by
    obtain ⟨η₀, rfl⟩ := onto _ η
    rw [m.decor η₀, Option.map_map]
    change Ws.indDecor (((m.ρ.inv onto).comp m.ρ).apply η₀) = _
    have hd : ∀ d : IndBlockDecor Ws.E η₀,
        (indBlockDecorMapHead (E₂ := Ws.E) (m.ρ.inv onto) ∘ indBlockDecorMapHead (E₂ := Wt.E) m.ρ) d =
          indBlockDecorMapHead (E₂ := Ws.E) ((m.ρ.inv onto).comp m.ρ) d :=
      fun d => indBlockDecorMapHead_comp (E₃ := Ws.E) _ _ d
    rw [show (indBlockDecorMapHead (E₂ := Ws.E) (m.ρ.inv onto) ∘
        indBlockDecorMapHead (E₂ := Wt.E) m.ρ) =
        indBlockDecorMapHead (E₂ := Ws.E) ((m.ρ.inv onto).comp m.ρ) from funext hd]
    exact decor_of_eq_id (m.ρ.inv_comp m.inj onto) η₀

/-- B1b, with both inverse equations of the head renamings. -/
theorem wmor_inverse {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    (onto : ∀ sig (η : Head Wt.ζ sig), ∃ η₀ : Head Ws.ζ sig, m.ρ.apply η₀ = η)
    (ψ : Placement → Placement)
    (back : ∀ o rc, Wt.coord o = some rc → (∃ rc₀, Ws.coord (ψ o) = some rc₀) ∧ φ (ψ o) = o) :
    ∃ m' : WMor Wt Ws ψ, m'.ρ.comp m.ρ = HeadRen.id ∧ m.ρ.comp m'.ρ = HeadRen.id :=
  ⟨wmorInverse m onto ψ back, m.ρ.inv_comp m.inj onto, m.ρ.comp_inv onto⟩

end Leap.ImageTheory
