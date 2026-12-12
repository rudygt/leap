module

public import SessionTheory.Tables

/-!
# Extending a world

Theory paper §4.2: a world with one more entry (T7, `TWorld.snoc`), whose bindings extend the old
ones by one pair (T8), and a world with one more role on an existing head (T9,
`TWorld.bindRole`).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-- T7: one more entry, bound at `occ` to `rc`; the new head has no decoration. -/
def TWorld.snoc (W₀ : TWorld) {sig : Sig} (entry : Entry W₀.ζ sig) (occ : Placement)
    (rc : RoleCoord (ζ := W₀.ζ.snoc sig)) (hidx : rc.entryIndex = W₀.ζ.length) : TWorld where
  ζseed := W₀.ζseed
  ζ := W₀.ζ.snoc sig
  seedEnv := W₀.seedEnv
  E := W₀.E.snoc entry
  seedFromPUnit := W₀.seedFromPUnit
  aboveSeed := W₀.aboveSeed.step
  coord o := if o = occ then some rc else (W₀.coord o).map (RoleCoord.map (Sigs.Prefix.step .refl))
  indDecor := @fun ι η =>
    match sig, entry, η with
    | _, _, .here => none
    | _, e', .there η₀ =>
      (W₀.indDecor η₀).map (IndBlockDecor.map (E₁ := W₀.E) (E₂ := W₀.E.snoc e') (.step .refl))
  coordInj o₁ o₂ c h₁ h₂ := by
    by_cases ho1 : o₁ = occ <;> by_cases ho2 : o₂ = occ
    · exact ho1.trans ho2.symm
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨c₂, _, hEq⟩ := h₂
      have hlt : c₂.entryIndex < W₀.ζ.length := roleCoord_entryIndex_lt c₂
      have hIdx : c.entryIndex = c₂.entryIndex := by rw [← hEq, roleCoord_entryIndex_map]
      rw [← h₁, hidx] at hIdx; omega
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨c₁, _, hEq⟩ := h₁
      have hlt : c₁.entryIndex < W₀.ζ.length := roleCoord_entryIndex_lt c₁
      have hIdx : c.entryIndex = c₁.entryIndex := by rw [← hEq, roleCoord_entryIndex_map]
      rw [← h₂, hidx] at hIdx; omega
    · simp only [ho1, ho2, ↓reduceIte, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨c₁, hc₁, hEq₁⟩ := h₁
      obtain ⟨c₂, hc₂, hEq₂⟩ := h₂
      have hEq : c₁ = c₂ := roleCoord_map_step_inj (hEq₁.trans hEq₂.symm)
      exact W₀.coordInj o₁ o₂ c₁ hc₁ (hEq ▸ hc₂)
  seedPriv o c h := by
    by_cases ho : o = occ
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      rw [← h, hidx]
      have hlt : (Head.here.map W₀.pre.sigs).position < W₀.ζ.length := head_position_lt _
      change W₀.ζ.length ≠ (Head.here.map W₀.pre.sigs).position
      omega
    · simp only [ho, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨c₀, hc₀, rfl⟩ := h
      rw [roleCoord_entryIndex_map]
      exact W₀.seedPriv o c₀ hc₀

theorem TWorld.snoc_indDecor_there (W₀ : TWorld) {sig : Sig} (entry : Entry W₀.ζ sig)
    (occ : Placement) (rc : RoleCoord (ζ := W₀.ζ.snoc sig)) (hidx : rc.entryIndex = W₀.ζ.length)
    {ι : IndSig} (η : Head W₀.ζ (.inductive ι)) :
    (W₀.snoc entry occ rc hidx).indDecor (.there η) =
      (W₀.indDecor η).map (IndBlockDecor.map (Env.Prefix.step (entry := entry) .refl)) := by
  rfl

/-- T8. -/
theorem snoc_extends (W₀ : TWorld) {sig : Sig} (entry : Entry W₀.ζ sig) (occ : Placement)
    (rc : RoleCoord (ζ := W₀.ζ.snoc sig)) (hidx : rc.entryIndex = W₀.ζ.length)
    (hocc : W₀.coord occ = none) :
    BindingsExtendT W₀ (W₀.snoc entry occ rc hidx) (Env.Prefix.step .refl) ([(occ, rc)]) := by
  refine ⟨rfl, HEq.rfl, HEq.rfl, ?_, ?_, ?_, ?_⟩
  · intro o rc₀ ho
    have hne : o ≠ occ := by rintro rfl; rw [hocc] at ho; cases ho
    simp only [TWorld.snoc, hne, ↓reduceIte, ho, Option.map_some]
    rfl
  · intro o rc₁ ho
    change (if o = occ then some rc else (W₀.coord o).map (RoleCoord.map (Sigs.Prefix.step .refl)))
      = some rc₁ at ho
    by_cases he : o = occ
    · subst he
      rw [ite_eq_left rfl] at ho
      obtain rfl := Option.some.inj ho
      exact .inr (List.mem_singleton.mpr rfl)
    · rw [ite_eq_right he] at ho
      obtain ⟨rc₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp ho
      exact .inl ⟨rc₀, h₀, rfl⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hocc, by simp [TWorld.snoc]⟩
  · intro ι η d hd
    change (W₀.snoc entry occ rc hidx).indDecor (.there η) = _
    rw [TWorld.snoc_indDecor_there, hd]
    rfl

/-- T9: one more role on an existing head, bound at `occ`. -/
def TWorld.bindRole (W₀ : TWorld) (occ : Placement) (rc : RoleCoord (ζ := W₀.ζ))
    (hfresh : ∀ o, W₀.coord o ≠ some rc)
    (hseed : rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
      W₀.pre.sigs).position) : TWorld where
  ζseed := W₀.ζseed
  ζ := W₀.ζ
  seedEnv := W₀.seedEnv
  E := W₀.E
  seedFromPUnit := W₀.seedFromPUnit
  aboveSeed := W₀.aboveSeed
  coord o := if o = occ then some rc else W₀.coord o
  indDecor := W₀.indDecor
  coordInj o₁ o₂ c h₁ h₂ := by
    by_cases ho1 : o₁ = occ <;> by_cases ho2 : o₂ = occ
    · exact ho1.trans ho2.symm
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq] at h₁ h₂
      subst h₁; exact absurd h₂ (hfresh o₂)
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq] at h₁ h₂
      subst h₂; exact absurd h₁ (hfresh o₁)
    · simp only [ho1, ho2, ↓reduceIte] at h₁ h₂
      exact W₀.coordInj o₁ o₂ c h₁ h₂
  seedPriv o c h := by
    by_cases ho : o = occ
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hseed
    · simp only [ho, ↓reduceIte] at h
      exact W₀.seedPriv o c h

/-- T9, extension. -/
theorem bindRole_extends (W₀ : TWorld) (occ : Placement) (rc : RoleCoord (ζ := W₀.ζ))
    (hfresh : ∀ o, W₀.coord o ≠ some rc)
    (hseed : rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
      W₀.pre.sigs).position)
    (hocc : W₀.coord occ = none) :
    BindingsExtendT W₀ (W₀.bindRole occ rc hfresh hseed) .refl ([(occ, rc)]) := by
  refine ⟨rfl, HEq.rfl, HEq.rfl, ?_, ?_, ?_, ?_⟩
  · intro o rc₀ ho
    have hne : o ≠ occ := by rintro rfl; rw [hocc] at ho; cases ho
    change (if o = occ then some rc else W₀.coord o) = some (rc₀.map Sigs.Prefix.refl)
    rw [ite_eq_right hne, ho, roleCoord_map_refl]
  · intro o rc₁ ho
    change (if o = occ then some rc else W₀.coord o) = some rc₁ at ho
    by_cases he : o = occ
    · subst he
      rw [ite_eq_left rfl] at ho
      obtain rfl := Option.some.inj ho
      exact .inr (List.mem_singleton.mpr rfl)
    · rw [ite_eq_right he] at ho
      exact .inl ⟨rc₁, ho, (roleCoord_map_refl rc₁).symm⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hocc, by simp [TWorld.bindRole]⟩
  · intro ι η d hd
    change W₀.indDecor η = _
    rw [hd]
    exact congrArg some (indBlockDecor_map_refl d).symm

end Leap.SessionTheory
