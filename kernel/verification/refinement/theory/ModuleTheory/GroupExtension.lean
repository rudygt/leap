module

public import ModuleTheory.Morphism

/-! # Extending a world by one entry with a group of new roles -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

noncomputable def addedRole {ζ : Sigs}
    (added : List (Placement × RoleCoord (ζ := ζ))) (o : Placement) : Option (RoleCoord (ζ := ζ)) :=
  open Classical in
  if existsRole : ∃ rc, (o, rc) ∈ added then some (Classical.choose existsRole) else none

theorem addedRole_spec {ζ : Sigs} {added : List (Placement × RoleCoord (ζ := ζ))}
    (functional : ∀ {o r s}, (o, r) ∈ added → (o, s) ∈ added → r = s)
    {o : Placement} {rc : RoleCoord (ζ := ζ)} :
    addedRole added o = some rc ↔ (o, rc) ∈ added := by
  unfold addedRole
  split
  · rename_i selected
    have read := Classical.choose_spec selected
    constructor
    · intro same
      exact Option.some.inj same ▸ read
    · intro h
      exact congrArg some (functional read h)
  · rename_i absent
    simp only [reduceCtorEq, false_iff]
    exact fun h => absent ⟨rc, h⟩

theorem addedRole_none {ζ : Sigs} {added : List (Placement × RoleCoord (ζ := ζ))}
    {o : Placement} (vacant : ∀ rc, (o, rc) ∉ added) : addedRole added o = none := by
  unfold addedRole
  split
  · rename_i selected
    exact (vacant _ (Classical.choose_spec selected)).elim
  · rfl

/-- Bind all roles of a new entry at once. The graph of new bindings is
functional in each direction and every role belongs to the new head. -/
noncomputable def worldSnocRoles (W : TWorld) {sig : Sig} (entry : Entry W.ζ sig)
    (added : List (Placement × RoleCoord (ζ := W.ζ.snoc sig)))
    (functional : ∀ {o r s}, (o, r) ∈ added → (o, s) ∈ added → r = s)
    (injective : ∀ {o p r}, (o, r) ∈ added → (p, r) ∈ added → o = p)
    (new : ∀ p ∈ added, p.2.entryIndex = W.ζ.length)
    (extra : ∀ {ι} (η : Head (W.ζ.snoc sig) (.inductive ι)),
      Option (IndBlockDecor (W.E.snoc entry) η)) : TWorld where
  ζseed := W.ζseed
  ζ := W.ζ.snoc sig
  seedEnv := W.seedEnv
  E := W.E.snoc entry
  seedFromPUnit := W.seedFromPUnit
  aboveSeed := W.aboveSeed.step
  coord o := (addedRole added o).orElse fun _ =>
    (W.coord o).map (RoleCoord.map (Sigs.Prefix.step .refl))
  indDecor := @fun ι η => match sig, entry, η with
    | _, _, .here => extra .here
    | _, e', .there prev =>
      (W.indDecor prev).map (IndBlockDecor.map (E₁ := W.E) (E₂ := W.E.snoc e') (.step .refl))
  coordInj := by
    intro o p rc ho hp
    cases atO : addedRole added o <;> cases atP : addedRole added p <;>
      simp only [atO, atP, Option.orElse_none, Option.orElse_some] at ho hp
    · obtain ⟨r, hr, hrc⟩ := Option.map_eq_some_iff.mp ho
      obtain ⟨s, hs, hsc⟩ := Option.map_eq_some_iff.mp hp
      have same := roleCoord_map_step_inj (hrc.trans hsc.symm)
      exact W.coordInj _ _ r hr (same ▸ hs)
    · obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp ho
      cases Option.some.inj hp
      have later := new _ ((addedRole_spec functional).mp atP)
      rw [roleCoord_entryIndex_map] at later
      exact (Nat.ne_of_lt (roleCoord_entryIndex_lt r) later).elim
    · obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      cases Option.some.inj ho
      have later := new _ ((addedRole_spec functional).mp atO)
      rw [roleCoord_entryIndex_map] at later
      exact (Nat.ne_of_lt (roleCoord_entryIndex_lt r) later).elim
    · cases Option.some.inj ho
      cases Option.some.inj hp
      exact injective ((addedRole_spec functional).mp atO) ((addedRole_spec functional).mp atP)
  seedPriv := by
    intro o rc hc
    cases atO : addedRole added o
    · simp only [atO, Option.orElse_none] at hc
      obtain ⟨prior, hPrior, rfl⟩ := Option.map_eq_some_iff.mp hc
      rw [roleCoord_entryIndex_map]
      exact W.seedPriv o prior hPrior
    · simp only [atO, Option.orElse_some] at hc
      cases Option.some.inj hc
      rw [new _ ((addedRole_spec functional).mp atO)]
      have bound : (Head.here.map W.pre.sigs).position < W.ζ.length := head_position_lt _
      exact Nat.ne_of_gt bound

private theorem worldSnocRoles_old_decor (W : TWorld) {sig : Sig} (entry : Entry W.ζ sig)
    {added functional injective new extra}
    {ι : IndSig} (η : Head W.ζ (.inductive ι)) :
    (worldSnocRoles W entry added functional injective new extra).indDecor (.there η) =
      (W.indDecor η).map (IndBlockDecor.map (Env.Prefix.step (entry := entry) .refl)) :=
  rfl

theorem worldSnocRoles_extends (W : TWorld) {sig : Sig} (entry : Entry W.ζ sig)
    {added functional injective new extra}
    (fresh : ∀ p ∈ added, W.coord p.1 = none) :
    BindingsExtendT W (worldSnocRoles W entry added functional injective new extra) (.step .refl) added := by
  refine ⟨rfl, HEq.rfl, HEq.rfl, ?_, ?_, ?_, ?_⟩
  · intro o rc prior
    have avail := addedRole_none (added := added) (o := o) fun r hr => by
      have absent := fresh _ hr
      rw [prior] at absent
      cases absent
    simp only [worldSnocRoles, avail, Option.orElse_none, prior, Option.map_some]
    rfl
  · intro o rc after
    change (addedRole added o).orElse (fun _ =>
      (W.coord o).map (RoleCoord.map (Sigs.Prefix.step .refl))) = some rc at after
    cases atO : addedRole added o
    · simp only [atO, Option.orElse_none] at after
      obtain ⟨prior, old, rfl⟩ := Option.map_eq_some_iff.mp after
      exact .inl ⟨prior, old, rfl⟩
    · simp only [atO, Option.orElse_some] at after
      cases Option.some.inj after
      exact .inr ((addedRole_spec functional).mp atO)
  · rintro ⟨o, rc⟩ h
    exact ⟨fresh _ h, by
      change (addedRole added o).orElse _ = some rc
      rw [(addedRole_spec functional).mpr h]
      rfl⟩
  · intro ι η d h
    change (worldSnocRoles W entry added functional injective new extra).indDecor (.there η) = _
    rw [worldSnocRoles_old_decor, h]
    rfl

/-- Relocate a group of new roles and its decoration to a new entry in the target. -/
theorem ext_snoc_roles {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {sig : Sig} (entry : Entry Ws.ζ sig) {added functional injective new extra}
    (vacantS : ∀ p ∈ added, Ws.coord p.1 = none)
    (vacantT : ∀ p ∈ added, Wt.coord (φ p.1) = none)
    (places : ∀ {p q : Placement × RoleCoord (ζ := Ws.ζ.snoc sig)},
      p ∈ added → q ∈ added → φ p.1 = φ q.1 → p.1 = q.1)
    (wf : EnvWF Wt.E) (entryWF : EntryWF Ws.E entry) :
    ∃ Wt₁, Ext m (Ws₁ := worldSnocRoles Ws entry added functional injective new extra)
      (.step .refl) added Wt₁ ∧ EnvWF Wt₁.E ∧
      ∃ hζ : Wt₁.ζ = Wt.ζ.snoc sig, HEq Wt₁.E (Wt.E.snoc (entryMapHead m.ρ entry)) := by
  let entry' := entryMapHead m.ρ entry
  let r := m.ρ.liftSelf sig
  let added' := added.map fun (o, rc) => (φ o, roleCoordMapHead r rc)
  have functional' : ∀ {o a b}, (o, a) ∈ added' → (o, b) ∈ added' → a = b := by
    intro o a b ha hb
    obtain ⟨⟨p, s⟩, hp, hpEq⟩ := List.mem_map.mp ha
    obtain ⟨⟨q, t⟩, hq, hqEq⟩ := List.mem_map.mp hb
    obtain ⟨hpO, hpR⟩ := Prod.mk.inj hpEq
    obtain ⟨hqO, hqR⟩ := Prod.mk.inj hqEq
    have same := places hp hq (hpO.trans hqO.symm)
    cases same
    exact hpR.symm.trans ((congrArg (roleCoordMapHead r) (functional hp hq)).trans hqR)
  have injective' : ∀ {o p a}, (o, a) ∈ added' → (p, a) ∈ added' → o = p := by
    intro o p a ho hp
    obtain ⟨⟨x, b⟩, hx, hxEq⟩ := List.mem_map.mp ho
    obtain ⟨⟨y, c⟩, hy, hyEq⟩ := List.mem_map.mp hp
    obtain ⟨hxO, hxR⟩ := Prod.mk.inj hxEq
    obtain ⟨hyO, hyR⟩ := Prod.mk.inj hyEq
    have same := roleCoordMapHead_inj (HeadRen.Injective.liftSelf m.inj sig) (hxR.trans hyR.symm)
    cases same
    exact hxO.symm.trans ((congrArg φ (injective hx hy)).trans hyO)
  have new' : ∀ p ∈ added', p.2.entryIndex = Wt.ζ.length := by
    rintro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact roleIndex_new m.ρ q.2 (new q hq)
  have vacant' : ∀ p ∈ added', Wt.coord p.1 = none := by
    rintro _ h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact vacantT q hq
  let extra' {ι} (η : Head (Wt.ζ.snoc sig) (.inductive ι)) :
      Option (IndBlockDecor (Wt.E.snoc entry') η) := by
    cases η with
    | here => exact (extra .here).map (indBlockDecorMapHead r)
    | there _ => exact none
  let Ws₁ := worldSnocRoles Ws entry added functional injective new extra
  let Wt₁ := worldSnocRoles Wt entry' added' functional' injective' new' extra'
  let stepT : Wt.E.as ⟶ Wt₁.E.as := .step .refl
  have source := worldSnocRoles_extends Ws entry (extra := extra) (functional := functional)
    (injective := injective) (new := new) vacantS
  have target := worldSnocRoles_extends Wt entry' (extra := extra') (functional := functional')
    (injective := injective') (new := new') vacant'
  let next : WMor Ws₁ Wt₁ φ := {
    ρ := r
    env := EnvMap.snoc m.env rfl
    inj := HeadRen.Injective.liftSelf m.inj sig
    seed := congrArg Head.there m.seed
    coord := by
      intro o rc hc
      rcases source.2.2.2.2.1 o rc hc with ⟨prior, hPrior, rfl⟩ | hNew
      · have kept := target.2.2.2.1 _ _ (m.coord o prior hPrior)
        exact kept.trans (congrArg some (roleMap_step m.ρ sig prior).symm)
      · exact (target.2.2.2.2.2.1 _ (List.mem_map_of_mem hNew)).2
    decor := by
      intro ι η
      change Wt₁.indDecor (r.apply η) = _
      cases η with
      | here => rfl
      | there η =>
        change Wt₁.indDecor (.there (m.ρ.apply η)) = _
        rw [worldSnocRoles_old_decor, m.decor, worldSnocRoles_old_decor]
        cases hd : Ws.indDecor η with
        | none => rfl
        | some d =>
          simp only [← indBlockDecorMapHead_prefix, Option.map_some]
          apply congrArg some
          rw [indBlockDecorMapHead_comp]
          cases d with
          | mk perm fields onlyProp =>
            simp only [indBlockDecorMapHead]
            congr 1
            funext s c
            exact (congrArg (fun ren => (fields s c).mapHead ren) (liftSelf_step m.ρ sig).symm).trans
              (Ctx.mapHead_comp r (Sigs.Prefix.step .refl).toHeadRen (fields s c)).symm
  }
  refine ⟨Wt₁, ⟨stepT, next, fun _ => rfl, target, ?_, ?_⟩, wf.snoc (entryWF_mapHead m.env entryWF),
    rfl, HEq.rfl⟩
  · intro j η
    cases η with
    | here => exact .inr ⟨Head.here, rfl, by intro η h; cases h⟩
    | there η => exact .inl ⟨η, rfl⟩
  · intro ι η d h
    change Wt₁.indDecor (.there η) = some d at h
    rw [worldSnocRoles_old_decor] at h
    obtain ⟨d₀, earlier, same⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d₀, earlier, same.symm⟩

end Leap.ModuleTheory
