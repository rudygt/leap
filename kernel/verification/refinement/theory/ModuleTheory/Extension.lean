module

public import ModuleTheory.GroupExtension
public import ModuleTheory.Quotients
public import ModuleTheory.Glue

/-!
# Transporting one step (X0)

A source step `BindingsExtendT Ws₀ Ws₁ exts addeds` of one of three shapes extends any target world
`Wt₀` with a morphism `m : WMor Ws₀ Wt₀ φ`: (a) one new entry whose new bindings are all at the
new head, (b) one new role of an old head, (c) nothing. The step relations give `Ws₁` only up to
equations of its signature and environment; each shape first normalizes `Ws₁` to the canonical
world of that step (`worldSnocRoles`, `TWorld.bindRole`, `Ws₀`), whose transport is
`ext_snoc_roles`, `ext_bindRole` and `ext_empty`.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

/-- Environment prefixes between two fixed environments are unique. -/
theorem envPrefix_eq {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (p q : Env.Prefix E₁ E₂) : p = q := by
  induction q with
  | refl =>
    cases p with
    | refl => rfl
    | step p' =>
      have := sigsPrefix_length_le p'.sigs
      simp only [Sigs.length] at this
      omega
  | step q' ih =>
    cases p with
    | refl =>
      have := sigsPrefix_length_le q'.sigs
      simp only [Sigs.length] at this
      omega
    | step p' => rw [ih p']

theorem addedRole_eq_none {ζ : Sigs} {added : List (Placement × RoleCoord (ζ := ζ))} {o : Placement}
    (h : addedRole added o = none) (rc : RoleCoord (ζ := ζ)) : (o, rc) ∉ added := by
  intro hmem
  unfold addedRole at h
  split at h
  · cases h
  · rename_i absent
    exact absent ⟨rc, hmem⟩

theorem roleCoord_map_refl {ζ : Sigs} (rc : RoleCoord (ζ := ζ)) : rc.map .refl = rc := by
  cases rc <;> rfl

/-- A morphism sends heads other than the seed to heads other than the seed. -/
theorem head_public_map {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {sig : Sig} (η : Head Ws.ζ sig) (pub : η.position ≠ seedPos) :
    (m.ρ.apply η).position ≠ seedPos := by
  intro hs
  obtain ⟨rfl, hη⟩ := seed_unique Wt hs
  have same : m.ρ.apply η = m.ρ.apply
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs) :=
    (eq_of_heq hη).trans m.seed.symm
  rw [m.inj same, seed_position] at pub
  exact pub rfl

theorem roleCoord_public_map {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {rc : RoleCoord (ζ := Ws.ζ)}
    (pub : rc.entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs).position) :
    (roleCoordMapHead m.ρ rc).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs).position := by
  rw [seed_position] at pub ⊢
  cases rc with
  | const _ _ η | ind η _ | ctor η _ _ | recr η _ | quotTy η | quotMk η | quotLift η | quotInd η =>
    exact head_public_map m η pub

/-- Shape (a): the world after one new entry whose new bindings are all at the new head is the
canonical one. -/
theorem snoc_normal {Ws₀ Ws₁ : TWorld} {sig : Sig} {e : Entry Ws₀.ζ sig}
    (hζ : Ws₁.ζ = Ws₀.ζ.snoc sig) (hE : HEq Ws₁.E (Ws₀.E.snoc e))
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (new : ∀ p ∈ addeds, p.2.entryIndex = Ws₀.ζ.length)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts) :
    ∃ (added : List (Placement × RoleCoord (ζ := Ws₀.ζ.snoc sig))), ∃ functional injective new' extra,
      Ws₁ = worldSnocRoles Ws₀ e added functional injective new' extra ∧ HEq addeds added ∧
      HEq exts (Env.Prefix.step (entry := e) (Env.Prefix.refl (E := Ws₀.E))) := by
  obtain ⟨ζseed₁, ζ₁, seedEnv₁, E₁, sfp₁, above₁, coord₁, decor₁, inj₁, priv₁⟩ := Ws₁
  dsimp only at hζ hE
  subst hζ
  have hE' := eq_of_heq hE
  subst hE'
  obtain ⟨hseed, hsenv, habove, hkeep, hback, hadd, hdecor⟩ := hb
  dsimp only at hseed hsenv
  subst hseed
  have hsenv' := eq_of_heq hsenv
  subst hsenv'
  have hexts : exts = Env.Prefix.step .refl := envPrefix_eq _ _
  subst hexts
  have hsfp : sfp₁ = Ws₀.seedFromPUnit := envPrefix_eq _ _
  subst hsfp
  have habove' : above₁ = Ws₀.aboveSeed.step := (eq_of_heq habove).symm
  subst habove'
  have functional : ∀ {o r s}, (o, r) ∈ addeds → (o, s) ∈ addeds → r = s := by
    intro o r s hr hs
    have h₁ := (hadd _ hr).2
    have h₂ := (hadd _ hs).2
    exact Option.some.inj (h₁.symm.trans h₂)
  have injective : ∀ {o p r}, (o, r) ∈ addeds → (p, r) ∈ addeds → o = p := by
    intro o p r ho hp
    exact inj₁ o p r (hadd _ ho).2 (hadd _ hp).2
  refine ⟨addeds, functional, injective, new, decor₁, ?_, HEq.rfl, HEq.rfl⟩
  have hcoord : coord₁ = fun o => (addedRole addeds o).orElse fun _ =>
      (Ws₀.coord o).map (RoleCoord.map (Sigs.Prefix.step .refl)) := by
    funext o
    cases ha : addedRole addeds o with
    | some rc =>
      simp only [Option.orElse_some]
      exact (hadd _ ((addedRole_spec functional).mp ha)).2
    | none =>
      simp only [Option.orElse_none]
      cases h₀ : Ws₀.coord o with
      | some rc₀ => exact hkeep o rc₀ h₀
      | none =>
        cases h₁ : coord₁ o with
        | none => rfl
        | some rc₁ =>
          rcases hback o rc₁ h₁ with ⟨rc₀, h₀', -⟩ | hmem
          · rw [h₀] at h₀'; cases h₀'
          · exact (addedRole_eq_none ha rc₁ hmem).elim
  unfold worldSnocRoles
  congr 1
  funext ι η
  cases η with
  | here => rfl
  | there prev =>
    change decor₁ (.there prev) = (Ws₀.indDecor prev).map (IndBlockDecor.map (.step .refl))
    cases h₀ : Ws₀.indDecor prev with
    | some d => exact hdecor prev d h₀
    | none =>
      cases h₁ : decor₁ (.there prev) with
      | none => rfl
      | some d₁ =>
        obtain ⟨d₀, hd₀, -⟩ := reflect prev d₁ h₁
        rw [h₀] at hd₀
        cases hd₀

/-- X0, shape (a). -/
theorem ext_exists_snoc {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ)
    {sig : Sig} {e : Entry Ws₀.ζ sig}
    (hζ : Ws₁.ζ = Ws₀.ζ.snoc sig) (hE : HEq Ws₁.E (Ws₀.E.snoc e))
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (new : ∀ p ∈ addeds, p.2.entryIndex = Ws₀.ζ.length)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacantT : ∀ p ∈ addeds, Wt₀.coord (φ p.1) = none)
    (places : ∀ {p q : Placement × RoleCoord (ζ := Ws₁.ζ)},
      p ∈ addeds → q ∈ addeds → φ p.1 = φ q.1 → p.1 = q.1)
    (wf : EnvWF Wt₀.E) (entryWF : EntryWF Ws₀.E e) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
      ∃ hζ : Wt₁.ζ = Wt₀.ζ.snoc sig, HEq Wt₁.E (Wt₀.E.snoc (entryMapHead m.ρ e)) := by
  obtain ⟨added, functional, injective, new', extra, hW, hadd, hext⟩ :=
    snoc_normal hζ hE hb new reflect
  subst hW
  have h : addeds = added := eq_of_heq hadd
  have he : exts = Env.Prefix.step .refl := eq_of_heq hext
  rw [h, he]
  have back : ∀ {p}, p ∈ added → p ∈ addeds := fun hp => by rw [h]; exact hp
  exact ext_snoc_roles m e (fun p hp => (hb.2.2.2.2.2.1 p (back hp)).1)
    (fun p hp => vacantT p (back hp)) (fun hp hq hpq => places (back hp) (back hq) hpq) wf entryWF

/-- Shape (c): a step that binds nothing and keeps the environment is the identity. -/
theorem refl_normal {Ws₀ Ws₁ : TWorld} (hζ : Ws₁.ζ = Ws₀.ζ) (hE : HEq Ws₁.E Ws₀.E)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} (hb : BindingsExtendT Ws₀ Ws₁ exts ([]))
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts) :
    Ws₁ = Ws₀ ∧ HEq exts (Env.Prefix.refl (E := Ws₀.E)) := by
  obtain ⟨ζseed₁, ζ₁, seedEnv₁, E₁, sfp₁, above₁, coord₁, decor₁, inj₁, priv₁⟩ := Ws₁
  dsimp only at hζ hE
  subst hζ
  have hE' := eq_of_heq hE
  subst hE'
  obtain ⟨hseed, hsenv, habove, hkeep, hback, _, hdecor⟩ := hb
  dsimp only at hseed hsenv
  subst hseed
  have hsenv' := eq_of_heq hsenv
  subst hsenv'
  have hexts : exts = Env.Prefix.refl := envPrefix_eq _ _
  subst hexts
  have hsfp : sfp₁ = Ws₀.seedFromPUnit := envPrefix_eq _ _
  subst hsfp
  have habove' : above₁ = Ws₀.aboveSeed := (eq_of_heq habove).symm
  subst habove'
  refine ⟨?_, HEq.rfl⟩
  have hcoord : coord₁ = Ws₀.coord := by
    funext o
    cases h₀ : Ws₀.coord o with
    | some rc₀ => exact (hkeep o rc₀ h₀).trans (congrArg some (roleCoord_map_refl rc₀))
    | none =>
      cases h₁ : coord₁ o with
      | none => rfl
      | some rc₁ =>
        rcases hback o rc₁ h₁ with ⟨rc₀, h₀', -⟩ | hmem
        · rw [h₀] at h₀'; cases h₀'
        · cases hmem
  have hdec : @decor₁ = @Ws₀.indDecor := by
    funext ι η
    cases h₀ : Ws₀.indDecor η with
    | some d =>
      have := hdecor η d h₀
      exact this.trans (congrArg some (indBlockDecor_map_refl d))
    | none =>
      cases h₁ : decor₁ η with
      | none => rfl
      | some d₁ =>
        obtain ⟨d₀, hd₀, -⟩ := reflect η d₁ h₁
        rw [h₀] at hd₀
        cases hd₀
  cases Ws₀
  dsimp only at hcoord hdec ⊢
  congr

/-- X0, shape (c). -/
theorem ext_exists_refl {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ)
    (hζ : Ws₁.ζ = Ws₀.ζ) (hE : HEq Ws₁.E Ws₀.E)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} (hb : BindingsExtendT Ws₀ Ws₁ exts ([]))
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (wf : EnvWF Wt₀.E) :
    ∃ Wt₁, Ext m exts ([]) Wt₁ ∧ EnvWF Wt₁.E := by
  obtain ⟨hW, hext⟩ := refl_normal hζ hE hb reflect
  subst hW
  rw [show exts = Env.Prefix.refl from eq_of_heq hext]
  exact ⟨Wt₀, ⟨.refl, m, (ext_empty m)⟩, wf⟩

/-- Shape (b): a step that keeps the environment and binds one role of an old head is the
canonical one. -/
theorem bindRole_normal {Ws₀ Ws₁ : TWorld} (hζ : Ws₁.ζ = Ws₀.ζ) (hE : HEq Ws₁.E Ws₀.E)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {o : Placement} {rc : RoleCoord (ζ := Ws₁.ζ)}
    (hb : BindingsExtendT Ws₀ Ws₁ exts ([(o, rc)]))
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts) :
    ∃ (rc' : RoleCoord (ζ := Ws₀.ζ)), ∃ fresh pub,
      Ws₁ = Ws₀.bindRole o rc' fresh pub ∧ HEq rc rc' ∧
      HEq exts (Env.Prefix.refl (E := Ws₀.E)) := by
  obtain ⟨ζseed₁, ζ₁, seedEnv₁, E₁, sfp₁, above₁, coord₁, decor₁, inj₁, priv₁⟩ := Ws₁
  dsimp only at hζ hE
  subst hζ
  have hE' := eq_of_heq hE
  subst hE'
  obtain ⟨hseed, hsenv, habove, hkeep, hback, hadd, hdecor⟩ := hb
  dsimp only at hseed hsenv
  subst hseed
  have hsenv' := eq_of_heq hsenv
  subst hsenv'
  have hexts : exts = Env.Prefix.refl := envPrefix_eq _ _
  subst hexts
  have hsfp : sfp₁ = Ws₀.seedFromPUnit := envPrefix_eq _ _
  subst hsfp
  have habove' : above₁ = Ws₀.aboveSeed := (eq_of_heq habove).symm
  subst habove'
  obtain ⟨vacant, bound⟩ := hadd (o, rc) (List.mem_singleton_self _)
  dsimp only at vacant bound
  have fresh : ∀ p, Ws₀.coord p ≠ some rc := by
    intro p hp
    have := (hkeep p rc hp).trans (congrArg some (roleCoord_map_refl rc))
    have same := inj₁ p o rc this bound
    subst same
    rw [vacant] at hp
    cases hp
  have pub : rc.entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws₀.pre.sigs).position :=
    priv₁ o rc bound
  refine ⟨rc, fresh, pub, ?_, HEq.rfl, HEq.rfl⟩
  unfold TWorld.bindRole
  have hcoord : coord₁ = fun p => if p = o then some rc else Ws₀.coord p := by
    funext p
    by_cases hp : p = o
    · subst hp; simp only [↓reduceIte]; exact bound
    · simp only [hp, ↓reduceIte]
      cases h₀ : Ws₀.coord p with
      | some rc₀ => exact (hkeep p rc₀ h₀).trans (congrArg some (roleCoord_map_refl rc₀))
      | none =>
        cases h₁ : coord₁ p with
        | none => rfl
        | some rc₁ =>
          rcases hback p rc₁ h₁ with ⟨rc₀, h₀', -⟩ | hmem
          · rw [h₀] at h₀'; cases h₀'
          · exact (hp (Prod.mk.inj (List.mem_singleton.mp hmem)).1).elim
  have hdec : @decor₁ = @Ws₀.indDecor := by
    funext ι η
    cases h₀ : Ws₀.indDecor η with
    | some d =>
      have := hdecor η d h₀
      exact this.trans (congrArg some (indBlockDecor_map_refl d))
    | none =>
      cases h₁ : decor₁ η with
      | none => rfl
      | some d₁ =>
        obtain ⟨d₀, hd₀, -⟩ := reflect η d₁ h₁
        rw [h₀] at hd₀
        cases hd₀
  congr

/-- X0, shape (b): the target needs the transported role vacant (lemma V supplies it for a
quotient member). -/
theorem ext_exists_bindRole {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ)
    (hζ : Ws₁.ζ = Ws₀.ζ) (hE : HEq Ws₁.E Ws₀.E)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {o : Placement} {rc : RoleCoord (ζ := Ws₁.ζ)}
    (hb : BindingsExtendT Ws₀ Ws₁ exts ([(o, rc)]))
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (freshT : ∀ (rc' : RoleCoord (ζ := Ws₀.ζ)), HEq rc rc' →
      ∀ p, Wt₀.coord p ≠ some (roleCoordMapHead m.ρ rc'))
    (vacantT : Wt₀.coord (φ o) = none) (wf : EnvWF Wt₀.E) :
    ∃ Wt₁, Ext m exts ([(o, rc)]) Wt₁ ∧ EnvWF Wt₁.E ∧ Wt₁.ζ = Wt₀.ζ ∧ HEq Wt₁.E Wt₀.E := by
  obtain ⟨rc', fresh, pub, hW, hrc, hext⟩ := bindRole_normal hζ hE hb reflect
  have freshT' := freshT rc' hrc
  subst hW
  rw [show rc = rc' from eq_of_heq hrc, show exts = Env.Prefix.refl from eq_of_heq hext]
  exact ⟨Wt₀.bindRole (φ o) (roleCoordMapHead m.ρ rc') freshT' (roleCoord_public_map m pub),
    ⟨.refl, _, ext_bindRole m o rc' fresh freshT' pub (roleCoord_public_map m pub) vacantT⟩, wf, rfl,
    HEq.rfl⟩

end Leap.ModuleTheory
