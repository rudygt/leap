module

public import ModuleTheory.Catalogue

/-!
# Gluing a transported step into a target world

A cut `u = u₀.push y` takes the step of its origin's home through a morphism `mu` from the home's
predecessor and `Ext`. Given morphisms from `u₀` and from the home's successor into one target
world that agree on the home's predecessor, `WMor.glue` is the morphism from `u` into the target:
it is the first on the heads `u₀` already had and the second on the heads the step adds.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

theorem indBlockDecorMapHead_id {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) : indBlockDecorMapHead (E₂ := E) HeadRen.id d = d := by
  cases d
  simp [indBlockDecorMapHead]

theorem decor_of_eq_id {W : TWorld} {r : HeadRen W.ζ W.ζ} (hr : r = HeadRen.id) {ι : IndSig}
    (η : Head W.ζ (.inductive ι)) :
    W.indDecor (r.apply η) = (W.indDecor η).map (indBlockDecorMapHead r) := by
  subst hr
  change W.indDecor η = _
  cases W.indDecor η with
  | none => rfl
  | some d => exact congrArg some (indBlockDecorMapHead_id d).symm

/-- The identity morphism of a world over the identity placement map. -/
def WMor.id (W : TWorld) : WMor W W _root_.id where
  ρ := HeadRen.id
  env := fun η => (entryMapHead_id (W.E.get η)).symm
  inj := fun h => h
  seed := rfl
  coord o rc h := by rw [roleCoordMapHead_id]; exact h
  decor η := decor_of_eq_id rfl η

/-- A morphism depends on its placement map only at the bound placements. -/
def WMor.congr {Ws Wt : TWorld} {φ ψ : Placement → Placement} (m : WMor Ws Wt φ)
    (h : ∀ o rc, Ws.coord o = some rc → φ o = ψ o) : WMor Ws Wt ψ :=
  { m with coord := fun o rc hc => h o rc hc ▸ m.coord o rc hc }

/-- The position of the private seed head, the same in every world. -/
abbrev seedPos : Nat := (Head.here : Head punitSigs (.inductive PUnit.sig)).position

theorem seed_position (W : TWorld) :
    ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs).position = seedPos :=
  head_position_map _ _

/-- The role a coupled world binds for each public head: a constant's, a quotient type's, and an
inductive block's first former. -/
def headRole {ζ : Sigs} : (sig : Sig) → Head ζ sig → Option (RoleCoord (ζ := ζ))
  | .const k nl, η => some (.const k nl η)
  | .quot, η => some (.quotTy η)
  | .inductive ι, η => if h : 0 < ι.nsorts then some (.ind η ⟨0, h⟩) else none

theorem headRole_mapHead {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) (sig : Sig) (η : Head ζ₁ sig) :
    headRole sig (r.apply η) = (headRole sig η).map (roleCoordMapHead r) := by
  cases sig with
  | const k nl => rfl
  | quot => rfl
  | «inductive» ι =>
    by_cases h : 0 < ι.nsorts
    · simp [headRole, h, roleCoordMapHead]
    · simp [headRole, h]

theorem headRole_map {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) (sig : Sig) (η : Head ζ₁ sig) :
    headRole sig (η.map p) = (headRole sig η).map (RoleCoord.map p) := by
  have h := headRole_mapHead p.toHeadRen sig η
  simp only [Sigs.Prefix.toHeadRen_apply] at h
  rw [h]
  cases headRole sig η with
  | none => rfl
  | some rc => exact congrArg some (roleCoordMapHead_prefix p rc)

theorem headRole_entryIndex {ζ : Sigs} {sig : Sig} {η : Head ζ sig} {rc : RoleCoord (ζ := ζ)}
    (h : headRole sig η = some rc) : rc.entryIndex = η.position := by
  cases sig with
  | const k nl => cases h; rfl
  | quot => cases h; rfl
  | «inductive» ι =>
    by_cases hs : 0 < ι.nsorts
    · simp only [headRole, hs, ↓reduceDIte, Option.some.injEq] at h
      subst h; rfl
    · simp [headRole, hs] at h

/-- A role read off a head at a mapped coordinate comes from a head of the smaller signature. -/
theorem headRole_eq_map {ζ₀ ζ₁ : Sigs} (p : ζ₀ ⟶ ζ₁) {sig : Sig} {η : Head ζ₁ sig}
    {rc₀ : RoleCoord (ζ := ζ₀)} (h : headRole sig η = some (rc₀.map p)) :
    ∃ η₀ : Head ζ₀ sig, η = η₀.map p := by
  cases sig with
  | const k nl =>
    cases rc₀ <;> simp only [headRole, RoleCoord.map, Option.some.injEq] at h <;>
      try (cases h; done)
    obtain ⟨rfl, rfl, hη⟩ := RoleCoord.const.inj h
    exact ⟨_, eq_of_heq hη⟩
  | quot =>
    cases rc₀ <;> simp only [headRole, RoleCoord.map, Option.some.injEq] at h <;>
      try (cases h; done)
    exact ⟨_, RoleCoord.quotTy.inj h⟩
  | «inductive» ι =>
    by_cases hs : 0 < ι.nsorts
    · cases rc₀ <;> simp only [headRole, hs, ↓reduceDIte, RoleCoord.map, Option.some.injEq] at h <;>
        try (cases h; done)
      obtain ⟨hι, hη, -⟩ := RoleCoord.ind.inj h
      subst hι
      exact ⟨_, eq_of_heq hη⟩
    · simp [headRole, hs] at h

/-- Every public head of a catalogued world has its role bound. -/
theorem headRole_bound {W : TWorld} (roles : ∀ sig (η : Head W.ζ sig), RolesBound W sig η)
    (formers : ∀ {ι} (η : Head W.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs).position →
      0 < ι.nsorts)
    {sig : Sig} (η : Head W.ζ sig) (pub : η.position ≠ seedPos) :
    ∃ o rc, headRole sig η = some rc ∧ W.coord o = some rc := by
  have pub' : η.position ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs).position := by
    rw [seed_position]; exact pub
  cases sig with
  | const k nl =>
    obtain ⟨o, h⟩ := roles _ η
    exact ⟨o, _, rfl, h⟩
  | quot =>
    obtain ⟨o, h⟩ := roles _ η
    exact ⟨o, _, rfl, h⟩
  | «inductive» ι =>
    have hr := roles _ η
    rw [RolesBound, ite_eq_right pub'] at hr
    have hs := formers η pub'
    obtain ⟨o, h⟩ := hr.2.1 ⟨0, hs⟩
    exact ⟨o, _, by simp [headRole, hs], h⟩

/-- The seed head is the only head at the seed position. -/
theorem seed_unique (W : TWorld) {sig : Sig} {η : Head W.ζ sig} (h : η.position = seedPos) :
    sig = .inductive PUnit.sig ∧
      HEq η ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs) :=
  headPositionInj (h.trans (seed_position W).symm)

/-- A head bound by a coordinate is public. -/
theorem public_of_coord (W : TWorld) {sig : Sig} {η : Head W.ζ sig} {o : Placement}
    {rc : RoleCoord (ζ := W.ζ)} (hr : headRole sig η = some rc) (hc : W.coord o = some rc) :
    η.position ≠ seedPos := by
  intro hs
  apply W.seedPriv o rc hc
  rw [headRole_entryIndex hr, hs]
  exact (seed_position W).symm

/-- The seed head of an extended world is the image of the predecessor's. -/
theorem seed_map {W₀ W₁ : TWorld} (ext : W₀.E.as ⟶ W₁.E.as) :
    ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W₀.pre.sigs).map ext.sigs =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map W₁.pre.sigs := by
  apply eq_of_heq (headPositionInj ?_).2
  rw [head_position_map, seed_position, seed_position]

section Glue

variable {Wh₀ Wh₁ Wu₀ Wu Wt : TWorld} {φu φ χ : Placement → Placement}
  {mu : WMor Wh₀ Wu₀ φu} {exts : Wh₀.E.as ⟶ Wh₁.E.as}
  {addeds : List (Placement × RoleCoord (ζ := Wh₁.ζ))} {extu : Wu₀.E.as ⟶ Wu.E.as}
  {mu₁ : WMor Wh₁ Wu φu}

/-- A head the home step adds has its role among the step's new bindings. -/
theorem new_bound (home : BindingsExtendT Wh₀ Wh₁ exts addeds)
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts)
    {sig : Sig} (ηs : Head Wh₁.ζ sig) (new : ∀ a : Head Wh₀.ζ sig, ηs ≠ a.map exts.sigs) :
    ∃ o rc, headRole sig ηs = some rc ∧ (o, rc) ∈ addeds := by
  have pub : ηs.position ≠ seedPos := by
    intro hs
    obtain ⟨rfl, hη⟩ := seed_unique Wh₁ hs
    exact new _ ((eq_of_heq hη).trans (seed_map exts).symm)
  obtain ⟨o, rc, hr, hc⟩ := headRole_bound hRoles hFormers ηs pub
  refine ⟨o, rc, hr, (bindingsExtend_mem_iff home).mpr ⟨?_, hc⟩⟩
  cases h₀ : Wh₀.coord o with
  | none => rfl
  | some rc₀ =>
    have h₁ := home.2.2.2.1 o rc₀ h₀
    rw [hc] at h₁
    rw [Option.some.inj h₁] at hr
    obtain ⟨a, ha⟩ := headRole_eq_map exts.sigs hr
    exact (new a ha).elim

/-- The image of a head the home step adds is not a head of the predecessor. -/
theorem new_image_fresh (step : ExtAt mu exts addeds Wu extu mu₁)
    (home : BindingsExtendT Wh₀ Wh₁ exts addeds)
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts)
    (uRoles : ∀ sig (η : Head Wu₀.ζ sig), RolesBound Wu₀ sig η)
    (uFormers : ∀ {ι} (η : Head Wu₀.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wu₀.pre.sigs).position →
      0 < ι.nsorts)
    {sig : Sig} (ηs : Head Wh₁.ζ sig) (new : ∀ a : Head Wh₀.ζ sig, ηs ≠ a.map exts.sigs)
    (η₀ : Head Wu₀.ζ sig) : mu₁.ρ.apply ηs ≠ η₀.map extu.sigs := by
  intro hη
  obtain ⟨o, rc, hr, hmem⟩ := new_bound home hRoles hFormers ηs new
  have hmem' : (φu o, roleCoordMapHead mu₁.ρ rc) ∈
      addeds.map fun (o, rc) => (φu o, roleCoordMapHead mu₁.ρ rc) :=
    List.mem_map_of_mem (f := fun (p : Placement × RoleCoord (ζ := Wh₁.ζ)) =>
      (φu p.1, roleCoordMapHead mu₁.ρ p.2)) hmem
  obtain ⟨vacant, bound⟩ := step.2.1.2.2.2.2.2.1 _ hmem'
  have hr' : headRole sig (mu₁.ρ.apply ηs) = some (roleCoordMapHead mu₁.ρ rc) := by
    rw [headRole_mapHead, hr]; rfl
  have pub : η₀.position ≠ seedPos := by
    have := public_of_coord Wu hr' bound
    rwa [hη, head_position_map] at this
  obtain ⟨p, rc₀, hr₀, hc₀⟩ := headRole_bound uRoles uFormers η₀ pub
  have moved := step.2.1.2.2.2.1 p rc₀ hc₀
  rw [hη, headRole_map, hr₀] at hr'
  rw [← Option.some.inj hr'] at bound
  rw [Wu.coordInj p (φu o) _ moved bound] at hc₀
  rw [hc₀] at vacant
  cases vacant

variable (step : ExtAt mu exts addeds Wu extu mu₁) (n₀ : WMor Wu₀ Wt φ) (n₁ : WMor Wh₁ Wt χ)
include step

open Classical in
/-- The glued renaming: `n₀` on the heads of the predecessor, `n₁` on the images of new heads. -/
noncomputable def glueRen : HeadRen Wu.ζ Wt.ζ :=
  ⟨fun {sig} η =>
    if h : ∃ η₀ : Head Wu₀.ζ sig, η = η₀.map extu.sigs then n₀.ρ.apply (Classical.choose h)
    else n₁.ρ.apply (Classical.choose ((step.2.2.1 η).resolve_left h))⟩

theorem glueRen_old {sig : Sig} (η₀ : Head Wu₀.ζ sig) :
    (glueRen step n₀ n₁).apply (η₀.map extu.sigs) = n₀.ρ.apply η₀ := by
  have h : ∃ a : Head Wu₀.ζ sig, η₀.map extu.sigs = a.map extu.sigs := ⟨η₀, rfl⟩
  simp only [glueRen]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  exact (HeadRen.Injective.ofPrefix extu.sigs (Classical.choose_spec h)).symm

theorem glueRen_new (home : BindingsExtendT Wh₀ Wh₁ exts addeds)
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts)
    (uRoles : ∀ sig (η : Head Wu₀.ζ sig), RolesBound Wu₀ sig η)
    (uFormers : ∀ {ι} (η : Head Wu₀.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wu₀.pre.sigs).position →
      0 < ι.nsorts)
    (square : ∀ {sig} (η : Head Wh₀.ζ sig),
      n₀.ρ.apply (mu.ρ.apply η) = n₁.ρ.apply (η.map exts.sigs))
    {sig : Sig} (ηs : Head Wh₁.ζ sig) :
    (glueRen step n₀ n₁).apply (mu₁.ρ.apply ηs) = n₁.ρ.apply ηs := by
  by_cases old : ∃ a : Head Wh₀.ζ sig, ηs = a.map exts.sigs
  · obtain ⟨a, rfl⟩ := old
    rw [step.1 a, glueRen_old, square]
  · have new : ∀ a : Head Wh₀.ζ sig, ηs ≠ a.map exts.sigs := fun a h => old ⟨a, h⟩
    have notOld : ¬ ∃ η₀ : Head Wu₀.ζ sig, mu₁.ρ.apply ηs = η₀.map extu.sigs := by
      rintro ⟨η₀, h⟩
      exact new_image_fresh step home hRoles hFormers uRoles uFormers ηs new η₀ h
    simp only [glueRen]
    rw [dite_eq_right_of_eq_false (eq_false notOld)]
    congr 1
    exact mu₁.inj (Classical.choose_spec ((step.2.2.1 (mu₁.ρ.apply ηs)).resolve_left notOld)).1.symm

theorem glueRen_comp_old : (glueRen step n₀ n₁).comp extu.sigs.toHeadRen = n₀.ρ := by
  ext sig η; exact glueRen_old step n₀ n₁ η

theorem glueRen_comp_new (home : BindingsExtendT Wh₀ Wh₁ exts addeds)
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts)
    (uRoles : ∀ sig (η : Head Wu₀.ζ sig), RolesBound Wu₀ sig η)
    (uFormers : ∀ {ι} (η : Head Wu₀.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wu₀.pre.sigs).position →
      0 < ι.nsorts)
    (square : ∀ {sig} (η : Head Wh₀.ζ sig),
      n₀.ρ.apply (mu.ρ.apply η) = n₁.ρ.apply (η.map exts.sigs)) :
    (glueRen step n₀ n₁).comp mu₁.ρ = n₁.ρ := by
  ext sig η; exact glueRen_new step n₀ n₁ home hRoles hFormers uRoles uFormers square η

/-- An old head and a new head of the pushed world have different images in the target. -/
theorem glue_apart (home : BindingsExtendT Wh₀ Wh₁ exts addeds)
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts)
    (uRoles : ∀ sig (η : Head Wu₀.ζ sig), RolesBound Wu₀ sig η)
    (uFormers : ∀ {ι} (η : Head Wu₀.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wu₀.pre.sigs).position →
      0 < ι.nsorts)
    (agree : ∀ p ∈ addeds, φ (φu p.1) = χ p.1)
    (injφ : ∀ a b rca rcb, Wu.coord a = some rca → Wu.coord b = some rcb → φ a = φ b → a = b)
    {sig : Sig} (a : Head Wu₀.ζ sig) (b : Head Wh₁.ζ sig)
    (newB : ∀ c : Head Wh₀.ζ sig, b ≠ c.map exts.sigs) : n₀.ρ.apply a ≠ n₁.ρ.apply b := by
  intro hab
  obtain ⟨o, rc, hr, hmem⟩ := new_bound home hRoles hFormers b newB
  have hmem' : (φu o, roleCoordMapHead mu₁.ρ rc) ∈
      addeds.map fun (o, rc) => (φu o, roleCoordMapHead mu₁.ρ rc) :=
    List.mem_map_of_mem (f := fun (p : Placement × RoleCoord (ζ := Wh₁.ζ)) =>
      (φu p.1, roleCoordMapHead mu₁.ρ p.2)) hmem
  obtain ⟨vacant, bound⟩ := step.2.1.2.2.2.2.2.1 _ hmem'
  have hc := n₁.coord o rc ((bindingsExtend_mem_iff home).mp hmem).2
  have hrt : headRole sig (n₁.ρ.apply b) = some (roleCoordMapHead n₁.ρ rc) := by
    rw [headRole_mapHead, hr]; rfl
  have pubA : a.position ≠ seedPos := by
    intro hs
    obtain ⟨rfl, ha⟩ := seed_unique Wu₀ hs
    have hseed : n₁.ρ.apply b =
        (Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs := by
      rw [← hab, eq_of_heq ha, n₀.seed]
    exact public_of_coord Wt hrt hc (by rw [hseed, seed_position])
  obtain ⟨p, rc₀, hr₀, hc₀⟩ := headRole_bound uRoles uFormers a pubA
  have ht := n₀.coord p rc₀ hc₀
  have hra : headRole sig (n₀.ρ.apply a) = some (roleCoordMapHead n₀.ρ rc₀) := by
    rw [headRole_mapHead, hr₀]; rfl
  rw [hab, hrt] at hra
  rw [← Option.some.inj hra] at ht
  have same := Wt.coordInj _ _ _ ht hc
  rw [← agree (o, rc) hmem] at same
  have := injφ p (φu o) _ _ (step.2.1.2.2.2.1 p rc₀ hc₀) bound same
  rw [this] at hc₀
  rw [hc₀] at vacant
  cases vacant

/-- The morphism from the pushed cut's world into the target. -/
noncomputable def WMor.glue (home : BindingsExtendT Wh₀ Wh₁ exts addeds)
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts)
    (uRoles : ∀ sig (η : Head Wu₀.ζ sig), RolesBound Wu₀ sig η)
    (uFormers : ∀ {ι} (η : Head Wu₀.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wu₀.pre.sigs).position →
      0 < ι.nsorts)
    (square : ∀ {sig} (η : Head Wh₀.ζ sig),
      n₀.ρ.apply (mu.ρ.apply η) = n₁.ρ.apply (η.map exts.sigs))
    (agree : ∀ p ∈ addeds, φ (φu p.1) = χ p.1)
    (injφ : ∀ a b rca rcb, Wu.coord a = some rca → Wu.coord b = some rcb → φ a = φ b → a = b) :
    WMor Wu Wt φ where
  ρ := glueRen step n₀ n₁
  env := by
    intro sig η
    rcases step.2.2.1 η with ⟨η₀, rfl⟩ | ⟨ηs, rfl, -⟩
    · change Wt.E.get (((glueRen step n₀ n₁).comp extu.sigs.toHeadRen).apply η₀) =
        entryMapHead (glueRen step n₀ n₁) (Wu.E.get (extu.sigs.toHeadRen.apply η₀))
      rw [EnvMap.ofPrefix extu η₀, entryMapHead_comp, glueRen_comp_old]
      exact n₀.env η₀
    · change Wt.E.get (((glueRen step n₀ n₁).comp mu₁.ρ).apply ηs) = _
      rw [mu₁.env ηs, entryMapHead_comp,
        glueRen_comp_new step n₀ n₁ home hRoles hFormers uRoles uFormers square]
      exact n₁.env ηs
  inj := by
    intro sig a b hab
    have hnew : ∀ {sig} (ηs : Head Wh₁.ζ sig),
        (glueRen step n₀ n₁).apply (mu₁.ρ.apply ηs) = n₁.ρ.apply ηs :=
      fun ηs => glueRen_new step n₀ n₁ home hRoles hFormers uRoles uFormers square ηs
    have hapart : ∀ {sig} (a : Head Wu₀.ζ sig) (b : Head Wh₁.ζ sig),
        (∀ c : Head Wh₀.ζ sig, b ≠ c.map exts.sigs) → n₀.ρ.apply a ≠ n₁.ρ.apply b :=
      fun a b => glue_apart step n₀ n₁ home hRoles hFormers uRoles uFormers agree injφ a b
    rcases step.2.2.1 a with ⟨a₀, rfl⟩ | ⟨as, rfl, newA⟩ <;>
      rcases step.2.2.1 b with ⟨b₀, rfl⟩ | ⟨bs, rfl, newB⟩
    · rw [glueRen_old, glueRen_old] at hab
      rw [n₀.inj hab]
    · rw [glueRen_old, hnew] at hab
      exact (hapart a₀ bs newB hab).elim
    · rw [glueRen_old, hnew] at hab
      exact (hapart b₀ as newA hab.symm).elim
    · rw [hnew, hnew] at hab
      rw [n₁.inj hab]
  seed := by
    rw [← seed_map extu, glueRen_old]
    exact n₀.seed
  coord := by
    intro o rc hc
    rcases step.2.1.2.2.2.2.1 o rc hc with ⟨rc₀, h₀, rfl⟩ | hmem
    · rw [← roleCoordMapHead_prefix extu.sigs rc₀, roleCoordMapHead_comp, glueRen_comp_old]
      exact n₀.coord o rc₀ h₀
    · obtain ⟨⟨o', rc'⟩, hmem', heq⟩ := List.mem_map.mp hmem
      cases heq
      rw [roleCoordMapHead_comp, glueRen_comp_new step n₀ n₁ home hRoles hFormers uRoles uFormers square,
        agree (o', rc') hmem']
      exact n₁.coord o' rc' ((bindingsExtend_mem_iff home).mp hmem').2
  decor := by
    intro ι η
    rcases step.2.2.1 η with ⟨η₀, rfl⟩ | ⟨ηs, rfl, -⟩
    · have hu : Wu.indDecor (extu.sigs.toHeadRen.apply η₀) =
          (Wu₀.indDecor η₀).map (indBlockDecorMapHead extu.sigs.toHeadRen) := by
        cases h₀ : Wu₀.indDecor η₀ with
        | some d =>
          rw [Option.map_some, indBlockDecorMapHead_prefix]
          exact step.2.1.2.2.2.2.2.2 η₀ d h₀
        | none =>
          cases h₁ : Wu.indDecor (extu.sigs.toHeadRen.apply η₀) with
          | none => rfl
          | some d₁ =>
            obtain ⟨d₀, hd₀, -⟩ := step.2.2.2 η₀ d₁ h₁
            rw [h₀] at hd₀
            cases hd₀
      change Wt.indDecor (((glueRen step n₀ n₁).comp extu.sigs.toHeadRen).apply η₀) =
        (Wu.indDecor (extu.sigs.toHeadRen.apply η₀)).map _
      have key := n₀.decor η₀
      rw [← glueRen_comp_old step n₀ n₁] at key
      rw [hu, key]
      cases Wu₀.indDecor η₀ with
      | none => rfl
      | some d => exact congrArg some (indBlockDecorMapHead_comp _ _ d).symm
    · change Wt.indDecor (((glueRen step n₀ n₁).comp mu₁.ρ).apply ηs) = _
      have key := n₁.decor ηs
      rw [← glueRen_comp_new step n₀ n₁ home hRoles hFormers uRoles uFormers square] at key
      rw [mu₁.decor ηs, key]
      cases Wh₁.indDecor ηs with
      | none => rfl
      | some d => exact congrArg some (indBlockDecorMapHead_comp _ _ d).symm

/-- Without new bindings the home step adds no head, so every head of the pushed world is old. -/
theorem old_of_empty (home : BindingsExtendT Wh₀ Wh₁ exts addeds) (empty : addeds = [])
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts)
    {sig : Sig} (η : Head Wu.ζ sig) : ∃ η₀ : Head Wu₀.ζ sig, η = η₀.map extu.sigs := by
  rcases step.2.2.1 η with old | ⟨ηs, -, new⟩
  · exact old
  · obtain ⟨o, rc, -, hmem⟩ := new_bound home hRoles hFormers ηs new
    rw [empty] at hmem
    cases hmem

/-- The renaming of a pushed world all of whose heads are old: `n₀` read through the prefix. -/
noncomputable def oldRen (allOld : ∀ {sig} (η : Head Wu.ζ sig), ∃ η₀ : Head Wu₀.ζ sig, η = η₀.map extu.sigs) :
    HeadRen Wu.ζ Wt.ζ :=
  ⟨fun η => n₀.ρ.apply (Classical.choose (allOld η))⟩

omit step in
theorem oldRen_comp (allOld : ∀ {sig} (η : Head Wu.ζ sig), ∃ η₀ : Head Wu₀.ζ sig, η = η₀.map extu.sigs) :
    (oldRen n₀ allOld).comp extu.sigs.toHeadRen = n₀.ρ := by
  ext sig η₀
  change n₀.ρ.apply (Classical.choose (allOld (η₀.map extu.sigs))) = n₀.ρ.apply η₀
  congr 1
  exact (HeadRen.Injective.ofPrefix extu.sigs (Classical.choose_spec (allOld (η₀.map extu.sigs)))).symm

/-- The morphism from the pushed cut's world into the target when the home step binds nothing. -/
noncomputable def WMor.extendOld (home : BindingsExtendT Wh₀ Wh₁ exts addeds) (empty : addeds = [])
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts) :
    WMor Wu Wt φ :=
  have allOld : ∀ {sig} (η : Head Wu.ζ sig), ∃ η₀ : Head Wu₀.ζ sig, η = η₀.map extu.sigs :=
    fun η => old_of_empty step home empty hRoles hFormers η
  { ρ := oldRen n₀ allOld
    env := by
      intro sig η
      obtain ⟨η₀, rfl⟩ := allOld η
      change Wt.E.get (((oldRen n₀ allOld).comp extu.sigs.toHeadRen).apply η₀) =
        entryMapHead (oldRen n₀ allOld) (Wu.E.get (extu.sigs.toHeadRen.apply η₀))
      rw [EnvMap.ofPrefix extu η₀, entryMapHead_comp, oldRen_comp]
      exact n₀.env η₀
    inj := by
      intro sig a b hab
      obtain ⟨a₀, rfl⟩ := allOld a
      obtain ⟨b₀, rfl⟩ := allOld b
      change ((oldRen n₀ allOld).comp extu.sigs.toHeadRen).apply a₀ =
        ((oldRen n₀ allOld).comp extu.sigs.toHeadRen).apply b₀ at hab
      rw [oldRen_comp] at hab
      rw [n₀.inj hab]
    seed := by
      rw [← seed_map extu]
      change ((oldRen n₀ allOld).comp extu.sigs.toHeadRen).apply _ = _
      rw [oldRen_comp]
      exact n₀.seed
    coord := by
      intro o rc hc
      rcases step.2.1.2.2.2.2.1 o rc hc with ⟨rc₀, h₀, rfl⟩ | hmem
      · rw [← roleCoordMapHead_prefix extu.sigs rc₀, roleCoordMapHead_comp, oldRen_comp]
        exact n₀.coord o rc₀ h₀
      · rw [empty] at hmem
        cases hmem
    decor := by
      intro ι η
      obtain ⟨η₀, rfl⟩ := allOld η
      have hu : Wu.indDecor (extu.sigs.toHeadRen.apply η₀) =
          (Wu₀.indDecor η₀).map (indBlockDecorMapHead extu.sigs.toHeadRen) := by
        cases h₀ : Wu₀.indDecor η₀ with
        | some d =>
          rw [Option.map_some, indBlockDecorMapHead_prefix]
          exact step.2.1.2.2.2.2.2.2 η₀ d h₀
        | none =>
          cases h₁ : Wu.indDecor (extu.sigs.toHeadRen.apply η₀) with
          | none => rfl
          | some d₁ =>
            obtain ⟨d₀, hd₀, -⟩ := step.2.2.2 η₀ d₁ h₁
            rw [h₀] at hd₀
            cases hd₀
      change Wt.indDecor (((oldRen n₀ allOld).comp extu.sigs.toHeadRen).apply η₀) =
        (Wu.indDecor (extu.sigs.toHeadRen.apply η₀)).map _
      have key := n₀.decor η₀
      rw [← oldRen_comp n₀ allOld] at key
      rw [hu, key]
      cases Wu₀.indDecor η₀ with
      | none => rfl
      | some d => exact congrArg some (indBlockDecorMapHead_comp _ _ d).symm }

end Glue

end Leap.ModuleTheory
