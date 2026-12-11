module

public import SessionTheory.Ledger
public import SessionTheory.ArmKinds
public import SessionTheory.Prefixes
public import ModuleTheory.HeadTransport
public import ModuleTheory.ReplayDelta

/-! # Morphisms of module worlds -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

structure WMor (Ws Wt : TWorld) (φ : Placement → Placement) where
  ρ : HeadRen Ws.ζ Wt.ζ
  env : EnvMap Ws.E Wt.E ρ
  inj : ρ.Injective
  seed : ρ.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs) =
    (Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs
  coord : ∀ o rc, Ws.coord o = some rc → Wt.coord (φ o) = some (roleCoordMapHead ρ rc)
  decor : ∀ {ι} (η : Head Ws.ζ (.inductive ι)),
    Wt.indDecor (ρ.apply η) = (Ws.indDecor η).map (indBlockDecorMapHead ρ)

theorem roleCoordMapHead_prefix {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) (rc : RoleCoord (ζ := ζ₁)) :
    roleCoordMapHead p.toHeadRen rc = rc.map p := by
  cases rc <;> rfl

theorem indBlockDecorMapHead_prefix {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (p : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (dec : IndBlockDecor E₁ η) :
    indBlockDecorMapHead p.sigs.toHeadRen dec = dec.map p := by
  cases dec
  simp [indBlockDecorMapHead, IndBlockDecor.map, Ctx.map_eq_mapHead]

theorem indBlockDecorMapHead_comp {ζ₁ ζ₂ ζ₃ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
    (g : HeadRen ζ₂ ζ₃) (f : HeadRen ζ₁ ζ₂)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (dec : IndBlockDecor E₁ η) :
    indBlockDecorMapHead (E₂ := E₃) g (indBlockDecorMapHead (E₂ := E₂) f dec) =
      indBlockDecorMapHead (E₂ := E₃) (g.comp f) dec := by
  cases dec
  simp [indBlockDecorMapHead, Ctx.mapHead_comp]

def WMor.comp {W₁ W₂ W₃ : TWorld} {φ ψ : Placement → Placement}
    (g : WMor W₂ W₃ ψ) (f : WMor W₁ W₂ φ) : WMor W₁ W₃ (ψ ∘ φ) where
  ρ := g.ρ.comp f.ρ
  env := EnvMap.comp g.env f.env
  inj := fun h => f.inj (g.inj h)
  seed := by rw [HeadRen.comp_apply, f.seed, g.seed]
  coord o rc h := by
    simpa only [Function.comp_apply, roleCoordMapHead_comp] using g.coord (φ o) _ (f.coord o rc h)
  decor η := by
    change W₃.indDecor (g.ρ.apply (f.ρ.apply η)) = _
    rw [g.decor, f.decor]
    cases W₁.indDecor η with
    | none => rfl
    | some d => exact congrArg some (indBlockDecorMapHead_comp g.ρ f.ρ d)

private theorem headPositionLt {ζ : Sigs} {sig : Sig} (η : Head ζ sig) : η.position < ζ.length := by
  induction η with
  | here => simp [Head.position, Sigs.length]
  | there η ih => simp [Head.position, Sigs.length]; omega

theorem headPositionInj {ζ : Sigs} {s₁ s₂ : Sig} {η₁ : Head ζ s₁} {η₂ : Head ζ s₂}
    (h : η₁.position = η₂.position) : s₁ = s₂ ∧ HEq η₁ η₂ := by
  induction η₁ with
  | here =>
    cases η₂ with
    | here => exact ⟨rfl, HEq.rfl⟩
    | there η₂ =>
      have := headPositionLt η₂
      simp only [Head.position] at h
      omega
  | there η₁ ih =>
    cases η₂ with
    | here =>
      have := headPositionLt η₁
      simp only [Head.position] at h
      omega
    | there η₂ =>
      obtain ⟨rfl, hEq⟩ := ih h
      cases hEq
      exact ⟨rfl, HEq.rfl⟩

/-- On a coupled source world, a placement embedding fixes the image of every logical head. -/
theorem wmor_unique_on {Ws Wt : TWorld} {φ ψ : Placement → Placement}
    (m : WMor Ws Wt φ) (m' : WMor Ws Wt ψ)
    (agree : ∀ o rc, Ws.coord o = some rc → φ o = ψ o)
    (roles : ∀ sig (η : Head Ws.ζ sig), RolesBound Ws sig η)
    (formers : ∀ {ι} (η : Head Ws.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs).position →
      0 < ι.nsorts) :
    m.ρ = m'.ρ := by
  ext sig η
  have mapped {o rc} (h : Ws.coord o = some rc) :
      roleCoordMapHead m.ρ rc = roleCoordMapHead m'.ρ rc := by
    have left := m.coord o rc h
    rw [agree o rc h] at left
    exact Option.some.inj (left.symm.trans (m'.coord o rc h))
  cases sig with
  | const k nl =>
    obtain ⟨_, h⟩ := roles (.const k nl) η
    exact eq_of_heq (RoleCoord.const.inj (mapped h)).2.2
  | quot =>
    obtain ⟨_, h⟩ := roles .quot η
    exact RoleCoord.quotTy.inj (mapped h)
  | «inductive» ι =>
    let seed := (Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs
    by_cases h : η.position = seed.position
    · obtain ⟨hSig, hHead⟩ := headPositionInj h
      cases Sig.inductive.inj hSig
      have hη : η = seed := eq_of_heq hHead
      rw [hη]
      exact m.seed.trans m'.seed.symm
    · have hRoles := roles (.inductive ι) η
      change η.position ≠ _ at h
      rw [RolesBound, ite_eq_right h] at hRoles
      obtain ⟨_, h⟩ := hRoles.2.1 ⟨0, formers η h⟩
      exact eq_of_heq (RoleCoord.ind.inj (mapped h)).2.1

theorem wmor_unique {Ws Wt : TWorld} {φ : Placement → Placement} (m m' : WMor Ws Wt φ)
    (roles : ∀ sig (η : Head Ws.ζ sig), RolesBound Ws sig η)
    (formers : ∀ {ι} (η : Head Ws.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs).position →
      0 < ι.nsorts) : m.ρ = m'.ρ :=
  wmor_unique_on m m' (fun _ _ _ => rfl) roles formers

/-- A prefix carries the earlier world when decorations also reflect along the prefix. -/
def WMor.ofPrefix {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hExtend : BindingsExtendT W₀ W₁ ext added)
    (reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁,
      W₁.indDecor (η.map ext.sigs) = some d₁ →
        ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext) :
    WMor W₀ W₁ id where
  ρ := ext.sigs.toHeadRen
  env := EnvMap.ofPrefix ext
  inj := HeadRen.Injective.ofPrefix ext.sigs
  seed := by
    change ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W₀.pre.sigs).map ext.sigs =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map W₁.pre.sigs
    apply eq_of_heq (headPositionInj ?_).2
    rw [head_position_map, head_position_map, head_position_map]
  coord o rc h := by
    simpa only [id_eq, roleCoordMapHead_prefix] using hExtend.2.2.2.1 o rc h
  decor η := by
    change W₁.indDecor (η.map ext.sigs) = _
    cases hd : W₀.indDecor η with
    | some d =>
      change W₁.indDecor (η.map ext.sigs) = some (indBlockDecorMapHead ext.sigs.toHeadRen d)
      rw [indBlockDecorMapHead_prefix ext d]
      exact hExtend.2.2.2.2.2.2 η d hd
    | none =>
      cases ht : W₁.indDecor (η.map ext.sigs) with
      | none => rfl
      | some d =>
        obtain ⟨_, h, _⟩ := reflect η d ht
        rw [hd] at h
        cases h

/-- At a fixed prefix, the coordinates determine the set of newly bound pairs. -/
theorem bindingsExtend_mem_iff {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hExtend : BindingsExtendT W₀ W₁ ext added) {o : Placement} {rc : RoleCoord (ζ := W₁.ζ)} :
    (o, rc) ∈ added ↔ W₀.coord o = none ∧ W₁.coord o = some rc := by
  constructor
  · exact hExtend.2.2.2.2.2.1 (o, rc)
  · rintro ⟨old, new⟩
    rcases hExtend.2.2.2.2.1 o rc new with ⟨_, prior, _⟩ | fresh
    · rw [old] at prior
      cases prior
    · exact fresh

def ExtAt {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ)
    (exts : Ws₀.E.as ⟶ Ws₁.E.as) (added : List (Placement × RoleCoord (ζ := Ws₁.ζ)))
    (Wt₁ : TWorld) (extt : Wt₀.E.as ⟶ Wt₁.E.as) (m₁ : WMor Ws₁ Wt₁ φ) : Prop :=
  (∀ {sig} (η : Head Ws₀.ζ sig), m₁.ρ.apply (η.map exts.sigs) = (m.ρ.apply η).map extt.sigs) ∧
  BindingsExtendT Wt₀ Wt₁ extt (added.map fun (o, rc) => (φ o, roleCoordMapHead m₁.ρ rc)) ∧
  (∀ {sig} (η : Head Wt₁.ζ sig),
    (∃ η₀ : Head Wt₀.ζ sig, η = η₀.map extt.sigs) ∨
    (∃ ηs : Head Ws₁.ζ sig, η = m₁.ρ.apply ηs ∧
      ∀ ηs₀ : Head Ws₀.ζ sig, ηs ≠ ηs₀.map exts.sigs)) ∧
  (∀ {ι} (η : Head Wt₀.ζ (.inductive ι)) d₁, Wt₁.indDecor (η.map extt.sigs) = some d₁ →
    ∃ d₀, Wt₀.indDecor η = some d₀ ∧ d₁ = d₀.map extt)

def Ext {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ)
    (exts : Ws₀.E.as ⟶ Ws₁.E.as) (added : List (Placement × RoleCoord (ζ := Ws₁.ζ)))
    (Wt₁ : TWorld) : Prop :=
  ∃ extt m₁, ExtAt m exts added Wt₁ extt m₁

/-- Two placements of one source step give the receiver step between their endpoints. -/
theorem ext_composite {Wh₀ Wh₁ Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φs φt ψ : Placement → Placement}
    {s₀ : WMor Wh₀ Ws₀ φs} {s₁ : WMor Wh₁ Ws₁ φs}
    {t₀ : WMor Wh₀ Wt₀ φt} {t₁ : WMor Wh₁ Wt₁ φt}
    {eh : Wh₀.E.as ⟶ Wh₁.E.as} {es : Ws₀.E.as ⟶ Ws₁.E.as} {et : Wt₀.E.as ⟶ Wt₁.E.as}
    {added : List (Placement × RoleCoord (ζ := Wh₁.ζ))}
    (home : BindingsExtendT Wh₀ Wh₁ eh added)
    (source : ExtAt s₀ eh added Ws₁ es s₁) (target : ExtAt t₀ eh added Wt₁ et t₁)
    (n₀ : WMor Ws₀ Wt₀ ψ) (n₁ : WMor Ws₁ Wt₁ ψ)
    (agree : ∀ o rc, Wh₁.coord o = some rc → ψ (φs o) = φt o)
    (sRoles : ∀ sig (η : Head Ws₀.ζ sig), RolesBound Ws₀ sig η)
    (sFormers : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws₀.pre.sigs).position →
      0 < ι.nsorts)
    (hRoles : ∀ sig (η : Head Wh₁.ζ sig), RolesBound Wh₁ sig η)
    (hFormers : ∀ {ι} (η : Head Wh₁.ζ (.inductive ι)),
      η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wh₁.pre.sigs).position →
      0 < ι.nsorts) :
    ExtAt n₀ es (added.map fun (o, rc) => (φs o, roleCoordMapHead s₁.ρ rc)) Wt₁ et n₁ := by
  let ps := WMor.ofPrefix source.2.1 source.2.2.2
  let pt := WMor.ofPrefix target.2.1 target.2.2.2
  have squareRen : (n₁.comp ps).ρ = (pt.comp n₀).ρ :=
    wmor_unique (n₁.comp ps) (pt.comp n₀) sRoles sFormers
  have square : ∀ {sig} (η : Head Ws₀.ζ sig),
      n₁.ρ.apply (η.map es.sigs) = (n₀.ρ.apply η).map et.sigs :=
    fun η => congrArg (fun r => r.apply η) squareRen
  have nextRen : (n₁.comp s₁).ρ = t₁.ρ :=
    wmor_unique_on (n₁.comp s₁) t₁ agree hRoles hFormers
  have mapAdded :
      (added.map fun (o, rc) => (φs o, roleCoordMapHead s₁.ρ rc)).map
          (fun (o, rc) => (ψ o, roleCoordMapHead n₁.ρ rc)) =
        added.map fun (o, rc) => (φt o, roleCoordMapHead t₁.ρ rc) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨o, rc⟩ hMem
    have hc := (bindingsExtend_mem_iff home).mp hMem
    change (ψ (φs o), roleCoordMapHead n₁.ρ (roleCoordMapHead s₁.ρ rc)) =
      (φt o, roleCoordMapHead t₁.ρ rc)
    rw [agree o rc hc.2, roleCoordMapHead_comp]
    exact congrArg (fun ren => (φt o, roleCoordMapHead ren rc)) nextRen
  refine ⟨square, ?_, ?_, target.2.2.2⟩
  · rw [mapAdded]
    exact target.2.1
  · intro sig η
    by_cases earlier : ∃ η₀ : Head Wt₀.ζ sig, η = η₀.map et.sigs
    · exact .inl earlier
    · rcases target.2.2.1 η with old | ⟨ηh, hPlaced, _⟩
      · exact (earlier old).elim
      · have relocated : η = n₁.ρ.apply (s₁.ρ.apply ηh) :=
          hPlaced.trans (congrArg (fun ren => ren.apply ηh) nextRen).symm
        refine .inr ⟨s₁.ρ.apply ηh, relocated, fun η₀ hOld => earlier ⟨n₀.ρ.apply η₀, ?_⟩⟩
        rw [relocated, hOld, square]

theorem ext_empty {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ) :
    ExtAt m (exts := .refl) [] Wt .refl m := by
  refine ⟨fun _ => rfl, bindingsExtend_refl Wt, ?_, ?_⟩
  · intro sig η
    exact .inl ⟨η, rfl⟩
  · intro ι η d h
    exact ⟨d, h, (indBlockDecor_map_refl d).symm⟩

/-- Adding a role of an existing head preserves the source morphism. -/
def WMor.bindRole {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    (o : Placement) (rc : RoleCoord (ζ := Ws.ζ))
    (freshS : ∀ p, Ws.coord p ≠ some rc)
    (freshT : ∀ p, Wt.coord p ≠ some (roleCoordMapHead m.ρ rc))
    (publicS : rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs).position)
    (publicT : (roleCoordMapHead m.ρ rc).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs).position)
    (vacantT : Wt.coord (φ o) = none) :
    WMor (Ws.bindRole o rc freshS publicS)
      (Wt.bindRole (φ o) (roleCoordMapHead m.ρ rc) freshT publicT) φ where
  ρ := m.ρ
  env := m.env
  inj := m.inj
  seed := m.seed
  coord p c h := by
    change (if p = o then some rc else Ws.coord p) = some c at h
    change (if φ p = φ o then some (roleCoordMapHead m.ρ rc) else Wt.coord (φ p)) =
      some (roleCoordMapHead m.ρ c)
    by_cases same : p = o
    · obtain rfl := same
      simp only [↓reduceIte] at h
      cases h
      simp
    · rw [ite_eq_right same] at h
      have prior := m.coord p c h
      have separated : φ p ≠ φ o := by
        intro eq
        rw [eq, vacantT] at prior
        cases prior
      rw [ite_eq_right separated, prior]
  decor η := m.decor η

theorem ext_bindRole {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    (o : Placement) (rc : RoleCoord (ζ := Ws.ζ))
    (freshS : ∀ p, Ws.coord p ≠ some rc)
    (freshT : ∀ p, Wt.coord p ≠ some (roleCoordMapHead m.ρ rc))
    (publicS : rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs).position)
    (publicT : (roleCoordMapHead m.ρ rc).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs).position)
    (vacantT : Wt.coord (φ o) = none) :
    ExtAt m (Ws₁ := Ws.bindRole o rc freshS publicS) .refl ([(o, rc)])
      (Wt.bindRole (φ o) (roleCoordMapHead m.ρ rc) freshT publicT) .refl
      (m.bindRole o rc freshS freshT publicS publicT vacantT) := by
  refine ⟨fun _ => rfl, bindRole_extends _ _ _ _ _ vacantT, ?_, ?_⟩
  · intro sig η
    exact .inl ⟨η, rfl⟩
  · intro ι η d h
    exact ⟨d, h, (indBlockDecor_map_refl d).symm⟩

theorem liftSelf_step {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) (sig : Sig) :
    (r.liftSelf sig).comp (Sigs.Prefix.step (sig := sig) .refl).toHeadRen =
      (Sigs.Prefix.step (sig := sig) .refl).toHeadRen.comp r := by
  ext _ _
  rfl

private theorem headPosition_new {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) {sig sig' : Sig}
    (η : Head (ζ₁.snoc sig) sig') (new : η.position = ζ₁.length) :
    ((r.liftSelf sig).apply η).position = ζ₂.length := by
  cases η with
  | here => rfl
  | there η => exact (Nat.ne_of_lt (headPositionLt η) new).elim

theorem roleIndex_new {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) {sig : Sig}
    (role : RoleCoord (ζ := ζ₁.snoc sig)) (new : role.entryIndex = ζ₁.length) :
    (roleCoordMapHead (r.liftSelf sig) role).entryIndex = ζ₂.length := by
  cases role with
  | const _ _ η | ind η _ | ctor η _ _ | recr η _ | quotTy η | quotMk η | quotLift η | quotInd η =>
    exact headPosition_new r η new

theorem roleMap_step {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) (sig : Sig)
    (role : RoleCoord (ζ := ζ₁)) :
    roleCoordMapHead (r.liftSelf sig) (role.map (Sigs.Prefix.step .refl)) =
      (roleCoordMapHead r role).map (Sigs.Prefix.step .refl) := by
  rw [← roleCoordMapHead_prefix, ← roleCoordMapHead_prefix,
    roleCoordMapHead_comp, roleCoordMapHead_comp, liftSelf_step]

/-- A new entry with a single role is carried to the mapped entry and role. -/
theorem ext_snoc_one {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {sig : Sig} (entry : Entry Ws.ζ sig) (o : Placement) (rc : RoleCoord (ζ := Ws.ζ.snoc sig))
    (new : rc.entryIndex = Ws.ζ.length)
    (vacantT : Wt.coord (φ o) = none) (wf : EnvWF Wt.E) (entryWF : EntryWF Ws.E entry) :
    ∃ Wt₁, Ext m (Ws₁ := Ws.snoc entry o rc new) (Env.Prefix.step .refl) ([(o, rc)]) Wt₁ ∧ EnvWF Wt₁.E := by
  let entry' := entryMapHead m.ρ entry
  let rc' := roleCoordMapHead (m.ρ.liftSelf sig) rc
  let rcNew := roleIndex_new m.ρ rc new
  let Ws₁ := Ws.snoc entry o rc new
  let Wt₁ := Wt.snoc entry' (φ o) rc' rcNew
  let stepT : Wt.E.as ⟶ Wt₁.E.as := .step .refl
  let m₁ : WMor Ws₁ Wt₁ φ := {
    ρ := m.ρ.liftSelf sig
    env := EnvMap.snoc m.env rfl
    inj := HeadRen.Injective.liftSelf m.inj sig
    seed := congrArg Head.there m.seed
    coord := by
      intro p role h
      by_cases same : p = o
      · obtain rfl := same
        simp only [Ws₁, TWorld.snoc, ↓reduceIte] at h
        cases Option.some.inj h
        simp [Wt₁, TWorld.snoc, rc']
        rfl
      · have old : (Ws.coord p).map (RoleCoord.map (Sigs.Prefix.step .refl)) = some role := by
          simpa only [Ws₁, TWorld.snoc, ite_eq_right same] using h
        obtain ⟨prior, hPrior, rfl⟩ := Option.map_eq_some_iff.mp old
        have mapped := m.coord p prior hPrior
        have separated : φ p ≠ φ o := by
          intro eq
          rw [eq, vacantT] at mapped
          cases mapped
        change (if φ p = φ o then some rc' else (Wt.coord (φ p)).map
          (RoleCoord.map (Sigs.Prefix.step .refl))) = _
        rw [ite_eq_right separated, mapped, Option.map_some]
        exact congrArg some (roleMap_step m.ρ sig prior).symm
    decor := by
      intro ι η
      cases η with
      | here => rfl
      | there η =>
        change Wt₁.indDecor (.there (m.ρ.apply η)) = _
        rw [TWorld.snoc_indDecor_there, m.decor, TWorld.snoc_indDecor_there]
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
            exact (congrArg (fun r => (fields s c).mapHead r) (liftSelf_step m.ρ sig).symm).trans
              (Ctx.mapHead_comp (m.ρ.liftSelf sig) (Sigs.Prefix.step .refl).toHeadRen (fields s c)).symm
  }
  refine ⟨Wt₁, ⟨stepT, m₁, fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩
  · exact snoc_extends Wt entry' (φ o) rc' rcNew vacantT
  · intro sig η
    cases η with
    | here => exact .inr ⟨.here, rfl, fun _ h => by cases h⟩
    | there η => exact .inl ⟨η, rfl⟩
  · intro ι η d h
    change Wt₁.indDecor (.there η) = some d at h
    rw [TWorld.snoc_indDecor_there] at h
    obtain ⟨prior, hPrior, hMap⟩ := Option.map_eq_some_iff.mp h
    exact ⟨prior, hPrior, hMap.symm⟩
  · exact wf.snoc (entryWF_mapHead m.env entryWF)

end Leap.ModuleTheory
