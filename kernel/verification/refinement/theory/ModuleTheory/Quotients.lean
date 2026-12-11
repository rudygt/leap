module

public import ModuleTheory.Morphism

/-! # Quotient groups at an introducing capture -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

structure QuotCapture where
  row : Placement
  kind : KQuotKind
  eqFormer : Placement
  eqCtor : Placement
  family : Option Placement
  mkRow : Option Placement

def QuotCapture.map (φ : Placement → Placement) (q : QuotCapture) : QuotCapture :=
  ⟨φ q.row, q.kind, φ q.eqFormer, φ q.eqCtor, q.family.map φ, q.mkRow.map φ⟩

def quotRole {ζ : Sigs} (k : KQuotKind) (h : Head ζ .quot) : RoleCoord (ζ := ζ) :=
  match k with
  | .type => .quotTy h
  | .mk => .quotMk h
  | .lift => .quotLift h
  | .ind => .quotInd h

theorem quotRole_inj {ζ : Sigs} (k : KQuotKind) {h h' : Head ζ .quot}
    (eq : quotRole k h = quotRole k h') : h = h' := by
  cases k <;> cases eq <;> rfl

def eqRole (c : QuotCapture) (W : TWorld) (η : Head W.ζ (.inductive Eq.sig)) : Prop :=
  W.coord c.eqFormer = some (.ind η ⟨0, by decide⟩) ∧
  W.coord c.eqCtor = some (.ctor η ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
  (W.E.get η).block = Eq.block

def QuotGroups (captures : List QuotCapture) (W : TWorld) : Prop :=
  ∀ c ∈ captures, ∃ ηQ ηEq,
    eqRole c W ηEq ∧ (W.E.get ηQ).eqHead = ηEq ∧
    W.coord c.row = some (quotRole c.kind ηQ) ∧
    (match c.kind with
     | .type => c.family = none ∧ c.mkRow = none
     | .mk => (∃ o, c.family = some o ∧ W.coord o = some (.quotTy ηQ)) ∧ c.mkRow = none
     | .lift | .ind =>
       (∃ o, c.family = some o ∧ W.coord o = some (.quotTy ηQ)) ∧
       (∃ o, c.mkRow = some o ∧ W.coord o = some (.quotMk ηQ)))

def QuotUnique (captures : List QuotCapture) : Prop :=
  ∀ c ∈ captures, ∀ d ∈ captures, ∀ o,
    c.kind = d.kind → c.family = some o → d.family = some o → c.row = d.row

def quotKind (captures : List QuotCapture) (W : TWorld) : Prop :=
  ∀ p k ηQ, W.coord p = some (quotRole k ηQ) → ∃ c ∈ captures, c.row = p ∧ c.kind = k

/-- A new member of a unique quotient family has a vacant coordinate in the predecessor. -/
theorem vacant_of_unique {W : TWorld} {prior next : List QuotCapture}
    (kept : prior ⊆ next) (unique : QuotUnique next) (groups : QuotGroups prior W)
    (kinds : quotKind prior W) {q : QuotCapture} (installed : q ∈ next)
    (fresh : ∀ c ∈ prior, c.row ≠ q.row) (member : q.kind ≠ .type)
    {o : Placement} {η : Head W.ζ .quot} (family : q.family = some o)
    (typeCoord : W.coord o = some (.quotTy η)) :
    ∀ p, W.coord p ≠ some (quotRole q.kind η) := by
  intro p h
  obtain ⟨c, hc, hp, hk⟩ := kinds p q.kind η h
  obtain ⟨η', _, _, _, hcCoord, hcGroup⟩ := groups c hc
  have hCoord : W.coord c.row = some (quotRole c.kind η) := by rw [hp, hk, h]
  have hη : η' = η := quotRole_inj c.kind (Option.some.inj (hcCoord.symm.trans hCoord))
  subst η'
  have hcFamily : ∃ o', c.family = some o' ∧ W.coord o' = some (.quotTy η) := by
    cases hKind : c.kind with
    | type => exact (member (hk.symm.trans hKind)).elim
    | mk | lift | ind => exact (by rw [hKind] at hcGroup; exact hcGroup.1)
  obtain ⟨o', hFamily, hType⟩ := hcFamily
  have hOwner : o' = o := W.coordInj _ _ _ hType typeCoord
  subst o'
  exact fresh c hc (unique c (kept hc) q installed o hk hFamily family)

theorem quotRole_mapHead {ζ ζ' : Sigs} (r : HeadRen ζ ζ') (k : KQuotKind) (h : Head ζ .quot) :
    roleCoordMapHead r (quotRole k h) = quotRole k (r.apply h) := by
  cases k <;> rfl

theorem quotGroups_map {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {captures : List QuotCapture} (groups : QuotGroups captures Ws) :
    QuotGroups (captures.map (QuotCapture.map φ)) Wt := by
  intro placed hPlaced
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPlaced
  obtain ⟨ηQ, ηEq, ⟨eqFormer, eqCtor, eqBlock⟩, eqHead, row, members⟩ := groups q hq
  have mappedBlock : (Wt.E.get (m.ρ.apply ηEq)).block = Eq.block := by
    rw [EnvMap.get_block m.env ηEq, eqBlock, eq_block_mapHead]
  have mappedHead : (Wt.E.get (m.ρ.apply ηQ)).eqHead = m.ρ.apply ηEq := by
    rw [EnvMap.get_eqHead m.env ηQ, eqHead]
  refine ⟨m.ρ.apply ηQ, m.ρ.apply ηEq, ⟨m.coord _ _ eqFormer, m.coord _ _ eqCtor, mappedBlock⟩,
    mappedHead, ?_, ?_⟩
  · simpa only [QuotCapture.map, quotRole_mapHead] using m.coord _ _ row
  have mapFamily :
      (∃ o, q.family = some o ∧ Ws.coord o = some (.quotTy ηQ)) →
      (∃ o, (q.family.map φ) = some o ∧ Wt.coord o = some (.quotTy (m.ρ.apply ηQ))) := by
    rintro ⟨o, ho, hc⟩
    exact ⟨φ o, congrArg (Option.map φ) ho, m.coord o _ hc⟩
  have mapCtor :
      (∃ o, q.mkRow = some o ∧ Ws.coord o = some (.quotMk ηQ)) →
      (∃ o, (q.mkRow.map φ) = some o ∧ Wt.coord o = some (.quotMk (m.ρ.apply ηQ))) := by
    rintro ⟨o, ho, hc⟩
    exact ⟨φ o, congrArg (Option.map φ) ho, m.coord o _ hc⟩
  cases hk : q.kind <;> rw [hk] at members <;> simp only [QuotCapture.map, hk]
  · exact ⟨congrArg (Option.map φ) members.1, congrArg (Option.map φ) members.2⟩
  · exact ⟨mapFamily members.1, congrArg (Option.map φ) members.2⟩
  · exact ⟨mapFamily members.1, mapCtor members.2⟩
  · exact ⟨mapFamily members.1, mapCtor members.2⟩

/-- Extending the receiver preserves old groups and places the new source groups. -/
theorem quotGroups_transported {Ws Wt₀ Wt₁ : TWorld} {φ : Placement → Placement}
    (keep : WMor Wt₀ Wt₁ id) (place : WMor Ws Wt₁ φ)
    {old added : List QuotCapture} (oldGroups : QuotGroups old Wt₀)
    (newGroups : QuotGroups added Ws) :
    QuotGroups (old ++ added.map (QuotCapture.map φ)) Wt₁ := by
  have hOld := quotGroups_map keep oldGroups
  have mapId : QuotCapture.map id = id := by
    funext q
    cases q
    simp [QuotCapture.map]
  rw [mapId, List.map_id] at hOld
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hOld q hq
  · exact quotGroups_map place newGroups q hq

theorem quotRole_preimage {ζ ζ' : Sigs} {r : HeadRen ζ ζ'}
    {rc : RoleCoord (ζ := ζ)} {kind : KQuotKind} {η : Head ζ' .quot}
    (mapped : roleCoordMapHead r rc = quotRole kind η) :
    ∃ prior, rc = quotRole kind prior ∧ η = r.apply prior := by
  cases kind <;> cases rc <;> simp_all [roleCoordMapHead, quotRole]

/-- The placed extension accounts for each quotient coordinate by an old
capture or the placed capture of a newly bound quotient row. -/
theorem quotKind_transported {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement}
    {m : WMor Ws₀ Wt₀ φ} {m₁ : WMor Ws₁ Wt₁ φ}
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {extt : Wt₀.E.as ⟶ Wt₁.E.as}
    {added : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    {old source target : List QuotCapture}
    (step : ExtAt m exts added Wt₁ extt m₁) (sourceStep : BindingsExtendT Ws₀ Ws₁ exts added)
    (oldKinds : quotKind old Wt₀) (sourceKinds : quotKind source Ws₁)
    (kept : old ⊆ target)
    (placed : ∀ q ∈ source, q.row ∈ added.map Prod.fst → q.map φ ∈ target) :
    quotKind target Wt₁ := by
  intro p k η atTarget
  rcases step.2.1.2.2.2.2.1 p _ atTarget with ⟨rc, atOld, mapped⟩ | new
  · rw [← roleCoordMapHead_prefix] at mapped
    obtain ⟨η₀, rfl, _⟩ := quotRole_preimage mapped.symm
    obtain ⟨q, hq, row, kind⟩ := oldKinds p k η₀ atOld
    exact ⟨q, kept hq, row, kind⟩
  · obtain ⟨⟨p₀, rc⟩, inAdded, eq⟩ := List.mem_map.mp new
    obtain ⟨η₀, rfl, _⟩ := quotRole_preimage (congrArg Prod.snd eq)
    have atSource := (bindingsExtend_mem_iff sourceStep).mp inAdded |>.2
    obtain ⟨q, hq, row, kind⟩ := sourceKinds p₀ k η₀ atSource
    refine ⟨q.map φ, placed q hq ?_, ?_, kind⟩
    · rw [row]
      exact List.mem_map_of_mem inAdded
    · exact (congrArg φ row).trans (congrArg Prod.fst eq)

theorem quotRole_entryIndex {ζ : Sigs} (k : KQuotKind) (h : Head ζ .quot) :
    (quotRole k h).entryIndex = h.position := by
  cases k <;> rfl

theorem quotRole_public (W : TWorld) (k : KQuotKind) (η : Head W.ζ .quot) :
    (quotRole k η).entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs).position := by
  rw [quotRole_entryIndex]
  intro equal
  cases (headPositionInj equal).1

/-- A quotient-member step extends the placed family by just the new member role. -/
theorem ext_quot_member {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    (o : Placement) (k : KQuotKind) (η : Head Ws.ζ .quot)
    (freshS : ∀ p, Ws.coord p ≠ some (quotRole k η))
    (freshT : ∀ p, Wt.coord p ≠ some (quotRole k (m.ρ.apply η)))
    (vacantT : Wt.coord (φ o) = none) (wf : EnvWF Wt.E) :
    ∃ Wt₁, Ext m (Ws₁ := Ws.bindRole o (quotRole k η) freshS (quotRole_public Ws k η))
      .refl ([(o, quotRole k η)]) Wt₁ ∧ EnvWF Wt₁.E := by
  have mapped : ∀ p, Wt.coord p ≠ some (roleCoordMapHead m.ρ (quotRole k η)) := by
    simpa only [quotRole_mapHead] using freshT
  have publicMapped : (roleCoordMapHead m.ρ (quotRole k η)).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs).position := by
    simpa only [quotRole_mapHead] using quotRole_public Wt k (m.ρ.apply η)
  let Wt₁ := Wt.bindRole (φ o) (roleCoordMapHead m.ρ (quotRole k η)) mapped publicMapped
  exact ⟨Wt₁, ⟨.refl, _, ext_bindRole m o (quotRole k η) freshS mapped
    (quotRole_public Ws k η) publicMapped vacantT⟩, wf⟩

end Leap.ModuleTheory
