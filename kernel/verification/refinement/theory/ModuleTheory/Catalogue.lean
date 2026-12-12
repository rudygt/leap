module

public import ModuleTheory.Cuts
public import ModuleTheory.Morphism

/-! # The module catalogue under a placed extension -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

structure CatOKM (h : ModuleCut Nat) (W : TWorld) : Prop where
  dom : ∀ o, (∃ rc, W.coord o = some rc) ↔ o ∈ h.safeOccs id
  roles : ∀ sig (η : Head W.ζ sig), RolesBound W sig η

private theorem seed_position_iff {Ws Wt : TWorld} {φ : Placement → Placement}
    (m : WMor Ws Wt φ) {ι : IndSig} (η : Head Ws.ζ (.inductive ι)) :
    (m.ρ.apply η).position = ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs).position ↔
      η.position = ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs).position := by
  let seedS := (Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs
  let seedT := (Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs
  constructor
  · intro same
    obtain ⟨hSig, hHead⟩ := headPositionInj same
    cases Sig.inductive.inj hSig
    have eq : m.ρ.apply η = seedT := eq_of_heq hHead
    exact congrArg Head.position (m.inj (eq.trans m.seed.symm))
  · intro same
    obtain ⟨hSig, hHead⟩ := headPositionInj same
    cases Sig.inductive.inj hSig
    have eq : η = seedS := eq_of_heq hHead
    rw [eq]
    exact congrArg Head.position m.seed

theorem rolesBound_map {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {sig : Sig} {η : Head Ws.ζ sig} (roles : RolesBound Ws sig η) :
    RolesBound Wt sig (m.ρ.apply η) := by
  cases sig with
  | const k nl =>
    obtain ⟨o, h⟩ := roles
    exact ⟨φ o, m.coord o _ h⟩
  | quot =>
    obtain ⟨o, h⟩ := roles
    exact ⟨φ o, m.coord o _ h⟩
  | «inductive» ι =>
    simp only [RolesBound] at roles ⊢
    let hSeedIff := seed_position_iff m η
    by_cases hSeed :
        η.position = ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs).position
    · rw [ite_eq_left hSeed] at roles
      rw [ite_eq_left (hSeedIff.mpr hSeed), m.decor η, roles]
      rfl
    · rw [ite_eq_right hSeed] at roles
      rw [ite_eq_right (fun h => hSeed (hSeedIff.mp h))]
      obtain ⟨⟨d, hDecor⟩, formers, ctors, recrs⟩ := roles
      refine ⟨⟨indBlockDecorMapHead m.ρ d, by rw [m.decor η, hDecor]; rfl⟩, ?_, ?_, ?_⟩
      · intro s
        obtain ⟨o, h⟩ := formers s
        exact ⟨φ o, m.coord o _ h⟩
      · intro s c
        obtain ⟨o, h⟩ := ctors s c
        exact ⟨φ o, m.coord o _ h⟩
      · intro s
        obtain ⟨o, h⟩ := recrs s
        exact ⟨φ o, m.coord o _ h⟩

@[simp] theorem ModuleCut.safeOccs_push (h : ModuleCut Nat) (x : ModuleItem Nat) :
    (h.push x).safeOccs id = h.safeOccs id ++ ((x.rows id).filter (·.safeRecord)).map (·.occ) := by
  simp [ModuleCut.safeOccs, ModuleCut.rows]

/-- Every safe row of the placed item gains its role, and every new role comes from that item. -/
theorem catalogue_transported {s₁ t₀ : ModuleCut Nat} {y : ModuleItem Nat}
    {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement}
    {m : WMor Ws₀ Wt₀ φ} {m₁ : WMor Ws₁ Wt₁ φ}
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {extt : Wt₀.E.as ⟶ Wt₁.E.as}
    {added : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (placed : ExtAt m exts added Wt₁ extt m₁)
    (source : CatOKM s₁ Ws₁) (target : CatOKM t₀ Wt₀)
    (coverage : ∀ o, (∃ p ∈ added, φ p.1 = o) ↔
      o ∈ ((y.rows id).filter (·.safeRecord)).map (·.occ)) :
    CatOKM (t₀.push y) Wt₁ := by
  have binds := placed.2.1
  let keep :=  WMor.ofPrefix binds placed.2.2.2
  constructor
  · intro o
    rw [ModuleCut.safeOccs_push, List.mem_append, ← coverage o, ← target.dom o]
    constructor
    · rintro ⟨rc, lookup⟩
      rcases binds.2.2.2.2.1 o rc lookup with ⟨prior, hPrior, _⟩ | new
      · exact .inl ⟨prior, hPrior⟩
      · obtain ⟨⟨o', role⟩, inAdded, eq⟩ := List.mem_map.mp new
        exact .inr ⟨(o', role), inAdded, congrArg Prod.fst eq⟩
    · rintro (⟨rc, old⟩ | ⟨⟨o', rc⟩, new, rfl⟩)
      · exact ⟨_, keep.coord _ _ old⟩
      · have member : (φ o', roleCoordMapHead m₁.ρ rc) ∈
            added.map (fun (o, role) => (φ o, roleCoordMapHead m₁.ρ role)) :=
          List.mem_map_of_mem new
        exact ⟨_, (bindingsExtend_mem_iff binds).mp member |>.2⟩
  · intro sig η
    rcases placed.2.2.1 η with ⟨prior, rfl⟩ | ⟨origin, rfl, _⟩
    · exact rolesBound_map keep (target.roles sig prior)
    · exact rolesBound_map m₁ (source.roles sig origin)

end Leap.ModuleTheory
