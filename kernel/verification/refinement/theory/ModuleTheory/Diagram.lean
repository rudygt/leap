module

public import ModuleTheory.Catalogue
public import ModuleTheory.Coupling

/-! # Predecessor-closed diagrams of module worlds -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

structure TDiagramM where
  inDom : ModuleCut Nat → Prop
  closed : ∀ {h x}, inDom (h.push x) → inDom h
  world : (h : ModuleCut Nat) → inDom h → TWorld

def TDiagramM.Le (D D' : TDiagramM) : Prop :=
  ∀ h (hh : D.inDom h), ∃ hh' : D'.inDom h, D'.world h hh' = D.world h hh

theorem TDiagramM.Le.refl (D : TDiagramM) : D.Le D := fun _ hh => ⟨hh, rfl⟩

theorem TDiagramM.Le.trans {D₁ D₂ D₃ : TDiagramM} (h₁ : D₁.Le D₂) (h₂ : D₂.Le D₃) :
    D₁.Le D₃ := by
  intro h hh
  obtain ⟨hh₂, hw₂⟩ := h₁ h hh
  obtain ⟨hh₃, hw₃⟩ := h₂ h hh₂
  exact ⟨hh₃, hw₃.trans hw₂⟩

def TDiagramM.Closes (D : TDiagramM) (h : ModuleCut Nat) : Prop :=
  ∀ {p x}, h = p.push x → D.inDom p

open Classical in
noncomputable def TDiagramM.extend (D : TDiagramM) (h : ModuleCut Nat)
    (W : TWorld) (close : D.Closes h) : TDiagramM where
  inDom h' := D.inDom h' ∨ h' = h
  closed := by
    intro p x inside
    rcases inside with hd | hs
    · exact .inl (D.closed hd)
    · exact .inl (close hs.symm)
  world h' _ := if hd : D.inDom h' then D.world h' hd else W

theorem TDiagramM.closes_push {D : TDiagramM} {h : ModuleCut Nat} {x : ModuleItem Nat}
    (hh : D.inDom h) : D.Closes (h.push x) := by
  intro p y eq
  cases eq
  exact hh

theorem TDiagramM.extend_le (D : TDiagramM) (h : ModuleCut Nat) (W : TWorld) (close : D.Closes h) :
    D.Le (D.extend h W close) :=
  fun _ hh => ⟨.inl hh, by simp [TDiagramM.extend, hh]⟩

theorem TDiagramM.extend_self (D : TDiagramM) (h : ModuleCut Nat) (W : TWorld) (close : D.Closes h) :
    (D.extend h W close).inDom h := .inr rfl

theorem TDiagramM.extend_world {D : TDiagramM} {h : ModuleCut Nat} (W : TWorld)
    (close : D.Closes h) (fresh : ¬ D.inDom h) :
    (D.extend h W close).world h (D.extend_self h W close) = W := by
  simp [TDiagramM.extend, fresh]

/-- At each pushed item its extension comes from the step at its origin's home. -/
def HomeAt (D : TDiagramM) (O : Origins Nat) (u : ModuleCut Nat) (x : ModuleItem Nat)
    (hu : D.inDom (u.push x)) : Prop :=
  let κ := O.orgRec x
  ∃ (h₀ : D.inDom (O.home₀ κ)) (h₁ : D.inDom (O.home₁ κ)) (φ : Placement → Placement)
    (m : WMor (D.world _ h₀) (D.world u (D.closed hu)) φ)
    (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
    (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))),
    OriginEmbedding id O (O.home₁ κ) (u.push x) φ ∧
    BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds ∧
    Ext m exts addeds (D.world _ hu)

/-- Decorations on old heads reflect across a step between catalogued cuts. -/
theorem decorations_reflect {s t : ModuleCut Nat} {Ws Wt : TWorld}
    {ext : Ws.E.as ⟶ Wt.E.as} {added : List (Placement × RoleCoord (ζ := Wt.ζ))}
    (source : CatOKM s Ws) (target : CatOKM t Wt) (bindings : BindingsExtendT Ws Wt ext added)
    {ι : IndSig} (η : Head Ws.ζ (.inductive ι)) (d : IndBlockDecor Wt.E (η.map ext.sigs))
    (h : Wt.indDecor (η.map ext.sigs) = some d) :
    ∃ prior, Ws.indDecor η = some prior ∧ d = prior.map ext := by
  let seedS := (Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs
  let seedT := (Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs
  by_cases atSeed : η.position = seedS.position
  · have atSeedT : (η.map ext.sigs).position = seedT.position := by
      rw [head_position_map, atSeed]
      dsimp [seedS, seedT]
      rw [show Wt.pre.sigs = Sigs.Prefix.trans Ws.pre.sigs ext.sigs from sigsPrefix_eq _ _,
        ← head_map_trans]
      simp only [head_position_map]
    have privateSeed := target.roles (.inductive ι) (η.map ext.sigs)
    rw [RolesBound, ite_eq_left atSeedT, h] at privateSeed
    cases privateSeed
  · have roles := source.roles (.inductive ι) η
    rw [RolesBound, ite_eq_right atSeed] at roles
    obtain ⟨prior, hPrior⟩ := roles.1
    have mapped := bindings.2.2.2.2.2.2 η prior hPrior
    rw [h] at mapped
    exact ⟨prior, hPrior, Option.some.inj mapped⟩

/-- At fixed source and target cuts, the origin map determines the action on heads. -/
theorem origin_morphism_unique {O : Origins Nat} {s t : ModuleCut Nat} {Ws Wt : TWorld}
    {φ ψ : Placement → Placement} (m : WMor Ws Wt φ) (n : WMor Ws Wt ψ)
    (hφ : OriginEmbedding id O s t φ) (hψ : OriginEmbedding id O s t ψ)
    (source : CatOKM s Ws) (target : OrgInj id O t)
    (formers : ∀ {ι} (_η : Head Ws.ζ (.inductive ι)), 0 < ι.nsorts) :
    m.ρ = n.ρ := by
  apply wmor_unique_on m n _ source.roles (fun η _ => formers η)
  intro o rc hc
  apply OriginEmbedding.unique id target hφ hψ o
  obtain ⟨r, hr, ho⟩ := List.mem_map.mp ((source.dom o).mp ⟨rc, hc⟩)
  exact List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, ho⟩

end Leap.ModuleTheory
