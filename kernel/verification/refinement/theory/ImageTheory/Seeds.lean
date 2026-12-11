module

public import ModuleTheory.Catalogue
public import SessionTheory.Interface

/-!
# Seeds

Image theory §1. `W.reseed` is `W` with its seed moved to its endpoint: seed signature and
environment are the world's own, the arrow from the private seed is the composite `pre`, and the
arrow above the seed is the identity. B0: the composite `pre` is unchanged, so every statement
that reads the seed only through `pre` holds of `W` exactly when it holds of `W.reseed`.
-/

@[expose] public section

namespace Leap.ImageTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory
  Leap.ModuleTheory

/-- `W` with its seed moved to its endpoint. -/
def _root_.Leap.SessionTheory.TWorld.reseed (W : TWorld) : TWorld where
  ζseed := W.ζ
  ζ := W.ζ
  seedEnv := W.E
  E := W.E
  seedFromPUnit := W.pre
  aboveSeed := .refl
  coord := W.coord
  indDecor := W.indDecor
  coordInj := W.coordInj
  seedPriv := W.seedPriv

/-- B0: the composite arrow from the private seed is unchanged. -/
theorem reseed_pre (W : TWorld) : W.reseed.pre = W.pre := rfl

theorem reseed_pub {H : Type} (index : H → Nat) (W : TWorld) (h : Cut H) (c : Cells H) :
    W.reseed.pub index h c = W.pub index h c := rfl

theorem reseed_chk {H : Type} (index : H → Nat) (W : TWorld) (h : Cut H) (c : Cells H) :
    W.reseed.chk index h c = W.chk index h c := rfl

theorem rolesBound_reseed (W : TWorld) (sig : Sig) (η : Head W.ζ sig) :
    RolesBound W.reseed sig η ↔ RolesBound W sig η := by
  cases sig <;> exact Iff.rfl

/-- B0 for the session catalogue and coupling. -/
theorem catOK_reseed {H : Type} (index : H → Nat) (h : Cut H) (W : TWorld) :
    CatOK index h W ↔ CatOK index h W.reseed :=
  ⟨fun ⟨d, r⟩ => ⟨d, fun s η => (rolesBound_reseed W s η).mpr (r s η)⟩,
    fun ⟨d, r⟩ => ⟨d, fun s η => (rolesBound_reseed W s η).mp (r s η)⟩⟩

theorem reserved_reseed {H : Type} (W : TWorld) (B : BindingTable H W.E W.pre) :
    Reserved W.reseed B ↔ Reserved W B :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem cutSem_reseed {H : Type} (index : H → Nat) (h : Cut H) (W : TWorld) :
    CutSem index h W ↔ CutSem index h W.reseed :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, fun c => (reserved_reseed W _).mpr (f c), g⟩,
    fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, fun c => (reserved_reseed W _).mp (f c), g⟩⟩

/-- B0 for the module catalogue. -/
theorem catOKM_reseed (h : ModuleCut Nat) (W : TWorld) : CatOKM h W ↔ CatOKM h W.reseed :=
  ⟨fun ⟨d, r⟩ => ⟨d, fun s η => (rolesBound_reseed W s η).mpr (r s η)⟩,
    fun ⟨d, r⟩ => ⟨d, fun s η => (rolesBound_reseed W s η).mp (r s η)⟩⟩

/-- B0 for morphisms: the same renaming is a morphism out of or into the reseeded world. -/
def WMor.reseedSource {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ) :
    WMor Ws.reseed Wt φ :=
  ⟨m.ρ, m.env, m.inj, m.seed, m.coord, m.decor⟩

def WMor.reseedTarget {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ) :
    WMor Ws Wt.reseed φ :=
  ⟨m.ρ, m.env, m.inj, m.seed, m.coord, m.decor⟩

end Leap.ImageTheory
