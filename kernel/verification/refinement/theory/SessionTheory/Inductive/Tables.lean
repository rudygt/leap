module

public import SessionTheory.Inductive.BlockSyntax
public import SessionTheory.Extend
public import SessionTheory.Inductive.FamAx

@[expose] public section

/-!
# The reading tables of a block check

The family-axiom worlds of the evidence extend a predecessor world by axioms of the block's universe
arity, each bound at its named placement; a named table resolves the given named placements by the
structural names of the cells.
-/

namespace Leap.SessionTheory

open Metalean Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The binding table over a world that resolves the given named placements. -/
noncomputable def namedTable (V : TWorld) (rs : List NamedPlacement) (C : Cells H) : BindingTable H V.E V.pre where
  resolve := resolveAt rs (decodeName index C)
  support := supportAt rs fixedSpellings
  coord := V.coord
  indDecor := V.indDecor
  coordInj := V.coordInj
  seedPriv := V.seedPriv

/-- The world extended by the first `i` family axioms with types `A`, each bound at its placement, with
its signature list. -/
noncomputable def axWorld (W : TWorld) {ℓ k : Nat} (A : Fin k → Expr W.ζ ℓ 0) (r : Fin k → NamedPlacement) :
    (i : Nat) → i ≤ k → Σ' V : TWorld, V.ζ = famAxSigs W.ζ ℓ i
  | 0, _ => ⟨W, rfl⟩
  | i + 1, hi =>
    let V := axWorld W A r i (Nat.le_of_succ_le hi)
    let e : Entry V.1.ζ (.const .axiom ℓ) :=
      cast (by rw [V.2]) (Entry.axiom ((A ⟨i, hi⟩).map (famAxPrefix W.ζ ℓ i)))
    ⟨V.1.snoc e (r ⟨i, hi⟩).occurrence
        (.const .axiom ℓ .here) rfl,
      by simp only [TWorld.snoc, V.2, famAxSigs]⟩

/-- The table of the family-axiom world over all `k` axioms, resolving the predecessor's named rows
followed by the axioms' named placements. -/
noncomputable def axiomTable (W : TWorld) (h : Cut H) (C : Cells H) {ℓ k : Nat} (A : Fin k → Expr W.ζ ℓ 0)
    (r : Fin k → NamedPlacement) : BindingTable H (axWorld W A r k (Nat.le_refl k)).1.E
      (axWorld W A r k (Nat.le_refl k)).1.pre :=
  namedTable index (axWorld W A r k (Nat.le_refl k)).1 (h.named index ++ List.ofFn r) C


/-- Extending heterogeneously equal environments by heterogeneously equal entries over equal
signature lists. -/
theorem env_snoc_heq {ζ₁ ζ₂ : Sigs} {sig : Sig} (hζ : ζ₁ = ζ₂) {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {e₁ : Entry ζ₁ sig} {e₂ : Entry ζ₂ sig} (hE : HEq E₁ E₂) (he : HEq e₁ e₂) :
    HEq (E₁.snoc e₁) (E₂.snoc e₂) := by
  subst hζ; cases hE; cases he; rfl

/-- The environment of the family-axiom world is the family-axiom extension of the predecessor's. -/
theorem axWorld_E (W : TWorld) {ℓ k : Nat} (A : Fin k → Expr W.ζ ℓ 0) (r : Fin k → NamedPlacement) :
    ∀ (i : Nat) (hi : i ≤ k), HEq (axWorld W A r i hi).1.E (axEnvAux W.E A i hi)
  | 0, _ => HEq.rfl
  | i + 1, hi => by
    have ih := axWorld_E W A r i (Nat.le_of_succ_le hi)
    simp only [axWorld, axEnvAux, TWorld.snoc]
    exact env_snoc_heq (axWorld W A r i (Nat.le_of_succ_le hi)).2 ih (cast_heq _ _)

end Leap.SessionTheory
