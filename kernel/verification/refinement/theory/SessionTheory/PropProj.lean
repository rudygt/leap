module

public import SessionTheory.Extend

/-!
# The projection-motive invariant across steps

Theory paper T12: the decorated motive invariant holds at the seed (no decorated head), moves
across a step that adds an undecorated head (`TWorld.snoc`), and is unchanged by a step that
keeps the environment and decorations.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

/-- `EnvMap` for the inclusion `E ↪ E.snoc e`. -/
theorem envMap_step {ζ : Sigs} {sig : Sig} (E : Env ζ) (e : Entry ζ sig) :
    EnvMap E (E.snoc e) (Sigs.Prefix.step (sig := sig) .refl).toHeadRen := by
  intro sig' η
  change (E.get η).map (.step .refl) = entryMapHead (Sigs.Prefix.step (sig := sig) .refl).toHeadRen (E.get η)
  exact entry_map_eq_mapHead (.step .refl) (E.get η)

/-- A decoration mapped along a prefix and then a head renaming is the decoration mapped along
the composite renaming. -/
theorem decor_map_mapHead {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₀.as ⟶ E₁.as) (r : HeadRen ζ₁ ζ₂) {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    (d : IndBlockDecor E₀ η) :
    (d.map pre).mapHead (E₂ := E₂) r = d.mapHead (E₂ := E₂) (r.comp pre.sigs.toHeadRen) := by
  simp only [IndBlockDecor.mapHead, IndBlockDecor.map, Ctx.map_eq_mapHead, Ctx.mapHead_comp]
  rfl

/-- At the seed: a world without decorated heads satisfies the invariant. -/
theorem propProj_none {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    (indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η))
    (hnone : ∀ {ι} (η : Head ζ (.inductive ι)), indDecor η = none) :
    PropProjMotiveOKStable E pre indDecor := by
  intro ι η dec hd
  have h2 : indDecor η = some dec := hd
  rw [hnone η] at h2
  cases h2

/-- T12 at a step adding one undecorated head. -/
theorem propProj_snoc (W₀ : TWorld) {sig : Sig} (entry : Entry W₀.ζ sig) (occ : Placement)
    (rc : RoleCoord (ζ := W₀.ζ.snoc sig)) (hidx : rc.entryIndex = W₀.ζ.length)
    (h₀ : PropProjMotiveOKStable W₀.E W₀.pre W₀.indDecor) :
    let W₁ := W₀.snoc entry occ rc hidx
    PropProjMotiveOKStable W₁.E W₁.pre W₁.indDecor := by
  intro W₁ ι η dec hdec
  cases η with
  | here => simp [W₁, TWorld.snoc] at hdec
  | there η₀ =>
    change (W₀.snoc entry occ rc hidx).indDecor (.there η₀) = some dec at hdec
    rw [TWorld.snoc_indDecor_there] at hdec
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hdec
    intro ζ₂ E₂ hE₂ pre₂ r hM hseed
    have hM' : EnvMap W₀.E E₂ (r.comp (Sigs.Prefix.step (sig := sig) .refl).toHeadRen) :=
      hM.comp (envMap_step W₀.E entry)
    have hseed' : (r.comp (Sigs.Prefix.step (sig := sig) .refl).toHeadRen).apply
        (Head.here.map W₀.pre.sigs) = Head.here.map pre₂.sigs := by
      refine Eq.trans ?_ hseed
      exact congrArg r.apply ((head_map_trans _ _ _).trans
        (congrArg (fun p => Head.map p Head.here) (sigsPrefix_eq _ _)))
    have := h₀ η₀ d₀ hd₀ hE₂ pre₂ _ hM' hseed'
    convert this using 2
    all_goals first
      | rfl
      | exact heq_of_eq (decor_map_mapHead (Env.Prefix.step (E₁ := W₀.E) (entry := entry) .refl) r d₀)

end Leap.SessionTheory
