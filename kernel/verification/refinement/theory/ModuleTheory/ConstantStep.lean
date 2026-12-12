module

public import ModuleTheory.Catalogue
public import ModuleTheory.References

/-! # Constant admission and retained constant steps at captures -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

variable {H : Type}

/-- A closed declaration operand reads using the table and cells at its site. -/
def ClosedReadAt (index : H → Nat) (W : TWorld) (c : Capture H) (ps : List H) (nd : ps.Nodup)
    (root : H) (e T : Expr W.ζ ps.length 0) : Prop :=
  TypedRead index W.E .all (TWorld.pubAt W c) c.cells.node c.cells.level ps nd .nil (fun _ => none) root e T

private theorem arityTele_nil {ζ : Sigs} {u v : Nat} (hlen : u = v) :
    arityTele hlen (LocalTele.nil : LocalTele ζ u 0 0) = .nil := by
  cases hlen
  rfl

/-- A relocated closed operand has the same typing under the head map. -/
theorem ClosedReadAt.placed {Ws Wt : TWorld} {φ : Placement → Placement}
    (m : WMor Ws Wt φ) (wf : EnvWF Wt.E) {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (tree : TreePlaced source.cells target.cells ρ root)
    (refs : TreeRefsPlaced φ ρ source target root)
    {ps : List Nat} {nd : ps.Nodup} (nd' : (ps.map ρ.name).Nodup)
    {e T : Expr Ws.ζ ps.length 0} (read : ClosedReadAt id Ws source ps nd root e T) :
    let len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    ClosedReadAt id Wt target (ps.map ρ.name) nd' (ρ.node root)
      (arityExpr len (e.mapHead m.ρ)) (arityExpr len (T.mapHead m.ρ)) := by
  have mapped := typedRead_placed m.env wf tree (refs.pub m) nd'
    (Ξ := .nil) (free := fun _ => none) .nil read
  dsimp only at mapped ⊢
  let len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
  change TypedRead id Wt.E .all (TWorld.pubAt Wt target) target.cells.node target.cells.level
    (ps.map ρ.name) nd' (arityTele len .nil) (fun _ => none) (ρ.node root)
    (arityExpr len (e.mapHead m.ρ)) (arityExpr len (T.mapHead m.ρ)) at mapped
  rw [arityTele_nil] at mapped
  exact mapped

/-- Type and body evidence for the actual submitted operand sites. -/
noncomputable def ConstEvidenceAt (C : CaptureData Nat) (h : ModuleCut Nat)
    (o : Placement) (sigSite valueSite : ReadSite Nat) (sig : SignatureView Nat)
    (value : Option Nat) (isTheorem : Bool) : Prop :=
  let sigCapture := capAt id C h o sigSite
  let valueCapture := capAt id C h o valueSite
  Demanded id C h o sigSite ∧ (value.isSome → Demanded id C h o valueSite) ∧
  ∀ (W : TWorld), EnvWF W.E → CatOKM h W → CutSemM id C h W →
    ∃ (nd : sig.params.Nodup) (A : Expr W.ζ sig.params.length 0) (u : Level sig.params.length),
      ClosedReadAt id W sigCapture sig.params nd sig.ty A (.sort u) ∧
      ProjTeleOK id W.E (TWorld.chkAt W sigCapture) sigCapture.cells.node sig.ty A ∧
      (isTheorem = true → u = .zero) ∧
      ∀ v, value = some v → ∃ t : Expr W.ζ sig.params.length 0,
        ClosedReadAt id W valueCapture sig.params nd v t A ∧
        ProjTeleOK id W.E (TWorld.chkAt W valueCapture) valueCapture.cells.node v t

/-- Constant steps bind the new head at the item's placement. An opaque row
can be replayed from its signature when the retained format erases its value. -/
noncomputable def StepConstAt (C : CaptureData Nat) (h : ModuleCut Nat)
    (o : Placement) (sigSite valueSite : ReadSite Nat) (sig : SignatureView Nat)
    (value : Option Nat) (isTheorem : Bool) (kind : ConstKind) (W₀ W₁ : TWorld) : Prop :=
  let sigCapture := capAt id C h o sigSite
  let valueCapture := capAt id C h o valueSite
  ∃ (nd : sig.params.Nodup) (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (entry : Entry W₀.ζ (.const kind sig.params.length)),
    ClosedReadAt id W₀ sigCapture sig.params nd sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A : .sort u) ∧ (isTheorem = true → u = .zero) ∧
    (match kind with
     | .axiom => value = none ∧ HEq entry (Entry.axiom A)
     | .def => ∃ v t, value = some v ∧ ClosedReadAt id W₀ valueCapture sig.params nd v t A ∧
         (W₀.E[.nil] ⊢ t : A) ∧ HEq entry (Entry.def A t)
     | .opaque => HEq entry (Entry.opaque A) ∧ ∀ v, value = some v →
         ∃ t, ClosedReadAt id W₀ valueCapture sig.params nd v t A ∧ (W₀.E[.nil] ⊢ t : A)) ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc (.const kind sig.params.length), HEq W₁.E (W₀.E.snoc entry) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as,
        BindingsExtendT W₀ W₁ ext ([(o, .const kind sig.params.length (hζ ▸ Head.here))])

/-- An accepted opaque step retains its head, signature and binding when its
value is erased. -/
theorem StepConstAt.erase_opaque {C : CaptureData Nat} {h : ModuleCut Nat} {o : Placement}
    {sigSite valueSite : ReadSite Nat} {sig : SignatureView Nat} {value : Option Nat}
    {isTheorem : Bool} {W₀ W₁ : TWorld}
    (step : StepConstAt C h o sigSite valueSite sig value isTheorem .opaque W₀ W₁) :
    StepConstAt C h o sigSite valueSite sig none isTheorem .opaque W₀ W₁ := by
  obtain ⟨nd, A, u, entry, read, typing, theoremSort, ⟨entryEq, _⟩, extended⟩ := step
  refine ⟨nd, A, u, entry, read, typing, theoremSort, ⟨entryEq, ?_⟩, extended⟩
  intro v absent
  cases absent

/-- Retyping a recorded body uses the universal clause of the transported
signature reading at the same submitted type slot. -/
theorem const_retyped {index : H → Nat} {W : TWorld} {sigCapture valueCapture : Capture H}
    {ps : List H} {nd : ps.Nodup} {sig val : H} {A A' t : Expr W.ζ ps.length 0}
    {u u' : Level ps.length}
    (source : ClosedReadAt index W sigCapture ps nd sig A (.sort u))
    (target : ClosedReadAt index W sigCapture ps nd sig A' (.sort u'))
    (body : ClosedReadAt index W valueCapture ps nd val t A) :
    ClosedReadAt index W valueCapture ps nd val t A' ∧ (W.E[.nil] ⊢ t : A') := by
  have signatureEq := target.2.2 _ source.1
  have nilSubst : (LocalTele.nil : LocalTele W.ζ ps.length 0 0).letSubst = Subst.id :=
    funext fun v => v.elim0
  have eq : W.E[.nil] ⊢ A' ≡ A : .sort u' := by
    simpa [LocalTele.toCtx, nilSubst] using signatureEq
  have tyEq : W.E[.nil] ⊢ A ≡ A' typ := .single ⟨u', eq.symm⟩
  have retyped : ClosedReadAt index W valueCapture ps nd val t A' :=
    ⟨body.1, tyEq.conv body.2.1, fun _ read => tyEq.conv (body.2.2 _ read)⟩
  exact ⟨retyped, typedRead_typing_nil index retyped⟩

end Leap.ModuleTheory
