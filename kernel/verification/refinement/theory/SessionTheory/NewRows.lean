module

public import SessionTheory.Rows

/-!
# Readings of the new row of an arm

Theory paper §3, `rowReads_new_axiom`, `_new_opaque`, `_new_def`, `_new_quot`: the reading of
the one row a constant or quotient record installs, from the reading and typing of its type
(and body) in the extended world.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

section Const

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {d : RowView H} {hnd : d.params.Nodup}
  {nodes₁ : Nat → Option (NodeView H)} {srcLevels₁ : Nat → Option (LevelView H)}
  {ps₁ : List H} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool} {occ : Placement} {u : Level d.params.length}

theorem rowReads_new_axiom {ty₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.axiom ty₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.axiom ty₀)).as}
    {B₁ : BindingTable H (E₀.snoc (.axiom ty₀)) pre₁}
    {field : RowReadSite H → RowFieldWorld (LogicalWorld.mk (ζ₀.snoc (.const .axiom d.params.length))
      (E₀.snoc (.axiom ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)}
    (hKind : d.kind = .axiomRow)
    (hco : B₁.coord occ = some (.const .axiom d.params.length .here))
    (htyD : ExprDenotes index (E₀.snoc (.axiom ty₀)) .all (field .signature).table (field .signature).nodes
      (field .signature).levels d.params hnd .nil (fun _ => none) d.ty (ty₀.map (.step .refl)))
    (htyP : ProjTeleOK index (E₀.snoc (.axiom ty₀)) (field .signature).table (field .signature).nodes d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.axiom ty₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u) :
    RowReadsWith index (LogicalWorld.mk (ζ₀.snoc (.const .axiom d.params.length))
      (E₀.snoc (.axiom ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) field d occ := by
  refine ⟨.const .axiom d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.axiom ty₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

theorem rowReads_new_opaque {ty₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.opaque ty₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.opaque ty₀)).as}
    {B₁ : BindingTable H (E₀.snoc (.opaque ty₀)) pre₁}
    {field : RowReadSite H → RowFieldWorld (LogicalWorld.mk (ζ₀.snoc (.const .opaque d.params.length))
      (E₀.snoc (.opaque ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)}
    (hKind : d.kind = .opaqueRow)
    (hco : B₁.coord occ = some (.const .opaque d.params.length .here))
    (htyD : ExprDenotes index (E₀.snoc (.opaque ty₀)) .all (field .signature).table (field .signature).nodes
      (field .signature).levels d.params hnd .nil (fun _ => none) d.ty (ty₀.map (.step .refl)))
    (htyP : ProjTeleOK index (E₀.snoc (.opaque ty₀)) (field .signature).table (field .signature).nodes d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.opaque ty₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u) :
    RowReadsWith index (LogicalWorld.mk (ζ₀.snoc (.const .opaque d.params.length))
      (E₀.snoc (.opaque ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) field d occ := by
  refine ⟨.const .opaque d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.opaque ty₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

theorem rowReads_new_def {val : H} {hints : Metalean.Export.Hints}
    {ty₀ v₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.def ty₀ v₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.def ty₀ v₀)).as}
    {B₁ : BindingTable H (E₀.snoc (.def ty₀ v₀)) pre₁}
    {field : RowReadSite H → RowFieldWorld (LogicalWorld.mk (ζ₀.snoc (.const .def d.params.length))
      (E₀.snoc (.def ty₀ v₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)}
    (hKind : d.kind = .definition val hints)
    (hco : B₁.coord occ = some (.const .def d.params.length .here))
    (htyD : ExprDenotes index (E₀.snoc (.def ty₀ v₀)) .all (field .signature).table (field .signature).nodes
      (field .signature).levels d.params hnd .nil (fun _ => none) d.ty (ty₀.map (.step .refl)))
    (htyP : ProjTeleOK index (E₀.snoc (.def ty₀ v₀)) (field .signature).table (field .signature).nodes d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.def ty₀ v₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u)
    (hvD : ExprDenotes index (E₀.snoc (.def ty₀ v₀)) .all (field .value).table (field .value).nodes
      (field .value).levels d.params hnd .nil (fun _ => none) val (v₀.map (.step .refl)))
    (hvP : ProjTeleOK index (E₀.snoc (.def ty₀ v₀)) (field .value).table (field .value).nodes val (v₀.map (.step .refl)))
    (hvTy : (E₀.snoc (.def ty₀ v₀))[.nil] ⊢ v₀.map (.step .refl) : ty₀.map (.step .refl)) :
    RowReadsWith index (LogicalWorld.mk (ζ₀.snoc (.const .def d.params.length))
      (E₀.snoc (.def ty₀ v₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) field d occ := by
  refine ⟨.const .def d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.def ty₀ v₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro val' hints' hk _ _
    rw [hKind] at hk; cases hk
    refine ⟨v₀.map (.step .refl), hvD, hvP, hvTy, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    intro hdt
    simp only [denoteCoord, listToFinFun, hlen, ↓reduceDIte, Option.map_some,
      Option.some.injEq] at hdt
    subst hdt
    have hinstTy := Defeq.instLevel lsFun htyTy
    have hinstV := Defeq.instLevel lsFun hvTy
    simpa [Entry.constType, Entry.defValue, Entry.map, Env.get, Expr.wkClosed] using
      (Defeq.delta (E := E₀.snoc (.def ty₀ v₀)) (Γ := .nil) (η := .here)
        (ls := lsFun) (u := u{lsFun})
        (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinstTy)
        (by simpa [Entry.constType, Entry.defValue, Entry.map, Env.get, Expr.wkClosed] using hinstV))
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

end Const

theorem rowReads_new_quot {L₁ : LogicalWorld H} {field : RowReadSite H → RowFieldWorld L₁}
    {d : RowView H} {hnd : d.params.Nodup} {occ : Placement} {q : String} {η : Head L₁.ζ .quot} {rc : RoleCoord (ζ := L₁.ζ)}
    {ty₀ : Expr L₁.ζ d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .quotient q)
    (hco : L₁.B.coord occ = some rc)
    (hqRole : (q = "type" → rc = .quotTy η) ∧ (q = "ctor" → rc = .quotMk η) ∧
      (q = "lift" → rc = .quotLift η) ∧ (q = "ind" → rc = .quotInd η))
    (hrcKind : ∃ qk : KQuotKind,
      (rc = .quotTy η ∧ qk = .type) ∨ (rc = .quotMk η ∧ qk = .mk) ∨
      (rc = .quotLift η ∧ qk = .lift) ∨ (rc = .quotInd η ∧ qk = .ind))
    (htyD : ExprDenotes index L₁.E .all (field .signature).table (field .signature).nodes
      (field .signature).levels d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ProjTeleOK index L₁.E (field .signature).table (field .signature).nodes d.ty ty₀)
    (htyTy : L₁.E[.nil] ⊢ ty₀ : .sort u)
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length) (qk : KQuotKind),
      ((rc = .quotTy η ∧ qk = .type) ∨ (rc = .quotMk η ∧ qk = .mk) ∨
       (rc = .quotLift η ∧ qk = .lift) ∨ (rc = .quotInd η ∧ qk = .ind)) →
      ∃ Hs : HeadSpec L₁.ζ ℓ,
        quotHeadSpec L₁.E η qk ls = some Hs ∧
        (L₁.E[.nil] ⊢ Hs.type ≡ ty₀{fun i : Param d.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    RowReadsWith index L₁ field d occ := by
  refine ⟨rc, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨qk, hqk⟩ := hrcKind
    obtain ⟨Hs, hH, hEq⟩ := hHeadTy ls hlen qk hqk
    have ⟨hTele, hBody⟩ := quotHeadSpec_wf L₁.hE hH
    have hTm : L₁.E[.nil] ⊢ Hs.term : Hs.type := by
      simpa [Expr.wkClosed] using Hs.term_hasType (Γ := .nil) hTele hBody
    refine ⟨Hs.term, ?_, TypeEq.conv hEq hTm⟩
    rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [denoteCoord, hH]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro q' hk; rw [hKind] at hk; cases hk; exact ⟨η, hqRole⟩

end Leap.SessionTheory
