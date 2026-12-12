import Layered.Nbe.FieldExchange

/-!
# The exchange of a constructor without fields

A constructor with no fields has empty written and positional field telescopes; its field exchange is the identity on the block parameters, with its target indices typed by the block.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

namespace Layered.Nbe

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}

/-- The exchange of a constructor with no fields: its written and positional field telescopes are both
empty, both renamings are the identity on the parameters, and its target indices are typed by the block. -/
theorem rowFieldExchange_arity_zero (hE : EnvWF E) (dec : IndBlockDecor E η) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (h0 : ι.allCtorArity (.inl s) c = 0) :
    RowFieldExchange E η dec (.inl s) c := by
  have hB := hE.inductiveWF η
  have hvar : ∀ v : Var (ι.nparams + ι.allCtorArity (.inl s) c), v.val < ι.nparams := fun v => by
    have := v.isLt; omega
  have hnf : (ι.ctors s c).nfields = 0 := by
    simp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at h0; omega
  have hsrc : dec.srcFields (.inl s) c = posFields E η (.inl s) c :=
    Ctx.ext _ _ fun p hp hp' => absurd hp' (by omega)
  have hpsTele : TeleWF E (fun _ => True) .nil (E.get η).block.params := hB.params
  have hΓp : E[(E.get η).block.params] ⊢ ok := by simpa using hpsTele.appendCtxWF .nil
  have hps : ∀ q : Fin ι.nparams, E[(E.get η).block.params] ⊢ (Subst.id : Subst ζ ι.nlevels ι.nparams ι.nparams) q :
      (E.get η).block.paramType Level.param Subst.id q := by
    intro q
    have hvar := hΓp.var q
    rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
    have hp : (Ctx.get q (E.get η).block.params){(Level.param : Fin ι.nlevels → Level ι.nlevels)} =
        Ctx.get q (E.get η).block.params := Expr.instL_param _
    rw [hp]
    exact hvar
  have hΓ : E[(E.get η).block.params ++ posFields E η (.inl s) c] ⊢ ok :=
    ((hB.allFieldTele (.inl s) c hΓp hps).castEnd _).appendCtxWF hΓp
  have hid : ∀ (σ : Subst ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c) (ι.nparams + ι.allCtorArity (.inl s) c)),
      (∀ v, σ v = .var v) → σ = Subst.id := fun σ h => funext h
  have hsubId : SubstWFR E .all ((E.get η).block.params ++ posFields E η (.inl s) c)
      ((E.get η).block.params ++ posFields E η (.inl s) c) Subst.id := by
    intro v
    rw [Expr.subst_id]
    exact hΓ.var v
  unfold RowFieldExchange
  dsimp only
  rw [hsrc]
  have hpub : (fun v : Var (ι.nparams + ι.allCtorArity (.inl s) c) =>
      if h : v.val < ι.nparams then (Expr.var v : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c))
      else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by omega⟩).val,
        by have := ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩) = Subst.id :=
    hid _ fun v => by simp only [hvar v, ↓reduceDIte]
  have hpos : (fun v : Var (ι.nparams + ι.allCtorArity (.inl s) c) =>
      if h : v.val < ι.nparams then (Expr.var v : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c))
      else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toMeta ⟨v.val - ι.nparams, by omega⟩).val,
        by have := ((dec.ctorPerm (.inl s) c).toMeta ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩) = Subst.id :=
    hid _ fun v => by simp only [hvar v, ↓reduceDIte]
  rw [hpub, hpos]
  refine ⟨hΓ, hΓ, hsubId, hsubId, fun v => by simp only [hvar v, ↓reduceDIte]; rfl,
    fun v => by simp only [hvar v, ↓reduceDIte]; rfl, fun f => absurd f.isLt (by omega),
    fun k => ?_, fun q => absurd ((dec.ctorPerm (.inl s) c).toLean
      (ι.allCtorIhFieldPos (.inl s) c (publicIhCoreIdx dec (.inl s) c q))).isLt (by omega),
    fun q₁ q₂ _ => absurd ((dec.ctorPerm (.inl s) c).toLean
      (ι.allCtorIhFieldPos (.inl s) c (publicIhCoreIdx dec (.inl s) c q₁))).isLt (by omega)⟩
  -- the target index, read over the parameters and the (absent) fields, is typed by the block
  have hfds : ∀ (f₁ f₂ : Fin (ι.allCtorNfields (.inl s) c) → Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c)),
      f₁ = f₂ := fun f₁ f₂ => funext fun f => absurd (show f.val < (ι.ctors s c).nfields from f.isLt) (by omega)
  have hσ : ∀ fds : Fin (ι.ctors s c).nfields → Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c),
      E[(E.get η).block.params ++ posFields E η (.inl s) c] ⊢
      Fin.append (fun q : Fin ι.nparams => (.var ⟨q.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c)))
        fds ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){(Level.param : Fin ι.nlevels → Level ι.nlevels)} := by
    intro fds v
    have hv : v.val < ι.nparams := by have := v.isLt; omega
    have hva : ∀ w : Var (ι.nparams + (ι.ctors s c).nfields), w.val < ι.nparams →
        Fin.append (fun q : Fin ι.nparams => (.var ⟨q.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c)))
          fds w = .var ⟨w.val, by omega⟩ := fun w hw => by simp [Fin.append, Fin.addCases, hw]
    have hparam : ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){(Level.param : Fin ι.nlevels → Level ι.nlevels)} =
        (E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele := Ctx.instL_param _
    rw [hva v hv, hparam, Ctx.get_eq_entry_rename _ v v.val v.isLt rfl,
      Ctx.entry_append_left _ _ (Nat.zero_le _) hv, Expr.rename_subst]
    have h := hΓ.var ⟨v.val, by omega⟩
    rw [Ctx.get_eq_entry_rename _ (⟨v.val, by omega⟩ : Var (ι.nparams + ι.allCtorArity (.inl s) c)) v.val (by omega) rfl,
      Ctx.entry_append_left _ _ (Nat.zero_le _) hv, ← Expr.subst_vars] at h
    convert h using 2
    funext w
    simp only [Subst.precomp]
    exact hva _ (by have := w.isLt; simp; omega)
  have key : ∀ (fds₁ fds₂ : Fin (ι.allCtorNfields (.inl s) c) → Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c)),
      ∃ ty, DefeqR E .all ((E.get η).block.params ++ posFields E η (.inl s) c)
        (E.allTargetIndex η Level.param (fun q : Fin ι.nparams =>
          (.var ⟨q.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c))) (.inl s) c fds₁ k)
        (E.allTargetIndex η Level.param (fun q : Fin ι.nparams =>
          (.var ⟨q.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c))) (.inl s) c fds₂ k) ty := by
    intro fds₁ fds₂
    obtain rfl := hfds fds₁ fds₂
    exact ⟨_, hB.targetIndex s c k (hσ fds₁)⟩
  constructor <;> (simp only [Expr.subst_id]; exact key _ _)

end Layered.Nbe
