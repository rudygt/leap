module

public import SessionTheory.Inductive.Certified

@[expose] public section

/-!
# The submitted correspondence at read sites

The submitted inductive correspondence with its predecessor and family-stage tables given per read
site (former signatures, constructor signatures, discovery), declaration heads read through a typed
head, the container catalogue keyed by that head, and the stage readings certified. At the session's
structural heads and one predecessor table it gives the signed correspondence.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The submitted correspondence at read sites: the former signatures read at `formerB`, each
constructor signature at its own predecessor table `ctorB s c` and the family-stage table over it, and
discovery on the run `w` at `discB` and its family-stage table; the family tests and spellings of each
site, and the role placements `occ`. Constructor signatures are read with certificates. -/
structure SubmittedIndCorrespAt {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre₀ : punitEnv.as ⟶ E₀.as) {ι : IndSig}
    (I : Inductive ζ₀ ι) (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here) (occ : Nat → Placement)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (formerB : Nat → BindingTable H E₀ pre₀) (ctorB : Nat → Nat → BindingTable H E₀ pre₀)
    (ctorFam : Nat → Nat → H → Nat → Prop) (ctorSpell : Nat → Nat → Lean.Name → Nat → Prop)
    (discB : BindingTable H E₀ pre₀) (discFam : H → Nat → Prop) (discSpell : Lean.Name → Nat → Prop)
    {Hd : Type} (w : DiscoveryAt Hd Placement) (hdAt : Hd → Placement → Prop) (famHead : H → Hd → Prop)
    (seedHead : Nat → Nat → H → Hd → Prop) (privAt : Nat → Hd) (litSupport : Bool → Hd → Prop)
    (rowAt : Placement → Option (PlacedRow H))
    (rowKey : PlacedRow H → Nat → H → Placement → Prop) (rowHead : PlacedRow H → H → Hd → Prop) : Prop where
  nsortsEq : ι.nsorts = types.length
  nparamsEq : ι.nparams = params
  levelsExist : ∃ (ps : List H) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length)
      (ctorF : Nat → Nat → BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
      (discF : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))),
    (∀ s c, FamilyStageTableAt (ctorB s c) I decor occ (fun slot t => ctorFam s c slot t.val)
      (fun k t => ctorSpell s c k t.val) (ctorF s c)) ∧
    FamilyStageTableAt discB I decor occ (fun slot t => discFam slot t.val) (fun k t => discSpell k t.val) discF ∧
    AuxDiscoveryAt index E₀ discB I discF occ params types before ps hnl w hdAt famHead seedHead privAt
      litSupport rowAt rowKey rowHead ∧
    ∀ (s : Fin ι.nsorts),
      let ind := types[s.val]'(by omega)
      ind.sig.params = ps ∧
      ι.nindices s = ind.indices ∧
      ∃ (hnc : ι.nctors s = ind.constructors.length),
        (∃ (A : Expr ζ₀ ps.length 0) (u : Level ps.length),
          TypedRead index E₀ .all (formerB s.val) before.node before.level ps hnodup .nil (fun _ => none)
            ind.sig.ty A (.sort u) ∧
          E₀[.nil] ⊢ (hnl.symm ▸ A) ≡ (I.argTele s).pi (.sort I.level) typ) ∧
        ∀ (c : Fin (ι.nctors s)),
          let ctor := ind.constructors[c.val]'(by omega)
          ctor.sig.params = ps ∧
          ι.allCtorArity (.inl s) c = ctor.fields ∧
          ∃ (C_ty : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels 0) (uC : Level ι.nlevels),
            TypedReadC index E₀ pre₀ I stageFRules (ctorF s.val c.val) before.node before.level
              ps hnodup .nil (fun _ => none) ctor.sig.ty
              (hnl ▸ C_ty) (.sort (hnl ▸ uC)) ∧
            TypeEqR (E₀.snoc (.inductive I)) stageFRules .nil C_ty
              (ctorHeadSpec (E₀.snoc (.inductive I)) .here s c Level.param
                (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type
  fieldExchanges : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)),
    TypedFieldExchange E₀ I decor s c

/-- The session's family test: the slot names the submitted family `t`. -/
def sessionFam (before : Cells H) (types : List (SubmittedFormer H)) (slot : H) (t : Nat) : Prop :=
  ∃ ht : t < types.length, NameHandleEq index before.key before.key slot (types[t]'ht).sig.name

/-- The session's family spelling: the spelling is the name of the submitted family `t`. -/
def sessionSpell (before : Cells H) (types : List (SubmittedFormer H)) (k : Lean.Name) (t : Nat) : Prop :=
  ∃ ht : t < types.length, NameDenotes index before.key (types[t]'ht).sig.name k

/-- At the session's family tests the family-stage table at a site is the signed one. -/
theorem FamilyStageTableAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {B₀ : BindingTable H E₀ pre₀} {ι : IndSig} {I : Inductive ζ₀ ι} {types : List (SubmittedFormer H)}
    (hns : ι.nsorts = types.length) {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here}
    {epoch eventIdx : Nat} {before : Cells H}
    {B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))}
    (h : FamilyStageTableAt B₀ I decor (fun i => ⟨epoch, eventIdx, i⟩)
      (fun slot t => sessionFam index before types slot t.val) (fun k t => sessionSpell index before types k t.val) B_F) :
    FamilyStageTable index B₀ I types hns decor epoch eventIdx before B_F := by
  have e1 : (fun slot (t : Fin ι.nsorts) => sessionFam index before types slot t.val) =
      (fun slot t => NameHandleEq index before.key before.key slot (types[t.val]'(by omega)).sig.name) := by
    funext slot t; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
  have e2 : (fun k (t : Fin ι.nsorts) => sessionSpell index before types k t.val) =
      (fun k t => NameDenotes index before.key (types[t.val]'(by omega)).sig.name k) := by
    funext k t; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
  rw [e1, e2] at h
  exact (familyStageTable_iff index B₀ I types hns decor epoch eventIdx before B_F).2 h

/-- The submitted correspondence at the session's sites, one predecessor table and structural heads,
gives the signed submitted correspondence. -/
theorem SubmittedIndCorrespAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {B₀ : BindingTable H E₀ pre₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here} {h : Cut H} {epoch eventIdx : Nat}
    {params : Nat} {types : List (SubmittedFormer H)} {before : Cells H} {w : DiscoveryAt SessionHead Placement}
    (hs : SubmittedIndCorrespAt index E₀ pre₀ I decor (fun i => ⟨epoch, eventIdx, i⟩) params types before
      (fun _ => B₀) (fun _ _ => B₀) (fun _ _ => sessionFam index before types)
      (fun _ _ => sessionSpell index before types) B₀ (sessionFam index before types)
      (sessionSpell index before types) w (sessionHdAt index h) (sessionHead index before)
      (fun _ _ => sessionHead index before) SessionHead.priv sessionLitSupport (rowsAt index h)
      (sessionRowKey index h)
      (fun r => sessionHead index r.cells)) :
    SubmittedIndCorresp index h E₀ B₀ I decor epoch eventIdx params types before w := by
  obtain ⟨hns, hnp, ⟨ps, hnodup, hnl, ctorF, discF, hctorF, hdiscF, haux, hsorts⟩, hfx⟩ := hs
  have heqF : ∀ s c, ctorF s c = discF := fun s c => (hctorF s c).unique hdiscF
  refine ⟨hns, hnp, ⟨ps, hnodup, hnl, discF, FamilyStageTableAt.session index hns hdiscF, haux,
    fun s => ?_⟩, hfx⟩
  obtain ⟨hp, hi, hnc, hA, hc⟩ := hsorts s
  refine ⟨hp, hi, hnc, hA, fun c => ?_⟩
  obtain ⟨hcp, har, C_ty, uC, hread, heq⟩ := hc c
  exact ⟨hcp, har, C_ty, uC, by rw [← heqF s.val c.val]; exact hread.forget index, heq⟩

end Leap.SessionTheory
