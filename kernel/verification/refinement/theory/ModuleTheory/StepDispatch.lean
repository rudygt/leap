module

public import ModuleTheory.QuotTransport

/-!
# Transporting every certified step (X2)

The dispatch of `StepRecordAt`: constants and quotients by their transports, flagged records keep
the receiver's world, and blocks by the block transport.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

section Dispatch

variable {fullInd : Bool} {C : CaptureData Nat} {s₀ s₁ t₀ t₁ : ModuleCut Nat} {Ws₀ Ws₁ Wt₀ : TWorld}
  {φ : Placement → Placement} {q q' : RecordView Nat} {occ occ' : Nat → Placement}
  {sites sites' : RecordSites} {keep : Bool} {ρ : Reloc}

/-- X2: a certified step transports to its placed record. The quotient and block steps are
supplied by their transports. -/
theorem stepRecord_transported (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E) (wf₁ : EnvWF Ws₁.E)
    (catT₀ : CatOKM t₀ Wt₀)
    (safe : q'.submittedSafe = q.submittedSafe)
    (decl : q.submittedSafe = true → DeclPlaced ρ keep q.submitted q'.submitted)
    (flaggedShape : q.submittedSafe = false → ∀ ds, q'.submitted ≠ .mutualDefs ds .safe)
    (hocc : occ' 0 = φ (occ 0))
    (src : StepRecordAt fullInd C s₀ s₁ q occ sites keep Ws₀ Ws₁)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : q.submittedSafe = true → ∀ sig, DeclView.sig? q.submitted = some sig →
      Wt₀.coord (φ (occ 0)) = none)
    (sigPlaced : q.submittedSafe = true → ∀ sig, DeclView.sig? q.submitted = some sig → (sig.params.map ρ.name).Nodup ∧
      TreePlaced (capAt id C s₀ (occ 0) sites.sig).cells (capAt id C t₀ (occ' 0) sites'.sig).cells ρ sig.ty ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.sig) (capAt id C t₀ (occ' 0) sites'.sig) sig.ty)
    (valPlaced : q.submittedSafe = true → ∀ v, DeclView.keptValue? keep q.submitted = some v →
      TreePlaced (capAt id C s₀ (occ 0) sites.value).cells (capAt id C t₀ (occ' 0) sites'.value).cells ρ v ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.value) (capAt id C t₀ (occ' 0) sites'.value) v)
    (quotPlaced : q.submittedSafe = true → ∀ sig k, q.submitted = .quotient sig k → CapturePlaced C φ (occ 0) (occ' 0) ∧
      ∃ ops : QuotOperands, ops.Bind (capAt id C s₀ (occ 0) sites.sig) (C.quotient (occ 0)) ∧
        ∀ n ∈ ops.handles, ∀ p, resolveAt (capAt id C s₀ (occ 0) sites.sig) n = some p →
          resolveAt (capAt id C t₀ (occ' 0) sites'.sig) (ρ.decl n) = some (φ p))
    (vacantRole : ∀ sig k, q.submittedSafe = true → q.submitted = .quotient sig k →
      MemberVacant C (occ 0) m)
    (block : ∀ params types, q.submittedSafe = true → q.submitted = .block params types →
      StepBlockC id fullInd (moduleBlockReads C s₀ s₁ occ q.before params types Ws₀ Ws₁)
        q.before q.after q.rows params types →
      ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
        StepBlockC id fullInd (moduleBlockReads C t₀ t₁ occ' q'.before params
          (types.map (SubmittedFormer.reloc ρ)) Wt₀ Wt₁)
          q'.before q'.after q'.rows params (types.map (SubmittedFormer.reloc ρ))) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
      StepRecordAt fullInd C t₀ t₁ q' occ' sites' keep Wt₀ Wt₁ := by
  unfold StepRecordAt at src ⊢
  rw [safe]
  rw [hocc] at sigPlaced valPlaced quotPlaced ⊢
  revert decl flaggedShape src sigPlaced valPlaced quotPlaced vacantRole block
  cases hs : q.submittedSafe
  · -- a flagged record keeps the receiver's world, whatever its retained fields
    intro _ flaggedShape src _ _ _ _ _
    have srcF : StepFlagged Ws₀ Ws₁ := by
      revert src
      cases q.submitted with
      | mutualDefs ds sft => cases sft <;> intro src <;> first | exact src.elim | exact src
      | _ => intro src; exact src
    obtain ⟨Wt₁, hext, hwf, fl⟩ := flagged_transported m wf srcF hb reflect
    refine ⟨Wt₁, hext, hwf, ?_⟩
    cases hq' : q'.submitted with
    | mutualDefs ds sft =>
      cases sft
      · exact absurd hq' (flaggedShape rfl ds)
      all_goals exact fl
    | _ => exact fl
  intro decl _ src sigPlaced valPlaced quotPlaced vacantRole block
  have decl := decl rfl
  have sigPlaced := sigPlaced rfl
  have valPlaced := valPlaced rfl
  have quotPlaced := quotPlaced rfl
  have constCase : ∀ {sig : SignatureView Nat} {value : Option Nat} {isThm : Bool} {kind : ConstKind},
      DeclView.sig? q.submitted = some sig → (∀ v, value = some v → DeclView.keptValue? keep q.submitted = some v) →
      StepConstAt C s₀ (occ 0) sites.sig sites.value sig value isThm kind Ws₀ Ws₁ →
      ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
        StepConstAt C t₀ (φ (occ 0)) sites'.sig sites'.value (SignatureView.reloc ρ sig)
          (value.map ρ.node) isThm kind Wt₀ Wt₁ := by
    intro sig value isThm kind hsig hval step
    obtain ⟨nd', tree, refs⟩ := sigPlaced sig hsig
    exact const_transported m wf wf₁ catT₀ step hb reflect (vacant hs sig hsig) nd' tree refs
      (fun v hv => valPlaced v (hval v hv))
  revert decl src sigPlaced valPlaced quotPlaced block constCase
  cases hsub : q.submitted with
  | axiomRow sig u =>
    cases u <;> intro src _ decl _ _ _ constCase <;>
      rw [show q'.submitted = DeclView.reloc ρ _ from decl] <;>
      first
        | exact src.elim
        | exact constCase rfl (fun _ h => by cases h) src
  | definition d sft =>
    cases sft <;> intro src _ decl _ _ _ constCase <;>
      rw [show q'.submitted = DeclView.reloc ρ _ from decl] <;>
      first
        | exact src.elim
        | exact constCase rfl (fun _ h => by cases h; rfl) src
  | theoremRow sig v =>
    intro src _ decl _ _ _ constCase
    obtain ⟨v', hq', hv'⟩ := decl
    rw [hq']
    cases keep
    · exact constCase rfl (fun _ h => by cases h) src
    · obtain rfl := hv' rfl
      exact constCase rfl (fun _ h => by cases h; rfl) src
  | opaqueRow sig v u =>
    cases u <;> intro src _ decl _ _ _ constCase <;>
      obtain ⟨v', hq', hv'⟩ := decl <;> rw [hq'] <;>
      first
        | exact src.elim
        | (cases keep
           · exact constCase rfl (fun _ h => by cases h) src
           · obtain rfl := hv' rfl
             exact constCase rfl (fun _ h => by cases h; rfl) src)
  | block params types =>
    intro src block decl _ _ _ _
    rw [show q'.submitted = DeclView.reloc ρ _ from decl]
    exact block params types rfl rfl src
  | quotient sig k =>
    cases k <;> intro src _ decl sigPlaced _ quotPlaced _ <;>
      rw [show q'.submitted = DeclView.reloc ρ _ from decl] <;>
      (obtain ⟨nd', tree, refs⟩ := sigPlaced sig rfl
       obtain ⟨cap, opsRefs⟩ := quotPlaced sig _ rfl
       first
         | exact quotType_transported m wf wf₁ catT₀ src hb reflect (vacant hs sig (by simp [hsub, DeclView.sig?]))
             nd' tree refs cap opsRefs
         | exact quotMember_transported m wf src hb reflect (vacant hs sig (by simp [hsub, DeclView.sig?]))
             (vacantRole sig _ rfl hsub) nd' tree refs
             cap opsRefs)
  | mutualDefs defs sft =>
    cases sft <;> intro src _ decl _ _ _ _ <;>
      rw [show q'.submitted = DeclView.reloc ρ _ from decl] <;>
      exact src.elim

end Dispatch

end Leap.ModuleTheory
