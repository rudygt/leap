import Layered.Check.ModulePayloadWrites
import Layered.Check.ModuleReceiverRows
import Layered.Check.ModuleStructuralPlacement

/-! # Relocation of declaration payloads between writer and receiver -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Layered.Session Layered.Terms

namespace Layered.Check.ModuleCodec

/-- Matching name/declaration operand writes against resolved receiver rows relocates
the entire list of handles in order. -/
theorem payloadNameWrites_reloc {declarations : Bool} {f : Nat → Nat}
    {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {w₁ w₂ : Writer} {e₁ e₂ : Encoder}
    {srcKeys tgtKeys : List U32} {refs : List parse.artifact.wire.Row}
    (hRef : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      (if declarations then e.declaration src else e.name src) = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports (if declarations then .Declarations else .Names)
        (wireRow wRef) tgt →
      tgt.val = f src.val)
    (hWrite : PayloadNameWrites declarations w₁ e₁ srcKeys refs w₂ e₂)
    (hRead : List.Forall₂
      (WireRefResolves rows imports (if declarations then .Declarations else .Names))
      (refs.map wireRow) tgtKeys) :
    tgtKeys.map UScalar.val = (srcKeys.map UScalar.val).map f := by
  induction hWrite generalizing tgtKeys with
  | nil =>
    cases hRead
    rfl
  | cons selected _ _ ih =>
    cases hRead with
    | cons hHead hTail =>
      simp only [List.map_cons]
      rw [hRef _ _ _ _ _ selected hHead, ih hTail]

/-- Matching recursor rule writes against resolved receiver rules relocates every
rule's constructor handle, field count and right-hand side. -/
theorem ruleOperandsWritten_reloc {ρ : Reloc}
    {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {e₁ e₂ : Encoder} {srcRules tgtRules : List env.Rule} {records : List RuleRec}
    (hDecl : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.declaration src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Declarations (wireRow wRef) tgt →
      tgt.val = ρ.decl src.val)
    (hTerm : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.term src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Terms (wireRow wRef) tgt →
      tgt.val = ρ.node src.val)
    (hWrite : RuleOperandsWritten e₁ srcRules records e₂)
    (hRead : List.Forall₂ (PayloadRuleRead rows imports) records tgtRules) :
    tgtRules.map (fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩) =
      (srcRules.map (fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩)).map (RuleView.reloc ρ) := by
  induction hWrite generalizing tgtRules with
  | nil =>
    cases hRead
    rfl
  | cons ctor rhs _ ih =>
    cases hRead with
    | cons hHead hTail =>
      obtain ⟨hCtor, hFields, hRhs⟩ := hHead
      dsimp only at hFields
      simp only [List.map_cons, RuleView.reloc]
      rw [hDecl _ _ _ _ _ ctor hCtor, ← hFields, hTerm _ _ _ _ _ rhs hRhs, ih hTail]

private theorem payloadHintRead_eq {h : DefHint} {h₁ h₂ : env.Hints}
    (p₁ : PayloadHintRead h h₁) (p₂ : PayloadHintRead h h₂) :
    hintsV h₁ = hintsV h₂ := by
  cases h <;> cases h₁ <;> cases h₂ <;> simp_all [PayloadHintRead, hintsV]

private theorem payloadQuotKindRead_eq {q : QuotKind} {s₁ s₂ : String}
    (p₁ : PayloadQuotKindRead q s₁) (p₂ : PayloadQuotKindRead q s₂) :
    s₂ = s₁ := by
  cases q <;> exact p₂.trans p₁.symm

/-- Comparing a writer's `PayloadKindWritten` and a receiver's `PayloadKindRead` on the
same decoded `KindRec` relocates `kindIndex (kindV _)` constructor by constructor. -/
theorem written_payload_kind_reloc {ρ : Reloc}
    {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {e₁ e₂ : Encoder} {wire : KindRec} {src tgt : env.Kind}
    (hDecl : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.declaration src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Declarations (wireRow wRef) tgt →
      tgt.val = ρ.decl src.val)
    (hLevel : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.level src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Levels (wireRow wRef) tgt →
      tgt.val = ρ.level src.val)
    (hTerm : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.term src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Terms (wireRow wRef) tgt →
      tgt.val = ρ.node src.val)
    (hWrite : PayloadKindWritten e₁ e₂ src wire)
    (hRead : PayloadKindRead rows imports wire tgt) :
    kindIndex (kindV tgt) = KindView.reloc ρ (kindIndex (kindV src)) := by
  cases src with
  | Axiom =>
    obtain ⟨_, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    rfl
  | Definition value hints =>
    obtain ⟨ref, hVal, hintRec, hHintW, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    obtain ⟨hValR, hHintR⟩ := hRead
    simp only [kindV, kindIndex, KindView.reloc]
    rw [hTerm _ _ _ _ _ hVal hValR, payloadHintRead_eq hHintW hHintR]
  | Opaque =>
    obtain ⟨_, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    rfl
  | Inductive params indices ctors recursive reflexive nested all result index =>
    obtain ⟨_, _, _, _, _, _, _, ctorRefs, allRefs, resultRef, indexRef,
      hCtorsW, hAllW, hResW, hIdxW, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    obtain ⟨hP, hI, hRec, hRefl, hN, hCtorsR, hAllR, hResR, hIdxR⟩ := hRead
    simp only [kindV, kindIndex, KindView.reloc]
    rw [← hP, ← hI, ← hRec, ← hRefl, ← hN,
      payloadNameWrites_reloc (declarations := true) hDecl hCtorsW hCtorsR,
      payloadNameWrites_reloc (declarations := true) hDecl hAllW hAllR,
      hLevel _ _ _ _ _ hResW hResR,
      hLevel _ _ _ _ _ hIdxW hIdxR]
  | Constructor owner params fields =>
    obtain ⟨ownerRef, hOwnerW, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    obtain ⟨hOwnerR, hP, hF⟩ := hRead
    simp only [kindV, kindIndex, KindView.reloc]
    rw [hDecl _ _ _ _ _ hOwnerW hOwnerR, ← hP, ← hF]
  | Recursor params indices motives minors rules k owner =>
    obtain ⟨ownerRef, _, ruleRecs, hOwnerW, hRulesW, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    obtain ⟨hP, hI, hM, hN, hK, hOwnerR, hRulesR⟩ := hRead
    simp only [kindV, kindIndex, KindView.reloc, List.map_map, Function.comp_def, ruleV]
    rw [← hP, ← hI, ← hM, ← hN, ← hK, hDecl _ _ _ _ _ hOwnerW hOwnerR]
    congr 1
    simpa only [List.map_map, Function.comp_def] using
      ruleOperandsWritten_reloc hDecl hTerm hRulesW hRulesR
  | Quot native =>
    obtain ⟨_, q, hQW, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    simp only [kindV, kindIndex, KindView.reloc]
    exact congrArg KindView.quotient (payloadQuotKindRead_eq hQW hRead)

/-- Comparing a writer's `PayloadIdentityWritten` and a receiver's `PayloadIdentityRead`
on the same decoded `IdentityRec` relocates the optional `IdentityView Nat` constructor by
constructor. -/
theorem written_payload_identity_reloc {ρ : Reloc}
    {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {e₁ e₂ : Encoder} {wire : IdentityRec}
    {src tgt : Option (alloc.sync.Arc env.Identity)}
    (hDecl : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.declaration src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Declarations (wireRow wRef) tgt →
      tgt.val = ρ.decl src.val)
    (hTerm : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.term src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Terms (wireRow wRef) tgt →
      tgt.val = ρ.node src.val)
    (hWrite : PayloadIdentityWritten e₁ e₂ src wire)
    (hRead : PayloadIdentityRead rows imports wire tgt) :
    (tgt.map identityV).map identityIndex =
      ((src.map identityV).map identityIndex).map (IdentityView.reloc ρ) := by
  cases src with
  | none =>
    obtain ⟨_, rfl⟩ := hWrite
    cases tgt <;> try exact hRead.elim
    rfl
  | some srcArc =>
    simp only [PayloadIdentityWritten] at hWrite
    cases hSrc : alloc.sync.Arc.deref srcArc with
    | Body value theoremFlag =>
      rw [hSrc] at hWrite
      cases theoremFlag with
      | true => exact hWrite.elim
      | false =>
        obtain ⟨ref, hValW, rfl⟩ := hWrite
        cases tgt with
        | none => exact hRead.elim
        | some tgtArc =>
          obtain ⟨tgtVal, hTgt, hValR⟩ := hRead
          change some (identityIndex (identityV (alloc.sync.Arc.deref tgtArc))) =
            some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref srcArc))))
          rw [hSrc, hTgt]
          simp only [identityV, identityIndex, IdentityView.reloc]
          rw [hTerm _ _ _ _ _ hValW hValR]
    | Theorem fingerprint =>
      rw [hSrc] at hWrite
      obtain ⟨_, rfl⟩ := hWrite
      cases tgt with
      | none => exact hRead.elim
      | some tgtArc =>
        obtain ⟨raw, hTgt, hFp⟩ := hRead
        change some (identityIndex (identityV (alloc.sync.Arc.deref tgtArc))) =
          some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref srcArc))))
        rw [hSrc, hTgt]
        simp only [identityV, identityIndex, IdentityView.reloc, hFp]
    | Inductive params indices ctors all nested recursive reflexive unsafeFlag =>
      rw [hSrc] at hWrite
      obtain ⟨_, _, _, _, _, ctorRefs, allRefs, hCtorsW, hAllW, rfl⟩ := hWrite
      cases tgt with
      | none => exact hRead.elim
      | some tgtArc =>
        obtain ⟨p, i, cs, a, n, rec, refl, u, hTgt, hP, hI, hN, hRec, hRefl, hU, hCtorsR, hAllR⟩ := hRead
        change some (identityIndex (identityV (alloc.sync.Arc.deref tgtArc))) =
          some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref srcArc))))
        rw [hSrc, hTgt]
        simp only [identityV, identityIndex, IdentityView.reloc]
        rw [← hP, ← hI, ← hN, ← hRec, ← hRefl, ← hU,
          payloadNameWrites_reloc (declarations := true) hDecl hCtorsW hCtorsR,
          payloadNameWrites_reloc (declarations := true) hDecl hAllW hAllR]
    | Constructor owner params fields unsafeFlag =>
      rw [hSrc] at hWrite
      obtain ⟨ownerRef, hOwnerW, rfl⟩ := hWrite
      cases tgt with
      | none => exact hRead.elim
      | some tgtArc =>
        obtain ⟨induct, p, f, u, hTgt, hOwnerR, hP, hF, hU⟩ := hRead
        change some (identityIndex (identityV (alloc.sync.Arc.deref tgtArc))) =
          some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref srcArc))))
        rw [hSrc, hTgt]
        simp only [identityV, identityIndex, IdentityView.reloc]
        rw [hDecl _ _ _ _ _ hOwnerW hOwnerR, ← hP, ← hF, ← hU]

/-- Comparing a writer's `PayloadFieldsWritten` and a receiver's `PayloadFieldsRead` on
the same decoded `PayloadRec` yields every non-cell field of `RowPlaced` on `artifactRow`. -/
theorem written_payload_row_fields {ρ : Reloc}
    {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {encoder : Encoder} {record : PayloadRec} {src tgt : env.Decl}
    (hName : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.name src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Names (wireRow wRef) tgt →
      tgt.val = ρ.name src.val)
    (hDecl : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.declaration src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Declarations (wireRow wRef) tgt →
      tgt.val = ρ.decl src.val)
    (hLevel : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.level src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Levels (wireRow wRef) tgt →
      tgt.val = ρ.level src.val)
    (hTerm : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.term src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Terms (wireRow wRef) tgt →
      tgt.val = ρ.node src.val)
    (hRowName : tgt.name.val = ρ.decl src.name.val)
    (hWrite : PayloadFieldsWritten encoder src record)
    (hRead : PayloadFieldsRead rows imports record tgt) :
    (artifactRow tgt).name = ρ.decl (artifactRow src).name ∧
    (artifactRow tgt).params = (artifactRow src).params.map ρ.name ∧
    (artifactRow tgt).ty = ρ.node (artifactRow src).ty ∧
    (artifactRow tgt).kind = KindView.reloc ρ (artifactRow src).kind ∧
    (artifactRow tgt).unsafeFlag = (artifactRow src).unsafeFlag ∧
    (artifactRow tgt).partialFlag = (artifactRow src).partialFlag ∧
    (artifactRow tgt).identity = (artifactRow src).identity.map (IdentityView.reloc ρ) := by
  obtain ⟨hUnsW, hPartW, _, _, _, _, paramsW, tyRef, hParamsW, hTyW, hParamsEq, hTyEq,
    _, _, hKindW, hIdW⟩ := hWrite
  obtain ⟨hUnsR, hPartR, hParamsR, hTyR, hKindR, hIdR⟩ := hRead
  rw [hParamsEq] at hParamsR
  rw [hTyEq] at hTyR
  refine ⟨hRowName, ?_, ?_, ?_, hUnsR.symm.trans hUnsW, hPartR.symm.trans hPartW, ?_⟩
  · exact payloadNameWrites_reloc (declarations := false) hName hParamsW hParamsR
  · exact hTerm _ _ _ _ _ hTyW hTyR
  · exact written_payload_kind_reloc hDecl hLevel hTerm hKindW hKindR
  · exact written_payload_identity_reloc hDecl hTerm hIdW hIdR

/-- Full `RowPlaced` between a writer's row and a receiver's row from `PayloadFieldsWritten`,
`PayloadFieldsRead`, and cell placement on the row's term and level roots. -/
theorem written_payload_row_placed {a b : Cells Nat} {ρ : Reloc}
    {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {encoder : Encoder} {record : PayloadRec} {src tgt : env.Decl}
    (hName : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.name src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Names (wireRow wRef) tgt →
      tgt.val = ρ.name src.val)
    (hDecl : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.declaration src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Declarations (wireRow wRef) tgt →
      tgt.val = ρ.decl src.val)
    (hLevel : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.level src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Levels (wireRow wRef) tgt →
      tgt.val = ρ.level src.val)
    (hTerm : ∀ (e e' : Encoder) (src : U32) (wRef : parse.artifact.wire.Row) (tgt : U32),
      e.term src = Result.ok (.Ok wRef, e') →
      WireRefResolves rows imports .Terms (wireRow wRef) tgt →
      tgt.val = ρ.node src.val)
    (hRowName : tgt.name.val = ρ.decl src.name.val)
    (hWrite : PayloadFieldsWritten encoder src record)
    (hRead : PayloadFieldsRead rows imports record tgt)
    (hTrees : ∀ root ∈ RowView.termRoots (artifactRow src), TreePlaced a b ρ root)
    (hLevels : ∀ root ∈ RowView.levelRoots (artifactRow src), LevelsPlaced a b ρ root) :
    RowPlaced a b ρ (artifactRow src) (artifactRow tgt) := by
  obtain ⟨hN, hP, hT, hK, hU, hPa, hId⟩ :=
    written_payload_row_fields hName hDecl hLevel hTerm hRowName hWrite hRead
  exact ⟨hN, hP, hT, hK, hU, hPa, hId, hTrees, hLevels⟩

/-! ### Receiver-to-receiver payload comparison -/

private theorem wireRefResolves_forall2_reloc {table : parse.artifact.arena.Table} {f : Nat → Nat}
    {rows₁ rows₂ : parse.artifact.arena.Rows}
    {imports₁ imports₂ : Slice parse.artifact.InstalledRows}
    {wires : List WireRow} {keys₁ keys₂ : List U32}
    (hRef : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ table wire k₁ →
      WireRefResolves rows₂ imports₂ table wire k₂ →
      k₂.val = f k₁.val)
    (h₁ : List.Forall₂ (WireRefResolves rows₁ imports₁ table) wires keys₁)
    (h₂ : List.Forall₂ (WireRefResolves rows₂ imports₂ table) wires keys₂) :
    keys₂.map UScalar.val = (keys₁.map UScalar.val).map f := by
  induction h₁ generalizing keys₂ with
  | nil =>
    cases h₂
    rfl
  | cons a₁ _ ih =>
    cases h₂ with
    | cons a₂ t₂ =>
      simp only [List.map_cons]
      rw [hRef _ _ _ a₁ a₂, ih t₂]

private theorem payloadRuleRead_forall2_reloc {ρ : Reloc}
    {rows₁ rows₂ : parse.artifact.arena.Rows}
    {imports₁ imports₂ : Slice parse.artifact.InstalledRows}
    {wires : List RuleRec} {rules₁ rules₂ : List env.Rule}
    (hDecl : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Declarations wire k₁ →
      WireRefResolves rows₂ imports₂ .Declarations wire k₂ →
      k₂.val = ρ.decl k₁.val)
    (hTerm : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Terms wire k₁ →
      WireRefResolves rows₂ imports₂ .Terms wire k₂ →
      k₂.val = ρ.node k₁.val)
    (h₁ : List.Forall₂ (PayloadRuleRead rows₁ imports₁) wires rules₁)
    (h₂ : List.Forall₂ (PayloadRuleRead rows₂ imports₂) wires rules₂) :
    rules₂.map (fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩) =
      (rules₁.map (fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩)).map (RuleView.reloc ρ) := by
  induction h₁ generalizing rules₂ with
  | nil =>
    cases h₂
    rfl
  | cons a₁ _ ih =>
    cases h₂ with
    | cons a₂ t₂ =>
      simp only [List.map_cons, RuleView.reloc]
      rw [hDecl _ _ _ a₁.1 a₂.1, ← a₂.2.1, a₁.2.1, hTerm _ _ _ a₁.2.2 a₂.2.2, ih t₂]

/-- Comparing two receivers' `PayloadFieldsRead` on the same decoded `PayloadRec`
yields every non-cell field of `RowPlaced` on `artifactRow`. -/
theorem read_payload_row_fields {ρ : Reloc}
    {rows₁ rows₂ : parse.artifact.arena.Rows}
    {imports₁ imports₂ : Slice parse.artifact.InstalledRows}
    {record : PayloadRec} {row₁ row₂ : env.Decl}
    (hName : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Names wire k₁ →
      WireRefResolves rows₂ imports₂ .Names wire k₂ →
      k₂.val = ρ.name k₁.val)
    (hDecl : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Declarations wire k₁ →
      WireRefResolves rows₂ imports₂ .Declarations wire k₂ →
      k₂.val = ρ.decl k₁.val)
    (hLevel : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Levels wire k₁ →
      WireRefResolves rows₂ imports₂ .Levels wire k₂ →
      k₂.val = ρ.level k₁.val)
    (hTerm : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Terms wire k₁ →
      WireRefResolves rows₂ imports₂ .Terms wire k₂ →
      k₂.val = ρ.node k₁.val)
    (hRowName : row₂.name.val = ρ.decl row₁.name.val)
    (h₁ : PayloadFieldsRead rows₁ imports₁ record row₁)
    (h₂ : PayloadFieldsRead rows₂ imports₂ record row₂) :
    (artifactRow row₂).name = ρ.decl (artifactRow row₁).name ∧
    (artifactRow row₂).params = (artifactRow row₁).params.map ρ.name ∧
    (artifactRow row₂).ty = ρ.node (artifactRow row₁).ty ∧
    (artifactRow row₂).kind = KindView.reloc ρ (artifactRow row₁).kind ∧
    (artifactRow row₂).unsafeFlag = (artifactRow row₁).unsafeFlag ∧
    (artifactRow row₂).partialFlag = (artifactRow row₁).partialFlag ∧
    (artifactRow row₂).identity = (artifactRow row₁).identity.map (IdentityView.reloc ρ) := by
  obtain ⟨u₁, p₁, ps₁, t₁, k₁, id₁⟩ := h₁
  obtain ⟨u₂, p₂, ps₂, t₂, k₂, id₂⟩ := h₂
  refine ⟨hRowName, wireRefResolves_forall2_reloc hName ps₁ ps₂, hTerm _ _ _ t₁ t₂,
    ?_, u₂.symm.trans u₁, p₂.symm.trans p₁, ?_⟩
  · cases hwk : record.kind <;> rw [hwk] at k₁ k₂
    all_goals cases hk₁ : row₁.kind <;> rw [hk₁] at k₁ <;> try exact k₁.elim
    all_goals cases hk₂ : row₂.kind <;> rw [hk₂] at k₂ <;> try exact k₂.elim
    · simp only [artifactRow, rowV, hk₁, hk₂, kindV, kindIndex, KindView.reloc]
    · simp only [artifactRow, rowV, hk₁, hk₂, kindV, kindIndex, KindView.reloc]
      rw [hTerm _ _ _ k₁.1 k₂.1, payloadHintRead_eq k₁.2 k₂.2]
    · simp only [artifactRow, rowV, hk₁, hk₂, kindV, kindIndex, KindView.reloc]
    · obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁, g₁, j₁, l₁⟩ := k₁
      obtain ⟨a₂, b₂, c₂, d₂, e₂, f₂, g₂, j₂, l₂⟩ := k₂
      simp only [artifactRow, rowV, hk₁, hk₂, kindV, kindIndex, KindView.reloc]
      rw [← a₂, a₁, ← b₂, b₁, ← c₂, c₁, ← d₂, d₁, ← e₂, e₁,
        wireRefResolves_forall2_reloc hDecl f₁ f₂,
        wireRefResolves_forall2_reloc hDecl g₁ g₂,
        hLevel _ _ _ j₁ j₂, hLevel _ _ _ l₁ l₂]
    · obtain ⟨o₁, a₁, b₁⟩ := k₁
      obtain ⟨o₂, a₂, b₂⟩ := k₂
      simp only [artifactRow, rowV, hk₁, hk₂, kindV, kindIndex, KindView.reloc]
      rw [hDecl _ _ _ o₁ o₂, ← a₂, a₁, ← b₂, b₁]
    · obtain ⟨a₁, b₁, c₁, d₁, e₁, o₁, rs₁⟩ := k₁
      obtain ⟨a₂, b₂, c₂, d₂, e₂, o₂, rs₂⟩ := k₂
      simp only [artifactRow, rowV, hk₁, hk₂, kindV, kindIndex, KindView.reloc,
        List.map_map, Function.comp_def, ruleV]
      rw [← a₂, a₁, ← b₂, b₁, ← c₂, c₁, ← d₂, d₁, ← e₂, e₁, hDecl _ _ _ o₁ o₂]
      congr 1
      simpa only [List.map_map, Function.comp_def] using
        payloadRuleRead_forall2_reloc hDecl hTerm rs₁ rs₂
    · simp only [artifactRow, rowV, hk₁, hk₂, kindV, kindIndex, KindView.reloc]
      exact congrArg KindView.quotient (payloadQuotKindRead_eq k₁ k₂)
  · cases hwi : record.identity <;> rw [hwi] at id₁ id₂
    all_goals cases hi₁ : row₁.identity <;> rw [hi₁] at id₁ <;> try exact id₁.elim
    all_goals cases hi₂ : row₂.identity <;> rw [hi₂] at id₂ <;> try exact id₂.elim
    · simp only [artifactRow, rowV, hi₁, hi₂, Option.map_none]
    · obtain ⟨v₁, hd₁, hr₁⟩ := id₁
      obtain ⟨v₂, hd₂, hr₂⟩ := id₂
      simp only [artifactRow, rowV, hi₁, hi₂]
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) =
        some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref _))))
      rw [hd₁, hd₂]
      simp only [identityV, identityIndex, IdentityView.reloc, hTerm _ _ _ hr₁ hr₂]
    · obtain ⟨r₁, hd₁, hf₁⟩ := id₁
      obtain ⟨r₂, hd₂, hf₂⟩ := id₂
      simp only [artifactRow, rowV, hi₁, hi₂]
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) =
        some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref _))))
      rw [hd₁, hd₂]
      simp only [identityV, identityIndex, IdentityView.reloc, ← hf₂, hf₁]
    · obtain ⟨p₁, i₁, cs₁, a₁, n₁, r₁, rf₁, u₁, hd₁, hp₁, hi₁', hn₁, hr₁, hrf₁, hu₁, hcs₁, ha₁⟩ := id₁
      obtain ⟨p₂, i₂, cs₂, a₂, n₂, r₂, rf₂, u₂, hd₂, hp₂, hi₂', hn₂, hr₂, hrf₂, hu₂, hcs₂, ha₂⟩ := id₂
      simp only [artifactRow, rowV, hi₁, hi₂]
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) =
        some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref _))))
      rw [hd₁, hd₂]
      simp only [identityV, identityIndex, IdentityView.reloc]
      rw [← hp₂, hp₁, ← hi₂', hi₁', ← hn₂, hn₁, ← hr₂, hr₁, ← hrf₂, hrf₁, ← hu₂, hu₁,
        wireRefResolves_forall2_reloc hDecl hcs₁ hcs₂,
        wireRefResolves_forall2_reloc hDecl ha₁ ha₂]
    · obtain ⟨o₁, p₁, f₁, u₁, hd₁, ho₁, hp₁, hf₁, hu₁⟩ := id₁
      obtain ⟨o₂, p₂, f₂, u₂, hd₂, ho₂, hp₂, hf₂, hu₂⟩ := id₂
      simp only [artifactRow, rowV, hi₁, hi₂]
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) =
        some (IdentityView.reloc ρ (identityIndex (identityV (alloc.sync.Arc.deref _))))
      rw [hd₁, hd₂]
      simp only [identityV, identityIndex, IdentityView.reloc]
      rw [hDecl _ _ _ ho₁ ho₂, ← hp₂, hp₁, ← hf₂, hf₁, ← hu₂, hu₁]

/-- Full `RowPlaced` between two receivers reading the same decoded `PayloadRec`. -/
theorem read_payload_row_placed {a b : Cells Nat} {ρ : Reloc}
    {rows₁ rows₂ : parse.artifact.arena.Rows}
    {imports₁ imports₂ : Slice parse.artifact.InstalledRows}
    {record : PayloadRec} {row₁ row₂ : env.Decl}
    (hName : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Names wire k₁ →
      WireRefResolves rows₂ imports₂ .Names wire k₂ →
      k₂.val = ρ.name k₁.val)
    (hDecl : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Declarations wire k₁ →
      WireRefResolves rows₂ imports₂ .Declarations wire k₂ →
      k₂.val = ρ.decl k₁.val)
    (hLevel : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Levels wire k₁ →
      WireRefResolves rows₂ imports₂ .Levels wire k₂ →
      k₂.val = ρ.level k₁.val)
    (hTerm : ∀ wire k₁ k₂,
      WireRefResolves rows₁ imports₁ .Terms wire k₁ →
      WireRefResolves rows₂ imports₂ .Terms wire k₂ →
      k₂.val = ρ.node k₁.val)
    (hRowName : row₂.name.val = ρ.decl row₁.name.val)
    (h₁ : PayloadFieldsRead rows₁ imports₁ record row₁)
    (h₂ : PayloadFieldsRead rows₂ imports₂ record row₂)
    (hTrees : ∀ root ∈ RowView.termRoots (artifactRow row₁), TreePlaced a b ρ root)
    (hLevels : ∀ root ∈ RowView.levelRoots (artifactRow row₁), LevelsPlaced a b ρ root) :
    RowPlaced a b ρ (artifactRow row₁) (artifactRow row₂) := by
  obtain ⟨hN, hP, hT, hK, hU, hPa, hId⟩ :=
    read_payload_row_fields hName hDecl hLevel hTerm hRowName h₁ h₂
  exact ⟨hN, hP, hT, hK, hU, hPa, hId, hTrees, hLevels⟩

/-! ### Manifest dependency identities at return -/

/-- An installed registry entry matches a qualified section identity on its module name,
checking toolchain and section digest. -/
def InstalledSectionIdAt (entry : alloc.sync.Arc parse.artifact.Installed) (sid : SectionId) : Prop :=
  strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name) = some sid.moduleName ∧
  digestAtReturn (alloc.sync.Arc.deref entry).toolchain = sid.toolchain ∧
  digestAtReturn (alloc.sync.Arc.deref entry).hash = sid.digest

private theorem digest_eq_of_toArray {d : Digest} {raw : Array U8 32#usize}
    (h : d.toArray = (raw.val.map fun b => UInt8.ofNat b.val).toArray) :
    digestAtReturn raw = d :=
  Vector.mk_eq.mpr h.symm

private theorem digest_roundtrip_arg (arg : ModuleArg) {raw : parse.artifact.Module}
    (h : arg.AtABI raw) : digestAtReturn raw.toolchain = arg.toolchain := by
  obtain ⟨_, _, _, rfl⟩ := h
  apply Vector.mk_eq.mpr
  apply _root_.Array.ext'
  simp only [ModuleArg.abi, abiDigest, Aeneas.Std.Array.from_val, List.map_map]
  conv_rhs => rw [← List.map_id arg.toolchain.toArray.toList]
  exact List.map_congr_left (fun byte _ => show UInt8.ofNat byte.toNat = byte from UInt8.ofNat_toNat)

private theorem forall₂_installedSectionId_of_directRef {toolchain : Array U8 32#usize}
    {mToolchain : Digest}
    (hTool : mToolchain.toArray = (toolchain.val.map fun b => UInt8.ofNat b.val).toArray)
    {entries : List (alloc.sync.Arc parse.artifact.Installed)} {refs : List (String × Digest)}
    (hRefs : List.Forall₂ DirectRefAt entries refs)
    (hTools : ∀ e ∈ entries, (alloc.sync.Arc.deref e).toolchain = toolchain) :
    List.Forall₂ InstalledSectionIdAt entries (refs.map fun d => ⟨d.1, mToolchain, d.2⟩) := by
  induction hRefs with
  | nil => exact .nil
  | cons hHead _ ih =>
    refine .cons ?_ (ih fun e he => hTools e (List.mem_cons_of_mem _ he))
    obtain ⟨hName, hHash⟩ := hHead
    refine ⟨hName, ?_, digest_eq_of_toArray hHash⟩
    rw [hTools _ (List.mem_cons_self ..)]
    exact digest_eq_of_toArray hTool

private theorem decodeSection_manifest_eq {bs : WireBytes} {records : SectionRecords}
    {m : Manifest} {rest : WireBytes}
    (hDec : decodeSection bs = some records)
    (hMan : reads (do
      let hd ← readManifestPrefix
      let sparse ← readVec 36 readDependency
      pure { hd with sparse := sparse }) bs m rest) :
    records.manifest = m := by
  unfold decodeSection at hDec
  simp only [reads, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hMan hDec
  cases hPref : readManifestPrefix bs with
  | none => simp [hPref] at hMan
  | some p =>
    obtain ⟨hd, r₁⟩ := p
    cases hSp : readVec 36 readDependency r₁ with
    | none => simp [hPref, hSp] at hMan
    | some q =>
      obtain ⟨sp, r₂⟩ := q
      have hmEq : ({ hd with sparse := sp } : Manifest) = m :=
        (by simpa [hPref, hSp] using hMan : ({ hd with sparse := sp } : Manifest) = m ∧ r₂ = rest).1
      rw [← hmEq]
      simp only [hPref, hSp, Option.bind_some] at hDec
      cases hN : readVec 1 readName r₂ with
      | none => simp [hN] at hDec
      | some pN =>
        simp only [hN, Option.bind_some] at hDec
        cases hL : readVec 1 readLevel pN.2 with
        | none => simp [hL] at hDec
        | some pL =>
          simp only [hL, Option.bind_some] at hDec
          cases hD : readVec 37 (readDirBlock hd.tag) pL.2 with
          | none => simp [hD] at hDec
          | some pD =>
            simp only [hD, Option.bind_some] at hDec
            cases hT : readVec 1 readTerm pD.2 with
            | none => simp [hT] at hDec
            | some pT =>
              simp only [hT, Option.bind_some] at hDec
              cases hP : readMany (pD.1.map fun d => d.members.length).sum readPayload pT.2 with
              | none => simp [hP] at hDec
              | some pP =>
                simp only [hP, Option.bind_some, guard, Option.bind_eq_some_iff] at hDec
                obtain ⟨_, _, hEq⟩ := hDec
                cases hEq
                rfl

/-- At every returning commit (`WriterAt`), the independently decoded manifest's toolchain
equals `arg.toolchain`, its qualified direct dependency list matches the resolved direct
imports entry by entry, and its qualified sparse dependency list matches the encoded sparse
registry slice (with toolchain agreement whenever the sparse entries share the module's
toolchain). -/
theorem WriterAt.manifest_dependencies_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {prod : Product p}
    (w : WriterAt I prod) :
    w.records.manifest.toolchain = prod.value.arg.toolchain ∧
    List.Forall₂ InstalledSectionIdAt w.bind.imports.modules.val
      (w.records.manifest.direct.map fun d => ⟨d.1, w.records.manifest.toolchain, d.2⟩) ∧
    ∃ sparse : Slice (alloc.sync.Arc parse.artifact.Installed),
      List.Forall₂ DirectRefAt sparse.val w.records.manifest.sparse ∧
      (∀ e ∈ sparse.val, ∃ dep,
        parse.views.Input.artifact_imports w.bind.closed w.module.index dep = Result.ok true ∧
        moduleMapGet w.bind.closed.views.artifacts dep = Result.ok (some e)) ∧
      ((∀ e ∈ sparse.val, (alloc.sync.Arc.deref e).toolchain = w.module.toolchain) →
        List.Forall₂ InstalledSectionIdAt sparse.val
          (w.records.manifest.sparse.map fun d => ⟨d.1, w.records.manifest.toolchain, d.2⟩)) := by
  obtain ⟨hTool, hDirect, _, _, sparse, _, hSparse, hSpClos⟩ := w.dependencies
  have hToolEq : w.records.manifest.toolchain = prod.value.arg.toolchain :=
    (digest_eq_of_toArray hTool).symm.trans (digest_roundtrip_arg prod.value.arg w.argument)
  have hDirectTools : ∀ e ∈ w.bind.imports.modules.val,
      (alloc.sync.Arc.deref e).toolchain = w.module.toolchain := by
    have hImp := w.bind.direct_imports_at.2
    intro e he
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp he
    have hLen := hImp.length_eq
    have hAt := (List.forall₂_iff_get.mp hImp).2 i (hLen ▸ hi) hi
    simp only [List.get_eq_getElem, hEq] at hAt
    exact hAt.2.2
  refine ⟨hToolEq, ?_, sparse, hSparse, hSpClos, fun hSpTools =>
    forall₂_installedSectionId_of_directRef hTool hSparse hSpTools⟩
  have hDirect' : List.Forall₂ DirectRefAt w.bind.imports.modules.val w.records.manifest.direct := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using hDirect
  exact forall₂_installedSectionId_of_directRef hTool hDirect' hDirectTools

/-- At every returning import (`ReceiverLocalAt`), the independently decoded manifest's
toolchain equals `arg.toolchain`, its qualified direct dependency list matches the resolved
direct imports entry by entry, and its qualified sparse dependency list matches the
event-resolved sparse registry entries entry by entry. -/
theorem ReceiverLocalAt.manifest_dependencies_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) :
    l.records.manifest.toolchain = a.value.arg.toolchain ∧
    List.Forall₂ InstalledSectionIdAt l.bind.imports.modules.val
      (l.records.manifest.direct.map fun d => ⟨d.1, l.records.manifest.toolchain, d.2⟩) ∧
    ∃ refs : List SparseRef,
      List.Forall₂ (fun dep (sid : SectionId) =>
        SparseRefAt l.bind.opened l.module.index l.module.toolchain dep ∧
        (∃ spelling, strToUTF8? spelling = some sid.moduleName ∧
          parse.views.Input.native_module_index l.bind.opened spelling = Result.ok (some dep.2.1)) ∧
        digestAtReturn (alloc.sync.Arc.deref dep.2.2).toolchain = sid.toolchain ∧
        digestAtReturn (alloc.sync.Arc.deref dep.2.2).hash = sid.digest)
        refs (l.records.manifest.sparse.map fun d =>
          (⟨d.1, l.records.manifest.toolchain, d.2⟩ : SectionId)) := by
  obtain ⟨m, refs, hManRead, _, hTool, _, hDirect, hSparse, _, _, hRefsAt⟩ := l.bind.manifest_fields
  have hDec' : decodeSection ((abiBytes a.value.bytes l.fits).val.map fun b => UInt8.ofNat b.val) =
      some l.records := by
    simpa only [abiBytes_roundtrip] using l.decoded
  have hManEq : l.records.manifest = m := decodeSection_manifest_eq hDec' hManRead
  rw [hManEq]
  have hToolEq : m.toolchain = a.value.arg.toolchain :=
    (digest_eq_of_toArray hTool).symm.trans (digest_roundtrip_arg a.value.arg l.argument)
  have hDirectTools : ∀ e ∈ l.bind.imports.modules.val,
      (alloc.sync.Arc.deref e).toolchain = l.module.toolchain := by
    have hImp := (resolve_imports_at l.bind.resolve).2
    intro e he
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp he
    have hLen := hImp.length_eq
    have hAt := (List.forall₂_iff_get.mp hImp).2 i (hLen ▸ hi) hi
    simp only [List.get_eq_getElem, hEq] at hAt
    exact hAt.2.2
  refine ⟨hToolEq, ?_, refs, ?_⟩
  · have hDirect' : List.Forall₂ DirectRefAt l.bind.imports.modules.val m.direct := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using hDirect
    exact forall₂_installedSectionId_of_directRef hTool hDirect' hDirectTools
  · rw [hSparse, List.map_map]
    clear * - hTool hRefsAt
    induction refs with
    | nil => exact .nil
    | cons dep rest ih =>
      have hDep := hRefsAt dep (List.mem_cons_self ..)
      refine .cons ⟨hDep, ?_⟩ (ih fun r hr => hRefsAt r (List.mem_cons_of_mem _ hr))
      obtain ⟨spelling, hSpUtf, hIdx, _, _, hDepTool, hDepHash⟩ := hDep
      refine ⟨⟨spelling, hSpUtf, hIdx⟩, ?_, digest_eq_of_toArray hDepHash⟩
      rw [hDepTool]
      exact digest_eq_of_toArray hTool

/-- When the native-module name lookup uniquely identifies each installed registry entry's
name, every sparse manifest dependency at a returning import satisfies `InstalledSectionIdAt`. -/
theorem ReceiverLocalAt.sparse_installed_section_ids {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch)
    (hNameAt : ∀ i entry spelling,
      moduleMapGet l.bind.opened.views.artifacts i = Result.ok (some entry) →
      parse.views.Input.native_module_index l.bind.opened spelling = Result.ok (some i) →
      alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name = spelling) :
    ∃ refs : List SparseRef,
      List.Forall₂ (fun dep sid =>
        SparseRefAt l.bind.opened l.module.index l.module.toolchain dep ∧
        InstalledSectionIdAt dep.2.2 sid)
        refs (l.records.manifest.sparse.map fun d => ⟨d.1, l.records.manifest.toolchain, d.2⟩) := by
  obtain ⟨_, _, refs, hSparse⟩ := l.manifest_dependencies_at_return
  refine ⟨refs, hSparse.imp fun dep sid h => ?_⟩
  obtain ⟨hDep, ⟨spelling, hUtf, hIdx⟩, hTool, hHash⟩ := h
  have ⟨_, _, _, _, hReg, _, _⟩ := hDep
  exact ⟨hDep, ⟨(hNameAt _ _ _ hReg hIdx).symm ▸ hUtf, hTool, hHash⟩⟩

end Layered.Check.ModuleCodec
