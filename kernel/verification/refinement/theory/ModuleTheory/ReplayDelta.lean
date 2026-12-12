module

public import SessionTheory.SigsEmb

/-! # Transport of environment extensions along head renamings -/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Metalean

namespace Layered.Check

/-- Pure data representation of a finite sequence of logical entries (`Entry`) extending a base
signature `ζ₀` to `ζ₁` (covering safe axioms, definitions, opaques, quotients, and inductive blocks
in a replayed module section; no `Prop`-valued fields). -/
inductive DeltaEntries : Sigs → Sigs → Type where
  | nil {ζ : Sigs} : DeltaEntries ζ ζ
  | snoc {ζ₀ ζ₁ : Sigs} {sig : Sig} :
      DeltaEntries ζ₀ ζ₁ → Entry ζ₁ sig → DeltaEntries ζ₀ (ζ₁.snoc sig)

/-- Apply a `DeltaEntries` sequence on top of a base environment `E₀ : Env ζ₀`. -/
def DeltaEntries.apply {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) : DeltaEntries ζ₀ ζ₁ → Env ζ₁
  | .nil => E₀
  | .snoc δ e => (δ.apply E₀).snoc e

/-- Canonical signature-prefix morphism `ζ₀ ⟶ ζ₁` witnessing that `δ.apply E₀` extends `E₀`. -/
def DeltaEntries.prefixSigs {ζ₀ ζ₁ : Sigs} : DeltaEntries ζ₀ ζ₁ → (ζ₀ ⟶ ζ₁)
  | .nil => .refl
  | .snoc δ _ => .step δ.prefixSigs

/-- Canonical environment-prefix morphism `E₀.as ⟶ (δ.apply E₀).as`. -/
def DeltaEntries.prefixEnv {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) :
    (δ : DeltaEntries ζ₀ ζ₁) → (E₀.as ⟶ (δ.apply E₀).as)
  | .nil => .refl
  | .snoc δ _ => .step (δ.prefixEnv E₀)

theorem DeltaEntries.prefixEnv_sigs {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) (δ : DeltaEntries ζ₀ ζ₁) :
    (δ.prefixEnv E₀).sigs = δ.prefixSigs := by
  induction δ with
  | nil => rfl
  | snoc δ e ih =>
    change Sigs.Prefix.step (δ.prefixEnv E₀).sigs = Sigs.Prefix.step δ.prefixSigs
    rw [ih]

/-- Well-formedness predicate for a `DeltaEntries` sequence over `E₀`: every appended entry is
`EntryWF` in the preceding environment. -/
def DeltaWF {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) : DeltaEntries ζ₀ ζ₁ → Prop
  | .nil => True
  | .snoc δ e => DeltaWF E₀ δ ∧ EntryWF (δ.apply E₀) e

theorem DeltaWF.envWF {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {δ : DeltaEntries ζ₀ ζ₁}
    (hE₀ : EnvWF E₀) (hδ : DeltaWF E₀ δ) : EnvWF (δ.apply E₀) := by
  induction δ with
  | nil => exact hE₀
  | snoc δ e ih => exact EnvWF.snoc (ih hδ.1) hδ.2

/-- Transport a `DeltaEntries` sequence along an arbitrary head renaming `ρ : HeadRen ζ₀ ζ'`,
producing the replayed delta over `ζ'` together with the extended `HeadRen ζ₁ ζ₁'`. -/
def DeltaEntries.transport {ζ₀ ζ₁ ζ' : Sigs} (ρ : HeadRen ζ₀ ζ') :
    DeltaEntries ζ₀ ζ₁ → Σ ζ₁' : Sigs, DeltaEntries ζ' ζ₁' × HeadRen ζ₁ ζ₁'
  | .nil => ⟨ζ', .nil, ρ⟩
  | .snoc (sig := sig) δ e =>
    let ⟨ζm, δ', ρm⟩ := δ.transport ρ
    ⟨ζm.snoc sig, .snoc δ' (entryMapHead ρm e), ρm.liftSelf sig⟩

/-- Injectivity predicate on an arbitrary head renaming `r : HeadRen ζ₁ ζ₂` (preserved across
`liftSelf`, prefixes, and `DeltaEntries.transport`). -/
def _root_.Metalean.HeadRen.Injective {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) : Prop :=
  ∀ {sig : Sig} {η₁ η₂ : Head ζ₁ sig}, r.apply η₁ = r.apply η₂ → η₁ = η₂

theorem _root_.Metalean.HeadRen.Injective.liftSelf {ζ₁ ζ₂ : Sigs} {r : HeadRen ζ₁ ζ₂}
    (hr : r.Injective) (sig : Sig) : (r.liftSelf sig).Injective := by
  intro sig0 η₁ η₂ h
  cases η₁ <;> cases η₂
  · rfl
  · cases h
  · cases h
  · exact congrArg Head.there (hr (Head.there.inj h))

theorem _root_.Metalean.HeadRen.Injective.ofPrefix {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) : p.toHeadRen.Injective := by
  intro sig η₁ η₂ h
  induction p with
  | refl => exact h
  | step p ih => exact ih (Head.there.inj h)

theorem DeltaEntries.transport_inj {ζ₀ ζ₁ ζ' : Sigs} {ρ : HeadRen ζ₀ ζ'}
    (hInj : ρ.Injective) (δ : DeltaEntries ζ₀ ζ₁) :
    (δ.transport ρ).2.2.Injective := by
  induction δ with
  | nil => exact hInj
  | snoc δ _ ih => exact ih.liftSelf _

/-- Every head in the replayed signature `(δ.transport ρ).1` that is in the image of BOTH
`ρ' := (δ.transport ρ).2.2` and `pre_out := (δ.transport ρ).2.1.prefixEnv E_recv` comes from a
dependency head `η_d : Head ζ₀ sig` in the base signature `ζ₀`. -/
theorem DeltaEntries.transport_fresh {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁)
    {sig : Sig} {η_s : Head ζ₁ sig} {η_r : Head ζ' sig}
    (h : (δ.transport ρ).2.2.apply η_s = η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) :
    ∃ η_d : Head ζ₀ sig, η_s = η_d.map δ.prefixSigs ∧ ρ.apply η_d = η_r := by
  induction δ with
  | nil => exact ⟨η_s, rfl, h⟩
  | snoc δ e ih =>
    cases η_s with
    | here => cases h
    | there η_s' =>
      obtain ⟨η_d, h1, h2⟩ := ih (Head.there.inj h)
      exact ⟨η_d, congrArg Head.there h1, h2⟩

/-- Every head in the replayed signature `(δ.transport ρ).1` is either a pre-existing receiver head
(`η_r.map pre_out.sigs`) or a freshly added section head (`ρ'.apply η_s` with `η_s` outside `ζ₀`). -/
theorem DeltaEntries.transport_head_dichotomy {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig}
    (η : Head (δ.transport ρ).1 sig) :
    (∃ η_r : Head ζ' sig, η = η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) ∨
    (∃ η_s : Head ζ₁ sig, η = (δ.transport ρ).2.2.apply η_s ∧
      ∀ η_d : Head ζ₀ sig, η_s ≠ η_d.map δ.prefixSigs) := by
  induction δ with
  | nil => exact .inl ⟨η, rfl⟩
  | snoc δ e ih =>
    cases η with
    | here =>
      exact .inr ⟨.here, rfl, fun _ hc => by cases hc⟩
    | there η' =>
      rcases ih η' with ⟨η_r, rfl⟩ | ⟨η_s, rfl, hFresh⟩
      · exact .inl ⟨η_r, rfl⟩
      · exact .inr ⟨.there η_s, rfl, fun η_d hc => hFresh η_d (Head.there.inj hc)⟩

private theorem head_position_lt_length {ζ : Sigs} {sig : Sig} (η : Head ζ sig) :
    η.position < ζ.length := by
  induction η with
  | here => simp [Head.position, Sigs.length]
  | there η ih => simp [Head.position, Sigs.length]; omega

private theorem head_position_map_eq {ζ₁ ζ₂ : Sigs} {sig : Sig}
    (p : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) : (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step p ih => exact ih

private theorem sigs_length_le_of_prefix {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) :
    ζ₁.length ≤ ζ₂.length := by
  induction p with
  | refl => exact Nat.le_refl _
  | step p ih => simp [Sigs.length]; omega

/-- Any freshly added head in `(δ.transport ρ).1` (not coming from the receiver `ζ'`) has
`position ≥ ζ'.length`, so it is automatically distinct from the private `PUnit` seed head
(whose position is `< ζ'.length`). -/
theorem DeltaEntries.transport_fresh_position {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig}
    {η : Head (δ.transport ρ).1 sig}
    (hNotRecv : ∀ η_r : Head ζ' sig, η ≠ η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) :
    ζ'.length ≤ η.position := by
  induction δ with
  | nil => exact (hNotRecv η rfl).elim
  | snoc δ e ih =>
    cases η with
    | here =>
      change ζ'.length ≤ (δ.transport ρ).1.length
      exact sigs_length_le_of_prefix ((δ.transport ρ).2.1.prefixEnv E').sigs
    | there η' =>
      exact ih (fun η_r hc => hNotRecv η_r (congrArg Head.there hc))

/-- **Headline Theorem (Non-Order-Preserving Replay Transport via `EnvMap`, `DefeqR.mapHead`,
`TypeEqR.mapHead`, and `RecAllowed` Preservation):**
given ANY well-formed dependency environment `E_dep`, ANY well-formed receiver environment `E_recv`,
an arbitrary (possibly non-order-preserving!) `EnvMap E_dep E_recv ρ` (handling opposite import
orders `A; B` vs `B; A`), and a well-formed section delta `δ : DeltaEntries ζ_dep ζ_src` with
`DeltaWF E_dep δ` (producing `E_src := δ.apply E_dep`), replaying `δ` via `δ.transport ρ` yields:
1. a well-formed receiver delta `δ'` (`DeltaWF E_recv δ'`) producing `E_out := δ'.apply E_recv`
   with `EnvWF E_out` and genuine prefix `pre := δ'.prefixEnv E_recv : E_recv.as ⟶ E_out.as`,
2. an extended `EnvMap E_src E_out ρ'`,
3. **injectivity preservation**: `ρ.Injective → ρ'.Injective`,
4. exact commutation on all dependency heads:
   `∀ {sig} (η : Head ζ_dep sig), ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map pre.sigs`,
5. **`MapsToHeadRen`-general `DefeqR` transport** (`defeqR_mapHead`),
6. **`MapsToHeadRen`-general `TypeEqR` transport** (`typeEqR_mapHead`),
7. **exact `RecAllowed` preservation** (`inductive_recAllowed_mapHead`). -/
theorem replay_delta_envMap_sound {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (hRecvWF : EnvWF E_recv)
    (hMap : EnvMap E_dep E_recv ρ)
    (δ : DeltaEntries ζ_dep ζ_src)
    (hδ : DeltaWF E_dep δ) :
    let res := δ.transport ρ
    let δ' := res.2.1
    let ρ' := res.2.2
    let E_src := δ.apply E_dep
    let E_out := δ'.apply E_recv
    DeltaWF E_recv δ' ∧
    EnvWF E_out ∧
    EnvMap E_src E_out ρ' ∧
    (ρ.Injective → ρ'.Injective) ∧
    (∀ {sig : Sig} (η : Head ζ_dep sig),
      ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv E_recv).sigs) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {e₁ e₂ t : Expr ζ_src ℓ n},
        DefeqR E_src K₁ Γ e₁ e₂ t →
        DefeqR E_out K₂ (Γ.mapHead ρ') (e₁.mapHead ρ') (e₂.mapHead ρ') (t.mapHead ρ')) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {A B : Expr ζ_src ℓ n},
        TypeEqR E_src K₁ Γ A B →
        TypeEqR E_out K₂ (Γ.mapHead ρ') (A.mapHead ρ') (B.mapHead ρ')) ∧
    (∀ {ι : IndSig} (η : Head ζ_src (.«inductive» ι)) {ℓ : Nat}
      (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ),
      (E_out.get (ρ'.apply η)).block.RecAllowed ls v ↔
        (E_src.get η).block.RecAllowed ls v) := by
  have hCore :
      let res := δ.transport ρ
      let δ' := res.2.1
      let ρ' := res.2.2
      let E_src := δ.apply E_dep
      let E_out := δ'.apply E_recv
      DeltaWF E_recv δ' ∧
      EnvWF E_out ∧
      EnvMap E_src E_out ρ' ∧
      (∀ {sig : Sig} (η : Head ζ_dep sig),
        ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv E_recv).sigs) := by
    induction δ with
    | nil =>
      exact ⟨trivial, hRecvWF, hMap, fun _ => rfl⟩
    | snoc δ e ih =>
      obtain ⟨hWF', hOutWF, hMap', hComm'⟩ := ih hδ.1
      have hEntry' : EntryWF ((δ.transport ρ).2.1.apply E_recv) (entryMapHead (δ.transport ρ).2.2 e) :=
        entryWF_mapHead hMap' hδ.2
      have hMapSnoc : EnvMap ((δ.apply E_dep).snoc e)
          (((δ.transport ρ).2.1.apply E_recv).snoc (entryMapHead (δ.transport ρ).2.2 e))
          ((δ.transport ρ).2.2.liftSelf _) :=
        EnvMap.snoc hMap' rfl
      refine ⟨⟨hWF', hEntry'⟩, EnvWF.snoc hOutWF hEntry', hMapSnoc, ?_⟩
      intro sig0 η
      have hc := hComm' η
      change ((δ.transport ρ).2.2.apply (η.map δ.prefixSigs)).there =
        ((ρ.apply η).map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs).there
      rw [hc]
  obtain ⟨hWF', hOutWF, hMap', hComm'⟩ := hCore
  refine ⟨hWF', hOutWF, hMap', fun hInj => δ.transport_inj hInj, hComm',
    fun {_ _} hK {_ _ _ _ _ _} hd => defeqR_mapHead hMap' hK hd,
    fun {_ _} hK {_ _ _ _ _} ht => typeEqR_mapHead hMap' hK ht,
    fun η ls v => ?_⟩
  simp [hMap'.get_block]

end Layered.Check
