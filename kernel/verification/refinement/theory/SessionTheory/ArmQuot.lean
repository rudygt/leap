module

public import SessionTheory.QuotSig

/-!
# The arms of quotient records

Theory paper T18 (`Quot`) and T19 (`Quot.mk`, `Quot.lift`, `Quot.ind`).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### Universe instances of a quotient head's type -/

theorem quotHeadSpec_instL {ζ : Sigs} {ℓ ℓ' : Nat} (E : Env ζ) (η : Head ζ .quot) (kq : KQuotKind)
    (ls : List (Level ℓ)) (σ : Param ℓ → Level ℓ') {Hs : HeadSpec ζ ℓ}
    (h : quotHeadSpec E η kq ls = some Hs) :
    quotHeadSpec E η kq (ls.map (·{σ})) = some (Hs.instL σ) := by
  cases kq <;> rcases ls with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp only [quotHeadSpec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [quotHeadSpec, HeadSpec.instL]

/-- From the conversion at the record's own universe parameters, the conversion at every
universe instance (the premise `hHeadTy` of `rowReads_new_quot`). -/
theorem quotHeadTy {ζ : Sigs} {E : Env ζ} {η : Head ζ .quot} {kq : KQuotKind} {n : Nat}
    {Hs₀ : HeadSpec ζ n} {A : Expr ζ n 0}
    (hH : quotHeadSpec E η kq ((List.finRange n).map Level.param) = some Hs₀)
    (hc : E[.nil] ⊢ A ≡ Hs₀.type typ) {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = n) :
    ∃ Hs : HeadSpec ζ ℓ, quotHeadSpec E η kq ls = some Hs ∧
      E[.nil] ⊢ Hs.type ≡ A{fun i : Param n => ls[i.val]'(by have := i.isLt; omega)} typ := by
  let σ : Param n → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
  have hls : ((List.finRange n).map Level.param).map (·{σ}) = ls := by
    apply List.ext_getElem (by simp [hlen])
    intro i h₁ h₂
    simp [σ]
  refine ⟨Hs₀.instL σ, hls ▸ quotHeadSpec_instL E η kq _ σ hH, ?_⟩
  rw [HeadSpec.type_instL]
  simpa using TypeEqR.instLevel σ hc.symm


theorem quotTySpec_type {ζ : Sigs} {ℓ : Nat} (η : Head ζ .quot) (pu : Level ℓ) :
    (quotTySpec η pu).type = quotTypeA pu := rfl

/-! ### Rows of the predecessor cut -/

/-- An old row and a new row have different names. -/
theorem name_fresh {h : Cut H} {q : RecordView H} (hwf : CutWF index (h.snoc q))
    {r r' : PlacedRow H} (hr : r ∈ h.rows index) (hr' : r' ∈ q.placed index) : r.name ≠ r'.name := by
  intro he
  have hn := hwf.names
  rw [rows_snoc, List.map_append] at hn
  have h' : r'.name ∈ (q.placed index).map (·.name) := List.mem_map_of_mem hr'
  rw [← he] at h'
  exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem hr) h'

/-- A role the old rows bind only at rows named like a new row is bound nowhere in `W₀`. -/
theorem role_fresh {W₀ : TWorld} {h : Cut H} {q : RecordView H} (hcat : CatOK index h W₀)
    (hwf : CutWF index (h.snoc q)) {rc : RoleCoord (ζ := W₀.ζ)} {r' : PlacedRow H}
    (hr' : r' ∈ q.placed index)
    (hq : ∀ r ∈ h.rows index, W₀.coord r.occ = some rc → r.name = r'.name) :
    ∀ o, W₀.coord o ≠ some rc := by
  intro o ho
  obtain ⟨r, hr, -, rfl⟩ := (mem_safeOccs index).mp ((hcat.dom o).mp ⟨rc, ho⟩)
  exact name_fresh index hwf hr hr' (hq r hr ho)

/-- A safe row of `h` with a fixed spelling as its name supports that spelling, in the public and
the checker table at any cells. -/
theorem support_of_row {W : TWorld} {h : Cut H} (hcat : CatOK index h W)
    (hnd : ((h.rows index).map (·.name)).Nodup) {sp : Lean.Name} (hsp : sp ∈ fixedSpellings)
    {r : PlacedRow H} (hr : r ∈ h.rows index) (hn : r.name = sp) (hs : r.safeRecord = true)
    (c : Cells H) :
    (W.pub index h c).support sp = some r.occ ∧ (W.chk index h c).support sp = some r.occ ∧
      ∃ rc, W.coord r.occ = some rc := by
  obtain ⟨rc, hrc⟩ := (hcat.dom r.occ).mpr ((mem_safeOccs index).mpr ⟨r, hr, hs, rfl⟩)
  have hp : (W.pub index h c).support sp = some r.occ := by
    simp only [TWorld.pub, supportAt, hsp, ↓reduceIte]
    exact (atName_named index hnd).mpr ⟨r, hr, hn, rfl⟩
  refine ⟨hp, ?_, rc, hrc⟩
  change onCoordinates W.coord ((W.pub index h c).support sp) = some r.occ
  rw [hp]
  simp [onCoordinates, hrc]

/-- A slot denoting the name of a row of `h` resolves to that row's placement in the public table. -/
theorem resolve_of_row {W : TWorld} {h : Cut H} (hnd : ((h.rows index).map (·.name)).Nodup)
    {c : Cells H} {s : H} {nm : Lean.Name} (hs : NameDenotes index c.key s nm)
    {r : PlacedRow H} (hr : r ∈ h.rows index) (hn : r.name = nm) :
    (W.pub index h c).resolve s = some r.occ := by
  simp only [TWorld.pub, resolveAt, (decodeName_eq_some index).mpr hs, Option.bind_some]
  exact (atName_named index hnd).mpr ⟨r, hr, hn, rfl⟩

/-! ### T18 -/

/-- T18: the arm of a `Quot` record. -/
theorem arm_quot_type {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    {sig : SignatureView H} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .quotient sig .type) (hev : QuotEvidence index h q sig .type) :
    ArmGoal index fullInd D h q hh := by
  have hshape' := hwf.shape
  simp only [RecordShape, hsafe, hsub] at hshape'
  obtain ⟨hshape, hqn⟩ := hshape'
  obtain ⟨r, nm, hrows, hrn, hrp, hrt, hrsafe, hrk, hnm, hplaced⟩ :=
    single_row index hwf.cells hshape
  have hnmQ : nm = `Quot := nameDenotes_det index hnm hqn
  obtain ⟨hR₀, hE₀, hcat₀, hL₀⟩ := hD h hh
  have hS₀ := hSall h hh
  have hnd₀ := names_pred index hwf.names
  obtain ⟨⟨quot, mk, eq, u, v, z, hraw, hz, ⟨pu, hps, hu⟩, -, -, -⟩, ⟨rE, hrE, hrEn, hrEs⟩, -, -⟩ :=
    hev
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  have hr : (⟨nm, occ, r, q.after, q.submittedSafe⟩ : PlacedRow H) ∈ q.placed index := by
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hfresh : W₀.coord occ = none := occ_fresh index hcat₀ hwf hr
  -- 1. the head `Eq` is bound to
  obtain ⟨hsupE, hsupEc, rcE, hcoE⟩ :=
    support_of_row index (W := W₀) hcat₀ hnd₀ (by simp [fixedSpellings]) hrE hrEn hrEs q.before
  obtain ⟨ηEq, rfl, hblk⟩ := (hS₀.reserved q.before).eq rE.occ rcE hsupEc hcoE
  -- no quotient head yet
  have hnoQ : ∀ η : Head W₀.ζ .quot, False := by
    intro η
    obtain ⟨o, ho⟩ := hcat₀.roles .quot η
    exact role_fresh index hcat₀ hwf hr
      (fun r' hr' hc => ((hS₀.quotName r' η hr').1 hc).trans hnmQ.symm) o ho
  -- 2. the reading
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk hps hraw
  subst hrp hrt hrk hps
  have hX := quotType_reads index (E := W₀.E) (K := .all) (B := W₀.pub index h q.before) hraw hz hu
  have hXc := quotType_reads index (E := W₀.E) (K := .all) (B := W₀.chk index h q.before) hraw hz hu
  have hTy := quotTypeA_typed (E := W₀.E) (ℓ := 1) (.param 0)
  have hTR := typedRead_of_raw index hraw hX.1 hTy
  -- 3. the world
  let W₁ := W₀.snoc (.quot ηEq) occ (.quotTy .here) rfl
  have hB := snoc_extends W₀ (.quot ηEq) occ (.quotTy .here) rfl hfresh
  have hE₁ : EnvWF W₁.E := EnvWF.snoc hE₀ (EntryWF.quot hblk)
  obtain ⟨hrd, hpt⟩ := new_reading index hB hwf.cells hTR hXc.2
  have hTy₁ := quotTypeA_typed (E := W₁.E) (ℓ := 1) (.param 0)
  have hspec := quotTySpec_type (ζ := W₁.ζ) (ℓ := 1) .here (.param 0)
  have hconv : W₁.E[.nil] ⊢ quotTypeA (ℓ := 1) (.param 0) ≡
      (quotTySpec (ℓ := 1) .here (.param 0)).type typ := by
    exact hspec ▸ IsType.typeEq ⟨_, hTy₁⟩
  have hmap : (quotTypeA (ζ := W₀.ζ) (ℓ := 1) (.param 0)).map
      (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs = quotTypeA (.param 0) := rfl
  have hnew_name : ∀ r' ∈ q.placed index, r'.name = `Quot := by
    intro r' hr'
    rw [hplaced, List.mem_singleton] at hr'
    subst hr'; exact hnmQ
  have hadded : ∀ p ∈ [(occ, (RoleCoord.quotTy Head.here : RoleCoord (ζ := W₁.ζ)))],
      ∃ r' ∈ q.placed index, r'.occ = p.1 := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨_, hr, rfl⟩
  have hreflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁,
      W₁.indDecor (η.map (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map (Env.Prefix.step .refl) := by
    intro ι η d₁ hd
    change W₁.indDecor (.there η) = some d₁ at hd
    rw [TWorld.snoc_indDecor_there W₀ (.quot ηEq) occ (.quotTy .here) rfl η] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨d₀, hd₀, rfl⟩
  have hco : W₁.coord occ = some (.quotTy .here) := by simp [W₁, TWorld.snoc]
  refine armGoal_of index hh hnew hR₀ (W₁ := W₁) ?_ hE₁ ?_ ?_ ?_
  · -- the step
    simp only [StepT, hsafe, hsub]
    exact ⟨List.nodup_singleton pu, ηEq, rE.occ, quotTypeA (.param 0), _, quotTySpec .here (.param 0),
      hsupE, hcoE, hblk, hTR, rfl, rfl, HEq.rfl, hmap ▸ hconv, hmap ▸ hTy₁, Env.Prefix.step .refl, hB⟩
  · -- T13
    refine catOK_step index hcat₀ hB ?_ ?_ (fun η d₁ hd => hreflect η d₁ hd)
    · intro o
      rw [hplaced]
      simp only [List.mem_singleton, exists_eq_left, hsafe, true_and]
      constructor
      · rintro rfl; rfl
      · intro h; exact h
    · intro sig η
      cases η with
      | here => exact .inr ⟨occ, hco⟩
      | there η₀ => exact .inl ⟨η₀, rfl⟩
  · -- T14
    refine ledger_step index hh hL₀ hnew hB ?_ ?_
    · intro a ha
      rw [newAxioms_single index hplaced hsafe] at ha
      cases ha
    · intro nl η
      cases η with
      | there η₀ => exact .inl ⟨η₀, rfl⟩
  · -- T10
    refine cutSem_step index hwf hE₀ hE₁ hcat₀ hB hS₀ ?_ (fun η d₁ hd => hreflect η d₁ hd)
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro r' hr' _
      rw [hplaced, List.mem_singleton] at hr'
      subst hr'
      refine rowReads_new_quot index (q := "type") (η := .here) (u := _) rfl hco
        ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩ ⟨.type, .inl ⟨rfl, rfl⟩⟩ hrd hpt hTy₁ ?_
      intro ℓ ls hlen qk hqk
      rcases hqk with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact quotHeadTy rfl hconv ls hlen
      all_goals cases h
    · intro p hp ι η s c hc
      rw [List.mem_singleton] at hp; subst hp
      cases hc
    · intro p hp η
      rw [List.mem_singleton] at hp; subst hp
      refine ⟨fun _ => ⟨_, hr, rfl, hnmQ⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> cases h
    · intro η₁ η₂
      cases η₁ with
      | there η₁' => exact (hnoQ η₁').elim
      | here =>
        cases η₂ with
        | there η₂' => exact (hnoQ η₂').elim
        | here => rfl
    · intro ηQ c o ηE hs hcoo
      cases ηQ with
      | there η₀ => exact (hnoQ η₀).elim
      | here =>
        obtain ⟨hs₀, rc₀, h₀, h₁⟩ := chk_support_step index hB hadded hwf
          (fun r' hr' he => by rw [hnew_name r' hr'] at he; exact absurd he (by simp)) hs
        have ho : o = rE.occ := by
          have hp := ((onCoordinates_eq_some).mp hs₀).1
          exact Option.some.inj (hp.symm.trans hsupE)
        subst ho
        rw [hcoE, Option.some.injEq] at h₀
        subst h₀
        rw [hcoo, Option.some.injEq] at h₁
        simp only [RoleCoord.map, RoleCoord.ind.injEq] at h₁
        rw [eq_of_heq h₁.2.1]
        rfl
    · refine reserved_step index hwf hB hS₀ hadded ?_
      intro r' hr' hm
      rw [hnew_name r' hr'] at hm
      simp at hm
    · exact propProj_snoc W₀ (.quot ηEq) occ _ rfl hS₀.propProj


/-! ### T19 -/

theorem expr_map_refl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) : e.map Sigs.Prefix.refl = e :=
  (Expr.functor _ _).map_id_apply _ _

theorem quotRole_entryIndex {ζ : Sigs} (η : Head ζ .quot) (kq : KQuotKind) :
    (quotRole kq η).entryIndex = η.position := by
  cases kq <;> rfl

theorem quotRole_kind {ζ : Sigs} {η : Head ζ .quot} {kq qk : KQuotKind}
    (h : (quotRole kq η = .quotTy η ∧ qk = .type) ∨ (quotRole kq η = .quotMk η ∧ qk = .mk) ∨
      (quotRole kq η = .quotLift η ∧ qk = .lift) ∨ (quotRole kq η = .quotInd η ∧ qk = .ind)) :
    qk = kq := by
  cases kq <;> simp [quotRole] at h <;> exact h

theorem quotRole_self {ζ : Sigs} (η : Head ζ .quot) (kq : KQuotKind) :
    (quotRole kq η = .quotTy η ∧ kq = .type) ∨ (quotRole kq η = .quotMk η ∧ kq = .mk) ∨
      (quotRole kq η = .quotLift η ∧ kq = .lift) ∨ (quotRole kq η = .quotInd η ∧ kq = .ind) := by
  cases kq <;> simp [quotRole]

theorem quotRole_tag {ζ : Sigs} (η : Head ζ .quot) (k : Metalean.Export.QuotKind) :
    (quotTag k = "type" → quotRole (quotKind k) η = .quotTy η) ∧
      (quotTag k = "ctor" → quotRole (quotKind k) η = .quotMk η) ∧
      (quotTag k = "lift" → quotRole (quotKind k) η = .quotLift η) ∧
      (quotTag k = "ind" → quotRole (quotKind k) η = .quotInd η) := by
  cases k <;> simp [quotTag, quotRole, quotKind]

theorem quotRole_ne_ctor {ζ : Sigs} (η : Head ζ .quot) (kq : KQuotKind) {ι : IndSig}
    (η' : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    quotRole kq η ≠ .ctor η' s c := by
  cases kq <;> simp [quotRole]

theorem quotRole_name {ζ : Sigs} (η η' : Head ζ .quot) {k : Metalean.Export.QuotKind}
    (hk : k ≠ .type) :
    (quotRole (quotKind k) η = .quotTy η' → False) ∧
      (quotRole (quotKind k) η = .quotMk η' → quotName k = `Quot.mk) ∧
      (quotRole (quotKind k) η = .quotLift η' → quotName k = `Quot.lift) ∧
      (quotRole (quotKind k) η = .quotInd η' → quotName k = `Quot.ind) := by
  cases k <;> simp_all [quotRole, quotKind, quotName]

/-- The name of a row of `h` bound to a quotient role. -/
theorem quotName_of_role {W : TWorld} {h : Cut H} (hS : CutSem index h W) {r : PlacedRow H}
    (hr : r ∈ h.rows index) {η : Head W.ζ .quot} (k : Metalean.Export.QuotKind)
    (hc : W.coord r.occ = some (quotRole (quotKind k) η)) : r.name = quotName k := by
  have := hS.quotName r η hr
  cases k
  all_goals first
    | exact this.1 hc
    | exact this.2.1 hc
    | exact this.2.2.1 hc
    | exact this.2.2.2 hc

/-- The coordinate of a safe quotient row of `h`, read off its coupling. -/
theorem coord_of_quot_row {W : TWorld} {h : Cut H} (hE : EnvWF W.E) (hS : CutSem index h W)
    {r : PlacedRow H} (hr : r ∈ h.rows index) (hs : r.safeRecord = true) {tag : String}
    (hk : r.row.kind = .quotient tag) :
    ∃ (rc : RoleCoord (ζ := W.ζ)) (η : Head W.ζ .quot), W.coord r.occ = some rc ∧
      (tag = "type" → rc = .quotTy η) ∧ (tag = "ctor" → rc = .quotMk η) ∧
      (tag = "lift" → rc = .quotLift η) ∧ (tag = "ind" → rc = .quotInd η) := by
  obtain ⟨rc, -, -, -, hco, -, -, -, -, -, -, -, -, hq⟩ := hS.rows hE r hr hs
  obtain ⟨η, hη⟩ := hq tag hk
  exact ⟨rc, η, hco, hη⟩

theorem stepT_quot_member {fullInd : Bool} {h : Cut H} {q : RecordView H} {sig : SignatureView H}
    {k : Metalean.Export.QuotKind} {W₀ W₁ : TWorld} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .quotient sig k) (hk : k ≠ .type)
    (hs : StepQuotMember index h q sig (quotKind k) W₀ W₁) : StepT index fullInd h q W₀ W₁ := by
  cases k with
  | type => exact absurd rfl hk
  | _ => simp only [StepT, hsafe, hsub]; exact hs

/-- T19: the arm of a `Quot.mk`, `Quot.lift` or `Quot.ind` record. -/
theorem arm_quot_member {fullInd : Bool} {D : TDiagram H} {h : Cut H} {q : RecordView H}
    (hh : D.inDom h) (hD : ∀ h' hh', CutOKT index fullInd D h' hh')
    (hSall : ∀ h' hh', CutSem index h' (D.world h' hh'))
    (hwf : CutWF index (h.snoc q)) (hnew : ¬ D.inDom (h.snoc q))
    {sig : SignatureView H} {k : Metalean.Export.QuotKind} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .quotient sig k) (hk : k ≠ .type)
    (hev : QuotEvidence index h q sig (quotKind k)) :
    ArmGoal index fullInd D h q hh := by
  have hshape' := hwf.shape
  simp only [RecordShape, hsafe, hsub] at hshape'
  obtain ⟨hshape, hqn⟩ := hshape'
  obtain ⟨r, nm, hrows, hrn, hrp, hrt, hrsafe, hrk, hnm, hplaced⟩ :=
    single_row index hwf.cells hshape
  have hnmQ : nm = quotName k := nameDenotes_det index hnm hqn
  obtain ⟨hR₀, hE₀, hcat₀, hL₀⟩ := hD h hh
  have hS₀ := hSall h hh
  have hnd₀ := names_pred index hwf.names
  have hkq : quotKind k ≠ .type := by cases k <;> simp_all [quotKind]
  obtain ⟨⟨quot, mk, eq, u, v, z, hraw, hz, hparams, hQn, hMn, hEn⟩, ⟨rE, hrE, hrEn, hrEs⟩, hQrow,
    hMrow⟩ := hev
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  have hr : (⟨nm, occ, r, q.after, q.submittedSafe⟩ : PlacedRow H) ∈ q.placed index := by
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hfresh : W₀.coord occ = none := occ_fresh index hcat₀ hwf hr
  -- 1. the `Quot` row and its head
  obtain ⟨rQ, hrQ, hrQn, hrQs, hrQk⟩ := hQrow hkq
  obtain ⟨hsupQ, -, -⟩ :=
    support_of_row index (W := W₀) hcat₀ hnd₀ (by simp [fixedSpellings]) hrQ hrQn hrQs q.before
  obtain ⟨rcQ, ηQ, hcoQ, hηQ, -, -, -⟩ := coord_of_quot_row index hE₀ hS₀ hrQ hrQs hrQk
  have hcoQ' : W₀.coord rQ.occ = some (.quotTy ηQ) := hcoQ.trans (congrArg some (hηQ rfl))
  have hresQ : (W₀.pub index h q.before).resolve quot = some rQ.occ :=
    resolve_of_row index hnd₀ (hQn hkq) hrQ hrQn
  have hresQc := chk_resolve_of_pub index W₀ h q.before hresQ hcoQ'
  have hMk : quotKind k ≠ .mk → ∃ rM ∈ h.rows index, rM.name = `Quot.mk ∧
      (W₀.pub index h q.before).support `Quot.mk = some rM.occ ∧
      W₀.coord rM.occ = some (.quotMk ηQ) := by
    intro hm
    obtain ⟨rM, hrM, hrMn, hrMs, hrMk⟩ := hMrow (by revert hkq hm; cases k <;> simp [quotKind])
    obtain ⟨hsupM, -, -⟩ :=
      support_of_row index (W := W₀) hcat₀ hnd₀ (by simp [fixedSpellings]) hrM hrMn hrMs q.before
    obtain ⟨rcM, ηM, hcoM, -, hηM, -, -⟩ := coord_of_quot_row index hE₀ hS₀ hrM hrMs hrMk
    have := hS₀.quotOne ηM ηQ
    subst this
    exact ⟨rM, hrM, hrMn, hsupM, hcoM.trans (congrArg some (hηM rfl))⟩
  -- 2. the reading
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk hparams hraw
  subst hrp hrt hrk
  have hpkg : ∃ (hnd : rps.Nodup) (A : Expr W₀.ζ rps.length 0) (u₀ : Level rps.length)
      (Hspec : HeadSpec W₀.ζ rps.length),
      quotHeadSpec W₀.E ηQ (quotKind k) ((List.finRange rps.length).map Level.param) = some Hspec ∧
      TypedRead index W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level rps hnd .nil
        (fun _ => none) rty A (.sort u₀) ∧
      ProjTeleOK index W₀.E (W₀.chk index h q.before) q.before.node rty A ∧
      (W₀.E[.nil] ⊢ A ≡ Hspec.type typ) := by
    cases k with
    | type => exact absurd rfl hk
    | ctor =>
      obtain ⟨pu, hps, hu⟩ := hparams
      subst hps
      have hX := quotMk_reads index (K := .all) (B := W₀.pub index h q.before) hraw hz hu hresQ hcoQ'
      have hXc := quotMk_reads index (K := .all) (B := W₀.chk index h q.before) hraw hz hu hresQc hcoQ'
      obtain ⟨Hs, hHs, hc⟩ := quotMk_converts hE₀ ηQ (ℓ := 1) (.param 0)
      obtain ⟨u₀, hA⟩ := hc.left
      exact ⟨List.nodup_singleton pu, _, u₀, Hs, hHs, typedRead_of_raw index hraw hX.1 hA, hXc.2, hc⟩
    | lift =>
      obtain ⟨pu, pv, hps, hne, hu, hv⟩ := hparams
      subst hps
      obtain ⟨-, hsupEc, rcE, hcoE⟩ :=
        support_of_row index (W := W₀) hcat₀ hnd₀ (by simp [fixedSpellings]) hrE hrEn hrEs q.before
      obtain ⟨ηEq, rfl, hblk⟩ := (hS₀.reserved q.before).eq rE.occ _ hsupEc hcoE
      have heq := hS₀.quotEq ηQ q.before rE.occ ηEq hsupEc hcoE
      have hresE := resolve_of_row index (W := W₀) hnd₀ (hEn rfl) hrE hrEn
      have hresEc := chk_resolve_of_pub index W₀ h q.before hresE hcoE
      have hX := quotLift_reads index (K := .all) (B := W₀.pub index h q.before) hne hraw hz hu hv hresQ hcoQ'
        hresE hcoE
      have hXc := quotLift_reads index (K := .all) (B := W₀.chk index h q.before) hne hraw hz hu hv hresQc hcoQ'
        hresEc hcoE
      obtain ⟨Hs, hHs, hc⟩ := quotLift_converts hE₀ ηQ ηEq hblk heq
      obtain ⟨u₀, hA⟩ := hc.left
      exact ⟨by simp [hne], _, u₀, Hs, hHs, typedRead_of_raw index hraw hX.1 hA, hXc.2, hc⟩
    | ind =>
      obtain ⟨pu, hps, hu⟩ := hparams
      subst hps
      obtain ⟨rM, hrM, hrMn, -, hcoM⟩ := hMk (by simp [quotKind])
      have hresM := resolve_of_row index (W := W₀) hnd₀ (hMn rfl) hrM hrMn
      have hresMc := chk_resolve_of_pub index W₀ h q.before hresM hcoM
      have hX := quotInd_reads index (K := .all) (B := W₀.pub index h q.before) hraw hz hu hresQ hcoQ' hresM hcoM
      have hXc := quotInd_reads index (K := .all) (B := W₀.chk index h q.before) hraw hz hu hresQc hcoQ' hresMc
        hcoM
      obtain ⟨Hs, hHs, hc⟩ := quotInd_converts hE₀ ηQ (ℓ := 1) (.param 0)
      obtain ⟨u₀, hA⟩ := hc.left
      exact ⟨List.nodup_singleton pu, _, u₀, Hs, hHs, typedRead_of_raw index hraw hX.1 hA, hXc.2, hc⟩
  obtain ⟨hnd, A, u₀, Hspec, hHspec, hTR, hPT, hconv⟩ := hpkg
  have hA := typedRead_typing_nil index hTR
  -- 3. the world
  have hfreshR : ∀ o, W₀.coord o ≠ some (quotRole (quotKind k) ηQ) :=
    role_fresh index hcat₀ hwf hr
      (fun r' hr' hc => (quotName_of_role index hS₀ hr' k hc).trans hnmQ.symm)
  have hseed : (quotRole (quotKind k) ηQ).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W₀.pre.sigs).position := by
    rw [quotRole_entryIndex]; exact W₀.seedPriv rQ.occ _ hcoQ'
  let W₁ := W₀.bindRole occ (quotRole (quotKind k) ηQ) hfreshR hseed
  have hB := bindRole_extends W₀ occ (quotRole (quotKind k) ηQ) hfreshR hseed hfresh
  obtain ⟨hrd, hpt⟩ := new_reading index hB hwf.cells hTR hPT
  have hrd' : ExprDenotes index W₁.E .all (W₁.chk index (h.snoc q) q.after) q.after.node
      q.after.level rps hnd .nil (fun _ => none) rty A := expr_map_refl A ▸ hrd
  have hpt' : ProjTeleOK index W₁.E (W₁.chk index (h.snoc q) q.after) q.after.node rty A :=
    expr_map_refl A ▸ hpt
  have hco : W₁.coord occ = some (quotRole (quotKind k) ηQ) := by simp [W₁, TWorld.bindRole]
  have hnew_name : ∀ r' ∈ q.placed index, r'.name = quotName k := by
    intro r' hr'
    rw [hplaced, List.mem_singleton] at hr'
    subst hr'; exact hnmQ
  have hadded : ∀ p ∈ [(occ, quotRole (quotKind k) ηQ)], ∃ r' ∈ q.placed index, r'.occ = p.1 := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨_, hr, rfl⟩
  have hreflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁,
      W₁.indDecor (η.map (Env.Prefix.refl (E := W₀.E)).sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map .refl :=
    fun η d₁ hd => ⟨d₁, hd, (indBlockDecor_map_refl d₁).symm⟩
  have hnotEq : ∀ r' ∈ q.placed index, r'.name ≠ `Eq := by
    intro r' hr' he
    rw [hnew_name r' hr'] at he
    cases k <;> simp [quotName] at he
  have hstepM : StepQuotMember index h q ⟨sn, rps, rty⟩ (quotKind k) W₀ W₁ := by
    refine ⟨hnd, ηQ, rQ.occ, A, u₀, Hspec, hsupQ, hcoQ', fun hm => ?_, hHspec, hTR, hconv, rfl,
      HEq.rfl, .refl, ?_⟩
    · obtain ⟨rM, -, -, hs, hc⟩ := hMk hm
      exact ⟨rM.occ, hs, hc⟩
    · convert hB using 4
      exact Prod.ext rfl (roleCoord_map_refl _)
  refine armGoal_of index hh hnew hR₀ (W₁ := W₁) (stepT_quot_member index hsafe hsub hk hstepM) hE₀
    ?_ ?_ ?_
  · -- T13
    refine catOK_step index hcat₀ hB ?_ ?_ (fun η d₁ hd => hreflect η d₁ hd)
    · intro o
      rw [hplaced]
      simp only [List.mem_singleton, exists_eq_left, hsafe, true_and]
      constructor
      · rintro rfl; rfl
      · intro h; exact h
    · intro sig η
      exact .inl ⟨η, rfl⟩
  · -- T14
    refine ledger_step index hh hL₀ hnew hB ?_ ?_
    · intro a ha
      rw [newAxioms_single index hplaced hsafe] at ha
      cases ha
    · intro nl η
      exact .inl ⟨η, rfl⟩
  · -- T10
    refine cutSem_step index hwf hE₀ hE₀ hcat₀ hB hS₀ ?_ (fun η d₁ hd => hreflect η d₁ hd)
      ?_ ?_ hS₀.quotOne ?_ ?_ hS₀.propProj
    · intro r' hr' _
      rw [hplaced, List.mem_singleton] at hr'
      subst hr'
      refine rowReads_new_quot index (q := quotTag k) (η := ηQ) (u := u₀) rfl hco (quotRole_tag ηQ k)
        ⟨quotKind k, quotRole_self ηQ (quotKind k)⟩ hrd' hpt' hA ?_
      intro ℓ ls hlen qk hqk
      obtain rfl := quotRole_kind hqk
      exact quotHeadTy hHspec hconv ls hlen
    · intro p hp ι η s c hc
      rw [List.mem_singleton] at hp; subst hp
      exact absurd hc (quotRole_ne_ctor ηQ (quotKind k) η s c)
    · intro p hp η
      rw [List.mem_singleton] at hp; subst hp
      obtain ⟨h1, h2, h3, h4⟩ := quotRole_name ηQ η hk
      exact ⟨fun e => (h1 e).elim, fun e => ⟨_, hr, rfl, hnmQ.trans (h2 e)⟩,
        fun e => ⟨_, hr, rfl, hnmQ.trans (h3 e)⟩, fun e => ⟨_, hr, rfl, hnmQ.trans (h4 e)⟩⟩
    · exact quotEq_step index hwf hB hadded (fun η₁ => ⟨η₁, rfl⟩) hnotEq hS₀.quotEq
    · refine reserved_step index hwf hB hS₀ hadded ?_
      intro r' hr' hm
      rw [hnew_name r' hr'] at hm
      cases k <;> simp [quotName] at hm

end Leap.SessionTheory
