module

public import ModuleTheory.ModuleArms
public import SessionTheory.ArmQuot

/-!
# The quotient arms at home

`QuotEvidenceAt` is the captured evidence of a quotient submission at home. The handles its routed
prerequisites returned resolve at the capture of its submitted signature to the captured
occurrences, the handles its submitted type mentions resolve to the same occurrences, its submitted
type is cell for cell the canonical signature of its kind over those handles and its own universe
parameters, and in every coupled world of the predecessor the captured Eq is the canonical Eq and,
for a member, the captured family and constructor carry the roles of one quotient head over that
Eq. The supplier owes that the operand graph at a routed handle follows its physical key.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The captured evidence of a quotient submission of kind `kind` at home. -/
def QuotEvidenceAt (C : CaptureData Nat) (h : ModuleCut Nat) (q : RecordView Nat)
    (sig : SignatureView Nat) (kind : KQuotKind) : Prop :=
  let o : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let c := capAt id C h o (.submittedSignature 0)
  let qc := C.quotient o
  (kind = .type → qc.family = none ∧ qc.mkRow = none) ∧ (kind = .mk → qc.mkRow = none) ∧
  ∃ (ops : QuotOperands) (quot mk eq u v z : Nat),
    ops.Bind c qc ∧
    (kind ≠ .type → ∀ p, qc.family = some p → resolveAt c quot = some p) ∧
    (kind = .ind → ∀ p, qc.mkRow = some p → resolveAt c mk = some p) ∧
    (kind = .lift → resolveAt c eq = some qc.eqFormer) ∧
    RawAt id c.cells sig.ty (quotSigRaw kind quot mk eq u v z) ∧
    c.cells.level z = some .zero ∧
    (match kind with
     | .lift => ∃ pu pv, sig.params = [pu, pv] ∧ pu ≠ pv ∧
         c.cells.level u = some (.param pu) ∧ c.cells.level v = some (.param pv)
     | _ => ∃ pu, sig.params = [pu] ∧ c.cells.level u = some (.param pu)) ∧
    ∀ W : TWorld, EnvWF W.E → CatOKM h W → CutSemM id C h W →
      ∃ ηEq, eqRole qc W ηEq ∧
        (kind ≠ .type → ∃ family ηQ, qc.family = some family ∧ W.coord family = some (.quotTy ηQ) ∧
          (W.E.get ηQ).eqHead = ηEq ∧
          (kind ≠ .mk → ∃ mkRow, qc.mkRow = some mkRow ∧ W.coord mkRow = some (.quotMk ηQ)))

variable {C : CaptureData Nat}

theorem eqRole_extend {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hB : BindingsExtendT W₀ W₁ ext added)
    {c : QuotCapture} {η : Head W₀.ζ (.inductive Eq.sig)} (h : eqRole c W₀ η) :
    eqRole c W₁ (η.map ext.sigs) :=
  ⟨hB.2.2.2.1 _ _ h.1, hB.2.2.2.1 _ _ h.2.1, by rw [block_map ext, h.2.2]; exact Eq.block_map _⟩

/-- The quotient capture of the one row of a quotient submission. -/
theorem quot_capture {q : RecordView Nat} {nm : Lean.Name} {r : RowView Nat} {tag : String}
    (hplaced : q.placed id = [⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩])
    (hk : r.kind = .quotient tag) (qmatch : QuotCapturesMatch C (q.placed id)) :
    ModuleItem.quotCaptures C (.submitted q) = [C.quotient ⟨q.epoch, q.eventIdx, 0⟩] ∧
      (C.quotient ⟨q.epoch, q.eventIdx, 0⟩).row = ⟨q.epoch, q.eventIdx, 0⟩ ∧
      quotCaptureTag (C.quotient ⟨q.epoch, q.eventIdx, 0⟩).kind = tag := by
  have hr : (⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩ : PlacedRow Nat) ∈ q.placed id := by
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  obtain ⟨hrow, htag⟩ := qmatch _ hr tag hk
  refine ⟨?_, hrow, htag⟩
  change List.filterMap _ (q.placed id) = _
  rw [hplaced]
  simp only [List.filterMap_cons, List.filterMap_nil, hk]

/-- The home arm of a `Quot` record (T18 at captures). -/
theorem home_quot_type {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}
    (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    {sig : SignatureView Nat} (hsafe : q.submittedSafe = true) (hsub : q.submitted = .quotient sig .type)
    (ev : QuotEvidenceAt C h q sig .type) (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  obtain ⟨rows, cellsLe, shape, -, qmatch⟩ := wf.submittedParts
  have hs : SingleRowShape id q sig (· = .quotient (quotTag .type)) := by
    simp only [ModuleRecordShape, hsafe, hsub] at shape; exact shape
  obtain ⟨r, nm, -, hrn, hrp, hrt, -, hrk, -, hplaced⟩ := single_row id cellsLe hs
  obtain ⟨qcaps, qrow, qtag⟩ := quot_capture hplaced hrk qmatch
  have qkind : (C.quotient ⟨q.epoch, q.eventIdx, 0⟩).kind = .type := by
    revert qtag; cases (C.quotient ⟨q.epoch, q.eventIdx, 0⟩).kind <;> decide
  obtain ⟨hfam, -, ops, quot, mk, eq, u, v, z, bind, -, -, -, hraw, hz, ⟨pu, hps, hu⟩, groups⟩ := ev
  obtain ⟨⟨-, wf₀, cat₀, ledger₀⟩, sem₀⟩ := inv.«ok» h hh
  obtain ⟨ηEq, eqR, -⟩ := groups (D.world h hh) wf₀ cat₀ sem₀
  have hblk := eqR.2.2
  obtain ⟨tree, refs⟩ := caps.installed hsafe .signature (.submittedSignature 0) sig.ty
    (by simp [submittedField, hsub])
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk hps hraw
  subst hrp hrt hrk hps
  let W₀ := D.world h hh
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let c := capAt id C h occ (.submittedSignature 0)
  have hX := quotType_reads id (E := W₀.E) (K := .all) (B := TWorld.pubAt W₀ c) hraw hz hu
  have hXc := quotType_reads id (E := W₀.E) (K := .all) (B := TWorld.chkAt W₀ c) hraw hz hu
  have hTy := quotTypeA_typed (E := W₀.E) (ℓ := 1) (.param 0)
  have hTR := typedRead_of_raw id hraw hX.1 hTy
  let entry : Entry W₀.ζ .quot := .quot ηEq
  let W₁ := W₀.snoc entry occ (.quotTy .here) rfl
  let ext : W₀.E.as ⟶ W₁.E.as := Env.Prefix.step .refl
  let row : RowView Nat := ⟨⟨rn, [pu], rty⟩, .quotient (quotTag .type), ru, rp, rid⟩
  have hr : (⟨nm, occ, row, q.after, q.submittedSafe⟩ : PlacedRow Nat) ∈ (ModuleItem.submitted q).rows id := by
    change _ ∈ q.placed id
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  have hB : BindingsExtendT W₀ W₁ ext ([(occ, RoleCoord.quotTy .here)]) :=
    snoc_extends W₀ entry occ (.quotTy .here) rfl (home_occ_free cat₀ rows hr)
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext := by
    intro ι η d₁ hd
    change W₁.indDecor (.there η) = some d₁ at hd
    rw [TWorld.snoc_indDecor_there W₀ entry occ (.quotTy .here) rfl η] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨d₀, hd₀, rfl⟩
  have wf₁ : EnvWF W₁.E := EnvWF.snoc wf₀ (EntryWF.quot hblk)
  have hTy₁ := quotTypeA_typed (E := W₁.E) (ℓ := 1) (.param 0)
  have hconv : W₁.E[.nil] ⊢ quotTypeA (ℓ := 1) (.param 0) ≡
      (quotTySpec (ℓ := 1) .here (.param 0)).type typ :=
    quotTySpec_type (ζ := W₁.ζ) (ℓ := 1) .here (.param 0) ▸ IsType.typeEq ⟨_, hTy₁⟩
  have step : StepM fullInd C h q W₀ W₁ := by
    simp only [StepM, StepRecordAt, hsafe, hsub]
    exact ⟨List.nodup_singleton pu, ηEq, quotTypeA (.param 0), _, quotTySpec .here (.param 0), ops,
      qrow, qkind, (hfam rfl).1, (hfam rfl).2, bind, eqR, hTR, rfl, rfl, HEq.rfl, hconv, hTy₁, ext, hB⟩
  have hco : W₁.coord occ = some (.quotTy .here) := by simp [W₁, TWorld.snoc]
  have itemRows : (ModuleItem.submitted q).rows id = q.placed id := rfl
  have coupled := coupling_home hh fresh hB reflect wf₀ cat₀ sem₀ ledger₀ rows cells
    (fun o => by
      rw [itemRows, hplaced]
      simp only [List.mem_singleton, exists_eq_left, List.filter_cons, hsafe, ↓reduceIte,
        List.filter_nil, List.map_cons, List.map_nil]
      exact eq_comm)
    (fun sig η => by
      cases η with
      | here => exact .inr ⟨occ, hco⟩
      | there η₀ => exact .inl ⟨η₀, rfl⟩)
    (fun wf r' hr' _ => by
      rw [itemRows, hplaced, List.mem_singleton] at hr'
      subst hr'
      obtain ⟨hd, hp⟩ := installed_reads hB reflect
        (source := capAt id C h occ (.submittedSignature 0))
        (target := capAt id C (h.push (.submitted q)) occ (.installed .signature)) tree refs hTR hXc.2
      unfold RowReadsAt
      dsimp only
      refine rowReads_new_quot id (d := row) (q := "type") (η := .here) (u := _) rfl hco
        ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩ ⟨.type, .inl ⟨rfl, rfl⟩⟩ hd hp hTy₁ ?_
      intro ℓ ls hlen qk hqk
      rcases hqk with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact quotHeadTy rfl hconv ls hlen
      all_goals cases h)
    (fun p hp ι η s c hc => by
      rw [List.mem_singleton] at hp; subst hp; cases hc)
    (by
      rw [qcaps]
      intro c' hc'
      rw [List.mem_singleton] at hc'
      subst hc'
      refine ⟨.here, ηEq.map ext.sigs, eqRole_extend hB eqR, rfl, ?_, ?_⟩
      · rw [qrow, qkind]; exact hco
      · rw [qkind]; exact hfam rfl)
    (fun p hp k ηQ hk => by
      rw [List.mem_singleton] at hp; subst hp
      cases k <;> simp only [quotRole, reduceCtorEq] at hk
      refine ⟨_, by rw [qcaps]; exact List.mem_singleton.mpr rfl, qrow, qkind⟩)
    (caps.reserved _ _ _ hB step)
    (fun η d _ hne => by
      cases η with
      | there η₀ => exact absurd rfl (hne η₀))
    (fun a ha => by
      obtain ⟨r', hr', -, hk, -⟩ := mem_axiomsOf.mp ha
      change r' ∈ q.placed id at hr'
      rw [hplaced, List.mem_singleton] at hr'
      subst hr'
      cases hk)
    (fun nl η => by
      cases η with
      | there η₀ => exact .inl ⟨η₀, rfl⟩)
  have former₁ : ∀ {ι} (_η : Head W₁.ζ (.inductive ι)), 0 < ι.nsorts := by
    intro ι η
    cases η with
    | there η₀ => exact inv.former _ hh η₀
  subst home₀
  exact ⟨W₁, home_extend inv baseMono hh atHome fresh hB reflect wf₁ step orgInj₁ coupled former₁⟩

theorem CutWF.quotMatch {h : ModuleCut Nat} (wf : CutWF C h) : QuotCapturesMatch C (h.rows id) := by
  induction wf with
  | fresh => intro r hr; cases hr
  | fileBase _ _ _ m _ _ => exact m
  | thawBase _ heq ih => change QuotCapturesMatch C _; rw [← heq]; exact ih
  | submitted _ _ _ _ _ _ _ m _ _ ih | placedSubmitted _ _ _ _ _ _ _ m _ _ ih
  | replay _ _ _ _ m _ _ ih =>
    intro r hr tag hk
    rcases List.mem_append.mp hr with old | new
    · exact ih r old tag hk
    · exact m r new tag hk

theorem quotRole_kind_inj {ζ : Sigs} {a b : KQuotKind} {η η' : Head ζ .quot}
    (h : ModuleTheory.quotRole a η = ModuleTheory.quotRole b η') : a = b ∧ η = η' := by
  cases a <;> cases b <;> simp_all [ModuleTheory.quotRole]

theorem quotRole_tag' {ζ : Sigs} (η : Head ζ .quot) (k : Metalean.Export.QuotKind) :
    (quotTag k = "type" → ModuleTheory.quotRole (SessionTheory.quotKind k) η = .quotTy η) ∧
      (quotTag k = "ctor" → ModuleTheory.quotRole (SessionTheory.quotKind k) η = .quotMk η) ∧
      (quotTag k = "lift" → ModuleTheory.quotRole (SessionTheory.quotKind k) η = .quotLift η) ∧
      (quotTag k = "ind" → ModuleTheory.quotRole (SessionTheory.quotKind k) η = .quotInd η) := by
  cases k <;> simp [quotTag, ModuleTheory.quotRole, SessionTheory.quotKind]

theorem quotRole_self' {ζ : Sigs} (η : Head ζ .quot) (kq : KQuotKind) :
    (ModuleTheory.quotRole kq η = .quotTy η ∧ kq = .type) ∨ (ModuleTheory.quotRole kq η = .quotMk η ∧ kq = .mk) ∨
      (ModuleTheory.quotRole kq η = .quotLift η ∧ kq = .lift) ∨
      (ModuleTheory.quotRole kq η = .quotInd η ∧ kq = .ind) := by
  cases kq <;> simp [ModuleTheory.quotRole]

theorem quotRole_kind' {ζ : Sigs} {η : Head ζ .quot} {kq qk : KQuotKind}
    (h : (ModuleTheory.quotRole kq η = .quotTy η ∧ qk = .type) ∨
      (ModuleTheory.quotRole kq η = .quotMk η ∧ qk = .mk) ∨
      (ModuleTheory.quotRole kq η = .quotLift η ∧ qk = .lift) ∨
      (ModuleTheory.quotRole kq η = .quotInd η ∧ qk = .ind)) : qk = kq := by
  cases kq <;> simp [ModuleTheory.quotRole] at h <;> exact h

theorem chkAt_resolve {W : TWorld} {c : Capture Nat} {n : Nat} {p : Placement} {rc : RoleCoord (ζ := W.ζ)}
    (hr : resolveAt c n = some p) (hc : W.coord p = some rc) : (TWorld.chkAt W c).resolve n = some p := by
  simp [TWorld.chkAt, TWorld.pubAt, hr, onCoordinates, hc]

/-- The home arm of a `Quot.mk`, `Quot.lift` or `Quot.ind` record (T19 at captures). -/
theorem home_quot_member {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}
    (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsAgree C r)
    {sig : SignatureView Nat} {k : Metalean.Export.QuotKind} (hsafe : q.submittedSafe = true)
    (hsub : q.submitted = .quotient sig k) (hk : k ≠ .type)
    (ev : QuotEvidenceAt C h q sig (SessionTheory.quotKind k)) (unique : QuotUniqueAt id C (h.push (.submitted q)))
    (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  obtain ⟨rows, cellsLe, shape, -, qmatch⟩ := wf.submittedParts
  have hpred : CutWF C h := by cases wf with | submitted hp _ _ _ _ _ _ _ _ _ => exact hp
  have hs : SingleRowShape id q sig (· = .quotient (quotTag k)) := by
    simp only [ModuleRecordShape, hsafe, hsub] at shape; exact shape
  obtain ⟨r, nm, -, hrn, hrp, hrt, -, hrk, -, hplaced⟩ := single_row id cellsLe hs
  obtain ⟨qcaps, qrow, qtag⟩ := quot_capture hplaced hrk qmatch
  let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let qc := C.quotient occ
  have qkind : qc.kind = SessionTheory.quotKind k := by
    revert qtag
    generalize (C.quotient ⟨q.epoch, q.eventIdx, 0⟩).kind = kk
    cases k <;> cases kk <;> decide
  have kne : SessionTheory.quotKind k ≠ .type := by cases k <;> simp_all [SessionTheory.quotKind]
  obtain ⟨-, hmkNone, ops, quot, mk, eq, u, v, z, bind, hq, hm, he, hraw, hz, hparams, groups⟩ := ev
  obtain ⟨⟨-, wf₀, cat₀, ledger₀⟩, sem₀⟩ := inv.«ok» h hh
  let W₀ := D.world h hh
  let c := capAt id C h occ (.submittedSignature 0)
  obtain ⟨ηEq, eqR, mem⟩ := groups W₀ wf₀ cat₀ sem₀
  obtain ⟨family, ηQ, hfam, hcoF, heqH, hmkF⟩ := mem kne
  have hresQ : resolveAt c quot = some family := hq kne family hfam
  have hresQc := chkAt_resolve (W := W₀) hresQ hcoF
  obtain ⟨tree, refs⟩ := caps.installed hsafe .signature (.submittedSignature 0) sig.ty
    (by simp [submittedField, hsub])
  obtain ⟨⟨rn, rps, rty⟩, rk, ru, rp, rid⟩ := r
  obtain ⟨sn, sps, sty⟩ := sig
  simp only at hrn hrp hrt hrk hraw
  subst hrp hrt hrk
  have hpkg : ∃ (hnd : rps.Nodup) (A : Expr W₀.ζ rps.length 0) (u₀ : Level rps.length)
      (Hspec : HeadSpec W₀.ζ rps.length),
      quotHeadSpec W₀.E ηQ (SessionTheory.quotKind k) ((List.finRange rps.length).map Level.param) = some Hspec ∧
      ClosedReadAt id W₀ c rps hnd rty A (.sort u₀) ∧
      ProjTeleOK id W₀.E (TWorld.chkAt W₀ c) c.cells.node rty A ∧
      (W₀.E[.nil] ⊢ A ≡ Hspec.type typ) := by
    cases k with
    | type => exact absurd rfl hk
    | ctor =>
      obtain ⟨pu, hps, hu⟩ := hparams
      subst hps
      have hX := quotMk_reads id (K := .all) (B := TWorld.pubAt W₀ c) hraw hz hu hresQ hcoF
      have hXc := quotMk_reads id (K := .all) (B := TWorld.chkAt W₀ c) hraw hz hu hresQc hcoF
      obtain ⟨Hs, hHs, hc⟩ := quotMk_converts wf₀ ηQ (ℓ := 1) (.param 0)
      obtain ⟨u₀, hA⟩ := hc.left
      exact ⟨List.nodup_singleton pu, _, u₀, Hs, hHs, typedRead_of_raw id hraw hX.1 hA, hXc.2, hc⟩
    | lift =>
      obtain ⟨pu, pv, hps, hne, hu, hv⟩ := hparams
      subst hps
      have hresE : resolveAt c eq = some qc.eqFormer := he rfl
      have hresEc := chkAt_resolve (W := W₀) hresE eqR.1
      have hX := quotLift_reads id (K := .all) (B := TWorld.pubAt W₀ c) hne hraw hz hu hv hresQ hcoF
        hresE eqR.1
      have hXc := quotLift_reads id (K := .all) (B := TWorld.chkAt W₀ c) hne hraw hz hu hv hresQc hcoF
        hresEc eqR.1
      obtain ⟨Hs, hHs, hc⟩ := quotLift_converts wf₀ ηQ ηEq eqR.2.2 heqH
      obtain ⟨u₀, hA⟩ := hc.left
      exact ⟨by simp [hne], _, u₀, Hs, hHs, typedRead_of_raw id hraw hX.1 hA, hXc.2, hc⟩
    | ind =>
      obtain ⟨pu, hps, hu⟩ := hparams
      subst hps
      obtain ⟨mkRow, hmkRow, hcoM⟩ := hmkF (by simp [SessionTheory.quotKind])
      have hresM : resolveAt c mk = some mkRow := hm rfl mkRow hmkRow
      have hresMc := chkAt_resolve (W := W₀) hresM hcoM
      have hX := quotInd_reads id (K := .all) (B := TWorld.pubAt W₀ c) hraw hz hu hresQ hcoF hresM hcoM
      have hXc := quotInd_reads id (K := .all) (B := TWorld.chkAt W₀ c) hraw hz hu hresQc hcoF hresMc
        hcoM
      obtain ⟨Hs, hHs, hc⟩ := quotInd_converts wf₀ ηQ (ℓ := 1) (.param 0)
      obtain ⟨u₀, hA⟩ := hc.left
      exact ⟨List.nodup_singleton pu, _, u₀, Hs, hHs, typedRead_of_raw id hraw hX.1 hA, hXc.2, hc⟩
  obtain ⟨hnd, A, u₀, Hspec, hHspec, hTR, hPT, hconv⟩ := hpkg
  have hA := typedRead_typing_nil id hTR
  let row : RowView Nat := ⟨⟨rn, rps, rty⟩, .quotient (quotTag k), ru, rp, rid⟩
  have hr : (⟨nm, occ, row, q.after, q.submittedSafe⟩ : PlacedRow Nat) ∈ (ModuleItem.submitted q).rows id := by
    change _ ∈ q.placed id
    rw [hplaced]; exact List.mem_singleton.mpr rfl
  -- the role is vacant
  have hfreshR : ∀ p, W₀.coord p ≠ some (ModuleTheory.quotRole (SessionTheory.quotKind k) ηQ) := by
    have installed : qc ∈ (h.push (.submitted q)).quotCaptures id C := by
      rw [quotCaptures_push, qcaps]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have kept : h.quotCaptures id C ⊆ (h.push (.submitted q)).quotCaptures id C := by
      rw [quotCaptures_push]; exact List.subset_append_left _ _
    have fresh' : ∀ c' ∈ h.quotCaptures id C, c'.row ≠ qc.row := by
      intro c' hc' heq
      obtain ⟨r', hr', ⟨tag, hk'⟩, rfl⟩ := mem_quotCaptures.mp hc'
      have hrow' := ((CutWF.quotMatch hpred) r' hr' tag hk').1
      have hn := rows.1
      simp only [ModuleCut.rows, List.map_append] at hn
      exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem hr')
        (by rw [← hrow', heq, qrow]; exact List.mem_map_of_mem hr)
    have := vacant_of_unique kept unique sem₀.quotGroups sem₀.quotKind installed fresh'
      (by rw [qkind]; exact kne) hfam hcoF
    rw [qkind] at this
    exact this
  have hseed := quotRole_public W₀ (SessionTheory.quotKind k) ηQ
  let W₁ := W₀.bindRole occ (ModuleTheory.quotRole (SessionTheory.quotKind k) ηQ) hfreshR hseed
  let ext : W₀.E.as ⟶ W₁.E.as := .refl
  have hB : BindingsExtendT W₀ W₁ ext ([(occ, ModuleTheory.quotRole (SessionTheory.quotKind k) ηQ)]) :=
    bindRole_extends W₀ occ _ hfreshR hseed (home_occ_free cat₀ rows hr)
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext :=
    fun η d₁ hd => ⟨d₁, hd, (indBlockDecor_map_refl d₁).symm⟩
  have hco : W₁.coord occ = some (ModuleTheory.quotRole (SessionTheory.quotKind k) ηQ) := by
    simp [W₁, TWorld.bindRole]
  have hmkClause : if SessionTheory.quotKind k = .mk then qc.mkRow = none else
      ∃ mkRow, qc.mkRow = some mkRow ∧ W₀.coord mkRow = some (.quotMk ηQ) := by
    split
    · rename_i h'; exact hmkNone h'
    · rename_i h'; exact hmkF h'
  have step : StepM fullInd C h q W₀ W₁ := by
    have member : StepQuotMemberAt C h occ (.submittedSignature 0) ⟨sn, rps, rty⟩ (SessionTheory.quotKind k) W₀ W₁ := by
      refine ⟨hnd, ηQ, family, A, u₀, Hspec, ops, qrow, qkind, kne, bind, hfam, hcoF, heqH ▸ eqR, hmkClause,
        hHspec, hTR, hconv, rfl, HEq.rfl, ext, ?_⟩
      have e : (ModuleTheory.quotRole (SessionTheory.quotKind k) ηQ).map ext.sigs =
          ModuleTheory.quotRole (SessionTheory.quotKind k) ηQ := roleCoord_map_refl _
      rw [e]
      exact hB
    cases k with
    | type => exact absurd rfl hk
    | _ => simp only [StepM, StepRecordAt, hsafe, hsub]; exact member
  have itemRows : (ModuleItem.submitted q).rows id = q.placed id := rfl
  have coupled := coupling_home hh fresh hB reflect wf₀ cat₀ sem₀ ledger₀ rows cells
    (fun o => by
      rw [itemRows, hplaced]
      simp only [List.mem_singleton, exists_eq_left, List.filter_cons, hsafe, ↓reduceIte,
        List.filter_nil, List.map_cons, List.map_nil]
      exact eq_comm)
    (fun sig η => .inl ⟨η, rfl⟩)
    (fun wf r' hr' _ => by
      rw [itemRows, hplaced, List.mem_singleton] at hr'
      subst hr'
      obtain ⟨hd, hp⟩ := installed_reads hB reflect
        (source := capAt id C h occ (.submittedSignature 0))
        (target := capAt id C (h.push (.submitted q)) occ (.installed .signature)) tree refs hTR hPT
      have hd' := expr_map_refl A ▸ hd
      have hp' := expr_map_refl A ▸ hp
      unfold RowReadsAt
      dsimp only
      refine rowReads_new_quot id (d := row) (q := quotTag k) (η := ηQ) (u := u₀) rfl hco
        (quotRole_tag' ηQ k) ⟨SessionTheory.quotKind k, quotRole_self' ηQ (SessionTheory.quotKind k)⟩ hd' hp' hA ?_
      intro ℓ ls hlen qk hqk
      obtain rfl := quotRole_kind' hqk
      exact quotHeadTy hHspec hconv ls hlen)
    (fun p hp ι η s c hc => by
      rw [List.mem_singleton] at hp; subst hp
      revert hc; cases SessionTheory.quotKind k <;> intro hc <;> cases hc)
    (by
      rw [qcaps]
      intro c' hc'
      rw [List.mem_singleton] at hc'
      subst hc'
      refine ⟨ηQ, ηEq, eqRole_extend hB eqR, heqH, ?_, ?_⟩
      · rw [qrow, qkind]; exact hco
      · have famW₁ : W₁.coord family = some (.quotTy ηQ) := hB.2.2.2.1 _ _ hcoF
        rw [qkind]
        revert hmkClause
        cases hkk : SessionTheory.quotKind k with
        | type => exact absurd hkk kne
        | mk => intro hmc; exact ⟨⟨family, hfam, famW₁⟩, hmc⟩
        | lift | ind =>
          intro hmc
          obtain ⟨mkRow, hmkRow, hcoM⟩ := hmc
          exact ⟨⟨family, hfam, famW₁⟩, ⟨mkRow, hmkRow, hB.2.2.2.1 _ _ hcoM⟩⟩)
    (fun p hp k' ηQ' hk' => by
      rw [List.mem_singleton] at hp; subst hp
      obtain ⟨rfl, -⟩ := quotRole_kind_inj hk'
      exact ⟨qc, by rw [qcaps]; exact List.mem_singleton.mpr rfl, qrow, qkind⟩)
    (caps.reserved _ _ _ hB step)
    (fun η d _ hne => absurd rfl (hne η))
    (fun a ha => by
      obtain ⟨r', hr', -, hk', -⟩ := mem_axiomsOf.mp ha
      change r' ∈ q.placed id at hr'
      rw [hplaced, List.mem_singleton] at hr'
      subst hr'
      cases hk')
    (fun nl η => .inl ⟨η, rfl⟩)
  subst home₀
  exact ⟨W₁, home_extend inv baseMono hh atHome fresh hB reflect wf₀ step orgInj₁ coupled
    (fun η => inv.former _ hh η)⟩

end Leap.ModuleTheory
