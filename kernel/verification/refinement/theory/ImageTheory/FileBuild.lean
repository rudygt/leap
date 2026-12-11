module

public import ImageTheory.Representative
public import ImageTheory.FileLedger

/-!
# The representative's file placement from its chain (B1)

The rows, uses and quotient captures of a file placement, read at the full cuts, from the companions
of the representative's virtual chain: each source row goes to its placed row with the file's one
relocation `R`, its installed references move from the introducing push to the full cuts (source
locality down, monotonicity of scope up), and its quotient capture is the companion's.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- Source locality of a presentation: for each item pushed at a prefix, the installed captures of
its rows resolve the operands and support the spellings those rows use only at placements in scope
at the introducing push. -/
def SourceLocal (C : CaptureData Nat) (σ : ModuleCut Nat) : Prop :=
  ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat), (σ₀.push x).IsPrefix σ → ∀ r ∈ x.rows id, ∀ site,
    RowReadSite.InRow r.row site →
    (∀ n, RowOperand r n → ∀ p, resolveAt (C.capture r.occ (.installed site)) n = some p →
      inScopeAt id C (σ₀.push x) r.occ (.installed site) p) ∧
    (∀ k, RowSpelling r k → ∀ p, supportAt (C.capture r.occ (.installed site)) k = some p →
      inScopeAt id C (σ₀.push x) r.occ (.installed site) p)

theorem resolveAt_capAt_down {C : CaptureData Nat} {s t : ModuleCut Nat}
    {o : Placement} {site : ReadSite Nat} {n : Nat} {p : Placement}
    (loc : ∀ q, resolveAt (C.capture o site) n = some q → inScopeAt id C s o site q)
    (h : resolveAt (capAt id C t o site) n = some p) : resolveAt (capAt id C s o site) n = some p := by
  unfold capAt at h ⊢
  rw [resolveAt_restrict] at h ⊢
  cases hq : resolveAt (C.capture o site) n with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    have hk : inScopeAt id C s o site q = true := loc q hq
    simp only [Option.filter_some, hk, ↓reduceIte]
    simp only [Option.filter_some] at h
    split at h <;> simp_all

theorem supportAt_capAt_down {C : CaptureData Nat} {s t : ModuleCut Nat}
    {o : Placement} {site : ReadSite Nat} {k : Lean.Name} {p : Placement}
    (loc : ∀ q, supportAt (C.capture o site) k = some q → inScopeAt id C s o site q)
    (h : supportAt (capAt id C t o site) k = some p) : supportAt (capAt id C s o site) k = some p := by
  unfold capAt at h ⊢
  rw [supportAt_restrict] at h ⊢
  cases hq : supportAt (C.capture o site) k with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    have hk : inScopeAt id C s o site q = true := loc q hq
    simp only [Option.filter_some, hk, ↓reduceIte]
    simp only [Option.filter_some] at h
    split at h <;> simp_all

/-- Placed references at an introducing push and its image hold at any larger source cut, given the
source's locality on the used operands and spellings, and at any larger target cut. -/
theorem RefsPlacedAt.lift {C : CaptureData Nat} {φ : Placement → Placement} {ρ : Reloc}
    {s s' t t' : ModuleCut Nat} (subT : Sub t t') {o o' : Placement}
    {site site' : ReadSite Nat} {ops : Nat → Prop} {spells : Lean.Name → Prop}
    (locR : ∀ n, ops n → ∀ q, resolveAt (C.capture o site) n = some q → inScopeAt id C s o site q)
    (locS : ∀ k, spells k → ∀ q, supportAt (C.capture o site) k = some q → inScopeAt id C s o site q)
    (h : RefsPlacedAt φ ρ (capAt id C s o site) (capAt id C t o' site') ops spells) :
    RefsPlacedAt φ ρ (capAt id C s' o site) (capAt id C t' o' site') ops spells where
  resolve hn hr := resolveAt_capAt_mono subT (h.resolve hn (resolveAt_capAt_down (t := s') (locR _ hn) hr))
  support hs hr := supportAt_capAt_mono subT (h.support hs (supportAt_capAt_down (t := s') (locS _ hs) hr))

/-- Along a virtual chain whose companions relocate their member rows by the file's `R`, each source
row has its placed row in the virtual cut: same safety, placed under `R`, its installed references
placed between the full cuts, and its quotient capture placed. -/
theorem virtual_forward {C : CaptureData Nat} {O : Origins Nat} {enc : Cells Nat → Cells Nat}
    {place : Placement → Placement} {R : Reloc} {σ v : ModuleCut Nat} (hv : VirtualOf C enc place σ v)
    (reads : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat),
      VirtualOf C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → ItemReads C O place σ₀ x v₀ y)
    (relocR : ∀ σ₀ x v₀ y h p q, ∀ r ∈ x.rows id, (reads σ₀ x v₀ y h p q).reloc r = R)
    (loc : SourceLocal C σ) :
    ∀ r ∈ σ.rows id, ∃ r' ∈ v.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
      RowPlaced r.cells r'.cells R r.row r'.row ∧
      (∀ site, RowReadSite.InRow r.row site →
        RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
          (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
      (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)) := by
  have push : ∀ {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat}
      (hstep : VirtualOf C enc place (σ₀.push x) (v₀.push y)) (pσ : (σ₀.push x).IsPrefix σ)
      (pv : (v₀.push y).IsPrefix v),
      (∀ r ∈ σ₀.rows id, ∃ r' ∈ v₀.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
        RowPlaced r.cells r'.cells R r.row r'.row ∧
        (∀ site, RowReadSite.InRow r.row site →
          RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
            (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
        (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ))) →
      ∀ r ∈ (σ₀.push x).rows id, ∃ r' ∈ (v₀.push y).rows id, r'.occ = place r.occ ∧
        r'.safeRecord = r.safeRecord ∧ RowPlaced r.cells r'.cells R r.row r'.row ∧
        (∀ site, RowReadSite.InRow r.row site →
          RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
            (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
        (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)) := by
    intro σ₀ v₀ x y hstep pσ pv ih r hr
    rcases List.mem_append.mp hr with old | new
    · obtain ⟨r', hr', e⟩ := ih r old
      exact ⟨r', List.mem_append_left _ hr', e⟩
    · let rd := reads σ₀ x v₀ y hstep pσ pv
      have hR := relocR σ₀ x v₀ y hstep pσ pv r new
      obtain ⟨r', hr', hocc, -, hsafe, -⟩ := rd.place.forward r new
      refine ⟨r', List.mem_append_right _ hr', hocc, hsafe, ?_, fun site hsite => ?_,
        fun tag hk => rd.capPlaced r new tag hk⟩
      · have := rd.rel r new r' hr' hocc
        rw [hR] at this
        exact this
      · have h := rd.refs r new r' hr' hocc site hsite
        rw [hR] at h
        obtain ⟨locR, locS⟩ := loc σ₀ x pσ r new site hsite
        exact RefsPlacedAt.lift (s' := σ) pv.sub locR locS h
  have aux : ∀ {σ' v'}, VirtualOf C enc place σ' v' → σ'.IsPrefix σ → v'.IsPrefix v →
      ∀ r ∈ σ'.rows id, ∃ r' ∈ v'.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
        RowPlaced r.cells r'.cells R r.row r'.row ∧
        (∀ site, RowReadSite.InRow r.row site →
          RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
            (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
        (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)) := by
    intro σ' v' hv'
    induction hv' with
    | root => intro _ _ r hr; cases hr
    | submitted hpred a b c d e ih =>
      intro pσ pv; exact push (.submitted hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | placed hpred a b c d e ih =>
      intro pσ pv; exact push (.placed hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | replay hpred a b ih =>
      intro pσ pv; exact push (.replay hpred a b) pσ pv (ih pσ.of_push pv.of_push)
  exact aux hv (.refl σ) (.refl v)

/-- A virtual chain's presentation begins at a fresh input. -/
theorem VirtualOf.root_fresh {C : CaptureData Nat} {enc : Cells Nat → Cells Nat}
    {place : Placement → Placement} {σ v : ModuleCut Nat} (hv : VirtualOf C enc place σ v) :
    ∃ e, σ.root = .fresh e := by
  obtain ⟨k, src, tgt, -, -, h0, ⟨vid, t0⟩, -, -, virt, -⟩ := hv.prefixes
  have h := virt 0
  rw [t0] at h
  rw [← h0]
  generalize src 0 = a at h ⊢
  cases h with
  | root e _ => exact ⟨e, rfl⟩

/-- A row placement moves to cells agreeing with the source below the source row's roots and with
the target below the target row's roots. -/
theorem _root_.Leap.ModuleTheory.RowPlaced.through {a a' b b' : Cells Nat} {ρ : Reloc} {d d' : RowView Nat}
    (p : RowPlaced a b ρ d d')
    (src : CellsAgreeBelow a a' (RowView.termRoots d) (RowView.levelRoots d))
    (tgt : CellsAgreeBelow b b' (RowView.termRoots d') (RowView.levelRoots d')) :
    RowPlaced a' b' ρ d d' where
  name := p.name
  params := p.params
  ty := p.ty
  kind := p.kind
  unsafeFlag := p.unsafeFlag
  partialFlag := p.partialFlag
  identity := p.identity
  trees root h := by
    have h' : ρ.node root ∈ RowView.termRoots d' := by rw [p.termRoots]; exact List.mem_map_of_mem h
    exact TreePlaced.through (p.trees root h) (src.1 root h) (src.2.1 root h) (tgt.1 _ h') (tgt.2.1 _ h')
  levels root h := by
    have h' : ρ.level root ∈ RowView.levelRoots d' := by rw [p.levelRoots]; exact List.mem_map_of_mem h
    exact LevelsPlaced.through (p.levels root h) (src.2.2 root h) (tgt.2.2 _ h')

/-- The operands and spellings a row reads are those of a row with the same view whose cells agree
with it on what it reads. -/
theorem rowOperand_congr {r r' : PlacedRow Nat} (hrow : r.row = r'.row)
    (agree : CellsAgreeBelow r.cells r'.cells (RowView.termRoots r.row) (RowView.levelRoots r.row)) :
    RowOperand r = RowOperand r' := by
  funext n
  apply propext
  unfold RowOperand
  rw [← hrow]
  constructor
  · rintro (⟨root, hroot, i, cell, hb, hc, hn⟩ | hk)
    · exact .inl ⟨root, hroot, i, cell, Below.transfer_fwd (agree.1 root hroot) hb,
        by rw [agree.1 root hroot i hb]; exact hc, hn⟩
    · exact .inr hk
  · rintro (⟨root, hroot, i, cell, hb, hc, hn⟩ | hk)
    · have hb' := Below.transfer (agree.1 root hroot) hb
      exact .inl ⟨root, hroot, i, cell, hb', by rw [← agree.1 root hroot i hb']; exact hc, hn⟩
    · exact .inr hk

theorem rowSpelling_congr {r r' : PlacedRow Nat} (hrow : r.row = r'.row)
    (agree : CellsAgreeBelow r.cells r'.cells (RowView.termRoots r.row) (RowView.levelRoots r.row)) :
    RowSpelling r = RowSpelling r' := by
  funext k
  apply propext
  unfold RowSpelling
  rw [← hrow]
  constructor
  · rintro ⟨root, hroot, i, cell, hb, hc, hk⟩
    exact ⟨root, hroot, i, cell, Below.transfer_fwd (agree.1 root hroot) hb,
      by rw [agree.1 root hroot i hb]; exact hc, hk⟩
  · rintro ⟨root, hroot, i, cell, hb, hc, hk⟩
    have hb' := Below.transfer (agree.1 root hroot) hb
    exact ⟨root, hroot, i, cell, hb', by rw [← agree.1 root hroot i hb']; exact hc, hk⟩

/-- B1, the representative's file placement from its chain: in an invariant diagram with its origin
identification holding the presentation `σ` and the terminal virtual cut `v`, with the companions
relocating their member rows by the file's `R`, the presentation's source locality, the
well-formedness of the source cut, the presentation, the terminal cut and the file base, the row
agreements of the source cut with the presentation and of the terminal cut with the file base, and
the read pairing of the two ledgers, the source cut is placed onto the file base over the
chain's placement with the chain's last morphism, and the chain is the representative's. -/
theorem filePlacement_of_chain {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {sel : ImageSelection} {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    (so : SameOrigin D O) {enc : Cells Nat → Cells Nat}
    (encMono : ∀ a b, CellsLe a b → CellsLe (enc a) (enc b)) {place : Placement → Placement}
    {R : Reloc} {σ v hS h : ModuleCut Nat} (hv : VirtualOf C enc place σ v) (hσ : D.inDom σ)
    (hvD : D.inDom v)
    (companion : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat),
      VirtualOf C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → Companion C O place σ₀ x v₀ y)
    (relocR : ∀ σ₀ x v₀ y hp p q, ∀ r ∈ x.rows id, (companion σ₀ x v₀ y hp p q).reads.reloc r = R)
    (loc : SourceLocal C σ) (wfS : CutWF C hS) (wfσ : CutWF C σ) (wfH : CutWF C h)
    (rowsSP : RowsAgree id hS σ) (rowsVH : RowsAgree id v h)
    (reads : LedgerReads C place R hS h) :
    ∃ p : FilePlacement C O D hS σ h (D.world σ hσ) (D.world v hvD).reseed,
      VirtualOf C enc p.place σ v ∧ RepresentativeChain C D enc p.place σ v p.map.ρ := by
  obtain ⟨m, chain⟩ := representativeChain_of_diagram inv so hv hσ hvD companion
  have wfV : CutWF C v := cutWF_virtual C enc encMono hv wfσ
  have catσ : CatOKM σ (D.world σ hσ) := (inv.«ok» σ hσ).1.2.2.1
  have catV : CatOKM v (D.world v hvD) := (inv.«ok» v hvD).1.2.2.1
  have placed := fun σ₀ x v₀ y hp p q => (companion σ₀ x v₀ y hp p q).reads.place
  have oeV : OriginEmbedding id O σ v place := virtual_embedding hv placed
  have injσ := placement_injective oeV (inv.orgInj σ hσ)
  have back := virtual_backward hv placed
  have fwd := virtual_forward hv (fun σ₀ x v₀ y hp p q => (companion σ₀ x v₀ y hp p q).reads) relocR loc
  -- a row of the source cut and its presentation row
  have pres : ∀ r ∈ hS.rows id, ∃ rp ∈ σ.rows id, rp.occ = r.occ ∧ rp.row = r.row ∧
      rp.safeRecord = r.safeRecord ∧
      CellsAgreeBelow rp.cells r.cells (RowView.termRoots rp.row) (RowView.levelRoots rp.row) := by
    intro r hr
    obtain ⟨rp, hrp, hocc, hrow, hsafe⟩ := RowsAgree.face (index := id) (RowsAgree.symm (index := id) rowsSP) hr
    exact ⟨rp, hrp, hocc, hrow, hsafe, CutWF.cells_agree wfσ wfS hrp hr hocc hrow⟩
  -- a row of the terminal cut and its file-base row
  have base : ∀ r' ∈ v.rows id, ∃ rh ∈ h.rows id, rh.occ = r'.occ ∧ rh.row = r'.row ∧
      rh.safeRecord = r'.safeRecord ∧
      CellsAgreeBelow r'.cells rh.cells (RowView.termRoots r'.row) (RowView.levelRoots r'.row) := by
    intro r' hr'
    obtain ⟨rh, hrh, hocc, hrow, hsafe⟩ :=
      RowsAgree.face (index := id) (RowsAgree.symm (index := id) rowsVH) hr'
    exact ⟨rh, hrh, hocc, hrow, hsafe, CutWF.cells_agree wfV wfH hr' hrh hocc.symm hrow.symm⟩
  have occS : ∀ o, o ∈ (hS.rows id).map (·.occ) ↔ o ∈ (σ.rows id).map (·.occ) :=
    RowsAgree.occ (index := id) rowsSP
  let p : FilePlacement C O D hS σ h (D.world σ hσ) (D.world v hvD).reseed :=
    { place := place
      reloc := R
      injective := fun a ha b hb hab => injσ ((occS a).mp ha) ((occS b).mp hb) hab
      records := fun r hr => by
        obtain ⟨rp, hrp, hocc, hrow, hsafe, hcells⟩ := pres r hr
        obtain ⟨r', hr', hocc', hsafe', rel, -, -⟩ := fwd rp hrp
        obtain ⟨rh, hrh, hocch, hrowh, hsafeh, hcellsh⟩ := base r' hr'
        refine ⟨rh, hrh, by rw [hocch, hocc', hocc], by rw [hsafeh, hsafe', hsafe], ?_⟩
        rw [hrowh, ← hrow]
        exact rel.through hcells hcellsh
      onto := fun r' hr' => by
        obtain ⟨rv, hrv, hocc, -, -⟩ := RowsAgree.face (index := id) rowsVH hr'
        obtain ⟨rp, hrp, hocc', -⟩ := back rv hrv
        obtain ⟨r, hr, hocc'', -, -⟩ := RowsAgree.face (index := id) rowsSP hrp
        exact ⟨r, hr, by rw [← hocc, hocc', ← hocc'']⟩
      origin := fun r hr => (oeV r.occ ((occS r.occ).mp (List.mem_map_of_mem hr))).2
      uses := fun r hr r' hr' hocc site hsite => by
        obtain ⟨rp, hrp, hoccp, hrow, -, hcells⟩ := pres r hr
        obtain ⟨rv, hrv, hoccv, -, -, uses, -⟩ := fwd rp hrp
        have hsite' : RowReadSite.InRow rp.row site := by rw [hrow]; exact hsite
        have u := uses site hsite'
        rw [capAt_ext id C rowsSP.symm, capAt_ext id C rowsVH, hoccp,
          show rv.occ = r'.occ by rw [hoccv, hoccp, hocc], rowOperand_congr hrow hcells,
          rowSpelling_congr hrow hcells] at u
        exact u
      quotient := fun r hr tag hk => by
        obtain ⟨rp, hrp, hoccp, hrow, -, -⟩ := pres r hr
        obtain ⟨-, -, -, -, -, -, quot⟩ := fwd rp hrp
        have := quot tag (by rw [hrow]; exact hk)
        rw [hoccp] at this
        exact this
      map := m.toReseed
      ontoHeads := ontoHeads_of_chain m catσ catV (fun η => inv.former v hvD η) back
      roles := fun r hr => by
        obtain ⟨rp, hrp, hoccp, -, -, -⟩ := pres r hr
        have := roles_of_chain m catσ catV injσ back rp hrp
        rw [hoccp] at this
        exact this
      ledger := ledgerImageEq_of_reads (inv.«ok» σ hσ).1.2.2.2 m.toReseed rowsSP reads
      chain := ⟨hv.root_fresh, hσ, rfl⟩ }
  exact ⟨p, hv, chain⟩

end Leap.ImageTheory
