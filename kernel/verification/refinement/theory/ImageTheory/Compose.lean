module

public import ImageTheory.Companion
public import ModuleTheory.PlacedCells

/-!
# Composing placements (B1)

Relocations compose, and so do the placed trees, rows, references and quotient captures through an
intermediate placement: the reads of a virtual push from its origin's home are the source push's
reads from the home followed by the companion's reads from the source push.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

theorem _root_.Leap.ModuleTheory.RuleView.reloc_comp (σ ρ : Reloc) (rule : RuleView Nat) :
    RuleView.reloc (σ.comp ρ) rule = RuleView.reloc σ (RuleView.reloc ρ rule) := rfl

theorem _root_.Leap.ModuleTheory.KindView.reloc_comp (σ ρ : Reloc) (k : KindView Nat) :
    KindView.reloc (σ.comp ρ) k = KindView.reloc σ (KindView.reloc ρ k) := by
  cases k <;> simp [KindView.reloc, Reloc.comp, List.map_map, RuleView.reloc]

theorem _root_.Leap.ModuleTheory.IdentityView.reloc_comp (σ ρ : Reloc) (i : IdentityView Nat) :
    IdentityView.reloc (σ.comp ρ) i = IdentityView.reloc σ (IdentityView.reloc ρ i) := by
  cases i <;> simp [IdentityView.reloc, Reloc.comp, List.map_map]

theorem _root_.Leap.ModuleTheory.RowPlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {s t u : RowView Nat}
    (p : RowPlaced a b ρ s t) (q : RowPlaced b c σ t u) : RowPlaced a c (σ.comp ρ) s u where
  name := by rw [q.name, p.name]; rfl
  params := by rw [q.params, p.params, List.map_map]; rfl
  ty := by rw [q.ty, p.ty]; rfl
  kind := by rw [q.kind, p.kind, KindView.reloc_comp]
  unsafeFlag := q.unsafeFlag.trans p.unsafeFlag
  partialFlag := q.partialFlag.trans p.partialFlag
  identity := by
    rw [q.identity, p.identity, Option.map_map]
    congr 1; funext i; exact (IdentityView.reloc_comp σ ρ i).symm
  trees root h := (p.trees root h).trans (q.trees _ (by rw [p.termRoots]; exact List.mem_map_of_mem h))
  levels root h := LevelsPlaced.trans (p.levels root h)
    (q.levels _ (by rw [p.levelRoots]; exact List.mem_map_of_mem h))

theorem _root_.Leap.ModuleTheory.RefsPlacedAt.trans {φ ψ : Placement → Placement} {ρ σ : Reloc}
    {A B Cc : Capture Nat} {opsA opsB : Nat → Prop} {spellA spellB : Lean.Name → Prop}
    (p : RefsPlacedAt φ ρ A B opsA spellA) (q : RefsPlacedAt ψ σ B Cc opsB spellB)
    (ops : ∀ n, opsA n → opsB (ρ.decl n)) (spell : ∀ s, spellA s → spellB s) :
    RefsPlacedAt (ψ ∘ φ) (σ.comp ρ) A Cc opsA spellA where
  resolve hn h := q.resolve (ops _ hn) (p.resolve hn h)
  support hs h := q.support (spell _ hs) (p.support hs h)

theorem _root_.Leap.ModuleTheory.TreePlaced.declOperand {a b : Cells Nat} {ρ : Reloc} {root n : Nat}
    (p : TreePlaced a b ρ root) (h : TreeDeclOperand a root n) :
    TreeDeclOperand b (ρ.node root) (ρ.decl n) := by
  obtain ⟨i, cell, hi, hcell, hn⟩ := h
  refine ⟨_, _, p.below hi, p.node hi hcell, ?_⟩
  cases cell <;> simp_all [NodeView.declarations, NodeView.reloc]

theorem _root_.Leap.ModuleTheory.TreePlaced.spelling {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {s : Lean.Name} (p : TreePlaced a b ρ root) (h : TreeSpelling a root s) :
    TreeSpelling b (ρ.node root) s := by
  obtain ⟨i, cell, hi, hcell, hs⟩ := h
  refine ⟨_, _, p.below hi, p.node hi hcell, ?_⟩
  cases cell <;> simp_all [NodeView.spellings, NodeView.reloc]

theorem _root_.Leap.ModuleTheory.RowPlaced.kindDecls {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) : RowView.kindDecls t = (RowView.kindDecls s).map ρ.decl := by
  unfold RowView.kindDecls
  rw [p.kind]
  cases s.kind <;> simp [KindView.reloc, RuleView.reloc, List.map_map, Function.comp_def]

theorem _root_.Leap.ModuleTheory.RowPlaced.operand {r r' : PlacedRow Nat} {ρ : Reloc}
    (p : RowPlaced r.cells r'.cells ρ r.row r'.row) {n : Nat} (h : RowOperand r n) :
    RowOperand r' (ρ.decl n) := by
  rcases h with ⟨root, hroot, ht⟩ | hk
  · exact .inl ⟨_, by rw [p.termRoots]; exact List.mem_map_of_mem hroot,
      (p.trees root hroot).declOperand ht⟩
  · exact .inr (by rw [p.kindDecls]; exact List.mem_map_of_mem hk)

theorem _root_.Leap.ModuleTheory.RowPlaced.spelling {r r' : PlacedRow Nat} {ρ : Reloc}
    (p : RowPlaced r.cells r'.cells ρ r.row r'.row) {s : Lean.Name} (h : RowSpelling r s) :
    RowSpelling r' s := by
  obtain ⟨root, hroot, ht⟩ := h
  exact ⟨_, by rw [p.termRoots]; exact List.mem_map_of_mem hroot, (p.trees root hroot).spelling ht⟩

theorem _root_.Leap.ModuleTheory.QuotCapture.map_map (φ ψ : Placement → Placement) (q : QuotCapture) :
    (q.map φ).map ψ = q.map (ψ ∘ φ) := by
  simp [QuotCapture.map, Option.map_map]

theorem _root_.Leap.ModuleTheory.CapturePlaced.trans {C : CaptureData Nat} {φ ψ : Placement → Placement}
    {a b c : Placement} (p : CapturePlaced C φ a b) (q : CapturePlaced C ψ b c) :
    CapturePlaced C (ψ ∘ φ) a c := by
  unfold CapturePlaced at *
  rw [q, p, QuotCapture.map_map]

theorem _root_.Leap.ModuleTheory.RowReadSite.reloc_comp (σ ρ : Reloc) (site : RowReadSite Nat) :
    RowReadSite.reloc (σ.comp ρ) site = RowReadSite.reloc σ (RowReadSite.reloc ρ site) := by
  cases site <;> rfl

theorem _root_.Leap.ModuleTheory.RowPlaced.inRow {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) {site : RowReadSite Nat} (h : RowReadSite.InRow s site) :
    RowReadSite.InRow t (RowReadSite.reloc ρ site) := by
  unfold RowReadSite.InRow at *
  rw [p.kind]
  cases site <;> cases hk : s.kind <;> simp_all [RowReadSite.reloc, KindView.reloc] <;>
    exact ⟨_, h, rfl⟩

theorem _root_.Leap.ModuleTheory.ItemPlaced.trans {O : Origins Nat} {φ ψ : Placement → Placement}
    {x₀ x y : ModuleItem Nat} (f : ItemPlaced O φ x₀ x) (g : ItemPlaced O ψ x y) :
    ItemPlaced O (ψ ∘ φ) x₀ y where
  injective a ha b hb h := by
    have into : ∀ {o}, o ∈ (x₀.rows id).map (·.occ) → φ o ∈ (x.rows id).map (·.occ) := by
      intro o ho
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ho
      obtain ⟨r', hr', hocc, -⟩ := f.forward r hr
      exact List.mem_map.mpr ⟨r', hr', hocc⟩
    exact f.injective ha hb (g.injective (into ha) (into hb) h)
  forward r hr := by
    obtain ⟨r', hr', hocc, horg, hsafe, ρ, hp⟩ := f.forward r hr
    obtain ⟨r'', hr'', hocc', horg', hsafe', σ, hq⟩ := g.forward r' hr'
    exact ⟨r'', hr'', by rw [hocc', hocc]; rfl, horg'.trans horg, hsafe'.trans hsafe, _, hp.trans hq⟩
  backward r'' hr'' := by
    obtain ⟨r', hr', hocc', hsafe'⟩ := g.backward r'' hr''
    obtain ⟨r, hr, hocc, hsafe⟩ := f.backward r' hr'
    exact ⟨r, hr, by rw [hocc', hocc]; rfl, hsafe'.trans hsafe⟩

open Classical in
/-- The reads of `y` from `x₀` through `x`: each row of `x₀` goes to its row in `x` and on to `y`,
relocated by the second relocation after the first. -/
noncomputable def ItemReads.comp {C : CaptureData Nat} {O : Origins Nat} {φ ψ : Placement → Placement}
    {s₀ s t : ModuleCut Nat} {x₀ x y : ModuleItem Nat}
    (f : ItemReads C O φ s₀ x₀ s x) (g : ItemReads C O ψ s x t y) :
    ItemReads C O (ψ ∘ φ) s₀ x₀ t y :=
  let mid (r₀ : PlacedRow Nat) (h : r₀ ∈ x₀.rows id) : PlacedRow Nat := Classical.choose (f.place.forward r₀ h)
  have mid_spec : ∀ r₀ (h : r₀ ∈ x₀.rows id), mid r₀ h ∈ x.rows id ∧ (mid r₀ h).occ = φ r₀.occ ∧
      (mid r₀ h).safeRecord = r₀.safeRecord := fun r₀ h => by
    obtain ⟨hm, hocc, -, hsafe, -⟩ := Classical.choose_spec (f.place.forward r₀ h)
    exact ⟨hm, hocc, hsafe⟩
  let reloc (r₀ : PlacedRow Nat) : Reloc :=
    if h : r₀ ∈ x₀.rows id then (g.reloc (mid r₀ h)).comp (f.reloc r₀) else f.reloc r₀
  have reloc_eq : ∀ r₀ (h : r₀ ∈ x₀.rows id), reloc r₀ = (g.reloc (mid r₀ h)).comp (f.reloc r₀) :=
    fun r₀ h => by simp [reloc, h]
  { place := f.place.trans g.place
    reloc := reloc
    rel := fun r₀ hr₀ r hr hocc => by
      obtain ⟨hm, hmocc, -⟩ := mid_spec r₀ hr₀
      rw [reloc_eq r₀ hr₀]
      exact (f.rel r₀ hr₀ _ hm hmocc).trans (g.rel _ hm r hr (by rw [hocc, hmocc]; rfl))
    refs := fun r₀ hr₀ r hr hocc site hsite => by
      obtain ⟨hm, hmocc, -⟩ := mid_spec r₀ hr₀
      have p := f.rel r₀ hr₀ _ hm hmocc
      have left := f.refs r₀ hr₀ _ hm hmocc site hsite
      have right := g.refs _ hm r hr (by rw [hocc, hmocc]; rfl) _ (p.inRow hsite)
      rw [reloc_eq r₀ hr₀, RowReadSite.reloc_comp]
      exact left.trans right (fun _ h => p.operand h) (fun _ h => p.spelling h)
    capPlaced := fun r₀ hr₀ tag hk => by
      obtain ⟨hm, hmocc, -⟩ := mid_spec r₀ hr₀
      have p := f.rel r₀ hr₀ _ hm hmocc
      have hk' : (mid r₀ hr₀).row.kind = .quotient tag := by rw [p.kind, hk]; rfl
      have left := f.capPlaced r₀ hr₀ tag hk
      have right := g.capPlaced _ hm tag hk'
      rw [hmocc] at right
      exact left.trans right
    axiomSites := fun r₀ hr₀ hsafe hk r hr hocc => by
      obtain ⟨hm, hmocc, hmsafe⟩ := mid_spec r₀ hr₀
      have p := f.rel r₀ hr₀ _ hm hmocc
      have hk' : (mid r₀ hr₀).row.kind = .axiomRow := by rw [p.kind, hk]; rfl
      obtain ⟨lt, lr⟩ := f.axiomSites r₀ hr₀ hsafe hk _ hm hmocc
      obtain ⟨rt, rr⟩ := g.axiomSites _ hm (hmsafe.trans hsafe) hk' r hr (by rw [hocc, hmocc]; rfl)
      rw [p.ty] at rt rr
      rw [reloc_eq r₀ hr₀]
      exact ⟨lt.trans rt, lr.trans rr (fun _ h => lt.declOperand h) (fun _ h => lt.spelling h)⟩ }

theorem _root_.Leap.ModuleTheory.SignatureView.reloc_comp (σ ρ : Reloc) (sig : SignatureView Nat) :
    SignatureView.reloc (σ.comp ρ) sig = SignatureView.reloc σ (SignatureView.reloc ρ sig) := by
  simp [SignatureView.reloc, Reloc.comp, List.map_map]

theorem _root_.Leap.ModuleTheory.SubmittedDef.reloc_comp (σ ρ : Reloc) (d : SubmittedDef Nat) :
    SubmittedDef.reloc (σ.comp ρ) d = SubmittedDef.reloc σ (SubmittedDef.reloc ρ d) := by
  simp [SubmittedDef.reloc, SignatureView.reloc_comp]; rfl

theorem _root_.Leap.ModuleTheory.SubmittedCtor.reloc_comp (σ ρ : Reloc) (c : SubmittedCtor Nat) :
    SubmittedCtor.reloc (σ.comp ρ) c = SubmittedCtor.reloc σ (SubmittedCtor.reloc ρ c) := by
  simp [SubmittedCtor.reloc, SignatureView.reloc_comp]

theorem _root_.Leap.ModuleTheory.SubmittedFormer.reloc_comp (σ ρ : Reloc) (t : SubmittedFormer Nat) :
    SubmittedFormer.reloc (σ.comp ρ) t = SubmittedFormer.reloc σ (SubmittedFormer.reloc ρ t) := by
  simp [SubmittedFormer.reloc, SignatureView.reloc_comp, SubmittedCtor.reloc_comp, List.map_map,
    Function.comp_def]

theorem _root_.Leap.ModuleTheory.DeclView.reloc_comp (σ ρ : Reloc) (d : DeclView Nat) :
    DeclView.reloc (σ.comp ρ) d = DeclView.reloc σ (DeclView.reloc ρ d) := by
  cases d <;> simp [DeclView.reloc, SignatureView.reloc_comp, SubmittedDef.reloc_comp,
    SubmittedFormer.reloc_comp, List.map_map, Function.comp_def] <;> rfl

theorem _root_.Leap.ModuleTheory.DeclPlaced.trans {ρ σ : Reloc} {keep : Bool} {d d₁ d₂ : DeclView Nat}
    (f : DeclPlaced ρ keep d d₁) (g : DeclPlaced σ keep d₁ d₂) : DeclPlaced (σ.comp ρ) keep d d₂ := by
  cases d with
  | theoremRow sig v =>
    obtain ⟨v₁, rfl, hv₁⟩ := f
    obtain ⟨v₂, rfl, hv₂⟩ := g
    exact ⟨v₂, by rw [SignatureView.reloc_comp], fun hk => by rw [hv₂ hk, hv₁ hk]; rfl⟩
  | opaqueRow sig v u =>
    obtain ⟨v₁, rfl, hv₁⟩ := f
    obtain ⟨v₂, rfl, hv₂⟩ := g
    exact ⟨v₂, by rw [SignatureView.reloc_comp], fun hk => by rw [hv₂ hk, hv₁ hk]; rfl⟩
  | axiomRow | definition | block | quotient | mutualDefs =>
    simp only [DeclPlaced] at f
    subst f
    simp only [DeclView.reloc, DeclPlaced] at g ⊢
    rw [g]
    simp [SignatureView.reloc_comp, SubmittedDef.reloc_comp, SubmittedFormer.reloc_comp, List.map_map,
      Function.comp_def]

theorem _root_.Leap.ModuleTheory.DeclPlaced.sig? {ρ : Reloc} {keep : Bool} {d d' : DeclView Nat} (f : DeclPlaced ρ keep d d')
    {sig : SignatureView Nat} (h : DeclView.sig? d = some sig) :
    DeclView.sig? d' = some (SignatureView.reloc ρ sig) := by
  cases d with
  | theoremRow | opaqueRow => obtain ⟨_, rfl, -⟩ := f; simp_all [DeclView.sig?]
  | _ => simp only [DeclPlaced] at f; subst f; simp_all [DeclView.sig?, DeclView.reloc, SubmittedDef.reloc]

theorem _root_.Leap.ModuleTheory.DeclPlaced.keptValue? {ρ : Reloc} {keep : Bool} {d d' : DeclView Nat}
    (f : DeclPlaced ρ keep d d') {v : Nat} (h : DeclView.keptValue? keep d = some v) :
    DeclView.keptValue? keep d' = some (ρ.node v) := by
  cases d with
  | theoremRow | opaqueRow =>
    obtain ⟨_, rfl, hv⟩ := f
    cases keep <;> simp_all [DeclView.keptValue?]
  | _ => simp only [DeclPlaced] at f; subst f; simp_all [DeclView.keptValue?, DeclView.reloc, SubmittedDef.reloc]

theorem _root_.Leap.ModuleTheory.DeclPlaced.quotient {ρ : Reloc} {keep : Bool} {d d' : DeclView Nat}
    (f : DeclPlaced ρ keep d d') {sig : SignatureView Nat} {k : Metalean.Export.QuotKind}
    (h : d = .quotient sig k) : d' = .quotient (SignatureView.reloc ρ sig) k := by
  subst h; exact f

theorem _root_.Leap.ModuleTheory.QuotOperands.mem_handles_reloc (ρ : Reloc) {ops : QuotOperands} {n : Nat}
    (h : n ∈ ops.handles) : ρ.decl n ∈ (ops.reloc ρ).handles := by
  have : (ops.reloc ρ).handles = ops.handles.map ρ.decl := by
    rcases ops with ⟨e, f, m⟩
    cases f <;> cases m <;> rfl
  rw [this]; exact List.mem_map_of_mem h

/-- Two legs of a record chain compose, the second carrying the first's relocated operands. -/
theorem RecordLeg.comp {C : CaptureData Nat} {φ ψ : Placement → Placement} {ρ σ : Reloc}
    {s₀ s t : ModuleCut Nat} {keep : Bool} {ops : QuotOperands}
    {q q₁ q₂ : RecordView Nat} {occ occ₁ occ₂ : Nat → Placement} {sites sites₁ sites₂ : RecordSites}
    (f : RecordLeg C φ ρ s₀ s keep ops q occ sites q₁ occ₁ sites₁)
    (g : RecordLeg C ψ σ s t keep (ops.reloc ρ) q₁ occ₁ sites₁ q₂ occ₂ sites₂) :
    RecordLeg C (ψ ∘ φ) (σ.comp ρ) s₀ t keep ops q occ sites q₂ occ₂ sites₂ := by
  obtain ⟨fs, fd, ff, fo, fsig, fval, fq⟩ := f
  obtain ⟨gs, gd, gf, go, gsig, gval, gq⟩ := g
  refine ⟨gs.trans fs, fun hs => (fd hs).trans (gd (fs.trans hs)), fun hs => gf (fs.trans hs),
    by rw [go, fo]; rfl, ?_, ?_, ?_⟩
  · intro hs sig hsig
    obtain ⟨-, t₁, r₁⟩ := fsig hs sig hsig
    obtain ⟨n₂, t₂, r₂⟩ := gsig (fs.trans hs) _ ((fd hs).sig? hsig)
    refine ⟨by simpa [SignatureView.reloc, List.map_map, Reloc.comp] using n₂, t₁.trans t₂,
      r₁.trans r₂ (fun _ h => t₁.declOperand h) (fun _ h => t₁.spelling h)⟩
  · intro hs v hv
    obtain ⟨t₁, r₁⟩ := fval hs v hv
    obtain ⟨t₂, r₂⟩ := gval (fs.trans hs) _ ((fd hs).keptValue? hv)
    exact ⟨t₁.trans t₂, r₁.trans r₂ (fun _ h => t₁.declOperand h) (fun _ h => t₁.spelling h)⟩
  · intro hs sig k hq
    obtain ⟨c₁, h₁⟩ := fq hs sig k hq
    obtain ⟨c₂, h₂⟩ := gq (fs.trans hs) _ k ((fd hs).quotient hq)
    exact ⟨c₁.trans c₂, fun n hn p hp => h₂ _ (QuotOperands.mem_handles_reloc ρ hn) _ (h₁ n hn p hp)⟩

/-- The virtual push's evidence read from its origin's home: one placement from the home cut into the
virtual cut over an origin embedding, the item reads of the home item under it, and, when the push
consumes a record, the home's certified retained record with its placed counterpart in the virtual
item under the same placement, keep flag and quotient operands. At a home source this is the
companion; at a placed source the source's reads followed by the companion's. -/
theorem PushEvidence.fromHome {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {place : Placement → Placement} {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat}
    (ev : PushEvidence fullInd C O D place σ₀ x v₀ y)
    (oeV : OriginEmbedding id O (σ₀.push x) (v₀.push y) place) :
    ∃ φ, OriginEmbedding id O (O.home₁ (O.orgRec y)) (v₀.push y) φ ∧
      Nonempty (ItemReads C O φ (O.home₀ (O.orgRec y)) (O.homeItem (O.orgRec y)) v₀ y) ∧
      ((∀ b, y = .replay b → C.qualifiedReplay b = true) →
        ∀ (h₀ : D.inDom (O.home₀ (O.orgRec y))) (h₁ : D.inDom (O.home₁ (O.orgRec y))),
        ∃ q occ sites keep ops, HomeRecord fullInd C O D (O.orgRec y) h₀ h₁ q occ sites keep ops ∧
          ∃ qy occy sitesy ρ, RetainedAt y qy occy sitesy keep ∧
            RecordLeg C φ ρ (O.home₀ (O.orgRec y)) v₀ keep ops q occ sites qy occy sitesy) := by
  obtain ⟨_, src, ⟨origin, reads, _⟩, record⟩ := ev
  rw [origin]
  revert record
  cases src with
  | home hσ hx =>
    intro record
    refine ⟨place, ?_, ?_, fun c h₀ h₁ => record c h₀ h₁⟩
    · have : O.home₁ (O.orgRec x) = σ₀.push x := by
        rw [Origins.home₁, ← hσ, ← hx]
      rw [this]; exact oeV
    · obtain ⟨κ, hκ⟩ : ∃ κ, O.orgRec x = κ := ⟨_, rfl⟩
      rw [hκ] at hσ hx ⊢
      subst hσ hx
      exact ⟨reads⟩
  | placed φ embed reads₀ =>
    intro record
    refine ⟨place ∘ φ, oeV.comp id embed, ⟨reads₀.comp reads⟩, fun c h₀ h₁ => ?_⟩
    obtain ⟨q, occ, sites, keep, ops, home, qx, occx, sitesx, ρx, -, f, qy, occy, sitesy, ρy, ry, g⟩ :=
      record c h₀ h₁
    exact ⟨q, occ, sites, keep, ops, home, qy, occy, sitesy, _, ry, f.comp g⟩

end Leap.ImageTheory
