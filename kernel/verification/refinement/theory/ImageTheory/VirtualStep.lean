module

public import ImageTheory.Assembly

/-!
# Extending along a virtual chain with its selected evidence (B1)

`virtual_chain` instantiates `virtual_extends`: at each virtual push, the selected evidence (the
source history's reads, the encoding's companion, the record chain), the home's well-formedness, the
target's quotient uniqueness and the two bridges at the selection give R's or B1d's hypotheses
(`transport_virtual`). The origin embedding of the source push, the target's well-formedness and the
injectivity of origins on the target follow along the chain, and the origin identification extends
with the push.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

theorem _root_.Leap.ModuleTheory.ModuleCut.IsPrefix.trans {a b c : ModuleCut Nat} (p : a.IsPrefix b)
    (q : b.IsPrefix c) : a.IsPrefix c := by
  induction q with
  | refl => exact p
  | push x _ ih => exact .push x ih

theorem _root_.Leap.ModuleTheory.CutWF.of_prefix {C : CaptureData Nat} {a t : ModuleCut Nat}
    (p : a.IsPrefix t) (wf : CutWF C t) : CutWF C a := by
  induction p with
  | refl => exact wf
  | push x _ ih => exact ih (by cases wf <;> assumption)

/-- A placement of the pushed items extends an embedding of the earlier cuts. -/
theorem _root_.Leap.ModuleTheory.OriginEmbedding.push {O : Origins Nat} {σ₀ v₀ : ModuleCut Nat}
    {x y : ModuleItem Nat} {φ : Placement → Placement} (oe : OriginEmbedding id O σ₀ v₀ φ)
    (p : ItemPlaced O φ x y) : OriginEmbedding id O (σ₀.push x) (v₀.push y) φ := by
  intro o ho
  rw [ModuleCut.rows, List.map_append] at ho
  rcases List.mem_append.mp ho with h | h
  · obtain ⟨hm, horg⟩ := oe o h
    exact ⟨occ_push_left hm, horg⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨r', hr', hocc, horg, -⟩ := p.forward r hr
    exact ⟨occ_push_right (List.mem_map.mpr ⟨r', hr', hocc⟩), by rw [← hocc]; exact horg⟩

/-- Every row of the placed item has the origin of a row of the source item. -/
theorem _root_.Leap.ModuleTheory.ItemPlaced.org_back {O : Origins Nat} {φ : Placement → Placement}
    {x y : ModuleItem Nat} (p : ItemPlaced O φ x y) :
    ∀ r ∈ y.rows id, ∃ r₀ ∈ x.rows id, O.org r.occ = O.org r₀.occ := by
  intro r hr
  obtain ⟨r₀, hr₀, hocc, -⟩ := p.backward r hr
  obtain ⟨r', -, hocc', horg', -⟩ := p.forward r₀ hr₀
  exact ⟨r₀, hr₀, by rw [hocc, ← hocc']; exact horg'⟩

/-- Every row of a source push has the origin of a row of its home item. -/
theorem SourceAt.homeRow {C : CaptureData Nat} {O : Origins Nat} {σ₀ : ModuleCut Nat}
    {x : ModuleItem Nat} (src : SourceAt C O σ₀ x) :
    ∀ r ∈ x.rows id, ∃ r' ∈ (O.homeItem (O.orgRec x)).rows id, O.org r.occ = O.org r'.occ := by
  intro r hr
  cases src with
  | home _ hx =>
    rw [← hx]
    exact ⟨r, hr, rfl⟩
  | placed φ embed reads =>
    obtain ⟨r', hr', hocc, -⟩ := reads.place.backward r hr
    have hin : r'.occ ∈ ((O.home₁ (O.orgRec x)).rows id).map (·.occ) :=
      occ_push_right (List.mem_map_of_mem hr')
    exact ⟨r', hr', by rw [hocc]; exact (embed r'.occ hin).2⟩

/-- Along a virtual chain whose pushes are placed item by item, the source embeds into the virtual
cut over the chain's placement. -/
theorem virtual_embedding {C : CaptureData Nat} {O : Origins Nat} {enc : Cells Nat → Cells Nat}
    {place : Placement → Placement} {σ v : ModuleCut Nat} (hv : VirtualOf C enc place σ v)
    (placed : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat), VirtualOf C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → ItemPlaced O place x y) :
    OriginEmbedding id O σ v place := by
  have aux : ∀ {σ' v'}, VirtualOf C enc place σ' v' → σ'.IsPrefix σ → v'.IsPrefix v →
      OriginEmbedding id O σ' v' place := by
    intro σ' v' hv'
    induction hv' with
    | root => intro _ _ o ho; simp [ModuleCut.rows] at ho
    | submitted hpred a b c d e ih =>
      intro pσ pv
      exact (ih pσ.of_push pv.of_push).push (placed _ _ _ _ (.submitted hpred a b c d e) pσ pv)
    | placed hpred a b c d e ih =>
      intro pσ pv
      exact (ih pσ.of_push pv.of_push).push (placed _ _ _ _ (.placed hpred a b c d e) pσ pv)
    | replay hpred a b ih =>
      intro pσ pv
      exact (ih pσ.of_push pv.of_push).push (placed _ _ _ _ (.replay hpred a b) pσ pv)
  exact aux hv (.refl σ) (.refl v)

/-- Origins stay injective on a cut each of whose rows is the placement of a source row, when the
placement keeps origins. -/
theorem orgInj_of_cover {O : Origins Nat} {σ v : ModuleCut Nat} {φ : Placement → Placement}
    (inj : OrgInj id O σ) (oe : OriginEmbedding id O σ v φ)
    (cover : ∀ r' ∈ v.rows id, ∃ r ∈ σ.rows id, r'.occ = φ r.occ) : OrgInj id O v := by
  intro a ha b hb hab
  obtain ⟨ra, hra, rfl⟩ := List.mem_map.mp ha
  obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hb
  obtain ⟨sa, hsa, hsa'⟩ := cover ra hra
  obtain ⟨sb, hsb, hsb'⟩ := cover rb hrb
  have ia : sa.occ ∈ (σ.rows id).map (·.occ) := List.mem_map_of_mem hsa
  have ib : sb.occ ∈ (σ.rows id).map (·.occ) := List.mem_map_of_mem hsb
  have same : sa.occ = sb.occ := inj ia ib (by
    rw [← (oe _ ia).2, ← (oe _ ib).2, ← hsa', ← hsb']; exact hab)
  change ra.occ = rb.occ
  rw [hsa', hsb', same]

/-- A virtual push keeps the origin identification: its item has its source item's origin record and
the origins of its source item's rows, which have the origins of the home item's rows. -/
theorem sameOrigin_extend_push {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    (so : SameOrigin D O) {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat} {place : Placement → Placement}
    (hx : D.inDom (σ₀.push x)) (h₁x : D.inDom (O.home₁ (O.orgRec x)))
    (origin : O.orgRec y = O.orgRec x) (placed : ItemPlaced O place x y) (src : SourceAt C O σ₀ x)
    {W : TWorld} (close : D.Closes (v₀.push y)) :
    SameOrigin (D.extend (v₀.push y) W close) O := by
  intro a z ha κ hκ r hr r' hr' horg
  rcases hκ with hκ | hκ
  · rcases ha with ha | ha
    · exact so a z ha κ hκ r hr r' hr' horg
    · cases ha
      obtain ⟨rx, hrx, horgx⟩ := placed.org_back r hr
      rw [origin]
      exact so σ₀ x hx κ hκ rx hrx r' hr' (horgx.symm.trans horg)
  · unfold Origins.home₁ at hκ
    injection hκ with _ hy
    have hκy : O.orgRec y = κ := by rw [← hy]; exact O.home_self κ
    rcases ha with ha | ha
    · rw [hy] at hr'
      obtain ⟨rx, hrx, h₁⟩ := placed.org_back r' hr'
      obtain ⟨rh, hrh, h₂⟩ := src.homeRow rx hrx
      rw [← hκy, origin]
      exact so a z ha (O.orgRec x) h₁x r hr rh hrh (horg.trans (h₁.trans h₂))
    · cases ha
      exact hκy

/-- A virtual cut's pushed item is never a submission. -/
theorem VirtualOf.not_submitted {C : CaptureData Nat} {enc : Cells Nat → Cells Nat}
    {place : Placement → Placement} {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat}
    (hv : VirtualOf C enc place (σ₀.push x) (v₀.push y)) : ∀ q, y ≠ .submitted q := by
  intro q hq
  subst hq
  cases hv

/-- B1, the chain with its evidence: from an invariant diagram with its origin identification holding
a well-formed source presentation `σ`, given for every push of the virtual chain its selected source
reads, companion and certified home, the record chain at every invariant diagram extending the
start, the home's well-formedness, the target's quotient uniqueness, and the two bridges at every
selection, the diagram extends with the invariant and the origin identification to the virtual cut
`v`. -/
theorem virtual_chain {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    (mono : ∀ D, BaseMono (ImageBase C O sel) D) {enc : Cells Nat → Cells Nat}
    (encMono : ∀ a b, CellsLe a b → CellsLe (enc a) (enc b)) {place : Placement → Placement}
    {σ v : ModuleCut Nat} (hv : VirtualOf C enc place σ v) (wfσ : CutWF C σ) {D₀ : TDiagramM}
    (inv₀ : Inv fullInd C O (ImageBase C O sel) D₀) (so₀ : SameOrigin D₀ O) (hσ : D₀.inDom σ)
    (source : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat), VirtualOf C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → SourceAt C O σ₀ x)
    (companion : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat), VirtualOf C enc place (σ₀.push x) (v₀.push y) →
      (σ₀.push x).IsPrefix σ → (v₀.push y).IsPrefix v → Companion C O place σ₀ x v₀ y)
    (certified : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat), VirtualOf C enc place (σ₀.push x) (v₀.push y) →
      (σ₀.push x).IsPrefix σ → (v₀.push y).IsPrefix v →
      ∀ b', O.homeItem (O.orgRec x) = .replay b' → C.qualifiedReplay b' = true)
    (record : ∀ (D : TDiagramM) (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat) (hstep : VirtualOf C enc place (σ₀.push x) (v₀.push y))
      (pσ : (σ₀.push x).IsPrefix σ) (pv : (v₀.push y).IsPrefix v), D₀.Le D →
      Inv fullInd C O (ImageBase C O sel) D → SameOrigin D O → D.inDom (σ₀.push x) → D.inDom v₀ →
      ¬ D.inDom (v₀.push y) → (∀ b, y = .replay b → C.qualifiedReplay b = true) →
      RecordChain fullInd C O D place (source σ₀ x v₀ y hstep pσ pv) v₀ y)
    (wfHome : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat), VirtualOf C enc place (σ₀.push x) (v₀.push y) →
      (σ₀.push x).IsPrefix σ → (v₀.push y).IsPrefix v → CutWF C (O.home₁ (O.orgRec y)))
    (quotUnique : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat), VirtualOf C enc place (σ₀.push x) (v₀.push y) →
      (σ₀.push x).IsPrefix σ → (v₀.push y).IsPrefix v → QuotUniqueAt id C (v₀.push y))
    (bridges : ∀ (D : TDiagramM) (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat), VirtualOf C enc place (σ₀.push x) (v₀.push y) →
      (σ₀.push x).IsPrefix σ → (v₀.push y).IsPrefix v → D₀.Le D →
      Inv fullInd C O (ImageBase C O sel) D → SameOrigin D O → D.inDom (σ₀.push x) →
      ∀ (ht₀ : D.inDom v₀), ¬ D.inDom (v₀.push y) →
      ∀ s : VirtualSelection fullInd C O D v₀ y ht₀, ReservedBridge s ∧ BlockBridge s) :
    ∃ D' : TDiagramM, D₀.Le D' ∧ Inv fullInd C O (ImageBase C O sel) D' ∧ SameOrigin D' O ∧ D'.inDom v := by
  refine virtual_extends mono hv inv₀ so₀ hσ ?_
  intro D σ₀ v₀ x y hstep pσ pv le inv so hσx hv₀ fresh
  have comp := companion σ₀ x v₀ y hstep pσ pv
  let src := source σ₀ x v₀ y hstep pσ pv
  have ev : PushEvidence fullInd C O D place σ₀ x v₀ y :=
    ⟨certified σ₀ x v₀ y hstep pσ pv, src, comp, record D σ₀ x v₀ y hstep pσ pv le inv so hσx hv₀ fresh⟩
  have hc : Coherent D O := inv.coherent so
  have oeV : OriginEmbedding id O (σ₀.push x) (v₀.push y) place :=
    virtual_embedding hstep fun σ₁ x₁ v₁ y₁ h p₁ q₁ =>
      (companion σ₁ x₁ v₁ y₁ h (p₁.trans pσ) (q₁.trans pv)).reads.place
  have wfT : CutWF C (v₀.push y) := cutWF_virtual C enc encMono hstep (wfσ.of_prefix pσ)
  have orgInj₁ : OrgInj id O (v₀.push y) := by
    refine orgInj_of_cover (inv.orgInj _ hσx) oeV fun r' hr' => ?_
    obtain ⟨r, hr, hocc, -⟩ := VirtualOf.cells C enc hstep r' hr'
    exact ⟨r, hr, hocc⟩
  have wfH := wfHome σ₀ x v₀ y hstep pσ pv
  obtain ⟨s⟩ := select_virtual inv hc hv₀ hσx ev oeV wfH
  obtain ⟨reserved, block⟩ := bridges D σ₀ x v₀ y hstep pσ pv le inv so hσx hv₀ fresh s
  obtain ⟨ready, target⟩ := transport_virtual inv s wfH wfT (quotUnique σ₀ x v₀ y hstep pσ pv) reserved block
  obtain ⟨h₀x, h₁x, -⟩ := inv.home σ₀ x hσx
  have keep : ∀ {W : TWorld}, SameOrigin (D.extend (v₀.push y) W (TDiagramM.closes_push hv₀)) O :=
    sameOrigin_extend_push so hσx h₁x comp.origin comp.reads.place src _
  by_cases route : ∀ b, y = .replay b → C.qualifiedReplay b = true
  · obtain ⟨W, inv', -⟩ := transported_step inv (mono D) hv₀ fresh
      (ErasedBodyEvidence.of_not_submission hstep.not_submitted) route orgInj₁ ready (target route)
    exact ⟨W, inv', keep⟩
  · simp only [not_forall] at route
    obtain ⟨b, rfl, input⟩ := route
    obtain ⟨W, inv'⟩ := replay_block inv (mono D) hv₀ fresh (by simpa using input) orgInj₁ ready
    exact ⟨W, inv', keep⟩

theorem _root_.Leap.ModuleTheory.ModuleCut.IsPrefix.sub {a t : ModuleCut Nat} (p : a.IsPrefix t) :
    Sub a t := by
  induction p with
  | refl => exact Sub.refl' _
  | push x _ ih => exact .skip x ih

/-- Quotient uniqueness depends only on the rows' faces. -/
theorem QuotUniqueAt.of_rowsAgree {C : CaptureData Nat} {h h' : ModuleCut Nat} (hr : RowsAgree id h h')
    (u : QuotUniqueAt id C h') : QuotUniqueAt id C h := by
  have keep : h.quotCaptures id C ⊆ h'.quotCaptures id C := by
    intro q hq
    obtain ⟨r, hr', hq⟩ := List.mem_filterMap.mp hq
    obtain ⟨r', hm, hocc, hrow, -⟩ := RowsAgree.face (index := id) (RowsAgree.symm (index := id) hr) hr'
    exact List.mem_filterMap.mpr ⟨r', hm, by rw [hrow, hocc]; exact hq⟩
  intro c hc d hd o hk hf hf'
  exact u c (keep hc) d (keep hd) o hk hf hf'

/-- B1, quotient uniqueness at a virtual push: a prefix of the terminal virtual cut, whose rows agree
with the file base's, inherits the file base's quotient uniqueness (B6). -/
theorem quotUnique_virtual {C : CaptureData Nat} {v₀ v h : ModuleCut Nat} {y : ModuleItem Nat}
    (p : (v₀.push y).IsPrefix v) (rows : RowsAgree id v h) (u : QuotUniqueAt id C h) :
    QuotUniqueAt id C (v₀.push y) :=
  QuotUniqueAt.of_sub id C p.sub (QuotUniqueAt.of_rowsAgree rows u)

end Leap.ImageTheory
