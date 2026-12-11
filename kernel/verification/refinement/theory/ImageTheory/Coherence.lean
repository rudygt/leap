module

public import ImageTheory.Chain
public import ImageTheory.Inverse

/-!
# Coherence at initial bases (B4, base cases)

A morphism out of a thaw base is a morphism out of its producer, whose world it is. A morphism out of
a file base is a morphism out of the representative's presentation composed with the inverse of the
placement's world morphism (B1b): the placement's head map is onto the base's heads, and every bound
placement of the base is the placement of exactly one row of the source.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

open Classical in
/-- The inverse of a file placement on the base's rows: the source row placed at each base row. -/
noncomputable def FilePlacement.back {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W)
    (o : Placement) : Placement :=
  if e : ∃ r ∈ hS.rows id, p.place r.occ = o then e.choose.occ else o

theorem FilePlacement.back_place {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W)
    {r : PlacedRow Nat} (hr : r ∈ hS.rows id) : p.back (p.place r.occ) = r.occ := by
  have e : ∃ r' ∈ hS.rows id, p.place r'.occ = p.place r.occ := ⟨r, hr, rfl⟩
  unfold FilePlacement.back
  rw [dite_eq_left_of_eq_true (eq_true e)]
  exact p.injective (List.mem_map_of_mem e.choose_spec.1) (List.mem_map_of_mem hr) e.choose_spec.2

/-- B1b at a file base: the placement's world morphism has an inverse over `back`. -/
theorem FilePlacement.inverse {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W)
    (cat : CatOKM h W) : Nonempty (WMor W Ws p.back) := by
  refine ⟨wmorInverse p.map p.ontoHeads p.back fun o rc hc => ?_⟩
  have ho := cat.occ hc
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp ho
  obtain ⟨r, hr, hocc⟩ := p.onto r' hr'
  rw [hocc, p.back_place hr]
  have roles := p.roles r hr
  rw [← hocc, hc] at roles
  obtain ⟨rc₀, h₀, -⟩ := Option.map_eq_some_iff.mp roles.symm
  exact ⟨⟨rc₀, h₀⟩, rfl⟩

/-- B4 at a thaw base: a morphism out of its producer is one out of the thaw. -/
theorem thaw_base_wmor {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection} {D : TDiagramM}
    {e t f i : Nat} {rs : List (PlacedRow Nat)} (hh : D.inDom (.thawBase e t f i rs))
    (base : ImageBase C O sel D (.thawBase e t f i rs) hh) {Wt : TWorld} {φ : Placement → Placement}
    (m : ∀ hw : D.inDom (sel.producer (.thawBase e t f i rs)), WMor (D.world _ hw) Wt φ) :
    Nonempty (WMor (D.world _ hh) Wt φ) := by
  obtain ⟨hw, hworld, -, -⟩ := base
  rw [hworld]
  exact ⟨m hw⟩

/-- B4 at a file base: a morphism out of the representative's presentation, composed with the
inverse of its placement, is one out of the file base. -/
theorem file_base_wmor {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {e a : Nat} {rs : List (PlacedRow Nat)} (hh : D.inDom (.fileBase e a rs))
    (cat : CatOKM (.fileBase e a rs) (D.world _ hh)) {rep : SourceNode} (hhP : D.inDom rep.presentation)
    (p : FilePlacement C O D rep.cut rep.presentation (.fileBase e a rs) (D.world _ hhP) (D.world _ hh))
    {Wt : TWorld} {φ : Placement → Placement} (n : WMor (D.world _ hhP) Wt φ) :
    Nonempty (WMor (D.world _ hh) Wt (φ ∘ p.back)) := by
  obtain ⟨inv⟩ := p.inverse cat
  exact ⟨n.comp inv⟩

theorem root_isPrefix : ∀ t : ModuleCut Nat, t.root.IsPrefix t
  | .fresh _ | .fileBase .. | .thawBase .. => .refl _
  | .push h x => .push x (root_isPrefix h)

theorem root_ne_push : ∀ (t h : ModuleCut Nat) (x : ModuleItem Nat), t.root ≠ h.push x
  | .fresh _, _, _ | .fileBase .., _, _ | .thawBase .., _, _ => nofun
  | .push h' _, h, x => root_ne_push h' h x

/-- A row of a cut belongs to one of its pushed items or to its initial cut. -/
theorem rows_split : ∀ (t : ModuleCut Nat) {o : Placement}, o ∈ (t.rows id).map (·.occ) →
    (∃ (a : ModuleCut Nat) (x : ModuleItem Nat), (a.push x).IsPrefix t ∧ ∃ r ∈ x.rows id, r.occ = o) ∨
      o ∈ (t.root.rows id).map (·.occ)
  | .fresh _, _, ho => .inr ho
  | .fileBase .., _, ho => .inr ho
  | .thawBase .., _, ho => .inr ho
  | .push h x, o, ho => by
    rw [ModuleCut.rows, List.map_append] at ho
    rcases List.mem_append.mp ho with old | new
    · rcases rows_split h old with ⟨a, y, p, r⟩ | base
      · exact .inl ⟨a, y, .push x p, r⟩
      · exact .inr base
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp new
      exact .inl ⟨h, x, .refl _, r, hr, rfl⟩

/-- B4, the reach into any cut: a home whose item has a row standing for a row of a cut maps into
that cut over an origin embedding. A row of a pushed item reaches through its home; a row of a thaw
base through its producer, earlier in the rank; a row of a file base through the representative's
presentation and its placement. -/
theorem home_reach_image {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D) (hc : Coherent D O) :
    ∀ (n : Nat) (t : ModuleCut Nat), sel.rank t.root ≤ n → ∀ (ht : D.inDom t) (κ : O.OrgRec)
      (h₁ : D.inDom (O.home₁ κ)) {r : PlacedRow Nat}, r ∈ (O.homeItem κ).rows id →
      ∀ {p : Placement}, p ∈ (t.rows id).map (·.occ) → O.org p = O.org r.occ →
      ∃ ψ, OriginEmbedding id O (O.home₁ κ) t ψ ∧ Nonempty (WMor (D.world _ h₁) (D.world t ht) ψ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro t hrank ht κ h₁ r hr p hp horg
  rcases rows_split t hp with ⟨a, x, pre, r', hr', rfl⟩ | base
  · have hx := pre.inDom ht
    have hκ := hc.sameOrigin a x hx κ h₁ r' hr' r hr horg
    subst hκ
    obtain ⟨_, h₁', φt, _, _, _, oe, _, _, mt₁, _⟩ := hc.home a x hx
    obtain ⟨pfx⟩ := prefix_wmor hc pre ht
    exact ⟨φt, oe.mono (fun _ h => h) (fun _ h => pre.occs h), ⟨pfx.comp mt₁⟩⟩
  · have preB := root_isPrefix t
    have hb := preB.inDom ht
    obtain ⟨pfx⟩ := prefix_wmor hc preB ht
    have toT : ∀ {ψ}, OriginEmbedding id O (O.home₁ κ) t.root ψ →
        Nonempty (WMor (D.world _ h₁) (D.world _ hb) ψ) →
        ∃ ψ, OriginEmbedding id O (O.home₁ κ) t ψ ∧ Nonempty (WMor (D.world _ h₁) (D.world t ht) ψ) :=
      fun oe ⟨m⟩ => ⟨_, oe.mono (fun _ h => h) (fun _ h => preB.occs h), ⟨(pfx.comp m).congr fun _ _ _ => rfl⟩⟩
    have notPush := root_ne_push t
    revert hb base hrank toT notPush
    cases t.root with
    | fresh e => intro _ base; simp [ModuleCut.rows] at base
    | push h x => intro _ _ _ _ notPush; exact absurd rfl (notPush h x)
    | thawBase e t' f i rs =>
      intro hrank base hb toT _
      have imgB : ImageBase C O sel D (.thawBase e t' f i rs) hb := (inv.«ok» _ hb).1.1
      obtain ⟨hw, hworld, rows, -, rankLt⟩ := imgB
      have hpW : p ∈ ((sel.producer (.thawBase e t' f i rs)).rows id).map (·.occ) := by
        rw [rows]; exact base
      obtain ⟨ψ, oe, ⟨m⟩⟩ := ihn _ (lt_of_lt_of_le rankLt hrank) _ le_rfl hw κ h₁ hr hpW horg
      refine toT (ψ := ψ) (fun o ho => ?_) ⟨?_⟩
      · obtain ⟨hm, hg⟩ := oe o ho; exact ⟨by rw [← rows]; exact hm, hg⟩
      · rw [hworld]; exact m
    | fileBase e a rs =>
      intro hrank base hb toT _
      have imgB : ImageBase C O sel D (.fileBase e a rs) hb := (inv.«ok» _ hb).1.1
      obtain ⟨placed, ⟨rep, rest, hnodes, hhP, pl, -, -⟩, -⟩ := imgB
      obtain ⟨-, -, -, rowsP, -⟩ := placed rep (by rw [hnodes]; exact List.mem_cons_self ..)
      obtain ⟨eP, rootP⟩ := pl.chain.rooted
      obtain ⟨r'', hr'', rfl⟩ := List.mem_map.mp base
      obtain ⟨rs', hrs', hocc⟩ := pl.onto r'' hr''
      have hpP : rs'.occ ∈ (rep.presentation.rows id).map (·.occ) :=
        (rowsP.occ id _).mpr (List.mem_map_of_mem hrs')
      have horg' : O.org rs'.occ = O.org r.occ := by
        rw [← pl.origin rs' hrs', ← hocc]; exact horg
      obtain ⟨ψ, oe, ⟨m⟩⟩ := home_reach hc hhP rootP κ h₁ hr hpP horg'
      refine toT (ψ := pl.place ∘ ψ) (fun o ho => ?_) ⟨pl.map.comp m⟩
      obtain ⟨hm, hg⟩ := oe o ho
      obtain ⟨s, hs, hso⟩ := List.mem_map.mp ((rowsP.occ id _).mp hm)
      obtain ⟨s', hs', hocc', -, -⟩ := pl.records s hs
      refine ⟨?_, ?_⟩
      · simp only [Function.comp]; rw [← hso, ← hocc']; exact List.mem_map_of_mem hs'
      · simp only [Function.comp]; rw [← hso, pl.origin s hs, hso, hg]

/-- From a cut that begins at a fresh input into any cut, a morphism over each origin embedding: C1's
induction with the reach into any cut. -/
theorem coherence_fresh_rooted {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {sel : ImageSelection} {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    (hc : Coherent D O) :
    ∀ (u : ModuleCut Nat) (hu : D.inDom u) {e : Nat}, u.root = .fresh e →
    ∀ (t : ModuleCut Nat) (ht : D.inDom t) φ, OriginEmbedding id O u t φ →
      Nonempty (WMor (D.world u hu) (D.world t ht) φ) := by
  intro u
  induction u with
  | fresh e =>
    intro hu _ _ t ht φ _
    rw [inv.fresh e hu]
    exact ⟨WMor.fromFresh (hc.cat t ht) φ⟩
  | fileBase | thawBase => intro _ _ h; cases h
  | push u₀ y ih =>
    intro hu _ hroot t ht φ oe
    obtain ⟨n₀⟩ := ih (D.closed hu) hroot t ht φ (oe.mono (fun _ h => occ_push_left h) (fun _ h => h))
    exact coherence_step hc hu ht oe n₀ fun h₁ r hr p hp horg =>
      home_reach_image inv hc _ t le_rfl ht _ h₁ hr hp horg

/-- B4: in an invariant diagram whose initial bases take the image base case, between any two cuts,
whatever their bases, a morphism over each origin embedding. By strong induction on the rank of the
source cut's base and, at one rank, on the cut: a fresh base is the private seed, a thaw goes to its
producer (earlier in the rank), a file base goes through the inverse of the representative's
placement to its presentation (which begins at a fresh input), and a pushed item is C1's step.
`Coherent D O` is `Inv.coherent` with the selected history's `sameOrigin` fact: an item whose row
shares an origin with a row of a home item has that home's origin record. -/
theorem coherence_image {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D) (hc : Coherent D O) :
    ∀ (n : Nat) (u : ModuleCut Nat), sel.rank u.root ≤ n → ∀ (hu : D.inDom u) (t : ModuleCut Nat)
      (ht : D.inDom t) φ, OriginEmbedding id O u t φ →
      Nonempty (WMor (D.world u hu) (D.world t ht) φ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro u
  induction u with
  | fresh e =>
    intro _ hu t ht φ _
    rw [inv.fresh e hu]
    exact ⟨WMor.fromFresh (hc.cat t ht) φ⟩
  | fileBase e a rs =>
    intro _ hu t ht φ oe
    have base : ImageBase C O sel D (.fileBase e a rs) hu := (inv.«ok» _ hu).1.1
    obtain ⟨placed, ⟨rep, rest, hnodes, hhP, p, -, -⟩, -⟩ := base
    obtain ⟨-, -, -, rowsP, -⟩ := placed rep (by rw [hnodes]; exact List.mem_cons_self ..)
    obtain ⟨eP, rootP⟩ := p.chain.rooted
    have oeP : OriginEmbedding id O rep.presentation t (φ ∘ p.place) := by
      intro o ho
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((rowsP.occ id o).mp ho)
      obtain ⟨r', hr', hocc, -, -⟩ := p.records r hr
      obtain ⟨hmem, horg⟩ := oe (p.place r.occ) (hocc ▸ List.mem_map_of_mem hr')
      exact ⟨hmem, horg.trans (p.origin r hr)⟩
    obtain ⟨nP⟩ := coherence_fresh_rooted inv hc rep.presentation hhP rootP t ht _ oeP
    obtain ⟨m⟩ := file_base_wmor hu (inv.«ok» _ hu).1.2.2.1 hhP p nP
    refine ⟨m.congr fun o rc hco => ?_⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp (((inv.«ok» _ hu).1.2.2.1).occ hco)
    obtain ⟨r, hr, hocc⟩ := p.onto r' hr'
    simp only [Function.comp, hocc, p.back_place hr]
  | thawBase e t' f i rs =>
    intro hrank hu t ht φ oe
    have base : ImageBase C O sel D (.thawBase e t' f i rs) hu := (inv.«ok» _ hu).1.1
    obtain ⟨hw, hworld, rows, -, rankLt⟩ := base
    have oeW : OriginEmbedding id O (sel.producer (.thawBase e t' f i rs)) t φ := by
      intro o ho
      exact oe o (by rw [rows] at ho; exact ho)
    rw [hworld]
    exact ihn _ (lt_of_lt_of_le rankLt hrank) _ le_rfl hw t ht φ oeW
  | push u₀ y ih =>
    intro hrank hu t ht φ oe
    obtain ⟨n₀⟩ := ih hrank (D.closed hu) t ht φ (oe.mono (fun _ h => occ_push_left h) (fun _ h => h))
    exact coherence_step hc hu ht oe n₀ fun h₁ r hr p hp horg =>
      home_reach_image inv hc _ t le_rfl ht _ h₁ hr hp horg

/-- B4, composition: the morphisms of `coherence_image` compose. Through any intermediate cut, the
composite agrees with every direct morphism on the source's rows and on heads. -/
theorem coherence_image_comp {O : Origins Nat} {D : TDiagramM} (hc : Coherent D O)
    {u t v : ModuleCut Nat} (hu : D.inDom u) (ht : D.inDom t) (hv : D.inDom v)
    {φ ψ χ : Placement → Placement} (oe₁ : OriginEmbedding id O u t φ)
    (oe₂ : OriginEmbedding id O t v ψ) (oe₃ : OriginEmbedding id O u v χ)
    (m₁ : WMor (D.world u hu) (D.world t ht) φ) (m₂ : WMor (D.world t ht) (D.world v hv) ψ)
    (m₃ : WMor (D.world u hu) (D.world v hv) χ) :
    (∀ o ∈ (u.rows id).map (·.occ), ψ (φ o) = χ o) ∧ (m₂.comp m₁).ρ = m₃.ρ :=
  ⟨OriginEmbedding.unique id (hc.orgInj v hv) (oe₂.comp id oe₁) oe₃,
    origin_morphism_unique _ m₃ (oe₂.comp id oe₁) oe₃ (hc.cat u hu) (hc.orgInj v hv)
      (fun η => hc.former u hu η)⟩

end Leap.ImageTheory
