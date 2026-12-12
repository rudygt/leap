module

public import ImageTheory.ImageBase

/-!
# The ledger of a file placement (B1, B2)

The ledger correspondence of a file placement has two parts. The read pairing of the source cut's
safe axioms with the file base's, each pair read at its own introducing capture as placed, is an
input (`LedgerReads`). The axiom images, the heads and types, follow at every morphism from the
presentation's world: the faces of a cut's safe axioms are those of its safe axiom rows
(`safeAxioms_face`), so each source axiom has an entry of the presentation, whose rows agree with the
source cut's; the presentation's ledger binds its occurrence to an axiom head, the morphism carries the
binding to the placed occurrence, and its entry map carries the type (`ledgerImageEq_of_reads`).
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- The read pairing of the safe axioms of a source cut `hS` and a file base `h` under a placement and
relocation, both ways, each pair's type read at its two introducing captures as placed. -/
structure LedgerReads (C : CaptureData Nat) (place : Placement → Placement) (reloc : Reloc)
    (hS h : ModuleCut Nat) : Prop where
  fwd : ∀ a ∈ hS.safeAxioms C, ∃ a' ∈ h.safeAxioms C, a'.occ = place a.occ ∧
    AxiomReadsPlaced C place reloc a a'
  bwd : ∀ a' ∈ h.safeAxioms C, ∃ a ∈ hS.safeAxioms C, a'.occ = place a.occ ∧
    AxiomReadsPlaced C place reloc a a'

theorem mem_baseAxioms {C : CaptureData Nat} {h : ModuleCut Nat} {rs : List (PlacedRow Nat)}
    {a : ModuleAxiom} :
    a ∈ baseAxioms C h rs ↔ ∃ r ∈ rs, r.safeRecord = true ∧ r.row.kind = .axiomRow ∧
      a = ⟨r.occ, (C.baseAxiomSite h r.occ).1, r.row, (C.baseAxiomSite h r.occ).2⟩ := by
  unfold baseAxioms
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, ha⟩
    refine ⟨r, hr, ?_⟩
    cases hs : r.safeRecord
    · simp [hs] at ha
    · cases hk : r.row.kind <;> simp [hs, hk] at ha
      exact ⟨rfl, rfl, ha.symm⟩
  · rintro ⟨r, hr, hs, hk, rfl⟩
    exact ⟨r, hr, by simp [hs, hk]⟩

/-- The faces of a cut's safe axioms are those of its safe axiom rows. -/
theorem safeAxioms_face {C : CaptureData Nat} :
    ∀ {k : ModuleCut Nat} {o : Placement} {d : RowView Nat},
      (∃ a ∈ k.safeAxioms C, a.occ = o ∧ a.row = d) ↔
        (∃ r ∈ k.rows id, r.occ = o ∧ r.row = d ∧ r.safeRecord = true ∧ r.row.kind = .axiomRow)
  | .fresh _, _, _ => by simp [ModuleCut.safeAxioms, ModuleCut.rows]
  | .fileBase .., _, _ | .thawBase .., _, _ => by
    constructor
    · rintro ⟨a, ha, rfl, rfl⟩
      obtain ⟨r, hr, hs, hk, rfl⟩ := mem_baseAxioms.mp ha
      exact ⟨r, hr, rfl, rfl, hs, hk⟩
    · rintro ⟨r, hr, rfl, rfl, hs, hk⟩
      exact ⟨_, mem_baseAxioms.mpr ⟨r, hr, hs, hk, rfl⟩, rfl, rfl⟩
  | .push t x, o, d => by
    have ih := safeAxioms_face (C := C) (k := t) (o := o) (d := d)
    constructor
    · rintro ⟨a, ha, hocc, hrow⟩
      rcases List.mem_append.mp ha with old | new
      · obtain ⟨r, hr, e⟩ := ih.mp ⟨a, old, hocc, hrow⟩
        exact ⟨r, List.mem_append_left _ hr, e⟩
      · obtain ⟨r, hr, hs, hk, rfl⟩ := mem_axiomsOf.mp new
        exact ⟨r, List.mem_append_right _ hr, hocc, hrow, hs, hk⟩
    · rintro ⟨r, hr, hocc, hrow, hs, hk⟩
      rcases List.mem_append.mp hr with old | new
      · obtain ⟨a, ha, e⟩ := ih.mpr ⟨r, old, hocc, hrow, hs, hk⟩
        exact ⟨a, List.mem_append_left _ ha, e⟩
      · exact ⟨_, List.mem_append_right _ (mem_axiomsOf.mpr ⟨r, new, hs, hk, rfl⟩), hocc, hrow⟩

/-- An axiom of a cut's ledger, carried by a morphism out of the cut's world: the image occurrence
holds the mapped head, with the mapped type. -/
theorem axiomImage_of_ledger {C : CaptureData Nat} {D : TDiagramM} {σ : ModuleCut Nat}
    {hσ : D.inDom σ} (led : LedgerM C D σ hσ) {W : TWorld} {φ : Placement → Placement}
    (m : WMor (D.world σ hσ) W φ) {ap : ModuleAxiom} (hap : ap ∈ σ.safeAxioms C) :
    AxiomImage m.ρ ap.occ (φ ap.occ) := by
  obtain ⟨-, -, η, -, -, hco, -, -⟩ := led.1 ap hap
  exact ⟨_, η, hco, m.coord _ _ hco, EnvMap.get_constType m.env η⟩

/-- The ledger correspondence of a file placement at any morphism from the presentation's world,
from the read pairing and the presentation's ledger. -/
theorem ledgerImageEq_of_reads {C : CaptureData Nat} {D : TDiagramM} {σ : ModuleCut Nat}
    {hσ : D.inDom σ} (led : LedgerM C D σ hσ) {W : TWorld} {place : Placement → Placement}
    (m : WMor (D.world σ hσ) W place) {reloc : Reloc} {hS h : ModuleCut Nat}
    (rowsSP : RowsAgree id hS σ) (reads : LedgerReads C place reloc hS h) :
    LedgerImageEq C place reloc m.ρ hS h := by
  have image : ∀ a ∈ hS.safeAxioms C, AxiomImage m.ρ a.occ (place a.occ) := by
    intro a ha
    obtain ⟨r, hr, hoccr, -, hs, hk⟩ := (safeAxioms_face (C := C)).mp ⟨a, ha, rfl, rfl⟩
    obtain ⟨rp, hrp, hoccp, hrowp, hsafep⟩ :=
      RowsAgree.face (index := id) (RowsAgree.symm (index := id) rowsSP) hr
    obtain ⟨ap, hap, hocca, -⟩ := (safeAxioms_face (C := C)).mpr
      ⟨rp, hrp, rfl, rfl, by rw [hsafep, hs], by rw [hrowp, hk]⟩
    have := axiomImage_of_ledger led m hap
    rw [hocca, hoccp, hoccr] at this
    exact this
  refine ⟨fun a ha => ?_, fun a' ha' => ?_⟩
  · obtain ⟨a', ha', hocc, rd⟩ := reads.fwd a ha
    exact ⟨a', ha', hocc, by rw [hocc]; exact image a ha, rd⟩
  · obtain ⟨a, ha, hocc, rd⟩ := reads.bwd a' ha'
    exact ⟨a, ha, hocc, by rw [hocc]; exact image a ha, rd⟩

end Leap.ImageTheory
