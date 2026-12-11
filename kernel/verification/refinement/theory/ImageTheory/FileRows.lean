module

public import ImageTheory.Representative
public import ImageTheory.FileLedger

/-!
# A file placement from its physical fields (B2)

A selected source of a file acquisition comes with the physical fields of its placement onto the
file base: one placement and relocation, injective on the source's rows, each source row placed at a
file row and each file row the placement of a source row, origins kept, references and quotient
captures placed (`FileRows`). With the source's presentation and the file's terminal virtual cut in
an invariant diagram whose origins are identified, coherence (B4) gives the world morphism from the
presentation into the terminal world over that placement; it is onto the terminal's heads and keeps
the roles of the placed rows. With the read pairing of the two ledgers (whose heads and types follow
from the presentation's ledger) this is a file placement into the reseeded terminal world (`filePlacement_of_rows`), for every selected source of
the acquisition, the representative included.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- The physical fields of a file placement of the source cut `hS` onto the file base `h`. -/
structure FileRows (C : CaptureData Nat) (O : Origins Nat) (hS h : ModuleCut Nat) where
  place : Placement → Placement
  reloc : Reloc
  injective : Set.InjOn place {o | o ∈ (hS.rows id).map (·.occ)}
  records : ∀ r ∈ hS.rows id, ∃ r' ∈ h.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
    RowPlaced r.cells r'.cells reloc r.row r'.row
  onto : ∀ r' ∈ h.rows id, ∃ r ∈ hS.rows id, r'.occ = place r.occ
  origin : ∀ r ∈ hS.rows id, O.org (place r.occ) = O.org r.occ
  uses : ∀ r ∈ hS.rows id, ∀ r' ∈ h.rows id, r'.occ = place r.occ → ∀ site, RowReadSite.InRow r.row site →
    RefsPlacedAt place reloc (capAt id C hS r.occ (.installed site))
      (capAt id C h r'.occ (.installed (RowReadSite.reloc reloc site))) (RowOperand r) (RowSpelling r)
  quotient : ∀ r ∈ hS.rows id, ∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)

theorem _root_.Leap.ModuleTheory.CutWF.rowsWF_fileBase {C : CaptureData Nat} {e a : Nat}
    {rs : List (PlacedRow Nat)} (wf : CutWF C (.fileBase e a rs)) :
    CutRowsWF id C (.fileBase e a rs) := by
  cases wf; assumption

/-- Each row of the file base stands at the placement of a source row with the same safety, when
the file base's placements are distinct. -/
theorem FileRows.back {C : CaptureData Nat} {O : Origins Nat} {hS h : ModuleCut Nat}
    (rows : FileRows C O hS h) (nodup : ((h.rows id).map (·.occ)).Nodup) :
    ∀ r' ∈ h.rows id, ∃ r ∈ hS.rows id, r'.occ = rows.place r.occ ∧ r'.safeRecord = r.safeRecord := by
  intro r' hr'
  obtain ⟨r, hr, hocc⟩ := rows.onto r' hr'
  obtain ⟨r'', hr'', hocc', hsafe, -⟩ := rows.records r hr
  have same : r'' = r' := List.inj_on_of_nodup_map nodup hr'' hr' (hocc'.trans hocc.symm)
  subst same
  exact ⟨r, hr, hocc, hsafe⟩

/-- B2: a selected source of a file acquisition, whose presentation in the diagram has the source
cut's rows, with the physical fields of its placement onto the file base, is placed onto the file
base into the reseeded world of the terminal virtual cut, whose rows agree with the file base's,
given the read pairing of the two ledgers. -/
theorem filePlacement_of_rows {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {sel : ImageSelection} {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    (so : SameOrigin D O) {hS σ v : ModuleCut Nat} {e a : Nat} {rs : List (PlacedRow Nat)}
    (hσ : D.inDom σ) (rooted : ∃ e, σ.root = .fresh e) (hvD : D.inDom v)
    (rowsSP : RowsAgree id hS σ) (rowsVH : RowsAgree id v (.fileBase e a rs))
    (wfH : CutWF C (.fileBase e a rs)) (rows : FileRows C O hS (.fileBase e a rs))
    (reads : LedgerReads C rows.place rows.reloc hS (.fileBase e a rs)) :
    Nonempty (FilePlacement C O D hS σ (.fileBase e a rs) (D.world σ hσ) (D.world v hvD).reseed) := by
  have hc : Coherent D O := inv.coherent so
  have catσ : CatOKM σ (D.world σ hσ) := (inv.«ok» σ hσ).1.2.2.1
  have catV : CatOKM v (D.world v hvD) := (inv.«ok» v hvD).1.2.2.1
  have occS : ∀ o, o ∈ (hS.rows id).map (·.occ) ↔ o ∈ (σ.rows id).map (·.occ) :=
    RowsAgree.occ (index := id) rowsSP
  have occV : ∀ o, o ∈ (v.rows id).map (·.occ) ↔ o ∈ ((ModuleCut.fileBase e a rs).rows id).map (·.occ) :=
    RowsAgree.occ (index := id) rowsVH
  have back := rows.back wfH.rowsWF_fileBase.1
  -- the presentation embeds into the terminal cut over the placement
  have oe : OriginEmbedding id O σ v rows.place := by
    intro o ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((occS o).mpr ho)
    obtain ⟨r', hr', hocc, -⟩ := rows.records r hr
    exact ⟨(occV _).mpr (List.mem_map.mpr ⟨r', hr', hocc⟩), rows.origin r hr⟩
  obtain ⟨m⟩ := coherence_image inv hc _ _ le_rfl hσ v hvD rows.place oe
  -- each terminal row stands at the placement of a presentation row with the same safety
  have backV : ∀ r' ∈ v.rows id, ∃ r ∈ σ.rows id, r'.occ = rows.place r.occ ∧
      r'.safeRecord = r.safeRecord := by
    intro r' hr'
    obtain ⟨rh, hrh, hocc, -, hsafe⟩ :=
      RowsAgree.face (index := id) (RowsAgree.symm (index := id) rowsVH) hr'
    obtain ⟨rS, hrS, hocc', hsafe'⟩ := back rh hrh
    obtain ⟨rp, hrp, hocc'', -, hsafe''⟩ :=
      RowsAgree.face (index := id) (RowsAgree.symm (index := id) rowsSP) hrS
    exact ⟨rp, hrp, by rw [← hocc, hocc', hocc''], by rw [← hsafe, hsafe', hsafe'']⟩
  have injσ : Set.InjOn rows.place {o | o ∈ (σ.rows id).map (·.occ)} :=
    fun a ha b hb hab => rows.injective ((occS a).mpr ha) ((occS b).mpr hb) hab
  exact ⟨{ place := rows.place
           reloc := rows.reloc
           injective := rows.injective
           records := rows.records
           onto := rows.onto
           origin := rows.origin
           uses := rows.uses
           quotient := rows.quotient
           map := m.toReseed
           ontoHeads := ontoHeads_of_chain m catσ catV (fun η => inv.former v hvD η) backV
           roles := fun r hr => by
             obtain ⟨rp, hrp, hocc, -, -⟩ :=
               RowsAgree.face (index := id) (RowsAgree.symm (index := id) rowsSP) hr
             have := roles_of_chain m catσ catV injσ backV rp hrp
             rw [hocc] at this
             exact this
           ledger := ledgerImageEq_of_reads (inv.«ok» σ hσ).1.2.2.2 m.toReseed rowsSP reads
           chain := ⟨rooted, hσ, rfl⟩ }⟩

end Leap.ImageTheory
