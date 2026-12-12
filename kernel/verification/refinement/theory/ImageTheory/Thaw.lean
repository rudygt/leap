module

public import ImageTheory.CutExt
public import ImageTheory.Inverse

/-!
# Thaws

Image theory B3 (`thaw_world`), the parts that do not read the diagram invariant: a thaw base
carries exactly its producer's rows, so by B1a it is catalogued, coupled, quotient-unique and
origin-injective exactly when the producer's cut is (B6 for a thaw is the quotient clause); and a
thaw's world is its producer's, related to it by the identity morphism in both directions.
-/

@[expose] public section

namespace Leap.ImageTheory

open Metalean Leap.SessionTheory Leap.ModuleTheory Layered.Check

variable {H : Type} (index : H → Nat) (C : CaptureData H)

theorem rows_thawBase (e t f i : Nat) (rs : List (PlacedRow H)) :
    (ModuleCut.thawBase e t f i rs).rows index = rs := rfl

theorem rows_fileBase (e a : Nat) (rs : List (PlacedRow H)) :
    (ModuleCut.fileBase e a rs).rows index = rs := rfl

/-- A thaw base of the producer cut `w` has the quotient uniqueness and origin injectivity of
`w`, and is coupled in `W` when `w` is and each read site the thaw demands beyond its installed
fields is demanded at `w` too or is reserved directly (two thaws of one freeze can demand
different sites). -/
theorem thaw_transfer {w : ModuleCut H} {e t f i : Nat} {rs : List (PlacedRow H)}
    (hrows : w.rows index = rs) {W : TWorld}
    (hcov : ∀ o site, NotInstalled site → C.entryDemand (.thawBase e t f i rs) o site →
      C.entryDemand w o site ∨
        Reserved W (TWorld.chkAt W (capAt index C (.thawBase e t f i rs) o site)))
    (S : CutSemM index C w W) (O : Origins H) :
    CutSemM index C (.thawBase e t f i rs) W ∧
      (QuotUniqueAt index C (.thawBase e t f i rs) ↔ QuotUniqueAt index C w) ∧
      (OrgInj index O (.thawBase e t f i rs) ↔ OrgInj index O w) := by
  have hr : RowsAgree index w (.thawBase e t f i rs) :=
    RowsAgree.of_mem index (by intro r; rw [rows_thawBase, hrows])
  have hr' := hr.symm
  exact ⟨cutSemM_transfer index C hr hcov S, quotUniqueAt_ext index C hr', orgInj_ext index O hr'⟩

theorem thaw_catOKM {w : ModuleCut Nat} {e t f i : Nat} {rs : List (PlacedRow Nat)}
    (hrows : w.rows id = rs) (W : TWorld) : CatOKM (.thawBase e t f i rs) W ↔ CatOKM w W :=
  catOKM_ext (RowsAgree.of_mem id (by intro r; rw [rows_thawBase, hrows])) W

end Leap.ImageTheory
