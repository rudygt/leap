import Layered.Session.FootIn
import Layered.Session.FlushReady

/-!
# A queued job is ready against its predecessor cut

A job of the queue is checked in a physical world whose rows extend its predecessor cut's. Its key names and its
context's spellings name rows of that cut, and the cut's rows are closed under mention, so the check reads only rows
of the cut, and its safe rows belong to safe records.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe

namespace Layered.Session

/-- A safe row of a well-formed cut is a row of a safe record: a record submitted unsafe has no safe row. -/
theorem CutWF.safeRecord {h : Cut U32} (hwf : CutWF index h) :
    ∀ r ∈ h.rows index, RowView.Safe r.row → r.safeRecord = true := by
  induction hwf with
  | fresh e => intro r hr; simp [Cut.rows] at hr
  | @snoc h q _ _ _ _ _ _ hshape ih =>
    intro r hr hs
    simp only [Cut.rows, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ih r hr hs
    · unfold RecordView.placed at hr
      obtain ⟨⟨⟨k, rv⟩, i⟩, hmem, hm⟩ := List.mem_filterMap.mp hr
      obtain ⟨nm, -, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hin : (k, rv) ∈ q.rows := List.fst_mem_of_mem_zipIdx hmem
      cases hsub : q.submittedSafe with
      | true => rfl
      | false =>
        unfold RecordShape at hshape
        rw [hsub] at hshape
        split at hshape
        · exact hshape.elim
        · exact (hshape _ hin hs).elim
        all_goals simp_all

end Layered.Session
