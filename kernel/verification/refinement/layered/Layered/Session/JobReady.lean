import Layered.Session.FootIn
import Layered.Session.FlushReady
import Layered.Session.ValidateKind
import Layered.Check.FlushBatchAdmit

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

/-- Structural decoding of the key cells is structural decoding in their view. -/
theorem av_of_keyDenotes {a : CapturedArenas} {s : U32} {nm : Lean.Name} (h : NameKeyDenotes a.keys s nm) :
    NameDenotes index (av a).key s nm := by
  induction h with
  | root hk => exact .root (Option.bind_eq_some_iff.mpr ⟨_, hk, rfl⟩)
  | str hk hs _ ih => exact .str (Option.bind_eq_some_iff.mpr ⟨_, hk, by simp [keyV, hs]⟩) ih
  | num hk _ ih => exact .num (Option.bind_eq_some_iff.mpr ⟨_, hk, rfl⟩) ih

/-- A queued job is ready against its predecessor cut, in the static world of its input and its own context, for any
generation context that resolves each fixed spelling as the job's context does and matches its known slots. Its type
and value name rows of the cut (`dependencies`, through `tree`), its context's spellings do (`spell`), the cut's rows
are closed under mention, and each row of the cut is the input's row at its name. The input's world also holds the
rows of later queue records, but `rowAt` cannot read one of them as a prefix row: a slot denoting a prefix row's name
is that row's slot (`denotes_inj`), and the names of the whole cut are distinct (`CutWF`). `hg` asks for a kernel
spelling text at every fixed spelling, which the native group spellings do not have, so no `g` meets it as stated:
the generation context of a job at the native group spellings is open. -/
theorem JobOf.ready {H : HistoryCut} {Q : List SubmittedRecord} {inp : parse.Input} {rows : U32 → Option env.Decl}
    {s : JobSlot} (hcr : CutReach H Q inp) (hcat : PhysicalCatalogueEq inp (cutInstalledEntries (H.appendSubmitted Q)))
    (hkeys : NameKeysOK inp.env) (hj : JobOf H Q inp rows s) {g : GenContextC}
    (hg : ∀ sp ∈ fixedSpellings, ∃ text : Str, SpellingText text ∧ bv text = joinBytes sp ∧
      synthetic.resolve inp.env s.job.context text = Result.ok (g.resolve sp))
    (hknown : GenKnownMatch (staticWorld inp.t inp.env s.job.context s.job.context.known) g) :
    Ready (v (H.appendSubmitted (Q.take s.idx))) (captureArenas inp)
      (staticWorld inp.t inp.env s.job.context s.job.context.known) g
      (DeclInputNames (staticWorld inp.t inp.env s.job.context s.job.context.known) s.job.decl s.job.value) := by
  have hsplit : H.appendSubmitted Q = (H.appendSubmitted (Q.take s.idx)).appendSubmitted (Q.drop s.idx) := by
    conv_lhs => rw [← List.take_append_drop s.idx Q]
    rw [appendSubmitted_append]
  have full : ∀ {r}, r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index →
      r ∈ (v (H.appendSubmitted Q)).rows index := fun hr => by
    rw [hsplit]
    exact rows_appendSubmitted _ hr
  have cellsLe : ∀ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index, CellsLe r.cells (av (captureArenas inp)) :=
    fun r hr => hcr.cells r (full hr)
  have nodeEq : ∀ e nd, (staticWorld inp.t inp.env s.job.context s.job.context.known).node e = some nd ↔
      (captureArenas inp).nodes e.val = some nd := fun _ _ => Iff.rfl
  have pre := hj.preCells hcr
  -- The rows before the job lie in the cells captured before its submission.
  have beforeLe : ∀ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index,
      CellsLe r.cells (av s.q.captured.preArenas) := by
    have hv : H.appendSubmitted Q =
        ((H.appendSubmitted (Q.take s.idx)).snoc s.q).appendSubmitted (Q.drop (s.idx + 1)) := by
      conv_lhs => rw [hj.split]
      rw [appendSubmitted_append]
      rfl
    have hwf : CutWF index (v ((H.appendSubmitted (Q.take s.idx)).snoc s.q)) :=
      cutWF_of_appendSubmitted (Q.drop (s.idx + 1)) (hv ▸ hcr.wf)
    change CutWF index ((v (H.appendSubmitted (Q.take s.idx))).snoc (qv s.q)) at hwf
    cases hwf with
    | snoc _ _ _ _ _ hbefore _ => exact hbefore
  have rowAt : ∀ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index, ∀ m,
      decodeName index (av (captureArenas inp)) m = some r.name →
      ∃ d, (staticWorld inp.t inp.env s.job.context s.job.context.known).decl m = some d ∧
        viewRow d = RowView.toInfo r.row := by
    intro r hr m hm
    obtain ⟨k, d, hk, hrow, hden⟩ := decl_of_row hcr.cells hcat (full hr)
    obtain rfl := denotes_inj hkeys.tables (keyDenotes_of_decode hm) hden
    have hrows := hj.env.table.map m
    rw [hk] at hrows
    refine ⟨declInfo d, by rw [staticWorld_decl_rows hj.env, ← Result.ok_injective hrows]; rfl, ?_⟩
    rw [hrow]
    rfl
  have fixedOf : ∀ sp n, g.resolve sp = some n → sp ∈ fixedSpellings := fun sp n hres => by
    by_contra hns
    rw [g.domainOnly sp hns] at hres
    cases hres
  have spellRow : ∀ sp n, g.resolve sp = some n →
      ∃ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index,
        decodeName index (av (captureArenas inp)) n = some r.name := by
    intro sp n hres
    obtain ⟨text, hst, -, hctx⟩ := hg sp (fixedOf sp n hres)
    rw [hres] at hctx
    obtain ⟨-, r, hr, hdec⟩ := (hj.spell text hst n).mp hctx
    exact ⟨r, hr, decodeName_mono index pre hdec⟩
  have prefixWF : CutWF index (v (H.appendSubmitted (Q.take s.idx))) :=
    cutWF_of_appendSubmitted (Q.drop s.idx) (hsplit ▸ hcr.wf)
  refine
    { cellsLe := cellsLe
      canon := fun m m' nm hm hm' => denotes_inj hkeys.tables (keyDenotes_of_decode hm) (keyDenotes_of_decode hm')
      nodeEq := nodeEq
      srcLevel := fun _ _ h => h
      levelEval := fun l lv h => staticWorld_levels_eval l lv h
      rowAt := rowAt
      footIn := footIn_of_closed (hcr.closed (Q.take s.idx) (Q.drop s.idx) (List.take_append_drop s.idx Q).symm)
        cellsLe nodeEq rowAt ?_ (fun sp n hres _ => spellRow sp n hres) (CutWF.safeRecord prefixWF)
      spellName := ?_
      spellIn := fun sp _ n hres _ => spellRow sp n hres
      spellAll := ?_
      known := hknown }
  · intro n hk _
    have walk : ∀ e ∈ s.job.decl.ty :: s.job.value.toList, CTermNames
        (staticWorld inp.t inp.env s.job.context s.job.context.known).node e n →
        ∃ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index,
          decodeName index (av (captureArenas inp)) n = some r.name := by
      intro e he hc
      obtain ⟨r, hr, hdec⟩ := hj.dependencies e he n (below_of_cterm nodeEq pre (hj.tree e he) .root hc)
      exact ⟨r, hr, decodeName_mono index pre hdec⟩
    rcases hk with hty | ⟨val, hval, hc⟩
    · exact walk _ List.mem_cons_self hty
    · exact walk val (List.mem_cons_of_mem _ (by simp [hval])) hc
  · intro sp hsp n hres _
    obtain ⟨text, hst, hbv, hctx⟩ := hg sp hsp
    rw [hres] at hctx
    obtain ⟨hcell, -⟩ := (hj.spell text hst n).mp hctx
    obtain ⟨plain, nonanon⟩ := fixed_plain sp hsp
    exact (decodeName_eq_some index).mpr
      (av_of_keyDenotes (a := captureArenas inp) (display_denotes hkeys.tables plain nonanon hcell hbv))
  · intro sp hsp r hr hname _
    obtain ⟨k, -, -, a', -, -, hcell, hdec⟩ := named_of_cut (full hr)
    have hdecPre : decodeName index (av s.q.captured.preArenas) k = some r.name :=
      decodeName_mono index (hcell ▸ beforeLe r hr) hdec
    have hdecA := decodeName_mono index pre hdecPre
    obtain ⟨plain, nonanon⟩ := fixed_plain sp hsp
    have hden := keyDenotes_of_decode hdecA
    rw [hname] at hden
    obtain ⟨q, hq, hbq⟩ := denotes_display hkeys.tables hden plain nonanon
    obtain ⟨text, hst, hbv, hres⟩ := hg sp hsp
    obtain rfl : q = text := bv_inj (hbq.trans hbv.symm)
    have hctx := (hj.spell q hst k).mpr ⟨hq, r, hr, hdecPre⟩
    rw [hctx] at hres
    exact ⟨k, (Result.ok_injective hres).symm, hname ▸ hdecA⟩

end Layered.Session
