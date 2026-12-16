import Layered.Session.DeclsCut
import Layered.Check.StageObligations
import Layered.Check.RecordedStore

/-!
# What a flush reads at a ready input

A queued job's record reads its input at its pre-submission cells, which the input's current cells extend: the record's
placed row lies in the cut, at the record's post-submission cells, which extend its pre-submission ones. So every
spelling a job's stored context resolves names a declared slot, and the world a job runs in has reserved-safe `Nat`
constructors.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms Leap.Refinement.Levels

namespace Layered.Session

/-! ### Prefixes of a cut -/

theorem appendSubmitted_append (h : HistoryCut) (A B : List SubmittedRecord) :
    h.appendSubmitted (A ++ B) = (h.appendSubmitted A).appendSubmitted B := by
  simp [HistoryCut.appendSubmitted, List.foldl_append]

theorem rows_appendSubmitted {h : HistoryCut} :
    ∀ (Q : List SubmittedRecord) {r : PlacedRow U32}, r ∈ (v h).rows index → r ∈ (v (h.appendSubmitted Q)).rows index
  | [], _, hr => hr
  | q :: Q, r, hr => by
    change r ∈ (v ((h.snoc q).appendSubmitted Q)).rows index
    exact rows_appendSubmitted (h := h.snoc q) Q (by
      change r ∈ (v h).rows index ++ (qv q).placed index
      exact List.mem_append_left _ hr)

theorem cutWF_of_appendSubmitted {h : HistoryCut} :
    ∀ (Q : List SubmittedRecord), CutWF index (v (h.appendSubmitted Q)) → CutWF index (v h)
  | [], hwf => hwf
  | q :: Q, hwf => by
    have hq := cutWF_of_appendSubmitted (h := h.snoc q) Q hwf
    change CutWF index ((v h).snoc (qv q)) at hq
    cases hq with
    | snoc h0 _ _ _ _ _ _ => exact h0

theorem CellsLe.trans' {a b c : Cells U32} (h1 : CellsLe a b) (h2 : CellsLe b c) : CellsLe a c :=
  ⟨fun i x h => h2.1 i x (h1.1 i x h), fun i x h => h2.2.1 i x (h1.2.1 i x h),
    fun i x h => h2.2.2 i x (h1.2.2 i x h)⟩

/-! ### A queued job's cells -/

variable {H : HistoryCut} {Q : List SubmittedRecord} {inp : parse.Input} {rows : U32 → Option env.Decl}
  {s : JobSlot}

theorem JobOf.split (hj : JobOf H Q inp rows s) : Q = Q.take s.idx ++ s.q :: Q.drop (s.idx + 1) := by
  have hlt : s.idx < Q.length := (List.getElem?_eq_some_iff.mp hj.slot).1
  have hget : Q[s.idx] = s.q := (List.getElem?_eq_some_iff.mp hj.slot).2
  rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]

/-- A queued job's pre-submission cells are cells of its input. -/
theorem JobOf.preCells (hcr : CutReach H Q inp) (hj : JobOf H Q inp rows s) :
    CellsLe (av s.q.captured.preArenas) (av (captureArenas inp)) := by
  have hsplit := hj.split
  have hv : H.appendSubmitted Q =
      ((H.appendSubmitted (Q.take s.idx)).snoc s.q).appendSubmitted (Q.drop (s.idx + 1)) := by
    conv_lhs => rw [hsplit]
    rw [appendSubmitted_append]
    rfl
  have hwf : CutWF index (v ((H.appendSubmitted (Q.take s.idx)).snoc s.q)) :=
    cutWF_of_appendSubmitted (Q.drop (s.idx + 1)) (hv ▸ hcr.wf)
  change CutWF index ((v (H.appendSubmitted (Q.take s.idx))).snoc (qv s.q)) at hwf
  cases hwf with
  | snoc _ _ _ hlen hba _ _ =>
    have hrows : ((qv s.q).rows).length = 1 := by
      simp [qv, hj.row.1]
    obtain ⟨r, hr⟩ : ∃ r, r ∈ (qv s.q).placed index := by
      rw [hrows] at hlen
      exact List.exists_mem_of_length_pos (by omega)
    have hcells : r.cells = (qv s.q).after := by
      unfold RecordView.placed at hr
      obtain ⟨⟨⟨k, rv⟩, i⟩, -, hm⟩ := List.mem_filterMap.mp hr
      obtain ⟨nm, -, rfl⟩ := Option.map_eq_some_iff.mp hm
      rfl
    have hin : r ∈ (v (H.appendSubmitted Q)).rows index := by
      rw [hv]
      exact rows_appendSubmitted _ (by
        change r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index ++ (qv s.q).placed index
        exact List.mem_append_right _ hr)
    have := hcr.cells r hin
    rw [hcells] at this
    exact CellsLe.trans' hba this

/-- A spelling a queued job's stored context resolves names a declared slot of its input. -/
theorem JobOf.resolved_declared (hcr : CutReach H Q inp)
    (hcat : PhysicalCatalogueEq inp (cutInstalledEntries (H.appendSubmitted Q))) (hkeys : NameKeysOK inp.env)
    (hj : JobOf H Q inp rows s) {text : Str} (hst : SpellingText text) {n : U32}
    (hres : synthetic.resolve inp.env s.job.context text = Result.ok (some n)) :
    ∃ d, lookupDeclInMap inp.env.decls n = Result.ok (some d) := by
  obtain ⟨-, r, hr, hdec⟩ := (hj.spell text hst n).mp hres
  have hr' : r ∈ (v (H.appendSubmitted Q)).rows index := by
    have hsplit := hj.split
    have hv : H.appendSubmitted Q = (H.appendSubmitted (Q.take s.idx)).appendSubmitted (s.q :: Q.drop (s.idx + 1)) := by
      conv_lhs => rw [hsplit]
      rw [appendSubmitted_append]
    rw [hv]
    exact rows_appendSubmitted _ hr
  obtain ⟨k, d, hk, -, hden⟩ := decl_of_row hcr.cells hcat hr'
  have hden' : NameKeyDenotes (arenaCell inp.env.name_keys) n r.name :=
    keyDenotes_of_decode (decodeName_mono index (hj.preCells hcr) hdec)
  rw [denotes_inj hkeys.tables hden' hden]
  exact ⟨d, hk⟩

/-- `natReservedOK_engine` for a world read off a store, an environment and a context. -/
theorem natReservedOK_static {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (hE : EnvOK t ev ctx rows) (hK : KnownOK ev ctx kn)
    (hpres : ∀ text, SpellingText text → ∀ n, synthetic.resolve ev ctx text = Result.ok (some n) → (rows n).isSome) :
    NatReservedOK (staticWorld t ev ctx kn) := by
  have reserved : ∀ (k : Option U32) (text : Str) (z : U32), (k, text) ∈ knownSlots kn →
      SpellingText text → text ∈ reservedTexts → k = some z → (staticWorld t ev ctx kn).ReservedSafe k z := by
    intro k text z hm hst htx hk
    have hres : synthetic.resolve ev ctx text = Result.ok (some z) := by rw [← hk]; exact hK k text hm
    have hp := hpres text hst z hres
    cases hrz : rows z with
    | none => rw [hrz] at hp; cases hp
    | some d =>
      have hname := hE.reservedNamed text z htx hres
      obtain ⟨hu, hpa⟩ := hE.reservedSafe z d text hrz hname htx
      exact ⟨hk, declInfo d, by rw [staticWorld_decl_rows hE.table, hrz]; rfl, hu, hpa⟩
  exact ⟨fun z hz => reserved kn.nat_zero (toStr "Nat.zero") z (by simp [knownSlots]) spellingText_natZero
      (by simp [reservedTexts]) hz,
    fun s hs => reserved kn.nat_succ (toStr "Nat.succ") s (by simp [knownSlots]) spellingText_natSucc
      (by simp [reservedTexts]) hs⟩

/-- A queued job runs in a world whose `Nat` constructors are reserved-safe rows. -/
theorem JobOf.natReserved (hcr : CutReach H Q inp)
    (hcat : PhysicalCatalogueEq inp (cutInstalledEntries (H.appendSubmitted Q))) (hkeys : NameKeysOK inp.env)
    (hj : JobOf H Q inp rows s) :
    ∀ m, (staticWorld inp.t inp.env s.job.context s.job.context.known).authorized m →
      NatReservedOK (staticWorld inp.t inp.env s.job.context s.job.context.known) := fun _ _ =>
  natReservedOK_static hj.env hj.known.knownOK fun text hst n hres => by
    obtain ⟨d, hd⟩ := hj.resolved_declared hcr hcat hkeys hst hres
    have := hj.env.table.map n
    rw [hd] at this
    rw [← Result.ok_injective this]
    rfl

/-! ### The waiting jobs of a ready input -/

/-- The physical catalogue of a ready input coupled to its journal is that of its settled cut. -/
theorem InputCoupled.settledCatalogue {p : RustPrefix} {owners : List Nat} {ij : InputJournal}
    (hc : InputCoupled p owners ij inp) (hok : inp.transaction_failed = false) :
    PhysicalCatalogueEq inp (cutInstalledEntries (ij.H.appendSubmitted ij.Q)) := by
  rw [← settle_keys, ← hc.keys]
  exact (hc.catalogueEq hok).settle

end Layered.Session
