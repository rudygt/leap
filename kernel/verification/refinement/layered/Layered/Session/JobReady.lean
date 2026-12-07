import Layered.Session.FootIn
import Layered.Session.FlushReady
import Layered.Session.ValidateKind
import Layered.Check.FlushBatchAdmit
import Layered.Check.StageTransport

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

/-- The generation context of a cut: a fixed spelling resolves to the slot that denotes it, when a row of the cut bears
that name. -/
noncomputable def cutGen (h : Cut U32) (a : CapturedArenas) : GenContextC where
  resolve sp := open Classical in
    if hx : sp ∈ fixedSpellings ∧ ∃ n, (∃ r ∈ h.rows index, r.name = sp) ∧ decodeName index (av a) n = some sp
    then some (Classical.choose hx.2) else none
  domainOnly sp hsp := by
    split
    · rename_i hx
      exact absurd hx.1 hsp
    · rfl
  injective sp₁ sp₂ n h₁ h₂ := by
    split at h₁
    · split at h₂
      · rename_i hx₁ hx₂
        have d₁ := (Classical.choose_spec hx₁.2).2
        have d₂ := (Classical.choose_spec hx₂.2).2
        rw [Option.some.inj h₁] at d₁
        rw [Option.some.inj h₂, d₁] at d₂
        exact Option.some.inj d₂
      · cases h₂
    · cases h₁

/-- Where the cells decode each name at one slot, the cut's generation context resolves a fixed spelling to a slot
exactly when the slot denotes it and a row of the cut bears the name. -/
theorem cutGen_resolve {h : Cut U32} {a : CapturedArenas}
    (canon : ∀ m m' nm, decodeName index (av a) m = some nm → decodeName index (av a) m' = some nm → m = m')
    {sp : Lean.Name} {n : U32} :
    (cutGen h a).resolve sp = some n ↔
      sp ∈ fixedSpellings ∧ (∃ r ∈ h.rows index, r.name = sp) ∧ decodeName index (av a) n = some sp := by
  constructor
  · intro hres
    simp only [cutGen] at hres
    split at hres
    · rename_i hx
      cases hres
      exact ⟨hx.1, (Classical.choose_spec hx.2).1, (Classical.choose_spec hx.2).2⟩
    · cases hres
  · rintro ⟨hsp, hrow, hdec⟩
    have hx : sp ∈ fixedSpellings ∧ ∃ n, (∃ r ∈ h.rows index, r.name = sp) ∧ decodeName index (av a) n = some sp :=
      ⟨hsp, n, hrow, hdec⟩
    classical
    change (if hx' : sp ∈ fixedSpellings ∧ ∃ n, (∃ r ∈ h.rows index, r.name = sp) ∧
        decodeName index (av a) n = some sp then some (Classical.choose hx'.2) else none) = some n
    split
    · rename_i hx'
      rw [canon _ _ _ (Classical.choose_spec hx'.2).2 hdec]
    · contradiction

theorem spellingStrings_short : ∀ K ∈ spellingStrings, K.length ≤ 1000 := by decide

theorem spellingStrings_ascii : ∀ K ∈ spellingStrings, ∀ c ∈ K.toList, c.toNat < 128 := fun K hK =>
  ascii_of (List.all_eq_true.mp (by decide : spellingStrings.all
    (fun s => s.toList.all (fun c => decide (c.toNat < 128))) = true) K hK)

theorem spellingText_of_mem {K : String} (h : K ∈ spellingStrings) : SpellingText (toStr K) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact ⟨i, by rw [spellings_val, List.getElem?_map, hi]; rfl⟩

/-- A queued job is ready against its predecessor cut, in the static world of its input and its own context, with the
predecessor cut's generation context. Its type and value name rows of the cut (`dependencies`, through `tree`), the
cut's rows are closed under mention, and each row of the cut is the input's row at its name. The input's world also
holds the rows of later queue records, but `rowAt` cannot read one of them as a prefix row: a slot denoting a prefix
row's name is that row's slot (`denotes_inj`), and the names of the whole cut are distinct (`CutWF`). On the kernel's
spellings the cut's generation context answers as the job's context does (`spell`, both directions), which gives the
known slots (`known`). -/
theorem JobOf.ready {H : HistoryCut} {Q : List SubmittedRecord} {inp : parse.Input} {rows : U32 → Option env.Decl}
    {s : JobSlot} (hcr : CutReach H Q inp) (hcat : PhysicalCatalogueEq inp (cutInstalledEntries (H.appendSubmitted Q)))
    (hkeys : NameKeysOK inp.env) (hj : JobOf H Q inp rows s) :
    Ready (v (H.appendSubmitted (Q.take s.idx))) (captureArenas inp)
      (staticWorld inp.t inp.env s.job.context s.job.context.known)
      (cutGen (v (H.appendSubmitted (Q.take s.idx))) (captureArenas inp))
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
  have canon : ∀ m m' nm, decodeName index (av (captureArenas inp)) m = some nm →
      decodeName index (av (captureArenas inp)) m' = some nm → m = m' :=
    fun m m' nm hm hm' => denotes_inj hkeys.tables (keyDenotes_of_decode hm) (keyDenotes_of_decode hm')
  have resolveIff := fun {sp : Lean.Name} {n : U32} =>
    cutGen_resolve (h := v (H.appendSubmitted (Q.take s.idx))) canon (sp := sp) (n := n)
  have spellRow : ∀ sp n, (cutGen (v (H.appendSubmitted (Q.take s.idx))) (captureArenas inp)).resolve sp = some n →
      ∃ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index,
        decodeName index (av (captureArenas inp)) n = some r.name := by
    intro sp n hres
    obtain ⟨-, ⟨r, hr, hname⟩, hdec⟩ := resolveIff.mp hres
    exact ⟨r, hr, hname ▸ hdec⟩
  -- A prefix row named `nm` decodes at its own slot in the cells captured before the job, and so at the input's.
  have rowSlot : ∀ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index, ∃ k,
      decodeName index (av s.q.captured.preArenas) k = some r.name ∧
      decodeName index (av (captureArenas inp)) k = some r.name := by
    intro r hr
    obtain ⟨k, -, -, a', -, -, hcell, hdec⟩ := named_of_cut (full hr)
    have hdecPre : decodeName index (av s.q.captured.preArenas) k = some r.name :=
      decodeName_mono index (hcell ▸ beforeLe r hr) hdec
    exact ⟨k, hdecPre, decodeName_mono index pre hdecPre⟩
  have prefixWF : CutWF index (v (H.appendSubmitted (Q.take s.idx))) :=
    cutWF_of_appendSubmitted (Q.drop s.idx) (hsplit ▸ hcr.wf)
  -- On a kernel spelling the job's context and the cut's generation context give the same answer.
  have slot : ∀ (sp : Lean.Name) (K : String), sp ∈ fixedSpellings → joinBytes sp = K.toList.map Char.toNat →
      K ∈ spellingStrings → ∀ o, synthetic.resolve inp.env s.job.context (toStr K) = Result.ok o →
      o = (cutGen (v (H.appendSubmitted (Q.take s.idx))) (captureArenas inp)).resolve sp := by
    intro sp K hsp hK hmem o hres
    have hst := spellingText_of_mem hmem
    have hbv : bv (toStr K) = joinBytes sp := bv_lit (spellingStrings_short _ hmem) (spellingStrings_ascii _ hmem) hK
    obtain ⟨plain, nonanon⟩ := fixed_plain sp hsp
    cases o with
    | some n =>
      obtain ⟨hcell, r, hr, hdecPre⟩ := (hj.spell (toStr K) hst n).mp hres
      have hden := display_denotes hkeys.tables plain nonanon hcell hbv
      have hdecA : decodeName index (av (captureArenas inp)) n = some sp :=
        (decodeName_eq_some index).mpr (av_of_keyDenotes (a := captureArenas inp) hden)
      have hname : r.name = sp := by
        rw [decodeName_mono index pre hdecPre] at hdecA
        exact Option.some.inj hdecA
      exact (resolveIff.mpr ⟨hsp, ⟨r, hr, hname⟩, hdecA⟩).symm
    | none =>
      cases hg : (cutGen (v (H.appendSubmitted (Q.take s.idx))) (captureArenas inp)).resolve sp with
      | none => rfl
      | some m =>
        obtain ⟨-, ⟨r, hr, hname⟩, hdecA⟩ := resolveIff.mp hg
        obtain ⟨k, hkPre, hkA⟩ := rowSlot r hr
        rw [hname] at hkPre hkA
        obtain rfl := canon _ _ _ hkA hdecA
        have hden := keyDenotes_of_decode hdecA
        obtain ⟨q, hq, hbq⟩ := denotes_display hkeys.tables hden plain nonanon
        obtain rfl : q = toStr K := bv_inj (hbq.trans hbv.symm)
        have := (hj.spell (toStr K) hst k).mpr ⟨hq, r, hr, hname ▸ hkPre⟩
        rw [hres] at this
        cases Result.ok_injective this
  have known := hj.known
  refine
    { cellsLe := cellsLe
      canon := canon
      nodeEq := nodeEq
      srcLevel := fun _ _ h => h
      levelEval := fun l lv h => staticWorld_levels_eval l lv h
      rowAt := rowAt
      footIn := footIn_of_closed (hcr.closed (Q.take s.idx) (Q.drop s.idx) (List.take_append_drop s.idx Q).symm)
        cellsLe nodeEq rowAt ?_ (fun sp n hres _ => spellRow sp n hres) (CutWF.safeRecord prefixWF)
      spellName := fun sp _ n hres _ => (resolveIff.mp hres).2.2
      spellIn := fun sp _ n hres _ => spellRow sp n hres
      spellAll := fun sp hsp r hr hname _ => by
        obtain ⟨k, -, hkA⟩ := rowSlot r hr
        rw [hname] at hkA
        exact ⟨k, resolveIff.mpr ⟨hsp, ⟨r, hr, hname⟩, hkA⟩, hkA⟩
      known :=
        { nat := slot `Nat "Nat" (by decide) (by decide) (by decide) _ (known 0 _ _ rfl rfl)
          nat_zero := slot `Nat.zero "Nat.zero" (by decide) (by decide) (by decide) _ (known 1 _ _ rfl rfl)
          nat_succ := slot `Nat.succ "Nat.succ" (by decide) (by decide) (by decide) _ (known 2 _ _ rfl rfl)
          string := slot `String "String" (by decide) (by decide) (by decide) _ (known 3 _ _ rfl rfl)
          string_of_list := slot `String.ofList "String.ofList" (by decide) (by decide) (by decide) _
            (known 4 _ _ rfl rfl)
          char_ := slot `Char "Char" (by decide) (by decide) (by decide) _ (known 5 _ _ rfl rfl)
          char_of_nat := slot `Char.ofNat "Char.ofNat" (by decide) (by decide) (by decide) _ (known 6 _ _ rfl rfl)
          list := slot `List "List" (by decide) (by decide) (by decide) _ (known 7 _ _ rfl rfl)
          list_nil := slot `List.nil "List.nil" (by decide) (by decide) (by decide) _ (known 8 _ _ rfl rfl)
          list_cons := slot `List.cons "List.cons" (by decide) (by decide) (by decide) _ (known 9 _ _ rfl rfl)
          bool_true := slot `Bool.true "Bool.true" (by decide) (by decide) (by decide) _ (known 10 _ _ rfl rfl)
          bool_false := slot `Bool.false "Bool.false" (by decide) (by decide) (by decide) _ (known 11 _ _ rfl rfl)
          eager_reduce := slot `eagerReduce "eagerReduce" (by decide) (by decide) (by decide) _
            (known 12 _ _ rfl rfl)
          and_ := slot `And "And" (by decide) (by decide) (by decide) _ (known 13 _ _ rfl rfl) } }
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

/-- A queued job of `Q` is a job of every prefix of `Q` holding its record: its slot and the queue before it are the
same there. -/
theorem JobOf.prefix {H : HistoryCut} {Q Q₀ : List SubmittedRecord} {inp : parse.Input} {rows : U32 → Option env.Decl}
    {s : JobSlot} (hj : JobOf H Q inp rows s) (hpre : Q₀ <+: Q) (hlt : s.idx < Q₀.length) : JobOf H Q₀ inp rows s := by
  obtain ⟨tail, rfl⟩ := hpre
  have htake : (Q₀ ++ tail).take s.idx = Q₀.take s.idx := List.take_append_of_le_length (Nat.le_of_lt hlt)
  exact
    { hj with
      slot := by rw [← hj.slot, List.getElem?_append_left hlt]
      dependencies := by rw [← htake]; exact hj.dependencies
      spell := by rw [← htake]; exact hj.spell }

/-- A queued job's record is well formed after its predecessor cut. -/
theorem JobOf.recordWF {H : HistoryCut} {Q : List SubmittedRecord} {inp : parse.Input} {rows : U32 → Option env.Decl}
    {s : JobSlot} (hcr : CutReach H Q inp) (hj : JobOf H Q inp rows s) :
    CutWF index ((v (H.appendSubmitted (Q.take s.idx))).snoc (qv s.q)) := by
  have hv : H.appendSubmitted Q =
      ((H.appendSubmitted (Q.take s.idx)).snoc s.q).appendSubmitted (Q.drop (s.idx + 1)) := by
    conv_lhs => rw [hj.split]
    rw [appendSubmitted_append]
    rfl
  exact cutWF_of_appendSubmitted (Q.drop (s.idx + 1)) (hv ▸ hcr.wf)

/-- A queued job checks an axiom, a definition or an opaque declaration: its record is a safe single-row record of one
of the job kinds (`isJob`), whose row is the job's declaration (`RecordShape`). -/
theorem JobOf.kind {H : HistoryCut} {Q : List SubmittedRecord} {inp : parse.Input} {rows : U32 → Option env.Decl}
    {s : JobSlot} (hcr : CutReach H Q inp) (hj : JobOf H Q inp rows s) :
    s.job.decl.kind = .Axiom ∨ (∃ v hs, s.job.decl.kind = .Definition v hs) ∨ s.job.decl.kind = .Opaque := by
  have hwf := hj.recordWF hcr
  have hrows : (qv s.q).rows = [(s.job.decl.«name», rowV s.job.decl)] := by simp [qv, hj.row.1]
  have hjob := hj.isJob
  unfold SubmittedRecord.isJob at hjob
  rw [Bool.and_eq_true] at hjob
  obtain ⟨hsafe, hdecl⟩ := hjob
  cases hwf with
  | snoc _ _ _ _ _ _ hshape =>
    unfold RecordShape at hshape
    have hsub : (qv s.q).submittedSafe = true := hsafe
    have rowKind : ∀ (sig : SignatureView U32) (kindOK : KindView U32 → Prop),
        SingleRowShape index (qv s.q) sig kindOK → kindOK (kindV s.job.decl.kind) := by
      rintro sig kindOK ⟨r, hr, -, -, -, -, hk, -⟩
      rw [hrows] at hr
      obtain ⟨-, rfl⟩ := Prod.mk.inj (List.cons.inj hr).1
      exact hk
    rw [hsub] at hshape
    have hsubm : (qv s.q).submitted = declV s.q.captured.decl := rfl
    rw [hsubm] at hshape
    cases hd : s.q.captured.decl <;> rw [hd] at hdecl hshape <;> simp only [Bool.false_eq_true] at hdecl <;>
      simp only [declV] at hshape <;> (try split at hshape) <;> (try exact hshape.elim) <;>
      (first
        | (have hk := rowKind _ _ hshape; cases hdk : s.job.decl.kind <;> simp_all [kindV])
        | simp_all)

/-- A validated axiom, definition or opaque declaration does not take a reserved constant's name: no slot of the
record's prior key cells naming it denotes a reserved name. The name tables are read at an environment `ev` whose name
cells the validating environment `ev'` shares. -/
theorem constNameOK_of_validate {ev ev' : env.Environment} {q : RecordView U32} {d : env.Decl} {t t' : term.Terms}
    {ctx : synthetic.Context} (hnt : NameTablesOK ev) (hNWF' : Leap.Refinement.Terms.InMemoryArenaWF ev'.names)
    (hcells : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hk : d.kind = .Axiom ∨ (∃ v hs, d.kind = .Definition v hs) ∨ d.kind = .Opaque)
    (hval : builtins.validate t ev' ctx d = Result.ok (.Ok (), t'))
    (hkeys : ∀ k nm, NameDenotes index q.before.key k nm → NameKeyDenotes (arenaCell ev.name_keys) k nm) :
    ConstNameOK index q (viewPhysicalSignature d) := by
  intro nm hden hmem
  have hk' := hkeys _ _ hden
  have hres : nm ∈ constReservedNames := hmem
  obtain ⟨hpl, hne⟩ := plainName_of (List.all_eq_true.mp constReserved_plain nm hres)
  obtain ⟨q', hq', -⟩ := denotes_display hnt hk' hpl hne
  obtain ⟨str, hstr, rfl⟩ := constReserved_text hnt hk' hres hq'
  exact validate_const_name hNWF' hk hval _ ((hcells _).trans hq') str hstr rfl

/-- A queued job of an input is a job of a later input with the same term and name cells, at least the same generation
count, and an environment over which the job's context keeps its rows. -/
theorem JobOf.move {H : HistoryCut} {Q : List SubmittedRecord} {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {s : JobSlot} (hj : JobOf H Q inp rows s) (hgen : inp.generations.val ≤ inp'.generations.val)
    (hnodes : ∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k)
    (hnames : ∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k)
    (henv : EnvOK inp.t inp.env s.job.context rows → EnvOK inp'.t inp'.env s.job.context rows) :
    JobOf H Q inp' rows s := by
  have dead := hj.dead.1
  have cells : arenaCell inp'.t.scope.nodes = arenaCell inp.t.scope.nodes := funext hnodes
  refine
    { hj with
      dead := ⟨dead, Nat.le_trans hj.dead.2 hgen⟩
      known := fun i text o ht ho => (resolve_dead inp.env inp'.env _ text dead).trans (hj.known i text o ht ho)
      env := henv hj.env
      closed := ⟨by unfold TermClosed; rw [cells]; exact hj.closed.1,
        fun e he => by unfold TermClosed; rw [cells]; exact hj.closed.2 e he⟩
      spell := fun text hst n => ?_ }
  rw [resolve_dead inp.env inp'.env _ text dead, hj.spell text hst n, hnames]

end Layered.Session
