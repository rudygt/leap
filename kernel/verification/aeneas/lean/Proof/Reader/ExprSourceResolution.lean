import Proof.Reader.ExprDecoded

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Successful universe-argument resolution covers every original index and preserves array order. -/
theorem expr_record_loop_source (before : parse.Input) (tables : RecordTables)
    (tablesRead : RecordTablesRead before tables) :
    ∀ iter levels after result raw,
      List.Forall₂ JsonIndexReads (iter.slice.val.drop iter.i) raw →
      parse.Input.expr_record_loop iter before levels = ok (.inl (after, result)) →
      ∃ sources, raw.mapM (fun source => source.nat.bind tables.levels) = some sources ∧
        List.Forall₂ (LevelIndexReads tables) (iter.slice.val.drop iter.i) sources := by
  partial_induct parse.Input.expr_record_loop
  intro loop ih iter levels after result raw indices called
  dsimp only at called
  obtain ⟨⟨item, rest⟩, stepped, called⟩ := bind_eq_ok called
  unfold core.slice.iter.IteratorSliceIter.next at stepped
  split at stepped
  · rename_i bound
    cases Result.ok_injective stepped
    rw [List.drop_eq_getElem_cons bound] at indices
    cases indices with
    | @cons index source tail sources sourceRead tailRead =>
      obtain ⟨number, natural, indexRead⟩ := sourceRead
      obtain ⟨found, looked, called⟩ := bind_eq_ok called
      cases found with
      | Err error => cases Result.ok_injective called
      | Ok id =>
        obtain ⟨original, value, sourceAt, _, _⟩ := level_index_reads tablesRead indexRead looked
        obtain ⟨next, _, called⟩ := bind_eq_ok called
        obtain ⟨restSources, resolved, restRead⟩ := ih _ next after result _ tailRead called
        refine ⟨original :: restSources, ?_, ?_⟩
        · simp only [List.mapM_cons, natural, Option.bind_some, sourceAt]
          change (sources.mapM (fun source => source.nat.bind tables.levels) >>= fun tail => some (original :: tail)) = _
          rw [resolved]
          rfl
        · rw [List.drop_eq_getElem_cons bound]
          exact .cons ⟨number, indexRead, sourceAt⟩ restRead
  · rename_i done
    cases Result.ok_injective stepped
    cases Result.ok_injective called
    have empty : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt done)
    rw [empty] at indices
    cases indices
    exact ⟨[], rfl, by rw [empty]; exact .nil⟩

/-- Successful expression installation resolves every decoded reference against preceding source records. -/
theorem expr_record_success_source {before after tables tag part record index}
    (tablesRead : RecordTablesRead before tables) (decoded : ExprRecordDecoded tag part record)
    (called : parse.Input.expr_record before index record = ok (.Ok (), after)) :
    ∃ source, readRecordExpr tables tag part = some source ∧ DecodedExprReads tables record source := by
  cases decoded with
  | bvar natural =>
    exact ⟨_, by simp [readRecordExpr, natural], .constructor (.bvar _)⟩
  | sort argRead =>
    obtain ⟨number, natural, indexRead⟩ := argRead
    unfold parse.Input.expr_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨source, value, sourceAt, _, _⟩ := level_index_reads tablesRead indexRead (by assumption)
    exact ⟨.sort source, by simp [readRecordExpr, natural, sourceAt], .constructor (.sort indexRead sourceAt)⟩
  | app shape fRead aRead =>
    obtain ⟨fi, fAt, fIndex⟩ := fRead
    obtain ⟨ai, aAt, aIndex⟩ := aRead
    unfold parse.Input.expr_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨F, _, sourceF, _, _⟩ := expr_index_reads tablesRead fIndex (by assumption)
    obtain ⟨A, _, sourceA, _, _⟩ := expr_index_reads tablesRead aIndex (by assumption)
    exact ⟨.app F A, by simp [readRecordExpr, shape, RecordTables.expr, fAt, aAt, sourceF, sourceA],
      .constructor (.app fIndex aIndex sourceF sourceA)⟩
  | mdata shape argRead =>
    obtain ⟨ai, aAt, aIndex⟩ := argRead
    unfold parse.Input.expr_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨A, _, sourceA, _, _⟩ := expr_index_reads tablesRead aIndex (by assumption)
    exact ⟨A, by simp [readRecordExpr, shape, RecordTables.expr, aAt, sourceA], .mdata aIndex sourceA⟩
  | @binder part nm lambda d b info shape nameRead domainRead bodyRead infoAt infoValid =>
    obtain ⟨ni, nameAt, nameIndex⟩ := nameRead
    obtain ⟨di, domainAt, domainIndex⟩ := domainRead
    obtain ⟨bi, bodyAt, bodyIndex⟩ := bodyRead
    have valid : info = "default" ∨ info = "implicit" ∨ info = "strictImplicit" ∨ info = "instImplicit" := by
      simpa using infoValid
    cases lambda <;> unfold parse.Input.expr_record at called
    all_goals repeat' dependency_step called
    all_goals cases Result.ok_injective called
    all_goals try contradiction
    all_goals
      obtain ⟨nm, sourceName, _⟩ := name_index_reads tablesRead nameIndex (by assumption)
      obtain ⟨D, _, sourceD, _, _⟩ := expr_index_reads tablesRead domainIndex (by assumption)
      obtain ⟨B, _, sourceB, _, _⟩ := expr_index_reads tablesRead bodyIndex (by assumption)
      first
      | exact ⟨.lam D B, by simp [readRecordExpr, shape, RecordTables.name, RecordTables.expr,
          nameAt, domainAt, bodyAt, sourceName, sourceD, sourceB, infoAt, valid],
          .constructor (.lam nameIndex domainIndex bodyIndex sourceName sourceD sourceB)⟩
      | exact ⟨.forallE D B, by simp [readRecordExpr, shape, RecordTables.name, RecordTables.expr,
          nameAt, domainAt, bodyAt, sourceName, sourceD, sourceB, infoAt, valid],
          .constructor (.pi nameIndex domainIndex bodyIndex sourceName sourceD sourceB)⟩
  | letE shape nameRead domainRead valueRead bodyRead flagAt =>
    obtain ⟨ni, nameAt, nameIndex⟩ := nameRead
    obtain ⟨di, domainAt, domainIndex⟩ := domainRead
    obtain ⟨vi, valueAt, valueIndex⟩ := valueRead
    obtain ⟨bi, bodyAt, bodyIndex⟩ := bodyRead
    unfold parse.Input.expr_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨nm, sourceName, _⟩ := name_index_reads tablesRead nameIndex (by assumption)
    obtain ⟨D, _, sourceD, _, _⟩ := expr_index_reads tablesRead domainIndex (by assumption)
    obtain ⟨V, _, sourceV, _, _⟩ := expr_index_reads tablesRead valueIndex (by assumption)
    obtain ⟨B, _, sourceB, _, _⟩ := expr_index_reads tablesRead bodyIndex (by assumption)
    exact ⟨.letE D V B, by simp [readRecordExpr, shape, RecordTables.name, RecordTables.expr,
        nameAt, domainAt, valueAt, bodyAt, sourceName, sourceD, sourceV, sourceB, flagAt],
      .constructor (.letE nameIndex domainIndex valueIndex bodyIndex sourceName sourceD sourceV sourceB)⟩
  | proj shape nameRead fieldAt argRead =>
    obtain ⟨ni, nameAt, nameIndex⟩ := nameRead
    obtain ⟨ai, argAt, argIndex⟩ := argRead
    unfold parse.Input.expr_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨nm, sourceName, _⟩ := name_index_reads tablesRead nameIndex (by assumption)
    obtain ⟨A, _, sourceA, _, _⟩ := expr_index_reads tablesRead argIndex (by assumption)
    exact ⟨.proj nm _ A, by simp [readRecordExpr, shape, RecordTables.name, RecordTables.expr,
        nameAt, argAt, fieldAt, sourceName, sourceA], .constructor (.proj _ nameIndex argIndex sourceName sourceA)⟩
  | @nat text number digits value =>
    -- The digit test stays the Boolean `digits` decides: as a statement about every `Char`, its instance enumerates
    -- all code points.
    exact ⟨_, by simp [readRecordExpr, RecordJson.str, value, digits, -List.all_eq_true], .constructor (.nat rfl)⟩
  | str text =>
    exact ⟨_, by simp [readRecordExpr, RecordJson.str], .constructor (.str text)⟩
  | const shape nameRead arrayAt argsRead =>
    obtain ⟨ni, nameAt, nameIndex⟩ := nameRead
    unfold parse.Input.expr_record at called
    simp only [SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      core.slice.Slice.iter, bind_ok] at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    all_goals first
    | exact (expr_record_loop_no_success before _ _ _ (by assumption)).elim
    | (obtain ⟨nm, sourceName, _⟩ := name_index_reads tablesRead nameIndex (by assumption)
       obtain ⟨sources, resolved, indices⟩ := expr_record_loop_source before tables tablesRead
         (iter := ⟨_, 0⟩) _ _ _ _ (by simpa only [List.drop_zero] using argsRead) (by assumption)
       exact ⟨.const nm sources, by simp [readRecordExpr, shape, RecordTables.name, nameAt, sourceName, arrayAt, resolved],
         .const nameIndex sourceName (by simpa only [List.drop_zero] using indices)⟩)

end
end Kernel.Proof.Reader
