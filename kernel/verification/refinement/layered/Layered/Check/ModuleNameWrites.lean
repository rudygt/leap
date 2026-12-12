import Layered.Check.ModuleNatural
import Layered.Check.EnvInsert
import Layered.Check.MapJournal

/-! # Name operands and rows at the section encoder -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val)

namespace Layered.Check.ModuleCodec

abbrev Encoder := parse.artifact.arena.Encoder
abbrev Writer := parse.artifact.wire.Writer

noncomputable section


abbrev nameRowIndex (encoder : Encoder) (id : U32) : Result U32 :=
  std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
    core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
    core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher encoder.name_ids id

abbrev rememberName (encoder : Encoder) (source localId : U32) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher encoder.name_ids source localId

def ownRow (index : U32) : parse.artifact.wire.Row :=
  ⟨parse.artifact.wire.SELF_SLOT, index⟩

/-- The emitted structural fields of one name, with its parent selected from
the previously written names. -/
inductive NameFieldWrites (encoder : Encoder) : env.NameKey → Writer → Prop
  | root {output} (tag : encoder.names.byte 0#u8 = Result.ok output) :
      NameFieldWrites encoder .Root output
  | str {parent part id tag ref bytes output}
      (tagAt : encoder.names.byte 1#u8 = Result.ok tag)
      (parentAt : nameRowIndex encoder parent = Result.ok id)
      (refAt : tag.row (ownRow id) = Result.ok ref)
      (partAt : core.str.Str.as_bytes (alloc.sync.Arc.deref part) = Result.ok bytes)
      (written : ref.blob bytes = Result.ok (.Ok (), output)) :
      NameFieldWrites encoder (.Str parent part) output
  | num {parent value id tag ref output}
      (tagAt : encoder.names.byte 2#u8 = Result.ok tag)
      (parentAt : nameRowIndex encoder parent = Result.ok id)
      (refAt : tag.row (ownRow id) = Result.ok ref)
      (written : parse.artifact.arena.write_nat ref value = Result.ok (.Ok (), output)) :
      NameFieldWrites encoder (.Num parent value) output

/-- The name encoder records source components in parent-first order, pairing
each actual write with the row allocated in its source memo. -/
inductive NameWriteSteps : Encoder → Encoder → Prop
  | nil {encoder} : NameWriteSteps encoder encoder
  | cons {before final source key names id handles previous memo}
      (sourceAt : before.input.env.name_key source = Result.ok key)
      (fields : NameFieldWrites before key names)
      (index : id.val = before.rows.names.val.length)
      (appended : handles.val = before.rows.names.val ++ [source])
      (memoized : rememberName before source id = Result.ok (previous, memo))
      (following : NameWriteSteps
        { before with rows := { before.rows with names := handles }, name_ids := memo, names }
        final) :
      NameWriteSteps before final

private theorem name_loop0_frame :
    ∀ encoder root current stack final names,
      parse.artifact.arena.Encoder.name_loop0 encoder root current stack = Result.ok (final, names) →
      final = encoder := by
  partial_induct parse.artifact.arena.Encoder.name_loop0
  intro rec ih encoder root current stack final names call
  dsimp only at call
  obtain ⟨present, _, call⟩ := bind_eq_ok call
  cases present
  case true =>
    simp only [ite_true, bind_ok] at call
    exact (congrArg Prod.fst (Result.ok_injective call)).symm
  case false =>
    simp only [Bool.false_eq_true, ite_false, Aeneas.Std.bind_assoc] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨key, _, call⟩ := bind_eq_ok call
    cases key <;> simp only [bind_ok] at call
    · exact (congrArg Prod.fst (Result.ok_injective call)).symm
    · exact ih _ _ _ _ _ _ call
    · exact ih _ _ _ _ _ _ call

private abbrev FailedNameWrite :=
  core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × Encoder

private def NameFieldResult (encoder : Encoder) (key : env.NameKey) :
    (Writer × alloc.vec.Vec U32) ⊕ FailedNameWrite → Prop
  | .inl (output, _) => NameFieldWrites encoder key output
  | .inr (.Err _, _) => True
  | .inr (.Ok _, _) => False

open Lean.Parser.Tactic in
local macro "normalize_name_write " h:ident : tactic => do
  let arg : Lean.TSyntax `term := ⟨h.raw⟩
  let target ← `(locationHyp| $arg:term)
  let loc ← `(location| at $target:locationHyp)
  `(tactic| (try dsimp! only $loc:location
             try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] $loc:location
             try dsimp! only $loc:location))

private theorem name_loop1_steps (root : U32) :
    ∀ stack encoder row final,
      parse.artifact.arena.Encoder.name_loop1 stack encoder root = Result.ok (.Ok row, final) →
      NameWriteSteps encoder final ∧ row.slot = parse.artifact.wire.SELF_SLOT ∧
        nameRowIndex final root = Result.ok row.index := by
  partial_induct parse.artifact.arena.Encoder.name_loop1
  intro rec ih stack encoder row final written
  dsimp only at written
  obtain ⟨⟨top, rest⟩, _, written⟩ := bind_eq_ok written
  cases top with
  | none =>
    obtain ⟨id, memo, written⟩ := bind_eq_ok written
    simp only [parse.artifact.arena.local, bind_ok] at written
    cases Result.ok_injective written
    exact ⟨.nil, rfl, memo⟩
  | some source =>
    obtain ⟨key, sourceAt, written⟩ := bind_eq_ok written
    obtain ⟨emitted, fieldsAt, written⟩ := bind_eq_ok written
    have fields : NameFieldResult encoder key emitted := by
      cases key
      case Root =>
        normalize_name_write fieldsAt
        obtain ⟨_, byte, fieldsAt⟩ := bind_eq_ok fieldsAt
        cases Result.ok_injective fieldsAt
        exact .root byte
      case Str =>
        normalize_name_write fieldsAt
        obtain ⟨_, byte, fieldsAt⟩ := bind_eq_ok fieldsAt
        obtain ⟨_, indexed, fieldsAt⟩ := bind_eq_ok fieldsAt
        simp only [parse.artifact.arena.local, bind_ok] at fieldsAt
        obtain ⟨_, ref, fieldsAt⟩ := bind_eq_ok fieldsAt
        obtain ⟨_, partAt, fieldsAt⟩ := bind_eq_ok fieldsAt
        obtain ⟨⟨status, _⟩, payload, fieldsAt⟩ := bind_eq_ok fieldsAt
        cases status with
        | Err error =>
          normalize_name_write fieldsAt
          cases Result.ok_injective fieldsAt
          trivial
        | Ok success =>
          cases success
          normalize_name_write fieldsAt
          cases Result.ok_injective fieldsAt
          exact .str byte indexed ref partAt payload
      case Num =>
        normalize_name_write fieldsAt
        obtain ⟨_, byte, fieldsAt⟩ := bind_eq_ok fieldsAt
        obtain ⟨_, indexed, fieldsAt⟩ := bind_eq_ok fieldsAt
        simp only [parse.artifact.arena.local, bind_ok] at fieldsAt
        obtain ⟨_, ref, fieldsAt⟩ := bind_eq_ok fieldsAt
        obtain ⟨⟨status, _⟩, payload, fieldsAt⟩ := bind_eq_ok fieldsAt
        cases status with
        | Err error =>
          normalize_name_write fieldsAt
          cases Result.ok_injective fieldsAt
          trivial
        | Ok success =>
          cases success
          normalize_name_write fieldsAt
          cases Result.ok_injective fieldsAt
          exact .num byte indexed ref payload
    rcases emitted with ⟨names, pending⟩ | ⟨rejected, after⟩
    · dsimp only at written
      obtain ⟨status, count, written⟩ := bind_eq_ok written
      cases status with
      | Err error =>
        normalize_name_write written
        cases congrArg Prod.fst (Result.ok_injective written)
      | Ok id =>
        normalize_name_write written
        obtain ⟨handles, pushed, written⟩ := bind_eq_ok written
        obtain ⟨⟨previous, memo⟩, remember, written⟩ := bind_eq_ok written
        normalize_name_write written
        obtain ⟨following, slot, rootAt⟩ := ih _ _ _ _ written
        exact ⟨.cons sourceAt fields (by simpa using index32_value count)
          (vec_push_val pushed) remember following, slot, rootAt⟩
    · cases rejected with
      | Err error =>
        normalize_name_write written
        cases congrArg Prod.fst (Result.ok_injective written)
      | Ok row => exact fields.elim

/-- Encoding a name returns the exact local index assigned to its source
handle, together with the executed component writes. -/
theorem name_write_steps {before final : Encoder} {root : U32} {row}
    (written : before.name root = Result.ok (.Ok row, final)) :
    NameWriteSteps before final ∧ row.slot = parse.artifact.wire.SELF_SLOT ∧
      nameRowIndex final root = Result.ok row.index := by
  unfold parse.artifact.arena.Encoder.name at written
  obtain ⟨⟨encoder, stack⟩, collected, written⟩ := bind_eq_ok written
  have same := name_loop0_frame _ _ _ _ _ _ collected
  subst encoder
  exact name_loop1_steps _ _ _ _ _ written

/-- Encoding names leaves the source input and all term-table state intact. -/
theorem NameWriteSteps.term_frame {before final : Encoder}
    (steps : NameWriteSteps before final) :
    final.input = before.input ∧ final.terms = before.terms ∧
      final.rows.terms = before.rows.terms ∧ final.term_ids = before.term_ids ∧
      final.term_keys = before.term_keys ∧ final.levels = before.levels ∧
      final.addresses = before.addresses := by
  induction steps with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

/-- Name interning leaves both level-table vectors and their memo unchanged. -/
theorem NameWriteSteps.level_frame {before final : Encoder}
    (steps : NameWriteSteps before final) :
    final.rows.levels = before.rows.levels ∧
      final.rows.level_parameters = before.rows.level_parameters ∧ final.level_ids = before.level_ids := by
  induction steps with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

/-- Every memoized reference names the source handle at its assigned row. -/
def NameMemoSound (encoder : Encoder) : Prop :=
  ∀ source index, fmLook encoder.name_ids.contents source = some index →
    encoder.rows.names.val[index.val]? = some source

theorem NameMemoSound.selected {encoder : Encoder} {source index : U32}
    (sound : NameMemoSound encoder) (call : nameRowIndex encoder source = Result.ok index) :
    encoder.rows.names.val[index.val]? = some source := by
  unfold nameRowIndex std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index at call
  obtain ⟨entry, lookedUp, call⟩ := bind_eq_ok call
  cases entry with
  | none => simp at call
  | some value =>
    cases Result.ok_injective call
    rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
      U32.Insts.CoreHashHash lawfulEq_u32] at lookedUp
    exact sound _ _ (Result.ok_injective lookedUp)

private theorem NameMemoSound.append {before : Encoder} {source index : U32}
    {handles : alloc.vec.Vec U32} {names : Writer} {previous memo}
    (sound : NameMemoSound before) (allocated : index.val = before.rows.names.val.length)
    (appended : handles.val = before.rows.names.val ++ [source])
    (inserted : rememberName before source index = Result.ok (previous, memo)) :
    NameMemoSound { before with rows := { before.rows with names := handles }, name_ids := memo, names } := by
  obtain ⟨updated, _⟩ := hm_insert _ core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 inserted
  intro key row lookup
  change fmLook memo.contents key = some row at lookup
  rw [updated] at lookup
  change handles.val[row.val]? = some key
  by_cases same : key = source
  · subst key
    rw [Function.update_self] at lookup
    cases Option.some.inj lookup
    simp [appended, allocated]
  · rw [Function.update_of_ne same] at lookup
    have earlier := sound _ _ lookup
    rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp earlier).1]
    exact earlier

theorem NameWriteSteps.memo_sound {before final : Encoder}
    (steps : NameWriteSteps before final) (sound : NameMemoSound before) : NameMemoSound final := by
  induction steps with
  | nil => exact sound
  | cons _ _ index appended remember _ ih => exact ih (sound.append index appended remember)

private theorem NameFieldWrites.prefix {encoder : Encoder} {key output}
    (fields : NameFieldWrites encoder key output) : encoder.names.bytes.val <+: output.bytes.val := by
  cases fields with
  | root tag => exact ⟨_, (write_byte_bytes tag).symm⟩
  | str tag _ parent _ write =>
    obtain ⟨_, count, appended⟩ := write_blob_fields write
    obtain ⟨_, _, countWord⟩ := written_count_word count
    rw [appended, write_u32_bytes countWord, write_row_bytes parent, write_byte_bytes tag]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  | num tag _ parent write =>
    obtain ⟨_, _, _, count, appended, _⟩ := write_nat_fields write
    obtain ⟨_, _, countWord⟩ := written_count_word count
    rw [appended, write_u32_bytes countWord, write_row_bytes parent, write_byte_bytes tag]
    simp only [List.append_assoc]
    exact List.prefix_append _ _

theorem NameWriteSteps.prefix {before final : Encoder} (steps : NameWriteSteps before final) :
    before.names.bytes.val <+: final.names.bytes.val ∧ before.rows.names.val <+: final.rows.names.val := by
  induction steps with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | cons _ fields _ appended _ _ ih =>
    exact ⟨fields.prefix.trans ih.1, (show _ <+: _ from ⟨_, appended.symm⟩).trans ih.2⟩

end

end Layered.Check.ModuleCodec
