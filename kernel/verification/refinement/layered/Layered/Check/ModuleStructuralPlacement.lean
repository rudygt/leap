import Layered.Check.ModuleTermPlacement
import Layered.Check.InternName
import LeapRefinement.Levels.Store

/-! # Relocation of structural name and universe records -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement ModuleWire
open Leap.SessionTheory Leap.ModuleTheory

namespace Layered.Check.ModuleCodec

/-- Structural names retain the component bytes or numeric value when
their parent slot is relocated. -/
def NameKeyPlaced (ρ : Reloc) : env.NameKey → env.NameKey → Prop
  | .Root, .Root => True
  | .Str source part, .Str target text => target.val = ρ.name source.val ∧ part = text
  | .Num source part, .Num target value => target.val = ρ.name source.val ∧ part = value
  | _, _ => False

theorem written_name_cell_placed {ρ : Reloc}
    {encoder : Encoder} {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    (names : ∀ source index ref target, nameRowIndex encoder source = Result.ok index →
      wireRow (ownRow index) = wireRow ref →
      parse.artifact.arena.resolve ref rows imports .Names = Result.ok (.Ok target) →
      target.val = ρ.name source.val)
    {before after : parse.Input} {record : NameRec} {key : env.NameKey} {target : U32}
    (tables : NameTablesOK before.env)
    (hcompact : before.env.compact_name_intern = none)
    (written : NameRecordWritten encoder key record)
    (read : NameRecordAt rows imports before after target record) :
    ∃ cell, arenaCell after.env.name_keys target.val = some cell ∧ NameKeyPlaced ρ key cell := by
  cases record <;> cases key <;> try exact written.elim
  case root.Root =>
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨.Root, tables.2.2.2.1, trivial⟩
  case str.Str parent part =>
    obtain ⟨index, memoized, selected, utf8⟩ := written
    obtain ⟨ref, receiver, text, environment, operand, resolved, decoded, interned, rfl⟩ := read
    have same := Layered.Session.strToUTF8_inj utf8 decoded
    exact ⟨.Str receiver text, (str_name_tables tables hcompact interned).2.2.1,
      names _ _ _ _ memoized (selected.trans operand.symm) resolved, same⟩
  case num.Num parent part =>
    obtain ⟨index, memoized, selected, digits⟩ := written
    obtain ⟨ref, receiver, limbs, value, environment, operand, resolved, words, made, interned, rfl⟩ := read
    have limbsAt := word_values_injective (words.symm.trans digits)
    rw [num_bigint.biguint.BigUint.new_spec, limbsAt, num_bigint.biguint.BigUint.digitsValue_digits] at made
    have same : part = value := Result.ok_injective made
    exact ⟨.Num receiver value, (num_name_tables tables hcompact interned).2.2.1,
      names _ _ _ _ memoized (selected.trans operand.symm) resolved, same⟩

def levelView (level : Universe) : LevelView Nat :=
  match level with
  | .Zero => .zero
  | .Param parameter => .param parameter.val
  | .Succ child => .succ child.val
  | .Max left right => .max left.val right.val
  | .IMax left right => .imax left.val right.val

private theorem level_flag_eq {encoder written : Encoder} {node : Universe}
    (fields : LevelFieldWrites encoder node written) :
    levelFlag written node = levelFlag encoder node := by
  cases fields <;> first | rfl | simp [levelFlag, levelFlagBranch, bind_ok]

/-- The selected universe operands give both the relocated view and the same
parameter bit, even when the binary flag fold returns after the left child. -/
theorem written_level_cell_placed {ρ : Reloc}
    {encoder written : Encoder} {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    (names : ∀ source l r output target, encoder.name source = Result.ok (.Ok l, output) →
      wireRow l = wireRow r →
      parse.artifact.arena.resolve r rows imports .Names = Result.ok (.Ok target) →
      target.val = ρ.name source.val)
    (levels : ∀ source index ref target bit, levelRowIndex encoder source = Result.ok index →
      wireRow (ownRow index) = wireRow ref → LevelRowAt rows imports ref target bit →
      target.val = ρ.level source.val ∧ levelChildFlag encoder source = Result.ok bit)
    {record : LevelRec} {s t : Universe} {a b : Bool}
    (fields : LevelFieldWrites encoder s written)
    (source : LevelRecordWritten encoder s record) (sourceFlag : levelFlag written s = Result.ok a)
    (target : LevelRecordAt rows imports b record t)
    {receiver output : term.Universes} {key : U32}
    (store : Leap.Refinement.Levels.LevelArenaWF receiver.levels)
    (interned : verified_level_store.intern receiver.levels receiver.map t =
      Result.ok (some key, output.levels, output.map)) :
    arenaCell output.levels key.val = some t ∧
      levelView t = LevelView.reloc ρ (levelView s) ∧ a = b := by
  refine ⟨(Leap.Refinement.Levels.intern_spec store interned).2.2, ?_⟩
  rw [level_flag_eq fields] at sourceFlag
  cases record <;> cases s <;> try exact source.elim
  all_goals cases t <;> try exact target.elim
  case zero.Zero.Zero =>
    simp only [levelFlag, levelFlagBranch, bind_ok] at sourceFlag
    exact ⟨rfl, (Result.ok_injective sourceFlag).symm.trans target.symm⟩
  case param.Param.Param =>
    obtain ⟨l, output, named, lAt⟩ := source
    obtain ⟨rfl, r, rAt, resolved⟩ := target
    simp only [levelFlag, levelFlagBranch, bind_ok] at sourceFlag
    exact ⟨congrArg LevelView.param (names _ _ _ _ _ named (lAt.trans rAt.symm) resolved),
      (Result.ok_injective sourceFlag).symm⟩
  case succ.Succ.Succ =>
    obtain ⟨l, indexed, lAt⟩ := source
    obtain ⟨r, rAt, resolved⟩ := target
    obtain ⟨mapped, bit⟩ := levels _ _ _ _ _ indexed (lAt.trans rAt.symm) resolved
    exact ⟨congrArg LevelView.succ mapped, (Result.ok_injective
      (by simpa [levelFlag, levelFlagBranch, bit, bind_ok] using sourceFlag : Result.ok b = Result.ok a)).symm⟩
  case max.Max.Max | imax.IMax.IMax =>
    obtain ⟨l, r, lMemo, rMemo, lAt, rAt⟩ := source
    obtain ⟨l', r', left, right, lAt', rAt', rfl, lRead, rRead⟩ := target
    obtain ⟨leftAt, leftBit⟩ := levels _ _ _ _ _ lMemo (lAt.trans lAt'.symm) lRead
    obtain ⟨rightAt, rightBit⟩ := levels _ _ _ _ _ rMemo (rAt.trans rAt'.symm) rRead
    refine ⟨by simp only [levelView, LevelView.reloc, leftAt, rightAt], ?_⟩
    have flag : Result.ok (left || right) = Result.ok a := by
      cases left <;> simpa [levelFlag, levelFlagBranch, leftBit, rightBit, bind_ok] using sourceFlag
    exact (Result.ok_injective flag).symm

/-- Select the actual receiver name interner and the name prefix it read. -/
theorem ReaderBinds.name_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {records : SectionRecords} (decoded : decodeSection (bytes.val.map (fun b => UInt8.ofNat b.val)) = some records)
    {i : Nat} {record : NameRec} (selected : records.names[i]? = some record) :
    ∃ (source target : parse.Input) (rows : parse.artifact.arena.Rows) (key : U32),
      call.replay.tables.names.val[call.replay.initialRows.names.val.length + i]? = some key ∧
      rows = { call.replay.initialRows with names := rows.names } ∧
      rows.names.val = call.replay.tables.names.val.take (call.replay.initialRows.names.val.length + i) ∧
      NameRecordAt rows call.replay.imported.deref source target key record := by
  obtain ⟨observed, read, _, _, _, _, _, _, _, ⟨names, _, order, _, _, atName, _⟩, _⟩ := call.decoded_section
  have same := Option.some.inj (read.symm.trans decoded)
  obtain ⟨source, target, rows, key, keyAt, tables, earlier, interner⟩ :=
    atName i record (same.symm ▸ selected)
  refine ⟨source, target, rows, key, ?_, tables, ?_, interner⟩
  · rw [order, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, keyAt]
  · rw [earlier, order, List.take_length_add_append]

/-- Select the receiver universe interner with both exact vector prefixes. -/
theorem ReaderBinds.level_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {records : SectionRecords} (decoded : decodeSection (bytes.val.map (fun b => UInt8.ofNat b.val)) = some records)
    {i : Nat} {record : LevelRec} (selected : records.levels[i]? = some record) :
    let initial := call.replay.initialRows
    let final := call.replay.tables
    ∃ (source : parse.Input) (rows : parse.artifact.arena.Rows) (key : U32)
        (node : Universe) (bit : Bool) (out : term.Universes),
      final.levels.val[initial.levels.val.length + i]? = some key ∧
      final.level_parameters.val[initial.level_parameters.val.length + i]? = some bit ∧
      rows = { initial with names := final.names, levels := rows.levels, level_parameters := rows.level_parameters } ∧
      rows.levels.val = final.levels.val.take (initial.levels.val.length + i) ∧
      rows.level_parameters.val = final.level_parameters.val.take (initial.level_parameters.val.length + i) ∧
      LevelRecordAt rows call.replay.imported.deref bit record node ∧
      verified_level_store.intern source.t.u.levels source.t.u.map node = Result.ok (some key, out.levels, out.map) := by
  obtain ⟨observed, read, _, _, _, _, _, _, _, ⟨_, _, _, order, flags, _, atLevel⟩, _⟩ := call.decoded_section
  have same := Option.some.inj (read.symm.trans decoded)
  obtain ⟨source, rows, key, node, bit, out, keyAt, tables, earlier, bits, fields, interner⟩ :=
    atLevel i record (same.symm ▸ selected)
  dsimp only
  refine ⟨source, rows, key, node, bit, out, ?_, ?_, tables, ?_, ?_, fields, interner⟩
  · rw [order, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, keyAt]
    rfl
  · rw [flags, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, keyAt]
    rfl
  · rw [earlier, order, List.take_length_add_append, List.map_take]
  · rw [bits, flags, List.take_length_add_append, List.map_take]

end Layered.Check.ModuleCodec
