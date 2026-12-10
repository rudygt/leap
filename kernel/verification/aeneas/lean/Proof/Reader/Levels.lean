module

public import Proof.Spec.Records
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Basic
import all Init.Data.String.Iterate

private theorem zeroNat : "0".toNat? = some 0 := by
  unfold String.toNat? String.Slice.toNat?
  simp only [String.Slice.isNat]
  cbv

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- The generated universe constructor identifies a maximum with identical arguments. -/
theorem max_self (t : term.Terms) (i : U32) : term.Terms.max t i i = ok (i, t) := by
  simp [term.Terms.max, term.Universes.max, verified_level_store.make_max,
    core.option.Option.expect]

/-- An impredicative maximum with zero on the right uses the distinguished zero handle. -/
theorem imax_zero (t : term.Terms) (i : U32) :
    term.Terms.imax t i 0#u32 = ok (0#u32, t) := by
  simp [term.Terms.imax, term.Universes.imax, verified_level_store.make_imax,
    core.option.Option.expect]

/-- A syntactic universe reading cannot identify zero with an unreduced maximum. -/
theorem zero_not_max {names levels i} (h : LevelReads names levels i .zero) :
    ¬ LevelReads names levels i (.max .zero .zero) := by
  intro h'
  have := h.functional h'
  contradiction

/-- The record reading of the numeral `0`. Its digit test is decided as the Boolean it is, not as a statement about
every `Char`, whose instance enumerates all code points. -/
private theorem numberZeroNat : RecordJson.nat (.number "0") = some 0 := by
  rw [RecordJson.nat, zeroNat]
  decide

/-- The declarative record resolver retains the maximum constructor, including `max 0 0`. -/
theorem resolve_max_zero :
    readRecordLevel RecordTables.empty "max" (.array [.number "0", .number "0"]) =
      some (.max .zero .zero) := by
  simp [readRecordLevel, RecordJson.elements, RecordTables.empty, numberZeroNat]

/-- Exact syntactic refinement of every level constructor is false: a successful generated maximum returns a handle whose unique reading is zero, whereas record-order resolution retains `max 0 0`. -/
theorem max_zero_obstruction {t : term.Terms} {e : env.Environment}
    (hz : LevelReads e.name_keys t.u.levels 0#u32 .zero) :
    term.Terms.max t 0#u32 0#u32 = ok (0#u32, t) ∧
      readRecordLevel RecordTables.empty "max" (.array [.number "0", .number "0"]) =
        some (.max .zero .zero) ∧
      ¬ LevelReads e.name_keys t.u.levels 0#u32 (.max .zero .zero) :=
  ⟨max_self _ _, resolve_max_zero, zero_not_max hz⟩

end

end Kernel.Proof.Reader
