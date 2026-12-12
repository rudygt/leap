import Layered.Check.ModuleDirectory
import Layered.Terms.Abstract

/-! # Ordered term reads and their physical operands -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement Leap.EndStatement.ModuleWire
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check.ModuleCodec

/-- An operand resolves against the tables at the entry to the term iteration. -/
def TermRowOperand (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (table : parse.artifact.arena.Table) (ref : WireRow) (key : U32) : Prop :=
  ∃ physical : parse.artifact.wire.Row, wireRow physical = ref ∧
    parse.artifact.arena.resolve physical rows imports table = Result.ok (.Ok key)

/-- The term node constructed from the independent wire reading's operands. -/
def TermNodeAt (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows) :
    TermRec → expr_ast.Node → Prop
  | .bound v, .Bound w => v = w.val
  | .sort u, .Sort v => ∃ r flag, wireRow r = u ∧ LevelRowAt rows imports r v flag
  | .const n us, .Const m vs =>
    TermRowOperand rows imports .Declarations n m ∧
    ∃ (levels : alloc.vec.Vec U32) (ops : List LevelOperand),
      us = ops.map (wireRow ∘ Prod.fst) ∧ levels.val = ops.map (·.2.1) ∧
      (∀ op ∈ ops, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok vs
  | .app a b, .App x y | .lam a b, .Lam x y | .pi a b, .Pi x y =>
    TermRowOperand rows imports .Terms a x ∧ TermRowOperand rows imports .Terms b y
  | .letE a b c, .Let x y z =>
    TermRowOperand rows imports .Terms a x ∧ TermRowOperand rows imports .Terms b y ∧
    TermRowOperand rows imports .Terms c z
  | .proj o f a, .Proj p g x =>
    TermRowOperand rows imports .Declarations o p ∧ f = g.val ∧
    TermRowOperand rows imports .Terms a x
  | .natLit words, .Nat val =>
    ∃ limbs : alloc.vec.Vec U32, words = limbs.val.map UScalar.val ∧
      num_bigint.biguint.BigUint.new limbs = Result.ok (alloc.sync.Arc.deref val)
  | .strLit text, .Str val =>
    ∃ field : Str, Leap.EndStatement.strToUTF8? field = some text ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str field =
        Result.ok (alloc.sync.Arc.deref val)
  | _, _ => False

/-- The parameter flag passed to the term interner comes from the same
universe operands as the decoded Sort or constant. -/
def TermLeafOperands (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (poly : Bool) : expr_ast.Node → Prop
  | .«Sort» key => ∃ operand, LevelRowAt rows imports operand key poly
  | .Const _ args => ∃ (levels : alloc.vec.Vec U32) (operands : List LevelOperand),
      levels.val = operands.map (·.2.1) ∧
      (∀ op ∈ operands, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok args ∧ poly = operands.any (·.2.2)
  | _ => True

private abbrev Reader := parse.artifact.wire.Reader
private abbrev Rows := parse.artifact.arena.Rows
private abbrev Needs := parse.artifact.arena.Needs
private abbrev Imports := Slice parse.artifact.InstalledRows
private abbrev TermStatus := core.result.Result ((alloc.vec.Vec Needs) × Needs) (error_ast.Error error.Diagnostic)
private abbrev TermStop := TermStatus × parse.Input × Reader
private abbrev TermField := parse.Input × Reader × Needs × Needs × Bool × expr_ast.Node
private abbrev TermResult := (TermStatus × parse.Input × Reader × Rows) ⊕
    ((alloc.vec.Vec Needs) × Needs × parse.Input × Reader × Rows)

private def TermFieldResult (input : parse.Input) (reader : Reader) (rows : Rows) (imports : Imports) :
    TermField ⊕ TermStop → Prop
  | .inl (selected, tail, _, _, poly, node) =>
    selected = input ∧ TermLeafOperands rows imports poly node ∧ ∃ record, reads readTerm (remainingBytes reader) record (remainingBytes tail) ∧
      TermNodeAt rows imports record node
  | .inr (.Err _, _, _) => True
  | .inr (.Ok _, _, _) => False

/-- Term records retain the cursor, term-node operands and actual interner
result for each table slot, even when the arena deduplicates a node. -/
inductive TermRowsRead (imports : Imports) :
    parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs →
    List (TermRec × U32) → parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs → Prop
  | nil {input reader rows needs literals} :
    TermRowsRead imports input reader rows needs literals ([] : List _) input reader rows needs literals
  | cons {input : parse.Input}
      {reader : Reader} {rows : Rows} {needs : alloc.vec.Vec Needs}
      {literals literals' : Needs} {after need poly node record
      scope key termRows nextNeeds rest out endReader outRows outNeeds outLiterals}
      (wire : reads readTerm (remainingBytes reader) record (remainingBytes after))
      (operands : TermNodeAt rows imports record node)
      (leaf : TermLeafOperands rows imports poly node)
      (intern : scope_backend.Storage.construct_artifact input.t.scope node poly = Result.ok (some key, scope))
      (assign : rows.terms.push key = Result.ok termRows)
      (needAt : needs.push need = Result.ok nextNeeds)
      (restRead : TermRowsRead imports
        {input with t := {input.t with scope}} after {rows with terms := termRows}
        nextNeeds literals' rest out endReader outRows outNeeds outLiterals) :
    TermRowsRead imports input reader rows needs literals ((record, key) :: rest)
      out endReader outRows outNeeds outLiterals

open Lean.Parser.Tactic in
local macro "term_reduce " h:ident : tactic => `(tactic|
  (repeat' first
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident))

open Lean.Parser.Tactic in
local macro "term_rejected " h:ident : tactic => `(tactic|
  (term_reduce $h:ident
   cases Result.ok_injective $h:ident
   trivial))

private theorem term_wire_tags :
    UInt8.ofNat ((0#8#uscalar : U8).val) = 0 ∧ UInt8.ofNat ((1#8#uscalar : U8).val) = 1 ∧
    UInt8.ofNat ((2#8#uscalar : U8).val) = 2 ∧ UInt8.ofNat ((6#8#uscalar : U8).val) = 6 ∧
    UInt8.ofNat ((7#8#uscalar : U8).val) = 7 ∧ UInt8.ofNat ((8#8#uscalar : U8).val) = 8 ∧
    UInt8.ofNat ((9#8#uscalar : U8).val) = 9 := by decide

private theorem term_binary_tags :
    UInt8.ofNat ((3#8#uscalar : U8).val) = 3 ∧ UInt8.ofNat ((4#8#uscalar : U8).val) = 4 ∧
    UInt8.ofNat ((5#8#uscalar : U8).val) = 5 := by decide

set_option maxHeartbeats 2000000 in
-- Each generated term branch preserves its own nested error sums.
private theorem read_terms_loop_rows (imports : Imports)
    (blocks : Slice U32) (arities : Slice Usize) (count : Usize) :
    ∀ input reader rows needs literals i result,
      parse.artifact.arena.read_terms_loop imports blocks arities input reader rows
        needs literals count i = Result.ok result →
      match result with
      | .inl (.Err _, _, _, _) => True
      | .inl (.Ok _, _, _, _) => False
      | .inr (outNeeds, outLiterals, out, tail, outRows) =>
        ∃ records, records.length = count.val - i.val ∧
          TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals := by
  intro input reader rows needs literals i result
  generalize measured : count.val - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows needs literals i result with
  | h remaining ih =>
    intro call
    rw [parse.artifact.arena.read_terms_loop] at call
    split at call
    · rename_i more
      obtain ⟨⟨status, afterTag⟩, readTag, call⟩ := bind_eq_ok call
      cases status with
      | Err _ =>
        dsimp! only at call
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok tag =>
        dsimp! only at call
        simp only [Aeneas.Std.bind_assoc] at call
        obtain ⟨required, _, call⟩ := bind_eq_ok call
        obtain ⟨candidate, decoded, call⟩ := bind_eq_ok call
        have fields : TermFieldResult input reader rows imports candidate := by
          have tagWire := reader_byte_fields readTag
          simp only [reads] at tagWire
          split at decoded
          · obtain ⟨⟨wordResult, after⟩, wordAt, decoded⟩ := bind_eq_ok decoded
            cases wordResult with
            | Err _ => cases Result.ok_injective decoded; trivial
            | Ok word =>
              cases Result.ok_injective decoded
              refine ⟨rfl, trivial, .bound word.val, ?_, rfl⟩
              have wordWire := reader_u32_fields wordAt
              simp only [reads] at wordWire
              simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, wordWire]
          · obtain ⟨⟨levelResult, after⟩, levelAt, decoded⟩ := bind_eq_ok decoded
            cases levelResult with
            | Err _ => cases Result.ok_injective decoded; trivial
            | Ok level =>
              rcases level with ⟨key, flag⟩
              cases Result.ok_injective decoded
              obtain ⟨ref, fields, lookup⟩ := reader_level_fields levelAt
              refine ⟨rfl, ⟨ref, lookup⟩, .sort (wireRow ref), ?_, ⟨ref, flag, rfl, lookup⟩⟩
              have levelWire := readRow_of_raw fields
              simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                tagWire, levelWire, term_wire_tags]
          · obtain ⟨⟨refResult, middle⟩, refAt, decoded⟩ := bind_eq_ok decoded
            cases refResult with
            | Err _ => term_rejected decoded
            | Ok ref =>
              term_reduce decoded
              obtain ⟨resolved, resolveAt, decoded⟩ := bind_eq_ok decoded
              cases resolved with
              | Err _ => term_rejected decoded
              | Ok key =>
                term_reduce decoded
                obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
                cases route with
                | inr stopped =>
                  rcases stopped with ⟨reason, _, _⟩
                  cases reason with
                  | Err _ => term_rejected decoded
                  | Ok _ =>
                    split at routed
                    · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
                      obtain ⟨_, _, routed⟩ := bind_eq_ok routed
                      cases Result.ok_injective routed
                    · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
                      cases lookup <;> cases Result.ok_injective routed
                | inl ready =>
                  rcases ready with ⟨selected, argsReader, required, arity⟩
                  have cursor : selected = input ∧ argsReader = middle := by
                    split at routed
                    · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
                      obtain ⟨_, _, routed⟩ := bind_eq_ok routed
                      cases Result.ok_injective routed
                      exact ⟨rfl, rfl⟩
                    · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
                      cases lookup <;> cases Result.ok_injective routed; exact ⟨rfl, rfl⟩
                  rw [cursor.1, cursor.2] at decoded
                  term_reduce decoded
                  obtain ⟨⟨argsResult, after⟩, argsAt, decoded⟩ := bind_eq_ok decoded
                  cases argsResult with
                  | Err _ => term_rejected decoded
                  | Ok args =>
                    rcases args with ⟨levels, poly⟩
                    term_reduce decoded
                    obtain ⟨ua, packed, decoded⟩ := bind_eq_ok decoded
                    cases Result.ok_injective decoded
                    obtain ⟨ops, _, argumentsWire, lookup, handles, parameters⟩ := read_arguments_fields argsAt
                    have refWire := readRow_of_raw (reader_row_fields refAt)
                    simp only [reads] at refWire argumentsWire
                    refine ⟨rfl, ⟨levels, ops, handles, lookup, packed, parameters⟩, .const (wireRow ref) (ops.map (wireRow ∘ Prod.fst)), ?_,
                      ⟨⟨ref, rfl, resolveAt⟩, levels, ops, rfl, handles, lookup, packed⟩⟩
                    simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                      tagWire, refWire, term_wire_tags, argumentsWire]
          · obtain ⟨⟨head, middle₁, need₁⟩, headAt, decoded⟩ := bind_eq_ok decoded
            cases head with
            | Err _ => term_rejected decoded
            | Ok x =>
              term_reduce decoded
              obtain ⟨⟨value, middle₂, need₂⟩, valueAt, decoded⟩ := bind_eq_ok decoded
              cases value with
              | Err _ => term_rejected decoded
              | Ok y =>
                term_reduce decoded
                obtain ⟨⟨body, after, required⟩, bodyAt, decoded⟩ := bind_eq_ok decoded
                cases body with
                | Err _ => term_rejected decoded
                | Ok z =>
                  term_reduce decoded
                  cases Result.ok_injective decoded
                  obtain ⟨r₁, b₁, k₁, _⟩ := reader_child_fields headAt
                  obtain ⟨r₂, b₂, k₂, _⟩ := reader_child_fields valueAt
                  obtain ⟨r₃, b₃, k₃, _⟩ := reader_child_fields bodyAt
                  have wire₁ := readRow_of_raw b₁
                  have wire₂ := readRow_of_raw b₂
                  have wire₃ := readRow_of_raw b₃
                  refine ⟨rfl, trivial, .letE (wireRow r₁) (wireRow r₂) (wireRow r₃), ?_,
                    ⟨⟨r₁, rfl, k₁⟩, ⟨r₂, rfl, k₂⟩, ⟨r₃, rfl, k₃⟩⟩⟩
                  simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, wire₁, wire₂, wire₃]
          · obtain ⟨⟨owner, middle₁⟩, ownerAt, decoded⟩ := bind_eq_ok decoded
            cases owner with
            | Err _ => term_rejected decoded
            | Ok parent =>
              term_reduce decoded
              obtain ⟨resolved, resolveAt, decoded⟩ := bind_eq_ok decoded
              cases resolved with
              | Err _ => term_rejected decoded
              | Ok slot =>
                term_reduce decoded
                obtain ⟨⟨field, middle₂⟩, fieldAt, decoded⟩ := bind_eq_ok decoded
                cases field with
                | Err _ => term_rejected decoded
                | Ok index =>
                  term_reduce decoded
                  obtain ⟨⟨operand, after, required⟩, operandAt, decoded⟩ := bind_eq_ok decoded
                  cases operand with
                  | Err _ => term_rejected decoded
                  | Ok child =>
                    obtain ⟨r, byteRead, bound, _⟩ := reader_child_fields operandAt
                    have ownerWire := readRow_of_raw (reader_row_fields ownerAt)
                    have indexWire := reader_u32_fields fieldAt
                    have childWire := readRow_of_raw byteRead
                    simp only [reads] at ownerWire indexWire childWire
                    by_cases isLocal : parent.slot = parse.artifact.wire.SELF_SLOT
                    · simp only [isLocal, ↓reduceIte] at decoded
                      term_reduce decoded
                      obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
                      cases Result.ok_injective decoded
                      refine ⟨rfl, trivial, .proj (wireRow parent) index.val (wireRow r), ?_,
                        ⟨⟨parent, rfl, resolveAt⟩, rfl, ⟨r, rfl, bound⟩⟩⟩
                      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                        tagWire, ownerWire, term_wire_tags, indexWire, childWire]
                    · simp only [isLocal, ↓reduceIte] at decoded
                      term_reduce decoded
                      cases Result.ok_injective decoded
                      refine ⟨rfl, trivial, .proj (wireRow parent) index.val (wireRow r), ?_,
                        ⟨⟨parent, rfl, resolveAt⟩, rfl, ⟨r, rfl, bound⟩⟩⟩
                      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                        tagWire, ownerWire, term_wire_tags, indexWire, childWire]
          · obtain ⟨⟨nat, after⟩, natAt, decoded⟩ := bind_eq_ok decoded
            cases nat with
            | Err _ => term_rejected decoded
            | Ok val =>
              term_reduce decoded
              cases Result.ok_injective decoded
              obtain ⟨limbs, bytes, built⟩ := reader_nat_fields natAt
              simp only [reads] at bytes
              refine ⟨rfl, trivial, .natLit (limbs.val.map UScalar.val), ?_, ⟨limbs, rfl, built⟩⟩
              simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, bytes]
          · obtain ⟨⟨str, after⟩, textAt, decoded⟩ := bind_eq_ok decoded
            cases str with
            | Err _ => term_rejected decoded
            | Ok val =>
              term_reduce decoded
              obtain ⟨owned, ownAt, decoded⟩ := bind_eq_ok decoded
              cases Result.ok_injective decoded
              obtain ⟨text, utf8, bytes⟩ := reader_text_fields textAt
              simp only [reads] at bytes
              refine ⟨rfl, trivial, .strLit text, ?_, ⟨val, utf8, ownAt⟩⟩
              simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, bytes]
          · by_cases low : (3#u8 : U8) ≤ tag
            · by_cases high : tag ≤ 5#u8
              · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
                try simp only [low, high, ↓reduceIte] at routed
                obtain ⟨⟨left, middle, needLeft⟩, leftAt, routed⟩ := bind_eq_ok routed
                cases left with
                | Err _ =>
                  term_reduce routed
                  cases Result.ok_injective routed
                  term_rejected decoded
                | Ok x =>
                  term_reduce routed
                  obtain ⟨⟨right, after, required⟩, rightAt, routed⟩ := bind_eq_ok routed
                  cases right with
                  | Err _ =>
                    term_reduce routed
                    cases Result.ok_injective routed
                    term_rejected decoded
                  | Ok y =>
                    obtain ⟨a, aAt, aKey, _⟩ := reader_child_fields leftAt
                    obtain ⟨b, bAt, bKey, _⟩ := reader_child_fields rightAt
                    have aWire := readRow_of_raw aAt
                    have bWire := readRow_of_raw bAt
                    have tags : tag = (3#8#uscalar : U8) ∨ tag = (4#8#uscalar : U8) ∨ tag = (5#8#uscalar : U8) := by
                      have hLow : 3 ≤ tag.val := low
                      have hHigh : tag.val ≤ 5 := high
                      have h : tag.val = 3 ∨ tag.val = 4 ∨ tag.val = 5 := by omega
                      exact h.elim (fun h => .inl (UScalar.eq_of_val_eq h))
                        (fun h => h.elim (fun h => .inr (.inl (UScalar.eq_of_val_eq h)))
                          (fun h => .inr (.inr (UScalar.eq_of_val_eq h))))
                    rcases tags with rfl | rfl | rfl
                    · term_reduce routed
                      cases Result.ok_injective routed
                      term_reduce decoded
                      cases Result.ok_injective decoded
                      refine ⟨rfl, trivial, .app (wireRow a) (wireRow b), ?_, ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩⟩⟩
                      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_binary_tags,
                        StateT.pure, tagWire, aWire, bWire]
                    · term_reduce routed
                      cases Result.ok_injective routed
                      term_reduce decoded
                      cases Result.ok_injective decoded
                      refine ⟨rfl, trivial, .lam (wireRow a) (wireRow b), ?_, ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩⟩⟩
                      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_binary_tags,
                        StateT.pure, tagWire, aWire, bWire]
                    · simp at routed
                      cases routed
                      term_reduce decoded
                      cases Result.ok_injective decoded
                      refine ⟨rfl, trivial, .pi (wireRow a) (wireRow b), ?_, ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩⟩⟩
                      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_binary_tags,
                        StateT.pure, tagWire, aWire, bWire]
              · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
                try simp only [low, high, ↓reduceIte] at routed
                cases Result.ok_injective routed
                term_reduce decoded
                obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
                term_rejected decoded
            · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
              try simp only [low, ↓reduceIte] at routed
              cases Result.ok_injective routed
              term_reduce decoded
              obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
              term_rejected decoded
        rcases candidate with ⟨selected, after, literals', need, poly, node⟩ | ⟨reason, stopped, stop⟩
        · obtain ⟨sameInput, leaf, record, wire, operands⟩ := fields
          subst selected
          term_reduce call
          obtain ⟨⟨interned, scope⟩, intern, call⟩ := bind_eq_ok call
          cases interned with
          | none =>
            simp only [core.option.Option.ok_or] at call
            term_reduce call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            trivial
          | some key =>
            simp only [core.option.Option.ok_or] at call
            term_reduce call
            obtain ⟨termRows, assign, call⟩ := bind_eq_ok call
            obtain ⟨nextNeeds, needAt, call⟩ := bind_eq_ok call
            let next := i.wrapping_add 1#usize
            have advance : next.val = i.val + 1 := usize_wrapping_succ_val i more (by scalar_tac)
            have within : i.val < count.val := more
            have shorter : count.val - next.val < remaining := by omega
            have following := ih _ shorter _ _ _ _ _ next result rfl call
            cases result with
            | inl bad => rcases bad with ⟨bad, _, _, _⟩; cases bad <;> exact following
            | inr out =>
              rcases out with ⟨outNeeds, outLiterals, out, tail, outRows⟩
              obtain ⟨rest, len, readRest⟩ := following
              exact ⟨(record, key) :: rest, by simp only [List.length_cons, len]; omega,
                .cons wire operands leaf intern assign needAt readRest⟩
        · dsimp! only at call
          simp only [bind_ok] at call
          cases Result.ok_injective call
          cases reason <;> exact fields
    · rename_i done
      cases Result.ok_injective call
      have past : count.val ≤ i.val := le_of_not_gt done
      exact ⟨[], (Nat.sub_eq_zero_of_le past).symm.trans measured, .nil⟩

theorem TermRowsRead.term_handles {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    outRows.terms.val = rows.terms.val ++ records.map Prod.snd := by
  induction trace with
  | nil => simp
  | cons _ _ _ _ assign _ _ ih =>
    rw [ih]
    simp only [vec_push_val assign, List.map_cons, List.append_assoc, List.singleton_append]

theorem TermRowsRead.decoded {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    reads (readMany records.length readTerm) (remainingBytes reader) (records.map Prod.fst)
      (remainingBytes tail) := by
  induction trace with
  | nil => rfl
  | cons wire _ _ _ _ _ _ ih =>
    simp only [reads] at wire ih ⊢
    simp only [List.length_cons, List.map_cons, readMany, Bind.bind, StateT.bind, wire, ih,
      Option.bind_some, Pure.pure, StateT.pure]

/-- The replay term phase consumes the independent term vector and appends exactly
its ordered term handles, with a construction and operand trace at every index. -/
theorem read_terms_decoded {imports : Imports} {blocks : Slice U32} {arities : Slice Usize}
    {input output : parse.Input} {reader tail : Reader} {rows outRows : Rows}
    {needs : alloc.vec.Vec Needs} {literals : Needs}
    (call : parse.artifact.arena.read_terms input reader imports rows blocks arities =
      Result.ok (.Ok (needs, literals), output, tail, outRows)) :
    ∃ records base start,
      reads (readVec 1 readTerm) (remainingBytes reader) (records.map Prod.fst) (remainingBytes tail) ∧
      outRows.terms.val = rows.terms.val ++ records.map Prod.snd ∧
      TermRowsRead imports input start rows (alloc.vec.Vec.new Needs) base records
        output tail outRows needs literals := by
  unfold parse.artifact.arena.read_terms at call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨size, start⟩, countAt, call⟩ := bind_eq_ok call
  cases size with
  | Err _ => cases Result.ok_injective call
  | Ok count =>
    obtain ⟨returned, loop, call⟩ := bind_eq_ok call
    have trace := read_terms_loop_rows imports blocks arities count _ _ _ _ _ _ _ loop
    cases returned with
    | inl returned =>
      cases Result.ok_injective call
      exact trace.elim
    | inr returned =>
      rcases returned with ⟨_, _, _, _, _⟩
      cases Result.ok_injective call
      obtain ⟨records, len, trace⟩ := trace
      have countWire := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countAt
      change readCount 1 (remainingBytes reader) = some (count.val, remainingBytes start) at countWire
      have wire := trace.decoded
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at len
      refine ⟨records, base, start, ?_, trace.term_handles, trace⟩
      simpa only [reads, readVec, Bind.bind, StateT.bind, countWire, Option.bind_some, ← len] using wire

/-- The actual acquisition reads the independent section prefix through the end
of the terms, leaving the precise start of the declaration payloads. -/
theorem ReaderBinds.term_prefix {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (manifest : Manifest) (names : List NameRec) (levels : List LevelRec) (layout : List DirectoryBlockRead)
      (terms : List (TermRec × U32)) (base : Needs) (start : Reader),
      manifest.tag = provenanceView tag ∧
      reads (do
        let hd ← readManifestPrefix
        let sparse ← readVec 36 readDependency
        let names ← readVec 1 readName
        let levels ← readVec 1 readLevel
        let blocks ← readVec 37 (readDirBlock hd.tag)
        pure ({hd with sparse}, names, levels, blocks))
        (bytes.val.map fun b => UInt8.ofNat b.val) (manifest, names, levels, layout.map DirectoryBlockRead.record)
        (remainingBytes call.replay.dirTail) ∧
      (layout.map DirectoryBlockRead.record).map (fun b => b.members.length) =
        call.replay.directory.sizes.val.map UScalar.val ∧
      DirectoryMembersAligned layout ∧
      DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows layout ∧
      (layout.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ layout, ∀ member ∈ b.placed,
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
      reads (readVec 1 readTerm) (remainingBytes call.replay.dirTail) (terms.map Prod.fst)
        (remainingBytes call.replay.termsTail) ∧
      call.rows.terms.val = call.replay.dirRows.terms.val ++ terms.map Prod.snd ∧
      TermRowsRead call.replay.imported.deref call.replay.afterDir start call.replay.dirRows
        (alloc.vec.Vec.new Needs) base terms call.replay.afterTerms call.replay.termsTail
        call.rows call.replay.needs call.replay.literals ∧
      StructuralReadsAt call.replay.initialRows call.replay.tables call.replay.imported.deref names levels ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (layout.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) := by
  obtain ⟨manifest, names, levels, layout, prov, prefixRead, counts, aligned, columns, distinct, fields, structural, dirAt⟩ := call.directory_prefix
  obtain ⟨terms, base, start, read, handles, trace⟩ := read_terms_decoded call.replay.readTerms
  exact ⟨manifest, names, levels, layout, terms, base, start, prov, prefixRead, counts, aligned, columns, distinct, fields,
    read, handles, trace, structural, dirAt⟩

private theorem ReadNameFields.decl_frame {rows imported input tag start appended id tail}
    (fields : ReadNameFields rows imported input tag start appended id tail) :
    DeclarationFrame input appended := by
  cases fields with
  | root => exact .refl _
  | str _ _ text intern =>
    obtain ⟨_, utf8, _⟩ := reader_text_fields text
    exact .str intern (.decoded utf8)
  | num _ _ _ intern => exact .num intern

theorem NameRowReads.decl_frame {imported input reader rows names out tail result}
    (run : NameRowReads imported input reader rows names out tail result) :
    DeclarationFrame input out ∧ result.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ fields _ _ ih => exact ⟨fields.decl_frame.trans ih.1, ih.2⟩

theorem LevelRowReads.decl_frame {imported input reader rows levels out tail result}
    (run : LevelRowReads imported input reader rows levels out tail result) :
    DeclarationFrame input out ∧ result.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

theorem TermRowsRead.decl_frame {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (run : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    DeclarationFrame input out ∧ outRows.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ _ _ _ _ _ _ ih => exact ih

private theorem TermLeafOperands.checked {rows : Rows} {imports : Imports} {poly : Bool} {node : expr_ast.Node}
    {levels : verified_arena.Arena level_ast.Univ} (leaf : TermLeafOperands rows imports poly node)
    (columns : UniverseOperandsOK levels rows imports) :
    NodeLevelsOK (fun l => l.val < arenaLen levels) node ∧
    (poly = false → NodeLevelsOK (LevelClosedA (arenaCell levels)) node) := by
  cases node <;> try exact ⟨trivial, fun _ => trivial⟩
  case «Sort» key =>
    obtain ⟨reference, found⟩ := leaf
    exact columns reference key poly found
  case Const key args =>
    obtain ⟨values, operands, content, found, arguments, params⟩ := leaf
    have levelsAt : UniverseArgs.toList args = operands.map (·.2.1) := by
      rw [universe_args_toList arguments]
      simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using content
    refine ⟨?_, ?_⟩
    · intro l included
      rw [levelsAt] at included
      obtain ⟨operand, selected, rfl⟩ := List.mem_map.mp included
      exact (columns operand.1 operand.2.1 operand.2.2 (found operand selected)).1
    · intro noParams l included
      rw [levelsAt] at included
      obtain ⟨operand, selected, rfl⟩ := List.mem_map.mp included
      have closed : operand.2.2 = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp (params.symm.trans noParams) operand selected)
      exact (columns operand.1 operand.2.1 operand.2.2 (found operand selected)).2 closed

/-- Artifact term interning extends the same store as the ordinary node builder.
The name, universe and declaration columns are read-only during this phase. -/
theorem TermRowsRead.store_ok {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals)
    (columns : UniverseOperandsOK input.t.u.levels rows imports)
    (store : StoreOK input.t.u.levels input.t.scope) (inst : InstOK input.t) :
    StoreOK out.t.u.levels out.t.scope ∧ InstOK out.t ∧ out.t.u = input.t.u ∧
      TermArenasExtend input.t.scope out.t.scope := by
  induction trace with
  | nil => exact ⟨store, inst, rfl, TermArenasExtend.refl _⟩
  | @cons input reader rows needs literals literals' after need poly node record scope key termRows nextNeeds
      rest out endReader outRows outNeeds outLiterals _ _ leaf intern _ _ _ ih =>
    obtain ⟨live, closed⟩ := leaf.checked columns
    obtain ⟨newStore, grows⟩ := storage_node_store_ok store closed live intern
    obtain ⟨values, valuesAt, cached⟩ := inst
    have newInst : InstOK { input.t with scope } :=
      ⟨values, valuesAt, cached.mono grows (ArenaExtends.refl _)⟩
    have sameColumns : UniverseOperandsOK input.t.u.levels { rows with terms := termRows } imports := by
      intro reference level params found
      have preserved : LevelRowAt rows imports reference level params := by
        simpa only [LevelRowAt, parse.artifact.arena.Rows.level] using found
      exact columns reference level params preserved
    obtain ⟨final, finalInst, levelsAt, growth⟩ := ih sameColumns newStore newInst
    exact ⟨final, finalInst, levelsAt, grows.trans growth⟩

private theorem TermRowsRead.level_frame {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    outRows.levels = rows.levels ∧ outRows.level_parameters = rows.level_parameters := by
  induction trace with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ ih => exact ih

/-- The ordered syntax passes preserve the physical store before any payload
row is checked. Imported universe operands are read at their actual table slots. -/
theorem ReplayBinds.syntax_store {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses)
    (store : StoreOK opened.t.u.levels opened.t.scope)
    (levels : LevelArenaWF opened.t.u.levels) (inst : InstOK opened.t)
    (imported : ImportedUniversesOK opened.t.u.levels call.imported.deref) :
    StoreOK call.afterTerms.t.u.levels call.afterTerms.t.scope ∧
      LevelArenaWF call.afterTerms.t.u.levels ∧ InstOK call.afterTerms.t ∧
      ArenaExtends opened.t.u.levels call.afterTerms.t.u.levels ∧
      TermArenasExtend opened.t.scope call.afterTerms.t.scope ∧
      LocalUniversesOK call.afterTerms.t.u.levels rows := by
  obtain ⟨_, _, _, afterNames, _, named, _, _, _, _, _, names, _, _, levelRows⟩ := read_tables_rows call.readTables
  obtain ⟨namedTerms, namedLevels, namedFlags⟩ := names.level_frame
  have initialLevels : LocalUniversesOK afterNames.t.u.levels named := by
    have initial := call.init
    unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at initial
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initial
    simp [LocalUniversesOK, namedLevels, namedFlags, ← Result.ok_injective initial, alloc.vec.Vec.new]
  obtain ⟨tablesWF, levelGrowth, localColumns, importedColumns, tablesTerms⟩ :=
    levelRows.universe_store (namedTerms.symm ▸ levels) initialLevels (namedTerms.symm ▸ imported)
  obtain ⟨_, _, _, _, _, _, _, _, dirTerms, dirLevels, dirFlags, _, _⟩ := directory_placement call.readDirectory
  have skeleton := congrArg term.Terms.scope tablesTerms
  have tablesScope : call.afterTables.t.scope = afterNames.t.scope := skeleton
  have storeAt : StoreOK call.afterDir.t.u.levels call.afterDir.t.scope := by
    rw [dirTerms, tablesScope]
    exact (namedTerms.symm ▸ store).mono_levels levelGrowth tablesWF.mem
  have instAt : InstOK call.afterDir.t := by
    rw [dirTerms, tablesTerms]
    exact (namedTerms.symm ▸ inst).level_grow levelGrowth
  have levelOperands : UniverseOperandsOK call.afterDir.t.u.levels call.dirRows call.imported.deref := by
    apply UniverseOperandsOK.of_columns
    · simpa only [LocalUniversesOK, dirTerms, dirLevels, dirFlags] using localColumns
    · rw [dirTerms]
      exact importedColumns
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.readTerms
  obtain ⟨output, instOutput, outputLevels, nodes⟩ := terms.store_ok levelOperands storeAt instAt
  refine ⟨output, ?_, instOutput, ?_, ?_, ?_⟩
  · rwa [outputLevels, dirTerms]
  · rw [outputLevels, dirTerms]
    simpa only [namedTerms] using levelGrowth
  · simpa only [dirTerms, tablesScope, namedTerms] using nodes
  · obtain ⟨levelsKept, flagsKept⟩ := terms.level_frame
    simpa only [LocalUniversesOK, outputLevels, dirTerms, levelsKept, flagsKept, dirLevels, dirFlags]
      using localColumns

/-- At the first payload block, every reserved declaration key is absent from
the opened receiver. Reading the syntax tables and directory preserves both
the effective declaration table and the rows saved by its active mask. -/
theorem ReplayBinds.payload_prefix_fresh {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses) :
    DirectoryRowFrame opened call.afterTerms rows.declarations.val ∧ rows.declarations.val.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, _, levels⟩ := read_tables_rows call.readTables
  obtain ⟨namesFrame, namesDecls⟩ := names.decl_frame
  obtain ⟨levelsFrame, levelsDecls⟩ := levels.decl_frame
  have tablesFrame := namesFrame.trans levelsFrame
  have empty : call.tables.declarations.val = [] := by
    rw [levelsDecls, namesDecls]
    have initial := call.init
    unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at initial
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initial
    rw [← Result.ok_injective initial]
    rfl
  obtain ⟨blocks, _, _, _, columns, distinct, _, directoryFrame⟩ := directory_placement call.readDirectory
  obtain ⟨_, _, declared, _, _, _, _, _⟩ := columns
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.readTerms
  obtain ⟨termsFrame, termsDecls⟩ := terms.decl_frame
  simp only [empty, List.nil_append] at declared
  rw [termsDecls, declared]
  refine ⟨⟨(tablesFrame.trans directoryFrame.1.1).trans termsFrame, ?_⟩, distinct⟩
  intro key found
  simpa only [tablesFrame.1.1] using directoryFrame.1.2 key found

end Layered.Check.ModuleCodec
