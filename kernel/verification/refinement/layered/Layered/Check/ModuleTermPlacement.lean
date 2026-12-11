import Layered.Check.ModulePayloadReads
import Layered.Check.ModuleTableWrites
import Layered.Check.Instantiate
import Layered.Check.ModuleRuleFuel
import Layered.Session.Spelling

/-! # Relocation of the inspected operands of a term record -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement ModuleWire
open Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)

namespace Layered.Check.ModuleCodec

private theorem universe_copy {values : Slice U32} :
    ∀ copied (index : Usize) output,
      expr_ast.universe_args.UniverseArgs.from_slice_loop values copied index = Result.ok output →
      output.val = copied.val ++ values.val.drop index.val := by
  partial_induct expr_ast.universe_args.UniverseArgs.from_slice_loop
  intro loop ih copied index output call
  dsimp only at call
  split at call
  · rename_i within
    have bound : index.val < values.val.length := by simpa using within
    obtain ⟨entry, selected, call⟩ := bind_eq_ok call
    obtain ⟨next, pushed, call⟩ := bind_eq_ok call
    simp only [lift, bind_ok] at call
    have entryAt : values.val[index.val] = entry := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem bound] at selected
      exact Result.ok_injective selected
    have advance := usize_wrapping_succ_val index bound values.property
    rw [ih _ _ _ call, vec_push_val pushed, advance, List.drop_eq_getElem_cons bound,
      entryAt, List.append_assoc, List.singleton_append]
  · rename_i past
    cases Result.ok_injective call
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt past), List.append_nil]

private theorem universe_args_handles {values : Slice U32} {args : expr_ast.universe_args.UniverseArgs}
    (call : term.universe_args values = Result.ok args) : UniverseArgs.toList args = values.val := by
  unfold term.universe_args expr_ast.universe_args.UniverseArgs.from_slice at call
  obtain ⟨copied, copiedAt, call⟩ := bind_eq_ok call
  have contents : copied.val = values.val := by
    simpa only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, show (0#usize).val = 0 by rfl, List.drop_zero,
      List.nil_append] using universe_copy _ _ _ copiedAt
  unfold expr_ast.universe_args.UniverseArgs.new at call
  simp only [alloc.vec.Vec.is_empty, bind_ok] at call
  split at call
  · rename_i empty
    cases Result.ok_injective call
    simpa [UniverseArgs.toList, contents] using ((List.isEmpty_iff.mp empty).symm)
  · simp only [lift, bind_ok] at call
    cases Result.ok_injective call
    exact contents

private theorem mapped_level_args {level : Nat → Nat}
    {source target : parse.artifact.arena.Rows}
    {sourceImports targetImports : Slice parse.artifact.InstalledRows}
    (placed : ∀ l r u v a b, wireRow l = wireRow r →
      LevelRowAt source sourceImports l u a → LevelRowAt target targetImports r v b →
      v.val = level u.val ∧ a = b) :
    ∀ (left right : List LevelOperand),
      left.map (wireRow ∘ Prod.fst) = right.map (wireRow ∘ Prod.fst) →
      (∀ op ∈ left, LevelRowAt source sourceImports op.1 op.2.1 op.2.2) →
      (∀ op ∈ right, LevelRowAt target targetImports op.1 op.2.1 op.2.2) →
      right.map (fun op => op.2.1.val) = left.map (fun op => level op.2.1.val) := by
  intro left
  induction left with
  | nil =>
    intro right aligned _ _
    cases right <;> simp_all
  | cons l rest ih =>
    intro right aligned old new
    cases right with
    | nil => simp at aligned
    | cons r later =>
      obtain ⟨head, tail⟩ := List.cons.inj (by simpa only [List.map_cons] using aligned)
      have headAt := (placed _ _ _ _ _ _ head (old l (by simp)) (new r (by simp))).1
      simp only [List.map_cons, headAt]
      exact congrArg (List.cons (level l.2.1.val))
        (ih later tail (fun _ found => old _ (List.mem_cons_of_mem _ found))
          (fun _ found => new _ (List.mem_cons_of_mem _ found)))

theorem word_values_injective {left right : List U32}
    (same : left.map UScalar.val = right.map UScalar.val) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons word rest ih =>
    cases right with
    | nil => simp at same
    | cons selected tail =>
      obtain ⟨head, following⟩ := List.cons.inj (by simpa only [List.map_cons] using same)
      rw [UScalar.eq_of_val_eq head, ih following]

/-- The two readings of one term record have relocated node fields when their
qualified operands resolve to the corresponding handles at the reading sites. -/
theorem term_node_placed {ρ : Leap.ModuleTheory.Reloc}
    {source target : parse.artifact.arena.Rows} {sourceImports targetImports : Slice parse.artifact.InstalledRows}
    (terms : ∀ ref s t, TermRowOperand source sourceImports .Terms ref s →
      TermRowOperand target targetImports .Terms ref t → t.val = ρ.node s.val)
    (decls : ∀ ref s t, TermRowOperand source sourceImports .Declarations ref s →
      TermRowOperand target targetImports .Declarations ref t → t.val = ρ.decl s.val)
    (levels : ∀ l r u v a b, wireRow l = wireRow r →
      LevelRowAt source sourceImports l u a → LevelRowAt target targetImports r v b →
      v.val = ρ.level u.val ∧ a = b)
    {record : TermRec} {s t : expr_ast.Node}
    (sAt : TermNodeAt source sourceImports record s) (tAt : TermNodeAt target targetImports record t) :
    Layered.Terms.physicalNodeV t = Leap.ModuleTheory.NodeView.reloc ρ (Layered.Terms.physicalNodeV s) := by
  cases record <;> cases s
  all_goals first
    | exact sAt.elim
    | simp only [TermNodeAt] at sAt
  all_goals cases t
  all_goals first
    | exact tAt.elim
    | simp only [TermNodeAt] at tAt
  all_goals simp only [Layered.Terms.physicalNodeV, Layered.Session.nodeV, Leap.ModuleTheory.NodeView.reloc]
  case bound.Bound.Bound =>
    rw [← sAt, ← tAt]
  case sort.Sort.Sort =>
    obtain ⟨l, a, lr, atLeft⟩ := sAt
    obtain ⟨r, b, rr, atRight⟩ := tAt
    rw [(levels _ _ _ _ _ _ (lr.trans rr.symm) atLeft atRight).1]
  case const.Const.Const =>
    obtain ⟨fromDecl, fromValues, left, refsFrom, leftAt, prefixLeft, copiedLeft⟩ := sAt
    obtain ⟨toDecl, toValues, right, refsTo, rightAt, prefixRight, copiedRight⟩ := tAt
    rw [decls _ _ _ fromDecl toDecl, universe_args_handles copiedLeft, universe_args_handles copiedRight]
    simp only [alloc.vec.Vec.deref, Slice.from_val, leftAt, rightAt, List.map_map, Function.comp_def]
    rw [mapped_level_args levels left right (refsFrom.symm.trans refsTo) prefixLeft prefixRight]
  case app.App.App | lam.Lam.Lam | pi.Pi.Pi =>
    rw [terms _ _ _ sAt.1 tAt.1, terms _ _ _ sAt.2 tAt.2]
  case letE.Let.Let =>
    rw [terms _ _ _ sAt.1 tAt.1, terms _ _ _ sAt.2.1 tAt.2.1, terms _ _ _ sAt.2.2 tAt.2.2]
  case proj.Proj.Proj =>
    rw [decls _ _ _ sAt.1 tAt.1, ← tAt.2.1, sAt.2.1, terms _ _ _ sAt.2.2 tAt.2.2]
  case natLit.Nat.Nat =>
    obtain ⟨left, words, leftAt⟩ := sAt
    obtain ⟨right, words', rightAt⟩ := tAt
    have same : left.val = right.val := word_values_injective (words.symm.trans words')
    have vec : left = right := by
      apply alloc.vec.Vec.ext
      exact same
    have value := Result.ok_injective (leftAt.symm.trans (vec.symm ▸ rightAt))
    exact congrArg (fun raw : num_bigint.biguint.BigUint => Leap.SessionTheory.NodeView.natLit raw.val) value.symm
  case strLit.Str.Str =>
    obtain ⟨left, fromText, leftAt⟩ := sAt
    obtain ⟨right, toText, rightAt⟩ := tAt
    have same := Layered.Session.strToUTF8_inj fromText toText
    have value := Result.ok_injective (leftAt.symm.trans (same.symm ▸ rightAt))
    exact congrArg Leap.SessionTheory.NodeView.strLit value.symm

private theorem ArgumentWrites.placed {level : Nat → Nat}
    {before after : Encoder} {args : List U32} {refs : List Row}
    {target : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    (writes : ArgumentWrites before args refs after)
    (placed : ∀ (encoder after : Encoder) (source : U32) row ref key flag, encoder.level source = Result.ok (.Ok row, after) →
      wireRow row = wireRow ref → LevelRowAt target imports ref key flag → key.val = level source.val)
    {ops : List LevelOperand} (matched : refs.map wireRow = ops.map (wireRow ∘ Prod.fst))
    (read : ∀ op ∈ ops, LevelRowAt target imports op.1 op.2.1 op.2.2) :
    ops.map (fun op => op.2.1.val) = args.map (fun arg => level arg.val) := by
  induction writes generalizing ops with
  | nil => cases ops <;> simp_all
  | cons encoded _ _ ih =>
    cases ops with
    | nil => simp at matched
    | cons op rest =>
      obtain ⟨head, tail⟩ := List.cons.inj (by simpa only [List.map_cons] using matched)
      have found := placed _ _ _ _ _ _ _ encoded head (read op (by simp))
      simp only [List.map_cons, found]
      exact congrArg (List.cons _) (ih tail (fun _ member => read _ (List.mem_cons_of_mem _ member)))

/-- A writer's term key carries the actual memo indices of its children. The
receiver's reading of that key relocates the original node when the selected
writer and reader operands agree through the placement. -/
theorem written_term_node_placed {ρ : Leap.ModuleTheory.Reloc}
    {before after : Encoder} {target : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows}
    (terms : ∀ source index key, lookupTermId before source = Result.ok index →
      TermRowOperand target imports .Terms (wireRow (ownRow index)) key → key.val = ρ.node source.val)
    (decls : ∀ source row encoded key, before.declaration source = Result.ok (.Ok row, encoded) →
      TermRowOperand target imports .Declarations (wireRow row) key → key.val = ρ.decl source.val)
    (levels : ∀ (encoder after : Encoder) (source : U32) row ref key flag, encoder.level source = Result.ok (.Ok row, after) →
      wireRow row = wireRow ref → LevelRowAt target imports ref key flag → key.val = ρ.level source.val)
    {record : TermRec} {s key t : expr_ast.Node}
    (keyed : TermKeyFields before s key) (written : TermRecordWritten before after key record)
    (read : TermNodeAt target imports record t) :
    Layered.Terms.physicalNodeV t = Leap.ModuleTheory.NodeView.reloc ρ (Layered.Terms.physicalNodeV s) := by
  have placeChild (source index resolved : U32) (ref : WireRow)
      (memo : lookupTermId before source = Result.ok index) (same : ref = wireRow (ownRow index))
      (operand : TermRowOperand target imports .Terms ref resolved) : resolved.val = ρ.node source.val :=
    terms source index resolved memo (same ▸ operand)
  cases record <;> cases key
  all_goals first
    | exact written.elim
    | simp only [TermRecordWritten] at written
  all_goals cases s
  all_goals first
    | exact keyed.elim
    | simp only [TermKeyFields, reduceCtorEq] at keyed
  all_goals cases t
  all_goals first
    | exact read.elim
    | simp only [TermNodeAt] at read
  all_goals simp only [Layered.Terms.physicalNodeV, Layered.Session.nodeV, Leap.ModuleTheory.NodeView.reloc]
  case bound.Bound.Bound.Bound =>
    injection keyed with same
    rw [← read, written, same]
  case sort.Sort.Sort.Sort =>
    obtain ⟨row, _, writtenRef, selected⟩ := written
    obtain ⟨ref, flag, readRef, resolved⟩ := read
    injection keyed with same
    rw [same, levels _ _ _ _ _ _ _ selected (writtenRef.trans readRef.symm) resolved]
  case const.Const.Const.Const =>
    obtain ⟨row, encoded, tag, headEnd, countEnd, args, refs, headRef, levelRefs, selected,
      _, _, asSlice, _, argumentWrites⟩ := written
    obtain ⟨readHead, values, ops, readRefs, valuesAt, resolved, interned⟩ := read
    injection keyed with sameHead sameArgs
    have headAt := decls _ _ _ _ selected (headRef.symm ▸ readHead)
    have argsAt := argumentWrites.placed levels (levelRefs.trans readRefs) resolved
    have argsEq := Layered.Check.universe_args_slice asSlice
    rw [sameHead, sameArgs, headAt, universe_args_handles interned, ← argsEq]
    simp only [alloc.vec.Vec.deref, Slice.from_val, valuesAt, List.map_map, Function.comp_def]
    rw [argsAt]
  case app.App.App.App | lam.Lam.Lam.Lam | pi.Pi.Pi.Pi =>
    have left := placeChild _ _ _ _ keyed.1 written.1 read.1
    have right := placeChild _ _ _ _ keyed.2 written.2 read.2
    rw [left, right]
  case letE.Let.Let.Let =>
    have ty := placeChild _ _ _ _ keyed.1 written.1 read.1
    have value := placeChild _ _ _ _ keyed.2.1 written.2.1 read.2.1
    have body := placeChild _ _ _ _ keyed.2.2 written.2.2 read.2.2
    rw [ty, value, body]
  case proj.Proj.Proj.Proj =>
    obtain ⟨row, _, ownerAt, fieldAt, subjectAt, selected⟩ := written
    have parent := decls _ _ _ _ selected (ownerAt.symm ▸ read.1)
    have subject := placeChild _ _ _ _ keyed.2.2 subjectAt read.2.2
    rw [keyed.1, keyed.2.1, parent, ← read.2.1, fieldAt, subject]
  case natLit.Nat.Nat.Nat =>
    obtain ⟨limbs, words, made⟩ := read
    have digits := word_values_injective (words.symm.trans written)
    injection keyed with same
    rw [num_bigint.biguint.BigUint.new_spec, digits, num_bigint.biguint.BigUint.digitsValue_digits] at made
    have value := congrArg num_bigint.biguint.BigUint.val (Result.ok_injective made)
    exact congrArg Leap.SessionTheory.NodeView.natLit
      (value.symm.trans (congrArg num_bigint.biguint.BigUint.val same.symm))
  case strLit.Str.Str.Str =>
    obtain ⟨sourceText, sourceView, sourceUtf8⟩ := written
    obtain ⟨targetText, targetUtf8, made⟩ := read
    have sourceWritten := Layered.Session.strToUTF8_of_bytes (Layered.Session.bv_strOfString sourceView)
    have targetRead := Layered.Session.strToUTF8_of_bytes (Layered.Session.bv_stringOfStr made)
    have value := Option.some.inj (targetRead.symm.trans
      (targetUtf8.trans (sourceUtf8.symm.trans sourceWritten)))
    injection keyed with same
    exact congrArg Leap.SessionTheory.NodeView.strLit (value.trans same.symm)

/-- The selected term uses the exact prefix of previously read term indices.
The name, universe and declaration tables are already fixed at that bind. -/
theorem TermRowsRead.member_at {imports input reader rows needs literals records
    output tail outRows outNeeds outLiterals}
    (read : TermRowsRead imports input reader rows needs literals records output tail outRows outNeeds outLiterals)
    {i : Nat} {record : TermRec} {key : U32} (selected : records[i]? = some (record, key)) :
    ∃ (before : parse.Input) (start finish : parse.artifact.wire.Reader)
        (atRows : parse.artifact.arena.Rows) (fields : expr_ast.Node) (poly : Bool) (scope : scope_backend.Storage),
      atRows = { rows with terms := atRows.terms } ∧
      atRows.terms.val = rows.terms.val ++ (records.take i).map Prod.snd ∧
      reads readTerm (remainingBytes start) record (remainingBytes finish) ∧
      TermNodeAt atRows imports record fields ∧
      scope_backend.Storage.construct_artifact before.t.scope fields poly = Result.ok (some key, scope) := by
  induction read generalizing i with
  | nil => simp at selected
  | @cons input reader rows needs literals literals' after need poly node head scope id termRows nextNeeds
      rest out endReader outRows outNeeds outLiterals wire operands _ intern assign needAt restRead ih =>
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
      exact ⟨input, reader, after, rows, node, poly, scope, rfl, by simp, wire, operands, intern⟩
    | succ i =>
      obtain ⟨before, start, finish, atRows, fields, generic, arena, frame, termsAt, readAt, fieldAt, made⟩ :=
        ih (i := i) (by simpa using selected)
      refine ⟨before, start, finish, atRows, fields, generic, arena, ?_, ?_, readAt, fieldAt, made⟩
      · rw [frame]
      · simpa only [vec_push_val assign, List.take_succ_cons, List.map_cons, List.append_assoc,
          List.singleton_append] using termsAt

/-- A term in the independent section decoder is read at the corresponding
interner bind, with the actual term-prefix table for its local operands. -/
theorem ReaderBinds.term_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {records : SectionRecords} (decoded : decodeSection (bytes.val.map (fun b => UInt8.ofNat b.val)) = some records)
    {i : Nat} {record : TermRec} (selected : records.terms[i]? = some record) :
    ∃ (key : U32) (receiver : parse.Input) (start finish : parse.artifact.wire.Reader)
        (atRows : parse.artifact.arena.Rows) (fields : expr_ast.Node) (poly : Bool) (scope : scope_backend.Storage),
      call.rows.terms.val[call.replay.dirRows.terms.val.length + i]? = some key ∧
      atRows = { call.replay.dirRows with terms := atRows.terms } ∧
      atRows.terms.val = call.rows.terms.val.take (call.replay.dirRows.terms.val.length + i) ∧
      reads readTerm (remainingBytes start) record (remainingBytes finish) ∧
      TermNodeAt atRows call.replay.imported.deref record fields ∧
      scope_backend.Storage.construct_artifact receiver.t.scope fields poly = Result.ok (some key, scope) := by
  obtain ⟨observed, read, _, terms, _, _, termsEq, handles, trace, _⟩ := call.decoded_section
  have same := Option.some.inj (decoded.symm.trans read)
  rw [same, termsEq, List.getElem?_map] at selected
  obtain ⟨⟨field, key⟩, indexed, fieldEq⟩ := Option.map_eq_some_iff.mp selected
  change field = record at fieldEq
  subst field
  obtain ⟨receiver, start, finish, atRows, fields, poly, scope, frame, prefixAt, wire, operands, interned⟩ :=
    trace.member_at indexed
  refine ⟨key, receiver, start, finish, atRows, fields, poly, scope, ?_, frame, ?_, wire, operands, interned⟩
  · rw [handles, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, indexed]
    rfl
  · rw [prefixAt, handles, List.take_length_add_append, List.map_take]

end Layered.Check.ModuleCodec
