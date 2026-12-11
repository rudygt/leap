import Layered.Check.ModuleReturns
import Layered.Check.QuotientCalls
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.StageTrack
import Layered.Check.Unwind

/-! # Name keys through artifact acquisition -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check.ModuleCodec

private theorem cell_lt_len {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hwf : ArenaWF a) {i : Nat} {x : α} (h : arenaCell a i = some x) : i < arenaLen a := by
  rw [arenaCell_eq_vals hwf] at h
  rw [← arenaVals_length hwf]
  exact (List.getElem?_eq_some_iff.mp h).1

private theorem format_str_parent_live {environment : env.Environment} {parent : U32}
    {part text : alloc.sync.Arc Str} {buf buf' : String} (tables : NameTablesOK environment)
    (read : env.format_str_display environment.names parent part buf = Result.ok (text, buf')) :
    parent.val < arenaLen environment.name_keys := by
  unfold env.format_str_display at read
  split at read
  · next h0 =>
    subst h0
    exact cell_lt_len tables.2.1 tables.2.2.2.1
  · simp only [lift, bind_ok] at read
    obtain ⟨_, indexed, _⟩ := bind_eq_ok read
    have cell := Layered.Check.index_cell_iff.mp indexed
    have index : (UScalar.cast .Usize parent).val = parent.val := by scalar_tac
    rw [index] at cell
    rw [← tables.2.2.1]
    exact cell_lt_len tables.1 cell

private theorem format_num_parent_live {environment : env.Environment} {parent : U32}
    {part : num_bigint.biguint.BigUint} {text : alloc.sync.Arc Str} {buf buf' : String}
    (tables : NameTablesOK environment)
    (read : env.format_num_display environment.names parent part buf = Result.ok (text, buf')) :
    parent.val < arenaLen environment.name_keys := by
  unfold env.format_num_display at read
  obtain ⟨_, -, read⟩ := bind_eq_ok read
  split at read
  · simp only [lift, bind_ok] at read
    obtain ⟨_, indexed, _⟩ := bind_eq_ok read
    have cell := Layered.Check.index_cell_iff.mp indexed
    have index : (UScalar.cast .Usize parent).val = parent.val := by scalar_tac
    rw [index] at cell
    rw [← tables.2.2.1]
    exact cell_lt_len tables.1 cell
  · next hne =>
    have h0 : parent = 0#u32 := by
      by_contra hne'
      exact hne (bne_iff_ne.mpr hne')
    subst h0
    exact cell_lt_len tables.2.1 tables.2.2.2.1

private theorem str_name_to_intern {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Str pre part) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev; cases hc; rfl
  unfold env.Environment.str_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.str_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair,
    core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at hin
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

private theorem num_name_to_intern {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Num pre num) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev; cases hc; rfl
  unfold env.Environment.num_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

/-- A returned string interning call either finds a live key or reads the
prefix while building its display. Only the text validity is inherited. -/
private theorem name_keys_str {before after : env.Environment} {parent n : U32} {part : Str}
    (names : NameKeysOK before) (hcomp : before.compact_name_intern = none)
    (utf8 : ∃ text, strToUTF8? part = some text)
    (call : before.str_name parent part = Result.ok (n, after)) :
    NameKeysOK after ∧ after.compact_name_intern = none := by
  obtain ⟨buf, buf', hin⟩ := str_name_to_intern hcomp call
  have hpre : parent.val < arenaLen before.name_keys := by
    rcases intern_name_old_or_display names.tables hin with old | ⟨_, read⟩
    · exact (names.strParent _ _ _ old).trans (cell_lt_len names.tables.2.1 old)
    · unfold keyDisplay at read
      obtain ⟨⟨_, _⟩, formatted, _⟩ := bind_eq_ok read
      exact format_str_parent_live names.tables formatted
  exact Layered.Session.NameKeysOK.strName names hcomp hpre utf8 call

/-- Numeric interning obtains prefix liveness from its returned call. -/
private theorem name_keys_num {before after : env.Environment} {parent n : U32}
    {part : num_bigint.biguint.BigUint} (names : NameKeysOK before)
    (hcomp : before.compact_name_intern = none)
    (call : before.num_name parent part = Result.ok (n, after)) :
    NameKeysOK after ∧ after.compact_name_intern = none := by
  obtain ⟨buf, buf', hin⟩ := num_name_to_intern hcomp call
  have hpre : parent.val < arenaLen before.name_keys := by
    rcases intern_name_old_or_display names.tables hin with old | ⟨_, read⟩
    · exact (names.numParent _ _ _ old).trans (cell_lt_len names.tables.2.1 old)
    · unfold keyDisplay at read
      obtain ⟨⟨_, _⟩, formatted, _⟩ := bind_eq_ok read
      exact format_num_parent_live names.tables formatted
  exact Layered.Session.NameKeysOK.numName names hcomp hpre call

/-- A structural string suffix read from the receiver's keys is UTF-8. -/
private theorem name_key_suffix_utf8 {environment : env.Environment} {n parent : U32}
    {part : alloc.sync.Arc Str} (names : NameKeysOK environment)
    (read : environment.name_key n = Result.ok (.Str parent part)) :
    ∃ text, strToUTF8? (alloc.sync.Arc.deref part) = some text := by
  unfold env.Environment.name_key at read
  simp only [lift, bind_ok] at read
  have cell := Layered.Check.index_cell_iff.mp read
  have index : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  rw [index] at cell
  exact names.utf8 _ _ _ cell

private theorem copy_marker_utf8 : strToUTF8? parse.views.COPY = some "_leap_copy" := by
  apply Layered.Session.strToUTF8_of_bytes
  have checked : "_leap_copy".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
  have ascii c (member : c ∈ "_leap_copy".toList) : c.toNat < 128 :=
    of_decide_eq_true (List.all_eq_true.mp checked c member)
  rw [parse.views.COPY, Layered.Session.bv, toStr_ascii (lit_fits _ (by decide)) ascii,
    Layered.Session.sbv_ascii ascii]

private theorem ascii_text_decodes {text : Str} (ascii : ∀ b ∈ text.val, b.val < 128) :
    ∃ spelling, strToUTF8? text = some spelling := by
  let chars := text.val.map (fun b => Char.ofUInt8 b.val.toUInt8)
  have fromByte (b : U8) (small : b.val < 128) : (Char.ofUInt8 b.val.toUInt8).toNat = b.val := by
    change b.val.toUInt8.toUInt32.toNat = b.val
    rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat_of_lt' (by have : UInt8.size = 256 := rfl; omega)]
  have charsAscii : ∀ c ∈ chars, c.toNat < 128 := by
    intro c member
    obtain ⟨byte, inText, rfl⟩ := List.mem_map.mp member
    rw [fromByte byte (ascii byte inText)]
    exact ascii byte inText
  refine ⟨String.ofList chars, Layered.Session.strToUTF8_of_bytes ?_⟩
  rw [Layered.Session.sbv_ascii (by simpa only [String.toList_ofList] using charsAscii),
    String.toList_ofList]
  simp only [Layered.Session.bv, chars, List.map_map]
  apply List.map_congr_left
  intro b mem
  exact (fromByte b (ascii b mem)).symm

private theorem ascii_component {text part : Str} {range : core.ops.range.Range Usize}
    (ascii : ∀ b ∈ text.val, b.val < 128)
    (read : Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text
      range = Result.ok part) : ∃ spelling, strToUTF8? part = some spelling := by
  simp only [Str.Insts.CoreOpsIndexIndex.index, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet] at read
  split at read
  · simp only [bind_ok] at read
    cases Result.ok_injective read
    apply ascii_text_decodes
    intro b mem
    simp only [Slice.from_val] at mem
    exact ascii b (List.mem_of_mem_take (List.mem_of_mem_drop mem))
  · simp at read

private theorem ascii_name_loop {text : Str} {bytes : Slice U8}
    (ascii : ∀ b ∈ text.val, b.val < 128) :
    ∀ (input : env.Environment) (n : U32) (s i : Usize) (out : U32 × env.Environment),
      env.Environment.name_loop text input bytes n s i = Result.ok out →
      NameKeysOK input → input.compact_name_intern = none →
      NameKeysOK out.2 ∧ out.2.compact_name_intern = none := by
  partial_induct env.Environment.name_loop
  intro loop ih input n s i out call keys hcomp
  dsimp only at call
  split at call
  · obtain ⟨s1, hs1, call⟩ := bind_eq_ok call
    obtain ⟨⟨self1, n1, start1⟩, hstep, call⟩ := bind_eq_ok call
    obtain ⟨i3, -, call⟩ := bind_eq_ok call
    have hnext : NameKeysOK self1 ∧ self1.compact_name_intern = none := by
      cases s1 with
      | inr t =>
        have ht : t = (input, n, s) := by
          split at hs1
          · cases Result.ok_injective hs1
          · obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Result.ok_injective hs1
            · exact (Sum.inr.inj (Result.ok_injective hs1)).symm
        subst ht
        cases Result.ok_injective hstep
        exact ⟨keys, hcomp⟩
      | inl _ =>
        obtain ⟨⟨self2, n2⟩, hpart, hstep⟩ := bind_eq_ok hstep
        obtain ⟨start2, -, hstep⟩ := bind_eq_ok hstep
        cases (Prod.mk.inj (Result.ok_injective hstep)).1
        split at hpart
        · obtain ⟨s2, hidx, hpart⟩ := bind_eq_ok hpart
          obtain ⟨⟨n3, self3⟩, hstr, hpart⟩ := bind_eq_ok hpart
          cases (Prod.mk.inj (Result.ok_injective hpart)).1
          exact name_keys_str keys hcomp (ascii_component ascii hidx) hstr
        · cases (Prod.mk.inj (Result.ok_injective hpart)).1
          exact ⟨keys, hcomp⟩
    exact ih _ _ _ _ _ call hnext.1 hnext.2
  · cases Result.ok_injective call
    exact ⟨keys, hcomp⟩

private theorem name_quot_ctor_keys {input output : env.Environment} {n : U32}
    (keys : NameKeysOK input) (hcomp : input.compact_name_intern = none)
    (call : input.name (toStr "Quot.mk") = Result.ok (n, output)) :
    NameKeysOK output ∧ output.compact_name_intern = none := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  obtain ⟨result, _, call⟩ := bind_eq_ok call
  cases result with
  | none =>
    obtain ⟨bytes, _, call⟩ := bind_eq_ok call
    refine ascii_name_loop (text := toStr "Quot.mk") (bytes := bytes) ?_ _ _ _ _ _ call keys hcomp
    have checked : "Quot.mk".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
    have ascii c (mem : c ∈ "Quot.mk".toList) : c.toNat < 128 :=
      of_decide_eq_true (List.all_eq_true.mp checked c mem)
    intro byte inText
    have values := toStr_ascii (lit_fits "Quot.mk" (by decide)) ascii
    have member : byte.val ∈ "Quot.mk".toList.map Char.toNat :=
      values ▸ List.mem_map_of_mem inText
    obtain ⟨c, inName, value⟩ := List.mem_map.mp member
    exact value ▸ ascii c inName
  | some _ =>
    cases Result.ok_injective call
    exact ⟨keys, hcomp⟩

/-- Only the optional constructor spelling can change the name keys
before the primitive sort check. -/
theorem quotient_replay_name_keys {input output : parse.Input} {row : env.Decl} {display : U32}
    (keys : NameKeysOK input.env) (hcomp : input.env.compact_name_intern = none)
    (replayed : quotient.check_replayed input row display = Result.ok (.Ok (), output)) :
    NameKeysOK output.env ∧ output.env.compact_name_intern = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, atCtor, _, primitive, _⟩ := quotient_replayed_calls replayed
  rw [quotient_primitive_frame primitive]
  rcases atCtor with ⟨_, _, named, _⟩ | ⟨_, _, rfl, _⟩
  · exact name_quot_ctor_keys keys hcomp named
  · exact ⟨keys, hcomp⟩

private theorem DecoderNameText.utf8 {entry : env.Environment} {part : Str}
    (read : DecoderNameText entry part) (keys : NameKeysOK entry) :
    ∃ spelling, strToUTF8? part = some spelling := by
  cases read with
  | decoded utf8 => exact ⟨_, utf8⟩
  | suffix read => exact name_key_suffix_utf8 keys read
  | copyMarker => exact ⟨_, copy_marker_utf8⟩

theorem DecoderNameSteps.name_keys {entry after : env.Environment}
    (steps : DecoderNameSteps entry after) (keys : NameKeysOK entry)
    (hcomp : entry.compact_name_intern = none) :
    NameKeysOK after ∧ after.compact_name_intern = none := by
  induction steps with
  | refl => exact ⟨keys, hcomp⟩
  | num call => exact name_keys_num keys hcomp call
  | trans _ _ first second =>
    obtain ⟨k1, c1⟩ := first keys hcomp
    exact second k1 c1
  | str _ read call ih =>
    obtain ⟨k1, c1⟩ := ih keys hcomp
    exact name_keys_str k1 c1 (read.utf8 keys) call

private theorem name_keys_frame {entry after : env.Environment} (keys : NameKeysOK entry)
    (same : envNameFields after = envNameFields entry) : NameKeysOK after :=
  Layered.Session.NameKeysOK.congr_names keys (congrArg Prod.fst same) (congrArg (fun f => f.2.1) same)
    (congrArg (fun f => f.2.2.1) same) (congrArg (fun f => f.2.2.2) same)

private theorem refresh_context_env_eq {a b : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context a force = Result.ok b) : b.env = a.env := by
  unfold parse.views.Input.refresh_context at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl
  · iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; rfl
    · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl

private theorem register_artifact_decl_env_eq {a b : parse.Input} {n d : U32}
    (h : parse.views.Input.register_artifact_declaration a n d = Result.ok b) : b.env = a.env := by
  unfold parse.views.Input.register_artifact_declaration at h
  obtain ⟨⟨flag, mv⟩, -, h⟩ := bind_eq_ok h
  by_cases hf : flag = true
  · simp only [hf, ↓reduceIte] at h
    exact refresh_context_env_eq (a := { a with views := mv }) h
  · simp only [hf, ↓reduceIte] at h
    cases Result.ok_injective h; rfl

private theorem read_block_loop0_loop1_compact (d : parse.artifact.decls.Directory)
    (r : parse.artifact.wire.Reader) (start : Usize) :
    ∀ decls inp i out,
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 d decls inp r start i = Result.ok out →
      match out with
      | .inl p => p.1.env.compact_name_intern = inp.env.compact_name_intern
      | .inr _ => True := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih decls inp i out h
  obtain ⟨⟨o, decls1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    rfl
  | some decl1 =>
    obtain ⟨⟨r1, inp1⟩, hins, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h; trivial
    | Ok _ =>
      iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨inp2, hreg, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have hrec := ih _ _ _ _ h
      cases out with
      | inl p =>
        dsimp only at hrec
        exact hrec.trans ((congrArg env.Environment.compact_name_intern (register_artifact_decl_env_eq hreg)).trans
          (Layered.Check.insert_decl_compact hins))
      | inr _ => trivial

private theorem mutual_definitions_loop0_loop0_compact (names : alloc.vec.Vec U32)
    (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ iter inp out,
      parse.Input.mutual_definitions_loop0_loop0 iter inp names scope = Result.ok out →
      match out with
      | .inl p => p.env.compact_name_intern = inp.env.compact_name_intern
      | .inr p => p.2.env.compact_name_intern = inp.env.compact_name_intern := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter inp out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    rfl
  | some p =>
    obtain ⟨⟨r, inp1⟩, hins, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact Layered.Check.insert_decl_compact hins
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have hrec := ih _ _ _ h
      cases out with
      | inl q => dsimp only at hrec; exact hrec.trans (Layered.Check.insert_decl_compact hins)
      | inr q => dsimp only at hrec; exact hrec.trans (Layered.Check.insert_decl_compact hins)

private theorem mutual_definitions_loop0_compact (decls : alloc.vec.Vec (env.Decl × U32))
    (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ inp iter out,
      parse.Input.mutual_definitions_loop0 inp decls names scope iter = Result.ok out →
      match out with
      | .inl p => p.1 = .Ok () → p.2.env.compact_name_intern = inp.env.compact_name_intern
      | .inr p => p.env.compact_name_intern = inp.env.compact_name_intern := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih inp iter out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsEq : match s with
      | .inl p => p.1 = .Ok () → p.2.env.compact_name_intern = inp.env.compact_name_intern
      | .inr (.inl t) => t.1.env = inp.env ∧ t.2.1 = decls ∧ t.2.2.1 = names ∧ t.2.2.2.1 = scope
      | .inr (.inr p) => p.env.compact_name_intern = inp.env.compact_name_intern := by
    cases o with
    | none =>
      obtain ⟨iter2, -, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have h1 := mutual_definitions_loop0_loop0_compact names scope _ _ _ hs1
      cases s1 with
      | inl q => cases Result.ok_injective hs; exact h1
      | inr q => cases Result.ok_injective hs; intro _; exact h1
    | some p =>
      obtain ⟨r, -, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hs1Eq : match s1 with
          | .inl q => q.1 = .Ok () → q.2.env.compact_name_intern = inp.env.compact_name_intern
          | .inr t => t.1.env = inp.env ∧ t.2.1 = decls ∧ t.2.2.1 = names ∧ t.2.2.2.1 = scope := by
        cases r with
        | Err _ =>
          cases Result.ok_injective hs1
          intro hbad; cases hbad
        | Ok _ =>
          obtain ⟨b, -, hs1⟩ := bind_eq_ok hs1
          by_cases hb : b = true
          · simp only [hb, ↓reduceIte] at hs1
            iterate 8 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            intro hbad; cases hbad
          · simp only [hb] at hs1
            obtain ⟨r1, -, hs1⟩ := bind_eq_ok hs1
            cases r1 with
            | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
            | Ok _ =>
              obtain ⟨r2, -, hs1⟩ := bind_eq_ok hs1
              cases r2 with
              | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
              | Ok _ =>
                obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                obtain ⟨⟨r3, self1⟩, hcu1, hs1⟩ := bind_eq_ok hs1
                have he1 : self1.env = inp.env := (check_uninterpreted_expr_install_core hcu1).2.1
                obtain ⟨r4, -, hs1⟩ := bind_eq_ok hs1
                cases r4 with
                | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
                | Ok _ =>
                  obtain ⟨⟨r5, self2⟩, hcu2, hs1⟩ := bind_eq_ok hs1
                  have he2 : self2.env = self1.env := (check_uninterpreted_expr_install_core hcu2).2.1
                  obtain ⟨r6, -, hs1⟩ := bind_eq_ok hs1
                  cases r6 with
                  | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
                  | Ok _ =>
                    iterate 2 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨⟨r7, t⟩, -, hs1⟩ := bind_eq_ok hs1
                    cases r7 with
                    | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
                    | Ok _ =>
                      cases Result.ok_injective hs1
                      exact ⟨he2.trans he1, rfl, rfl, rfl⟩
      cases s1 with
      | inl q => cases Result.ok_injective hs; exact hs1Eq
      | inr t => cases Result.ok_injective hs; exact hs1Eq
  cases s with
  | inl res => cases Result.ok_injective h; exact hsEq
  | inr body =>
    cases body with
    | inl t =>
      obtain ⟨t1, t2, t3, t4, t5⟩ := t
      obtain ⟨he, ht2, ht3, ht4⟩ := hsEq
      dsimp only at ht2 ht3 ht4 h
      rw [ht2, ht3, ht4] at h
      have hrec := ih _ _ _ h
      cases out with
      | inl p => dsimp only at hrec ⊢; intro hok; exact (hrec hok).trans (congrArg env.Environment.compact_name_intern he)
      | inr p => dsimp only at hrec ⊢; exact hrec.trans (congrArg env.Environment.compact_name_intern he)
    | inr p => cases Result.ok_injective h; exact hsEq

private theorem mutual_definitions_compact {a b : parse.Input} {defs : alloc.vec.Vec (env.Decl × U32)}
    (h : parse.Input.mutual_definitions a defs = Result.ok (.Ok (), b)) :
    b.env.compact_name_intern = a.env.compact_name_intern := by
  unfold parse.Input.mutual_definitions at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    have hloop := mutual_definitions_loop0_compact defs _ _ _ _ _ hs3
    cases s3 with
    | inl p =>
      cases Result.ok_injective h
      exact hloop rfl
    | inr self1 =>
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact hloop

private theorem replace_view_decl_compact {e1 e2 : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.replace_view_declaration e1 d = Result.ok e2) :
    e2.compact_name_intern = e1.compact_name_intern := by
  unfold env.Environment.replace_view_declaration at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem select_partial_axioms_loop0_compact (current : U32) (s : Str) :
    ∀ iter mv env1 out,
      parse.views.ModuleViews.select_partial_axioms_loop0 iter mv env1 current s = Result.ok out →
      out.2.2.compact_name_intern = env1.compact_name_intern := by
  partial_induct parse.views.ModuleViews.select_partial_axioms_loop0
  intro loop ih iter mv env1 out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some p =>
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl
    | Ok val =>
      by_cases hcur : val = current
      · simp only [hcur, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; rfl
      · simp only [hcur, ↓reduceIte] at h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte] at h
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨r1, -, h⟩ := bind_eq_ok h
          cases r1 with
          | Err _ =>
            obtain ⟨_, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h; rfl
          | Ok val1 =>
            iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
            obtain ⟨r2, -, h⟩ := bind_eq_ok h
            cases r2 with
            | Err _ =>
              obtain ⟨_, -, h⟩ := bind_eq_ok h
              cases Result.ok_injective h; rfl
            | Ok val2 =>
              obtain ⟨d, -, h⟩ := bind_eq_ok h
              by_cases hp : d.partial = true
              · simp only [hp, ↓reduceIte] at h
                iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
                obtain ⟨env2, hrep, h⟩ := bind_eq_ok h
                exact (ih _ _ _ _ h).trans (replace_view_decl_compact hrep)
              · simp only [hp] at h
                obtain ⟨_, -, h⟩ := bind_eq_ok h
                cases Result.ok_injective h; rfl
        · simp only [hb] at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; rfl

theorem enter_module_view_compact {a b : parse.Input} {module : U32} {text : Str}
    {imports : Slice U32} {axioms : Slice (U32 × U32)}
    (h : parse.views.Input.enter_module_view a module text imports axioms = Result.ok (.Ok (), b)) :
    b.env.compact_name_intern = a.env.compact_name_intern := by
  unfold parse.views.Input.enter_module_view at h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases Result.ok_injective h
    split at hs
    · cases Result.ok_injective hs
    · obtain ⟨b3, -, hs⟩ := bind_eq_ok hs
      split at hs
      · cases Result.ok_injective hs
      · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
        cases Sum.inr.inj (Result.ok_injective hs)
  | inl _ =>
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
    obtain ⟨⟨r, mv⟩, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨⟨r1, mv1, e⟩, hsel, h⟩ := bind_eq_ok h
      have hsc : e.compact_name_intern = a.env.compact_name_intern := by
        unfold parse.views.ModuleViews.select_partial_axioms at hsel
        iterate 2 obtain ⟨_, -, hsel⟩ := bind_eq_ok hsel
        exact select_partial_axioms_loop0_compact _ _ _ _ _ _ hsel
      obtain ⟨⟨selected, c⟩, -, h⟩ := bind_eq_ok h
      cases selected with
      | Err _ =>
        iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok _ =>
        iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨self1, hclear, h⟩ := bind_eq_ok h
          obtain ⟨self2, hdep, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          unfold parse.Input.clear_dependencies at hdep
          iterate 2 obtain ⟨_, -, hdep⟩ := bind_eq_ok hdep
          cases Result.ok_injective hdep
          unfold parse.transaction.Input.clear_checking_stores_for_mask at hclear
          have hrc := refresh_context_env_eq hclear
          simpa [hrc] using hsc
        · obtain ⟨self1, href, h⟩ := bind_eq_ok h
          obtain ⟨self2, hdep, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          unfold parse.Input.clear_dependencies at hdep
          iterate 2 obtain ⟨_, -, hdep⟩ := bind_eq_ok hdep
          cases Result.ok_injective hdep
          have hrc := refresh_context_env_eq href
          simpa [hrc] using hsc

theorem begin_env_compact {e1 e2 : env.Environment} {n : Usize}
    (h : env.Environment.begin_transaction e1 = Result.ok (.Ok n, e2)) :
    e2.compact_name_intern = e1.compact_name_intern := by
  unfold env.Environment.begin_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  iterate 10 obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  rfl

theorem checkpoint_compact {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    (call : parse.transaction.Input.checkpoint before = Result.ok (.Ok cp, after))
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (store : StoreOK before.t.u.levels before.t.scope)
    (levels : Leap.Refinement.Levels.LevelArenaWF before.t.u.levels)
    (memo : InstOK before.t) (names : NameKeysOK before.env) :
    after.env.compact_name_intern = before.env.compact_name_intern := by
  obtain ⟨_, flush, _, began, _⟩ := Layered.Check.input_checkpoint_frame call
  have frame := flush_success_frame arc mapErr mapErrOk store levels memo names.tables.flush flush
  exact (begin_env_compact began).trans frame.compact

private theorem BlockPublication.compact_eq {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize}
    (publication : BlockPublication input output group declarations reader tail start) :
    ∃ checked : parse.Input,
      output.env.compact_name_intern = checked.env.compact_name_intern ∧
      (checked = input ∨ ∃ row display, quotient.check_replayed input row display = Result.ok (.Ok (), checked)) := by
  cases publication with
  | rechecked _ _ _ check post _ _ _ _ =>
    exact ⟨input, by rw [post]; exact mutual_definitions_compact check, .inl rfl⟩
  | @inserted _ checked _ _ _ _ _ checking _ _ _ publish =>
    refine ⟨checked, read_block_loop0_loop1_compact _ _ _ _ _ _ _ publish, ?_⟩
    rcases checking with rfl | ⟨row, display, _, check⟩
    · exact .inl rfl
    · exact .inr ⟨row, display, check⟩

/-- Publication retains the decoder's name interning, including the
optional quotient constructor spelling. -/
theorem PayloadBlocksRead.preserves_name_keys {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (table : EnvRows input.env prior) (keys : NameKeysOK input.env)
    (hcomp : input.env.compact_name_intern = none)
    (distinct : (declarations.flatten.map env.Decl.name).Nodup) :
    NameKeysOK output.env ∧ output.env.compact_name_intern = none := by
  induction trace generalizing prior with
  | nil => exact ⟨keys, hcomp⟩
  | @cons _ _ input _ _ _ _ decoded _ complete next _ rest _ _ _ _ _ _ _ decodedAt publication _ _ ih =>
    have parts : (decoded.map env.Decl.name ++ rest.flatten.map env.Decl.name).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    have nextRows := (published.rows_frame table (by simpa only [decodedAt] using headKeys)).1
    obtain ⟨checked, fields, hbranch⟩ := published.name_fields table
    obtain ⟨checked', hcompEq, hbranch'⟩ := published.compact_eq
    have hcNext : next.env.compact_name_intern = none := by
      rcases hbranch' with rfl | ⟨row, display, replayed⟩
      · exact hcompEq.trans hcomp
      · exact hcompEq.trans (quotient_replay_name_keys keys hcomp replayed).2
    rcases hbranch with rfl | ⟨row, display, replayed⟩
    · exact ih nextRows (name_keys_frame keys fields) hcNext restKeys
    · exact ih nextRows (name_keys_frame (quotient_replay_name_keys keys hcomp replayed).1 fields) hcNext restKeys

/-- The actual opening checkpoints, structural decoder, and block publication
preserve the name-key invariant throughout a successful acquisition. -/
theorem ReaderBinds.replayed_name_keys {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior) :
    NameKeysOK call.replayed.env ∧ call.replayed.env.compact_name_intern = none := by
  obtain ⟨entry⟩ := open_module_binds call.openModule
  obtain ⟨store, levels, memo, names, _, _⟩ :=
    checkpoint_physical entry.publication arc mapErr mapErrOk ready.store ready.levels ready.inst ready.names
  have pubComp : entry.promoted.env.compact_name_intern = none :=
    (checkpoint_compact entry.publication arc mapErr mapErrOk ready.store ready.levels ready.inst ready.names).trans ready.compact
  obtain ⟨_, _, _, markedNames, _, _⟩ := checkpoint_physical entry.moduleMark arc mapErr mapErrOk store levels memo names
  have markedComp : entry.marked.env.compact_name_intern = none :=
    (checkpoint_compact entry.moduleMark arc mapErr mapErrOk store levels memo names).trans pubComp
  obtain ⟨pubRows, pubMask, _, _, _⟩ := checkpoint_rows arc mapErrOk table entry.publication
  obtain ⟨markedRows, markedMask, _, _, _⟩ := checkpoint_rows arc mapErrOk pubRows entry.moduleMark
  have empty : entry.marked.views.partial_definitions.val = [] := by rw [markedMask, pubMask, unmasked]
  obtain ⟨_, openedRows, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fields, _⟩ :=
    enter_module_mask_frame arc markedRows empty entry.enter
  have openedComp : call.opened.env.compact_name_intern = none :=
    (enter_module_view_compact entry.enter).trans markedComp
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨_, trace, order, _, _⟩ := call.replayed_rows openedRows
  have openedNames := name_keys_frame markedNames fields
  obtain ⟨preparedNames, preparedComp⟩ := prepared.1.2.2.2.2.name_keys openedNames openedComp
  exact trace.preserves_name_keys (openedRows.kept prepared.1.1) preparedNames preparedComp (order.symm ▸ distinct)

end Layered.Check.ModuleCodec
