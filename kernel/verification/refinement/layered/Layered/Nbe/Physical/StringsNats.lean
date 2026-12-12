import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesC1

/-!
# Batch C1 (`StringsNats`): String Expansion and `as_nat` / `nat_from_whnf`

Proves the `Proof.Core` step theorems for the string and numeral components:
- `string_list_loop_step`
- `string_list_step`
- `string_constructor_step`
- `as_nat_step`
- `nat_from_whnf_loop_step`
- `nat_from_whnf_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Small Pure Helpers -/

private theorem closed_of_named {W : World} {n : U32} {us : List Lvl} {c : CVal}
    (h : W.Named n us c) : Closed c := by
  obtain ⟨cls, _, rfl⟩ := h
  intro k
  exact .neutral .const (by simp)

private theorem usableBy_indep_eq {o : LocalOrigin} (h : UsableBy .independent o) :
    o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have h0 := h (Δ := ⟨0, [], 0, false, false, fun _ => none, c + 1⟩) trivial
    change c + 1 = c at h0
    omega

private theorem scopedBy_closed {a b : CVal} (ha : Closed a) (hb : ScopedBy a.Below b) :
    Closed b := fun k => hb k (ha k)

private theorem scopedBy_closed2 {a b c : CVal} (ha : Closed a) (hb : Closed b)
    (hc : ScopedBy (fun k => a.Below k ∧ b.Below k) c) : Closed c :=
  fun k => hc k ⟨ha k, hb k⟩

private theorem array_empty_to_slice_val :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  simp [Array.to_slice, Std.Array.empty]

private theorem array_one_zero_to_slice_val :
    (Array.to_slice (Array.make 1#usize [0#u32])).val = [0#u32] := by
  simp [Array.to_slice, Array.make]

private theorem evidence_of_usable {W L o₁ o₂ f}
    (hu : UsableBy o₁ o₂) (h : Evidence W L o₂ f) : Evidence W L o₁ f :=
  fun Δ hcur hal => h Δ hcur (hu Δ hal)

private theorem cast_fromChar_u32_val (c : Char) :
    (UScalar.cast_fromChar .U32 c).val = c.toNat := by
  unfold UScalar.cast_fromChar
  change (BitVec.ofNat 32 c.toNat).toNat = c.toNat
  rw [BitVec.toNat_ofNat]
  have hlt : c.toNat < 2 ^ 32 := by have := c.val.toBitVec.isLt; exact this
  exact Nat.mod_eq_of_lt hlt

private theorem named_empty_cls_eq {W G Δ} {en en' : nbe.Engine} {n : U32} {s : Slice U32}
    {v : nbe.V} {c : nbe.Class}
    (hinv : Inv W G Δ en) (hs : s.val = [])
    (h : nbe.Engine.named en n s = ok (v, en'))
    (hr : ReadsVal (EngineRd en') v (.neutral (.const n [] c) [])) :
    c = W.cls n := by
  unfold nbe.Engine.named at h
  obtain ⟨⟨l, e1⟩, hl, hc⟩ := bind_eq_ok h
  have hle : l = 0#u32 ∧ e1 = en := by
    unfold nbe.Engine.list at hl
    have hlen : Slice.len s = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hs])
    rw [hlen] at hl
    simp only [↓reduceIte] at hl
    exact Prod.mk.inj (Result.ok_injective hl.symm)
  obtain ⟨rfl, rfl⟩ := hle
  dsimp only [uncurry] at hc
  obtain ⟨⟨c0, hslot, hcCls⟩, _, _, _, _, _, _, _⟩ :=
    constant_spec hinv.clearable hinv.cache.heads hinv.world.declMetaClass
      (by simp [U32.max, U32.numBits]) hc
  have hvw0 : nbe.Engine.view e1 = ok (nbe.View.mk e1.t e1.s e1.packed e1.extra
      e1.decl_meta e1.env e1.known) := rfl
  let vwE : nbe.View := nbe.View.mk e1.t e1.s e1.packed e1.extra (Slice.from [] (by simp)) e1.env e1.known
  have hvwE : vwE.decl_meta.val = [] := by simp [vwE, Slice.from_val]
  have hcls0 : nbe.View.class (nbe.View.mk e1.t e1.s e1.packed e1.extra e1.decl_meta e1.env e1.known) n =
      ok c0 := by
    rw [hinv.world.declMetaClass _ vwE n rfl rfl rfl hvwE]
    exact hcCls vwE rfl hvwE
  have hc0W : c0 = W.cls n := hinv.world.cls _ n c0 hvw0 hcls0
  cases hr with
  | neutral hsv hhd _ =>
    rw [hslot] at hsv
    cases hsv
    cases hhd
    exact hc0W

/-! ### Forward `Chars` iteration -/

/-- UTF-8 bytes (as Aeneas `U8` values) of a character list. -/
private def charsBytes (cs : List Char) : List U8 :=
  (String.ofList cs).toByteArray.toList.map
    (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))

private theorem map_uint8_ofNat_u8_ofNatCore (bs : List UInt8) :
    (bs.map (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))).map
      (fun b => UInt8.ofNat b.val) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, ih]
    congr 1
    apply UInt8.eq_of_toBitVec_eq
    simp [UInt8.ofNat]

private theorem byteArray_toList_loop_eq (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte]
    have ih := byteArray_toList_loop_eq b (i + 1) (b.get! i :: acc)
    rw [ih]
    have hlt : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      change b.data[i]! = b.data.toList[i]
      rw [getElem!_pos b.data i hi, Array.getElem_toList]
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt)]
  · simp only [hi, ↓reduceIte]
    have hge : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hi
    simp only [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by b.size - i

private theorem byteArray_toList_eq_data_toList (b : ByteArray) :
    b.toList = b.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq b 0 []

private theorem byteArray_toList_append (a b : ByteArray) :
    (a ++ b).toList = a.toList ++ b.toList := by
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList,
    byteArray_toList_eq_data_toList]
  rw [ByteArray.data_append, Array.toList_append]

private theorem charsBytes_append (xs ys : List Char) :
    charsBytes (xs ++ ys) = charsBytes xs ++ charsBytes ys := by
  simp only [charsBytes, ← List.map_append]
  congr 1
  have hstr : String.ofList (xs ++ ys) = String.ofList xs ++ String.ofList ys := by
    simp [String.ofList_append]
  rw [hstr, String.toByteArray_append, byteArray_toList_append]

private theorem charsBytes_singleton_length (c : Char) :
    (charsBytes [c]).length = c.utf8Size := by
  simp only [charsBytes, List.length_map, ByteArray.length_toList, String.size_toByteArray]
  have hsing : String.ofList [c] = "".push c := rfl
  rw [hsing, String.utf8ByteSize_push, String.utf8ByteSize_empty, Nat.zero_add]

private theorem charsBytes_nil : charsBytes [] = [] := by
  have h := charsBytes_append [] []
  simp only [List.append_nil] at h
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem fromUTF8_charsBytes (cs : List Char) :
    String.fromUTF8? ⟨((charsBytes cs).map (fun b => UInt8.ofNat b.val)).toArray⟩ =
      some (String.ofList cs) := by
  have hba : ByteArray.mk ((List.map (fun b => UInt8.ofNat b.val) (charsBytes cs)).toArray) =
      (String.ofList cs).toByteArray := by
    unfold charsBytes
    rw [map_uint8_ofNat_u8_ofNatCore, byteArray_toList_eq_data_toList, Array.toArray_toList]
  rw [hba, String.fromUTF8?, dite_eq_left_of_eq_true (eq_true (String.ofList cs).isValidUTF8)]
  rfl

private theorem chars_next_cons {sl : Slice U8} {i : Nat} {x : Char} {rest : List Char}
    (h : sl.val.drop i = charsBytes (x :: rest)) :
    core.str.iter.IteratorChars.next ⟨⟨sl, i⟩⟩ = ok (some x, ⟨⟨sl, i + x.utf8Size⟩⟩) ∧
      sl.val.drop (i + x.utf8Size) = charsBytes rest := by
  have hsplit : charsBytes (x :: rest) = charsBytes [x] ++ charsBytes rest := by
    rw [← charsBytes_append]; rfl
  have hlen := charsBytes_singleton_length x
  have hpos := Char.utf8Size_pos x
  have hlt : i < sl.val.length := by
    have h0 : 0 < (sl.val.drop i).length := by
      rw [h, hsplit, List.length_append, hlen]; omega
    simp only [List.length_drop] at h0; omega
  refine ⟨?_, ?_⟩
  · unfold core.str.iter.IteratorChars.next
    simp only [hlt, ↓reduceIte, h, fromUTF8_charsBytes, String.toList_ofList, List.head?_cons]
  · have hdd : sl.val.drop (i + x.utf8Size) = (sl.val.drop i).drop x.utf8Size := by
      simp [List.drop_drop, Nat.add_comm]
    rw [hdd, h, hsplit, List.drop_left' hlen]

private theorem chars_next_nil {sl : Slice U8} {i : Nat} (h : sl.val.drop i = []) :
    core.str.iter.IteratorChars.next ⟨⟨sl, i⟩⟩ = ok (none, ⟨⟨sl, i⟩⟩) := by
  have hge : ¬ i < sl.val.length := by
    have := List.drop_eq_nil_iff.mp h; omega
  unfold core.str.iter.IteratorChars.next
  simp only [hge, ↓reduceIte]

private theorem iterToList_chars :
    ∀ (cs : List Char) (sl : Slice U8) (i : Nat) (acc r : List Char),
      sl.val.drop i = charsBytes cs →
      alloc.vec.FromIteratorVec.iterToList core.iter.traits.iterator.IteratorChars ⟨⟨sl, i⟩⟩ acc = ok r →
      r = acc.reverse ++ cs
  | [], sl, i, acc, r, hd, h => by
    rw [charsBytes_nil] at hd
    unfold alloc.vec.FromIteratorVec.iterToList at h
    simp only [core.iter.traits.iterator.IteratorChars, chars_next_nil hd, bind_ok] at h
    simpa using (Result.ok_injective h).symm
  | x :: rest, sl, i, acc, r, hd, h => by
    obtain ⟨hn, hd'⟩ := chars_next_cons hd
    unfold alloc.vec.FromIteratorVec.iterToList at h
    simp only [core.iter.traits.iterator.IteratorChars, hn, bind_ok] at h
    have := iterToList_chars rest sl _ (x :: acc) r hd' h
    simpa using this

/-- Collecting the characters of a string's UTF-8 encoding yields its characters. -/
private theorem chars_collect_toList {text : String} {s : Str} {c : core.str.iter.Chars}
    {v : alloc.vec.Vec Char}
    (hs : StdModel.strOfString text = ok s) (hc : core.str.Str.chars s = ok c)
    (hv : core.iter.traits.iterator.Iterator.collect.default core.iter.traits.iterator.IteratorChars
      (core.iter.traits.collect.FromIteratorVec Char) c = ok v) :
    v.val = text.toList := by
  unfold StdModel.strOfString at hs
  dsimp only at hs
  split at hs
  · cases Result.ok_injective hs
    unfold core.str.Str.chars at hc
    cases Result.ok_injective hc
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hv
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hv
    obtain ⟨l, hl, hv⟩ := bind_eq_ok hv
    have hlEq := iterToList_chars text.toList _ 0 [] l
      (by simp [Slice.from_val, charsBytes, String.ofList_toList]) hl
    simp only [List.reverse_nil, List.nil_append] at hlEq
    split at hv
    · cases Result.ok_injective hv
      simp [alloc.vec.Vec.from_val, hlEq]
    · simp at hv
  · simp at hs

/-- A string literal handle reads the UTF-8 encoding of the world's string node. -/
private theorem str_literal_world_sn {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {sa : alloc.sync.Arc String} {s1 : Str}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hsa : W.node e = some (.Str sa)) (h : nbe.View.str_literal vw e = ok s1) :
    StdModel.strOfString sa = ok s1 := by
  have h0 := h
  unfold nbe.View.str_literal at h0
  obtain ⟨st, -, h0⟩ := bind_eq_ok h0
  obtain ⟨pn, hpn, -⟩ := bind_eq_ok h0
  obtain ⟨n, hWn, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ := hinv.world.packed vw e pn hvw hpn
  rw [hsa] at hWn
  cases hWn
  cases hk : pn.kind with
  | Str =>
    obtain ⟨s, hs, hlit⟩ := hStr hk
    cases hs
    exact hlit s1 h
  | Bound => cases hB hk
  | Free => cases hF hk
  | «Sort» => cases hS hk
  | Const => obtain ⟨us, hus, -⟩ := hC hk; cases hus
  | App => cases hA hk
  | Lam => cases hL hk
  | Pi => cases hP hk
  | Let => obtain ⟨v, b, hv, -⟩ := hLet hk; cases hv
  | Proj => obtain ⟨tn, idx, hv, -⟩ := hPr hk; cases hv
  | Nat => obtain ⟨bv, hv, -⟩ := hN hk; cases hv

/-! ### 2. `string_list_loop` and `string_list` -/

theorem string_list_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringListLoopSpec W (Proof.Core.string_list_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.string_list_loop.eq_body]
  intro G Δ en chars of_nat list cons i cnC lVal c1Val ch co cn chC coC out hinv hile
    hOfR hOfCl hOfO hListR hListCl hListO hCo2R hCo2Cl hCo2O hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
    hCo2Ev hListEv hcall
  core_opaque dsimp only [Proof.Core.string_list_loop.body] at hcall
  by_cases hi : i > 0#usize
  · rw [if_pos hi] at hcall
    have hpos : 0 < i.val := hi
    obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
    have hi1Val : i1.val = i.val - 1 := by
      rw [← Result.ok_injective hi1]
      exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
    obtain ⟨c7, hc7, hcall⟩ := bind_eq_ok hcall
    have hlt1 : i.val - 1 < chars.val.length := by omega
    have hc7Eq : chars.val[i.val - 1]'hlt1 = c7 := by
      have hg := vec_index_usize_eq hc7
      rw [hi1Val, List.getElem?_eq_getElem hlt1] at hg
      exact Option.some.inj hg
    have hdrop : chars.val.drop i1.val = c7 :: chars.val.drop i.val := by
      rw [hi1Val, List.drop_eq_getElem_cons hlt1, hc7Eq, Nat.sub_add_cancel hpos]
    simp only [lift, bind_ok] at hcall
    obtain ⟨bu, hbu, hcall⟩ := bind_eq_ok hcall
    have hbuVal : bu.val = c7.toNat := by
      simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from_spec, Result.ok.injEq] at hbu
      rw [← hbu, cast_fromChar_u32_val]
    obtain ⟨⟨code, self1⟩, hnat, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hCodeR, hCodeO⟩ := Inv.of_nat hinv hnat
    rw [hbuVal] at hCodeR
    have hOfR1 : ReadsVal (EngineRd self1) of_nat cnC := hOfR.mono hp1.ext
    have hOfO1 : G1.handles.val of_nat = .independent := (hp1.ghost.valOrigin hOfR).trans hOfO
    have hCnCl : Closed cnC := closed_of_named hNmCn
    obtain ⟨⟨r1, self2⟩, happ1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, happ1Post⟩ := hc.apply hp1.inv hOfR1 hCodeR (hCnCl _) .nat
      (by rw [hOfO1]; trivial) (by rw [hCodeO]; trivial) happ1
    cases r1 with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by
        cases heq; exact ⟨G2, hp1.trans hp2, (show FailureIn W G2 Δ self2 err by receipt)⟩,
        fun _ _ heq => nomatch heq⟩
    | Ok val =>
      obtain ⟨Ch, hChR, hChSc, hChU, hChEv⟩ := happ1Post
      rw [hOfO1, hCodeO, LocalOrigin.join_independent_left] at hChU hChEv
      have hChO : G2.handles.val val = .independent := usableBy_indep_eq hChU
      have hChCl : Closed Ch := scopedBy_closed2 hCnCl (fun _ => .nat) hChSc
      have hp02 := hp1.trans hp2
      have hCo2R2 : ReadsVal (EngineRd self2) cons c1Val := hCo2R.mono hp02.ext
      have hCo2O2 : G2.handles.val cons = .independent := (hp02.ghost.valOrigin hCo2R).trans hCo2O
      obtain ⟨⟨r2, self3⟩, happ2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G3, hp3, happ2Post⟩ := hc.apply hp2.inv hCo2R2 hChR (hCo2Cl _) (hChCl _)
        (by rw [hCo2O2]; trivial) (by rw [hChO]; trivial) happ2
      have hp03 := hp02.trans hp3
      cases r2 with
      | Err err =>
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by
          cases heq; exact ⟨G3, hp03, (show FailureIn W G3 Δ self3 err by receipt)⟩,
          fun _ _ heq => nomatch heq⟩
      | Ok val1 =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := happ2Post
        rw [hCo2O2, hChO, LocalOrigin.join_independent_left] at hPU hPEv
        have hPO : G3.handles.val val1 = .independent := usableBy_indep_eq hPU
        have hPCl : Closed P := scopedBy_closed2 hCo2Cl hChCl hPSc
        have hListR3 : ReadsVal (EngineRd self3) list lVal := hListR.mono hp03.ext
        have hListO3 : G3.handles.val list = .independent := (hp03.ghost.valOrigin hListR).trans hListO
        obtain ⟨⟨r3, self4⟩, happ3, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G4, hp4, happ3Post⟩ := hc.apply hp3.inv hPR hListR3 (hPCl _) (hListCl _)
          (by rw [hPO]; trivial) (by rw [hListO3]; trivial) happ3
        have hp04 := hp03.trans hp4
        cases r3 with
        | Err err =>
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by
            cases heq; exact ⟨G4, hp04, (show FailureIn W G4 Δ self4 err by receipt)⟩,
            fun _ _ heq => nomatch heq⟩
        | Ok val2 =>
          obtain ⟨rVal', hR'R, hR'Sc, hR'U, hR'Ev⟩ := happ3Post
          rw [hPO, hListO3, LocalOrigin.join_independent_left] at hR'U hR'Ev
          have hR'O : G4.handles.val val2 = .independent := usableBy_indep_eq hR'U
          have hR'Cl : Closed rVal' := scopedBy_closed2 hPCl hListCl hR'Sc
          have hStrEv4 : Evidence W G4.locals .independent
              (.strList false (chars.val.drop i1.val) rVal') := by
            rw [hdrop]
            intro Δ' hcur _
            have hL4 := Evidence.mono_locals hp04.ghost.locals hListEv Δ' hcur trivial
            have hCo24 := Evidence.mono_locals hp04.ghost.locals hCo2Ev Δ' hcur trivial
            have hCh4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hChEv Δ' hcur trivial
            have hP4 := Evidence.mono_locals hp4.ghost.locals hPEv Δ' hcur trivial
            have hR4 := hR'Ev Δ' hcur trivial
            exact .strCons (T := .sort Lvl.zero) hL4 hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
              hCo24 hCh4 hP4 hR4 (fun h => by cases h)
          have hrec := hc.string_list_loop hp4.inv (by omega)
            (hOfR.mono hp04.ext) hOfCl ((hp04.ghost.valOrigin hOfR).trans hOfO)
            hR'R hR'Cl hR'O
            (hCo2R.mono hp04.ext) hCo2Cl ((hp04.ghost.valOrigin hCo2R).trans hCo2O)
            hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
            (Evidence.mono_locals hp04.ghost.locals hCo2Ev) hStrEv4 hcall
          refine ⟨fun r en' heq => ?_, fun vOut en' heq => ?_⟩
          · obtain ⟨G', hp', hr⟩ := hrec.1 r en' heq
            exact ⟨G', hp04.trans hp', hr⟩
          · obtain ⟨G', a, hp', h1, h2, h3, h4⟩ := hrec.2 vOut en' heq
            exact ⟨G', a, hp04.trans hp', h1, h2, h3, h4⟩
  · rw [if_neg hi] at hcall
    have hzero : i.val = 0 := by have : ¬ (0 < i.val) := hi; omega
    cases Result.ok_injective hcall
    refine ⟨fun _ _ heq => (nomatch heq), fun vOut en' heq => ?_⟩
    cases heq
    exact ⟨G, lVal, EnginePost.refl hinv, hListR, hListCl, hListO, by simpa [hzero] using hListEv⟩

theorem string_list_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringListSpec W (Proof.Core.string_list (Proof.Core.body fs)) := by
  rw [Proof.Core.string_list.eq_body]
  intro G Δ en en' s e r hinv hReadS hcall
  core_opaque dsimp only [Proof.Core.string_list.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  simp only [hvw, bind_ok] at hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have hStrEq : v1 = .Str e := by
    cases hReadS with
    | str hsv0 => rw [hsv] at hsv0; exact Option.some.inj hsv0
  subst hStrEq
  obtain ⟨text, hWNode⟩ := hinv.extra.valsStr s e hsv
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨chIt, hchIt, hcall⟩ := bind_eq_ok hcall
  obtain ⟨chars, hchars, hcall⟩ := bind_eq_ok hcall
  have hcharsVal : chars.val = text.toList :=
    chars_collect_toList (str_literal_world_sn hinv hvw hWNode hs1) hchIt hchars
  obtain ⟨⟨rParts, self1⟩, hparts, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hpS, hself1Ok, hpartsPost⟩ := Inv.of_string_parts hinv hparts
  cases rParts with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hpS, (by receipt)⟩
  | Ok parts =>
    have hself1Eq := hself1Ok parts rfl
    subst self1
    rcases parts with ⟨char_, nil, cons, of_nat, of_list⟩
    obtain ⟨hKnCh, hKnNi, hKnCo, hKnCn, hKnOl⟩ := hpartsPost
    simp only [lift, bind_ok] at hcall
    obtain ⟨⟨char_ty, self2⟩, hnm1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, cCh, hp2, hFitsCh, hChR, hChO⟩ :=
      Inv.of_named_empty hinv array_empty_to_slice_val hnm1
    obtain ⟨⟨nil1, self3⟩, hnm2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G3, cNi, hp3, hFitsNi, hNiR, hNiO⟩ :=
      Inv.of_named_one_zero hp2.inv array_one_zero_to_slice_val hnm2
    obtain ⟨⟨cons1, self4⟩, hnm3, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G4, cCo, hp4, hFitsCo, hCoR, hCoO⟩ :=
      Inv.of_named_one_zero hp3.inv array_one_zero_to_slice_val hnm3
    obtain ⟨⟨of_nat1, self5⟩, hnm4, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G5, cCn, hp5, hFitsCn, hCnR, hCnO⟩ :=
      Inv.of_named_empty hp4.inv array_empty_to_slice_val hnm4
    have hp05 := hp2.trans (hp3.trans (hp4.trans hp5))
    have hNmCh : W.Named char_ [] (.neutral (.const char_ [] cCh) []) := ⟨cCh, hFitsCh, rfl⟩
    have hNmNi : W.Named nil [Lvl.zero] (.neutral (.const nil [Lvl.zero] cNi) []) := ⟨cNi, hFitsNi, rfl⟩
    have hNmCo : W.Named cons [Lvl.zero] (.neutral (.const cons [Lvl.zero] cCo) []) := ⟨cCo, hFitsCo, rfl⟩
    have hNmCn : W.Named of_nat [] (.neutral (.const of_nat [] cCn) []) := ⟨cCn, hFitsCn, rfl⟩
    have hChCl : Closed (.neutral (.const char_ [] cCh) []) := closed_of_named hNmCh
    have hNiCl : Closed (.neutral (.const nil [Lvl.zero] cNi) []) := closed_of_named hNmNi
    have hCoCl : Closed (.neutral (.const cons [Lvl.zero] cCo) []) := closed_of_named hNmCo
    have hChR5 := hChR.mono (hp3.trans (hp4.trans hp5)).ext
    have hChO5 := ((hp3.trans (hp4.trans hp5)).ghost.valOrigin hChR).trans hChO
    have hNiR5 := hNiR.mono (hp4.trans hp5).ext
    have hNiO5 := ((hp4.trans hp5).ghost.valOrigin hNiR).trans hNiO
    obtain ⟨⟨r1, self6⟩, happ1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G6, hp6, happ1Post⟩ := hc.apply hp5.inv hNiR5 hChR5 (hNiCl _) (hChCl _)
      (by rw [hNiO5]; trivial) (by rw [hChO5]; trivial) happ1
    have hp06 := hp05.trans hp6
    cases r1 with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G6, hp06, (by receipt)⟩
    | Ok val1 =>
      obtain ⟨l0, hl0R, hl0Sc, hl0U, hl0Ev⟩ := happ1Post
      rw [hNiO5, hChO5, LocalOrigin.join_independent_left] at hl0U hl0Ev
      have hl0O : G6.handles.val val1 = .independent := usableBy_indep_eq hl0U
      have hl0Cl : Closed l0 := scopedBy_closed2 hNiCl hChCl hl0Sc
      have hStr0 : Evidence W G6.locals .independent (.strList false [] l0) := by
        intro Δ' hcur _
        exact .strNil (T := .sort Lvl.zero) hKnCh hKnNi hKnCo.1 hKnCn.1 hKnOl hNmCh hNmNi
          (hl0Ev Δ' hcur trivial) (fun h => by cases h)
      have hp46 := hp5.trans hp6
      have hCoR7 := hCoR.mono hp46.ext
      have hCoO7 := (hp46.ghost.valOrigin hCoR).trans hCoO
      have hChR7 := hChR.mono (hp3.trans (hp4.trans hp46)).ext
      have hChO7 := ((hp3.trans (hp4.trans hp46)).ghost.valOrigin hChR).trans hChO
      obtain ⟨⟨r2, self8⟩, happ2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G8, hp8, happ2Post⟩ := hc.apply hp6.inv hCoR7 hChR7 (hCoCl _) (hChCl _)
        (by rw [hCoO7]; trivial) (by rw [hChO7]; trivial) happ2
      have hp08 := hp06.trans hp8
      cases r2 with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G8, hp08, (by receipt)⟩
      | Ok val2 =>
        obtain ⟨c1Val, hc1R, hc1Sc, hc1U, hc1Ev⟩ := happ2Post
        rw [hCoO7, hChO7, LocalOrigin.join_independent_left] at hc1U hc1Ev
        have hc1O : G8.handles.val val2 = .independent := usableBy_indep_eq hc1U
        have hc1Cl : Closed c1Val := scopedBy_closed2 hCoCl hChCl hc1Sc
        obtain ⟨s6, hs6, hcall⟩ := bind_eq_ok hcall
        have hp58 := hp6.trans hp8
        have hStr08 := Evidence.mono_locals hp8.ghost.locals hStr0
        have hloop := hc.string_list_loop hp8.inv (Nat.le_refl _)
          (hCnR.mono hp58.ext) (closed_of_named hNmCn) ((hp58.ghost.valOrigin hCnR).trans hCnO)
          (hl0R.mono hp8.ext) hl0Cl ((hp8.ghost.valOrigin hl0R).trans hl0O)
          hc1R hc1Cl hc1O
          hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn hc1Ev
          (by
            have hlen : (alloc.vec.Vec.len chars).val = chars.val.length := by
              simp [alloc.vec.Vec.len]
            rw [hlen, List.drop_length]; exact hStr08) hs6
        cases s6 with
        | inl p =>
          rcases p with ⟨r6, e6⟩
          obtain ⟨G9, hp9, hr9⟩ := hloop.1 r6 e6 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          refine ⟨G9, hp08.trans hp9, ?_⟩
          cases r6 with
          | Err f => exact hr9
          | Ok vOut =>
            obtain ⟨a, h1, h2, h3, h4⟩ := hr9
            exact ⟨text, a, hWNode, h1, h2, h3, hcharsVal ▸ h4⟩
        | inr p =>
          rcases p with ⟨v3, e6⟩
          obtain ⟨G9, a, hp9, h1, h2, h3, h4⟩ := hloop.2 v3 e6 rfl
          simp only [Aeneas.Std.uncurry_apply_pair] at hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G9, hp08.trans hp9, text, a, hWNode, h1, h2, h3, hcharsVal ▸ h4⟩

/-! ### 3. `string_constructor` and `string_type` -/

theorem string_constructor_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringCtorSpec W (Proof.Core.string_constructor (Proof.Core.body fs)) := by
  rw [Proof.Core.string_constructor.eq_body]
  intro G Δ en en' s e r hinv hReadS hcall
  core_opaque dsimp only [Proof.Core.string_constructor.body] at hcall
  obtain ⟨⟨b, self1⟩, hsup, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp1, hsupPost⟩ := Inv.of_string_expansion_supported hinv hsup
  cases b with
  | false =>
    change ok (core.result.Result.Ok none, self1) = ok (r, en') at hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hp1, trivial⟩
  | true =>
    have hWrap := (hsupPost rfl).2
    obtain ⟨⟨r1, self2⟩, hlist, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, hlistPost⟩ := hc.string_list hp1.inv (hReadS.mono hp1.ext) hlist
    have hp02 := hp1.trans hp2
    cases r1 with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02, (by receipt)⟩
    | Ok val =>
      obtain ⟨text, vOut, hWNode, hOutR, hOutCl, hOutO, hOutEv⟩ := hlistPost
      obtain ⟨⟨r2, self3⟩, hparts, hcall⟩ := bind_eq_ok hcall
      obtain ⟨hpP, hokP, hpartsPost⟩ := Inv.of_string_parts hp2.inv hparts
      cases r2 with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp02.trans hpP, hpartsPost⟩
      | Ok parts =>
        have hself3 := hokP parts rfl
        subst self3
        rcases parts with ⟨_, _, _, _, of_list⟩
        have hKnOl := hpartsPost.2.2.2.2
        have hWrapOl : W.StringWrapper of_list := hWrap of_list hKnOl.1
        simp only [lift, bind_ok] at hcall
        obtain ⟨⟨of_list1, self4⟩, hnm, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G4, cOl, hp4, hFitsOl, hOlR, hOlO⟩ :=
          Inv.of_named_empty hp2.inv array_empty_to_slice_val hnm
        have hp04 := hp02.trans hp4
        have hNmOl : W.Named of_list [] (.neutral (.const of_list [] cOl) []) := ⟨cOl, hFitsOl, rfl⟩
        have hOlCl : Closed (.neutral (.const of_list [] cOl) []) := closed_of_named hNmOl
        obtain ⟨⟨r3, self5⟩, happ, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G5, hp5, happPost⟩ := hc.apply hp4.inv hOlR (hOutR.mono hp4.ext) (hOlCl _) (hOutCl _)
          (by rw [hOlO]; trivial) (by rw [(hp4.ghost.valOrigin hOutR).trans hOutO]; trivial) happ
        have hp05 := hp04.trans hp5
        obtain ⟨r4, hr4, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        cases r3 with
        | Err err =>
          unfold core.result.Result.map at hr4
          cases Result.ok_injective hr4
          exact ⟨G5, hp05, (by receipt)⟩
        | Ok vCtor =>
          unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
            core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr4
          simp only [bind_ok] at hr4
          cases Result.ok_injective hr4
          obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := happPost
          rw [hOlO, (hp4.ghost.valOrigin hOutR).trans hOutO, LocalOrigin.join_independent_left] at hvcU hvcEv
          refine ⟨G5, hp05, vc, hvcR, scopedBy_closed2 hOlCl hOutCl hvcSc, usableBy_indep_eq hvcU, ?_⟩
          intro Δ' hcur _
          have hL5 := Evidence.mono_locals (hp4.trans hp5).ghost.locals hOutEv Δ' hcur trivial
          have hApp5 := hvcEv Δ' hcur trivial
          exact .strCtor hWNode hL5 hWrapOl hNmOl hApp5

theorem as_nat_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    AsNatSpec W (Proof.Core.as_nat (Proof.Core.body fs)) := by
  rw [Proof.Core.as_nat.eq_body]
  intro G Δ en en' v a r hinv hNatRes hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.as_nat.body] at hcall
  obtain ⟨⟨r1, self1⟩, hwhnf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hwhnfPost⟩ := hc.whnf hinv hRead hBel hAllow hwhnf
  cases r1 with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
    have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hBel)
    have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hAllow
    obtain ⟨G2, hp2, hnatPost⟩ := hc.nat_from_whnf hp1.inv hNatRes hbR hbBel hbAllow hcall
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok opt =>
      cases opt with
      | none => trivial
      | some bu =>
        have hEv1 : Evidence W G2.locals (G.handles.val v) (.whnf a b) :=
          Evidence.mono_locals hp2.ghost.locals hbEv
        have hEv2 : Evidence W G2.locals (G.handles.val v) (.asNat b bu.val) :=
          evidence_of_usable hbU hnatPost
        exact Evidence.asNat_of_whnf hEv1 hEv2

theorem nat_from_whnf_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NatFromWhnfLoopSpec W (Proof.Core.nat_from_whnf_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf_loop.eq_body]
  intro G Δ en en' v succs a r hinv hNatRes hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf_loop.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some n =>
    obtain ⟨bu, hbu, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have haEq : a = .nat n.val := view_nat_value_spec hvw hRead ho
    subst haEq
    simp only [Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec, Result.ok.injEq] at hbu
    subst hbu
    refine ⟨G, EnginePost.refl hinv, n.val, rfl, fun _ _ _ => .asNatLit .whnfRefl⟩
  | none =>
    obtain ⟨_, hview, hcall⟩ := bind_eq_ok hcall
    obtain ⟨v2, hv2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hview hv2
    cases v2 with
    | Neutral hd sp =>
      cases hd with
      | Const c lvls cls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
          obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
          cases s with
          | inr p =>
            obtain ⟨rfl⟩ := Result.ok_injective hcall
            cases hbVal : b with
            | false => rw [hbVal] at hs; simp at hs
            | true =>
              rw [hbVal] at hs
              simp only [↓reduceIte] at hs
              split at hs
              · rename_i hsp0
                obtain ⟨bu, hbu, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec,
                  Result.ok.injEq] at hbu
                subst hbu
                have hcZero : W.known.nat_zero = some c := by
                  rw [hbVal] at hb
                  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb
                  cases hkz : en.known.nat_zero with
                  | none => rw [hkz] at hb; simp at hb
                  | some z =>
                    rw [hkz] at hb
                    simp only [core.cmp.impls.PartialEqU32.eq, liftFun2, Result.ok.injEq] at hb
                    have hcz : c = z := of_decide_eq_true hb
                    rw [← hinv.world.known, hkz, hcz]
                have haShape : ∃ us, a = .neutral (.const c us .Constructor) [] := by
                  cases hRead with
                  | neutral hsv0 hhd0 hspR =>
                    rw [hsv] at hsv0; cases hsv0
                    cases hhd0 with
                    | const hlv =>
                      rw [hsp0] at hspR
                      have hnil : _ = [] := Reads.functional hspR (Reads.spine_zero hinv.cache.spines0)
                      exact ⟨_, by rw [hnil]⟩
                  | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
                    rw [hsv] at hsv0; cases hsv0
                obtain ⟨us, rfl⟩ := haShape
                refine ⟨G, EnginePost.refl hinv, 0, by simp, fun _ _ _ =>
                  .asNatZero .whnfRefl (hNatRes.1 c hcZero)⟩
              · simp at hs
          | inl u =>
            obtain ⟨b1, hb1, hcall⟩ := bind_eq_ok hcall
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
            | true =>
              simp only [↓reduceIte] at hcall
              have hcSucc : W.known.nat_succ = some c := by
                unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb1
                cases hks : en.known.nat_succ with
                | none => rw [hks] at hb1; simp at hb1
                | some s0 =>
                  rw [hks] at hb1
                  simp only [core.cmp.impls.PartialEqU32.eq, liftFun2, Result.ok.injEq] at hb1
                  have hcs : c = s0 := of_decide_eq_true hb1
                  rw [← hinv.world.known, hks, hcs]
              obtain ⟨vw3, hvw3, hcall⟩ := bind_eq_ok hcall
              simp only [hvw3, bind_ok] at hcall
              obtain ⟨len1, hlen1, hcall⟩ := bind_eq_ok hcall
              split at hcall
              · rename_i hlenEq1
                simp only [lift, bind_ok] at hcall
                obtain ⟨succs1, hsuccs1, hcall⟩ := bind_eq_ok hcall
                have hsuccs1Val : succs1.val = succs.val + 1 :=
                  Leap.Refinement.Models.uscalar_checked_add_expect_val hsuccs1
                obtain ⟨slArgs, hslArgs, hcall⟩ := bind_eq_ok hcall
                obtain ⟨pred, hpred, hcall⟩ := bind_eq_ok hcall
                have haShape : ∃ us aPred, a = .neutral (.const c us .Constructor) [aPred] ∧
                    ReadsVal (EngineRd en) pred aPred ∧ UsableBy (G.handles.val v) (G.handles.val pred) := by
                  cases hRead with
                  | neutral hsv0 hhd0 hspR =>
                    rw [hsv] at hsv0; cases hsv0
                    cases hhd0 with
                    | const hlv =>
                      obtain ⟨vs, hspH, hfor⟩ := SpineHandles.of_reads hspR
                      have hvsLen : vs.length = 1 := by
                        have := view_spine_len_spec hvw3 hspH hlen1
                        rw [hlenEq1] at this
                        exact this.symm
                      have hslVal : slArgs.val = vs := view_args_spec hvw3 hspH hslArgs
                      cases vs with
                      | nil => simp at hvsLen
                      | cons p0 rest =>
                        cases rest with
                        | cons _ _ => simp at hvsLen
                        | nil =>
                          cases hfor with
                          | cons hpR hnil =>
                            cases hnil
                            have hp0Eq : pred = p0 := by
                              unfold Slice.index_usize at hpred
                              have h0 : slArgs[0#usize]? = some p0 := by
                                change slArgs.val[0]? = some p0
                                rw [hslVal]; rfl
                              rw [h0] at hpred
                              exact (Result.ok_injective hpred).symm
                            subst hp0Eq
                            have hUs : UsableBy (G.handles.val v) (G.handles.val pred) :=
                              (hinv.neuOrigin v _ sp [pred] hsv hspH).2 pred (by simp)
                            exact ⟨_, _, rfl, hpR, hUs⟩
                  | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
                    rw [hsv] at hsv0; cases hsv0
                obtain ⟨us, aPred, rfl, hPredR, hPredUs⟩ := haShape
                have hPredBel : aPred.Below en.d.val := by
                  cases hBel with
                  | neutral _ hargs => exact hargs aPred (by simp)
                have hPredAllow : (G.handles.val pred).Allows Δ := hPredUs Δ hAllow
                obtain ⟨⟨bc, selfc⟩, hcl, hcall⟩ := bind_eq_ok hcall
                obtain ⟨hpc, -, -⟩ := Inv.of_closed hinv hcl
                have hPredBelc : aPred.Below selfc.d.val := hpc.sameD ▸ hPredBel
                cases bc with
                | false =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G, hpc, by first | trivial | receipt⟩
                | true =>
                  obtain ⟨⟨r1, self1⟩, hwhnf, hcall⟩ := bind_eq_ok hcall
                  obtain ⟨G1, hp1, hwhnfPost⟩ := hc.whnf hpc.inv (hPredR.mono hpc.ext) hPredBelc hPredAllow hwhnf
                  cases r1 with
                  | Err err =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                    exact ⟨G1, hpc.trans hp1, (by receipt)⟩
                  | Ok val =>
                    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
                    have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hPredBelc)
                    have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hPredAllow
                    obtain ⟨G2, hp2, hrecPost⟩ := hc.nat_from_whnf_loop hp1.inv hNatRes hbR hbBel hbAllow hcall
                    refine ⟨G2, (hpc.trans hp1).trans hp2, ?_⟩
                    cases r with
                    | Err _ => receipt
                    | Ok opt =>
                      cases opt with
                      | none => trivial
                      | some bu =>
                        obtain ⟨k, hbuVal, hkEv⟩ := hrecPost
                        refine ⟨k + 1, by omega, ?_⟩
                        have hEvWhnf : Evidence W G2.locals (G.handles.val v) (.whnf aPred b) :=
                          evidence_of_usable hPredUs (Evidence.mono_locals hp2.ghost.locals hbEv)
                        have hEvAs : Evidence W G2.locals (G.handles.val v) (.asNat b k) :=
                          evidence_of_usable (LocalOrigin.Refines.trans hbU hPredUs) hkEv
                        have hEvPred := Evidence.asNat_of_whnf hEvWhnf hEvAs
                        intro Δ' hcur hAl
                        exact .asNatSucc .whnfRefl (hNatRes.2 c hcSucc) (hEvPred Δ' hcur hAl)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G, EnginePost.refl hinv, trivial⟩
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩

theorem nat_from_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    AsNatSpec W (Proof.Core.nat_from_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf.eq_body]
  intro G Δ en en' v a r hinv hNatRes hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf.body] at hcall
  obtain ⟨G', hp, hpost⟩ := hc.nat_from_whnf_loop hinv hNatRes hRead hBel hAllow hcall
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok opt =>
    cases opt with
    | none => trivial
    | some bu =>
      obtain ⟨k, hbuVal, hkEv⟩ := hpost
      have hkEq : bu.val = k := by simpa using hbuVal
      simpa [hkEq] using hkEv

end Layered.Nbe.Physical
