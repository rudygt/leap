module

public import LeapRefinement.Image.StreamRead
public import LeapRefinement.Image.FreshSpine
public import LeapRefinement.Image.SortedSources

/-!
# The declaration visit of the fresh encoder

Running `write_decls`'s loop over sorted sources to a success reads each source as a declaration
(`SourceRead`) and appends one eight-word record per entry to the `DECLS` section and nothing else
(`decls_loop0_writes`). Each
record reads back, over any image holding the returned pool, as its entry's declaration at its key
(`RecReads`). The pool only grows, the record counter counts the entries, and the declaration index
is the input's with each entry's key slot set to its one-based record number (`idxAfter`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

/-- A record reads back, over an image holding the pool `q`, as declaration `d` at key `k`. -/
def RecReads (q : Kernel.snapshot.encode.Pools) (k : U32) (d : Kernel.env.Decl) (rec : List U32) : Prop :=
  ∀ b dir Wd Bd i, PoolReads b dir Wd Bd → PoolIn Wd Bd q → record b dir DECLS 8 i = some (wordsN rec) →
    ∃ row, decodeDecl b dir i = some (k.val, row) ∧ declK row = some { d with «name» := k }

theorem RecReads.mono {q q' : Kernel.snapshot.encode.Pools} {k : U32} {d : Kernel.env.Decl} {rec : List U32}
    (h : RecReads q k d rec) (hx : PoolExt q q') : RecReads q' k d rec :=
  fun b dir Wd Bd i hr hin hrec => h b dir Wd Bd i hr (hin.of_ext hx) hrec

/-- The declaration index after the visit: each entry's key slot holds its one-based record number. -/
def idxAfter {α : Type} (l : List Nat) (w : Nat) : List (U32 × α) → List Nat
  | [] => l
  | e :: es => idxAfter (l.set e.1.val (w + 1)) (w + 1) es

theorem u32s_view {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U32} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u32s wi si x id words = Result.ok (.Ok (), x')) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧ done.length ≤ done'.length ∧ done'.length + 1 = id.val ∧
      ∀ j, secView done' cur' j =
        if j = id.val - 1 then secView done cur j ++ leBytes32 words.val else secView done cur j := by
  obtain ⟨hge, -, hx'⟩ := writer_u32s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, openAt_length hge, fun j => secView_put hge j⟩

theorem vec_index_mut_spec {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T} {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = Result.ok (x, back)) :
    i.val < v.val.length ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨o, bk⟩, ho, h⟩ := bind_eq_ok h
  simp only [core.slice.index.Usize.index_mut,
    Slice.index_mut_usize] at ho
  obtain ⟨y0, hy0, ho⟩ := bind_eq_ok ho
  rw [index_usize_eq] at hy0
  have hvs : v.val = v.slice.val := rfl
  have hlt : i.val < v.val.length := by
    rw [hvs]
    by_contra hc
    rw [dite_eq_right hc] at hy0
    exact absurd hy0 (by simp)
  cases Result.ok_injective ho
  cases Result.ok_injective h
  refine ⟨hlt, fun y => ?_⟩
  change (v.slice.set i y).val = v.val.set i.val y
  rw [Slice.set_val_eq, hvs]


theorem wordsN_set (l : List U32) (n : Nat) (y : U32) : wordsN (l.set n y) = (wordsN l).set n y.val := by
  simp [wordsN, List.map_set]

/-- Source `src` of key `k` in `decls` reads, through `get_sorted_value_uncached`, as declaration `d`. -/
def SourceRead (decls : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) (k : U32)
    (src : Kernel.storage.producer.SortedSource) (d : Kernel.env.Decl) : Prop :=
  ∃ er a, Kernel.storage.producer.Map.get_sorted_value_uncached Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
      decls k src = Result.ok er ∧
    Kernel.storage.producer.EntryRef.as_ref er = Result.ok a ∧ a = d

theorem into_iter_next {T : Type} {it : alloc.vec.into_iter.IntoIter T} {o : Option T}
    {it' : alloc.vec.into_iter.IntoIter T} (h : alloc.vec.into_iter.IteratorIntoIter.next it = Result.ok (o, it')) :
    match it.val with
    | [] => o = none
    | x :: tl => o = some x ∧ it'.val = tl := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i hv
    rw [hv]
    cases Result.ok_injective h
    rfl
  · rename_i x tl hv
    rw [hv]
    cases Result.ok_injective h
    exact ⟨rfl, alloc.vec.Vec.from_val _ _⟩

/-- `write_decls`'s loop over sorted sources, to a success: each source read as a declaration, one
decodable record per entry appended to `DECLS`, the pool extended, the counter advanced and the
index slots set. -/
theorem decls_loop0_writes {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {decls : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} :
    ∀ (iter : alloc.vec.into_iter.IntoIter (U32 × Kernel.storage.producer.SortedSource))
      (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) (w : Usize)
      (idx : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_decls_loop0 wi si iter out pool w idx decls = Result.ok s →
      match s with
      | .inl (out', pool', idx') => ∀ (done : List (List U8)) (cur : List U8),
        WriterAt abs out done cur → w.val + iter.val.length < 2 ^ 32 →
        ∃ (es : List (U32 × Kernel.env.Decl)) (recs : List (List U32)),
          List.Forall₂ (fun e p => e.1 = p.1 ∧ SourceRead decls p.1 p.2 e.2) es iter.val ∧
          List.Forall₂ (fun rec e => rec.length = 8 ∧ RecReads pool' e.1 e.2 rec) recs es ∧
          PoolExt pool pool' ∧
          wordsN idx'.val = idxAfter (wordsN idx.val) w.val es ∧
          (∀ e ∈ es, e.1.val < idx.val.length) ∧
          ∃ done' cur', WriterAt abs out' done' cur' ∧ done.length ≤ done'.length ∧
            ∀ j, secView done' cur' j = if j = Kernel.flat.DECLS.val - 1 then
              secView done cur j ++ leBytes32 recs.flatten else secView done cur j
      | .inr _ => True := by
  partial_induct Kernel.snapshot.encode.write_decls_loop0
  intro f ih iter out pool w idx s h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  have hnx := into_iter_next hn
  cases o with
  | none =>
    cases Result.ok_injective h
    intro done cur hx _
    split at hnx
    · rename_i hv
      rw [hv]
      refine ⟨[], [], .nil, .nil, PoolExt.refl _, rfl, by simp, done, cur, hx, Nat.le_refl _, fun j => ?_⟩
      split <;> simp [leBytes32]
    · cases hnx.1
  | some p =>
    obtain ⟨nm, source⟩ := p
    obtain ⟨er, her, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, hrec, h⟩ := bind_eq_ok h
    obtain ⟨w1, hw1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨⟨y0, back⟩, hix, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      trivial
    | Ok u =>
    cases u
    have ih' := ih _ _ _ _ _ _ h
    split at ih'
    swap
    · trivial
    rename_i out' pool' idx'
    intro done cur hx hfit
    split at hnx
    · cases hnx
    rename_i x tl hv
    obtain ⟨hxe, htl⟩ := hnx
    cases hxe
    rw [hv] at hfit ⊢
    simp only [List.length_cons] at hfit
    simp only [lift] at hw1 hi1 hsl hd1
    cases Result.ok_injective hd1
    cases Result.ok_injective hw1
    cases Result.ok_injective hi1
    cases Result.ok_injective hsl
    have hlen1 : w.val + 1 < 2 ^ 32 := by omega
    have hwv : (Usize.wrapping_add w 1#usize).val = w.val + 1 := wadd_one rfl hlen1
    have hi2v : i2.val = w.val + 1 := by rw [narrow_val hi2, hwv]
    have hkv : (UScalar.cast UScalarTy.Usize nm).val = nm.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le nm.bv.isLt (Nat.pow_le_pow_right (by decide) (by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
    obtain ⟨hkl, hback⟩ := vec_index_mut_spec hix
    rw [hkv] at hkl hback
    obtain ⟨hext1, hreads⟩ := decl_record_reads hrec
    obtain ⟨done1, cur1, hx1, hl1, -, hv1⟩ := u32s_view hs hx hw
    obtain ⟨es, recs, hS, hF, hext2, hidx, hkeys, done', cur', hx', hl', hv'⟩ :=
      ih' done1 cur1 hx1 (by rw [htl, hwv]; omega)
    rw [htl] at hS
    have hsv : (Std.Array.to_slice rec).val = rec.val := by simp [Std.Array.to_slice, Slice.from_val]
    refine ⟨(nm, alloc.sync.Arc.deref a) :: es, rec.val :: recs,
      .cons ⟨rfl, er, a, her, ha, rfl⟩ hS,
      .cons ⟨by simp, RecReads.mono (fun b dir Wd Bd i hr hin hrd => hreads b dir Wd Bd i hr hin hrd) hext2⟩ hF,
      hext1.trans hext2, ?_, ?_, done', cur', hx', hl1.trans hl', fun j => ?_⟩
    · rw [hidx, hback, wordsN_set, hi2v, hwv]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hkl
      · have := hkeys e he
        rw [hback] at this
        simpa using this
    · rw [hv', hv1]
      split
      · simp [hsv, leBytes32_append, List.append_assoc]
      · rfl

/-- A successful run of `write_decls`'s loop indexes every source's key within the declaration
index. -/
theorem decls_loop0_keys {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {decls : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} :
    ∀ (iter : alloc.vec.into_iter.IntoIter (U32 × Kernel.storage.producer.SortedSource))
      (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) (w : Usize)
      (idx : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_decls_loop0 wi si iter out pool w idx decls = Result.ok s →
      match s with
      | .inl _ => ∀ p ∈ iter.val, p.1.val < idx.val.length
      | .inr _ => True := by
  partial_induct Kernel.snapshot.encode.write_decls_loop0
  intro f ih iter out pool w idx s h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  have hnx := into_iter_next hn
  cases o with
  | none =>
    cases Result.ok_injective h
    split at hnx
    · rename_i hv
      rw [hv]
      simp
    · cases hnx.1
  | some p =>
    obtain ⟨nm, source⟩ := p
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, -, h⟩ := bind_eq_ok h
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    simp only [lift] at hi1
    cases Result.ok_injective hi1
    obtain ⟨⟨y0, back⟩, hix, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, -, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      trivial
    | Ok u =>
    have ih' := ih _ _ _ _ _ _ h
    split at ih'
    swap
    · trivial
    split at hnx
    · cases hnx
    rename_i x tl hv
    obtain ⟨hxe, htl⟩ := hnx
    cases hxe
    have hkv : (UScalar.cast UScalarTy.Usize nm).val = nm.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le nm.bv.isLt (Nat.pow_le_pow_right (by decide) (by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
    obtain ⟨hkl, hback⟩ := vec_index_mut_spec hix
    rw [hkv] at hkl hback
    rw [hv]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hkl
    · have := ih' q (by rw [htl]; exact hq)
      rw [hback] at this
      simpa using this

/-- `write_decls`'s loop stops early only on a write error. -/
theorem decls_loop0_err {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {decls : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} :
    ∀ (iter : alloc.vec.into_iter.IntoIter (U32 × Kernel.storage.producer.SortedSource))
      (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) (w : Usize)
      (idx : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_decls_loop0 wi si iter out pool w idx decls = Result.ok s →
      match s with
      | .inl _ => True
      | .inr (r, _, _) => ∃ e, r = .Err e := by
  partial_induct Kernel.snapshot.encode.write_decls_loop0
  intro f ih iter out pool w idx s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    trivial
  | some p =>
    obtain ⟨nm, source⟩ := p
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, -, h⟩ := bind_eq_ok h
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, -, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨e, rfl⟩
    | Ok u => exact ih _ _ _ _ _ _ h

/-- `write_decls` over a fresh image: its loop over the sorted sources of the input's declarations,
from a declaration index of `tn` zeros and the pool and writer it is handed. -/
theorem decls_fresh {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {inp : Kernel.parse.Input} {out out' : Kernel.flat.writer.Writer W}
    {pool pool' : Kernel.snapshot.encode.Pools} {tn : Usize} {idx : alloc.vec.Vec U32}
    (h : Kernel.snapshot.encode.write_decls wi si out inp none pool tn = Result.ok (.Ok idx, out', pool')) :
    ∃ (v : alloc.vec.Vec (U32 × Kernel.storage.producer.SortedSource)) (idx0 : alloc.vec.Vec U32),
      Kernel.storage.producer.Map.sorted_sources_uncached Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
        Kernel.U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32 core.clone.CloneU32 DeclInst
        inp.env.decls = Result.ok v ∧
      idx0.val = List.replicate tn.val 0#u32 ∧
      Kernel.snapshot.encode.write_decls_loop0 wi si v out pool 0#usize idx0 inp.env.decls =
        Result.ok (.inl (out', pool', idx)) := by
  unfold Kernel.snapshot.encode.write_decls at h
  obtain ⟨idx0, hidx0, h⟩ := bind_eq_ok h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  simp only [Kernel.env.Environment.impl.decls, alloc.sync.Arc.deref] at hm
  cases Result.ok_injective hm
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [alloc.vec.IntoIteratorVec.into_iter] at hiter
  cases Result.ok_injective hiter
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hidx : idx0.val = List.replicate tn.val 0#u32 := by
    unfold alloc.vec.from_elem at hidx0
    obtain ⟨l, hl, hidx0⟩ := bind_eq_ok hidx0
    obtain ⟨l2, hl2, pl⟩ := spec_eq_ok (List.clone_spec (l := List.replicate tn.val 0#u32)
      (clone := core.clone.CloneU32.clone) (fun _ _ => rfl))
    rw [hl] at hl2
    cases Result.ok_injective hl2
    cases Result.ok_injective hidx0
    simp [pl.1]
  have herr := decls_loop0_err _ _ _ _ _ s hs
  rcases s with ⟨o1, p1, i1⟩ | ⟨r, o1, p1⟩
  · cases Result.ok_injective h
    exact ⟨v, idx0, hv, hidx, hs⟩
  · cases Result.ok_injective h
    obtain ⟨e, he⟩ := herr
    cases he

/-- A strictly ascending list of naturals below `n` has at most `n` entries. -/
theorem ascending_length_le : ∀ (l : List Nat) (n : Nat), l.Pairwise (· < ·) → (∀ x ∈ l, x < n) → l.length ≤ n
  | [], _, _, _ => Nat.zero_le _
  | x :: l, n, hp, hb => by
    rw [List.pairwise_cons] at hp
    have hx := hb x (by simp)
    have := ascending_length_le l n hp.2 (fun y hy => hb y (by simp [hy]))
    have hl : ∀ y ∈ l, x < y := hp.1
    -- the tail lies in (x, n), so it has at most n - x - 1 entries
    have key : ∀ (l : List Nat) (m : Nat), m < n → l.Pairwise (· < ·) → (∀ y ∈ l, m < y ∧ y < n) →
        l.length + m + 1 ≤ n := by
      intro l
      induction l with
      | nil => intro m hm _ _; simp; omega
      | cons y l ih =>
        intro m hm hp h
        rw [List.pairwise_cons] at hp
        have hy := h y (by simp)
        have := ih y hy.2 hp.2 (fun z hz => ⟨hp.1 z hz, (h z (by simp [hz])).2⟩)
        simp; omega
    have := key l x hx hp.2 (fun y hy => ⟨hl y hy, hb y (by simp [hy])⟩)
    simp; omega

end Leap.Image
