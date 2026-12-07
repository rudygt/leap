module

public import LeapRefinement.Image.VisitWrite

/-!
# The section writers of the fresh encoder

Each section writer of `encode`'s fresh branch changes only its own sections of the writer's view
(`SecFrame`), and those that extend the pool extend it (`PoolExt`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

section frames
theorem sec_NODES_val : Kernel.flat.NODES.val = 1 := by unfold Kernel.flat.NODES; rfl
theorem sec_NODES_ESC_val : Kernel.flat.NODES_ESC.val = 2 := by unfold Kernel.flat.NODES_ESC; rfl
theorem sec_META_val : Kernel.flat.META.val = 3 := by unfold Kernel.flat.META; rfl
theorem sec_META_ESC_val : Kernel.flat.META_ESC.val = 4 := by unfold Kernel.flat.META_ESC; rfl
theorem sec_LEVELS_val : Kernel.flat.LEVELS.val = 5 := by unfold Kernel.flat.LEVELS; rfl
theorem sec_NAMES_val : Kernel.flat.NAMES.val = 6 := by unfold Kernel.flat.NAMES; rfl
theorem sec_DECLS_val : Kernel.flat.DECLS.val = 7 := by unfold Kernel.flat.DECLS; rfl
theorem sec_WORDS_val : Kernel.flat.WORDS.val = 8 := by unfold Kernel.flat.WORDS; rfl
theorem sec_BYTES_val : Kernel.flat.BYTES.val = 9 := by unfold Kernel.flat.BYTES; rfl
theorem sec_HINTS_val : Kernel.flat.HINTS.val = 10 := by unfold Kernel.flat.HINTS; rfl
theorem sec_HINT_TABLE_val : Kernel.flat.HINT_TABLE.val = 11 := by unfold Kernel.flat.HINT_TABLE; rfl
theorem sec_LEVEL_TABLE_val : Kernel.flat.LEVEL_TABLE.val = 12 := by unfold Kernel.flat.LEVEL_TABLE; rfl
theorem sec_NAME_TABLE_val : Kernel.flat.NAME_TABLE.val = 13 := by unfold Kernel.flat.NAME_TABLE; rfl
theorem sec_DISPLAY_TABLE_val : Kernel.flat.DISPLAY_TABLE.val = 14 := by unfold Kernel.flat.DISPLAY_TABLE; rfl
theorem sec_DECL_INDEX_val : Kernel.flat.DECL_INDEX.val = 15 := by unfold Kernel.flat.DECL_INDEX; rfl
theorem sec_FREE_NAMES_val : Kernel.flat.FREE_NAMES.val = 16 := by unfold Kernel.flat.FREE_NAMES; rfl
theorem sec_BOOTSTRAP_val : Kernel.flat.BOOTSTRAP.val = 17 := by unfold Kernel.flat.BOOTSTRAP; rfl

variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem u32s_frame (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U32} (h : Kernel.flat.writer.Writer.u32s wi si x id words = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_u32s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, ite_eq_right hj]⟩

theorem u64s_frame (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U64} (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_u64s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, ite_eq_right hj]⟩

theorem SecFrame.same {S : Nat → Prop} {x y z : Kernel.flat.writer.Writer W}
    (h : SecFrame abs S x y) (h' : SecFrame abs S y z) : SecFrame abs S x z :=
  (h.trans h').mono fun _ h => h.elim id id

theorem levels_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (lh : alloc.vec.Vec U32) out' lh',
      Kernel.snapshot.encode.write_levels_loop wi si iter out inp lh = Result.ok (Sum.inl (out', lh')) →
      SecFrame abs (· = Kernel.flat.LEVELS.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.write_levels_loop
  intro f ih iter out lh out' lh' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hh := Result.ok_injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, -⟩ := hh
    exact SecFrame.refl _ _
  | some i1 =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
      simp only at h
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨y, bk⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases u
      exact (u32s_frame hs hw).same (ih _ _ _ _ _ h)

/-- `write_meta`'s loop over a fresh image writes only the metadata sections. -/
theorem meta_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (out : Kernel.flat.writer.Writer W) (ms : Usize) (mec : U32) (me : alloc.vec.Vec U64)
      (st : Kernel.scope_backend.Storage) (iter : core.ops.range.Range Usize) s,
      Kernel.snapshot.encode.write_meta_loop wi si out inp none ms mec me st iter = Result.ok s →
      ∀ out', (s = Sum.inr (.Ok (), out') ∨ s = Sum.inl (.Ok (), out')) →
      SecFrame abs (fun j => j = Kernel.flat.META.val - 1 ∨ j = Kernel.flat.META_ESC.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.write_meta_loop
  intro f ih out ms mec me st iter s h out' hsel
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    simp only [Std.bind_ok] at hs1
    obtain ⟨⟨r, out2⟩, hw, hs1⟩ := bind_eq_ok hs1
    simp only [uncurry_apply_pair] at hs1
    cases Result.ok_injective hs1
    simp only at h
    cases Result.ok_injective h
    rcases hsel with hsel | hsel
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact (u64s_frame hs hw).mono fun j hj => Or.inr hj
    · cases hsel
  | some i1 =>
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨m, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨loose, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨mask, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s5, hs5, hs1⟩ := bind_eq_ok hs1
    -- the fast path writes one `META` word and continues, or falls back to the escape
    have h3 : (∃ out1 x, s3 = Sum.inr (Sum.inl (out1, x)) ∧
        SecFrame abs (fun j => j = Kernel.flat.META.val - 1) out out1) ∨
        (∃ it, s3 = Sum.inl it) ∨ (∃ r out1, s3 = Sum.inr (Sum.inr (r, out1)) ∧ r ≠ .Ok ()) := by
      split at hs3
      · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        split at hs3
        · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          split at hs3
          · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨r, out1⟩, hw, hs3⟩ := bind_eq_ok hs3
            simp only [uncurry_apply_pair] at hs3
            cases r with
            | Ok u =>
              cases u
              exact Or.inl ⟨out1, _, (Result.ok_injective hs3).symm, u32s_frame hs hw⟩
            | Err e => exact Or.inr (Or.inr ⟨_, _, (Result.ok_injective hs3).symm, by simp⟩)
          · exact Or.inr (Or.inl ⟨_, (Result.ok_injective hs3).symm⟩)
        · exact Or.inr (Or.inl ⟨_, (Result.ok_injective hs3).symm⟩)
      · exact Or.inr (Or.inl ⟨_, (Result.ok_injective hs3).symm⟩)
    have h4 : (∃ out1 rest, s4 = Sum.inl (out1, rest) ∧
        SecFrame abs (fun j => j = Kernel.flat.META.val - 1) out out1) ∨
        (∃ r out1, s4 = Sum.inr (r, out1) ∧ r ≠ .Ok ()) := by
      rcases h3 with ⟨out1, x, rfl, hf⟩ | ⟨it, rfl⟩ | ⟨r, out1, rfl, hr⟩
      · simp only at hs4
        exact Or.inl ⟨out1, _, (Result.ok_injective hs4).symm, hf⟩
      · simp only at hs4
        iterate 6 obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
        obtain ⟨⟨r1, out1⟩, hw, hs4⟩ := bind_eq_ok hs4
        simp only [uncurry_apply_pair] at hs4
        cases r1 with
        | Ok u =>
          simp only at hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          cases u
          exact Or.inl ⟨out1, _, (Result.ok_injective hs4).symm, u32s_frame hs hw⟩
        | Err e =>
          simp only at hs4
          exact Or.inr ⟨_, _, (Result.ok_injective hs4).symm, by simp⟩
      · simp only at hs4
        exact Or.inr ⟨r, out1, (Result.ok_injective hs4).symm, hr⟩
    rcases h4 with ⟨out1, rest, rfl, hf⟩ | ⟨r, out1, rfl, hr⟩
    · simp only [uncurry_apply_pair] at hs5
      cases Result.ok_injective hs5
      simp only at hs1
      cases Result.ok_injective hs1
      simp only [uncurry_apply_pair] at h
      exact (hf.mono fun j hj => Or.inl hj).same (ih _ _ _ _ _ _ _ h out' hsel)
    · simp only at hs5
      cases Result.ok_injective hs5
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h
      cases Result.ok_injective h
      rcases hsel with hsel | hsel
      · cases hsel
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hsel
        exact absurd hsel.1 hr

theorem words_ext {p p' : Kernel.snapshot.encode.Pools} {s : Slice U32} {r : U32 × U32}
    (h : Kernel.snapshot.encode.Pools.impl.words p s = Result.ok (r, p')) : PoolExt p p' := by
  obtain ⟨st, n⟩ := r
  obtain ⟨-, -, hb, hbb, hby, hw, -⟩ := pools_words h
  exact ⟨hb, hbb, by rw [hw]; exact List.prefix_append _ _, by rw [hby]⟩

theorem bytes_ext {p p' : Kernel.snapshot.encode.Pools} {s : Slice U8} {a : Std.Array U32 3#usize}
    (h : Kernel.snapshot.encode.Pools.impl.bytes p s = Result.ok (a, p')) : PoolExt p p' := by
  obtain ⟨-, -, -, -, -, -, hb, hbb, hw, hby⟩ := pools_bytes h
  exact ⟨hb, hbb, by rw [hw], by rw [hby]; exact List.prefix_append _ _⟩

/-- The display closure of `write_names` only extends the pool. -/
theorem names_inner_pool {c : Kernel.snapshot.encode.write_names.closure.closure W} {t : alloc.sync.Arc Str}
    {r} (h : Kernel.snapshot.encode.write_names.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ArcStrTupleArrayU328U32U32.call_once
      wi si c t = Result.ok r) : PoolExt c.2 r.2.2 := by
  obtain ⟨nk, p⟩ := c
  unfold Kernel.snapshot.encode.write_names.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ArcStrTupleArrayU328U32U32.call_once at h
  cases nk with
  | Root =>
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact bytes_ext hb
  | Str pre s =>
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p2⟩, hb2, h⟩ := bind_eq_ok h
    iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (bytes_ext hb).trans (bytes_ext hb2)
  | Num pre n =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p2⟩, hb2, h⟩ := bind_eq_ok h
    iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (bytes_ext hb).trans (bytes_ext hb2)

/-- The name closure of `write_names` only extends the pool, for a names arena whose cache is in a
given family. -/
theorem names_outer_pool (hlaw : UncachedReadLaw) {D : Type} {dec : Kernel.storage.Decoder D (alloc.sync.Arc Str)}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Usize}
    {c : Kernel.snapshot.encode.write_names.closure W} {k : Kernel.env.NameKey} {r}
    (hprov : ProvAt dec image len c.1.env.names.base)
    (h : Kernel.snapshot.encode.write_names.closure.Insts.CoreOpsFunctionFnOnceTupleShared3NameKeyTupleArrayU328U32U32.call_once
      wi si c k = Result.ok r) : PoolExt c.2.2 r.2.2.2 := by
  obtain ⟨inp, i1, p⟩ := c
  unfold Kernel.snapshot.encode.write_names.closure.Insts.CoreOpsFunctionFnOnceTupleShared3NameKeyTupleArrayU328U32U32.call_once at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  cases Result.ok_injective ha
  obtain ⟨⟨t, c1⟩, hu, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases Result.ok_injective h
  obtain ⟨v, r', -, hcall, -, hr2⟩ := hlaw.2.2.2 dec image len wi si _ _ _ _ hprov hu
  have := names_inner_pool hcall
  simp only at hr2 this ⊢
  rw [hr2]
  exact this

theorem names_loop_frame (hs : SinkFollows wi si abs) (hlaw : UncachedReadLaw) {inp : Kernel.parse.Input}
    {KD : Type} {keyDec : Kernel.storage.Decoder KD Kernel.env.NameKey} {keyImage : alloc.sync.Arc Kernel.flat.Image}
    {keyLen : Usize} (hK : ProvAt keyDec keyImage keyLen inp.env.name_keys.base)
    {SD : Type} {nameDec : Kernel.storage.Decoder SD (alloc.sync.Arc Str)} {nameImage : alloc.sync.Arc Kernel.flat.Image}
    {nameLen : Usize} (hN : ProvAt nameDec nameImage nameLen inp.env.names.base) :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools)
      (nh dh : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_names_loop wi si iter out inp pool nh dh = Result.ok s →
      ∀ out' pool' nh' dh', (s = Sum.inl (out', pool', nh', dh') ∨ s = Sum.inr (.Ok (nh', dh'), out', pool')) →
      SecFrame abs (· = Kernel.flat.NAMES.val - 1) out out' ∧ PoolExt pool pool' := by
  partial_induct Kernel.snapshot.encode.write_names_loop
  intro f ih iter out pool nh dh s h out' pool' nh' dh' hsel
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    rcases hsel with hsel | hsel
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl, -⟩ := hsel
      exact ⟨SecFrame.refl _ _, PoolExt.refl _⟩
    · cases hsel
  | some i =>
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    cases Result.ok_injective ha
    obtain ⟨⟨⟨rec, nhash, dhash⟩, c⟩, hu, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e =>
      simp only at h
      cases Result.ok_injective h
      rcases hsel with hsel | hsel
      · cases hsel
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at hsel
        exact absurd hsel.1 (by simp)
    | Ok u =>
      simp only at h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases u
      obtain ⟨hf, hp⟩ := ih _ _ _ _ _ _ h _ _ _ _ hsel
      obtain ⟨v, r', -, hcall, -, hr2⟩ := hlaw.2.2.1 keyDec keyImage keyLen wi si _ _ _ _ hK hu
      have hpool := names_outer_pool hlaw (c := (inp, i, pool)) hN hcall
      simp only at hr2 hpool
      refine ⟨(u32s_frame hs hw).same hf, ?_⟩
      rw [← hr2] at hpool
      exact hpool.trans hp

/-- The node closure of `write_nodes` only extends the pool it returns. -/
theorem nodes_closure_pool {c : Kernel.snapshot.encode.write_nodes.closure W} {n : Kernel.expr_ast.Node} {r}
    (h : Kernel.snapshot.encode.write_nodes.closure.Insts.CoreOpsFunctionFnOnceTupleShared4NodeTupleU32U32U32U32.call_once
      wi si c n = Result.ok r) : PoolExt c.2.2.2 r.2.2.2.2.2 := by
  obtain ⟨inp, i1, v, p⟩ := c
  unfold Kernel.snapshot.encode.write_nodes.closure.Insts.CoreOpsFunctionFnOnceTupleShared4NodeTupleU32U32U32U32.call_once at h
  cases n with
  | Free a =>
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact PoolExt.refl _
    · cases Result.ok_injective h
      exact PoolExt.refl _
  | Const a us =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact PoolExt.refl _
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, p1⟩, hw, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases Result.ok_injective h
      exact words_ext hw
  | Nat nn =>
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact bytes_ext hb
  | Str st =>
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact bytes_ext hb
  | _ =>
    cases Result.ok_injective h
    exact PoolExt.refl _

/-- `write_nodes`'s loop over a fresh image writes only the node sections and extends the pool. -/
theorem nodes_loop_frame (hs : SinkFollows wi si abs) (hlaw : UncachedReadLaw) {inp : Kernel.parse.Input}
    {ND : Type} {nodeDec : Kernel.storage.Decoder ND Kernel.expr_ast.Node}
    {nodeImage : alloc.sync.Arc Kernel.flat.Image} {nodeLen : Usize}
    (hP : ProvAt nodeDec nodeImage nodeLen inp.t.scope.nodes.base) :
    ∀ (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) (fnm : alloc.vec.Vec U32)
      (ns : Usize) (nec : U32) (ne : alloc.vec.Vec U32) (st : Kernel.scope_backend.Storage)
      (iter : core.ops.range.Range Usize) s,
      Kernel.snapshot.encode.write_nodes_loop1 wi si out inp none pool fnm ns nec ne st iter = Result.ok s →
      ∀ v out' pool', (s = Sum.inr (v, out', pool') ∨ s = Sum.inl (.Ok v, out', pool')) →
      SecFrame abs (fun j => j = Kernel.flat.NODES.val - 1 ∨ j = Kernel.flat.NODES_ESC.val - 1) out out' ∧
        PoolExt pool pool' := by
  partial_induct Kernel.snapshot.encode.write_nodes_loop1
  intro f ih out pool fnm ns nec ne st iter s h v out' pool' hsel
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    simp only [Std.bind_ok] at hs1
    obtain ⟨⟨r, out2⟩, hw, hs1⟩ := bind_eq_ok hs1
    simp only [uncurry_apply_pair] at hs1
    cases r with
    | Err e =>
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h
      cases Result.ok_injective h
      rcases hsel with hsel | hsel
      · cases hsel
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hsel
        exact absurd hsel.1 (by simp)
    | Ok u =>
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h
      cases Result.ok_injective h
      rcases hsel with hsel | hsel
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at hsel
        obtain ⟨-, rfl, rfl⟩ := hsel
        cases u
        exact ⟨(u32s_frame hs hw).mono fun j hj => Or.inr hj, PoolExt.refl _⟩
      · cases hsel
  | some i1 =>
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs2
    obtain ⟨⟨⟨tag, a, b, c⟩, c1, c2⟩, hu, hs1⟩ := bind_eq_ok hs1
    simp only [uncurry_apply_pair] at hs1
    obtain ⟨vv, r', -, hcall, -, -, hr2⟩ := hlaw.2.1 nodeDec nodeImage nodeLen wi si _ _ _ _ hP hu
    have hpool : PoolExt pool c2.2.2.2 := by
      have := nodes_closure_pool hcall
      simp only at hr2 this
      rw [hr2]; exact this
    obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
    have h3 : (∃ out1 rest, s3 = Sum.inl (out1, c2.2.2.2, rest) ∧
        SecFrame abs (· = Kernel.flat.NODES.val - 1) out out1) ∨ (∃ e rest, s3 = Sum.inr (.Err e, rest)) := by
      split at hs3
      · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r, out1⟩, hw, hs3⟩ := bind_eq_ok hs3
        simp only [uncurry_apply_pair] at hs3
        cases r with
        | Ok u =>
          simp only at hs3
          cases u
          exact Or.inl ⟨out1, _, (Result.ok_injective hs3).symm, u32s_frame hs hw⟩
        | Err e =>
          simp only at hs3
          exact Or.inr ⟨_, _, (Result.ok_injective hs3).symm⟩
      · iterate 7 obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r, out1⟩, hw, hs3⟩ := bind_eq_ok hs3
        simp only [uncurry_apply_pair] at hs3
        cases r with
        | Ok u =>
          simp only at hs3
          cases u
          exact Or.inl ⟨out1, _, (Result.ok_injective hs3).symm, u32s_frame hs hw⟩
        | Err e =>
          simp only at hs3
          exact Or.inr ⟨_, _, (Result.ok_injective hs3).symm⟩
    obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
    rcases h3 with ⟨out1, rest, rfl, hf⟩ | ⟨e, rest, rfl⟩
    · simp only [uncurry_apply_pair] at hs4
      cases Result.ok_injective hs4
      simp only at hs1
      cases Result.ok_injective hs1
      simp only [uncurry_apply_pair] at h
      obtain ⟨hf', hp'⟩ := ih _ _ _ _ _ _ _ _ _ h _ _ _ hsel
      exact ⟨(hf.mono fun j hj => Or.inl hj).same hf', hpool.trans hp'⟩
    · simp only at hs4
      cases Result.ok_injective hs4
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h
      cases Result.ok_injective h
      rcases hsel with hsel | hsel
      · cases hsel
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hsel
        exact absurd hsel.1 (by simp)

theorem table_loop_frame (hs : SinkFollows wi si abs) {wi1 : Kernel.core.io.write.Write W}
    {si1 : Kernel.core.io.seek.Seek W} :
    ∀ (back : Kernel.snapshot.encode.write_hints_fresh.closure_3 W → Usize) (out : Kernel.flat.writer.Writer W)
      (bl : Kernel.snapshot.encode.write_hints_fresh.closure_3 W) (buf : alloc.vec.Vec U32) (offset : U32)
      (iter : core.ops.range.Range U32) (val : U32) out' x,
      Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop wi si wi1 si1 back out bl buf
        offset iter = Result.ok (.Ok val, out', x) →
      SecFrame abs (· = Kernel.flat.HINT_TABLE.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop
  intro f ih back out bl buf offset iter val out' x h
  simp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok u =>
      simp only at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq] at hh
      obtain ⟨-, rfl, -⟩ := hh
      cases u
      exact u32s_frame hs hw
    | Err e =>
      simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some nk =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have h1 : (∃ out1 rest, s1 = Sum.inl (out1, rest) ∧
        SecFrame abs (· = Kernel.flat.HINT_TABLE.val - 1) out out1) ∨
        (∃ e rest, s1 = Sum.inr (.Err e, rest)) := by
      split at hs1
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          simp only at hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          cases u
          exact Or.inl ⟨out1, _, (Result.ok_injective hs1).symm, u32s_frame hs hw⟩
        | Err e =>
          simp only at hs1
          exact Or.inr ⟨_, _, (Result.ok_injective hs1).symm⟩
      · exact Or.inl ⟨out, _, (Result.ok_injective hs1).symm, SecFrame.refl _ _⟩
    rcases h1 with ⟨out1, rest, rfl, hf⟩ | ⟨e, rest, rfl⟩
    · simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      exact hf.same (ih _ _ _ _ _ _ _ _ _ h)
    · simp only [uncurry_apply_pair] at h
      exact absurd (Result.ok_injective h) (by simp)

theorem hints_loop_frame (hs : SinkFollows wi si abs) {tk : U32} {entries : alloc.vec.Vec (U32 × U64 × U32)} :
    ∀ (iter : core.slice.iter.Iter (U32 × U64 × U32)) (out : Kernel.flat.writer.Writer W)
      (buf : alloc.vec.Vec U32) out',
      Kernel.snapshot.encode.write_hints_fresh_loop1 wi si iter out tk entries buf = Result.ok (.Ok (), out') →
      SecFrame abs (fun j => j = Kernel.flat.HINTS.val - 1 ∨ j = Kernel.flat.HINT_TABLE.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.write_hints_fresh_loop1
  intro f ih iter out buf out' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have h1 : (∃ out1, s1 = Sum.inl out1 ∧ SecFrame abs (· = Kernel.flat.HINTS.val - 1) out out1) ∨
        (∃ e out1, s1 = Sum.inr (.Err e, out1)) := by
      split at hs1
      · exact Or.inl ⟨out, (Result.ok_injective hs1).symm, SecFrame.refl _ _⟩
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          cases u
          exact Or.inl ⟨out1, (Result.ok_injective hs1).symm, u32s_frame hs hw⟩
        | Err e => exact Or.inr ⟨e, out1, (Result.ok_injective hs1).symm⟩
    rcases h1 with ⟨out1, rfl, hf⟩ | ⟨e, out1, rfl⟩
    · simp only at h
      obtain ⟨⟨r, out2, ⟨ei, cx⟩⟩, ht, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
      | Ok val =>
        have hout : out2 = out' := by
          change (if ei = alloc.vec.Vec.len entries then
              (do
                let left_val ← lift (UScalar.cast .Usize val)
                if left_val = alloc.vec.Vec.len entries then Result.ok (core.result.Result.Ok (), out2)
                else do
                  let _ ← core.fmt.Arguments.from_str (toStr "hint directory total mismatch")
                  Result.fail Error.panic)
            else do
              let _ ← core.fmt.Arguments.from_str (toStr "a hinted node's key beyond the index")
              Result.fail Error.panic) = Result.ok (.Ok (), out') at h
          split at h
          · simp only [lift, Std.bind_ok] at h
            split at h
            · exact (Prod.mk.inj (Result.ok_injective h)).2
            · obtain ⟨_, -, h⟩ := bind_eq_ok h
              exact absurd h (by simp)
          · obtain ⟨_, -, h⟩ := bind_eq_ok h
            exact absurd h (by simp)
        subst hout
        unfold Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3 at ht
        simp only [uncurry_apply_pair] at ht
        obtain ⟨⟨r1, out3, bk⟩, hl, ht⟩ := bind_eq_ok ht
        simp only [uncurry_apply_pair] at ht
        have hh := Result.ok_injective ht
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, -⟩ := hh
        exact (hf.mono fun j hj => Or.inl hj).same
          ((table_loop_frame hs _ _ _ _ _ _ _ _ _ hl).mono fun j hj => Or.inr hj)
    · simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some t =>
    obtain ⟨t0, hash, id⟩ := t
    simp only [uncurry_apply_pair, lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Ok u =>
        simp only at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases u
        exact ((u32s_frame hs hw).mono fun j hj => Or.inl hj).same (ih _ _ _ _ h)
      | Err e =>
        simp only at h
        exact absurd (Result.ok_injective h) (by simp)
    · exact ih _ _ _ _ h

theorem levels_loop_err {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (lh : alloc.vec.Vec U32) v out',
      Kernel.snapshot.encode.write_levels_loop wi si iter out inp lh ≠ Result.ok (Sum.inr (.Ok v, out')) := by
  partial_induct Kernel.snapshot.encode.write_levels_loop
  intro f ih iter out lh v out' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none => exact absurd (Result.ok_injective h) (by simp)
  | some i1 =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
      simp only at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact ih _ _ _ _ _ h

theorem levels_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} {out out' : Kernel.flat.writer.Writer W}
    {v : alloc.vec.Vec U32}
    (h : Kernel.snapshot.encode.write_levels wi si out inp none = Result.ok (.Ok v, out')) :
    SecFrame abs (· = Kernel.flat.LEVELS.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_levels at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  simp only at hs0
  obtain ⟨lh, -, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inl p =>
    obtain ⟨out2, lh2⟩ := p
    simp only [uncurry_apply_pair] at h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨-, rfl⟩ := hh
    exact levels_loop_frame hs _ _ _ _ _ hs1
  | inr p =>
    simp only at h
    cases Result.ok_injective h
    exact absurd hs1 (levels_loop_err _ _ _ _ _)

theorem meta_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} {out out' : Kernel.flat.writer.Writer W}
    (h : Kernel.snapshot.encode.write_meta wi si out inp none = Result.ok (.Ok (), out')) :
    SecFrame abs (fun j => j = Kernel.flat.META.val - 1 ∨ j = Kernel.flat.META_ESC.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_meta at h
  simp only [Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  have hsel : s2 = Sum.inr (.Ok (), out') ∨ s2 = Sum.inl (.Ok (), out') := by
    cases s2 with
    | inl p => exact Or.inr (by rw [Result.ok_injective h])
    | inr p => exact Or.inl (by rw [Result.ok_injective h])
  exact meta_loop_frame hs _ _ _ _ _ _ _ hs2 _ hsel

theorem names_frame (hs : SinkFollows wi si abs) (hlaw : UncachedReadLaw) {inp : Kernel.parse.Input}
    {KD : Type} {keyDec : Kernel.storage.Decoder KD Kernel.env.NameKey} {keyImage : alloc.sync.Arc Kernel.flat.Image}
    {keyLen : Usize} (hK : ProvAt keyDec keyImage keyLen inp.env.name_keys.base)
    {SD : Type} {nameDec : Kernel.storage.Decoder SD (alloc.sync.Arc Str)} {nameImage : alloc.sync.Arc Kernel.flat.Image}
    {nameLen : Usize} (hN : ProvAt nameDec nameImage nameLen inp.env.names.base)
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {tn : Usize} {hh}
    (h : Kernel.snapshot.encode.write_names wi si out inp none pool tn = Result.ok (.Ok hh, out', pool')) :
    SecFrame abs (· = Kernel.flat.NAMES.val - 1) out out' ∧ PoolExt pool pool' := by
  unfold Kernel.snapshot.encode.write_names at h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  simp only at hs0
  obtain ⟨nameHashes, -, hs0⟩ := bind_eq_ok hs0
  obtain ⟨displayHashes, -, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨nh', dh'⟩ := hh
  have hsel : s1 = Sum.inl (out', pool', nh', dh') ∨ s1 = Sum.inr (.Ok (nh', dh'), out', pool') := by
    cases s1 with
    | inl p =>
      obtain ⟨o2, p2, n2, d2⟩ := p
      simp only [uncurry_apply_pair] at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hh
      exact Or.inl rfl
    | inr p => exact Or.inr (by rw [Result.ok_injective h])
  exact names_loop_frame hs hlaw hK hN _ _ _ _ _ _ hs1 _ _ _ _ hsel

theorem nodes_frame (hs : SinkFollows wi si abs) (hlaw : UncachedReadLaw) {inp : Kernel.parse.Input}
    {ND : Type} {nodeDec : Kernel.storage.Decoder ND Kernel.expr_ast.Node}
    {nodeImage : alloc.sync.Arc Kernel.flat.Image} {nodeLen : Usize}
    (hP : ProvAt nodeDec nodeImage nodeLen inp.t.scope.nodes.base)
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {v}
    (h : Kernel.snapshot.encode.write_nodes wi si out inp none pool = Result.ok (.Ok v, out', pool')) :
    SecFrame abs (fun j => j = Kernel.flat.NODES.val - 1 ∨ j = Kernel.flat.NODES_ESC.val - 1) out out' ∧
      PoolExt pool pool' := by
  unfold Kernel.snapshot.encode.write_nodes at h
  simp only [Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases Result.ok_injective hst
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  have hsel : s2 = Sum.inr (v, out', pool') ∨ s2 = Sum.inl (.Ok v, out', pool') := by
    cases s2 with
    | inl p => exact Or.inr (by rw [Result.ok_injective h])
    | inr p =>
      obtain ⟨v2, o2, p2⟩ := p
      simp only [uncurry_apply_pair] at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      exact Or.inl rfl
  exact nodes_loop_frame hs hlaw hP _ _ _ _ _ _ _ _ _ hs2 _ _ _ hsel

theorem hints_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} {nc mc tk : U32}
    {out out' : Kernel.flat.writer.Writer W}
    (h : Kernel.snapshot.encode.write_hints_fresh wi si out inp nc mc tk = Result.ok (.Ok (), out')) :
    SecFrame abs (fun j => j = Kernel.flat.HINTS.val - 1 ∨ j = Kernel.flat.HINT_TABLE.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_hints_fresh at h
  iterate 10 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact hints_loop_frame hs _ _ _ _ h

/-- `write_decls` over a fresh image: the visit `DeclVisitLaw` gives, run on a declaration index of
`tn` zeros from the pool and writer it is handed. -/
theorem decls_fresh (hvl : DeclVisitLaw) {inp : Kernel.parse.Input} {D : Type}
    {dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl)} {image : alloc.sync.Arc Kernel.flat.Image}
    {len : Usize} (hprov : MapProvAt dec image len inp.env.decls)
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {tn : Usize} {idx}
    (h : Kernel.snapshot.encode.write_decls wi si out inp none pool tn = Result.ok (.Ok idx, out', pool')) :
    ∃ (flat loc : List (U32 × alloc.sync.Arc Kernel.env.Decl)) (idx0 : alloc.vec.Vec U32)
      (cf : Kernel.snapshot.encode.write_decls.closure W),
      FlatVisited dec image inp.env.decls flat ∧ LocalEntries inp.env.decls loc ∧
      idx0.val = List.replicate tn.val 0#u32 ∧
      visitFold wi si ((flat ++ loc).mergeSort (fun a b => decide (a.1.val ≤ b.1.val)))
        (pool, 0#usize, idx0, out) = Result.ok (.Ok (), cf) ∧
      pool' = cf.1 ∧ out' = cf.2.2.2 ∧ idx = cf.2.2.1 := by
  unfold Kernel.snapshot.encode.write_decls at h
  obtain ⟨idx0, hidx0, h⟩ := bind_eq_ok h
  simp only at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective hm
  obtain ⟨⟨r, c, c0, c1, c2⟩, hv, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨flat, loc, cf, hfl, hloc, hfold, hp, hw, hi⟩ := hvl dec image len wi si _ _ _ _ _ _ _ hprov hv
  have hidx : idx0.val = List.replicate tn.val 0#u32 := by
    unfold alloc.vec.from_elem at hidx0
    obtain ⟨l, hl, hidx0⟩ := bind_eq_ok hidx0
    obtain ⟨l2, hl2, pl⟩ := spec_eq_ok (List.clone_spec (l := List.replicate tn.val 0#u32)
      (clone := core.clone.CloneU32.clone) (fun _ _ => rfl))
    rw [hl] at hl2
    cases Result.ok_injective hl2
    cases Result.ok_injective hidx0
    simp [pl.1]
  cases r with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u =>
    simp only at h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    cases u
    exact ⟨flat, loc, idx0, cf, hfl, hloc, hidx, hfold, hp, hw, hi rfl⟩

/-- Section `j` of a finished writer's stream is its view of section `j`. -/
theorem closedSecs_getD {done : List (List U8)} {cur : List U8} (hle : done.length ≤ 17)
    {j : Nat} (hj : j < 17) :
    (closedSecs done cur).getD j List.nil = secView done cur j := by
  unfold closedSecs openAt secView
  by_cases h1 : done.length + 1 < 18
  · rw [ite_eq_left h1]
    simp only
    by_cases hj1 : j < done.length
    · rw [dite_eq_left hj1, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_left hj1, List.getElem?_eq_getElem hj1]
      rfl
    · rw [dite_eq_right hj1]
      by_cases hj2 : j = done.length
      · subst hj2
        simp
      · rw [ite_eq_right hj2, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega)]
        simp only [List.singleton_append, List.getElem?_cons]
        rw [ite_eq_right (by omega)]
        simp only [List.getElem?_replicate]
        split <;> rfl
  · rw [ite_eq_right h1]
    have h17 : done.length = 17 := by omega
    simp only
    rw [dite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

end frames

end Leap.Image
