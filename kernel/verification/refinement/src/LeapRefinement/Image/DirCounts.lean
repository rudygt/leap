module

public import LeapRefinement.Image.FreshSpine
public import LeapRefinement.Image.TableCapacity
public import LeapRefinement.Models.Host
public import LeapRefinement.Image.WriterSource

/-!
# The directory checks of the fresh branch's stream

`EncodeDirChecks` is the statement that the fresh branch's stream passes the loader's directory
checks (`FreshWriter`'s `hchk`), for an input whose four counted arenas have lengths within `usize`.

Each loop of the fresh branch appends a fixed number of bytes per record to its section and
leaves the others: twelve per level (`levels_loop_count`), thirty-two per name (`names_loop_count`),
twelve per node with three words per escaping node at the end (`nodes_loop_count`), and one word
per hint key with the final offset at the end (`hint_table_loop_count`). A table over `n` hashes has
at least sixteen slots, a power of two, at most half full (`table_capacity`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

def EncodeDirChecks : Prop :=
  ∀ {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) (abs : W → FileSink)
    (input : Kernel.parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    SinkFollows wi si abs → UncachedReadLaw → DeclVisitLaw →
    _root_.flat.fingerprint = Result.ok fp → WriterInputOK input → ArenaFamilies input →
    Kernel.snapshot.encode.shared_base_image input = Result.ok none →
    Kernel.snapshot.encode.encode wi si input (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    Leap.EndStatement.arenaLen input.t.scope.nodes ≤ Usize.max →
    Leap.EndStatement.arenaLen input.t.scope.meta ≤ Usize.max →
    Leap.EndStatement.arenaLen input.t.u.levels ≤ Usize.max →
    Leap.EndStatement.arenaLen input.env.names ≤ Usize.max →
    Leap.EndStatement.arenaLen input.t.scope.meta = Leap.EndStatement.arenaLen input.t.scope.nodes →
    0 < Leap.EndStatement.arenaLen input.t.u.levels → 0 < Leap.EndStatement.arenaLen input.env.names →
    ∀ (c : U64) secs, secs.length = 17 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)

variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem array3_slice_length (a : Array U32 3#usize) : (Array.to_slice a).val.length = 3 := by
  simp [Array.to_slice]

theorem levels_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (lh : alloc.vec.Vec U32) out' lh'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_levels_loop wi si iter out inp lh = Result.ok (Sum.inl (out', lh')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧ lh'.val.length = lh.val.length ∧
        (∀ j, j ≠ Kernel.flat.LEVELS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.LEVELS.val - 1)).length =
          (secView done cur (Kernel.flat.LEVELS.val - 1)).length + 12 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_levels_loop
  intro f ih iter out lh out' lh' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    have hh := Result.ok_injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, rfl, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨lvl, -, h⟩ := bind_eq_ok h
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
      simp only at h
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨y, bk⟩, hix, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, hl2, ho2, hn2⟩ := ih _ _ _ _ _ _ _ hx1 h
      obtain ⟨-, hback⟩ := vec_index_mut_spec hix
      refine ⟨d2, c2, hx2, by rw [hl2, hback, List.length_set], fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array3_slice_length a, hst, hen]
      omega

theorem array8_slice_length (a : Array U32 8#usize) : (Array.to_slice a).val.length = 8 := by
  simp [Array.to_slice]

theorem names_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools)
      (nh dh : alloc.vec.Vec U32) out' pool' nh' dh' (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      ∀ s, Kernel.snapshot.encode.write_names_loop wi si iter out inp pool nh dh = Result.ok s →
      (s = Sum.inl (out', pool', nh', dh') ∨ s = Sum.inr (.Ok (nh', dh'), out', pool')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧ nh'.val.length = nh.val.length ∧ dh'.val.length = dh.val.length ∧
        (∀ j, j ≠ Kernel.flat.NAMES.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.NAMES.val - 1)).length =
          (secView done cur (Kernel.flat.NAMES.val - 1)).length + 32 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_names_loop
  intro f ih iter out pool nh dh out' pool' nh' dh' done cur hx s h hsel
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    rcases hsel with hsel | hsel
    swap; · cases hsel
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hsel
    obtain ⟨rfl, -, rfl, rfl⟩ := hsel
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, rfl, rfl, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨rec, nhash, dhash⟩, c⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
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
      obtain ⟨⟨y1, bk1⟩, hix1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨y2, bk2⟩, hix2, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, hl2, hl3, ho2, hn2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ hx1 _ h hsel
      obtain ⟨-, hb1⟩ := vec_index_mut_spec hix1
      obtain ⟨-, hb2⟩ := vec_index_mut_spec hix2
      refine ⟨d2, c2, hx2, by rw [hl2, hb1, List.length_set], by rw [hl3, hb2, List.length_set],
        fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array8_slice_length, hst, hen]
      omega

/-- The node loop of the fresh branch: twelve bytes per node to the node section, and at its end
the escape records, three words per escaping node, to the escape section. -/
theorem nodes_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) (fnm : alloc.vec.Vec U32)
      (ns : Usize) (nec : U32) (ne : alloc.vec.Vec U32) (st : Kernel.scope_backend.Storage)
      (iter : core.ops.range.Range Usize) v out' pool' (done : List (List U8)) (cur : List U8),
      WriterAt abs out done cur → ∀ s,
      Kernel.snapshot.encode.write_nodes_loop1 wi si out inp none pool fnm ns nec ne st iter = Result.ok s →
      (s = Sum.inr (v, out', pool') ∨ s = Sum.inl (.Ok v, out', pool')) →
      ∃ done' cur' escs, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.NODES.val - 1 → j ≠ Kernel.flat.NODES_ESC.val - 1 →
          secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.NODES.val - 1)).length =
          (secView done cur (Kernel.flat.NODES.val - 1)).length + 12 * (iter.end.val - iter.start.val) ∧
        secView done' cur' (Kernel.flat.NODES_ESC.val - 1) =
          secView done cur (Kernel.flat.NODES_ESC.val - 1) ++ leBytes32 (ne.val ++ escs) ∧
        escs.length ≤ 3 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_nodes_loop1
  intro f ih out pool fnm ns nec ne st iter v out' pool' done cur hx s h hsel
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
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
      swap; · cases hsel
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hsel
      obtain ⟨-, rfl, -⟩ := hsel
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      refine ⟨d1, c1, [], hx1, fun j h1 h2 => by rw [hv1 j, ite_eq_right h2], ?_, ?_, by simp⟩
      · rw [hv1, ite_eq_right (by simp [sec_NODES_val, sec_NODES_ESC_val])]; omega
      · rw [hv1, ite_eq_left rfl]; simp [alloc.vec.Vec.deref, Slice.from_val]
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨⟨tag, a, b, c⟩, c1, c2⟩, -, hs1⟩ := bind_eq_ok hs1
    simp only [uncurry_apply_pair] at hs1
    obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
    have h3 : (∃ out1 rest d1 c1' added, s3 = Sum.inl (out1, rest) ∧ WriterAt abs out1 d1 c1' ∧
        (∀ j, j ≠ Kernel.flat.NODES.val - 1 → secView d1 c1' j = secView done cur j) ∧
        (secView d1 c1' (Kernel.flat.NODES.val - 1)).length = (secView done cur (Kernel.flat.NODES.val - 1)).length + 12 ∧
        rest.2.2.2.1.val = ne.val ++ added ∧ added.length ≤ 3 ∧ rest.2.2.2.2 = iter1) ∨
        (∃ e rest, s3 = Sum.inr (.Err e, rest)) := by
      simp only [lift, Std.bind_ok] at hs3
      split at hs3
      · obtain ⟨⟨r, out1⟩, hw, hs3⟩ := bind_eq_ok hs3
        simp only [uncurry_apply_pair] at hs3
        cases r with
        | Ok u =>
          simp only at hs3
          cases u
          obtain ⟨d1, c1', hx1, -, -, hv1⟩ := u32s_view hs hx hw
          refine Or.inl ⟨out1, _, d1, c1', [], (Result.ok_injective hs3).symm, hx1,
            fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, by simp, by simp, rfl⟩
          rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array3_slice_length]
        | Err e =>
          simp only at hs3
          exact Or.inr ⟨_, _, (Result.ok_injective hs3).symm⟩
      · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨ne1, hne1, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r, out1⟩, hw, hs3⟩ := bind_eq_ok hs3
        simp only [uncurry_apply_pair] at hs3
        cases r with
        | Ok u =>
          simp only at hs3
          cases u
          obtain ⟨d1, c1', hx1, -, -, hv1⟩ := u32s_view hs hx hw
          have hne := Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) hne1
          refine Or.inl ⟨out1, _, d1, c1', [a, b, c], (Result.ok_injective hs3).symm, hx1,
            fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, ?_, by simp, rfl⟩
          · rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array3_slice_length]
          · rw [hne]; simp [Array.to_slice, Array.make]
        | Err e =>
          simp only at hs3
          exact Or.inr ⟨_, _, (Result.ok_injective hs3).symm⟩
    obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
    rcases h3 with ⟨out1, rest, d1, c1', added, rfl, hx1, ho1, hn1, hne1, hadd, hit⟩ | ⟨e, rest, rfl⟩
    · obtain ⟨o1, o2, o3, o4, o5⟩ := rest
      simp only [uncurry_apply_pair] at hs4
      cases Result.ok_injective hs4
      simp only at hs1
      cases Result.ok_injective hs1
      simp only [uncurry_apply_pair] at h
      simp only at hit hne1
      rw [← hit] at hst hen
      obtain ⟨d2, c2', escs, hx2, ho2, hn2, he2, hl2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ hx1 _ h hsel
      refine ⟨d2, c2', added ++ escs, hx2, fun j h1 h2 => by rw [ho2 j h1 h2, ho1 j h1], ?_, ?_, ?_⟩
      · rw [hn2, hn1, hst, hen]; omega
      · rw [he2, hne1, ho1 _ (by simp [sec_NODES_val, sec_NODES_ESC_val]), List.append_assoc]
      · rw [List.length_append, hst, hen] at *; omega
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

/-- The hint-table loop writes, after the buffered words, one offset per key and then the final
offset, which it returns. -/
theorem hint_table_loop_count (hs : SinkFollows wi si abs) {wi1 : Kernel.core.io.write.Write W}
    {si1 : Kernel.core.io.seek.Seek W} :
    ∀ (back : Kernel.snapshot.encode.write_hints_fresh.closure_3 W → Usize) (out : Kernel.flat.writer.Writer W)
      (bl : Kernel.snapshot.encode.write_hints_fresh.closure_3 W) (buf : alloc.vec.Vec U32) (offset : U32)
      (iter : core.ops.range.Range U32) (val : U32) out' x (done : List (List U8)) (cur : List U8),
      WriterAt abs out done cur →
      Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop wi si wi1 si1 back out bl buf
        offset iter = Result.ok (.Ok val, out', x) →
      ∃ done' cur' ws, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.HINT_TABLE.val - 1 → secView done' cur' j = secView done cur j) ∧
        secView done' cur' (Kernel.flat.HINT_TABLE.val - 1) =
          secView done cur (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 (buf.val ++ ws ++ [val]) ∧
        ws.length = iter.end.val - iter.start.val := by
  partial_induct Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop
  intro f ih back out bl buf offset iter val out' x done cur hx h
  simp only at h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_u32_spec hnx
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    obtain ⟨buf1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok u =>
      simp only at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
      obtain ⟨rfl, rfl, -⟩ := hh
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      refine ⟨d1, c1, [], hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, by simp; omega⟩
      rw [hv1, ite_eq_left rfl]
      simp [alloc.vec.Vec.deref, Slice.from_val, Leap.Refinement.Models.vec_push_val hb1]
    | Err e =>
      simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some nk =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨buf1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have h1 : (∃ out1 buf2 d1 c1, s1 = Sum.inl (out1, buf2, iter1) ∧ WriterAt abs out1 d1 c1 ∧
        (∀ j, j ≠ Kernel.flat.HINT_TABLE.val - 1 → secView d1 c1 j = secView done cur j) ∧
        secView d1 c1 (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf2.val =
          secView done cur (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf1.val) ∨
        (∃ e rest, s1 = Sum.inr (.Err e, rest)) := by
      split at hs1
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          simp only at hs1
          obtain ⟨buf2, hb2, hs1⟩ := bind_eq_ok hs1
          cases u
          obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
          simp only [alloc.vec.Vec.clear] at hb2
          cases Result.ok_injective hb2
          refine Or.inl ⟨out1, _, d1, c1, (Result.ok_injective hs1).symm, hx1,
            fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
          rw [hv1, ite_eq_left rfl]
          simp [alloc.vec.Vec.deref, Slice.from_val, leBytes32]
        | Err e =>
          simp only at hs1
          exact Or.inr ⟨_, _, (Result.ok_injective hs1).symm⟩
      · exact Or.inl ⟨out, _, done, cur, (Result.ok_injective hs1).symm, hx, fun _ _ => rfl, rfl⟩
    rcases h1 with ⟨out1, buf2, d1, c1, rfl, hx1, ho1, hv1⟩ | ⟨e, rest, rfl⟩
    · simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨offset1, -, h⟩ := bind_eq_ok h
      obtain ⟨d2, c2, ws, hx2, ho2, hv2, hl2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ hx1 h
      refine ⟨d2, c2, offset :: ws, hx2, fun j hj => by rw [ho2 j hj, ho1 j hj], ?_, ?_⟩
      · have key := hv1
        rw [Leap.Refinement.Models.vec_push_val hb1] at key
        rw [hv2]
        calc _ = (secView d1 c1 (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf2.val) ++ leBytes32 (ws ++ [val]) := by
              simp [leBytes32_append, List.append_assoc]
          _ = _ := by rw [key]; simp [leBytes32]
      · rw [List.length_cons, hl2, hst, hen]; omega
    · simp only at h
      exact absurd (Result.ok_injective h) (by simp)

theorem u64s_view (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U64} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧
      ∀ j, secView done' cur' j = if j = id.val - 1 then secView done cur j ++ leBytes64 words.val else secView done cur j := by
  obtain ⟨hge, -, hx'⟩ := writer_u64s hs hx h
  exact ⟨_, _, hx', fun j => secView_put hge j⟩

theorem meta_esc_bit : Kernel.snapshot.decode.META_ESC_BIT = Result.ok 2147483648#u32 := by
  unfold Kernel.snapshot.decode.META_ESC_BIT
  rfl

theorem array1_slice_length (a : Array U32 1#usize) : (Array.to_slice a).val.length = 1 := by
  simp [Array.to_slice]

theorem array3_u64_slice_length (a : Array U64 3#usize) : (Array.to_slice a).val.length = 3 := by
  simp [Array.to_slice]

/-- The metadata loop of the fresh branch: four bytes per record to the metadata section, and at
its end the escape records, three `u64` words per escaping record, to the escape section; the
escape count stays below the guard. -/
theorem meta_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (out : Kernel.flat.writer.Writer W) (ms : Usize) (cnt : U32) (esc : alloc.vec.Vec U64)
      (st : Kernel.scope_backend.Storage) (iter : core.ops.range.Range Usize) out'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      cnt.val ≤ 2 ^ 31 - 1 → ∀ s,
      Kernel.snapshot.encode.write_meta_loop wi si out inp none ms cnt esc st iter = Result.ok s →
      (s = Sum.inr (.Ok (), out') ∨ s = Sum.inl (.Ok (), out')) →
      ∃ done' cur' escs k, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.META.val - 1 → j ≠ Kernel.flat.META_ESC.val - 1 →
          secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.META.val - 1)).length =
          (secView done cur (Kernel.flat.META.val - 1)).length + 4 * (iter.end.val - iter.start.val) ∧
        secView done' cur' (Kernel.flat.META_ESC.val - 1) =
          secView done cur (Kernel.flat.META_ESC.val - 1) ++ leBytes64 (esc.val ++ escs) ∧
        escs.length = 3 * k ∧ k ≤ iter.end.val - iter.start.val ∧ cnt.val + k ≤ 2 ^ 31 - 1 := by
  partial_induct Kernel.snapshot.encode.write_meta_loop
  intro f ih out ms cnt esc st iter out' done cur hx hcnt s h hsel
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    simp only [Std.bind_ok] at hs1
    obtain ⟨⟨r, out2⟩, hw, hs1⟩ := bind_eq_ok hs1
    simp only [uncurry_apply_pair] at hs1
    cases Result.ok_injective hs1
    simp only at h
    cases Result.ok_injective h
    rcases hsel with hsel | hsel
    swap; · cases hsel
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    obtain ⟨d1, c1, hx1, hv1⟩ := u64s_view hs hx hw
    refine ⟨d1, c1, [], 0, hx1, fun j h1 h2 => by rw [hv1 j, ite_eq_right h2], ?_, ?_, rfl, by omega, by omega⟩
    · rw [hv1, ite_eq_right (by simp [sec_META_val, sec_META_ESC_val])]; omega
    · rw [hv1, ite_eq_left rfl]; simp [alloc.vec.Vec.deref, Slice.from_val]
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨s2, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨m, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨loose, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨mask, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
    simp only [lift, Std.bind_ok] at hs3
    -- the record: inline, escaping, or an error
    have h3 : (∃ out1 d1 c1, s3 = Sum.inr (Sum.inl (out1, cnt, esc, iter1)) ∧ WriterAt abs out1 d1 c1 ∧
        (∀ j, j ≠ Kernel.flat.META.val - 1 → secView d1 c1 j = secView done cur j) ∧
        (secView d1 c1 (Kernel.flat.META.val - 1)).length = (secView done cur (Kernel.flat.META.val - 1)).length + 4) ∨
        s3 = Sum.inl iter1 ∨ (∃ r out1, s3 = Sum.inr (Sum.inr (r, out1)) ∧ r ≠ .Ok ()) := by
      split at hs3
      · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        split at hs3
        · split at hs3
          · obtain ⟨⟨r, out1⟩, hw, hs3⟩ := bind_eq_ok hs3
            simp only [uncurry_apply_pair] at hs3
            cases r with
            | Ok u =>
              simp only at hs3
              cases u
              obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
              refine Or.inl ⟨out1, d1, c1, (Result.ok_injective hs3).symm, hx1,
                fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
              rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array1_slice_length]
            | Err e =>
              simp only at hs3
              exact Or.inr (Or.inr ⟨_, _, (Result.ok_injective hs3).symm, by simp⟩)
          · exact Or.inr (Or.inl (Result.ok_injective hs3).symm)
        · exact Or.inr (Or.inl (Result.ok_injective hs3).symm)
      · exact Or.inr (Or.inl (Result.ok_injective hs3).symm)
    obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
    have h4 : (∃ out1 cnt1 esc1 d1 c1 added k1, s4 = Sum.inl (out1, cnt1, esc1, iter1) ∧ WriterAt abs out1 d1 c1 ∧
        (∀ j, j ≠ Kernel.flat.META.val - 1 → secView d1 c1 j = secView done cur j) ∧
        (secView d1 c1 (Kernel.flat.META.val - 1)).length = (secView done cur (Kernel.flat.META.val - 1)).length + 4 ∧
        esc1.val = esc.val ++ added ∧ added.length = 3 * k1 ∧ k1 ≤ 1 ∧ cnt1.val = cnt.val + k1 ∧
        cnt1.val ≤ 2 ^ 31 - 1) ∨ (∃ p, s4 = Sum.inr p ∧ p.1 ≠ .Ok ()) := by
      rcases h3 with ⟨out1, d1, c1, rfl, hx1, ho1, hn1⟩ | rfl | ⟨r, out1, rfl, hr⟩
      · simp only at hs4
        cases Result.ok_injective hs4
        exact Or.inl ⟨out1, cnt, esc, d1, c1, [], 0, rfl, hx1, ho1, hn1, by simp, rfl, Nat.zero_le _, by simp, hcnt⟩
      · simp only [meta_esc_bit, Std.bind_ok, lift, massert] at hs4
        split at hs4
        · rename_i hg
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨⟨r1, out1⟩, hw, hs4⟩ := bind_eq_ok hs4
          cases r1 with
          | Ok u =>
            obtain ⟨esc1, he1, hs4⟩ := bind_eq_ok hs4
            cases Result.ok_injective hs4
            cases u
            obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
            have hesc := Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) he1
            have hgv : cnt.val < 2 ^ 31 - 1 := by
              have := hg
              simp only [UScalar.lt_equiv] at this
              have h31 : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by rfl
              rw [h31] at this
              omega
            have hw1 : (cnt.wrapping_add 1#u32).val = cnt.val + 1 := by
              rw [U32.wrapping_add_val_eq, show (1#u32 : U32).val = 1 from rfl]
              exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
            refine Or.inl ⟨out1, _, esc1, d1, c1, _, 1, rfl, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_,
              hesc, by rw [array3_u64_slice_length], le_refl _, hw1, by rw [hw1]; omega⟩
            rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array1_slice_length]
          | Err e =>
            exact Or.inr ⟨_, (Result.ok_injective hs4).symm, by simp⟩
        · simp at hs4
      · simp only at hs4
        cases Result.ok_injective hs4
        exact Or.inr ⟨_, rfl, hr⟩
    obtain ⟨s5, hs5, hs1⟩ := bind_eq_ok hs1
    rcases h4 with ⟨out1, cnt1, esc1, d1, c1, added, k1, rfl, hx1, ho1, hn1, he1, hl1, hk1, hc1, hcb⟩ | ⟨p, rfl, hp⟩
    · simp only at hs5
      cases Result.ok_injective hs5
      simp only at hs1
      cases Result.ok_injective hs1
      simp only [uncurry_apply_pair] at h
      obtain ⟨d2, c2, escs, k, hx2, ho2, hn2, he2, hl2, hk2, hc2⟩ := ih _ _ _ _ _ _ _ _ _ hx1 hcb _ h hsel
      refine ⟨d2, c2, added ++ escs, k1 + k, hx2, fun j h1 h2 => by rw [ho2 j h1 h2, ho1 j h1], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hn2, hn1, hst, hen]; omega
      · rw [he2, he1, ho1 _ (by simp [sec_META_val, sec_META_ESC_val]), List.append_assoc]
      · rw [List.length_append, hl1, hl2]; ring
      · rw [hst, hen] at hk2; omega
      · omega
    · simp only at hs5
      cases Result.ok_injective hs5
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h
      cases Result.ok_injective h
      rcases hsel with hsel | hsel
      · cases hsel
      · simp only [Sum.inl.injEq] at hsel
        exact absurd (congrArg Prod.fst hsel) hp

/-- `write_nodes` of a fresh image: twelve bytes per node to the node section, and the escape
records, three words per escaping node, to the escape section. -/
theorem nodes_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {v}
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_nodes wi si out inp none pool = Result.ok (.Ok v, out', pool')) :
    ∃ n done' cur' escs, Kernel.verified_arena.Arena.len inp.t.scope.nodes = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.NODES.val - 1 → j ≠ Kernel.flat.NODES_ESC.val - 1 →
        secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.NODES.val - 1)).length =
        (secView done cur (Kernel.flat.NODES.val - 1)).length + 12 * n.val ∧
      secView done' cur' (Kernel.flat.NODES_ESC.val - 1) = secView done cur (Kernel.flat.NODES_ESC.val - 1) ++ leBytes32 escs ∧
      escs.length ≤ 3 * n.val := by
  unfold Kernel.snapshot.encode.write_nodes at h
  simp only [Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases Result.ok_injective hst
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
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
  obtain ⟨d1, c1, escs, hx1, ho1, hn1, he1, hl1⟩ := nodes_loop_count hs _ _ _ _ _ _ _ _ _ _ _ _ _ hx _ hs2 hsel
  refine ⟨n, d1, c1, escs, ?_, hx1, ho1, ?_, ?_, ?_⟩
  · exact hn
  · rw [hn1]; simp
  · rw [he1]; simp [alloc.vec.Vec.new]
  · simpa using hl1

/-- `write_meta` of a fresh image: four bytes per record to the metadata section, and the escape
records, three `u64` words each and fewer than `2^31`, to the escape section. -/
theorem meta_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_meta wi si out inp none = Result.ok (.Ok (), out')) :
    ∃ n done' cur' escs k, Kernel.verified_arena.Arena.len inp.t.scope.meta = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.META.val - 1 → j ≠ Kernel.flat.META_ESC.val - 1 →
        secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.META.val - 1)).length =
        (secView done cur (Kernel.flat.META.val - 1)).length + 4 * n.val ∧
      secView done' cur' (Kernel.flat.META_ESC.val - 1) = secView done cur (Kernel.flat.META_ESC.val - 1) ++ leBytes64 escs ∧
      escs.length = 3 * k ∧ k ≤ n.val ∧ k ≤ 2 ^ 31 - 1 := by
  unfold Kernel.snapshot.encode.write_meta at h
  simp only [Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases Result.ok_injective hst
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  have hsel : s2 = Sum.inr (.Ok (), out') ∨ s2 = Sum.inl (.Ok (), out') := by
    cases s2 with
    | inl p => exact Or.inr (by rw [Result.ok_injective h])
    | inr p => exact Or.inl (by rw [Result.ok_injective h])
  obtain ⟨d1, c1, escs, k, hx1, ho1, hn1, he1, hl1, hk1, hc1⟩ :=
    meta_loop_count hs _ _ _ _ _ _ _ _ _ hx (by simp) _ hs2 hsel
  refine ⟨n, d1, c1, escs, k, hn, hx1, ho1, ?_, ?_, hl1, by simpa using hk1, by simpa using hc1⟩
  · rw [hn1]; simp
  · rw [he1]; simp [alloc.vec.Vec.new]

/-- `write_levels` of a fresh image: twelve bytes per level, and one hash per level. -/
theorem levels_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {v : alloc.vec.Vec U32} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_levels wi si out inp none = Result.ok (.Ok v, out')) :
    ∃ n done' cur', Kernel.verified_arena.Arena.len inp.t.u.levels = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.LEVELS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.LEVELS.val - 1)).length =
        (secView done cur (Kernel.flat.LEVELS.val - 1)).length + 12 * n.val ∧
      v.val.length = n.val := by
  unfold Kernel.snapshot.encode.write_levels at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  simp only at hs0
  obtain ⟨lh, hlh, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inl p =>
    obtain ⟨out2, lh2⟩ := p
    simp only [uncurry_apply_pair] at h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    obtain ⟨d1, c1, hx1, hl1, ho1, hn1⟩ := levels_loop_count hs _ _ _ _ _ _ _ hx hs1
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 n rfl
    rw [hlh, WP.spec_ok] at hsp
    refine ⟨n, d1, c1, hn, hx1, ho1, ?_, ?_⟩
    · rw [hn1]; simp
    · rw [hl1, hsp.1, List.length_replicate]
  | inr p =>
    simp only at h
    cases Result.ok_injective h
    exact absurd hs1 (levels_loop_err _ _ _ _ _)

/-- `write_names` of a fresh image over `tn` names: thirty-two bytes per name, and one name hash
and one display hash per name. -/
theorem names_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {tn : Usize}
    {nh dh : alloc.vec.Vec U32} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_names wi si out inp none pool tn = Result.ok (.Ok (nh, dh), out', pool')) :
    ∃ done' cur', WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.NAMES.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.NAMES.val - 1)).length =
        (secView done cur (Kernel.flat.NAMES.val - 1)).length + 32 * tn.val ∧
      nh.val.length = tn.val ∧ dh.val.length = tn.val := by
  unfold Kernel.snapshot.encode.write_names at h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  simp only at hs0
  obtain ⟨v, hv, hs0⟩ := bind_eq_ok hs0
  obtain ⟨v1, hv1, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have hsel : s1 = Sum.inl (out', pool', nh, dh) ∨ s1 = Sum.inr (.Ok (nh, dh), out', pool') := by
    cases s1 with
    | inl p =>
      obtain ⟨o2, p2, n2, d2⟩ := p
      simp only [uncurry_apply_pair] at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hh
      exact Or.inl rfl
    | inr p => exact Or.inr (by rw [Result.ok_injective h])
  obtain ⟨d1, c1, hx1, hl1, hl2, ho1, hn1⟩ := names_loop_count hs _ _ _ _ _ _ _ _ _ _ _ hx _ hs1 hsel
  have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
  rw [hv, WP.spec_ok] at hsp
  have hsp1 := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
  rw [hv1, WP.spec_ok] at hsp1
  refine ⟨d1, c1, hx1, ho1, ?_, ?_, ?_⟩
  · rw [hn1]; simp
  · rw [hl1, hsp.1, List.length_replicate]
  · rw [hl2, hsp1.1, List.length_replicate]

end Leap.Image
