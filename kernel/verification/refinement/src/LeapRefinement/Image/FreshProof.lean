module

public import LeapRefinement.Image.FreshSpine
public import LeapRefinement.Image.VisitAgree
public import LeapRefinement.Image.VisitWrite

/-!
# The fresh branch of the encoder writes a stream whose catalogue is its input's

`fresh_writer` proves `FreshWriter`: the stream the fresh branch of `encode` writes loads, and its
mapped declaration lookup is the input's at every key.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint Leap.EndStatement


/-- The index slot of key `k` after the visit: its record number when an entry has key `k`. -/
theorem idxAfter_get {α : Type} : ∀ (es : List (U32 × α)) (l : List Nat) (w : Nat),
    (es.map (·.1.val)).Nodup → (∀ e ∈ es, e.1.val < l.length) → ∀ k,
      (idxAfter l w es)[k]? = match es.findIdx? (fun e => decide (e.1.val = k)) with
        | some j => some (w + j + 1)
        | none => l[k]?
  | [], l, w, _, _, k => by simp [idxAfter]
  | e :: es, l, w, hnd, hlt, k => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := idxAfter_get es (l.set e.1.val (w + 1)) (w + 1) hnd.2
      (fun e' he' => by simp only [List.length_set]; exact hlt e' (by simp [he'])) k
    simp only [idxAfter]
    rw [ih, List.findIdx?_cons]
    by_cases hk : e.1.val = k
    · have hnone : es.findIdx? (fun e => decide (e.1.val = k)) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        rw [decide_eq_false_iff_not]
        intro hxk
        exact hnd.1 (hk ▸ hxk ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [hnone]
      simp only [hk, decide_true, ↓reduceIte]
      rw [← hk, List.getElem?_set_self (hlt e (by simp))]
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hf : es.findIdx? (fun e => decide (e.1.val = k)) with
      | none => simp [List.getElem?_set_ne hk]
      | some j => simp; omega

theorem idxAfter_length {α : Type} : ∀ (es : List (U32 × α)) (l : List Nat) (w : Nat),
    (idxAfter l w es).length = l.length
  | [], _, _ => rfl
  | e :: es, l, w => by simp only [idxAfter]; rw [idxAfter_length]; simp

/-- `Pages::get` of a record of a sequence all of whose records decode. -/
theorem pageGet_of_all {α : Type} {decode : Nat → Option α} {len i : Nat} (hi : i < len)
    (hall : ∀ j, j < len → (decode j).isSome) : pageGet decode len i = decode i := by
  unfold pageGet
  rw [ite_eq_left hi]
  have : (List.range (min len (i / pageSize * pageSize + pageSize) - i / pageSize * pageSize)).all
      (fun k => (decode (i / pageSize * pageSize + k)).isSome) = true := by
    rw [List.all_eq_true]
    intro k hk
    simp only [List.mem_range] at hk
    exact hall _ (by omega)
  simp only [this, ↓reduceIte]

theorem flatten_record {α : Type} : ∀ (recs : List (List α)), (∀ r ∈ recs, r.length = 8) →
    ∀ i (hi : i < recs.length), (recs.flatten.drop (8 * i)).take 8 = recs[i]
  | [], _, i, hi => absurd hi (by simp)
  | r :: rs, h, 0, _ => by
    have hr := h r (by simp)
    simp [← hr]
  | r :: rs, h, i + 1, hi => by
    have hr := h r (by simp)
    have := flatten_record rs (fun x hx => h x (by simp [hx])) i (by simpa using hi)
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [show 8 * (i + 1) = r.length + 8 * i by omega, ← List.drop_drop, List.drop_left]
    exact this

theorem flatten_length8 {α : Type} : ∀ (recs : List (List α)), (∀ r ∈ recs, r.length = 8) →
    recs.flatten.length = 8 * recs.length
  | [], _ => rfl
  | r :: rs, h => by
    have hr := h r (by simp)
    have := flatten_length8 rs (fun x hx => h x (by simp [hx]))
    simp [hr, this]; omega

section spine
variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem secView_nil (j : Nat) : secView List.nil List.nil j = List.nil := by
  simp [secView]

/-- Views a frame keeps: outside `S`, the view after is the view before. -/
theorem frame_step {S : Nat → Prop} {x x' : Kernel.flat.writer.Writer W} (hf : SecFrame abs S x x')
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧ ∀ j, ¬ S j → secView done' cur' j = secView done cur j := by
  obtain ⟨d, c, h1, -, h2⟩ := hf done cur hx
  exact ⟨d, c, h1, h2⟩

/-- `FreshWriter` holds, conditional on the sink premise `SinkFollows`, with the input invariants
(`WriterInputOK` and the directory checks) as hypotheses whose producers are separate. -/
theorem fresh_writer : FreshWriter := by
  intro W wi si abs input source w0 w fp hs hfp hok hbase h hchk
  unfold Kernel.snapshot.encode.encode at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok x0 =>
  have hx0 := writer_new hs hr0
  try simp only at h
  obtain ⟨bimg, hb, h⟩ := bind_eq_ok h
  rw [hbase] at hb
  cases Result.ok_injective hb
  try simp only at h
  obtain ⟨pool0, hp0, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, x1⟩, h1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok fv =>
  try simp only at h
  obtain ⟨fnames, fbounds⟩ := fv
  try simp only at h
  obtain ⟨⟨r2, x2⟩, h2, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u2 =>
  try simp only at h
  obtain ⟨⟨r3, x3⟩, h3, h⟩ := bind_eq_ok h
  cases r3 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u3 =>
  try simp only at h
  obtain ⟨⟨r4, x4⟩, h4, h⟩ := bind_eq_ok h
  cases r4 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u4 =>
  try simp only at h
  obtain ⟨⟨r5, x5, pool1⟩, h5, h⟩ := bind_eq_ok h
  cases r5 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u5 =>
  try simp only at h
  obtain ⟨⟨r6, x6, pool2⟩, h6, h⟩ := bind_eq_ok h
  cases r6 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u6 =>
  try simp only at h
  obtain ⟨⟨r7, x7⟩, h7, h⟩ := bind_eq_ok h
  cases r7 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok lh =>
  try simp only at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨tn, htn, h⟩ := bind_eq_ok h
  obtain ⟨⟨r8, x8, pool3⟩, h8, h⟩ := bind_eq_ok h
  cases r8 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok hashes =>
  try simp only at h
  obtain ⟨nh, dh⟩ := hashes
  try simp only at h
  obtain ⟨⟨r9, x9, pool4⟩, h9, h⟩ := bind_eq_ok h
  cases r9 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok idx =>
  try simp only at h
  simp only [Std.bind_ok] at h
  obtain ⟨⟨r10, x10⟩, h10, h⟩ := bind_eq_ok h
  cases r10 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u10 =>
  try simp only at h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases Result.ok_injective hs2
  try simp only at h
  obtain ⟨⟨r11, x11⟩, h11, h⟩ := bind_eq_ok h
  cases r11 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u11 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nc, hnc, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
  obtain ⟨⟨r12, x12⟩, h12, hs5⟩ := bind_eq_ok hs5
  cases r12 with
  | Err e =>
    try simp only at hs5
    cases Result.ok_injective hs5
    try simp only at h
    exact absurd (Result.ok_injective h) (by simp)
  | Ok u12 =>
  try simp only at hs5
  cases Result.ok_injective hs5
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r13, x13⟩, h13, h⟩ := bind_eq_ok h
  cases r13 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u13 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r14, x14⟩, h14, h⟩ := bind_eq_ok h
  cases r14 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u14 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r15, x15⟩, h15, h⟩ := bind_eq_ok h
  cases r15 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u15 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r16, x16⟩, h16, h⟩ := bind_eq_ok h
  cases r16 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u16 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r17, x17⟩, h17, h⟩ := bind_eq_ok h
  cases r17 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u17 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r18, x18⟩, h18, h⟩ := bind_eq_ok h
  cases r18 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u18 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r19, x19⟩, h19, h⟩ := bind_eq_ok h
  cases r19 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u19 =>
  try simp only at h
  have hfin := h
  clear h
  -- the declaration visit
  obtain ⟨v, idx0, hv, hidx0, hloop⟩ := decls_fresh h9
  obtain ⟨hasc, hres, habs⟩ := sorted_sources_agrees input.env.decls v hok.flat hv
  have hkeys0 := decls_loop0_keys _ _ _ _ _ _ hloop
  simp only [hidx0, List.length_replicate] at hkeys0
  have htn32 : tn.val < 2 ^ 32 := by rw [← narrow_val hnc]; exact nc.bv.isLt
  have hvlen := ascending_length_le _ tn.val hasc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hkeys0 e he)
  simp only [List.length_map] at hvlen
  -- the writer's views, section by section
  obtain ⟨d1, c1, hx1, hv1⟩ := frame_step (write_packed_nodes_frame hs h1) hx0
  obtain ⟨d2, c2, hx2, hv2⟩ := frame_step (write_extra_frame hs h2) hx1
  obtain ⟨d3, c3, hx3, hv3⟩ := frame_step (write_level_args_frame hs h3) hx2
  obtain ⟨d4, c4, hx4, hv4⟩ := frame_step (write_wide_masks_frame hs h4) hx3
  obtain ⟨hf5, hpe5⟩ := write_nats_frame hs h5
  obtain ⟨d5, c5, hx5, hv5⟩ := frame_step hf5 hx4
  obtain ⟨hf6, hpe6⟩ := write_strs_frame hs h6
  obtain ⟨d6, c6, hx6, hv6⟩ := frame_step hf6 hx5
  obtain ⟨d7, c7, hx7, hv7⟩ := frame_step (write_levels_frame hs h7) hx6
  obtain ⟨hf8, hpe8⟩ := write_names_frame hs h8
  obtain ⟨d8, c8, hx8, hv8⟩ := frame_step hf8 hx7
  have hwr := decls_loop0_writes hs _ _ _ _ _ _ hloop
  simp only at hwr
  obtain ⟨es, recs, hS, hF, hext9, hidxA, hkeys, d9, c9, hx9, -, hv9⟩ :=
    hwr d8 c8 hx8 (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega)
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hx9 h10
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hx10 h11
  obtain ⟨d12, c12, hx12, hv12⟩ := frame_step (hints_frame hs h12) hx11
  obtain ⟨d13, c13, hx13, hv13⟩ := frame_step (u64s_frame hs h13) hx12
  obtain ⟨d14, c14, hx14, hv14⟩ := frame_step (u64s_frame hs h14) hx13
  obtain ⟨d15, c15, hx15, hv15⟩ := frame_step (u64s_frame hs h15) hx14
  obtain ⟨d16, c16, hx16, -, -, hv16⟩ := u32s_view hs hx15 h16
  obtain ⟨d17, c17, hx17, hv17⟩ := frame_step (u32s_frame hs h17) hx16
  obtain ⟨d18, c18, hx18, hv18⟩ := frame_step (u32s_frame hs h18) hx17
  obtain ⟨dF, cF, hxF, hvF⟩ := frame_step (put_frame hs h19) hx18
  have v8 : secView dF cF 8 = leBytes32 recs.flatten := by
    rw [hvF 8 (by simp [sec_BOOTSTRAP_val]), hv18 8 (by simp [sec_FREE_BOUNDS_val]), hv17 8 (by simp [sec_FREE_NAMES_val]), hv16 8, hv15 8 (by simp [sec_DISPLAY_TABLE_val]), hv14 8 (by simp [sec_NAME_TABLE_val]), hv13 8 (by simp [sec_LEVEL_TABLE_val]), hv12 8 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv11 8, hv10 8, hv9 8, hv8 8 (by simp [sec_NAMES_val]), hv7 8 (by simp [sec_LEVELS_val]), hv6 8 (by simp [sec_STRS_val]), hv5 8 (by simp [sec_NATS_val]), hv4 8 (by simp [sec_WIDE_MASKS_val]), hv3 8 (by simp [sec_LEVEL_ARGS_val]), hv2 8 (by simp [sec_EXTRA_val]), hv1 8 (by simp [sec_PACKED_NODES_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  have v9 : secView dF cF 9 = leBytes32 pool4.words.val := by
    rw [hvF 9 (by simp [sec_BOOTSTRAP_val]), hv18 9 (by simp [sec_FREE_BOUNDS_val]), hv17 9 (by simp [sec_FREE_NAMES_val]), hv16 9, hv15 9 (by simp [sec_DISPLAY_TABLE_val]), hv14 9 (by simp [sec_NAME_TABLE_val]), hv13 9 (by simp [sec_LEVEL_TABLE_val]), hv12 9 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv11 9, hv10 9, hv9 9, hv8 9 (by simp [sec_NAMES_val]), hv7 9 (by simp [sec_LEVELS_val]), hv6 9 (by simp [sec_STRS_val]), hv5 9 (by simp [sec_NATS_val]), hv4 9 (by simp [sec_WIDE_MASKS_val]), hv3 9 (by simp [sec_LEVEL_ARGS_val]), hv2 9 (by simp [sec_EXTRA_val]), hv1 9 (by simp [sec_PACKED_NODES_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  have v10 : secView dF cF 10 = pool4.bytes.val := by
    rw [hvF 10 (by simp [sec_BOOTSTRAP_val]), hv18 10 (by simp [sec_FREE_BOUNDS_val]), hv17 10 (by simp [sec_FREE_NAMES_val]), hv16 10, hv15 10 (by simp [sec_DISPLAY_TABLE_val]), hv14 10 (by simp [sec_NAME_TABLE_val]), hv13 10 (by simp [sec_LEVEL_TABLE_val]), hv12 10 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv11 10, hv10 10, hv9 10, hv8 10 (by simp [sec_NAMES_val]), hv7 10 (by simp [sec_LEVELS_val]), hv6 10 (by simp [sec_STRS_val]), hv5 10 (by simp [sec_NATS_val]), hv4 10 (by simp [sec_WIDE_MASKS_val]), hv3 10 (by simp [sec_LEVEL_ARGS_val]), hv2 10 (by simp [sec_EXTRA_val]), hv1 10 (by simp [sec_PACKED_NODES_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  have v16 : secView dF cF 16 = leBytes32 idx.val := by
    rw [hvF 16 (by simp [sec_BOOTSTRAP_val]), hv18 16 (by simp [sec_FREE_BOUNDS_val]), hv17 16 (by simp [sec_FREE_NAMES_val]), hv16 16, hv15 16 (by simp [sec_DISPLAY_TABLE_val]), hv14 16 (by simp [sec_NAME_TABLE_val]), hv13 16 (by simp [sec_LEVEL_TABLE_val]), hv12 16 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv11 16, hv10 16, hv9 16, hv8 16 (by simp [sec_NAMES_val]), hv7 16 (by simp [sec_LEVELS_val]), hv6 16 (by simp [sec_STRS_val]), hv5 16 (by simp [sec_NATS_val]), hv4 16 (by simp [sec_WIDE_MASKS_val]), hv3 16 (by simp [sec_LEVEL_ARGS_val]), hv2 16 (by simp [sec_EXTRA_val]), hv1 16 (by simp [sec_PACKED_NODES_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  -- the visited entries are the map's lookups, in ascending key order
  have hkeq : es.map (·.1) = v.val.map (·.1) := by
    suffices ∀ (l1 : List (U32 × Kernel.env.Decl)) (l2 : List (U32 × Kernel.storage.producer.SortedSource)),
        List.Forall₂ (fun e p => e.1 = p.1 ∧ SourceRead input.env.decls p.1 p.2 e.2) l1 l2 →
          l1.map (·.1) = l2.map (·.1) from this _ _ hS
    intro l1 l2 hl
    induction hl with
    | nil => rfl
    | cons he _ ih => simp [he.1, ih]
  have hasc' : (es.map fun e => e.1.val).Pairwise (· < ·) := by
    have : es.map (fun e => e.1.val) = v.val.map (fun e => e.1.val) := by
      rw [show (fun e : U32 × Kernel.env.Decl => e.1.val) = (fun k : U32 => k.val) ∘ Prod.fst from rfl,
        ← List.map_map, hkeq, List.map_map]
      rfl
    rw [this]; exact hasc
  have hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) := by
    intro k
    refine ⟨fun d hd => ?_, fun hn => habs k (fun s hs => ?_)⟩
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hjv : j < v.val.length := hF2.1 ▸ hj
      obtain ⟨hk1, er, a, her, ha, had⟩ := hF2.2 j hj hjv
      obtain ⟨er', d', her', ha', hl⟩ := hres v.val[j] (List.getElem_mem hjv)
      simp only [List.get_eq_getElem] at hk1 her ha had
      rw [hjd] at hk1 had
      simp only at hk1 had
      rw [her] at her'
      cases Result.ok_injective her'
      rw [ha] at ha'
      cases Result.ok_injective ha'
      rw [hk1]
      rw [← had]
      exact hl
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hs
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hje : j < es.length := hF2.1.symm ▸ hj
      have hk1 := (hF2.2 j hje hj).1
      simp only [List.get_eq_getElem] at hk1
      rw [hjd] at hk1
      simp only at hk1
      exact hn es[j].2 (by rw [← hk1]; exact List.getElem_mem hje)
  have hkeys' : ∀ e ∈ es, e.1.val < tn.val := by
    intro e he
    have := hkeys e he
    simpa [hidx0] using this
  -- the stream and its directory
  obtain ⟨hw, h20, -, hm⟩ := writer_finish_ok hs hxF hfp hfin
  have hb : (abs w).bytes = streamOf fp source (u64of input.count.val) (closedSecs dF cF) := by
    rw [hw]; rfl
  have hcv : (u64of input.count.val).val = input.count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le input.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [h])))
  have hchk' := hchk (u64of input.count.val) (closedSecs dF cF) h20 hb
  rw [hcv] at hchk'
  obtain ⟨-, hload⟩ := writer_stream_loads hs hxF hfp hfin hchk'
  refine ⟨_, hload, ?_⟩
  -- the catalogue at every key
  rw [hb]
  have hmax : (streamOf fp source (u64of input.count.val) (closedSecs dF cF)).length ≤ Usize.max := by
    have hiu : Isize.max.toNat ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    rw [streamOf_length _ _ _ _ h20]; exact hm.trans hiu
  have hsec : ∀ j, j < 20 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  have hsD : (closedSecs dF cF).getD (DECLS - 1) List.nil = leBytes32 recs.flatten := by
    rw [show DECLS - 1 = 8 from rfl, hsec 8 (by decide), v8]
  have hsW : (closedSecs dF cF).getD (WORDS - 1) List.nil = leBytes32 pool4.words.val := by
    rw [show WORDS - 1 = 9 from rfl, hsec 9 (by decide), v9]
  have hsB : (closedSecs dF cF).getD (BYTES - 1) List.nil = pool4.bytes.val := by
    rw [show BYTES - 1 = 10 from rfl, hsec 10 (by decide), v10]
  have hsI : (closedSecs dF cF).getD (DECL_INDEX - 1) List.nil = leBytes32 idx.val := by
    rw [show DECL_INDEX - 1 = 16 from rfl, hsec 16 (by decide), v16]
  have hdd : streamDir (u64of input.count.val).val (closedSecs dF cF) = streamDir input.count.val (closedSecs dF cF) := by
    rw [hcv]
  have hrl : recs.length = es.length := hF.length_eq
  have hall : ∀ i (hi : i < recs.length), (recs[i]).length = 8 ∧ RecReads pool4 es[i].1 es[i].2 recs[i] := by
    intro i hi
    exact (List.forall₂_iff_get.mp hF).2 i hi (by omega)
  have hl8 : ∀ r ∈ recs, r.length = 8 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hall i hi).1
  have hflen := flatten_length8 recs hl8
  -- the pool sits in the stream's pools at base zero
  have hb0 : pool4.words_base.val = 0 ∧ pool4.bytes_base.val = 0 := by
    unfold Kernel.snapshot.encode.Pools.new at hp0
    cases Result.ok_injective hp0
    have e := ((hpe5.trans hpe6).trans hpe8).trans hext9
    exact ⟨by rw [e.1]; rfl, by rw [e.2.1]; rfl⟩
  have hreads : PoolReads (bytesOfL (streamOf fp source (u64of input.count.val) (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) (wordsN pool4.words.val) (bytesN pool4.bytes.val) := by
    rw [← hdd]; exact stream_poolReads h20 hmax hsW hsB
  have hin : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool4 :=
    ⟨by rw [hb0.1]; simp, by rw [hb0.2]; simp, by rw [hb0.1]; exact Nat.zero_le _, by rw [hb0.2]; exact Nat.zero_le _⟩
  -- the declaration records
  have hdivD : (leBytes32 recs.flatten).length % widths.getD (DECLS - 1) 0 = 0 := by
    rw [leBytes32_length, hflen]; simp [DECLS, widths]; omega
  have hrec : ∀ i (hi : i < recs.length), record (bytesOfL (streamOf fp source (u64of input.count.val)
      (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) DECLS 8 i =
      some (wordsN recs[i]) := by
    intro i hi
    unfold record
    rw [← hdd, u32Slice_sec h20 hmax (by decide) (by decide) hsD hdivD (by rw [hflen]; omega), Nat.mul_comm,
      flatten_record recs hl8 i hi]
  have hdecode : ∀ i (hi : i < es.length), ∃ row, decodeDecl (bytesOfL (streamOf fp source
      (u64of input.count.val) (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) i =
      some (es[i].1.val, row) ∧ declK row = some { es[i].2 with «name» := es[i].1 } :=
    fun i hi => (hall i (by omega)).2 _ _ _ _ i hreads hin (hrec i (by omega))
  -- the directory's counts
  have hcD : (streamDir input.count.val (closedSecs dF cF)).countOf DECLS = es.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsD, leBytes32_length, hflen, ← hrl]
    simp [DECLS, widths]; omega
  rw [show ((0#usize : Usize).val) = 0 from rfl] at hidxA
  have hidxlen : idx.val.length = tn.val := by
    have := congrArg List.length hidxA
    simp only [wordsN, List.length_map, idxAfter_length] at this
    rw [this, hidx0, List.length_replicate]
  have hdivI : (leBytes32 idx.val).length % widths.getD (DECL_INDEX - 1) 0 = 0 := by
    rw [leBytes32_length]; simp [DECL_INDEX, widths]
  have hcI : (streamDir input.count.val (closedSecs dF cF)).countOf DECL_INDEX = tn.val := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsI, leBytes32_length, hidxlen]
    simp [DECL_INDEX, widths]
  have hslot : ∀ k (hk : k < tn.val), u32At (bytesOfL (streamOf fp source (u64of input.count.val) (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) DECL_INDEX k = some (idx.val[k]'(by omega)).val :=
    fun k hk => by rw [← hdd]; exact u32At_sec h20 hmax (by decide) (by decide) hsI hdivI (by omega)
  have hnd : (es.map (·.1.val)).Nodup := hasc'.imp Nat.ne_of_lt
  have hslotv : ∀ k (hk : k < tn.val), (idx.val[k]'(by omega)).val =
      match es.findIdx? (fun e => decide (e.1.val = k)) with
      | some j => 0 + j + 1
      | none => 0 := by
    intro k hk
    have e1 : (wordsN idx.val)[k]? = some (idx.val[k]'(by omega)).val := by
      simp [wordsN, List.getElem?_eq_getElem (show k < idx.val.length by omega)]
    rw [hidxA, idxAfter_get es _ 0 hnd (fun e he => by
      simp only [wordsN, hidx0, List.length_map, List.length_replicate]; exact hkeys' e he) k] at e1
    cases hf : es.findIdx? (fun e => decide (e.1.val = k)) with
    | some j => rw [hf] at e1; simpa using e1.symm
    | none =>
      rw [hf] at e1
      simp [wordsN, hidx0, hk] at e1
      change _ = 0
      exact e1
  -- the mapped lookup at every key
  refine ⟨trivial, fun k => ?_⟩
  change observe _ = mappedBase _ _ k
  unfold mappedBase baseDecl
  rw [hcI]
  by_cases hk : k.val < tn.val
  · rw [ite_eq_left hk, hslot k.val hk, hslotv k.val hk]
    cases hf : es.findIdx? (fun e => decide (e.1.val = k.val)) with
    | none =>
      simp only
      have hn : ∀ d, (k, d) ∉ es := by
        intro d hd
        rw [List.findIdx?_eq_none_iff] at hf
        have := hf _ hd
        simp at this
      exact observe_absent.mpr ((hlook k).2 hn)
    | some j =>
      simp only [Nat.zero_add]
      obtain ⟨hj, hjk, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hkj : es[j].1.val = k.val := by simpa using hjk
      rw [hcD, pageGet_of_all hj (fun i hi => by
        obtain ⟨row, hr, -⟩ := hdecode i hi
        rw [hr]; rfl)]
      obtain ⟨row, hr, hdk⟩ := hdecode j hj
      rw [hr]
      simp only [hkj, ↓reduceIte, hdk]
      have hek : es[j].1 = k := UScalar.eq_of_val_eq hkj
      have hlk := (hlook k).1 es[j].2 (by rw [← hek]; exact List.getElem_mem hj)
      have hname := hok.keyName k es[j].2 hlk
      rw [observe_present.mpr hlk, hek]
      congr 1
      cases hd : es[j].2
      simp only [hd] at hname
      simp [hname]
  · rw [ite_eq_right hk]
    have hn : ∀ d, (k, d) ∉ es := fun d hd => hk (hkeys' _ hd)
    exact observe_absent.mpr ((hlook k).2 hn)
end spine

end Leap.Image
