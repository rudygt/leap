import Layered.Terms.Flush
import Layered.Check.EnvTransaction

/-! `Storage::rewind` and `Universes::rewind` (`verified_level_store::rewind`): what a successful rewind
leaves in each field of the store. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models Layered.Check

namespace Layered.Terms

private theorem cell_of_lt_rw {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hw : ArenaWF a) {i : Nat} (hi : i < arenaLen a) : ∃ x, arenaCell a i = some x :=
  hw.cells i hi

private theorem pair_index_rw {a : Std.Array U32 2#usize} {i : Usize} (hi : i.val < 2) :
    Std.Array.index_usize a i = .ok (a.val.getD i.val 0#u32) := by
  have hl : a.val.length = 2 := a.property
  unfold Std.Array.index_usize
  have hx : a[i]? = some (a.val[i.val]'(by omega)) := by
    show a.val[i.val]? = _
    exact List.getElem?_eq_getElem (by omega)
  rw [hx]
  simp [List.getD, List.getElem?_eq_getElem (show i.val < a.val.length by omega)]

/-- A successful `Arena::drain_from` keeps the first `n` cells of an in-memory arena; its
`Arc::get_mut` is discharged by `Layered.Check.arcGetMutLaw`. -/
theorem arena_drain_vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α} (hwf : ArenaWF a)
    (h : verified_arena.Arena.drain_from a n = .ok (some rem, a')) :
    ArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hbd := hwf.bounded
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hvl := Leap.Refinement.Terms.arenaVals_length hwf
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    have hsub : (n.wrapping_sub a.base.len).val = n.val - a.base.len.val :=
      Leap.Refinement.Models.uscalar_wrapping_sub_val n a.base.len hge'
    obtain ⟨⟨v, v1⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨-, ha'⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold alloc.vec.Vec.split_off at hsp
    split at hsp
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
      have hbase : a'.base = a.base := by rw [← ha']
      have ht : a'.tail.val = a.tail.val.take (n.val - a.base.len.val) := by
        rw [← ha']; simp [hsub]
      have hlen : arenaLen a' = min n.val (arenaLen a) := by
        show a'.base.len.val + a'.tail.val.length = _
        rw [hbase, ht, List.length_take]
        omega
      obtain ⟨hw', hv'⟩ := Layered.Check.arena_wf_of_cells hwf (by rw [hbase]; exact hwf.base) (by omega)
        (Layered.Check.arena_tail_cut_cells hwf hbase ht)
      exact ⟨hw', by rw [hv', Layered.Check.take_min_len _ _ _ (by rw [hvl]; exact hlen)]⟩
    · simp at hsp
  · rename_i hlt
    have hlt' : n.val < a.base.len.val := by simpa [GE.ge, UScalar.le_equiv] using hlt
    split at h
    · cases Result.ok_injective h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.is_empty] at hb1
      cases Result.ok_injective hb1
      split at h
      · rename_i hemp
        have htail : a.tail.val = [] := List.isEmpty_iff.mp hemp
        split at h
        · cases Result.ok_injective h
        · obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok arcGetMutLaw.base hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          split at h
          · rename_i hb2t
            subst hb2t
            obtain ⟨⟨v, base1⟩, hsp, h⟩ := bind_eq_ok h
            obtain ⟨-, ha'⟩ := Prod.mk.inj (Result.ok_injective h)
            have hbase' : a'.base = base1 := by rw [← ha', hback]
            have ht' : a'.tail.val = [] := by rw [← ha']; exact htail
            obtain ⟨hl', hshape⟩ := Layered.Check.base_cut_shape (b' := base1) hb2 (by omega) ⟨fun hf => by
                simp only [storage.Base.split_off, hf] at hsp
                obtain ⟨⟨r, v'⟩, hvs, hsp⟩ := bind_eq_ok hsp
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
                unfold alloc.vec.Vec.split_off at hvs
                split at hvs
                · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hvs)
                  exact ⟨by simp, rfl, by simp only; omega⟩
                · simp at hvs,
              fun fl hf i hi => by
                simp only [storage.Base.split_off, hf, bind_ok, lift, hi, core.option.Option.expect,
                  ofOption] at hsp
                obtain ⟨⟨r, v'⟩, hvs, hsp⟩ := bind_eq_ok hsp
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
                unfold alloc.vec.Vec.split_off at hvs
                split at hvs
                · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hvs)
                  exact ⟨rfl, _, rfl, by simp, by simp only; omega⟩
                · simp at hvs⟩
            rw [← hbase'] at hl' hshape
            obtain ⟨hb', hc⟩ := Layered.Check.arena_base_cut_cells hwf htail ht' (by omega) hl' hshape
            have hlen : arenaLen a' = n.val := by
              show a'.base.len.val + a'.tail.val.length = _
              rw [hl', ht']; rfl
            obtain ⟨hw', hv'⟩ := Layered.Check.arena_wf_of_cells hwf hb' (by omega) hc
            exact ⟨hw', by rw [hv', hlen]⟩
          · cases (Prod.mk.inj (Result.ok_injective h)).1
      · cases Result.ok_injective h

/-- The binary search of `Storage::free_bounds_prefix_below` over the sorted base table. -/
theorem prefix_below_loop_spec {s : scope_backend.Storage} (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b) (limit : Usize) :
    ∀ (n : Nat) (lo hi : Usize), hi.val - lo.val ≤ n → lo.val ≤ hi.val → hi.val ≤ arenaLen s.free_bounds →
      (∀ i a, i < lo.val → arenaCell s.free_bounds i = some a → boundId a < limit.val) →
      (∀ i a, hi.val ≤ i → arenaCell s.free_bounds i = some a → limit.val ≤ boundId a) →
      ∃ k : Usize, scope_backend.Storage.free_bounds_prefix_below_loop s limit lo hi = .ok k ∧
        (∀ i a, i < k.val → arenaCell s.free_bounds i = some a → boundId a < limit.val) ∧
        (∀ i a, k.val ≤ i → arenaCell s.free_bounds i = some a → limit.val ≤ boundId a) := by
  have hmaxlen := hw.bounded
  intro n
  induction n with
  | zero =>
    intro lo hi hn hlh hhi hlo hhi'
    refine ⟨lo, ?_, hlo, fun i a hi2 ha => hhi' i a (by omega) ha⟩
    rw [scope_backend.Storage.free_bounds_prefix_below_loop]
    have hnlt : ¬ lo < hi := fun h => by have : lo.val < hi.val := h; omega
    simp only [hnlt, ↓reduceIte]
  | succ n ih =>
    intro lo hi hn hlh hhi hlo hhi'
    rw [scope_backend.Storage.free_bounds_prefix_below_loop]
    by_cases hlt : lo < hi
    · have hltv : lo.val < hi.val := hlt
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      have hsub : (Usize.wrapping_sub hi lo).val = hi.val - lo.val :=
        uscalar_wrapping_sub_val hi lo (by omega)
      obtain ⟨q, hq, hqv, -⟩ := UScalar.div_bv_spec (Usize.wrapping_sub hi lo) (y := 2#usize) (by simp)
      rw [hq, bind_ok]
      have hq2 : q.val = (hi.val - lo.val) / 2 := by rw [hqv, hsub]; rfl
      have hmid : (Usize.wrapping_add lo q).val = lo.val + (hi.val - lo.val) / 2 := by
        rw [usize_wrapping_add_val _ _ (by have := hi.hBounds; scalar_tac), hq2]
      obtain ⟨b, hb⟩ := cell_of_lt_rw hw (show lo.val + (hi.val - lo.val) / 2 < arenaLen s.free_bounds by omega)
      erw [arena_index_of_cell hw (show arenaCell s.free_bounds (Usize.wrapping_add lo q).val = some b by
        rw [hmid]; exact hb), bind_ok]
      rw [pair_index_rw (show (0#usize : Usize).val < 2 by decide), bind_ok]
      by_cases hc : UScalar.cast .Usize (b.val.getD (0#usize : Usize).val 0#u32) < limit
      · rw [if_pos hc]
        have hcv : boundId b < limit.val := by
          have h1 : (UScalar.cast .Usize (b.val.getD 0 0#u32)).val < limit.val := (UScalar.lt_equiv _ _).mp hc
          rw [cast_usize_val] at h1
          exact h1
        have hval1 : (Usize.wrapping_add (Usize.wrapping_add lo q) 1#usize).val =
            lo.val + (hi.val - lo.val) / 2 + 1 := by
          rw [usize_wrapping_add_val _ _ (by rw [hmid]; simp; omega), hmid]; rfl
        exact ih _ _ (by rw [hval1]; omega) (by rw [hval1]; omega) hhi
          (fun i a hi2 ha => by
            rw [hval1] at hi2
            rcases Nat.lt_or_ge i lo.val with h1 | h1
            · exact hlo i a h1 ha
            · rcases Nat.lt_or_eq_of_le (show i ≤ lo.val + (hi.val - lo.val) / 2 by omega) with h2 | h2
              · have := hsorted _ _ _ _ h2 ha hb; omega
              · subst h2; rw [hb] at ha; cases ha; exact hcv) hhi'
      · rw [if_neg hc]
        have hcv : limit.val ≤ boundId b := by
          have h1 : ¬ (UScalar.cast .Usize (b.val.getD 0 0#u32)).val < limit.val :=
            fun h => hc ((UScalar.lt_equiv _ _).mpr h)
          rw [cast_usize_val] at h1
          unfold boundId
          omega
        exact ih _ _ (by rw [hmid]; omega) (by rw [hmid]; omega) (by rw [hmid]; omega) hlo
          (fun i a hi2 ha => by
            rw [hmid] at hi2
            rcases Nat.lt_or_eq_of_le hi2 with h2 | h2
            · have := hsorted _ _ _ _ h2 hb ha; omega
            · subst h2; rw [hb] at ha; cases ha; exact hcv)
    · simp only [hlt, ↓reduceIte]
      have : hi.val ≤ lo.val := Nat.le_of_not_lt (fun h => hlt h)
      exact ⟨lo, rfl, hlo, fun i a hi2 ha => hhi' i a (by omega) ha⟩

/-- `Storage::free_bounds_prefix_below` splits the sorted base table at `limit`. -/
theorem prefix_below_spec {s : scope_backend.Storage} (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b) {limit k : Usize}
    (h : scope_backend.Storage.free_bounds_prefix_below s limit = .ok k) :
    (∀ i a, i < k.val → arenaCell s.free_bounds i = some a → boundId a < limit.val) ∧
    (∀ i a, k.val ≤ i → arenaCell s.free_bounds i = some a → limit.val ≤ boundId a) := by
  unfold scope_backend.Storage.free_bounds_prefix_below at h
  obtain ⟨hi, hhi, h⟩ := bind_eq_ok h
  have hlen := arena_len_of_bounded hw.bounded hhi
  obtain ⟨k', hk', h1, h2⟩ := prefix_below_loop_spec hw hsorted limit hi.val 0#usize hi (by simp) (by simp)
    (by omega) (fun i a h _ => by simp at h) (fun i a h ha => absurd (ArenaWF.some_lt hw ha) (by omega))
  rw [hk'] at h
  cases Result.ok_injective h
  exact ⟨h1, h2⟩

/-- What a successful `Storage::rewind` to `cp` leaves: every node arena truncated to its checkpoint
length, the base free-bound table cut at the first handle at or above `cp.packed`, the free-name cache
restricted below `cp.packed`, the other caches released, the values cleared, and the dense tail either
emptied or cut at `cp.packed`. -/
theorem storage_rewind_post {s s' : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint}
    (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b)
    (h : scope_backend.Storage.rewind s cp = .ok (true, s')) :
    ∃ keep : Usize,
      (∀ i a, i < keep.val → arenaCell s.free_bounds i = some a → boundId a < cp.packed.val) ∧
      (∀ i a, keep.val ≤ i → arenaCell s.free_bounds i = some a → cp.packed.val ≤ boundId a) ∧
      verified_arena.Arena.truncate s.packed cp.packed = .ok (true, s'.packed) ∧
      verified_arena.Arena.truncate s.extra cp.extra = .ok (true, s'.extra) ∧
      verified_arena.Arena.truncate s.level_args cp.level_args = .ok (true, s'.level_args) ∧
      verified_arena.Arena.truncate s.wide_masks cp.wide_masks = .ok (true, s'.wide_masks) ∧
      verified_arena.Arena.truncate s.nats cp.nats = .ok (true, s'.nats) ∧
      verified_arena.Arena.truncate s.strs cp.strs = .ok (true, s'.strs) ∧
      verified_arena.Arena.truncate s.free_bounds keep = .ok (true, s'.free_bounds) ∧
      verified_cache.Cache.retain_below s.free_names cp.packed = .ok s'.free_names ∧
      verified_cache.Cache.release s.subst_cache = .ok s'.subst_cache ∧
      verified_cache.Cache.release s.abstract_cache = .ok s'.abstract_cache ∧
      verified_cache.Cache.release s.block_cache = .ok s'.block_cache ∧
      s'.values.val = [] ∧ s'.base_len = s.base_len ∧
      ((s'.free_tail.val = [] ∧ (cp.packed.val ≤ s.free_tail_base.val ∨ cp.packed = s.base_len)) ∨
        (s.free_tail_base.val < cp.packed.val ∧ s'.free_tail_base = s.free_tail_base ∧
          s'.free_tail.val = s.free_tail.val.take (cp.packed.val - s.free_tail_base.val))) := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨keep, hkeep, h⟩ := bind_eq_ok h
  obtain ⟨hk1, hk2⟩ := prefix_below_spec (s := { s with subst_cache := c, abstract_cache := c1, block_cache := c2, values := v }) hw hsorted hkeep
  obtain ⟨ct0, _, h⟩ := bind_eq_ok h
  cases ct0
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct1, _, h⟩ := bind_eq_ok h
  cases ct1
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct2, _, h⟩ := bind_eq_ok h
  cases ct2
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct3, _, h⟩ := bind_eq_ok h
  cases ct3
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct4, _, h⟩ := bind_eq_ok h
  cases ct4
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct5, _, h⟩ := bind_eq_ok h
  cases ct5
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct6, _, h⟩ := bind_eq_ok h
  cases ct6
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨sres, hsres, h⟩ := bind_eq_ok h
  rcases sres with _ | p
  · try dsimp only at h
    obtain ⟨⟨b7, th⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s1r, hs1r, h⟩ := bind_eq_ok h
    rcases s1r with th1 | p
    · try dsimp only at h
      obtain ⟨⟨v1, ib⟩, htl, h⟩ := bind_eq_ok h
      obtain ⟨⟨b8, a⟩, ha, h⟩ := bind_eq_ok h
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, ok1⟩, hif, h⟩ := bind_eq_ok h
      obtain ⟨c3, hc3, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases b8
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi0, y0⟩, hy0, hif⟩ := bind_eq_ok hif
      try simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi0
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi1, y1⟩, hy1, hif⟩ := bind_eq_ok hif
      try simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi1
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi2, y2⟩, hy2, hif⟩ := bind_eq_ok hif
      try simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi2
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi3, y3⟩, hy3, hif⟩ := bind_eq_ok hif
      try simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi3
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi4, y4⟩, hy4, hif⟩ := bind_eq_ok hif
      try simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi4
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨okb, y5⟩, hy5, hif⟩ := bind_eq_ok hif
      obtain ⟨e1, hq⟩ := Prod.mk.inj (Result.ok_injective hif)
      obtain ⟨e2, hq⟩ := Prod.mk.inj hq
      obtain ⟨e3, hq⟩ := Prod.mk.inj hq
      obtain ⟨e4, hq⟩ := Prod.mk.inj hq
      obtain ⟨e5, hq⟩ := Prod.mk.inj hq
      obtain ⟨e6, e7⟩ := Prod.mk.inj hq
      subst e1 e2 e3 e4 e5 e6 e7
      split at htl
      · rename_i hle
        obtain ⟨v2, hv2, htl⟩ := bind_eq_ok htl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htl)
        have hle' : cp.packed.val ≤ s.free_tail_base.val := by simpa [UScalar.le_equiv] using hle
        refine ⟨keep, hk1, hk2, ha, hy0, hy1, hy2, hy3, hy4, hy5, hc3, hc, hc1, hc2, ?_, rfl, Or.inl ⟨by rw [← (Result.ok_injective hv2 : alloc.vec.Vec.new U32 = v2)]; rfl, Or.inl hle'⟩⟩
        rw [← (Result.ok_injective hv : alloc.vec.Vec.new U32 = v)]
        rfl
      · rename_i hgt
        have hgt' : s.free_tail_base.val < cp.packed.val := by
          have : ¬ cp.packed.val ≤ s.free_tail_base.val := fun h0 => hgt (by simpa [UScalar.le_equiv] using h0)
          omega
        simp only [lift, bind_ok] at htl
        obtain ⟨v2, hv2, htl⟩ := bind_eq_ok htl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htl)
        have hsub : (Usize.wrapping_sub cp.packed s.free_tail_base).val = cp.packed.val - s.free_tail_base.val :=
          uscalar_wrapping_sub_val _ _ (by omega)
        refine ⟨keep, hk1, hk2, ha, hy0, hy1, hy2, hy3, hy4, hy5, hc3, hc, hc1, hc2, ?_, rfl, Or.inr ⟨hgt', rfl, by rw [← (Result.ok_injective hv2)]; simp [hsub]⟩⟩
        rw [← (Result.ok_injective hv : alloc.vec.Vec.new U32 = v)]
        rfl
    · split at hs1r
      · cases Result.ok_injective hs1r
      · obtain ⟨_, _, hs1r⟩ := bind_eq_ok hs1r
        obtain ⟨s2, _, hs1r⟩ := bind_eq_ok hs1r
        rcases s2 with s3 | s3
        · have e := Result.ok_injective hs1r
          injection e with e
          subst e
          cases (Prod.mk.inj (Result.ok_injective h)).1
        · cases Result.ok_injective hs1r
  · have hp := Result.ok_injective h
    subst hp
    split at hsres
    · obtain ⟨s1x, hs1x, hsres⟩ := bind_eq_ok hsres
      rcases s1x with _ | q
      · cases Result.ok_injective hsres
      · have hq := Result.ok_injective hsres
        injection hq with hq
        subst hq
        split at hs1x
        · rename_i hcpeq
          obtain ⟨ib, _, hs1x⟩ := bind_eq_ok hs1x
          split at hs1x
          · obtain ⟨v1, hv1, hs1x⟩ := bind_eq_ok hs1x
            obtain ⟨⟨b7, a⟩, ha, hs1x⟩ := bind_eq_ok hs1x
            obtain ⟨⟨a1, a2, a3, a4, a5, a6, ok1⟩, hif, hs1x⟩ := bind_eq_ok hs1x
            obtain ⟨i1, _, hs1x⟩ := bind_eq_ok hs1x
            obtain ⟨i2, _, hs1x⟩ := bind_eq_ok hs1x
            obtain ⟨c3, hc3, hs1x⟩ := bind_eq_ok hs1x
            have hfin := Result.ok_injective hs1x
            injection hfin with hfin
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfin
            cases b7
            case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
            simp only [↓reduceIte] at hif
            obtain ⟨⟨bi0, y0⟩, hy0, hif⟩ := bind_eq_ok hif
            try simp only [Aeneas.Std.uncurry_apply_pair] at hif
            cases bi0
            case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
            simp only [↓reduceIte] at hif
            obtain ⟨⟨bi1, y1⟩, hy1, hif⟩ := bind_eq_ok hif
            try simp only [Aeneas.Std.uncurry_apply_pair] at hif
            cases bi1
            case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
            simp only [↓reduceIte] at hif
            obtain ⟨⟨bi2, y2⟩, hy2, hif⟩ := bind_eq_ok hif
            try simp only [Aeneas.Std.uncurry_apply_pair] at hif
            cases bi2
            case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
            simp only [↓reduceIte] at hif
            obtain ⟨⟨bi3, y3⟩, hy3, hif⟩ := bind_eq_ok hif
            try simp only [Aeneas.Std.uncurry_apply_pair] at hif
            cases bi3
            case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
            simp only [↓reduceIte] at hif
            obtain ⟨⟨bi4, y4⟩, hy4, hif⟩ := bind_eq_ok hif
            try simp only [Aeneas.Std.uncurry_apply_pair] at hif
            cases bi4
            case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
            simp only [↓reduceIte] at hif
            obtain ⟨⟨okb, y5⟩, hy5, hif⟩ := bind_eq_ok hif
            obtain ⟨e1, hq⟩ := Prod.mk.inj (Result.ok_injective hif)
            obtain ⟨e2, hq⟩ := Prod.mk.inj hq
            obtain ⟨e3, hq⟩ := Prod.mk.inj hq
            obtain ⟨e4, hq⟩ := Prod.mk.inj hq
            obtain ⟨e5, hq⟩ := Prod.mk.inj hq
            obtain ⟨e6, e7⟩ := Prod.mk.inj hq
            subst e1 e2 e3 e4 e5 e6 e7
            refine ⟨keep, hk1, hk2, ha, hy0, hy1, hy2, hy3, hy4, hy5, hc3, hc, hc1, hc2, ?_, rfl, Or.inl ⟨by rw [← (Result.ok_injective hv1 : alloc.vec.Vec.new U32 = v1)]; rfl, Or.inr hcpeq⟩⟩
            rw [← (Result.ok_injective hv : alloc.vec.Vec.new U32 = v)]
            rfl
          · cases Result.ok_injective hs1x
        · cases Result.ok_injective hs1x
    · cases Result.ok_injective hsres

end Layered.Terms
