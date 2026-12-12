module

public import LeapRefinement.Terms.Arena
public import LeapRefinement.Host.Transfer.PageCache

/-!
# Arenas in memory or over a mapped prefix

`arenaCell` reads an arena through the extracted `Arena.try_get`, which serves a materialised value
or decodes a paged prefix of a mapped image. `ArenaWF` is the well-formedness that holds for both
representations: every cell below the arena's length reads, none past it, and a mapped base decodes
its prefix consistently. `arenaVals` lists the cells in order; for an in-memory arena it is the
base's values followed by the tail.
-/

@[expose] public section

namespace Leap.Refinement.Terms

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models

/-- A page cache whose reads below its length return the image's records: laid out as `Cache::new` lays it out,
every record below its length decodes, the end of every page below it is representable, and, when it holds a
record, `decoded_bytes` returns on slices of decoded records (the cache counts decoded bytes when it caches a page). -/
structure PagesReadOK {T : Type} (inst : storage.PageRecord T) (pg : storage.page_cache.Pages T) : Prop where
  layout : Leap.Host.CacheLayoutOK pg.cache
  decodes : ∀ i : Usize, i.val < pg.cache.len.val → ∃ v, inst.decode pg.cache.image i = .ok v
  pageEnd : ∀ i : Usize, i.val < pg.cache.len.val → (i.val / 64) * 64 + 64 ≤ Usize.max
  bytes : 0 < pg.cache.len.val → ∀ s : Slice T, (∀ x ∈ s.val, ∃ idx, inst.decode pg.cache.image idx = .ok x) →
    ∃ n, inst.decoded_bytes s = .ok n

/-- Below its length, a cache whose reads return the image's records reads the decoded record. -/
theorem PagesReadOK.get {T : Type} {inst : storage.PageRecord T} {pg : storage.page_cache.Pages T}
    (h : PagesReadOK inst pg) {i : Usize} (hi : i.val < pg.cache.len.val) :
    ∃ v, inst.decode pg.cache.image i = .ok v ∧ storage.page_cache.Pages.get inst pg i = .ok v := by
  obtain ⟨v, hv⟩ := h.decodes i hi
  exact ⟨v, hv, Leap.Host.Transfer.pages_get_of_decoded inst hv h.layout hi (h.pageEnd i hi)
    (fun idx _ h2 => h.decodes idx (Nat.lt_of_lt_of_le h2 (Nat.min_le_right _ _))) (h.bytes (by omega))⟩

/-- An empty cache in `Cache::new`'s layout reads as the image's records, at every record kind. -/
theorem PagesReadOK.of_empty {T : Type} (inst : storage.PageRecord T) {pg : storage.page_cache.Pages T}
    (hlay : Leap.Host.CacheLayoutOK pg.cache) (h0 : pg.cache.len.val = 0) : PagesReadOK inst pg where
  layout := hlay
  decodes i hi := absurd hi (by omega)
  pageEnd i hi := absurd hi (by omega)
  bytes hpos := absurd hpos (by omega)

/-- A cache over the same image and length, in `Cache::new`'s layout, reads as the original does. -/
theorem PagesReadOK.of_same {T : Type} {inst : storage.PageRecord T} {pg pg' : storage.page_cache.Pages T}
    (h : PagesReadOK inst pg) (him : pg'.cache.image = pg.cache.image) (hl : pg'.cache.len = pg.cache.len)
    (hlay : Leap.Host.CacheLayoutOK pg'.cache) : PagesReadOK inst pg' where
  layout := hlay
  decodes i hi := by rw [him]; exact h.decodes i (by rw [← hl]; exact hi)
  pageEnd i hi := h.pageEnd i (by rw [← hl]; exact hi)
  bytes hpos := by rw [him]; exact h.bytes (by rw [← hl]; exact hpos)

/-- Flat-backed `storage.Base T` well-formedness (`storage.rs`, `storage/page_cache.rs`):
materialized values fit within `b.len` and fill it when the base is not flat; a flat base holds no materialized values, its prefix and
sealed bounds are ordered, its tail holds exactly the records from `sealed_len` to `len`, a non-empty
prefix has pages, whose length is the prefix length and whose reads return the image's records (`PagesReadOK`), and
every index between the prefix and `sealed_len` reads from the chunks. -/
structure FlatBaseOK {T : Type} (inst : storage.PageRecord T) (b : storage.Base T) : Prop where
  valuesLe : b.values.val.length ≤ b.len.val
  memLen : b.flat = none → b.values.val.length = b.len.val
  flatOK : ∀ fl, b.flat = some fl →
    fl.prefix_len.val ≤ fl.sealed_len.val ∧
    fl.sealed_len.val ≤ b.len.val ∧
    fl.sealed_len.val + fl.tail.val.length = b.len.val ∧
    b.values.val = [] ∧
    (0 < fl.prefix_len.val → fl.pages.isSome) ∧
    (∀ pg, fl.pages = some pg → pg.cache.len.val = fl.prefix_len.val ∧ PagesReadOK inst pg) ∧
    ∀ i : Usize, fl.prefix_len.val ≤ i.val → i.val < fl.sealed_len.val →
      ∃ v, storage.Base.get inst b i = .ok (some v)

/-- Below the prefix length a well-formed flat base reads the record its pages decode from the image. -/
theorem FlatBaseOK.get_prefix {T : Type} {inst : storage.PageRecord T} {b : storage.Base T}
    (hb : FlatBaseOK inst b) {fl : storage.Flat T} (hf : b.flat = some fl) {pg : storage.page_cache.Pages T}
    (hpg : fl.pages = some pg) {i : Usize} (hi : i.val < fl.prefix_len.val) :
    ∃ v, inst.decode pg.cache.image i = .ok v ∧ storage.Base.get inst b i = .ok (some v) := by
  obtain ⟨hps, -, -, hv0, -, hpages, -⟩ := hb.flatOK fl hf
  obtain ⟨hcl, hread⟩ := hpages pg hpg
  obtain ⟨v, hv, hpv⟩ := hread.get (show i.val < pg.cache.len.val by omega)
  refine ⟨v, hv, ?_⟩
  unfold storage.Base.get storage.Base.get_packed
  simp [alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, hv0, hf, hpg,
    core.option.Option.as_ref, core.option.Option.is_none, hpv,
    show ¬ fl.sealed_len.val ≤ i.val by omega, hi]

/-- `Base::from_packed` over pages whose length is the base's and whose reads return the image's records gives a
well-formed flat base. -/
theorem FlatBaseOK.of_from_packed {T : Type} {inst : storage.PageRecord T} {len : Usize}
    {p : storage.page_cache.Pages T} {b : storage.Base T}
    (h : storage.Base.from_packed inst len p = Result.ok b) (hl : p.cache.len = len) (hp : PagesReadOK inst p) :
    FlatBaseOK inst b := by
  unfold storage.Base.from_packed at h
  cases Result.ok_injective h
  refine ⟨by simp [alloc.vec.Vec.new], (by intro h; cases h), fun fl hfl => ?_⟩
  cases hfl
  refine ⟨Nat.le_refl _, Nat.le_refl _, by simp [alloc.vec.Vec.new], rfl, fun _ => rfl,
    fun pg hpg => ?_, fun i h1 h2 => by simp only at h1 h2; exact absurd h2 (by omega)⟩
  cases hpg
  exact ⟨by rw [hl], hp⟩

/-- A base thawed over an image (`snapshot::thaw::base`: fresh pages over the image, then
`Base::from_packed`) is well formed when every record below its length decodes from the image, the
end of every page below its length is representable, and the record type's `decoded_bytes` returns on
decoded slices (the page cache counts decoded bytes when it caches a page). -/
theorem FlatBaseOK.thaw_base {T : Type} {inst : storage.PageRecord T} {image : alloc.sync.Arc flat.Image}
    {len : Usize} {b : storage.Base T} (h : snapshot.thaw.base inst image len = Result.ok b)
    (hdec : ∀ i : Usize, i.val < len.val → ∃ v, inst.decode image i = .ok v)
    (hrep : ∀ i : Usize, i.val < len.val → (i.val / 64) * 64 + 64 ≤ Usize.max)
    (hbytes : ∀ s : Slice T, (∀ x ∈ s.val, ∃ idx, inst.decode image idx = .ok x) →
      ∃ n, inst.decoded_bytes s = .ok n) :
    FlatBaseOK inst b := by
  unfold snapshot.thaw.base at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hlay := Leap.Host.Transfer.pages_new_layoutOK inst hp
  have hfields : p.cache.len = len ∧ p.cache.image = image := by
    unfold storage.page_cache.Pages.new at hp
    obtain ⟨c, hc, hp⟩ := bind_eq_ok hp
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hp
    cases Result.ok_injective hp
    unfold storage.page_cache.Cache.new at hc
    iterate 8 obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    exact ⟨rfl, rfl⟩
  obtain ⟨hl, him⟩ := hfields
  exact FlatBaseOK.of_from_packed h hl
    { layout := hlay
      decodes := fun i hi => by rw [him]; exact hdec i (by rw [← hl]; exact hi)
      pageEnd := fun i hi => hrep i (by rw [← hl]; exact hi)
      bytes := fun _ => by rw [him]; exact hbytes }

/-- An arena whose cells below its length read, in memory or from a mapped prefix, whose cells
past it are empty, and whose length is representable. -/
structure ArenaWF {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) : Prop where
  cells : ∀ i < arenaLen a, ∃ x, arenaCell a i = some x
  past : ∀ i, arenaLen a ≤ i → arenaCell a i = none
  base : FlatBaseOK ArenaRecord.record a.base
  bounded : arenaLen a ≤ Usize.max

/-- The arena's cells, in order. -/
noncomputable def arenaVals {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) : List α :=
  (List.range (arenaLen a)).filterMap (arenaCell a)

private theorem usize_max_lt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private theorem ofNatCore_eq (i : Usize) (p : i.val < 2 ^ UScalarTy.Usize.numBits) :
    Usize.ofNatCore i.val p = i :=
  UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq p)

/-- A successful `try_get` at `i` is what `arenaCell` reads at `i`. -/
theorem arenaCell_of_try_get {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : Usize}
    {o : Option α} (h : verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok o) :
    arenaCell a i.val = o := by
  unfold arenaCell
  have hi : i.val ≤ Usize.max := by scalar_tac
  have hex : ∃ o', verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok o' := ⟨o, h⟩
  simp only [hi, ↓reduceDIte, ofNatCore_eq, hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans h)

/-- Arenas whose `try_get` agrees at every handle of value `n` read the same cell at `n`. -/
theorem arenaCell_congr {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α} {n : Nat}
    (h : ∀ idx : Usize, idx.val = n → verified_arena.Arena.try_get ArenaRecord.record a idx =
      verified_arena.Arena.try_get ArenaRecord.record b idx) :
    arenaCell a n = arenaCell b n := by
  unfold arenaCell
  by_cases hn : n ≤ Usize.max
  · simp only [hn, ↓reduceDIte]
    generalize_proofs p
    rw [h _ (Usize.ofNatCore_val_eq p)]
  · simp [hn]

theorem arenaCell_of_gt_max {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) {i : Nat}
    (hi : ¬ i ≤ Usize.max) : arenaCell a i = none := by
  unfold arenaCell
  simp [hi]

private theorem filterMap_range {α : Type} (f : Nat → Option α) :
    ∀ n, (∀ i < n, (f i).isSome) →
      ((List.range n).filterMap f).length = n ∧ ∀ j < n, ((List.range n).filterMap f)[j]? = f j
  | 0, _ => by simp
  | n + 1, hf => by
    obtain ⟨hl, hg⟩ := filterMap_range f n (fun i hi => hf i (by omega))
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hf n (by omega))
    rw [List.range_succ, List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, hx]
    refine ⟨by simp [hl], fun j hj => ?_⟩
    by_cases hjn : j < n
    · rw [List.getElem?_append_left (by omega), hg j hjn]
    · obtain rfl : j = n := by omega
      rw [List.getElem?_append_right (by omega)]
      simp [hl, hx]

/-- Past an arena's length nothing reads, in memory or from a mapped base whose flat tail ends at
the base's length. -/
theorem arenaCell_past {α : Type} [ArenaRecord α] {inst : storage.PageRecord α}
    {a : verified_arena.Arena α} (hb : FlatBaseOK inst a.base) {i : Nat} (hi : arenaLen a ≤ i) :
    arenaCell a i = none := by
  by_cases hmax : i ≤ Usize.max
  · have hlt : i < 2 ^ UScalarTy.Usize.numBits := by have := usize_max_lt; omega
    have hv := Usize.ofNatCore_val_eq hlt
    have hm : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
    have hvl := hb.valuesLe
    have hlen : a.base.len.val ≤ Usize.max := by scalar_tac
    have hsub : ∀ n : Usize, n.val ≤ i →
        (core.num.Usize.wrapping_sub (Usize.ofNatCore i hlt) n).val = i - n.val := by
      intro n hn
      have hn' : n.val ≤ Usize.max := by scalar_tac
      rw [core.num.Usize.wrapping_sub_val_eq, hv, show i + (UScalar.size .Usize - n.val) =
        (i - n.val) + UScalar.size .Usize by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hc := arenaCell_of_try_get (a := a) (i := Usize.ofNatCore i hlt) (o := none) (by
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail
      simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
        Slice.from_val, hv, List.getElem?_eq_none (show a.base.values.val.length ≤ i by omega),
        hsub a.base.len (by omega), List.getElem?_eq_none (show a.tail.val.length ≤ i - a.base.len.val by omega)]
      unfold storage.Base.get_packed
      cases hf : a.base.flat with
      | none => simp [core.option.Option.as_ref]
      | some fl =>
        obtain ⟨-, hsl, htl, -⟩ := hb.flatOK fl hf
        have hge : fl.sealed_len ≤ Usize.ofNatCore i hlt := by
          rw [UScalar.le_equiv, hv]; omega
        simp only [core.option.Option.as_ref, bind_ok, ge_iff_le, hge, ↓reduceIte, lift,
          alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec]
        have hw2 : (Usize.wrapping_sub (Usize.ofNatCore i hlt) fl.sealed_len).val =
            i - fl.sealed_len.val := hsub fl.sealed_len (by omega)
        rw [List.getElem?_eq_none (by omega)])
    rwa [hv] at hc
  · exact arenaCell_of_gt_max a hmax

theorem ArenaWF.of_inMemory {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : InMemoryArenaWF a) : ArenaWF a where
  cells i hi := by
    rw [arenaCell_eq_append h]
    have hlen : (a.base.values.val ++ a.tail.val).length = arenaLen a := by simp [arenaLen, h.baseLen]
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  past _ hi := arenaCell_none_of_ge h hi
  bounded := h.bounded
  base := ⟨by rw [h.baseLen], fun _ => h.baseLen.symm, fun fl hfl => by rw [h.unpacked] at hfl; cases hfl⟩

theorem arenaVals_length {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : ArenaWF a) : (arenaVals a).length = arenaLen a :=
  (filterMap_range (arenaCell a) (arenaLen a) fun i hi => by
    obtain ⟨x, hx⟩ := h.cells i hi
    simp [hx]).1

theorem arenaCell_eq_vals {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : ArenaWF a) (i : Nat) : arenaCell a i = (arenaVals a)[i]? := by
  by_cases hi : i < arenaLen a
  · exact ((filterMap_range (arenaCell a) (arenaLen a) fun i hi => by
      obtain ⟨x, hx⟩ := h.cells i hi
      simp [hx]).2 i hi).symm
  · rw [h.past i (by omega), List.getElem?_eq_none (by rw [arenaVals_length h]; omega)]

theorem arenaVals_of_inMemory {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : InMemoryArenaWF a) : arenaVals a = a.base.values.val ++ a.tail.val := by
  apply List.ext_getElem?
  intro j
  rw [← arenaCell_eq_vals (ArenaWF.of_inMemory h), arenaCell_eq_append h]

/-- A well-formed arena with no mapped prefix is in memory. -/
theorem InMemoryArenaWF.of_wf {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} (h : ArenaWF a)
    (hflat : a.base.flat = none) : InMemoryArenaWF a :=
  ⟨hflat, (h.base.memLen hflat).symm, h.bounded⟩

/-- `verified_arena.Arena.push` on a well-formed arena, in memory or mapped: it stays well formed,
extends the arena by one cell holding `value`, and keeps every other cell. -/
theorem arena_push_wf {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {value : α}
    (hwf : ArenaWF a) (hbound : arenaLen a < Usize.max)
    (h : verified_arena.Arena.push a value = Result.ok a') :
    ArenaWF a' ∧
    ArenaExtends a a' ∧
    arenaLen a' = arenaLen a + 1 ∧
    arenaCell a' (arenaLen a) = some value ∧
    ∀ i, i ≠ arenaLen a → arenaCell a' i = arenaCell a i := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, hret⟩ := bind_eq_ok h
  have hval : v.val = a.tail.val ++ [value] := vec_push_val hv
  cases Result.ok_injective hret
  have hvl : a.base.values.val.length ≤ a.base.len.val := hwf.base.valuesLe
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  -- `try_get` after the push differs from before only at `arenaLen a`
  have key : ∀ idx : Usize, verified_arena.Arena.try_get ArenaRecord.record { a with tail := v } idx =
      if idx.val = arenaLen a then Result.ok (some value)
      else verified_arena.Arena.try_get ArenaRecord.record a idx := by
    intro idx
    have hidx : idx.val ≤ Usize.max := by scalar_tac
    have hlen : a.base.len.val ≤ Usize.max := by scalar_tac
    have hw : (core.num.Usize.wrapping_sub idx a.base.len).val =
        (idx.val + (UScalar.size .Usize - a.base.len.val)) % UScalar.size .Usize :=
      core.num.Usize.wrapping_sub_val_eq idx a.base.len
    unfold verified_arena.Arena.try_get storage.Base.get_with_tail
    simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
      Slice.from_val, hval]
    by_cases he : idx.val = arenaLen a
    · have hnone : a.base.values.val[idx.val]? = none := List.getElem?_eq_none (by omega)
      have hj : (core.num.Usize.wrapping_sub idx a.base.len).val = a.tail.val.length := by
        rw [hw, show idx.val + (UScalar.size .Usize - a.base.len.val) =
          (idx.val - a.base.len.val) + UScalar.size .Usize by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [he] at hnone
      simp only [he, hnone, hj, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      cases hvi : a.base.values.val[idx.val]? with
      | some x => rfl
      | none =>
        have hvi' : a.base.len.val ≤ idx.val ∨ idx.val < a.base.len.val := by omega
        have hj : (core.num.Usize.wrapping_sub idx a.base.len).val ≠ a.tail.val.length := by
          rw [hw]
          rcases hvi' with hle | hlt
          · rw [show idx.val + (UScalar.size .Usize - a.base.len.val) =
              (idx.val - a.base.len.val) + UScalar.size .Usize by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simp only
        rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
        · rw [List.getElem?_append_left hlt]
        · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega),
            List.getElem?_eq_none (by omega)]
  have hother : ∀ i, i ≠ arenaLen a → arenaCell { a with tail := v } i = arenaCell a i := by
    intro i hi
    exact arenaCell_congr fun idx hidx => by rw [key, ite_eq_right_iff.mpr (fun h => absurd (hidx ▸ h) hi)]
  have hnew : arenaCell { a with tail := v } (arenaLen a) = some value := by
    have hlt : arenaLen a < 2 ^ UScalarTy.Usize.numBits := by have := usize_max_lt; omega
    have hv := Usize.ofNatCore_val_eq hlt
    have hc := arenaCell_of_try_get (a := { a with tail := v }) (i := Usize.ofNatCore (arenaLen a) hlt)
      (o := some value) (by rw [key, ite_eq_left_iff.mpr (fun h => absurd hv h)])
    rwa [hv] at hc
  have hlen' : arenaLen { a with tail := v } = arenaLen a + 1 := by
    simp [arenaLen, hval]; omega
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, hwf.base, by rw [hlen']; omega⟩, fun i x hx => ?_, hlen', hnew, hother⟩
  · by_cases he : i = arenaLen a
    · exact ⟨_, he ▸ hnew⟩
    · rw [hother i he]; exact hwf.cells i (by omega)
  · rw [hother i (by omega)]; exact hwf.past i (by omega)
  · have he : i ≠ arenaLen a := fun he => by rw [he, hwf.past _ (Nat.le_refl _)] at hx; cases hx
    rw [hother i he]; exact hx

/-- An arena extending another is at least as long. -/
theorem arenaLen_le_of_extends_wf {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (hx : ArenaExtends a b) : arenaLen a ≤ arenaLen b := by
  by_contra hlt
  obtain ⟨x, hxa⟩ := ha.cells (arenaLen b) (by omega)
  have hxb := hx _ _ hxa
  rw [hb.past _ (Nat.le_refl _)] at hxb
  cases hxb

/-- A cell that reads lies below the arena's length. -/
theorem ArenaWF.some_lt {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} (h : ArenaWF a)
    {i : Nat} {x : α} (hx : arenaCell a i = some x) : i < arenaLen a := by
  by_contra hge
  rw [h.past i (Nat.le_of_not_lt hge)] at hx
  cases hx

open Aeneas.Std Result Leap.Host in
/-- The default arena is well formed. Its base is `Base::new` over empty values and its tail is empty,
so the length is zero: nothing reads below it and nothing reads past it. -/
theorem arena_default_wf {T : Type} [ArenaRecord T] {ar : verified_arena.Arena T}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default T = ok ar) : ArenaWF ar := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨arc, harc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold storage.Base.new at hb
  cases Result.ok_injective hb
  unfold alloc.sync.Arc.new at harc
  simp only [lift] at harc
  cases Result.ok_injective harc
  have hbase : FlatBaseOK ArenaRecord.record
      ({ values := (alloc.vec.Vec.new T), len := 0#usize, flat := none } : storage.Base T) := by
    constructor <;> simp
  refine ⟨?_, ?_, hbase, ?_⟩
  · intro i hi; simp [arenaLen] at hi
  · intro i hi; exact arenaCell_past hbase (by simp [arenaLen])
  · simp [arenaLen]

end Leap.Refinement.Terms
