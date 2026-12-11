module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Term
public import LeapRefinement.Terms.ArenaWF

/-! Transfers for the `verified_interner` sources. `Interner::get` looks in the `tail` map first and, on a
miss, reads through the `base` arena into the `Map` page store; its premise is the `FlatMapOK`-shaped
`hfm` that `Accessors.mapGet_…` takes, which is vacuous for never-flat maps. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Interner::get` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation: the `tail` hash-map lookup, and on a miss the `base` deref and one
`Map::get`. -/
theorem verified_interner.Interner.get_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.get level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11 at h
  unfold verified_interner.Interner.get
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    have hm' : alloc.sync.Arc.deref self.base = m := Result.ok_injective hm
    subst hm'
    rw [hm, bind_ok]
    exact mapGet_Univ_U32_Blanket_PairUnivU32 hfm hq h
  | some val => exact (body_lift_ok h).1

/-- A returning pure run of `Interner::get` at the `U32`/`U32` instantiation (`TermHints`' interner) gives the
source equation: the `tail` hash-map lookup, and on a miss the `base` deref and one `Map::get`. -/
theorem verified_interner.Interner.get_U32_src
    {self : verified_interner.Interner U32 U32} {key : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Twin.Bodies.L000_11 at h
  unfold verified_interner.Interner.get
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    have hm' : alloc.sync.Arc.deref self.base = m := Result.ok_injective hm
    subst hm'
    rw [hm, bind_ok]
    exact mapGet_U32_EqU32_Blanket_PairU32U32 hfm hq h
  | some val => exact (body_lift_ok h).1

/-- The exclusive borrow returns the same base it was given. -/
private theorem arc_exclusive_mut_fst {T : Type} {a : alloc.sync.Arc T} {r}
    (h : verified_exclusive.arc_exclusive_mut a = ok r) : r.1 = a := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at h
  rw [← h]

/-- The write-back of `arc_exclusive_mut` on the source is the identity: the underlying
`Arc::get_mut` never returns `none` there, so its restore function puts back what it was given. -/
private theorem arc_exclusive_mut_snd {T : Type} {a : alloc.sync.Arc T}
    {r : T × (T → alloc.sync.Arc T)}
    (h : verified_exclusive.arc_exclusive_mut a = ok r) : ∀ x, r.2 x = x := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at h
  intro x
  rw [← h]

/-- A returning pure run of `Interner::insert` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation: the `private` tail insert, or the `is_empty`/`leases` branches, the
last of which takes the exclusive borrow, inserts through `Map::insert` and puts it back. -/
theorem verified_interner.Interner.insert_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ} {value : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).entry q = ok (r, rest)) :
    verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key value = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_11 at h
  unfold verified_interner.Interner.insert
  by_cases hp : self.private = true
  · replace h := (body_dite_pos hp).symm.trans h
    simp only [hp, ↓reduceIte]
    simpa only [hp] using (body_lift_ok h).1
  · replace h := (body_dite_neg hp).symm.trans h
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e, he, h⟩ := body_bind_lift_ok h
    rw [he, bind_ok]
    by_cases hb : e = true
    · replace h := (body_dite_pos hb).symm.trans h
      by_cases hl : self.leases > 0#usize
      · replace h := (body_dite_pos hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        simpa only [hp] using (body_lift_ok h).1
      · replace h := (body_dite_neg hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        obtain ⟨e1, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok e1 :=
          arc_exclusive_mut_transfer .levelInterner hq hex
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        obtain ⟨e2, mid2, hins, h⟩ := body_bind_ok h
        have hfm' : ∀ fm, (alloc.sync.Arc.deref e1.1).flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
          rw [arc_exclusive_mut_fst hex']
          exact hfm
        have hins' : Kernel.storage.Map.insert level_ast.Univ.Insts.CoreHashHash
            level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
            level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
            e1.1 key value = ok e2 :=
          mapInsert_Univ_U32_PairUnivU32 hfm' hq1 hins
        rw [hex', bind_ok]
        show Std.bind (Kernel.storage.Map.insert level_ast.Univ.Insts.CoreHashHash
              level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
              level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
              e1.1 key value)
            (fun m1 => ok ({ base := e1.2 m1, tail := self.tail, «private» := false, leases := self.leases } : verified_interner.Interner level_ast.Univ U32)) = ok r
        rw [hins']
        first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok] | simp only [Aeneas.Std.bind_tc_ok, bind_ok]
        simpa only [hp] using (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simpa only [hp, hb] using (body_lift_ok h).1


/-- A returning pure run of `Interner::insert` at the `U32`/`U32` instantiation (`TermHints`' interner) gives
the source equation: the `private` tail insert, or the `is_empty`/`leases` branches, the last of which
takes the exclusive borrow, inserts through `Map::insert` and puts it back. -/
theorem verified_interner.Interner.insert_U32_src
    {self : verified_interner.Interner U32 U32} {key : U32} {value : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : verified_interner.Interner U32 U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).entry q = ok (r, rest)) :
    verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord self key value = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_11 at h
  unfold verified_interner.Interner.insert
  by_cases hp : self.private = true
  · replace h := (body_dite_pos hp).symm.trans h
    simp only [hp, ↓reduceIte]
    simpa only [hp] using (body_lift_ok h).1
  · replace h := (body_dite_neg hp).symm.trans h
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e, he, h⟩ := body_bind_lift_ok h
    rw [he, bind_ok]
    by_cases hb : e = true
    · replace h := (body_dite_pos hb).symm.trans h
      by_cases hl : self.leases > 0#usize
      · replace h := (body_dite_pos hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        simpa only [hp] using (body_lift_ok h).1
      · replace h := (body_dite_neg hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        obtain ⟨e1, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok e1 :=
          arc_exclusive_mut_transfer .hintMap hq hex
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        obtain ⟨e2, mid2, hins, h⟩ := body_bind_ok h
        have hfm' : ∀ fm, (alloc.sync.Arc.deref e1.1).flat = some fm →
            FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
          rw [arc_exclusive_mut_fst hex']
          exact hfm
        have hins' : Kernel.storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
            PairU32U32.Insts.Leap_kernelStoragePageRecord e1.1 key value = ok e2 :=
          mapInsert_U32_EqU32_CloneU32_PairU32U32 hfm' hq1 hins
        rw [hex', bind_ok]
        show Std.bind (Kernel.storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
              PairU32U32.Insts.Leap_kernelStoragePageRecord e1.1 key value)
            (fun m1 => ok ({ base := e1.2 m1, tail := self.tail, «private» := false, leases := self.leases } : verified_interner.Interner U32 U32)) = ok r
        rw [hins']
        first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok] | simp only [Aeneas.Std.bind_tc_ok, bind_ok]
        simpa only [hp] using (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simpa only [hp, hb] using (body_lift_ok h).1

/-- A returning pure run of `verified_level_store::intern` on a cursor of legal replies gives the source
equation. -/
theorem verified_level_store.intern_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.intern source hints node).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.intern source hints node).entry q =
        ok (r, rest)) :
    verified_level_store.intern source hints node = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.intern.eq_body] at h
  unfold verified_level_store.intern
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  obtain ⟨a_1, hf, h⟩ := body_bind_lift_ok h
  rw [hf, bind_ok]
  by_cases hc : a_1 = true
  · replace h := (body_dite_pos hc).symm.trans h
    simp only [hc, ↓reduceIte]
    obtain ⟨a_2, mid, hg, h⟩ := body_bind_ok h
    obtain ⟨u, hu⟩ := body_prefix _ _ hg
    have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
    have hg' := verified_interner.Interner.get_src hfm hq hg
    rw [hg', bind_ok]
    cases a_2 with
    | none =>
      dsimp only at h ⊢
      obtain ⟨a_3, ha3, hk⟩ := body_bind_lift_ok h
      obtain rfl : a_3 = Sum.inl () := (Result.ok_injective ha3).symm
      rw [bind_ok]
      dsimp only at hk ⊢
      by_cases hm : a = Aeneas.Std.core.num.Usize.MAX
      · replace hk := (body_dite_pos hm).symm.trans hk
        simp only [hm, ↓reduceIte]
        obtain ⟨hv, -⟩ := body_lift_ok hk
        exact hv
      · replace hk := (body_dite_neg hm).symm.trans hk
        simp only [hm, ↓reduceIte]
        obtain ⟨a_4, h4, hk⟩ := body_bind_lift_ok hk
        rw [h4, bind_ok]
        by_cases hgt : a > a_4
        · replace hk := (body_dite_pos hgt).symm.trans hk
          simp only [hgt, ↓reduceIte]
          obtain ⟨hv, -⟩ := body_lift_ok hk
          exact hv
        · replace hk := (body_dite_neg hgt).symm.trans hk
          simp only [hgt, ↓reduceIte]
          obtain ⟨a_5, h5, hk⟩ := body_bind_lift_ok hk
          rw [h5, bind_ok]
          obtain ⟨a_6, h6, hk⟩ := body_bind_lift_ok hk
          rw [h6, bind_ok]
          obtain ⟨a_7, mid3, hi, hk⟩ := body_bind_ok hk
          have hi' := verified_interner.Interner.insert_src hfm hq1 hi
          rw [hi', bind_ok]
          obtain ⟨hv, -⟩ := body_lift_ok hk
          exact hv
    | some val =>
      dsimp only at h ⊢
      obtain ⟨x1, midA, hx1, hk⟩ := body_bind_ok h
      obtain ⟨a_3, ha3, hx1⟩ := body_bind_lift_ok hx1
      rw [ha3, bind_ok]
      obtain ⟨a_4, mid2, ht, hx1⟩ := body_bind_ok hx1
      obtain ⟨u2, hu2⟩ := body_prefix _ _ ht
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
      have ht' : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord source a_3
          = ok a_4 :=
        arena_try_get_transfer .Univ hw.base hq1 ht
      rw [ht', bind_ok]
      obtain ⟨hv, hrest⟩ := body_lift_ok hx1
      subst hrest
      rw [hv, bind_ok]
      cases x1 with
      | inl v =>
        dsimp only at hk ⊢
        by_cases hm : a = Aeneas.Std.core.num.Usize.MAX
        · replace hk := (body_dite_pos hm).symm.trans hk
          simp only [hm, ↓reduceIte]
          obtain ⟨hv2, -⟩ := body_lift_ok hk
          exact hv2
        · replace hk := (body_dite_neg hm).symm.trans hk
          simp only [hm, ↓reduceIte]
          obtain ⟨a_5, h5, hk⟩ := body_bind_lift_ok hk
          rw [h5, bind_ok]
          by_cases hgt : a > a_5
          · replace hk := (body_dite_pos hgt).symm.trans hk
            simp only [hgt, ↓reduceIte]
            obtain ⟨hv2, -⟩ := body_lift_ok hk
            exact hv2
          · replace hk := (body_dite_neg hgt).symm.trans hk
            simp only [hgt, ↓reduceIte]
            obtain ⟨a_6, h6, hk⟩ := body_bind_lift_ok hk
            rw [h6, bind_ok]
            obtain ⟨a_7, h7, hk⟩ := body_bind_lift_ok hk
            rw [h7, bind_ok]
            obtain ⟨a_8, mid4, hi, hk⟩ := body_bind_ok hk
            have hi' := verified_interner.Interner.insert_src hfm hq2 hi
            rw [hi', bind_ok]
            obtain ⟨hv2, -⟩ := body_lift_ok hk
            exact hv2
      | inr v =>
        dsimp only at hk ⊢
        obtain ⟨hv2, -⟩ := body_lift_ok hk
        exact hv2
  · replace h := (body_dite_neg hc).symm.trans h
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hv, -⟩ := body_lift_ok h
    exact hv

/-- A returning pure run of `verified_level_store::make_max` on a cursor of legal replies gives the source
equation. The three zero/equal cases lift; the general case interns the `Max` node. -/
theorem verified_level_store.make_max_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.make_max source hints a b).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.make_max source hints a b).entry q =
        ok (r, rest)) :
    verified_level_store.make_max source hints a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.make_max.eq_body] at h
  unfold verified_level_store.make_max
  by_cases h1 : a = 0#u32
  · replace h := (body_dite_pos h1).symm.trans h
    simp only [h1, ↓reduceIte]
    obtain ⟨hv, -⟩ := body_lift_ok h
    exact hv
  · replace h := (body_dite_neg h1).symm.trans h
    simp only [h1, ↓reduceIte]
    by_cases h2 : a = b
    · replace h := (body_dite_pos h2).symm.trans h
      simp only [h2, ↓reduceIte]
      obtain ⟨hv, -⟩ := body_lift_ok h
      exact hv
    · replace h := (body_dite_neg h2).symm.trans h
      simp only [h2, ↓reduceIte]
      by_cases h3 : b = 0#u32
      · replace h := (body_dite_pos h3).symm.trans h
        simp only [h3, ↓reduceIte]
        obtain ⟨hv, -⟩ := body_lift_ok h
        exact hv
      · replace h := (body_dite_neg h3).symm.trans h
        simp only [h3, ↓reduceIte]
        exact verified_level_store.intern_src hw hfm hq h

/-- A returning pure run of `verified_level_store::make_imax` on a cursor of legal replies gives the source
equation. The three trivial cases lift; otherwise the positivity of the right operand picks `make_max` or
a direct `IMax` intern. -/
theorem verified_level_store.make_imax_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.make_imax source hints a b).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.make_imax source hints a b).entry q =
        ok (r, rest)) :
    verified_level_store.make_imax source hints a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.make_imax.eq_body] at h
  unfold verified_level_store.make_imax
  by_cases h1 : b = 0#u32
  · replace h := (body_dite_pos h1).symm.trans h
    simp only [h1, ↓reduceIte]
    obtain ⟨hv, -⟩ := body_lift_ok h
    exact hv
  · replace h := (body_dite_neg h1).symm.trans h
    simp only [h1, ↓reduceIte]
    by_cases h2 : a = 0#u32
    · replace h := (body_dite_pos h2).symm.trans h
      simp only [h2, ↓reduceIte]
      obtain ⟨hv, -⟩ := body_lift_ok h
      exact hv
    · replace h := (body_dite_neg h2).symm.trans h
      simp only [h2, ↓reduceIte]
      by_cases h3 : a = b
      · replace h := (body_dite_pos h3).symm.trans h
        simp only [h3, ↓reduceIte]
        obtain ⟨hv, -⟩ := body_lift_ok h
        exact hv
      · replace h := (body_dite_neg h3).symm.trans h
        simp only [h3, ↓reduceIte]
        obtain ⟨a_1, mid, hd, h⟩ := body_bind_ok h
        obtain ⟨u, hu⟩ := body_prefix _ _ hd
        have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
        have hd' := verified_universe.definitely_positive_src hw hq hd
        rw [hd', bind_ok]
        by_cases h4 : a_1 = true
        · replace h := (body_dite_pos h4).symm.trans h
          simp only [h4, ↓reduceIte]
          exact verified_level_store.make_max_src hw hfm hq1 h
        · replace h := (body_dite_neg h4).symm.trans h
          simp only [h4, ↓reduceIte]
          exact verified_level_store.intern_src hw hfm hq1 h

/-- A returning pure run of `term::Universes::imax` on a cursor of legal replies gives the source equation.
One `make_imax` call, then a site-free `Option::expect` and the record rebuild. -/
theorem term.Universes.imax_src
    {self : term.Universes} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.imax self a b).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.imax self a b).entry q = ok (r, rest)) :
    term.Universes.imax self a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.imax.eq_body] at h
  unfold term.Universes.imax
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  obtain ⟨u, hu⟩ := body_prefix _ _ hm
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  have hm' := verified_level_store.make_imax_src hw hfm hq hm
  rw [hm', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `term::Universes::level` on a cursor of legal replies gives the source equation.
One `intern` call, then a site-free `Option::expect` and the record rebuild. -/
theorem term.Universes.level_src
    {self : term.Universes} {n : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.level self n).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.level self n).entry q = ok (r, rest)) :
    term.Universes.level self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.level.eq_body] at h
  unfold term.Universes.level
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  obtain ⟨u, hu⟩ := body_prefix _ _ hm
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  have hm' := verified_level_store.intern_src hw hfm hq hm
  rw [hm', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `term::Universes::succ` on a cursor of legal replies gives the source equation.
It is `Universes::level` on the `Succ` node. -/
theorem term.Universes.succ_src
    {self : term.Universes} {a : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.succ self a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.succ self a).entry q = ok (r, rest)) :
    term.Universes.succ self a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.succ.eq_body] at h
  unfold term.Universes.succ
  exact term.Universes.level_src hw hfm hq h

open Aeneas.Std Result Leap.Host in
/-- The default interner's base map has no flat image, so its `FlatBaseOK` premise is vacuous. -/
theorem interner_default_flat {K V : Type} {i : verified_interner.Interner K V}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default K V = ok i) :
    (alloc.sync.Arc.deref i.base).flat = none := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨ht, hh, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.sync.Arc.new at ha
  simp only [lift] at ha
  cases Result.ok_injective ha
  unfold storage.Map.Insts.CoreDefaultDefault.default at hm
  obtain ⟨m1, hm1, hm⟩ := bind_eq_ok hm
  obtain ⟨m2, hm2, hm⟩ := bind_eq_ok hm
  cases Result.ok_injective hm
  simp only [alloc.sync.Arc.deref]

/-- A returning pure run of `Term::Universes::default` on a cursor of legal replies gives the source
equation. It defaults the arena and interner, then interns `Zero` in them; both defaults are well formed
(the arena by `arena_default_wf`, the interner's map having no flat image). -/
theorem term.Universes.Insts.CoreDefaultDefault.default_src {own : Option InputId}
    {q rest : Cursor pureSignature} {r : term.Universes}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default).entry q =
        ok (r, rest)) :
    term.Universes.Insts.CoreDefaultDefault.default = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default.eq_body] at h
  unfold term.Universes.Insts.CoreDefaultDefault.default
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  obtain ⟨a_1, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  have hw : ArenaWF a := arena_default_wf ha
  have hfm : ∀ fm, (alloc.sync.Arc.deref a_1.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries := by
    intro fm hf
    rw [interner_default_flat h1] at hf
    cases hf
  have hm' := term.Universes.level_src hw hfm hq hm
  rw [hm', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
