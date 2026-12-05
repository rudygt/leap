import Layered.Check.KnownResolutions
import Layered.Check.Iter
import Layered.Check.EnvOKSteps
import Layered.Check.EnvNames

/-! # The spelling cache at a package context capture -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement

namespace Layered.Check

def SpellingText (text : Str) : Prop := ∃ i : Nat, synthetic.SPELLINGS.val[i]? = some text

/-- A clean cache gives the input's current spellings. Its intrinsic key and generation
bound persist while a refresh is due. -/
def CachedContextOK (inp : parse.Input) : Prop :=
  KnownResolutions inp.env inp.context inp.context.known ∧
  inp.context.live = false ∧ inp.context.generation.val ≤ inp.generations.val ∧
  (inp.context_reset = false →
   inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) →
   ∀ text, SpellingText text → ∀ o, parse.views.Input.spelling inp text = ok o →
     synthetic.resolve inp.env inp.context text = ok o)

private theorem source_eq_of_ne_false (a b : U64 × Option U32 × U64)
    (h : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU64
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32)
      core.cmp.PartialEqU64 a b = ok false) : a = b := by
  obtain ⟨i, o, j⟩ := a
  obtain ⟨i', o', j'⟩ := b
  cases o <;> cases o' <;>
    simp_all [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne, core.cmp.impls.PartialEqU64.ne,
      core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      liftFun2, core.cmp.impls.PartialEqU32.eq, bind_ok]
  all_goals repeat' split at h
  all_goals simp_all
  all_goals first
    | exact ⟨UScalar.eq_of_val_eq (by assumption), UScalar.eq_of_val_eq (by assumption)⟩
    | exact ⟨UScalar.eq_of_val_eq (by assumption), UScalar.eq_of_val_eq (by assumption), UScalar.eq_of_val_eq (by assumption)⟩

private theorem matching_names {ctx : synthetic.Context} {names : Array (Option U32) spellingSlotCount}
    (h : synthetic.Context.resolves_as ctx names = ok true) : ctx.names = names := by
  unfold synthetic.Context.resolves_as core.array.equality.PartialEqArray.eq at h
  have hl := ctx.names.property.trans names.property.symm
  simp only [hl, ↓reduceIte] at h
  apply Std.Array.ext
  generalize hx : ctx.names.val = xs at hl h ⊢
  generalize hy : names.val = ys at hl h ⊢
  clear hx hy
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM] at h
      obtain ⟨same, hs, h⟩ := bind_eq_ok h
      cases same with
      | false => cases Result.ok_injective h
      | true =>
        have hxy : x = y := by
          cases x <;> cases y <;> simp_all [
            core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
            liftFun2, core.cmp.impls.PartialEqU32.eq]
        exact List.cons.injEq _ _ _ _ |>.mpr ⟨hxy, ih ys (by simpa using hl) h⟩

theorem spelling_position {text : Str} (member : SpellingText text) :
    ∃ i : Usize, synthetic.position text = ok (some i) ∧ synthetic.SPELLINGS.val[i.val]? = some text := by
  obtain ⟨j, hj⟩ := member
  have bound : j < 25 := by
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hj
    simpa [synthetic.SPELLINGS.property] using hl
  have small : 25 < 2 ^ UScalarTy.Usize.numBits := (25#usize).hBounds
  obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp hj
  subst text
  refine ⟨(UScalar.ofNatCore j (Nat.lt_trans bound small) : Usize), ?_, hj⟩
  unfold synthetic.position core.slice.Slice.binary_search
  simp only [lift, bind_ok, Array.to_slice, Slice.from_val, synthetic.SPELLINGS.property]
  have found := spelling_search_indexed ⟨j, bound⟩
  dsimp only [Fin.val, Shared0A.Insts.CoreCmpOrd] at found
  simp only [show (25#usize).val = 25 from rfl, Nat.reduceAdd, found, bind_ok]
  have fits : j < 2 ^ System.Platform.numBits := Nat.lt_trans bound small
  simp [fits, core.result.Result.ok]
  exact UScalar.eq_of_val_eq rfl

/-- `names` records the exact `parse.views.Input.spelling inp` resolution for every entry of
`synthetic.SPELLINGS` (`parse/views.rs:806-809`). -/
def SpellingNames (inp : parse.Input) (names : Array (Option U32) spellingSlotCount) : Prop :=
  ∀ (i : Nat) (text : Str),
    synthetic.SPELLINGS.val[i]? = some text →
    ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling inp text = Result.ok o

private theorem context_loop_spellings (self : parse.Input) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names names1 : Array (Option U32) spellingSlotCount),
      (∀ (i : Nat) (text : Str), i < iter.count.val →
        synthetic.SPELLINGS.val[i]? = some text →
        ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling self text = Result.ok o) →
      iter.count.val + (sliceRest iter.iter).length = spellingSlotCount.val →
      (∀ (k : Nat) text, (sliceRest iter.iter)[k]? = some text →
        synthetic.SPELLINGS.val[iter.count.val + k]? = some text) →
      parse.views.Input.context_loop iter self names = Result.ok names1 →
      SpellingNames self names1 := by
  partial_induct parse.views.Input.context_loop
  intro loop ih iter names names1 hSp hSum hIter h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, it1⟩, hnext0, hnext⟩ := bind_eq_ok hnext
  cases o0 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hrestNil : sliceRest iter.iter = [] := by
      obtain ⟨h1, _⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rfl
      | cons _ _ => rw [hsr] at h1; cases h1
    have hcount : iter.count.val = spellingSlotCount.val := by rw [hrestNil] at hSum; simpa using hSum
    intro i text hti
    have hilt : i < spellingSlotCount.val := by
      have hlen : synthetic.SPELLINGS.val.length = spellingSlotCount.val := synthetic.SPELLINGS.property
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hti; cases hti
    exact hSp i text (by omega) hti
  | some text =>
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hrest : sliceRest iter.iter = text :: sliceRest it1 := by
      obtain ⟨h1, h2⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rw [hsr] at h1; cases h1
      | cons hd tl =>
        rw [hsr] at h1 h2; cases Option.some.inj h1; exact congrArg (text :: ·) h2.symm
    have hc1Val : c1.val = iter.count.val + 1 := by
      have ha := UScalar.add_equiv iter.count 1#usize
      have h1 : (1#usize).val = 1 := rfl
      rw [hc1] at ha; simp only [Result.match.ok] at ha; omega
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have haVal : a.val = names.val.set iter.count.val o1 := by
      unfold Array.update at ha
      split at ha
      · simp at ha
      · cases Result.ok_injective ha; simp
    have ht0 : synthetic.SPELLINGS.val[iter.count.val]? = some text := by
      have := hIter 0 text (by rw [hrest]; rfl)
      simpa using this
    have hcntLt : iter.count.val < names.val.length := by
      have hlen : names.val.length = spellingSlotCount.val := names.property
      rw [hrest, List.length_cons] at hSum; omega
    have hSpA : ∀ (i : Nat) (t : Str), i < c1.val →
        synthetic.SPELLINGS.val[i]? = some t →
        ∃ o, a.val[i]? = some o ∧ parse.views.Input.spelling self t = Result.ok o := by
      intro i t hi hti
      rw [haVal]
      by_cases heq : i = iter.count.val
      · subst heq
        rw [List.getElem?_set_self hcntLt]
        have hteq : t = text := Option.some.inj (hti.symm.trans ht0)
        subst hteq
        exact ⟨o1, rfl, ho1⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)]
        exact hSp i t (by omega) hti
    have hSum1 : c1.val + (sliceRest it1).length = spellingSlotCount.val := by
      rw [hrest, List.length_cons] at hSum; omega
    have hIter1 : ∀ k t, (sliceRest it1)[k]? = some t →
        synthetic.SPELLINGS.val[c1.val + k]? = some t := by
      intro k t hk
      have := hIter (k + 1) t (by rw [hrest]; exact hk)
      simpa [hc1Val, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact ih _ a names1 hSpA hSum1 hIter1 h


private theorem resolve_from_slots {inp : parse.Input} {ctx : synthetic.Context} (dead : ctx.live = false)
    (slots : SpellingNames inp ctx.names) {text : Str} (member : SpellingText text)
    {o : Option U32} (spelling : parse.views.Input.spelling inp text = ok o) :
    synthetic.resolve inp.env ctx text = ok o := by
  obtain ⟨i, pos, atText⟩ := spelling_position member
  obtain ⟨value, read, hvalue⟩ := slots _ _ atText
  cases Result.ok_injective (hvalue.symm.trans spelling)
  unfold synthetic.resolve
  rw [pos, bind_ok, dead]
  simp [core.option.Option.and_then, synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
    Array.index_usize, read]

/-- Every context capture returns a clean cache at the current source, including a refresh
that reuses the previous array. -/
theorem input_context_cached {inp out : parse.Input} {ctx : synthetic.Context}
    (cache : CachedContextOK inp) (h : parse.views.Input.context inp = ok (ctx, out)) :
    out.context_reset = false ∧
    out.context_source = (out.env.synthetic_installs, out.views.current, out.views.generation) ∧
    CachedContextOK out := by
  obtain ⟨shape, same, key, le, _⟩ := input_context_fields cache.1 h
  unfold parse.views.Input.context at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr pair =>
    split at hs
    · cases Result.ok_injective hs
    · rename_i hsource
      split at hs
      · cases Result.ok_injective hs
      · rename_i hreset
        simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have eq := source_eq_of_ne_false _ _ (hb.trans (congrArg ok (Bool.eq_false_iff.mpr hsource)))
        exact ⟨Bool.eq_false_iff.mpr hreset, eq.symm, cache⟩
  | inl _ =>
    simp only [lift, bind_ok, alloc.sync.Arc.new, alloc.sync.Arc.clone, alloc.sync.Arc.deref] at h
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨slots, hloop, h⟩ := bind_eq_ok h
    have read : SpellingNames inp slots := by
      cases Result.ok_injective hit
      cases Result.ok_injective hiter
      apply context_loop_spellings _ _ _ _ _ _ _ hloop
      · simp
      · simp [sliceRest, Array.to_slice]
      · intro k text hread; simpa [sliceRest, Array.to_slice] using hread
    have fresh {gen : U64} {c : synthetic.Context} (hc : synthetic.Context.new gen slots = ok c) :
        c.live = false ∧ c.generation = gen ∧ SpellingNames inp c.names := by
      unfold synthetic.Context.new at hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      exact ⟨rfl, rfl, read⟩
    split at h
    · obtain ⟨gen, _, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨dead, count, hslots⟩ := fresh hc
      exact ⟨rfl, rfl, key, dead, count ▸ Nat.le_refl _, fun _ _ _ ht _ sp => resolve_from_slots dead hslots ht sp⟩
    · rename_i reset
      obtain ⟨answer, hmatch, h⟩ := bind_eq_ok h
      split at h
      · rename_i yes
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hslots : SpellingNames inp inp.context.names := matching_names (yes ▸ hmatch) ▸ read
        exact ⟨Bool.eq_false_iff.mpr reset, rfl, key, cache.2.1, cache.2.2.1, fun _ _ _ ht _ sp => resolve_from_slots cache.2.1 hslots ht sp⟩
      · obtain ⟨gen, _, h⟩ := bind_eq_ok h
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨dead, count, hslots⟩ := fresh hc
        exact ⟨Bool.eq_false_iff.mpr reset, rfl, key, dead, count ▸ Nat.le_refl _, fun _ _ _ ht _ sp => resolve_from_slots dead hslots ht sp⟩

private theorem reserved_spelling {text : Str} (member : text ∈ reservedTexts) : SpellingText text := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨13, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨12, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨3, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨2, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl

/-- On an idle view the spelling lookup filters the name map by presence of a declaration. -/
private theorem idle_spelling {inp : parse.Input} {text : Str} {rows : U32 → Option env.Decl}
    (envRows : EnvRows inp.env rows) (unpacked : inp.env.name_map.flat = none)
    (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize) :
    ∃ o, parse.views.Input.spelling inp text = ok o ∧
      (∀ n, o = some n → nameGet inp.env text = ok (some n)) := by
  classical
  have total : ∃ o, nameGet inp.env text = ok o := by
    unfold nameGet storage.Map.get
    simp only [alloc.sync.Arc.deref]
    rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str _ text, bind_ok]
    cases ((inp.env.name_map.local.contents.entries.find? (fun p => decide (id p.1 = text))).map Prod.snd) with
    | none => exact ⟨none, by simp [unpacked, core.option.Option.is_none]⟩
    | some v => exact ⟨some v, rfl⟩
  obtain ⟨o, lookup⟩ := total
  unfold parse.views.Input.spelling
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [show storage.Map.get _ _ _ _ _ _ _ _ _ = ok o from lookup, bind_ok]
  cases o with
  | none => exact ⟨none, rfl, by simp⟩
  | some val =>
    simp only [parse.views.Input.visible_constant, localLen, bind_ok, ↓reduceIte,
      env.Environment.impl.decls, storage.Map.contains_key, alloc.sync.Arc.deref]
    have row := envRows.map val
    unfold lookupDeclInMap at row
    rw [row, bind_ok]
    cases rows val <;> simp [parse.views.ModuleViews.visible, idle, core.bool.Bool.then_some, lookup]

/-- At the returned capture, positive reserved slots have the same names as in the live environment. -/
theorem input_context_envOK {inp out : parse.Input} {ctx : synthetic.Context} {rows}
    (live : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (cache : CachedContextOK inp)
    (unpacked : inp.env.name_map.flat = none) (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize)
    (capture : parse.views.Input.context inp = ok (ctx, out)) : EnvOK inp.t inp.env ctx rows := by
  obtain ⟨shape, same, _⟩ := input_context_fields cache.1 capture
  obtain ⟨reset, source, cached⟩ := input_context_cached cache capture
  refine { live with reservedNamed := ?_ }
  intro text n member resolves
  obtain ⟨o, spelling, lookup⟩ := idle_spelling (text := text) live.table unpacked idle localLen
  have sp : parse.views.Input.spelling out text = ok o := by rw [shape]; exact spelling
  have h := cached.2.2.2 reset source text (reserved_spelling member) o sp
  rw [← same, show out.env = inp.env by rw [shape], resolves] at h
  have nameSlot := lookup n (Result.ok_injective h).symm
  apply live.reservedNamed text n member
  rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), nameSlot, bind_ok]

end Layered.Check
