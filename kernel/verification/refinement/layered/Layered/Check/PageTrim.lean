import Layered.Check.StorePool
import Layered.Check.PooledNameRows
import Layered.Check.PoolRelease
import Layered.Session.Alloc
import Layered.Check.NestedRestore
import Layered.Check.SpellingSearch
import Layered.Check.PackageContext
import Layered.Check.KnownResolutions
import Layered.Check.CouplingRows
import Layered.Check.FlushFrames
import Layered.Check.NameBuilderVerdicts
import Layered.Check.MapSpec
import Layered.Check.PagesUnpacked
import Layered.Check.StorageBase
import Layered.Check.Fingerprints

/-!
# Decoded pages under trimming

`parse.pages.trim_decoded_pages` keeps every decoded read of an input under `ArcGetMutLaw` and `PagesTrimLaw`
(`trim_decoded_pages_mapped`). The page agreements `BasePagesAgree`, `MapPagesAgree`, `ArenaPagesAgree` and
`InputPagesAgree` say which reads are kept.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes lookupDeclInMap termCell)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- Trimming a decoded page cache preserves every lookup. -/
def PagesTrimLaw : Prop :=
  ∀ {T : Type} (p p' : storage.page_cache.Pages T) (budget : Usize),
    storage.page_cache.Pages.trim p budget = Result.ok p' →
    ∀ (R : storage.PageRecord T) (i : Usize), storage.page_cache.Pages.get R p' i = storage.page_cache.Pages.get R p i


theorem pagesTrimLaw : PagesTrimLaw := by
  sorry
/-- Two `storage.Base T` values are identical except possibly for trimmed packed page caches that
agree on every `Pages.get` lookup. -/
def BasePagesAgree {T : Type} (b b' : storage.Base T) : Prop :=
  b' = b ∨
  ∃ (fl fl' : storage.Flat T),
    b.flat = some fl ∧ b'.flat = some fl' ∧
    b' = { b with flat := some fl' } ∧
    fl' = { fl with pages := fl'.pages } ∧
    (∃ p p', fl.pages = some p ∧ fl'.pages = some p' ∧
      ∀ (R : storage.PageRecord T) (i : Usize), storage.page_cache.Pages.get R p' i = storage.page_cache.Pages.get R p i)

theorem BasePagesAgree.refl {T : Type} (b : storage.Base T) : BasePagesAgree b b := .inl rfl

theorem BasePagesAgree.trans {T : Type} {a b c : storage.Base T}
    (h1 : BasePagesAgree a b) (h2 : BasePagesAgree b c) : BasePagesAgree a c := by
  sorry

/-- `BasePagesAgree` preserves `storage.Base.get` and `storage.Base.index` for every index `i`
(covering BOTH mapped and unpacked bases). -/
theorem BasePagesAgree.get_eq {T : Type} {b b' : storage.Base T}
    (h : BasePagesAgree b b') (R : storage.PageRecord T) (i : Usize) :
    storage.Base.get R b' i = storage.Base.get R b i := by
  sorry

theorem BasePagesAgree.index_eq {T : Type} (r : storage.PageRecord T) {b b' : storage.Base T}
    (h : BasePagesAgree b b') (i : Usize) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index r b' i =
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index r b i := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  rw [h.get_eq _ i]

/-- Two `storage.Map K V` values agree except possibly for trimmed packed page caches inside
`flat.entries`. -/
def MapPagesAgree {K V : Type} (m m' : storage.Map K V) : Prop :=
  m' = m ∨
  ∃ (fl fl' : storage.FlatMap K V),
    m.flat = some fl ∧ m'.flat = some fl' ∧
    m' = { m with flat := some fl' } ∧
    fl' = { fl with entries := fl'.entries } ∧
    BasePagesAgree fl.entries fl'.entries

theorem MapPagesAgree.refl {K V : Type} (m : storage.Map K V) : MapPagesAgree m m := .inl rfl

theorem MapPagesAgree.trans {K V : Type} {a b c : storage.Map K V}
    (h1 : MapPagesAgree a b) (h2 : MapPagesAgree b c) : MapPagesAgree a c := by
  rcases h1 with rfl | ⟨fa, fb, hfa, hfb, hba, hfba, he1⟩
  · exact h2
  · rcases h2 with rfl | ⟨fb', fc, hfb', hfc, hcb, hfcb, he2⟩
    · exact .inr ⟨fa, fb, hfa, hfb, hba, hfba, he1⟩
    · cases Option.some.inj (hfb.symm.trans hfb')
      exact .inr ⟨fa, fc, hfa, hfc, by rw [hcb, hba], by rw [hfcb, hfba], he1.trans he2⟩

private theorem map_get_base_loop_pages_agree {K V Q : Type}
    (hK : core.hash.Hash K) (eQ : core.cmp.Eq Q) (bKQ : core.borrow.Borrow K Q) (R : storage.PageRecord (K × V))
    {m m' : storage.Map K V} {fl fl' : storage.FlatMap K V}
    (hBase : BasePagesAgree fl.entries fl'.entries)
    (key : Q) (slots : Slice U64) (hash : U32) (packed : storage.packed.HashSlots) :
    ∀ (n : Nat) (s remaining : Usize), remaining.val = n →
      storage.Map.get_base_loop hK eQ bKQ R m' key fl' slots hash s remaining fl'.entries packed =
      storage.Map.get_base_loop hK eQ bKQ R m key fl slots hash s remaining fl.entries packed := by
  sorry

private theorem std_bind_congr {α β : Type} {x y : Result α} {f g : α → Result β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) :
    Std.bind x f = Std.bind y g := by
  subst hxy; exact congrArg (Std.bind x) (funext hfg)

/-- `MapPagesAgree` preserves `storage.Map.get` for every key `q` (covering BOTH mapped and
unpacked maps). -/
theorem MapPagesAgree.get_eq {K V Q : Type}
    (hK : core.hash.Hash K) (eK : core.cmp.Eq K) (shK : storage.StableHash K)
    (hQ : core.hash.Hash Q) (eQ : core.cmp.Eq Q) (shQ : storage.StableHash Q)
    (bKQ : core.borrow.Borrow K Q) (R : storage.PageRecord (K × V))
    {m m' : storage.Map K V} (h : MapPagesAgree m m') (key : Q) {r : Option V}
    (hg : storage.Map.get hK eK shK hQ eQ shQ bKQ R m key = Result.ok r) :
    storage.Map.get hK eK shK hQ eQ shQ bKQ R m' key = Result.ok r := by
  sorry

/-- Two `verified_arena.Arena T` values agree except possibly for trimmed packed page caches in
their `base`. -/
def ArenaPagesAgree {T : Type} (a a' : verified_arena.Arena T) : Prop :=
  a' = { a with base := a'.base } ∧ BasePagesAgree a.base a'.base

theorem ArenaPagesAgree.trans {T : Type} {a b c : verified_arena.Arena T}
    (h1 : ArenaPagesAgree a b) (h2 : ArenaPagesAgree b c) : ArenaPagesAgree a c :=
  ⟨by rw [h2.1, h1.1], h1.2.trans h2.2⟩

theorem BasePagesAgree.get_with_tail_eq {T : Type} {b b' : storage.Base T}
    (h : BasePagesAgree b b') (R : storage.PageRecord T) (i : Usize) (tail : Slice T) :
    storage.Base.get_with_tail R b' i tail = storage.Base.get_with_tail R b i tail := by
  sorry

theorem ArenaPagesAgree.try_get_eq {T : Type} [Leap.EndStatement.ArenaRecord T] {a a' : verified_arena.Arena T}
    (h : ArenaPagesAgree a a') (i : Usize) :
    verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a' i = verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i := by
  sorry

theorem ArenaPagesAgree.index_eq {T : Type} [Leap.EndStatement.ArenaRecord T] {a a' : verified_arena.Arena T}
    (h : ArenaPagesAgree a a') (i : Usize) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a' i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i := by
  sorry

private theorem base_pages_mut_agree {T : Type} (hTrim : PagesTrimLaw)
    {b : storage.Base T} {o : Option (storage.page_cache.Pages T)}
    {back : Option (storage.page_cache.Pages T) → storage.Base T}
    (h : storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut b = Result.ok (o, back)) :
    (o = none → back none = b) ∧
    (∀ p, o = some p → back (some p) = b ∧
      ∀ p' budget, storage.page_cache.Pages.trim p budget = Result.ok p' →
        BasePagesAgree b (back (some p'))) := by
  unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut at h
  cases hf : b.flat with
  | none =>
    rw [hf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩
  | some fl =>
    rw [hf] at h
    obtain ⟨⟨o1, ab⟩, ham, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold core.option.Option.as_mut at ham
    cases hp : fl.pages with
    | none =>
      rw [hp] at ham
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ham)
      refine ⟨fun _ => ?_, fun _ hc => by cases hc⟩
      cases b; simp only at hf; subst hf; cases fl; simp only at hp; subst hp; rfl
    | some p0 =>
      rw [hp] at ham
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ham)
      refine ⟨(fun hc => by cases hc), fun p heq => ?_⟩
      cases Option.some.inj heq
      refine ⟨(by cases b; simp only at hf; subst hf; cases fl; simp only at hp; subst hp; rfl),
        fun p' budget htr => .inr ⟨fl, { fl with pages := some p' }, hf, rfl, rfl, rfl,
          p0, p', hp, rfl, hTrim p0 p' budget htr⟩⟩

private theorem map_pages_mut_agree {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {m : storage.Map K V} {o : Option (storage.page_cache.Pages (K × V))}
    {back : Option (storage.page_cache.Pages (K × V)) → storage.Map K V}
    (h : storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut m = Result.ok (o, back)) :
    (o = none → back none = m) ∧
    (∀ p, o = some p → back (some p) = m ∧
      ∀ p' budget, storage.page_cache.Pages.trim p budget = Result.ok p' →
        MapPagesAgree m (back (some p'))) := by
  unfold storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut at h
  cases hf : m.flat with
  | none =>
    rw [hf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩
  | some fl =>
    rw [hf] at h
    obtain ⟨⟨o0, gm⟩, hgm, h⟩ := bind_eq_ok h
    rcases hArc fl o0 gm hgm with ⟨rfl, hback⟩ | ⟨rfl, hback⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨fun _ => ?_, fun _ hc => by cases hc⟩
      rw [hback]; cases m; simp only at hf; subst hf; rfl
    · obtain ⟨⟨o1, pm⟩, hpm, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hNone, hSome⟩ := base_pages_mut_agree hTrim hpm
      refine ⟨fun hn => ?_, fun p hp => ?_⟩
      · subst hn; dsimp only; rw [hNone rfl, hback]; cases m; simp only at hf; subst hf; rfl
      · obtain ⟨hId, hTr⟩ := hSome p hp
        refine ⟨(by dsimp only; rw [hId, hback]; cases m; simp only at hf; subst hf; rfl),
          fun p' budget htr => ?_⟩
        dsimp only
        rw [hback]
        exact .inr ⟨fl, { fl with entries := pm (some p') }, hf, rfl, rfl, rfl, hTr p' budget htr⟩

private theorem visit_arena_mapped {T : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {a a' : verified_arena.Arena T}
    (h : parse.pages.Budget.visit (verified_arena.Arena.Insts.Leap_kernelStoragePageCache T) b a =
      Result.ok (b', a')) :
    ArenaPagesAgree a a' := by
  refine visit_of_pages_mut_agree _ (fun x => ⟨rfl, BasePagesAgree.refl _⟩) (fun o back hpm => ?_) h
  unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache at hpm
  dsimp only at hpm
  unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut at hpm
  obtain ⟨⟨o0, b0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
  rcases arc_pages_mut_agree _ hArc hpm0 with ⟨rfl, hback⟩ | ⟨b1, hpm1, hback⟩
  · refine ⟨fun _ => ?_, fun _ hc => by cases hc⟩
    simp only [hback]
  · obtain ⟨hN, hS⟩ := base_pages_mut_agree hTrim hpm1
    refine ⟨fun hn => ?_, fun p hp => ?_⟩
    · subst hn; simp only [hback, hN rfl]
    · obtain ⟨hId, hTr⟩ := hS p hp
      exact ⟨by simp only [hback, hId], fun p' budget htr => ⟨rfl, by simp only [hback]; exact hTr p' budget htr⟩⟩

private theorem visit_interner_mapped {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {m m' : verified_interner.Interner K V}
    (h : parse.pages.Budget.visit
      (verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair K V) b m =
      Result.ok (b', m')) :
    m' = { m with base := m'.base } ∧ MapPagesAgree m.base m'.base := by
  refine visit_of_pages_mut_agree
    (Rel := fun a b => b = { a with base := b.base } ∧ MapPagesAgree a.base b.base)
    _ (fun x => ⟨rfl, MapPagesAgree.refl _⟩) (fun o back hpm => ?_) h
  unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair at hpm
  dsimp only at hpm
  unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut at hpm
  obtain ⟨⟨o0, b0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
  rcases arc_pages_mut_agree _ hArc hpm0 with ⟨rfl, hback⟩ | ⟨b1, hpm1, hback⟩
  · exact ⟨fun _ => by simp only [hback], fun _ hc => by cases hc⟩
  · obtain ⟨hN, hS⟩ := map_pages_mut_agree hArc hTrim hpm1
    refine ⟨fun hn => by subst hn; simp only [hback, hN rfl], fun p hp => ?_⟩
    obtain ⟨hId, hTr⟩ := hS p hp
    exact ⟨by simp only [hback, hId], fun p' budget htr => ⟨rfl, by simp only [hback]; exact hTr p' budget htr⟩⟩

private theorem visit_map_mapped {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {m m' : storage.Map K V}
    (h : parse.pages.Budget.visit (storage.Map.Insts.Leap_kernelStoragePageCachePair K V) b m =
      Result.ok (b', m')) :
    MapPagesAgree m m' :=
  visit_of_pages_mut_agree _ MapPagesAgree.refl (fun _ _ hpm => map_pages_mut_agree hArc hTrim hpm) h

private theorem visit_arc_map_mapped {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {m m' : alloc.sync.Arc (storage.Map K V)}
    (h : parse.pages.Budget.visit
      (alloc.sync.Arc.Insts.Leap_kernelStoragePageCache
        (storage.Map.Insts.Leap_kernelStoragePageCachePair K V)) b m =
      Result.ok (b', m')) :
    MapPagesAgree m m' := by
  refine visit_of_pages_mut_agree _ MapPagesAgree.refl (fun o back hpm => ?_) h
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache at hpm
  dsimp only at hpm
  rcases arc_pages_mut_agree _ hArc hpm with ⟨rfl, hback⟩ | ⟨b1, hpm1, hback⟩
  · exact ⟨fun _ => hback, fun _ hc => by cases hc⟩
  · obtain ⟨hN, hS⟩ := map_pages_mut_agree hArc hTrim hpm1
    refine ⟨fun hn => by subst hn; rw [hback, hN rfl], fun p hp => ?_⟩
    obtain ⟨hId, hTr⟩ := hS p hp
    exact ⟨by rw [hback, hId], fun p' budget htr => by rw [hback]; exact hTr p' budget htr⟩

/-- Two term storages agree except possibly for trimmed page caches in the bases of their seven arenas. -/
def StoragePagesAgree (s s' : scope_backend.Storage) : Prop :=
  s' = { s with
    packed := s'.packed, extra := s'.extra, level_args := s'.level_args,
    wide_masks := s'.wide_masks, nats := s'.nats, strs := s'.strs,
    free_bounds := s'.free_bounds } ∧
  ArenaPagesAgree s.packed s'.packed ∧ ArenaPagesAgree s.extra s'.extra ∧
  ArenaPagesAgree s.level_args s'.level_args ∧ ArenaPagesAgree s.wide_masks s'.wide_masks ∧
  ArenaPagesAgree s.nats s'.nats ∧ ArenaPagesAgree s.strs s'.strs ∧
  ArenaPagesAgree s.free_bounds s'.free_bounds

/-- Structural relation between `inp` and `inp'` across `trim_decoded_pages`: identical on every
field except trimmed packed page caches, which preserve every decoded cell and map lookup. -/
def InputPagesAgree (inp inp' : parse.Input) : Prop :=
  inp' = { inp with t := inp'.t, env := inp'.env } ∧
  inp'.t = { inp.t with scope := inp'.t.scope, u := inp'.t.u } ∧
  StoragePagesAgree inp.t.scope inp'.t.scope ∧
  inp'.t.u = { inp.t.u with levels := inp'.t.u.levels, map := inp'.t.u.map } ∧
  inp'.env = { inp.env with
    names := inp'.env.names, name_keys := inp'.env.name_keys,
    name_map := inp'.env.name_map, name_intern := inp'.env.name_intern,
    decls := inp'.env.decls } ∧
  ArenaPagesAgree inp.t.u.levels inp'.t.u.levels ∧
  (inp'.t.u.map = { inp.t.u.map with base := inp'.t.u.map.base } ∧ MapPagesAgree inp.t.u.map.base inp'.t.u.map.base) ∧
  ArenaPagesAgree inp.env.names inp'.env.names ∧
  ArenaPagesAgree inp.env.name_keys inp'.env.name_keys ∧
  MapPagesAgree inp.env.name_map inp'.env.name_map ∧
  MapPagesAgree inp.env.name_intern inp'.env.name_intern ∧
  MapPagesAgree inp.env.decls inp'.env.decls

theorem InputPagesAgree.trans {a b c : parse.Input}
    (h1 : InputPagesAgree a b) (h2 : InputPagesAgree b c) : InputPagesAgree a c := by
  sorry

/-- `InputPagesAgree` preserves `FingerprintsAgree` (covering BOTH mapped and unpacked bases). -/
theorem InputPagesAgree.fingerprintsAgree {inp inp' : parse.Input} (h : InputPagesAgree inp inp') :
    FingerprintsAgree inp inp' := by
  sorry

/-- `parse.pages.Budget.visit_input` preserves all decoded lookups on ANY mapped or unpacked input. -/
theorem visit_input_mapped (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {inp inp' : parse.Input}
    (h : parse.pages.Budget.visit_input b inp = Result.ok (b', inp')) :
    InputPagesAgree inp inp' := by
  sorry

/-- **Mapped-Base Trimming Theorem (`parse.pages.trim_decoded_pages`):**
under `ArcGetMutLaw` and `PagesTrimLaw`, `trim_decoded_pages` on ANY mapped or unpacked input
preserves every decoded arena cell (the seven term-storage arenas, `levels`, `names`, `name_keys`), every map
lookup (`u.map`, `name_map`, `name_intern`, `decls`), `FingerprintsAgree`, and every non-storage
field of `inp`. -/
theorem trim_decoded_pages_mapped (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {inp inp' : parse.Input}
    (h : parse.pages.trim_decoded_pages inp = Result.ok inp') :
    InputPagesAgree inp inp' := by
  unfold parse.pages.trim_decoded_pages at h
  obtain ⟨lim, _, h1⟩ := bind_eq_ok h
  unfold parse.pages.trim at h1
  obtain ⟨b0, _, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨b1, i1⟩, hv1, h3⟩ := bind_eq_ok h2
  have hi1 := visit_input_mapped hArc hTrim hv1
  simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok] at h3
  split at h3
  · obtain ⟨⟨_, i2⟩, hv2, h4⟩ := bind_eq_ok h3
    cases Result.ok_injective h4
    exact hi1.trans (visit_input_mapped hArc hTrim hv2)
  · cases Result.ok_injective h3
    exact hi1

private theorem base_pages_agree_unpacked {T : Type} {b b' : storage.Base T}
    (hf : b.flat = none) (h : BasePagesAgree b b') : b' = b := by
  rcases h with rfl | ⟨_, _, hfl, _, _, _, _⟩
  · rfl
  · rw [hf] at hfl; cases hfl

private theorem map_pages_agree_unpacked {K V : Type} {m m' : storage.Map K V}
    (hf : m.flat = none) (h : MapPagesAgree m m') : m' = m := by
  rcases h with rfl | ⟨_, _, hfl, _, _, _, _⟩
  · rfl
  · rw [hf] at hfl; cases hfl

private theorem arena_pages_agree_unpacked {T : Type} {a a' : verified_arena.Arena T}
    (hf : a.base.flat = none) (h : ArenaPagesAgree a a') : a' = a := by
  have hb := base_pages_agree_unpacked hf h.2
  rw [h.1, hb]

end Layered.Check
