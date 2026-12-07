import Layered.Check.CallFacts
import Layered.Check.CheckBlockBasics
import Layered.Check.FlushOwner
import Layered.Check.FlushFields
import Layered.Check.StageTrack

/-!
# The cached context across the M1 calls

`CachedContextOK` of an input says that its cached spelling context, while no refresh is due, resolves every
kernel spelling as the input spells it now. A captured context is not live, so it resolves without reading
the environment (`resolve_nonlive_env`). A call that keeps the context therefore keeps the cache as long as,
whenever the cache's source is current after the call, it was current before and no spelling text changed
its spelling (`CachedContextOK.frame`).

The builders keep it: `level` and `node` change only the terms, and `str_name`/`num_name` intern a name,
which leaves the declarations and the install counter alone and binds a text only if it was unbound, to a
fresh name without a declaration (`intern_name_lookup`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms Layered.Nbe Leap.Refinement.Levels

namespace Layered.Check

/-- A call that keeps the context and does not lower the generation count keeps the cache, when after the
call a current source was current before and every spelling text spells as before. -/
theorem CachedContextOK.frame {inp inp' : parse.Input} (h : CachedContextOK inp)
    (hctx : inp'.context = inp.context) (hgen : inp.generations.val ≤ inp'.generations.val)
    (hspell : inp'.context_reset = false →
      inp'.context_source = (inp'.env.synthetic_installs, inp'.views.current, inp'.views.generation) →
      inp.context_reset = false ∧
        inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) ∧
        ∀ text, SpellingText text → parse.views.Input.spelling inp' text = parse.views.Input.spelling inp text) :
    CachedContextOK inp' := by
  obtain ⟨hres, hlive, hle, hsp⟩ := h
  refine ⟨fun i text o ht hk => ?_, by rw [hctx]; exact hlive, by rw [hctx]; exact hle.trans hgen,
    fun hr hs text hst o ho => ?_⟩
  · rw [hctx, resolve_nonlive_env (ev := inp.env) hlive]
    exact hres i text o ht (by rw [← hctx]; exact hk)
  · obtain ⟨hr0, hs0, heq⟩ := hspell hr hs
    rw [hctx, resolve_nonlive_env (ev := inp.env) hlive]
    exact hsp hr0 hs0 text hst o (by rw [← heq text hst]; exact ho)

/-- A call that changes only the terms keeps the cache. -/
theorem CachedContextOK.terms {inp : parse.Input} {t : term.Terms} (h : CachedContextOK inp) :
    CachedContextOK { inp with t := t } :=
  h.frame rfl le_rfl fun hr hs => ⟨hr, hs, fun _ _ => rfl⟩

/-- `parse.Input.level` keeps the cache. -/
theorem cached_level {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32} (h : CachedContextOK inp)
    (hrun : parse.Input.level inp lv = Result.ok (idx, inp')) : CachedContextOK inp' := by
  rw [(level_call hrun).2]
  exact h.terms

/-- `parse.Input.node` keeps the cache. -/
theorem cached_node {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} (h : CachedContextOK inp)
    (hrun : parse.Input.node inp nd = Result.ok (idx, inp')) : CachedContextOK inp' := by
  rw [(node_call hrun).2]
  exact h.terms

/-- On an unpacked name map, the lookup by a shared text reads what `nameGet` reads. -/
theorem nameGet_blanket {ev : env.Environment} (hflat : ev.name_map.flat = none) (q : Str) :
    storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) (alloc.sync.Arc.deref ev.name_map) q = nameGet ev q := by
  unfold nameGet storage.Map.get
  rw [hashmap_get _ _ _ (f := fun x => x) (fun _ => rfl) _ lawfulEq_arcStr,
    hashmap_get _ _ _ (f := fun x => x) (fun _ => rfl) _ lawfulEq_str]
  simp only [bind_ok, alloc.sync.Arc.deref, hflat, core.option.Option.is_none, Option.isNone, ↓reduceIte]

/-- `Environment::intern_name` binds a text only if it was unbound, and then to the returned name, which is
fresh. -/
theorem intern_name_lookup {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (hflat : ev.name_map.flat = none) (h : env.Environment.intern_name ev key = Result.ok (n, ev')) (q : Str) :
    nameGet ev' q = nameGet ev q ∨
      (nameGet ev q = Result.ok none ∧ nameGet ev' q = Result.ok (some n) ∧ n.val = arenaLen ev.names) := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hilen : i.val = arenaLen ev.names := arena_len_spec hnt.1 hi
  have hfresh : n0.val = arenaLen ev.names := (name_index_val hr hn0).trans hilen
  obtain ⟨⟨e, back⟩, hent, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl rfl
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, hV⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok hV
    cases s with
    | inr p =>
      simp only at h
      cases key1 with
      | Root =>
        simp only at hs
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl rfl
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      obtain ⟨display, -, htail⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at htail
      obtain ⟨_, -, hinsert⟩ := bind_eq_ok htail
      obtain ⟨entry2, -, h⟩ := bind_eq_ok hinsert
      obtain ⟨a, -, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.clone] at h
      obtain ⟨a2, -, h⟩ := bind_eq_ok h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl rfl
      · next hbf =>
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hmins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hb2⟩ := name_map_mut_eq hnm
        obtain ⟨hmap, -, -, -⟩ := hb2 m2
        have hmap' : alloc.sync.Arc.deref (nmb m2).name_map = m2 := by rw [hmap]; rfl
        have hget : nameGet (nmb m2) q = if q = display then Result.ok (some n0) else nameGet ev q := by
          unfold nameGet
          rw [hmap', map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
            (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hmins q, hm1]
        rw [hget]
        split_ifs with hq
        · subst hq
          refine .inr ⟨?_, rfl, hfresh⟩
          unfold storage.Map.contains_key at hb
          obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
          rw [nameGet_blanket hflat] at ho
          cases o with
          | none => exact ho
          | some _ =>
            cases Result.ok_injective hb
            exact absurd rfl hbf
        · exact .inl rfl

/-- Interning a name keeps the cache: the declarations, the install counter, the context and the views stay,
and a text that changes its lookup was unbound and is now bound to a fresh name without a declaration. -/
theorem cached_intern {inp : parse.Input} {ev' : env.Environment} {key : env.NameKey} {n : U32}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context} (h : CachedContextOK inp)
    (hnt : NameTablesOK inp.env)
    (hflat : inp.env.name_map.flat = none) (hE : EnvOK inp.t inp.env ctx rows)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hrun : env.Environment.intern_name inp.env key = Result.ok (n, ev')) :
    CachedContextOK { inp with env := ev' } := by
  have hk := intern_name_kept hrun
  have hsyn := intern_name_synthetic_installs hrun
  refine h.frame rfl le_rfl fun hr hs => ⟨hr, ?_, fun text _ => ?_⟩
  · rw [hs]
    simp only [hsyn]
  · rcases intern_name_lookup hnt hflat hrun text with heq | ⟨hold, hnew, hn⟩
    · exact spelling_eq_of_name_lookup (inp' := { inp with env := ev' }) (inp := inp) rfl hk.1 heq
    · have hrow : rows n = none := by
        cases hrn : rows n with
        | none => rfl
        | some d => exact absurd (hE.rowsNamed n d hrn) (by omega)
      have hvis : ∀ x : parse.Input, x.views = inp.views → parse.views.Input.visible_constant x n = Result.ok n := by
        intro x hx
        unfold parse.views.Input.visible_constant
        rw [hx, hloc]
        simp
      rw [spelling_rows (hE.table.kept hk) hnew, spelling_rows hE.table hold]
      simp only [spellingWithRows, hvis { inp with env := ev' } rfl, bind_ok, hrow, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, ite_self]

/-- `parse.Input.str_name` keeps the cache. -/
theorem cached_str_name {inp inp' : parse.Input} {pre n : U32} {part : Str} {rows : U32 → Option env.Decl}
    {ctx : synthetic.Context}
    (h : CachedContextOK inp) (hnt : NameTablesOK inp.env) (hflat : inp.env.name_map.flat = none)
    (hE : EnvOK inp.t inp.env ctx rows)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hrun : parse.Input.str_name inp pre part = Result.ok (n, inp')) : CachedContextOK inp' := by
  unfold parse.Input.str_name at hrun
  obtain ⟨⟨i, e⟩, he, hrun⟩ := bind_eq_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
  unfold env.Environment.str_name at he
  obtain ⟨_, _, he⟩ := bind_eq_ok he
  exact cached_intern h hnt hflat hE hloc he

/-- `parse.Input.num_name` keeps the cache. -/
theorem cached_num_name {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (h : CachedContextOK inp) (hnt : NameTablesOK inp.env) (hflat : inp.env.name_map.flat = none)
    (hE : EnvOK inp.t inp.env ctx rows)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hrun : parse.Input.num_name inp pre part = Result.ok (n, inp')) : CachedContextOK inp' := by
  unfold parse.Input.num_name at hrun
  obtain ⟨⟨i, e⟩, he, hrun⟩ := bind_eq_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
  unfold env.Environment.num_name at he
  exact cached_intern h hnt hflat hE hloc he

/-- The cache of an input depends only on its environment, context, generation count, reset flag, source and
views. -/
theorem CachedContextOK.congr {a b : parse.Input} (h : CachedContextOK a) (he : b.env = a.env)
    (hc : b.context = a.context) (hg : b.generations = a.generations) (hr : b.context_reset = a.context_reset)
    (hs : b.context_source = a.context_source) (hv : b.views = a.views) : CachedContextOK b :=
  h.frame hc (by rw [hg]) fun hr' hs' => ⟨by rw [← hr]; exact hr', by rw [← hs, hs', he, hv], fun text _ =>
    spelling_eq_of_name_lookup hv (by rw [he]) (by rw [he])⟩

/-- `parse.Input.install` of a safe declaration that does not submit keeps the cache: the checks before the
capture keep the cached context and its bookkeeping, the capture returns a clean cache at the current source,
and writing the row keeps it tracked. -/
theorem install_cached {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl} (hcache : CachedContextOK inp) (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hnt : NameTablesOK inp.env) (hflat : inp.env.name_map.flat = none) (hE : EnvOK inp.t inp.env inp.context rows)
    (hidle : inp.views.current = none)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNoSub : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) : CachedContextOK inp' := by
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u0 =>
    cases u0
    obtain ⟨b0, _, h⟩ := bind_eq_ok h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u1 =>
          cases u1
          obtain ⟨sVal, hsVal, hM⟩ := bind_eq_ok h
          cases sVal with
          | inr p =>
            have hErr : ∃ e, p.1 = .Err e := by
              cases value with
              | none => cases Result.ok_injective hsVal
              | some v =>
                obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Ok _ => cases Result.ok_injective hsVal
                | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
            obtain ⟨_, hpe⟩ := hErr
            have hp1 := (Prod.mk.inj (Result.ok_injective hM)).1
            rw [hpe] at hp1; cases hp1
          | inl value1 =>
            have hValSpec : value = value1 ∧ ∀ v, value = some v → TermClosed inp.t v := by
              cases value with
              | none =>
                cases Sum.inl.inj (Result.ok_injective hsVal)
                exact ⟨rfl, fun _ h0 => by cases h0⟩
              | some v =>
                obtain ⟨r2, hr2, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Err _ => cases Result.ok_injective hsVal
                | Ok u2 =>
                  cases u2
                  cases Sum.inl.inj (Result.ok_injective hsVal)
                  exact ⟨rfl, fun v' hv' => by cases Option.some.inj hv'; exact check_closed_ok hok hr2⟩
            have hValClosed := hValSpec.2
            have hveq1 : value1 = value := hValSpec.1.symm
            subst value1
            obtain ⟨unint, hunint, hM⟩ := bind_eq_ok hM
            have hunintFalse : unint = false := by
              rw [hSafe.1, hSafe.2] at hunint
              simp only [Bool.false_eq_true, ↓reduceIte] at hunint
              exact (Result.ok_injective hunint).symm
            subst hunintFalse
            obtain ⟨s1, hs1, hAfter1⟩ := bind_eq_ok hM
            have hS1All : match s1 with
                | Sum.inr p => ∃ e, p.1 = core.result.Result.Err e
                | Sum.inl (self1, k1, value2) => InputInstallCoreEq self1 inp ∧ k1 = d.kind ∧ value2 = value := by
              have hs := hs1
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              obtain ⟨s2, hs2, hEq⟩ := bind_eq_ok hs
              have hsEq : s2 = s1 := by
                cases s2 <;> exact Result.ok_injective hEq
              subst hsEq
              split at hs2
              · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨_, _, _⟩, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨r2, self1'⟩, hd2, hs2⟩ := bind_eq_ok hs2
                change (match r2 with | core.result.Result.Ok _ => _ | core.result.Result.Err _ => _) = _ at hs2
                have hC1' : InputInstallCoreEq self1' inp :=
                  (check_dependencies_for_install_core hd2).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, InputOuterEq.refl _⟩
                cases r2 with
                | Err e => dsimp only at hs2; cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                | Ok _ =>
                  dsimp only at hs2
                  obtain ⟨⟨r3, self2'⟩, hu3, hs2⟩ := bind_eq_ok hs2
                  have hC2' : InputInstallCoreEq self2' inp := (check_universe_scope_install_core hu3).trans hC1'
                  cases r3 with
                  | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                  | Ok _ =>
                    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                    have hs4Eq : s4 = s2 := by cases s4 <;> exact Result.ok_injective hs2
                    subst hs4Eq
                    cases value with
                    | none => cases Result.ok_injective hs4; exact ⟨hC2', rfl, rfl⟩
                    | some v2 =>
                      obtain ⟨⟨r4, self3'⟩, hd4, hs4⟩ := bind_eq_ok hs4
                      have hC3' : InputInstallCoreEq self3' inp := (check_dependencies_for_install_core hd4).trans hC2'
                      cases r4 with
                      | Err e => cases Result.ok_injective hs4; exact ⟨e, rfl⟩
                      | Ok _ =>
                        obtain ⟨⟨k, b2⟩, hkb, hs4⟩ := bind_eq_ok hs4
                        have hkEq : k = d.kind := by
                          rcases hKind with hk | ⟨_, _, hk, _⟩ | hk <;>
                          · rw [hk] at hkb ⊢
                            exact (Prod.mk.inj (Result.ok_injective hkb)).1.symm
                        cases b2 with
                        | false =>
                          cases Result.ok_injective hs4; exact ⟨hC3', hkEq, rfl⟩
                        | true =>
                          obtain ⟨⟨r5, self4'⟩, hu5, hs4⟩ := bind_eq_ok hs4
                          have hC4' : InputInstallCoreEq self4' inp := (check_universe_scope_install_core hu5).trans hC3'
                          cases r5 with
                          | Err e => cases Result.ok_injective hs4; exact ⟨e, rfl⟩
                          | Ok _ => cases Result.ok_injective hs4; exact ⟨hC4', hkEq, rfl⟩
              · obtain ⟨⟨r2, self1'⟩, hd2, hs2⟩ := bind_eq_ok hs2
                change (match r2 with | core.result.Result.Ok _ => _ | core.result.Result.Err _ => _) = _ at hs2
                have hC1' : InputInstallCoreEq self1' inp := check_dependencies_install_core hd2
                cases r2 with
                | Err e => dsimp only at hs2; cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                | Ok _ =>
                  dsimp only at hs2
                  obtain ⟨⟨r3, self2'⟩, hu3, hs2⟩ := bind_eq_ok hs2
                  have hC2' : InputInstallCoreEq self2' inp := (check_universe_scope_install_core hu3).trans hC1'
                  cases r3 with
                  | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                  | Ok _ =>
                    cases value with
                    | none => cases Result.ok_injective hs2; exact ⟨hC2', rfl, rfl⟩
                    | some v2 =>
                      obtain ⟨⟨r4, self3'⟩, hd4, hs2⟩ := bind_eq_ok hs2
                      have hC3' : InputInstallCoreEq self3' inp := (check_dependencies_install_core hd4).trans hC2'
                      cases r4 with
                      | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                      | Ok _ =>
                        obtain ⟨⟨k, b2⟩, hkb, hs2⟩ := bind_eq_ok hs2
                        have hkEq : k = d.kind := by
                          rcases hKind with hk | ⟨_, _, hk, _⟩ | hk <;>
                          · rw [hk] at hkb ⊢
                            exact (Prod.mk.inj (Result.ok_injective hkb)).1.symm
                        cases b2 with
                        | false =>
                          cases Result.ok_injective hs2; exact ⟨hC3', hkEq, rfl⟩
                        | true =>
                          obtain ⟨⟨r5, self4'⟩, hu5, hs2⟩ := bind_eq_ok hs2
                          have hC4' : InputInstallCoreEq self4' inp := (check_universe_scope_install_core hu5).trans hC3'
                          cases r5 with
                          | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                          | Ok _ => cases Result.ok_injective hs2; exact ⟨hC4', hkEq, rfl⟩
            have hS1Res := hS1All
            cases s1 with
            | inr p =>
              obtain ⟨_, hpe⟩ := hS1Res
              have hp1 := (Prod.mk.inj (Result.ok_injective hAfter1)).1
              rw [hpe] at hp1; cases hp1
            | inl tup =>
              rcases tup with ⟨self1, k1, value2⟩
              obtain ⟨hCore1, rfl, rfl⟩ := hS1Res
              obtain ⟨b2, _, hAfter1⟩ := bind_eq_ok hAfter1
              obtain ⟨s2, hs2, hAfter1⟩ := bind_eq_ok hAfter1
              cases s2 with
              | inr p =>
                exfalso
                have hp1 := (Prod.mk.inj (Result.ok_injective hAfter1)).1
                unwind hs2
                all_goals first
                  | (simp at hs2; done)
                  | (cases Result.ok_injective hs2; cases hp1)
              | inl tup2 =>
                rcases tup2 with ⟨self2, idOpt⟩
                have hCore2 : InputInstallCoreEq self2 self1 := by
                  unwind hs2 using [fingerprint_of_install_core]
                  all_goals first
                    | (simp at hs2; done)
                    | (cases Result.ok_injective hs2; exact InputInstallCoreEq.refl _)
                    | (have h0 := Sum.inl.inj (Result.ok_injective hs2)
                       obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                       clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])
                have hCore20 : InputInstallCoreEq self2 inp := hCore2.trans hCore1
                simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hAfter1
                obtain ⟨_, -, hAfter1⟩ := bind_eq_ok hAfter1
                obtain ⟨dg, _, hAfter1⟩ := bind_eq_ok hAfter1
                simp only [alloc.sync.Arc.new] at hAfter1
                obtain ⟨⟨ctx3, self3⟩, hctx3, hAfter1⟩ := bind_eq_ok hAfter1
                simp only [alloc.sync.Arc.clone] at hAfter1
                obtain ⟨⟨r2, e4⟩, hins, hAfter1⟩ := bind_eq_ok hAfter1
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective hAfter1)).1
                | Ok u2 =>
                  cases u2
                  obtain ⟨lim, _, hAfter1⟩ := bind_eq_ok hAfter1
                  obtain ⟨vJobs, hvJobs, hAfter1⟩ := bind_eq_ok hAfter1
                  have hrs := hCore20.2.2.2.2.2.2.1
                  simp only [Prod.mk.injEq] at hrs
                  have hx : CachedContextOK { self2 with dep_graph := dg } :=
                    hcache.congr hCore20.2.1 hCore20.2.2.2.2.1 hCore20.2.2.2.2.2.1 hrs.1 hrs.2 hCore20.vtf.1
                  obtain ⟨hreset3, hsrc3, hcache3⟩ := input_context_cached hx hctx3
                  obtain ⟨-, he3, -, hdef3, ho3, -⟩ := input_context_frame hctx3
                  have hv3 : self3.views = inp.views := ho3.2.2.2.2.1.trans hCore20.vtf.1
                  have henv3 : self3.env = inp.env := he3.trans hCore20.2.1
                  have hins' : env.Environment.insert self3.env { d with kind := d.kind, identity := idOpt } =
                      Result.ok (.Ok (), e4) := by
                    unfold env.Environment.insert
                    simp only [lift, alloc.sync.Arc.new, bind_ok]
                    exact hins
                  have T : CacheTrack self3 self3 :=
                    CacheTrack.start hcache3 hreset3 hsrc3
                      (SpellingRouteTotal.idle (by rw [hv3]; exact hidle) (by rw [hv3]; exact hloc))
                      (by rw [henv3]; exact hflat) (by rw [henv3]; exact hE.table) (by rw [henv3]; exact hnt)
                  have hmid : CachedContextOK { self3 with env := e4, jobs := vJobs } :=
                    (T.insert hins').congr rfl rfl rfl rfl rfl rfl |>.cached
                  have hlen : vJobs.val.length = inp.jobs.val.length + 1 := by
                    rw [Layered.Nbe.vec_push hvJobs, List.length_append, ho3.1, hCore20.2.2.2.2.2.2.2.1]
                    rfl
                  have hdefs : self3.defer_submit = inp.defer_submit := hdef3.trans hCore20.2.2.2.1
                  cases hds : self3.defer_submit with
                  | true =>
                    rw [hds] at hAfter1; simp only [↓reduceIte] at hAfter1
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                    exact hmid.congr rfl rfl rfl rfl rfl rfl
                  | false =>
                    rw [hds] at hAfter1; simp only [Bool.false_eq_true, ↓reduceIte] at hAfter1
                    split at hAfter1
                    · rename_i hge
                      exfalso
                      have hge' : parse.BATCH.val ≤ vJobs.val.length := by simpa [alloc.vec.Vec.len] using hge
                      rcases hNoSub with hdefT | hlt
                      · rw [← hdefs, hds] at hdefT; cases hdefT
                      · omega
                    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                      exact hmid.congr rfl rfl rfl rfl rfl rfl

/-- A successful `flush` keeps the cache: it keeps the cached context, its reset flag and source, the
generation count, the views, the declarations, the name map and the install counter. -/
theorem cached_flush
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {ctx : synthetic.Context} (h : CachedContextOK inp)
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (run : inp.flush = Result.ok (.Ok (), inp')) : CachedContextOK inp' := by
  obtain ⟨-, -, -, -, -, F⟩ := flush_owner_frame hPool hArcGetMut hMapErrOk hs hl hi hnt.flush hE run
  have hreset := (flush_verdict_fields hMapErrOk run).1
  obtain ⟨hsrc, hinst⟩ := flush_cache_fields hMapErrOk run
  refine h.frame F.context (by rw [F.generations]) fun hr hs' => ⟨by rw [← hreset]; exact hr, ?_, fun text _ => ?_⟩
  · rw [← hsrc, hs', hinst, F.views]
  · exact spelling_eq_of_name_lookup F.views F.decls (by unfold nameGet; rw [F.nameMap])

/-- A successful submission keeps the cache: it keeps the context, its source, generation and reset flag, the views,
and the declaration and name maps. -/
theorem cached_submit
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {ctx : synthetic.Context} (h : CachedContextOK inp)
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    {sb : Usize} (run : inp.submit sb = Result.ok (.Ok (), inp')) : CachedContextOK inp' := by
  have F := submit_owner_frame hPool hArcGetMut hMapErrOk hs hl hi hnt.flush hE run
  obtain ⟨hsrc, hreset, hinst⟩ := submit_cache_fields hMapErrOk run
  refine h.frame F.context (by rw [F.generations]) fun hr hs' => ⟨by rw [← hreset]; exact hr, ?_, fun text _ => ?_⟩
  · rw [← hsrc, hs', hinst, F.views]
  · exact spelling_eq_of_name_lookup F.views F.decls (by unfold nameGet; rw [F.nameMap])

/-- An identical redeclaration returns the input unchanged and so keeps the cache. -/
theorem cached_declare_identical
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : declaration.Declaration} (h : CachedContextOK inp)
    (hidle : inp.views.current = none)
    (hIdent : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true))
    (hRust : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) : CachedContextOK inp' := by
  obtain ⟨-, -, -, -, hc⟩ := declare_ok_dispatch hMapErr1 hidle hRust
  rcases hc with ⟨-, rfl⟩ | ⟨hf, -⟩
  · exact h
  · rw [hIdent] at hf
    simp at hf

/-- A safe constant that does not submit keeps the cache. -/
theorem cached_declare_const
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : declaration.Declaration} {rows : U32 → Option env.Decl}
    (h : CachedContextOK inp) (hok : StoreOK inp.t.u.levels inp.t.scope) (hnt : NameTablesOK inp.env)
    (hflat : inp.env.name_map.flat = none) (hE : EnvOK inp.t inp.env inp.context rows)
    (hidle : inp.views.current = none)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafeDecl :
      (∃ sig, d = .Axiom sig false) ∨
      (∃ sig val hints, d = .Definition sig val hints .Safe) ∨
      (∃ sig val, d = .Theorem sig val) ∨
      (∃ sig val, d = .Opaque sig val false))
    (hNoSubmit : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val)
    (hFresh : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false))
    (hRust : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) : CachedContextOK inp' := by
  obtain ⟨-, -, -, -, hCases⟩ := declare_ok_dispatch hMapErr1 hidle hRust
  rcases hCases with ⟨hid, -⟩ | ⟨-, hArm⟩
  · rw [hFresh] at hid
    simp at hid
  · rcases hSafeDecl with ⟨sig, rfl⟩ | ⟨sig, val, hints, rfl⟩ | ⟨sig, val, rfl⟩ | ⟨sig, val, rfl⟩
    · obtain ⟨d0, hsig, hinstC⟩ := hArm
      obtain ⟨_, _, _, hk, hu, hp, _⟩ := signature_into_decl_ok hsig
      exact install_cached h hok hnt hflat hE hidle hloc ⟨hu, hp⟩ (.inl hk) hNoSubmit hinstC
    · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
      obtain ⟨_, _, _, hk, hu, hp, _⟩ := signature_into_decl_ok hsig
      exact install_cached h hok hnt hflat hE hidle hloc ⟨hu, hp⟩ (.inr (.inl ⟨val, hints, hk, rfl⟩)) hNoSubmit hinstC
    · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
      obtain ⟨_, _, _, hk, hu, hp, _⟩ := signature_into_decl_ok hsig
      exact install_cached h hok hnt hflat hE hidle hloc ⟨hu, hp⟩ (.inr (.inr hk)) hNoSubmit hinstC
    · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
      obtain ⟨_, _, _, hk, hu, hp, _⟩ := signature_into_decl_ok hsig
      exact install_cached h hok hnt hflat hE hidle hloc ⟨hu, hp⟩ (.inr (.inr hk)) hNoSubmit hinstC

/-- `finish_package` keeps the cached context's source. -/
theorem finish_package_source {inp : parse.Input} {r} {p : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input}
    (h : parse.Input.finish_package inp r = Result.ok p) : p.2.context_source = inp.context_source := by
  unfold parse.Input.finish_package at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

/-- `check_dependencies` keeps a tracked cache. -/
theorem check_dependencies_track {inp out : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies inp e = Result.ok (r, out)) (T : CacheTracked inp) : CacheTracked out := by
  have c := check_dependencies_install_core h
  have hrs := c.2.2.2.2.2.2.1
  simp only [Prod.mk.injEq] at hrs
  exact T.congr c.2.1 c.2.2.2.2.1 c.vtf.1 hrs.1 hrs.2 c.2.2.2.2.2.1

theorem validate_all_loop0_loop0_track («name» : U32) (iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
    (name1 : U32) (declaration1 : alloc.sync.Arc env.Decl) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule)
    (b : Bool) (i4 i5 : U32) (v : alloc.vec.Vec U32) (i6 : U32) (b1 b2 : Bool)
    (o : Option (alloc.sync.Arc env.Identity)) :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input)
      (res : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.validate_all_loop0_loop0 iter input «name» iter1 name1 declaration1 i i1 i2 i3 rules b i4 i5 v i6
        b1 b2 o = Result.ok res →
      CacheTracked input → CacheTracked (match res with | .inl x => x | .inr p => p.2) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h T
  obtain ⟨⟨o1, iter2⟩, -, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o1 with
  | none => cases Result.ok_injective h; exact T
  | some rule =>
    obtain ⟨⟨r, input1⟩, hcd, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have T1 := check_dependencies_track hcd T
    cases r with
    | Ok _ => exact ih _ _ _ h T1
    | Err _ => cases Result.ok_injective h; exact T1

theorem validate_all_loop0_track :
    ∀ (iter : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (input : parse.Input)
      (res : (core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.validate_all_loop0 iter input = Result.ok res → CacheTracked input → CacheTracked res.2 := by
  partial_induct inductive.validate_all_loop0
  intro loop ih iter input res h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; exact T
  | some nm =>
    obtain ⟨m, -, h⟩ := bind_eq_ok h
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      obtain ⟨e1, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact T
    | Ok val =>
      simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.deref, bind_ok] at h
      obtain ⟨⟨r1, input1⟩, hcd, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have T1 := check_dependencies_track hcd T
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact T1
      | Ok _ =>
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hS : (∀ p, s = .inl p → CacheTracked p.1) ∧ (∀ p, s = .inr p → CacheTracked p.2) := by
          split at hs
          · obtain ⟨iter2, -, hs⟩ := bind_eq_ok hs
            obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
            have L := validate_all_loop0_loop0_track _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs1 T1
            cases s1 with
            | inl i5 =>
              cases Result.ok_injective hs
              exact ⟨fun p hp => (by cases hp; exact L), fun p hp => (by cases hp)⟩
            | inr q =>
              cases Result.ok_injective hs
              exact ⟨fun _ hp => (by cases hp), fun p hp => (by cases hp; exact L)⟩
          · cases Result.ok_injective hs
            exact ⟨fun p hp => (by cases hp; exact T1), fun p hp => (by cases hp)⟩
        cases s with
        | inr p =>
          have Tp := hS.2 p rfl
          cases Result.ok_injective h
          exact Tp
        | inl p =>
          obtain ⟨input2, iter2⟩ := p
          have T2 : CacheTracked input2 := hS.1 _ rfl
          try simp only [Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨⟨ctx, input3⟩, hctx, h⟩ := bind_eq_ok h
          try simp only [Aeneas.Std.uncurry_apply_pair] at h
          have T3 := T2.capture hctx
          obtain ⟨⟨r2, t⟩, -, h⟩ := bind_eq_ok h
          try simp only [Aeneas.Std.uncurry_apply_pair] at h
          have T4 : CacheTracked { input3 with t } := T3.congr rfl rfl rfl rfl rfl rfl
          cases r2 with
          | Ok _ => exact ih _ _ _ h T4
          | Err _ => cases Result.ok_injective h; exact T4

/-- `validate_all` keeps a tracked cache: dependency checks frame it, each validation captures the context and
writes only the terms. -/
theorem validate_all_track {inp out : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all inp used = Result.ok (r, out)) (T : CacheTracked inp) : CacheTracked out := by
  unfold inductive.validate_all at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact validate_all_loop0_track _ _ _ h T

end Layered.Check
