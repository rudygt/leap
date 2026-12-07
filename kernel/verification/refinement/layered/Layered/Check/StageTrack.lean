import Layered.Check.SpellTrack
import Layered.Check.GenerateInner
import Layered.Check.FreshUniverse
import Layered.Check.CheckBlockBasics
import Layered.Check.GenerateInnerCalls

/-!
# A clean context cache along an inductive block

Each step of an inductive block either captures the context afresh, which starts a new track, or writes rows, replaces present rows, interns a name that is not a spelling, or leaves the environment and the context fields alone. `CacheTracked` (the input's cached context is tracked from some fresh capture) survives all of them, so the cache is clean at every stage entry and at the block's end.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- The input's cached context is tracked from a fresh capture. -/
def CacheTracked (inp : parse.Input) : Prop := ∃ cap, CacheTrack cap inp

theorem CacheTracked.cached {inp : parse.Input} (T : CacheTracked inp) : CachedContextOK inp :=
  T.elim fun _ T => T.cached

theorem CacheTracked.congr {inp inp' : parse.Input} (T : CacheTracked inp) (he : inp'.env = inp.env)
    (hc : inp'.context = inp.context) (hv : inp'.views = inp.views) (hr : inp'.context_reset = inp.context_reset)
    (hs : inp'.context_source = inp.context_source) (hg : inp'.generations = inp.generations) :
    CacheTracked inp' :=
  T.elim fun cap T => ⟨cap, T.congr he hc hv hr hs hg⟩

theorem CacheTracked.insertAny {inp : parse.Input} {d : env.Decl} {e : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (T : CacheTracked inp)
    (hi : env.Environment.insert inp.env d = ok (r, e)) : CacheTracked { inp with env := e } :=
  T.elim fun cap T => ⟨cap, T.insertAny hi⟩

theorem CacheTracked.capture {inp out : parse.Input} {ctx : synthetic.Context} (T : CacheTracked inp)
    (h : parse.views.Input.context inp = ok (ctx, out)) : CacheTracked out :=
  T.elim fun _ T => ⟨out, T.capture h⟩

theorem CacheTracked.package {inp taken : parse.Input} {ctx : synthetic.Context} {store : nbe.Store}
    (T : CacheTracked inp) (h : parse.Input.package_store inp ctx = ok (store, taken)) : CacheTracked taken := by
  obtain ⟨_, _, _, rfl, _⟩ := package_store_fields h
  exact T.congr rfl rfl rfl rfl rfl rfl

/-- Replacing a present row keeps the track from the same capture. -/
theorem CacheTrack.replace {cap inp out : parse.Input} {d : env.Decl} (T : CacheTrack cap inp)
    (hp : ∃ x, lookupDeclInMap inp.env.decls d.name = ok (some x)) (h : inductive.replace inp d = ok out) :
    CacheTrack cap out := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hpu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨rows0, rows, N, hr0, hrw, S⟩ := T.track
  obtain ⟨hrw', hn, hm, hk, hint⟩ := env_put_rows hrw hpu rfl rfl rfl rfl rfl
  obtain ⟨x, hx⟩ := hp
  have hpres : ∀ n, (Function.update rows d.name (some d) n).isSome = (rows n).isSome := fun n => by
    by_cases hn' : n = d.name
    · rw [hn']
      have := hrw.map d.name
      rw [hx] at this
      rw [Function.update_self, ← Result.ok_injective this]; rfl
    · rw [Function.update_of_ne hn']
  have S' := (S.keep (env_put_installs hpu) fun text _ => by unfold nameGet; rw [hm]).rowsPresent hpres
  exact ⟨T.cache, T.reset, T.source, T.route, T.unpacked, ⟨rows0, _, N, hr0, hrw', S'⟩,
    T.tables.congr hn hm hk hint, by rw [hm]; exact T.flat, T.context, T.views, T.resetEq, T.sourceEq,
    T.generations⟩

/-- A tracking predicate: it follows every step that keeps the track from the same capture and a fresh capture,
and gives a track. The stages below hold for every tracking predicate. -/
structure TrackPred (P : parse.Input → Prop) : Prop where
  keep : ∀ {inp out : parse.Input}, P inp → (∀ cap, CacheTrack cap inp → CacheTrack cap out) → P out
  capture : ∀ {inp out : parse.Input} {ctx : synthetic.Context}, P inp →
    parse.views.Input.context inp = ok (ctx, out) → P out
  tracked : ∀ {inp : parse.Input}, P inp → CacheTracked inp

theorem cacheTracked_trackPred : TrackPred CacheTracked :=
  ⟨fun T f => T.elim fun cap Tc => ⟨cap, f cap Tc⟩, fun T h => T.capture h, id⟩

/-- The input's cached context is tracked from a fresh capture whose spellings are those of `e0`. -/
def CacheTrackedAt (e0 : env.Environment) (inp : parse.Input) : Prop :=
  ∃ cap, CacheTrack cap inp ∧ ∀ text, SpellingText text → nameGet cap.env text = nameGet e0 text

/-- An input tracked from `e0` has `e0`'s spellings. -/
theorem CacheTrackedAt.names {e0 : env.Environment} {inp : parse.Input} (T : CacheTrackedAt e0 inp) :
    ∀ text, SpellingText text → nameGet inp.env text = nameGet e0 text := by
  obtain ⟨cap, Tc, ha⟩ := T
  obtain ⟨_, _, _, _, _, S⟩ := Tc.track
  exact fun text hs => (S.names text hs).trans (ha text hs)

/-- A tracked input is tracked from its own spellings. -/
theorem CacheTracked.at {inp : parse.Input} (T : CacheTracked inp) : CacheTrackedAt inp.env inp := by
  obtain ⟨cap, Tc⟩ := T
  obtain ⟨_, _, _, _, _, S⟩ := Tc.track
  exact ⟨cap, Tc, fun text hs => (S.names text hs).symm⟩

theorem cacheTrackedAt_trackPred (e0 : env.Environment) : TrackPred (CacheTrackedAt e0) where
  keep T f := T.elim fun cap ⟨Tc, ha⟩ => ⟨cap, f cap Tc, ha⟩
  capture {inp out ctx} T h := by
    have hn := CacheTrackedAt.names T
    obtain ⟨cap, Tc, -⟩ := T
    refine ⟨out, Tc.capture h, fun text hs => ?_⟩
    obtain ⟨shape, -⟩ := input_context_progress h
    rw [shape]
    exact hn text hs
  tracked T := T.elim fun cap ⟨Tc, _⟩ => ⟨cap, Tc⟩

namespace TrackPred

variable {P : parse.Input → Prop} (hP : TrackPred P)
include hP

theorem congr {inp inp' : parse.Input} (T : P inp) (he : inp'.env = inp.env)
    (hc : inp'.context = inp.context) (hv : inp'.views = inp.views) (hr : inp'.context_reset = inp.context_reset)
    (hs : inp'.context_source = inp.context_source) (hg : inp'.generations = inp.generations) : P inp' :=
  hP.keep T fun _ Tc => Tc.congr he hc hv hr hs hg

theorem insertAny {inp : parse.Input} {d : env.Decl} {e : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (T : P inp)
    (hi : env.Environment.insert inp.env d = ok (r, e)) : P { inp with env := e } :=
  hP.keep T fun _ Tc => Tc.insertAny hi

theorem package {inp taken : parse.Input} {ctx : synthetic.Context} {store : nbe.Store}
    (T : P inp) (h : parse.Input.package_store inp ctx = ok (store, taken)) : P taken := by
  obtain ⟨_, _, _, rfl, _⟩ := package_store_fields h
  exact hP.congr T rfl rfl rfl rfl rfl rfl

theorem replace {inp out : parse.Input} {d : env.Decl} (T : P inp)
    (hp : ∃ x, lookupDeclInMap inp.env.decls d.name = ok (some x)) (h : inductive.replace inp d = ok out) : P out :=
  hP.keep T fun _ Tc => Tc.replace hp h

end TrackPred

theorem CacheTracked.replace {inp out : parse.Input} {d : env.Decl} (T : CacheTracked inp)
    (hp : ∃ x, lookupDeclInMap inp.env.decls d.name = ok (some x)) (h : inductive.replace inp d = ok out) :
    CacheTracked out :=
  cacheTracked_trackPred.replace T hp h

theorem declare_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
    (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
    inductive.declare_loop iter inp = ok res → P inp → P res.2 := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact T
  | some d =>
    obtain ⟨d1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
    have T' := hP.insertAny T hins
    cases r with
    | Ok _ => exact ih _ _ _ h T'
    | Err _ => cases Result.ok_injective h; exact T'

theorem declare_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {decls : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare inp decls = ok (r, out)) (T : P inp) : P out := by
  unfold inductive.declare at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact declare_loop_trackP hP _ _ _ h T


theorem declare_track {inp out : parse.Input} {decls : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare inp decls = ok (r, out)) (T : CacheTracked inp) : CacheTracked out :=
  declare_trackP cacheTracked_trackPred h T
theorem declare_constructors_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) (np : Usize) : ∀ (iter : core.slice.iter.Iter inductive.Ctor)
    (inp : parse.Input) (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
    inductive.declare_constructors_loop iter inp np = ok res → P inp → P res.2 := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact T
  | some c =>
    obtain ⟨d1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
    have T' := hP.insertAny T hins
    cases r with
    | Ok _ => exact ih _ _ _ h T'
    | Err _ => cases Result.ok_injective h; exact T'

theorem declare_constructors_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_constructors inp ctors np = ok (r, out)) (T : P inp) : P out := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact declare_constructors_loop_trackP hP np _ _ _ h T


theorem declare_constructors_track {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_constructors inp ctors np = ok (r, out)) (T : CacheTracked inp) : CacheTracked out :=
  declare_constructors_trackP cacheTracked_trackPred h T
theorem declare_checked_inductives_loop_track (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (recursive : Bool) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error
        error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = ok out →
      ∀ cap, CacheTrack cap inp → CacheTrack cap (match out with | .inl i => i | .inr p => p.2) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out h cap T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact T
  | some p =>
    obtain ⟨i1, index⟩ := p
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨sres, hs, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨e, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact T
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      iterate 7 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r, e⟩, hins, hs⟩ := bind_eq_ok hs
      have T' := T.insertAny hins
      cases r with
      | Ok _ =>
        cases Result.ok_injective hs
        exact ih _ _ _ h cap T'
      | Err _ =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact T'

/-- Declaring the checked inductive types keeps the cache tracked from the same capture. -/
theorem declare_checked_inductives_trackAt {cap inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {index_levels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = ok (r, out))
    (T : CacheTrack cap inp) : CacheTrack cap out := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  change (if core.option.Option.is_none o then _ else _) = _ at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact T
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have T' := declare_checked_inductives_loop_track _ _ _ _ _ _ _ _ hs cap T
    cases s with
    | inl i => cases Result.ok_injective h; exact T'
    | inr p => cases Result.ok_injective h; exact T'

theorem declare_checked_inductives_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {index_levels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = ok (r, out))
    (T : P inp) : P out :=
  hP.keep T fun _ Tc => declare_checked_inductives_trackAt h Tc


theorem declare_checked_inductives_track {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {index_levels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = ok (r, out))
    (T : CacheTracked inp) : CacheTracked out :=
  declare_checked_inductives_trackP cacheTracked_trackPred h T
/-- A row write keeps every present row present. -/
theorem env_put_present {ev ev' : env.Environment} {d : env.Decl} {rows : U32 → Option env.Decl}
    (h : EnvRows ev rows) (hpu : env.Environment.put ev d = ok ev') {n : U32}
    (hn : ∃ x, lookupDeclInMap ev.decls n = ok (some x)) : ∃ x, lookupDeclInMap ev'.decls n = ok (some x) := by
  obtain ⟨x, hx⟩ := hn
  have hrw' := (env_put_rows h hpu rfl rfl rfl rfl rfl).1
  have hrd : some x = rows n := Result.ok_injective (hx.symm.trans (h.map n))
  by_cases heq : n = d.name
  · exact ⟨d, by rw [hrw'.map, heq, Function.update_self]⟩
  · exact ⟨x, by rw [hrw'.map, Function.update_of_ne heq, ← hrd]⟩

theorem install_rules_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) : ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
    inductive.install_rules_loop iter inp = ok out → P inp →
    (∀ d ∈ iter.slice.val.drop iter.i, ∃ x, lookupDeclInMap inp.env.decls d.name = ok (some x)) →
    P out := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out h T hp
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  next hlt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd1
    subst this
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    have T' := hP.replace T (hp _ (by rw [hdrop]; exact List.mem_cons_self)) hrep
    unfold inductive.replace at hrep
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hrep
    obtain ⟨e, hpu, hrep⟩ := bind_eq_ok hrep
    cases Result.ok_injective hrep
    refine ih _ _ _ h T' fun d hd => ?_
    obtain ⟨cap, Tc⟩ := hP.tracked T
    obtain ⟨rows0, rows, N, -, hrw, -⟩ := Tc.track
    exact env_put_present hrw hpu (hp d (by rw [hdrop]; exact List.mem_cons_of_mem _ hd))
  next =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact T

theorem spellingStrings_head {K : String} (hK : K ∈ spellingStrings) :
    ((toStr K).val.map (·.val)).head? ≠ some 117 := by
  simp only [spellingStrings, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [toStr_ascii (lit_fits _ (by decide)) (by decide)]; decide)

/-- `inductive::fresh_universe` (`inductive.rs:1393-1402`) interns a name starting with `u`, so no spelling
text changes its slot, and the synthetic install counter and the name map's flat table stay. -/
theorem fresh_universe_spell {ev ev' : env.Environment} {ps : Slice U32} {n : U32} (hnt : NameTablesOK ev)
    (h : inductive.fresh_universe ev ps = ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ K ∈ spellingStrings, nameGet ev' (toStr K) = nameGet ev (toStr K)) ∧
      ev'.synthetic_installs = ev.synthetic_installs ∧ ev'.name_map.flat = ev.name_map.flat ∧
      ArenaExtends ev.name_keys ev'.name_keys := by
  unfold inductive.fresh_universe at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0' : s0 = "u" := stringOfStr_toStr (lit_fits _ (by decide)) hs0
  subst hs0'
  obtain ⟨out, hout, h⟩ := bind_eq_ok h
  obtain ⟨hU, -⟩ := fresh_universe_loop_ok ps ev hnt.1 _ _ _ hout (.inl rfl)
  obtain ⟨enc, henc, h⟩ := bind_eq_ok h
  simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref] at henc
  obtain ⟨hhead, hchars⟩ := universeText_chars hU
  have hmap := strOfString_ascii henc fun c hc => (hchars c hc).1
  have hencHead : (enc.val.map (·.val)).head? = some 117 := by
    rw [hmap, List.head?_map, hhead]; rfl
  have hne : enc.val ≠ [] := fun he => by rw [he] at hencHead; simp at hencHead
  have h35 : ∀ x, enc.val.head? = some x → x.val ≠ 35 := fun x hx => by
    rw [List.head?_map, hx] at hencHead
    simp at hencHead
    omega
  have hb : ∀ x ∈ enc.val, x.val ≠ 46 ∧ x.val ≠ 194 := fun x hx => by
    have hm : x.val ∈ out.toList.map Char.toNat := by rw [← hmap]; exact List.mem_map_of_mem hx
    obtain ⟨c, hc, hcx⟩ := List.mem_map.mp hm
    have := hchars c hc
    omega
  unfold env.Environment.name at h
  obtain ⟨m0, hm0, h⟩ := bind_eq_ok h
  simp only [lift] at hm0
  cases Result.ok_injective hm0
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    cases Result.ok_injective h
    exact ⟨hnt, fun _ _ => rfl, rfl, rfl, ArenaExtends.refl _⟩
  | none =>
    obtain ⟨bytes, hbytes, h⟩ := bind_eq_ok h
    simp only [core.str.Str.as_bytes] at hbytes
    cases Result.ok_injective hbytes
    have hpos : 0 < enc.val.length := List.length_pos_iff.mpr hne
    have hstr := (name_loop_plain enc enc ev 0#u32 0#usize 0#usize (n, ev') h rfl (fun x hx => (hb x hx).1)
      hpos).2 (Nat.zero_le _) rfl rfl
    obtain ⟨hnt', hgets, -, hxk⟩ := str_name_tables hnt hstr
    unfold env.Environment.str_name at hstr
    obtain ⟨a, ha, hstr⟩ := bind_eq_ok hstr
    simp only [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at ha
    cases Result.ok_injective ha
    obtain ⟨-, -, hflat⟩ := intern_name_shape hnt hstr
    have hdisp : ∀ ev0 d, keyDisplay ev0 (.Str 0#u32 enc) = ok (some d) → d = enc :=
      fun _ _ hd => keyDisplay_root_plain hd hne h35 hb
    refine ⟨hnt', fun K hK => ?_, intern_name_synthetic_installs hstr, hflat, hxk⟩
    rcases hgets (toStr K) with h1 | ⟨d, hd, hq, -⟩
    · exact h1
    · rw [hdisp _ _ hd] at hq
      exact absurd (by rw [hq]; exact hencHead) (spellingStrings_head hK)

theorem CacheTrack.fresh_universe {cap inp : parse.Input} {ev' : env.Environment} {ps : Slice U32} {n : U32}
    (T : CacheTrack cap inp) (h : inductive.fresh_universe inp.env ps = ok (n, ev')) :
    CacheTrack cap { inp with env := ev' } := by
  obtain ⟨hnt', hsp, hinst, hflat, -⟩ := fresh_universe_spell T.tables h
  obtain ⟨hd, hcc⟩ := (fresh_universe_interns h).1
  obtain ⟨rows0, rows, N, hr0, hrw, S⟩ := T.track
  have hrw' : EnvRows ev' rows := hrw.kept ⟨hd, hcc⟩
  have S' := S.keep hinst fun text hst => by
    obtain ⟨K, hK, rfl⟩ := spellingText_mem hst
    exact hsp K hK
  exact ⟨T.cache, T.reset, T.source, T.route, T.unpacked, ⟨rows0, rows, N, hr0, hrw', S'⟩, hnt',
    by change ev'.name_map.flat = none; rw [hflat]; exact T.flat, T.context, T.views, T.resetEq, T.sourceEq,
    T.generations⟩

theorem TrackPred.fresh_universe {P : parse.Input → Prop} (hP : TrackPred P) {inp : parse.Input}
    {ev' : env.Environment} {ps : Slice U32} {n : U32} (T : P inp)
    (h : inductive.fresh_universe inp.env ps = ok (n, ev')) : P { inp with env := ev' } :=
  hP.keep T fun _ Tc => Tc.fresh_universe h

theorem CacheTracked.fresh_universe {inp : parse.Input} {ev' : env.Environment} {ps : Slice U32} {n : U32}
    (T : CacheTracked inp) (h : inductive.fresh_universe inp.env ps = ok (n, ev')) :
    CacheTracked { inp with env := ev' } :=
  cacheTracked_trackPred.fresh_universe T h

theorem check_recursor_rules_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_recursor_rules inp d = ok (r, out)) (T : P inp) : P out := by
  unfold inductive.check_recursor_rules at h
  obtain ⟨⟨ctx, i1⟩, hc, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨st, i2⟩, hp, h⟩ := bind_eq_ok h
  have T2 := hP.package (hP.capture T hc) hp
  obtain ⟨⟨t, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, ck1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s⟩, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hP.congr T2 rfl rfl rfl rfl rfl rfl

theorem check_computation_rules_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
    (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
    inductive.check_computation_rules_loop iter inp = ok res → P inp → P res.2 := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih iter inp res h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact T
  | some d =>
    obtain ⟨⟨r, i1⟩, hc, h⟩ := bind_eq_ok h
    have T' := check_recursor_rules_trackP hP hc T
    cases r with
    | Ok _ => exact ih _ _ _ h T'
    | Err _ => cases Result.ok_injective h; exact T'

theorem check_computation_rules_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {decls : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_computation_rules inp decls = ok (r, out)) (T : P inp) : P out := by
  unfold inductive.check_computation_rules at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact check_computation_rules_loop_trackP hP _ _ _ h T

theorem install_rules_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {decls : Slice env.Decl}
    (h : inductive.install_rules inp decls = ok out) (T : P inp)
    (hp : ∀ d ∈ decls.val, ∃ x, lookupDeclInMap inp.env.decls d.name = ok (some x)) : P out := by
  unfold inductive.install_rules at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨inp1, hl, h⟩ := bind_eq_ok h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hP.congr (install_rules_loop_trackP hP _ _ _ hl T (by simpa using hp)) rfl rfl rfl rfl rfl rfl

theorem install_inductive_metadata_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) (recursive reflexive : Bool) (nested : Usize) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp out : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = ok out →
      P inp → (∀ i ∈ sliceRest iter.fst, ∃ x, lookupDeclInMap inp.env.decls i.d.name = ok (some x)) →
      P out := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp out h T hp
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, hfst, -⟩
  · cases Result.ok_injective h; exact T
  · try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd
    subst this
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    have hp1 : ∃ x, lookupDeclInMap inp.env.decls i1.d.name = ok (some x) :=
      hp _ (by rw [hfst]; exact List.mem_cons_self)
    have T' := hP.replace (out := inp1) T (by exact hp1) hrep
    refine ih _ _ _ h T' fun i hi => ?_
    unfold inductive.replace at hrep
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hrep
    obtain ⟨e, hpu, hrep⟩ := bind_eq_ok hrep
    cases Result.ok_injective hrep
    obtain ⟨cap, Tc⟩ := hP.tracked T
    obtain ⟨rows0, rows, N, -, hrw, -⟩ := Tc.track
    exact env_put_present hrw hpu (hp i (by rw [hfst]; exact List.mem_cons_of_mem _ hi))

theorem install_inductive_metadata_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = ok out)
    (T : P inp) (hp : ∀ i ∈ inds.val, ∃ x, lookupDeclInMap inp.env.decls i.d.name = ok (some x)) :
    P out := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  exact install_inductive_metadata_loop_trackP hP _ _ _ _ _ _ _ h2 T (by simpa [sliceRest] using hp)


theorem install_inductive_metadata_track {inp out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = ok out)
    (T : CacheTracked inp) (hp : ∀ i ∈ inds.val, ∃ x, lookupDeclInMap inp.env.decls i.d.name = ok (some x)) :
    CacheTracked out :=
  install_inductive_metadata_trackP cacheTracked_trackPred h T hp
theorem CacheTracked.rows {inp : parse.Input} (T : CacheTracked inp) : ∃ rows, EnvRows inp.env rows := by
  obtain ⟨_, T⟩ := T
  obtain ⟨-, rows, -, -, hr, -⟩ := T.track
  exact ⟨rows, hr⟩

theorem declare_loop_present : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
    (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
    inductive.declare_loop iter inp = ok res → res.1 = .Ok () → ∀ rows, EnvRows inp.env rows →
    ∃ rows', EnvRows res.2.env rows' ∧ (∀ n, (rows n).isSome → (rows' n).isSome) ∧
      ∀ d ∈ sliceRest iter, (rows' d.name).isSome := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hnx, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at hnx; simp at hnx
    rw [hnil]
    exact ⟨rows, hrows, fun _ h => h, fun _ h => by cases h⟩
  | some d =>
    simp only at h
    obtain ⟨d1, hd1, hA⟩ := bind_eq_ok h
    obtain ⟨⟨r, e⟩, hins, hB⟩ := bind_eq_ok hA
    try simp only [Aeneas.Std.uncurry_apply_pair] at hB
    have := decl_clone_eq hd1
    subst d1
    cases r with
    | Err _ => cases Result.ok_injective hB; cases hok
    | Ok u =>
      cases u
      obtain ⟨-, htab, -⟩ := env_insert_rows hrows hins
      obtain ⟨rows', h1, h2, h3⟩ := ih iter1 { inp with env := e } res hB hok _ htab
      have hcons : sliceRest iter = d :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at hnx; simp at hnx
        | cons x xs => rw [hr] at hnx hrest; simp at hnx; rw [hnx, hrest]; rfl
      have hgrow : ∀ n, (rows n).isSome → (Function.update rows d.name (some d) n).isSome := fun n hn => by
        by_cases he : n = d.name
        · rw [he, Function.update_self]; rfl
        · rw [Function.update_of_ne he]; exact hn
      refine ⟨rows', h1, fun n hn => h2 n (hgrow n hn), fun x hx => ?_⟩
      rw [hcons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h2 _ (by rw [Function.update_self]; rfl)
      · exact h3 x hx

/-- After `inductive::declare` every declared row is present. -/
theorem declare_present {inp out : parse.Input} {decls : Slice env.Decl} {rows : U32 → Option env.Decl}
    (h : inductive.declare inp decls = ok (.Ok (), out)) (hr : EnvRows inp.env rows) :
    ∃ rows', EnvRows out.env rows' ∧ ∀ d ∈ decls.val, (rows' d.name).isSome := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨rows', h1, -, h3⟩ := declare_loop_present _ _ _ h rfl rows hr
  exact ⟨rows', h1, fun d hd => h3 d (by simpa [sliceRest] using hd)⟩

/-- `inductive::generate_inner` (`inductive.rs:991-1085`) keeps the cache tracked on every return. -/
theorem generate_inner_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (run : inductive.generate_inner inp inds ctors recnames = ok (r, out)) (T : P inp) :
    P out := by
  unfold inductive.generate_inner at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default, check.Checker.into_parts, nbe.Engine.into_parts] at run
  obtain ⟨table, -, run⟩ := bind_eq_ok run
  obtain ⟨i, firstInd, run⟩ := bind_eq_ok run
  simp only [firstInd, bind_ok] at run
  obtain ⟨ps, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨levels, t⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨ctx1, cap1⟩, capEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨store1, take1⟩, sel1, run⟩ := bind_eq_ok run
  have T1 := hP.package (hP.capture (hP.congr (inp' := { inp with t }) T rfl rfl rfl rfl rfl rfl) capEq1) sel1
  obtain ⟨⟨terms1, empty1⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨vp1, copiedParams, run⟩ := bind_eq_ok run
  simp only [copiedParams, bind_ok] at run
  obtain ⟨ck1, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r1, end1, params⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨ls, -, run⟩ := bind_eq_ok run
  obtain ⟨local1, -, run⟩ := bind_eq_ok run
  obtain ⟨bs1, -, run⟩ := bind_eq_ok run
  cases r1 with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    exact hP.congr T1 rfl rfl rfl rfl rfl rfl
  | Ok v =>
  rcases v with ⟨res, ils⟩
  dsimp only at run
  obtain ⟨rec, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨d2, before2⟩, declare2, run⟩ := bind_eq_ok run
  have T2 := declare_checked_inductives_trackP hP declare2 (hP.congr T1 rfl rfl rfl rfl rfl rfl)
  cases d2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact T2
  | Ok _ =>
  obtain ⟨⟨ctx2, cap2⟩, capEq2, run⟩ := bind_eq_ok run
  obtain ⟨⟨store2, take2⟩, sel2, run⟩ := bind_eq_ok run
  have T3 := hP.package (hP.capture T2 capEq2) sel2
  obtain ⟨⟨terms2, empty2⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨ck2, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r2, end2⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨ls2, -, run⟩ := bind_eq_ok run
  obtain ⟨local2, -, run⟩ := bind_eq_ok run
  obtain ⟨bs2, -, run⟩ := bind_eq_ok run
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact hP.congr T3 rfl rfl rfl rfl rfl rfl
  | Ok v =>
  rcases v with ⟨refl, shapes⟩
  dsimp only at run
  obtain ⟨⟨d3, before3⟩, declare3, run⟩ := bind_eq_ok run
  have T4 := declare_constructors_trackP hP declare3 (hP.congr T3 rfl rfl rfl rfl rfl rfl)
  cases d3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact T4
  | Ok _ =>
  obtain ⟨⟨ctx3, cap3⟩, capEq3, run⟩ := bind_eq_ok run
  obtain ⟨⟨store3, take3⟩, sel3, run⟩ := bind_eq_ok run
  have T5 := hP.package (hP.capture T4 capEq3) sel3
  obtain ⟨⟨terms3, empty3⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨ck3, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r3, end3⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨post3, k⟩, -, run⟩ := bind_eq_ok run
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact hP.congr T5 rfl rfl rfl rfl rfl rfl
  | Ok prop =>
  obtain ⟨⟨t4, e4, rps, elim⟩, branch, run⟩ := bind_eq_ok run
  obtain ⟨⟨ctx4, cap4⟩, capEq4, run⟩ := bind_eq_ok run
  have T6 := hP.capture (by
    split at branch
    · cases Result.ok_injective branch
      exact hP.congr T5 rfl rfl rfl rfl rfl rfl
    · obtain ⟨⟨n, e1⟩, hfu, branch⟩ := bind_eq_ok branch
      obtain ⟨_, -, branch⟩ := bind_eq_ok branch
      obtain ⟨⟨_, _⟩, -, branch⟩ := bind_eq_ok branch
      cases Result.ok_injective branch
      exact hP.congr (hP.fresh_universe T5 hfu) rfl rfl rfl rfl rfl rfl) capEq4
  obtain ⟨⟨store4, take4⟩, sel4, run⟩ := bind_eq_ok run
  have T7 := hP.package T6 sel4
  obtain ⟨⟨terms4, empty4⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨vp4, -, run⟩ := bind_eq_ok run
  obtain ⟨ck4, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r4, end4⟩, -, run⟩ := bind_eq_ok run
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact hP.congr T7 rfl rfl rfl rfl rfl rfl
  | Ok ds =>
  obtain ⟨⟨depCtx, depInput⟩, depCapture, run⟩ := bind_eq_ok run
  have T8 := hP.capture (by exact hP.congr T7 rfl rfl rfl rfl rfl rfl) depCapture
  obtain ⟨known, -, run⟩ := bind_eq_ok run
  obtain ⟨dep, -, run⟩ := bind_eq_ok run
  cases dep with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact T8
  | Ok _ =>
  obtain ⟨without, withoutEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d, declared⟩, declareD, run⟩ := bind_eq_ok run
  have T9 := declare_trackP hP declareD T8
  cases d with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact T9
  | Ok _ =>
  obtain ⟨⟨cr, checked⟩, checkD, run⟩ := bind_eq_ok run
  have T10 := check_computation_rules_trackP hP checkD T9
  cases cr with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).2; exact T10
  | Ok _ =>
  obtain ⟨last, install, run⟩ := bind_eq_ok run
  cases (Prod.mk.inj (Result.ok_injective run)).2
  refine install_rules_trackP hP install T10 fun x hx => ?_
  obtain ⟨rows8, hr8⟩ := (hP.tracked T8).rows
  obtain ⟨rows', hr', hp'⟩ := declare_present declareD hr8
  have henv : checked.env = declared.env := by rw [(check_computation_rules_frame checkD).fields]
  have hx' : clearRules x ∈ without.val := by
    rw [without_rules_val withoutEq]; exact List.mem_map_of_mem hx
  have hpx := hp' _ (by simpa [vec_deref_val] using hx')
  rw [clearRules_name] at hpx
  rw [henv, hr'.map]
  cases hrx : rows' x.name with
  | none => rw [hrx] at hpx; cases hpx
  | some y => exact ⟨y, rfl⟩


theorem generate_inner_track {inp out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (run : inductive.generate_inner inp inds ctors recnames = ok (r, out)) (T : CacheTracked inp) :
    CacheTracked out :=
  generate_inner_trackP cacheTracked_trackPred run T
theorem CacheTracked.route {inp : parse.Input} (T : CacheTracked inp) : SpellingRouteTotal inp := by
  obtain ⟨_, track⟩ := T
  obtain ⟨_, _, _, _, _, names⟩ := track.track
  exact track.route.of_frame track.views names.names

theorem CacheTracked.flat {inp : parse.Input} (T : CacheTracked inp) : inp.env.name_map.flat = none :=
  T.elim fun _ T => T.flat

end Layered.Check
