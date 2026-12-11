import Layered.Session.Spelling
import Layered.Check.CallFacts

/-!
# The physical core across the name builders

Interning a name component keeps every old row, cell and display, appends at most the key at the old length, and maps its text. A fixed spelling's text keeps mapping to its slot: an old slot's derivation reads only old cells, and a new slot's text is mapped to the one slot that denotes the spelling.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- The rows stay those of an environment whose declarations are kept and whose checking cache is kept or cleared. -/
theorem _root_.Layered.Check.EnvRows.of_declsKept {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hk : DeclsKept ev ev') : EnvRows ev' rows := by
  obtain ⟨hd, hc⟩ := hk
  rcases hc with hc | hc
  · exact { map := fun n => by rw [lookupDeclInMap, hd]; exact h.map n
            names := h.names
            dense := fun c ds hcc => h.dense c ds (hc ▸ hcc)
            metaAbsent := fun c ms hcc => h.metaAbsent c ms (hc ▸ hcc)
            metaClass := fun c ms hcc => h.metaClass c ms (hc ▸ hcc)
            metaNonrec := fun c ms hcc => h.metaNonrec c ms (hc ▸ hcc)
            metaPresent := fun c ms hcc => h.metaPresent c ms (hc ▸ hcc) }
  · exact { map := fun n => by rw [lookupDeclInMap, hd]; exact h.map n
            names := h.names
            dense := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaAbsent := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaClass := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaNonrec := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaPresent := fun _ _ hcc => by rw [hc] at hcc; cases hcc }

/-- A derivation over grown keys whose parents precede their children reads only the old cells below its slot. -/
theorem denotes_restrict {keys keys' : Nat → Option env.NameKey} {L : Nat} (hagree : ∀ i < L, keys' i = keys i)
    (hs : ∀ i p s, keys' i = some (.Str p s) → p.val < i) (hn : ∀ i p k, keys' i = some (.Num p k) → p.val < i)
    {n : U32} {sp : Lean.Name} (hd : NameKeyDenotes keys' n sp) (hl : n.val < L) : NameKeyDenotes keys n sp := by
  induction hd with
  | root hk => exact .root (hagree _ hl ▸ hk)
  | str hk hu _ ih => exact .str (hagree _ hl ▸ hk) hu (ih (by have := hs _ _ _ hk; omega))
  | num hk _ ih => exact .num (hagree _ hl ▸ hk) (ih (by have := hn _ _ _ hk; omega))

/-- What a key needs to be interned: a live parent, and a text component that decodes. -/
private def KeyLive (ev : env.Environment) : env.NameKey → Prop
  | .Root => True
  | .Str p s => p.val < arenaLen ev.name_keys ∧ ∃ str, strToUTF8? s = some str
  | .Num p _ => p.val < arenaLen ev.name_keys

/-- Interning a live key keeps the name keys consistent. -/
private theorem keysOK_internIn {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (hk : NameKeysOK ev) (hkey : KeyLive ev key)
    (h : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) : NameKeysOK ev' := by
  obtain ⟨hnt', hget, -, hxk⟩ := intern_name_tables hk.tables h
  obtain ⟨hcells, -, -⟩ := intern_name_shape hk.tables h
  have hnames := (intern_name_facts hk.tables h).2.1
  have hstr : ∀ i p s, arenaCell ev'.name_keys i = some (.Str p s) → p.val < i := by
    intro i p s hc
    rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.strParent i p s hc
    · exact hkey.1
  have hnum : ∀ i p k, arenaCell ev'.name_keys i = some (.Num p k) → p.val < i := by
    intro i p k hc
    rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.numParent i p k hc
    · exact hkey
  refine ⟨hnt', hstr, hnum, fun i p s hc => ?_, fun sp hsp m q hd hq => ?_⟩
  · rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.utf8 i p s hc
    · exact hkey.2
  · -- the text is mapped to some slot, which is then the slot denoting the spelling
    suffices hm : ∃ m', nameGet ev' q = Result.ok (some m') by
      obtain ⟨m', hm'⟩ := hm
      rw [spelling_of_mapped hnt' hsp hd hq hm'] at hm'
      exact hm'
    have hkm : ∃ x, arenaCell ev'.name_keys m.val = some x := by cases hd <;> exact ⟨_, ‹_›⟩
    obtain ⟨x, hx⟩ := hkm
    rcases hcells m.val x hx with hold | ⟨_, _, _, d, hd', hmd⟩
    · have hlt : m.val < arenaLen ev.name_keys := hk.tables.2.1.some_lt hold
      have hagree : ∀ i < arenaLen ev.name_keys, arenaCell ev'.name_keys i = arenaCell ev.name_keys i := by
        intro i hi
        obtain ⟨y, hy⟩ := arenaCell_of_lt hk.tables.2.1 hi
        rw [hy, hxk i y hy]
      have hdo := denotes_restrict hagree hstr hnum hd hlt
      obtain ⟨q0, hq0⟩ := arenaCell_of_lt hk.tables.1 (hk.tables.2.2.1 ▸ hlt)
      have hqq : q0 = q := Option.some.inj ((hnames _ _ hq0).symm.trans hq)
      subst hqq
      have hold' := hk.spelling sp hsp m q0 hdo hq0
      rcases hget q0 with hg | ⟨_, _, _, hg⟩
      · exact ⟨m, hg.trans hold'⟩
      · exact ⟨_, hg⟩
    · rw [hq] at hd'
      cases Option.some.inj hd'
      exact hmd rfl

/-- Without a compact interning table `str_name` is `intern_name_in` on the string key. -/
private theorem str_name_intern {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Str pre part) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.str_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.str_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair,
    core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at hin
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

/-- Interning a string component under a live parent (with no compact interner) keeps the name keys consistent. -/
theorem NameKeysOK.strName {ev ev' : env.Environment} {pre n : U32} {part : Str} (hk : NameKeysOK ev)
    (hcomp : ev.compact_name_intern = none)
    (hpre : pre.val < arenaLen ev.name_keys) (hutf : ∃ str, strToUTF8? part = some str)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ev'.compact_name_intern = none := by
  obtain ⟨buf, buf', hin⟩ := str_name_intern hcomp h
  exact ⟨keysOK_internIn hk (key := .Str pre part) ⟨hpre, hutf⟩ hin, str_name_compact hcomp h⟩

/-- Without a compact interning table `num_name` is `intern_name_in` on the numeric key. -/
private theorem num_name_intern {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Num pre num) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.num_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

/-- Interning a numeric component under a live parent (with no compact interner) keeps the name keys consistent. -/
theorem NameKeysOK.numName {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hk : NameKeysOK ev) (hcomp : ev.compact_name_intern = none) (hpre : pre.val < arenaLen ev.name_keys)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ev'.compact_name_intern = none := by
  obtain ⟨buf, buf', hin⟩ := num_name_intern hcomp h
  exact ⟨keysOK_internIn hk (key := .Num pre num) hpre hin, num_name_compact hcomp h⟩

/-- Interning a string component under a live parent keeps the physical core. -/
theorem InputCore.envStrName {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {part : Str} {ev' : env.Environment} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (hutf : ∃ str, strToUTF8? part = some str) (h : env.Environment.str_name inp.env pre part = Result.ok (n, ev')) :
    InputCore { inp with env := ev' } rows k := by
  obtain ⟨_, _, _, _, _, _, _, hshape, hcache, hbk⟩ := str_name_frame hc.compactNone h
  obtain ⟨hkeys, hcomp'⟩ := Layered.Session.NameKeysOK.strName hc.keys hc.compactNone hpre hutf h
  obtain ⟨-, hxk, -, -⟩ := str_name_callFrame hc.keys.tables h
  have hdecl : DeclsKept inp.env ev' := ⟨by rw [hshape], by rw [hshape]; exact hcache⟩
  have hcells : InputCellsLe inp { inp with env := ev' } :=
    ⟨fun _ _ hy => hy, fun _ _ hy => hy, hxk, fun n d hd => ⟨d, by rw [hdecl.1]; exact hd⟩⟩
  have hun : InputUnpacked { inp with env := ev' } := by
    have keep : ∀ {β : Type} {o o' : Option β}, o'.isNone = o.isNone → o = none → o' = none := by
      intro β o o' he ho
      subst ho
      simpa using he
    obtain ⟨-, -, -, -, e5, e6, e7, e8, e9, -, -, -⟩ := hbk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hc.unpacked
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, keep e5 h10, keep e6 h11, keep e7 h12, keep e8 h13, keep e9 h14⟩
  exact
    { rows := hc.rows.of_declsKept hdecl
      partialShape := fun n d hd hp => hc.partialShape n d (by rw [← hdecl.1]; exact hd) hp
      keys := hkeys
      compactNone := hcomp'
      store := hc.store
      levels := hc.levels
      inst := hc.inst
      unpacked := hun
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprintsTo hcells rfl (hc.views.congr rfl rfl) hc.store hc.levels hkeys.tables.2.1 }

/-- Interning a numeric component under a live parent keeps the physical core. -/
theorem InputCore.envNumName {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {num : num_bigint.biguint.BigUint} {ev' : env.Environment} (hc : InputCore inp rows k)
    (hpre : pre.val < arenaLen inp.env.name_keys) (h : env.Environment.num_name inp.env pre num = Result.ok (n, ev')) :
    InputCore { inp with env := ev' } rows k := by
  obtain ⟨_, _, _, _, _, _, _, hshape, hcache, hbk⟩ := num_name_frame hc.compactNone h
  obtain ⟨hkeys, hcomp'⟩ := Layered.Session.NameKeysOK.numName hc.keys hc.compactNone hpre h
  obtain ⟨-, hxk, -, -⟩ := num_name_callFrame hc.keys.tables h
  have hdecl : DeclsKept inp.env ev' := ⟨by rw [hshape], by rw [hshape]; exact hcache⟩
  have hcells : InputCellsLe inp { inp with env := ev' } :=
    ⟨fun _ _ hy => hy, fun _ _ hy => hy, hxk, fun n d hd => ⟨d, by rw [hdecl.1]; exact hd⟩⟩
  have hun : InputUnpacked { inp with env := ev' } := by
    have keep : ∀ {β : Type} {o o' : Option β}, o'.isNone = o.isNone → o = none → o' = none := by
      intro β o o' he ho
      subst ho
      simpa using he
    obtain ⟨-, -, -, -, e5, e6, e7, e8, e9, -, -, -⟩ := hbk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hc.unpacked
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, keep e5 h10, keep e6 h11, keep e7 h12, keep e8 h13, keep e9 h14⟩
  exact
    { rows := hc.rows.of_declsKept hdecl
      partialShape := fun n d hd hp => hc.partialShape n d (by rw [← hdecl.1]; exact hd) hp
      keys := hkeys
      compactNone := hcomp'
      store := hc.store
      levels := hc.levels
      inst := hc.inst
      unpacked := hun
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprintsTo hcells rfl (hc.views.congr rfl rfl) hc.store hc.levels hkeys.tables.2.1 }

theorem input_str_name_call {inp inp' : parse.Input} {pre n : U32} {part : Str}
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    env.Environment.str_name inp.env pre part = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

theorem input_num_name_call {inp inp' : parse.Input} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (h : parse.Input.num_name inp pre num = Result.ok (n, inp')) :
    env.Environment.num_name inp.env pre num = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.num_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

theorem InputCore.strName {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {part : Str} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (hutf : ∃ str, strToUTF8? part = some str) (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    InputCore inp' rows k := by
  obtain ⟨intern, returnAt⟩ := input_str_name_call h
  rw [returnAt]
  exact hc.envStrName hpre hutf intern

theorem InputCore.numName {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {num : num_bigint.biguint.BigUint} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (h : parse.Input.num_name inp pre num = Result.ok (n, inp')) :
    InputCore inp' rows k := by
  obtain ⟨intern, returnAt⟩ := input_num_name_call h
  rw [returnAt]
  exact hc.envNumName hpre intern

end Layered.Session
