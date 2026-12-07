import Layered.Check.ValidateTrack
import Layered.Check.StageObligations
import Layered.Check.CallDecls

/-!
# The literal support's spellings across an inductive block

The names a literal's support needs are among the kernel's fixed spellings, and a tracked cache keeps every fixed
spelling's lookup. So a step that keeps those lookups, extends the name keys and keeps the rows keeps the literal
support spelled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

theorem strLit_spellingStrings : ∀ nm ∈ strLitNames, nm.toStringWithSep "." false ∈ spellingStrings := by
  decide

/-- The text of each literal support name is a fixed spelling. -/
theorem strLit_spellingText {nm : Lean.Name} (h : nm ∈ strLitNames) :
    SpellingText (toStr (nm.toStringWithSep "." false)) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (strLit_spellingStrings nm h)
  refine ⟨i, ?_⟩
  rw [spellings_val, List.getElem?_map, hi]
  rfl

/-- A literal support name stays spelled across a step that keeps the fixed spellings' lookups, extends the name keys
and keeps every row present. -/
theorem Spelled.of_spellings {ev ev' : env.Environment} {nm : Lean.Name} (hnm : nm ∈ strLitNames)
    (hnames : ∀ text, SpellingText text → nameGet ev' text = nameGet ev text)
    (keys : ArenaExtends ev.name_keys ev'.name_keys)
    (rows : ∀ n d, lookupDeclInMap ev.decls n = Result.ok (some d) →
      ∃ d', lookupDeclInMap ev'.decls n = Result.ok (some d'))
    (sp : Spelled ev nm) : Spelled ev' nm := by
  obtain ⟨n, d, get, den, row⟩ := sp
  obtain ⟨d', row'⟩ := rows n d row
  have den' : NameKeyDenotes (arenaCell ev'.name_keys) n nm := by
    clear get row row' hnm
    induction den with
    | root hk => exact .root (keys _ _ hk)
    | str hk hu _ ih => exact .str (keys _ _ hk) hu ih
    | num hk _ ih => exact .num (keys _ _ hk) ih
  exact ⟨n, d', (hnames _ (strLit_spellingText hnm)).trans get, den', row'⟩

/-- `inductive::reserved_recursor_names`' loop (`inductive.rs:957-963`) interns each `X.rec`: a name step. -/
theorem reserved_recursor_names_loop_nameStep :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env →
      NameStep inp.env out.2.env := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact NameStep.refl hnt
  | some n =>
    obtain ⟨⟨i, e⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨recnames1, -, h⟩ := bind_eq_ok h
    unfold env.Environment.str_name at hs
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    have st := NameStep.of_intern hnt hs
    exact st.trans (ih _ _ _ _ h st.2.2.1)

/-- `inductive::reserved_recursor_names` is a name step. -/
theorem reserved_recursor_names_nameStep {inp out : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, out)) :
    NameStep inp.env out.env := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact reserved_recursor_names_loop_nameStep _ _ _ _ h hnt

/-- Across `check_block` on the route without nesting, the literal support stays spelled: the recorded input and the
literal checks keep the environment, reserving the recursor names is a name step, and from the pass's output on, the
cache tracked from a fresh capture keeps every fixed spelling's lookup through the generation, the metadata rows and
the validation, over name keys and rows that stay. -/
theorem check_block_spelled {input recorded input1' input3 inp2 out4 input5 out : parse.Input}
    {names : Slice U32} {recnames : alloc.vec.Vec U32} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recn : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {rv : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnt : NameTablesOK input.env) (hre : recorded.env = input.env) (hfr : InputFrame recorded input1')
    (hrrn : inductive.reserved_recursor_names input1' names = Result.ok (recnames, input3))
    (he2 : inp2.env = input3.env) (T : CacheTrack inp2 inp2)
    (hgi : inductive.generate_inner inp2 inds ctors recn = Result.ok (r, out4))
    (hmeta : inductive.install_inductive_metadata out4 inds recursive reflexive nested result index_levels =
      Result.ok input5)
    (hp : ∀ i ∈ inds.val, ∃ x, lookupDeclInMap out4.env.decls i.d.name = Result.ok (some x))
    (hval : inductive.validate_all input5 used = Result.ok (rv, out))
    (keys : ArenaExtends input3.env.name_keys out.env.name_keys)
    (rows : ∀ n d, lookupDeclInMap input3.env.decls n = Result.ok (some d) →
      ∃ d', lookupDeclInMap out.env.decls n = Result.ok (some d')) :
    ∀ nm ∈ strLitNames, Spelled input.env nm → Spelled out.env nm := by
  intro nm hnm sp
  have he1 : input1'.env = input.env := hfr.1.trans hre
  have hnt1 : NameTablesOK input1'.env := by rw [he1]; exact hnt
  have st := reserved_recursor_names_nameStep hnt1 hrrn
  have sp3 : Spelled input3.env nm := st.spelled hnt1 hnm (by rw [he1]; exact sp)
  have hP := cacheTrackedAt_trackPred inp2.env
  have T4 := generate_inner_trackP hP hgi ⟨inp2, T, fun _ _ => rfl⟩
  have T5 := install_inductive_metadata_trackP hP hmeta T4 hp
  have T6 := validate_all_trackP hP hval T5
  exact Spelled.of_spellings hnm (fun text hs => (T6.names text hs).trans (by rw [he2])) keys rows sp3

/-- The digit loop of `Environment::recursor_family` run at the environment `e'`. -/
def recursorFamilyLoopAt (e' : env.Environment) (n family : U32) (part : alloc.sync.Arc Str) (bytes : Slice U8)
    (i i1 i2 i3 i4 : U8) (s : Str) (val bi : Usize) : Result (_root_.Sum (Option U32) Usize) :=
  env.Environment.recursor_family_loop e' n family part bytes val bi i i1 i2 i3 i4 s

/-- The digit loop of `Environment::recursor_family` (`env.rs:582-599`) does not read the environment it carries. -/
theorem recursor_family_loop_env (e : env.Environment) (n family : U32) (part : alloc.sync.Arc Str)
    (bytes : Slice U8) (i i1 i2 i3 i4 : U8) (s : Str) :
    ∀ (val bi : Usize) r,
      env.Environment.recursor_family_loop e n family part bytes val bi i i1 i2 i3 i4 s = Result.ok r →
      ∀ e', recursorFamilyLoopAt e' n family part bytes i i1 i2 i3 i4 s val bi = Result.ok r := by
  partial_induct env.Environment.recursor_family_loop
  intro loop ih val bi r h e'
  unfold recursorFamilyLoopAt
  rw [env.Environment.recursor_family_loop]
  by_cases hb : bi < Slice.len bytes
  · simp only [hb, ↓reduceIte] at h ⊢
    obtain ⟨b, hbx, h⟩ := bind_eq_ok h
    rw [hbx, bind_ok]
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    rw [hb1, bind_ok]
    cases b1 with
    | false => simpa using h
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h ⊢
      split at h
      · split at h
        · exact ih _ _ _ h e'
        · exact h
      · exact h
  · simp only [hb, ↓reduceIte] at h ⊢
    exact h

private theorem bind_eq_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β} (hx : x = Result.ok a)
    (hf : f a = Result.ok b) : Aeneas.Std.bind x f = Result.ok b := by
  rw [hx, bind_ok]
  exact hf

/-- `Environment::recursor_family` (`env.rs:574-604`) reads the name's key and the declarations: its result carries to an
environment with the same declarations and the same key at the name. -/
theorem recursor_family_env {ev ev' : env.Environment} {n : U32} {o : Option U32}
    (hd : ev'.decls = ev.decls)
    (hk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.name_keys (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.name_keys (UScalar.cast .Usize n))
    (h : env.Environment.recursor_family ev n = Result.ok o) : env.Environment.recursor_family ev' n = Result.ok o := by
  have hL : ∀ (family : U32) (part : alloc.sync.Arc Str) (bytes : Slice U8) (val bi : Usize) (i i1 i2 i3 i4 : U8)
      (s : Str) r, env.Environment.recursor_family_loop ev n family part bytes val bi i i1 i2 i3 i4 s = Result.ok r →
      env.Environment.recursor_family_loop ev' n family part bytes val bi i i1 i2 i3 i4 s = Result.ok r :=
    fun family part bytes val bi i i1 i2 i3 i4 s r hr =>
      recursor_family_loop_env ev n family part bytes i i1 i2 i3 i4 s val bi r hr ev'
  unfold env.Environment.recursor_family at h ⊢
  simp only [lift, bind_ok] at h ⊢
  rw [hk]
  obtain ⟨nk, hnk, h⟩ := bind_eq_ok h
  rw [hnk, bind_ok]
  cases nk with
  | Root => exact h
  | Num p k => exact h
  | Str family part =>
    dsimp only at h ⊢
    obtain ⟨bytes, hb, h⟩ := bind_eq_ok h
    rw [hb, bind_ok]
    by_cases c3 : bytes.len < 3#usize
    · simp only [c3, ↓reduceIte] at h ⊢
      exact h
    simp only [c3, ↓reduceIte] at h ⊢
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    rw [hi2, bind_ok]
    by_cases c2 : (i2 != 114#u8) = true
    · simp only [c2, ↓reduceIte] at h ⊢
      exact h
    simp only [c2] at h ⊢
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    rw [hi3, bind_ok]
    by_cases c1 : (i3 != 101#u8) = true
    · simp only [c1, ↓reduceIte] at h ⊢
      exact h
    simp only [c1] at h ⊢
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    rw [hi4, bind_ok]
    by_cases c0 : (i4 != 99#u8) = true
    · simp only [c0, ↓reduceIte] at h ⊢
      exact h
    simp only [c0] at h ⊢
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    refine bind_eq_of (a := s1) ?_ (by rw [hd]; exact h)
    by_cases c4 : bytes.len = 3#usize
    · simp only [c4, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c4, ↓reduceIte] at hs1 ⊢
    obtain ⟨i6, hi6, hs1⟩ := bind_eq_ok hs1
    rw [hi6, bind_ok]
    by_cases c6 : (i6 != 95#u8) = true
    · simp only [c6, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c6] at hs1 ⊢
    by_cases c5 : bytes.len = 4#usize
    · simp only [c5, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c5, ↓reduceIte] at hs1 ⊢
    obtain ⟨i8, hi8, hs1⟩ := bind_eq_ok hs1
    rw [hi8, bind_ok]
    by_cases c8 : i8 = 48#u8
    · simp only [c8, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c8, ↓reduceIte] at hs1 ⊢
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    rw [hL _ _ _ _ _ _ _ _ _ _ _ _ hs2, bind_ok]
    exact hs1

/-- `Environment::taken` (`env.rs:607-609`) reads the rows and the name's key: its result carries to an environment with
the same rows and the same key at the name. -/
theorem taken_env {ev ev' : env.Environment} {n : U32} {b : Bool} (hd : ev'.decls = ev.decls)
    (hk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.name_keys (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.name_keys (UScalar.cast .Usize n))
    (h : env.Environment.taken ev n = Result.ok b) : env.Environment.taken ev' n = Result.ok b := by
  unfold env.Environment.taken at h ⊢
  simp only [lift, bind_ok] at h ⊢
  rw [hd]
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  rw [hc, bind_ok]
  cases c with
  | true =>
    simp only [↓reduceIte] at h ⊢
    exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    rw [recursor_family_env hd hk ho, bind_ok]
    exact h

/-- A name step keeps the key of a name that has one. -/
theorem NameStep.key_index {ev ev' : env.Environment} {n : U32} {k : env.NameKey} (hs : NameStep ev ev')
    (hnt : NameTablesOK ev) (hk : arenaCell ev.name_keys n.val = some k) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.name_keys (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.name_keys (UScalar.cast .Usize n) := by
  have h1 : arenaCell ev.name_keys (UScalar.cast .Usize n).val = some k := by rw [cast_usize_val]; exact hk
  have h2 : arenaCell ev'.name_keys (UScalar.cast .Usize n).val = some k := hs.2.2.2.2 _ _ h1
  rw [arena_index_of_cell hnt.2.1 h1, arena_index_of_cell hs.2.2.1.2.1 h2]

end Layered.Check
