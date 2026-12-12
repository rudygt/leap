import Layered.Session.BlockPhys
import Layered.Session.MapKeep
import Layered.Check.RecursorDeclarations
import Layered.Check.CheckBlockBasics
import Layered.Session.Names

/-!
# The physical frame of `add_typed`, step by step

`inductive::add_typed` (`inductive.rs:518-557`) reads the block's signatures without writing the input, interns
the parameters' universe levels (`block_header`) and runs `check_block` on the result. Each step keeps the frame of
`TypedFrame` on every outcome.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- Interning universe levels is a step of the frame. -/
theorem LevelSteps.typed (hArc : ArcGetMutLaw) {inp : parse.Input} {t' : term.Terms} (h : LevelSteps inp.t t') :
    TypedFrame { inp with t := t' } inp :=
  TypedFrame.ofTerms fun hok hlw hinst hmap => by
    obtain ⟨hsc, hok', hlw', hinst', hxL⟩ := h.ok hok hlw hinst
    have hg : TermArenaGrowth inp.t t' := LevelSteps.arena_growth h
    refine ⟨hok', hlw', hinst', ?_, hxL, ?_⟩
    · rw [hsc]; exact TermArenasExtend.refl _
    · exact ⟨by rw [hg.scope.packed.base], by rw [hg.scope.extra.base], by rw [hg.scope.level_args.base],
        by rw [hg.scope.wide_masks.base], by rw [hg.scope.nats.base], by rw [hg.scope.strs.base],
        by rw [hg.scope.free_bounds.base], by rw [hg.levels.base], LevelSteps.mapKeep hArc h⟩

/-- `block_header` (`inductive.rs:493-507`) interns the parameters' levels, or refuses an empty block untouched. -/
theorem block_header_typed (hArc : ArcGetMutLaw) {s s' : parse.Input} {inds : Slice inductive.Ind}
    {r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)}
    (h : inductive.block_header s inds = Result.ok (r, s')) : TypedFrame s' s := by
  unfold inductive.block_header at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact TypedFrame.refl _
  · unwind h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact LevelSteps.typed hArc (terms_param_levels_steps ‹_›)

/-- The loop of `add_typed` over the block's types: the signatures are read without writing the input, and the
input reaches `check_block` through `block_header`. -/
theorem add_typed_loop_typed (hArc : ArcGetMutLaw)
    (hCB : ∀ (s out : parse.Input) inds ctors hd r,
      inductive.check_block s inds ctors hd .Generated = Result.ok (r, out) → TypedFrame out s)
    (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter inds ctors res, inductive.add_typed_loop0 iter input i names inds ctors = Result.ok res →
      TypedFrame res.2 input := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors res hl
  rcases res with ⟨r, out⟩
  have bh : ∀ {s s' : parse.Input} {inds : Slice inductive.Ind}
      {r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)},
      inductive.block_header s inds = Result.ok (r, s') → TypedFrame s' s := block_header_typed hArc
  unwind hl
  all_goals first
    | exact ih _ _ _ _ hl
    | exact (bh ‹_›).trans (hCB _ _ _ _ _ _ hl)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hl); exact TypedFrame.refl _)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hl); exact bh ‹_›)

/-- `add_typed` keeps the frame on every outcome, given that `check_block` does. -/
theorem add_typed_typed (hArc : ArcGetMutLaw)
    (hCB : ∀ (s out : parse.Input) inds ctors hd r,
      inductive.check_block s inds ctors hd .Generated = Result.ok (r, out) → TypedFrame out s)
    {inp out : parse.Input} {blk : declaration.InductiveBlock}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.add_typed inp blk = Result.ok (r, out)) : TypedFrame out inp := by
  unfold inductive.add_typed at h
  unwind h
  exact add_typed_loop_typed hArc hCB _ _ _ _ _ _ (r, out) h

/-! ### Steps that write none of the frame's fields -/

/-- `b` has every field of `a` that the frame reads: the body fields and the outer fields. -/
def Kept (a b : parse.Input) : Prop := SameBody a b ∧ InputOuterEq b a

theorem Kept.refl (a : parse.Input) : Kept a a := ⟨SameBody.refl a, InputOuterEq.refl a⟩

theorem Kept.trans {a b c : parse.Input} (h₁ : Kept a b) (h₂ : Kept b c) : Kept a c :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem Kept.flag (a : parse.Input) (b : Bool) : Kept a { a with string_package := b } :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Kept.typed {a b : parse.Input} (h : Kept a b) : TypedFrame b a := fun rows _ hc =>
  have hb := h.1
  ⟨⟨rows, hc.congr hb.env hb.t hb.views hb.root hb.fingerprints⟩, h.2, hb.base,
    ContextProgress.of_eq hb.context hb.generations,
    fun c => Layered.Session.CachedContextOK.congr c hb.env hb.context hb.generations hb.views,
    by rw [hb.t]; exact Layered.Check.TermsPrefix.refl _, by rw [hb.env]; exact NamesPrefix.refl _,
    fun _ _ hd _ => by rw [hb.env]; exact hd, fun _ hj => by rw [hb.env]; exact hj,
    fun _ s hs => by unfold DepUndoOK at hs ⊢; rw [hb.dependencies, hb.dependencyUndo]; exact hs⟩

theorem string_literal_support_kept {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : Kept self self' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); first | exact Kept.refl _ | exact Kept.flag _ _)

theorem check_string_literals_loop_kept (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → Kept i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact Kept.refl _ | exact string_literal_support_kept ‹_›)
    | exact ih _ _ _ h

theorem check_string_literals_kept {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = Result.ok (r, self')) : Kept self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact Kept.refl _
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_kept _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_kept :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      Kept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact Kept.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_kept hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_kept (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → Kept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact Kept.refl _)
    | exact (check_string_literals_kept ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_kept ‹_›)

theorem check_block_literals_loop1_kept :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      Kept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact Kept.refl _)
    | (cases Result.ok_injective h; exact check_string_literals_kept ‹_›)
    | exact (check_string_literals_kept ‹_›).trans (ih _ _ _ _ h)
    | (cases Result.ok_injective h; exact (check_string_literals_kept ‹_›).trans
        (check_block_literals_rules_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›))
    | exact (check_string_literals_kept ‹_›).trans
        ((check_block_literals_rules_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›).trans (ih _ _ _ _ h))

/-- `inductive::check_block_literals` (`inductive.rs:640-655`) writes only the string-package flag. -/
theorem check_block_literals_kept {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = Result.ok (r, input')) : Kept input input' := by
  unfold inductive.check_block_literals at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact check_block_literals_loop0_kept _ _ _ ‹_›)
    | (cases Result.ok_injective h; exact (check_block_literals_loop0_kept _ _ _ ‹_›).trans
        (check_block_literals_loop1_kept _ _ _ _ ‹_›))

/-! ### Recursor names -/

theorem rec_ascii : ∀ c ∈ "rec".toList, c.toNat < 128 := by
  intro c hc
  have h : ("rec".toList.all fun c => decide (c.toNat < 128)) = true := by decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h c hc

theorem rec_utf8 : strToUTF8? (toStr "rec") = some "rec" := by
  apply strToUTF8_of_bytes
  unfold bv
  rw [toStr_ascii (s := "rec") (lit_fits _ (by decide)) rec_ascii, sbv_ascii rec_ascii]

/-- Interning `X.rec` for each live name keeps the core, grows the name arenas and keeps the open journal. -/
theorem reserved_recursor_names_loop_core :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out →
      (∀ n ∈ sliceRest iter, n.val < arenaLen inp.env.name_keys) →
      ∀ rows k, InputCore inp rows k →
        InputCore out.2 rows k ∧ NamesPrefix inp.env out.2.env ∧
          ∀ snaps, EnvJournaled inp.env snaps → EnvJournaled out.2.env snaps := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hlive rows k hc
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    exact ⟨hc, NamesPrefix.refl _, fun _ hj => hj⟩
  | some n =>
    simp only at h1
    have hmem : n ∈ sliceRest iter := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1; simp at ho1; rw [ho1]; exact List.mem_cons_self
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, -, h3⟩ := bind_eq_ok h2
    have hc1 : InputCore { inp with env := e } rows k :=
      hc.envStrName (hlive n hmem) ⟨_, rec_utf8⟩ hsn
    obtain ⟨-, hxK, hxN, -⟩ := str_name_callFrame hc.keys.tables hsn
    have hlen : arenaLen inp.env.name_keys ≤ arenaLen e.name_keys :=
      arenaLen_le_of_extends hc.keys.tables.2.1 hc1.keys.tables.2.1 hxK
    have hlive1 : ∀ m ∈ sliceRest iter1, m.val < arenaLen e.name_keys := fun m hm => by
      have : m ∈ sliceRest iter := by
        rw [hrest] at hm
        cases hr : sliceRest iter with
        | nil => rw [hr] at hm; simp at hm
        | cons x xs => rw [hr] at hm; exact List.mem_cons_of_mem _ hm
      exact Nat.lt_of_lt_of_le (hlive m this) hlen
    obtain ⟨hco, hnp, hjo⟩ := ih iter1 { inp with env := e } recnames1 out h3 hlive1 rows k hc1
    exact ⟨hco, ⟨(arenaVals_prefix_of_extends hc.keys.tables.1 hc1.keys.tables.1 hxN).trans hnp.1,
      (arenaVals_prefix_of_extends hc.keys.tables.2.1 hc1.keys.tables.2.1 hxK).trans hnp.2⟩,
      fun snaps hj => hjo snaps (str_name_journaled hj hc.keys.tables.1 hc.keys.tables.2.1 hsn)⟩

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`) on live type names writes only the name tables. -/
theorem reserved_recursor_names_typed {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hlive : ∀ n ∈ names.val, n.val < arenaLen inp.env.name_keys)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) : TypedFrame inp' inp :=
  fun rows k hc => by
    have h' := h
    unfold inductive.reserved_recursor_names at h'
    obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h'
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
    cases Result.ok_injective hiter
    obtain ⟨-, hout, ⟨hdecls, -⟩, -⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
    obtain ⟨hco, hnp, hjo⟩ := reserved_recursor_names_loop_core _ inp _ (recnames, inp') h1
      (fun n hn => hlive n (by simpa [sliceRest] using hn)) rows k hc
    dsimp only at hout hdecls hco hnp hjo
    have hb : inp' = { inp with env := inp'.env } := hout
    refine ⟨⟨rows, hco⟩, by rw [hb]; exact InputOuterEq.refl inp, by rw [hb], by rw [hb]; exact ContextProgress.refl inp,
      fun hcached => (reserved_recursor_names_cached hcached hc.keys.tables hc.compactNone h).1,
      by rw [hb]; exact TermsPrefix.refl _, hnp, fun m d hd _ => ?_, hjo, fun _ s hs => ?_⟩
    · show lookupDeclInMap inp'.env.decls m = _
      rw [hdecls]; exact hd
    · rw [hb]; exact hs

end Layered.Session
