import Layered.Session.BlockOk
import Layered.Check.RawReaders

/-!
# Literal admission through a returned inductive block

The literal receipts of an input (`LiteralAdmission`): a set string-package flag means the string literal names are
spelled, and every literal below a marked dependency root names spelled declarations. `check_block`'s literal checks
set the flag only after `string_literal_support` resolved the names.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- A set string-package flag means the string literal names are spelled. -/
def FlagSpelled (a : parse.Input) : Prop := a.string_package = true → ∀ nm ∈ strLitNames, Spelled a.env nm

/-- A step that keeps the body and the outer fields and keeps the flag's receipt, over name tables that hold. -/
def FlagKept (a b : parse.Input) : Prop := Kept a b ∧ (NameTablesOK a.env → FlagSpelled a → FlagSpelled b)

theorem FlagKept.refl (a : parse.Input) : FlagKept a a := ⟨Kept.refl a, fun _ h => h⟩

theorem FlagKept.trans {a b c : parse.Input} (h₁ : FlagKept a b) (h₂ : FlagKept b c) : FlagKept a c :=
  ⟨h₁.1.trans h₂.1, fun hnt hf => h₂.2 (h₁.1.1.env ▸ hnt) (h₁.2 hnt hf)⟩

theorem string_literal_support_flag {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : FlagKept self self' := by
  refine ⟨string_literal_support_kept h, fun hnt hf => ?_⟩
  cases r with
  | Ok u =>
    cases u
    have spelled := string_support_spelled hnt hf h
    have he : self'.env = self.env := (string_literal_support_kept h).1.env
    intro _ nm hm
    rw [he]; exact spelled nm hm
  | Err _ =>
    have hsame : self' = self := by
      unfold parse.Input.string_literal_support at h
      split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).1
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨r1, -, h⟩ := bind_eq_ok h
        cases r1 with
        | Ok _ =>
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨b, -, h⟩ := bind_eq_ok h
          split at h
          · cases (Prod.mk.inj (Result.ok_injective h)).1
          · obtain ⟨_, -, h⟩ := bind_eq_ok h
            exact (Prod.mk.inj (Result.ok_injective h)).2.symm
        | Err _ => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    subst hsame
    exact hf

theorem check_string_literals_loop_flag (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → FlagKept i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact FlagKept.refl _ | exact string_literal_support_flag ‹_›)
    | exact ih _ _ _ h

theorem check_string_literals_flag {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = Result.ok (r, self')) : FlagKept self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact FlagKept.refl _
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_flag _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_flag :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      FlagKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact FlagKept.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_flag hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_flag (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → FlagKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact FlagKept.refl _)
    | exact (check_string_literals_flag ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_flag ‹_›)

theorem check_block_literals_loop1_flag :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      FlagKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact FlagKept.refl _)
    | (cases Result.ok_injective h; exact check_string_literals_flag ‹_›)
    | exact (check_string_literals_flag ‹_›).trans (ih _ _ _ _ h)
    | (cases Result.ok_injective h; exact (check_string_literals_flag ‹_›).trans
        (check_block_literals_rules_flag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›))
    | exact (check_string_literals_flag ‹_›).trans
        ((check_block_literals_rules_flag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›).trans (ih _ _ _ _ h))

/-- `inductive::check_block_literals` (`inductive.rs:640-655`) sets the string-package flag only over resolved names. -/
theorem check_block_literals_flag {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = Result.ok (r, input')) : FlagKept input input' := by
  unfold inductive.check_block_literals at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact check_block_literals_loop0_flag _ _ _ ‹_›)
    | (cases Result.ok_injective h; exact (check_block_literals_loop0_flag _ _ _ ‹_›).trans
        (check_block_literals_loop1_flag _ _ _ _ ‹_›))

/-! ### The literal receipts along `check_block` -/

/-- An input whose literal receipts hold, in plain dependency mode, over a closed dependency table, consistent name
tables, a valid term store and rows. -/
structure LitInv (a : parse.Input) : Prop where
  lit : LiteralAdmission a
  plain : a.recording_deps = false
  closed : DepClosed a
  tables : NameTablesOK a.env
  store : StoreOK a.t.u.levels a.t.scope
  levels : LevelArenaWF a.t.u.levels
  inst : InstOK a.t
  rows : ∃ R, EnvRows a.env R

/-- The receipts carry to an input with the same dependency fields and flag, extended terms, rows kept at every
declared name, and spellings kept. -/
theorem LitInv.grow {a b : parse.Input} (h : LitInv a) (store : StoreOK b.t.u.levels b.t.scope)
    (levels : LevelArenaWF b.t.u.levels) (inst : InstOK b.t) (tables : NameTablesOK b.env) (rows : ∃ R, EnvRows b.env R)
    (nodes : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    (rec : b.recording_deps = a.recording_deps) (owner : b.dep_graph.owner = a.dep_graph.owner)
    (deps : b.dependencies = a.dependencies) (flag : b.string_package = a.string_package)
    (declared : ∀ n, Declared a n → Declared b n)
    (spell : ∀ nm ∈ strLitNames, Spelled a.env nm → Spelled b.env nm) : LitInv b := by
  have closed' := DepClosed.grow h.closed h.store nodes declared rec owner deps
  exact ⟨raw_literals_grow h.plain (rec.trans h.plain) h.closed closed' h.lit nodes deps flag spell,
    rec.trans h.plain, closed', tables, store, levels, inst, rows⟩

/-- The receipts carry to an input with the same terms, environment, views and dependency fields. -/
theorem LitInv.congr {a b : parse.Input} (h : LitInv a) (ht : b.t = a.t) (he : b.env = a.env)
    (hv : b.views = a.views) (rec : b.recording_deps = a.recording_deps)
    (owner : b.dep_graph.owner = a.dep_graph.owner) (deps : b.dependencies = a.dependencies)
    (flag : b.string_package = a.string_package) : LitInv b :=
  h.grow (by rw [ht]; exact h.store) (by rw [ht]; exact h.levels) (by rw [ht]; exact h.inst)
    (by rw [he]; exact h.tables) (by rw [he]; exact h.rows) (by rw [ht]; exact ArenaExtends.refl _) rec owner deps
    flag (fun _ hn => (declared_congr hv he).mpr hn) fun _ _ sp => by rw [he]; exact sp

/-- Declared names stay declared when every row is kept and the views stay. -/
theorem declared_of_rows_kept {a b : parse.Input} {R R' : U32 → Option env.Decl} (hr : EnvRows a.env R)
    (hr' : EnvRows b.env R') (hv : b.views = a.views) (keep : ∀ n, (R n).isSome → (R' n).isSome) :
    ∀ n, Declared a n → Declared b n := fun n hn => by
  obtain ⟨d, hd⟩ := declared_rows hr hn
  have hs := keep n (by rw [hd]; rfl)
  exact declared_of_rows hr' hv hn (Option.isSome_iff_exists.mp hs)

/-- A literal check keeps the receipts: it writes only the flag, which it sets over resolved names. -/
theorem LitInv.literals {a b : parse.Input} (h : LitInv a) (frame : InputFrame a b) (fk : FlagKept a b) : LitInv b := by
  obtain ⟨he, ht, -, ⟨hv, hrec, hdeps, hown⟩, -⟩ := frame
  have closed' : DepClosed b :=
    DepClosed.grow h.closed h.store (by rw [ht]; exact ArenaExtends.refl _) (fun n hn => (declared_congr hv he).mpr hn)
      hrec hown hdeps
  have hmark : ∀ root, DepMarked b root → DepMarked a root := fun root hm => by
    simpa only [DepMarked, hrec, hdeps, hown] using hm
  refine ⟨⟨fk.2 h.tables h.lit.cached, fun root nm hm hl => ?_⟩, hrec.trans h.plain, closed', he ▸ h.tables,
    ht ▸ h.store, ht ▸ h.levels, ht ▸ h.inst, he ▸ h.rows⟩
  rw [he]
  exact h.lit.memo root nm (hmark root hm) (by rw [ht] at hl; exact hl)

/-- Replacing a row keeps the receipts. -/
theorem LitInv.replace {a b : parse.Input} {d : env.Decl} (h : LitInv a)
    (call : inductive.replace a d = Result.ok b) : LitInv b := by
  obtain ⟨R, hR⟩ := h.rows
  unfold inductive.replace at call
  simp only [lift, alloc.sync.Arc.new, bind_ok] at call
  obtain ⟨e, hpu, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨hR', hn, hm, hk, hi⟩ := env_put_rows hR hpu rfl rfl rfl rfl rfl
  have keep : ∀ n, (R n).isSome → ((Function.update R d.name (some d)) n).isSome := fun n hs => by
    by_cases eq : n = d.name
    · subst eq; simp
    · rw [Function.update_of_ne eq]; exact hs
  refine h.grow (b := { a with env := e }) h.store h.levels h.inst (h.tables.congr hn hm hk hi) ⟨_, hR'⟩ (ArenaExtends.refl _)
    rfl rfl rfl rfl (declared_of_rows_kept hR hR' rfl keep) fun nm _ sp => ?_
  obtain ⟨n, x, get, den, row⟩ := sp
  obtain ⟨y, hy⟩ := env_put_present hR hpu ⟨x, row⟩
  refine ⟨n, y, ?_, by rw [hk]; exact den, hy⟩
  unfold nameGet; rw [hm]; exact get

/-- `install_inductive_metadata` writes over rows, keeping the receipts. -/
theorem install_metadata_loop_lit (recursive reflexive : Bool) (nested : Usize) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok res →
      LitInv inp → LitInv res := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h hl
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, -, -⟩
  · simp only at h1
    cases Result.ok_injective h1
    exact hl
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    iterate 5 obtain ⟨_, -, h2⟩ := bind_eq_ok h2
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h2
    have hdd := decl_clone_eq hd
    subst d
    exact ih iter1 inp1 res h6 (LitInv.replace hl hrep)

/-- A dependency check that accepts keeps the receipts (`plain_dependencies_literals`). -/
theorem LitInv.dep {a b : parse.Input} {root : U32} (h : LitInv a)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) : LitInv b := by
  have wf := h.store.terms.nodesWF
  obtain ⟨-, lit', -⟩ := plain_dependencies_literals h.plain h.tables wf h.closed h.lit call
  obtain ⟨ht, he, -, hrec, closed', -⟩ := dep_ok wf h.closed call
  exact ⟨lit', hrec.trans h.plain, closed', he ▸ h.tables, ht ▸ h.store, ht ▸ h.levels, ht ▸ h.inst, he ▸ h.rows⟩

/-- The rule loop of `validate_all`: on acceptance the receipts hold, and a refusal ends the loop with an error. -/
theorem validate_rules_lit (n0 : U32)
    (iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
    (name1 : U32) (decl : alloc.sync.Arc env.Decl) (i i1 i2 i3 : Usize)
    (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 i5 : U32) (v : alloc.vec.Vec U32) (i6 : U32)
    (b1 b2 : Bool) (o : Option (alloc.sync.Arc env.Identity)) :
    ∀ iter (input : parse.Input) s,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o
        = Result.ok s → LitInv input →
      (∀ i, s = .inl i → LitInv i) ∧ (∀ p, s = .inr p → ∃ e, p.1 = .Err e) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input s h hl
  obtain ⟨⟨o1, iter2⟩, _, h⟩ := bind_eq_ok h
  cases o1 with
  | none => cases Result.ok_injective h; exact ⟨fun _ hi => by cases hi; exact hl, fun _ hp => by cases hp⟩
  | some rule =>
    obtain ⟨⟨r, input1⟩, hcd, h⟩ := bind_eq_ok h
    cases r with
    | Ok u => cases u; exact ih _ _ _ h (hl.dep hcd)
    | Err e => cases Result.ok_injective h; exact ⟨fun _ hi => (by cases hi), fun _ hp => by cases hp; exact ⟨e, rfl⟩⟩

/-- `inductive::validate_all`'s loop keeps the receipts on acceptance. -/
theorem validate_all_loop_lit (hArc : ArcGetMutLaw) :
    ∀ (iter : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (input : parse.Input) res,
      inductive.validate_all_loop0 iter input = Result.ok res → res.1 = .Ok () → LitInv input → LitInv res.2 := by
  partial_induct inductive.validate_all_loop0
  intro loop ih iter input res h hok hl
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hl
  | some nm =>
    obtain ⟨m, _, h⟩ := bind_eq_ok h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    obtain ⟨r, _, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hl
    | Ok val =>
      obtain ⟨decl, _, h⟩ := bind_eq_ok h
      obtain ⟨d, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, input1⟩, hcd, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => cases Result.ok_injective h; cases hok
      | Ok u =>
        cases u
        have hl1 := hl.dep hcd
        obtain ⟨d1, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hS : (∃ input2 iter2, s = .inl (input2, iter2) ∧ LitInv input2) ∨
            (∃ p, s = .inr p ∧ ∃ e, p.1 = .Err e) := by
          split at hs
          · obtain ⟨iter2, _, hs⟩ := bind_eq_ok hs
            obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
            obtain ⟨hin, hout⟩ := validate_rules_lit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs1 hl1
            cases s1 with
            | inl i5 => exact .inl ⟨i5, _, (Result.ok_injective hs).symm, hin i5 rfl⟩
            | inr p => exact .inr ⟨p, (Result.ok_injective hs).symm, hout p rfl⟩
          · exact .inl ⟨input1, _, (Result.ok_injective hs).symm, hl1⟩
        rcases hS with ⟨input2, iter2, rfl, hl2⟩ | ⟨p, rfl, e, he⟩
        · obtain ⟨⟨ctx, input3⟩, hctx, h⟩ := bind_eq_ok h
          obtain ⟨shape, -⟩ := input_context_progress hctx
          have hl3 : LitInv input3 :=
            hl2.congr (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape])
              (by rw [shape])
          obtain ⟨c, _, h⟩ := bind_eq_ok h
          obtain ⟨d2, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨r2, t⟩, hval, h⟩ := bind_eq_ok h
          have run := TermsRun.validate hArc hl3.store hl3.levels hl3.inst hval
          have hl4 : LitInv { input3 with t } :=
            hl3.grow (b := { input3 with t }) run.store run.levels run.inst hl3.tables hl3.rows run.xN rfl rfl rfl
              rfl (fun n hn => (declared_congr rfl rfl).mpr hn) fun _ _ sp => sp
          cases r2 with
          | Ok _ => exact ih _ _ _ h hok hl4
          | Err _ => cases Result.ok_injective h; exact hl4
        · cases Result.ok_injective h; exact absurd (he.symm.trans hok) (by simp)

/-- `inductive::validate_all` keeps the receipts on acceptance. -/
theorem validate_all_lit (hArc : ArcGetMutLaw) {inp inp' : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hl : LitInv inp) (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) : LitInv inp' := by
  unfold inductive.validate_all at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact validate_all_loop_lit hArc _ inp (.Ok (), inp') h rfl hl

/-- Interning the recursor names keeps the receipts: the interned spellings stay, and no row changes. -/
theorem reserved_recursor_names_lit {inp out : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hl : LitInv inp) (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, out)) : LitInv out := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨-, hout, hk, hgrow, hkeep, -⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, out) h1
  obtain ⟨hnt', -, hxk, -⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, out) h1 hl.tables
  dsimp only at hout hk hgrow hkeep hnt' hxk
  obtain ⟨R, hR⟩ := hl.rows
  have hR' : EnvRows out.env R := hR.of_declsKept hk
  have hv : out.views = inp.views := by rw [hout]
  exact hl.grow (by rw [hout]; exact hl.store) (by rw [hout]; exact hl.levels) (by rw [hout]; exact hl.inst) hnt'
    ⟨R, hR'⟩ (by rw [hout]; exact ArenaExtends.refl _) (by rw [hout]) (by rw [hout]) (by rw [hout]) (by rw [hout])
    (declared_of_rows_kept hR hR' hv fun _ hs => hs)
    fun nm hm sp => Spelled.intern hl.tables hnt' hk.1 (hkeep hl.tables.1).2 hxk hgrow (strLit_fixed nm hm) sp

/-- `install_inductive_metadata` writes over the block's present rows, keeping the receipts. -/
theorem install_metadata_lit {inp inp' : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32}
    (hl : LitInv inp)
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels =
      Result.ok inp') : LitInv inp' := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  exact install_metadata_loop_lit recursive reflexive nested result _ inp inp' h2 hl

/-- `Input::record_package_verdicts` keeps the receipts: the verifier returns the input's cells, and the capture and
the checking store write no field the receipts read. -/
theorem record_lit (vf : VerifierFrame) {s o : parse.Input} {R : U32 → Option env.Decl}
    (live : EnvOK s.t s.env synthetic.Context.LIVE R) (cache : CachedContextOK s) (closed : DeclsClosed s.t s.env)
    (checks : HolderOK s.t s.env s.checks.verdict_known s.checks.native)
    (base : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2) (unpacked : s.env.name_map.flat = none)
    (idle : s.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.local = Result.ok 0#usize)
    (hl : LitInv s) (h : parse.Input.record_package_verdicts s = Result.ok o) : LitInv o := by
  obtain ⟨ctx, u, store, taken, ops, capture, -, -, -, shape, cont⟩ :=
    record_package_verdicts_frame (rows := R) vf hl.store hl.levels hl.inst cache.1 closed checks base h
  obtain ⟨hs', hl', hi', -, hn, -, -, -, -, -⟩ :=
    cont (input_context_envOK live cache unpacked (SpellingRouteTotal.idle idle localLen) capture)
  obtain ⟨shape0, -⟩ := input_context_progress capture
  have he : o.env = s.env := by rw [shape, shape0]
  have hv : o.views = s.views := by rw [shape, shape0]
  exact hl.grow hs' hl' hi' (by rw [he]; exact hl.tables) (by rw [he]; exact hl.rows)
    (fun i x hx => by rw [hn]; exact hx) (by rw [shape, shape0]) (by rw [shape, shape0]) (by rw [shape, shape0])
    (by rw [shape, shape0]) (fun _ hn' => (declared_congr hv he).mpr hn') fun _ _ sp => by rw [he]; exact sp

/-- `generate_nested`'s receipts on acceptance: the obligation the literal walk takes. -/
def GenerateNestedLit : Prop :=
  ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (i4 o : parse.Input) recn v,
    inductive.generate_nested i4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recn .Generated =
      Result.ok (.Ok v, o) → LitInv i4 → LitInv o

/-- `inductive::check_block` on generated recursors keeps the receipts on acceptance. -/
theorem check_block_lit (hArc : ArcGetMutLaw) (hGenL : GenerateNestedLit)
    {s out : parse.Input} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    (hRec : ∀ o, parse.Input.record_package_verdicts s = Result.ok o → LitInv o)
    (h : inductive.check_block s inds ctors header .Generated = Result.ok (.Ok (), out)) : LitInv out := by
  unfold inductive.check_block at h
  obtain ⟨input1, hr1, h⟩ := bind_eq_ok h
  have L1 := hRec input1 hr1
  obtain ⟨rc, -, h⟩ := bind_eq_ok h
  cases rc with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  obtain ⟨⟨r1, input2⟩, hlit, h⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  have L2 := L1.literals (check_block_literals_input hlit) (check_block_literals_flag hlit)
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨s7, -, hs4⟩ := bind_eq_ok hs4
  obtain ⟨r2, -, hs4⟩ := bind_eq_ok hs4
  cases r2 with
  | Err _ =>
    cases Result.ok_injective hs4
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok used =>
  cases Result.ok_injective hs4
  obtain ⟨i0, -, h⟩ := bind_eq_ok h
  obtain ⟨r3, -, h⟩ := bind_eq_ok h
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  obtain ⟨r4, -, h⟩ := bind_eq_ok h
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  obtain ⟨r5, -, h⟩ := bind_eq_ok h
  cases r5 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  obtain ⟨⟨recnames, input4⟩, hrn, h⟩ := bind_eq_ok h
  have L4 := reserved_recursor_names_lit L2 hrn
  obtain ⟨r6, -, h⟩ := bind_eq_ok h
  cases r6 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  obtain ⟨⟨r7, input5⟩, hgen, h⟩ := bind_eq_ok h
  cases r7 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok v =>
  have L5 := hGenL inds ctors _ _ _ v hgen L4
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨used1, -, h⟩ := bind_eq_ok h
  obtain ⟨input6, hmeta, h⟩ := bind_eq_ok h
  obtain ⟨⟨r9, input8⟩, hval, h⟩ := bind_eq_ok h
  obtain ⟨r10, hr10, h⟩ := bind_eq_ok h
  obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have L6 := install_metadata_lit L5 hmeta
  cases r9 with
  | Ok u => cases u; exact validate_all_lit hArc L6 hval
  | Err e =>
    subst hr
    unfold core.result.Result.map_err at hr10
    obtain ⟨_, _, hr10⟩ := bind_eq_ok hr10
    cases Result.ok_injective hr10

/-- `inductive::block_header` writes only the interned parameter levels, which extend the level arena. -/
theorem block_header_lit {s s' : parse.Input} {inds : Slice inductive.Ind}
    {r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)} (hl : LitInv s)
    (h : inductive.block_header s inds = Result.ok (r, s')) : LitInv s' := by
  unfold inductive.block_header at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hl
  · unwind h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hsc, hok1, hlw1, hinst1, -⟩ := (terms_param_levels_steps ‹_›).ok hl.store hl.levels hl.inst
    exact hl.grow hok1 hlw1 hinst1 hl.tables hl.rows (by rw [hsc]; exact ArenaExtends.refl _) rfl rfl rfl rfl
      (fun _ hn => (declared_congr rfl rfl).mpr hn) fun _ _ sp => sp

/-- `inductive::add_typed` (`inductive.rs:518-557`) keeps the receipts on acceptance, from the facts a ready input
gives the verifier at the recording input. -/
theorem add_typed_lit (hArc : ArcGetMutLaw) (vf : VerifierFrame) (hGenL : GenerateNestedLit)
    {inp out : parse.Input} {blk : declaration.InductiveBlock}
    {rows R : U32 → Option env.Decl} {k : Nat} (hc : InputCore inp rows k)
    (live : EnvOK inp.t inp.env synthetic.Context.LIVE R) (cache : CachedContextOK inp)
    (closed : DeclsClosed inp.t inp.env) (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2) (hl : LitInv inp)
    (h : inductive.add_typed inp blk = Result.ok (.Ok (), out)) : LitInv out := by
  unfold inductive.add_typed at h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, -, h1⟩ := bind_eq_ok h
  rcases add_typed_loop_reach _ _ _ _ _ _ _ h1 with (he | ⟨inds', r', hbh⟩) | ⟨inds', ctorsO, header, s, -, hbh, hcb⟩
  · dsimp only at he; rw [he]; exact hl
  · exact block_header_lit hl hbh
  · have ls := block_header_lit hl hbh
    obtain ⟨-, -, -, -, -, hpl, hs⟩ := block_header_ok hbh
    obtain ⟨hsc, -, hlw1, -, hxL⟩ := (terms_param_levels_steps hpl).ok hc.store hc.levels hc.inst
    have hxN : ArenaExtends inp.t.scope.nodes s.t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
    have he : s.env = inp.env := by rw [hs]
    refine check_block_lit hArc hGenL (fun o hr => ?_) hcb
    exact record_lit vf (by rw [he]; exact live.grow hxN hc.levels.mem hlw1.mem hxL) (by rw [hs]; exact cache)
      (by rw [he]; exact closed.of_cells (by rw [hsc]))
      (by
        rw [he, show s.checks = inp.checks by rw [hs]]
        exact HolderOK.grow checks hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by
        rw [he, show s.base_verdicts = inp.base_verdicts by rw [hs]]
        exact HolderOK.grow base hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by rw [he]; exact hc.unpacked.2.2.2.2.2.2.1) (by rw [hs]; exact hc.views.current)
      (by rw [hs]; exact hc.views.localMap.1) ls hr

/-- `Input::declare` accepting a fresh inductive block at a ready input coupled to its journal returns an input with
the literal receipts: `add_typed` keeps them and `finish_package` writes only the checking store and the count. -/
theorem declare_block_lit (hArc : ArcGetMutLaw) (vf : VerifierFrame) (hGenL : GenerateNestedLit)
    {fullInd : Bool} {p : RustPrefix} {owners : List Nat} {ij : InputJournal}
    {inp inp' : parse.Input} {d : ReachData} {blk : declaration.InductiveBlock}
    (hR : InputReach fullInd p ij inp d) (hcpl : InputCoupled p owners ij inp)
    (htf : inp.transaction_failed = false)
    (hfresh : declaration.identical.Input.identical_redeclaration inp (.Inductive blk) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive blk) = Result.ok (.Ok (), inp')) : LiteralAdmission inp' := by
  have hr := hR.ready htf
  obtain ⟨mid, hcase, rfl⟩ := declare_inductive_route hR.core.views.root hR.core.views.current htf hfresh h
  rcases hcase with ⟨-, e, he⟩ | ⟨r0, temp, ha, hfin⟩
  · cases he
  · obtain ⟨rfl, s, c, -, rfl⟩ := finish_package_shape hfin
    have hl : LitInv inp := ⟨hr.literals, hr.phys.1.2.1, hr.phys.1.2.2.2, hR.core.keys.tables, hR.core.store,
      hR.core.levels, hR.core.inst, ⟨_, hR.core.rows⟩⟩
    have L : LitInv temp := add_typed_lit hArc vf hGenL hR.core hr.live hr.cached (hR.declsClosed hcpl htf)
      hr.checks.2 hr.baseHolder hl ha
    have L2 : LitInv { temp with checks := s, count := c } := LitInv.congr L rfl rfl rfl rfl rfl rfl rfl
    exact L2.lit

end Layered.Session
