import Layered.Check.PackageVerdicts
import Layered.Check.GenerateInnerBasics
import Layered.Check.InductiveClosed
import Layered.Check.ReserveNames
import Layered.Check.Uniform
import Layered.Check.EnvTransaction
import Layered.Check.SpellTrack

/-!
# Inductive Block Frames

The metadata rows, recursor name reservation, the literal checks' input frame, the dependency fields an input carries,
and the frames the passes around block generation provide.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The metadata row `install_inductive_metadata` installs for the family `ik.1` with index level `ik.2`. -/
def MetaRow (recursive reflexive : Bool) (nested : Usize) (result : U32) (ik : inductive.Ind × U32)
    (d : env.Decl) : Prop :=
  ∃ ident : alloc.sync.Arc env.Identity, d = { ik.1.d with
    kind := (env.Kind.Inductive ik.1.params ik.1.indices ik.1.ctors recursive reflexive nested ik.1.all result ik.2),
    identity := some ident }

theorem RowOK.metaRow {t : term.Terms} {ev : env.Environment} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {ik : inductive.Ind × U32} {d : env.Decl} (hd : MetaRow recursive reflexive nested result ik d)
    (hf : DeclFacts t ev ik.1.d) (hres : result.val < arenaLen t.u.levels) : RowOK t ev d := by
  obtain ⟨ident, rfl⟩ := hd
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk; exact hres
  · intro _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- `inductive::install_inductive_metadata` loop (`inductive.rs:2925-2955`): each family's row is
replaced by its metadata row, keeping the environment invariant. -/
theorem install_inductive_metadata_loop_ok (recursive reflexive : Bool) (nested : Usize) (result : U32)
    {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = ok res →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
      res.env.name_keys = inp.env.name_keys ∧ res.env.name_intern = inp.env.name_intern ∧
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        EnvOK t res.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h rows hE hres hfs
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h1
    cases Result.ok_injective h1
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, [], .nil, hE⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
    obtain ⟨a, -, h5⟩ := bind_eq_ok h4
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h5
    have hdd := decl_clone_eq hd
    subst d
    rw [vec_clone_ok (fun _ => rfl)] at hv hv1
    have hvv := Result.ok_injective hv
    have hvv1 := Result.ok_injective hv1
    subst v v1
    rw [hfst] at hfs
    have hrowd : MetaRow recursive reflexive nested result (i1, index)
        { i1.d with
          kind := (env.Kind.Inductive i1.params i1.indices i1.ctors recursive reflexive nested i1.all result index),
          identity := some a } := ⟨a, rfl⟩
    have hrow := RowOK.metaRow hrowd (hfs i1 List.mem_cons_self) hres
    obtain ⟨hE1, hinp1⟩ := EnvOK.replace hE hrep hrow
    obtain ⟨-, hnames, hmap, hkeys, hint, -⟩ := replace_rows hE.table hrep
    obtain ⟨hres', hn2, hm2, hk2, hi2, ds, hds, hE2⟩ := ih iter1 inp1 res h6 _ hE1 hres (fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hfs i (List.mem_cons_of_mem _ hi)
      exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
    refine ⟨by rw [hres', hinp1], by rw [hn2, hnames], by rw [hm2, hmap], by rw [hk2, hkeys], by rw [hi2, hint], _ :: ds,
      by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds, by simpa using hE2⟩

/-- `inductive::install_inductive_metadata` (`inductive.rs:2925-2955`): the formers' rows are replaced by
their metadata rows, keeping the environment invariant, and only the environment changes. -/
theorem install_inductive_metadata_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {index_levels : Slice U32} {rows : U32 → Option env.Decl}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = ok inp')
    (hE : EnvOK t inp.env ctx rows) (hres : result.val < arenaLen t.u.levels)
    (hfs : ∀ i ∈ inds.val, DeclFacts t inp.env i.d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      inp'.env.name_intern = inp.env.name_intern ∧ ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) (inds.val.zip index_levels.val) ds ∧
        EnvOK t inp'.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨hinp, hn, hm, hk, hi, ds, hds, hE2⟩ :=
    install_inductive_metadata_loop_ok recursive reflexive nested result _ inp inp' h2 rows hE hres
      (by simpa [sliceRest] using hfs)
  exact ⟨hinp, hn, hm, hk, hi, ds, by simpa [sliceRest] using hds, hE2⟩

#print axioms install_inductive_metadata_ok

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`): each type gets a recursor name,
interned into the environment, and only the environment changes. -/
theorem reserved_recursor_names_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = ok out →
      out.1.val.length = recnames.val.length + (sliceRest iter).length ∧ out.2 = { inp with env := out.2.env } ∧
      DeclsKept inp.env out.2.env ∧ NamesGrow inp.env out.2.env ∧ NamesKeep inp.env out.2.env ∧
      NewCells inp.env out.2.env := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, DeclsKept.refl _, NamesGrow.refl _, NamesKeep.refl _, NewCells.refl _⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hsn
    obtain ⟨hlen, hout, hk2, hg2, hkeep2, hc2⟩ := ih iter1 { inp with env := e } recnames1 out h3
    refine ⟨?_, by rw [hout], hk.trans hk2, hg.trans hg2, hkeep.trans hkeep2, hc.trans hkeep hc2 hkeep2⟩
    rw [hlen, Layered.Nbe.vec_push hpush, hcons]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`): one recursor name per type, interned
into the environment, which keeps the environment invariant; only the environment changes. -/
theorem reserved_recursor_names_ok {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = ok (recnames, inp')) (hE : EnvOK t inp.env ctx rows) :
    recnames.val.length = names.val.length ∧ inp' = { inp with env := inp'.env } ∧
      ArenaExtends inp.env.names inp'.env.names ∧ EnvOK t inp'.env ctx rows := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hlen, hout, hk, hg, hkeep, hc⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  exact ⟨by simpa [sliceRest, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hlen, hout,
    (hkeep hE.namesWF).2, hE.intern hk hg hkeep hc⟩

#print axioms reserved_recursor_names_ok

/-- The input an early-exit loop over an input ends with. -/
def litOut : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) →
    parse.Input
  | .inl i => i
  | .inr p => p.2

/-- The fields the dependency check reads beside the environment and the terms: the views, the recording
flag and the two dependency tables. -/
def DepFields (a b : parse.Input) : Prop :=
  a.views = b.views ∧ a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧
    a.dep_graph.owner = b.dep_graph.owner

theorem DepFields.refl (a : parse.Input) : DepFields a a := ⟨rfl, rfl, rfl, rfl⟩

theorem DepFields.trans {a b c : parse.Input} (h1 : DepFields a b) (h2 : DepFields b c) : DepFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- An input step keeps the environment, the terms, the checking store and the dependency fields. -/
def InputFrame (i i' : parse.Input) : Prop :=
  i'.env = i.env ∧ i'.t = i.t ∧ i'.checks = i.checks ∧ DepFields i' i ∧
    (i'.context = i.context ∧ i'.context_source = i.context_source ∧ i'.context_reset = i.context_reset ∧
      i'.generations = i.generations ∧ i'.base_verdicts = i.base_verdicts)

theorem InputFrame.refl (i : parse.Input) : InputFrame i i :=
  ⟨rfl, rfl, rfl, DepFields.refl i, rfl, rfl, rfl, rfl, rfl⟩

theorem InputFrame.trans {a b c : parse.Input} (h1 : InputFrame a b) (h2 : InputFrame b c) : InputFrame a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
    b9.trans a9⟩

theorem string_literal_support_input {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputFrame.refl _)

theorem check_string_literals_loop_input (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = ok s → InputFrame i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact InputFrame.refl _ | exact string_literal_support_input ‹_›)
    | exact ih _ _ _ h

/-- `Input::check_string_literals` keeps the environment, the terms and the checking store. -/
theorem check_string_literals_input {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact InputFrame.refl _
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_input _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_input :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_input (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = ok s → InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputFrame.refl _)
    | exact (check_string_literals_input ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_input ‹_›)

theorem check_block_literals_loop1_input :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h3
      exact hf
    | Ok _ =>
      simp only at hs1
      split at hs1
      · obtain ⟨_, -, hs2⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2', hs3⟩ := bind_eq_ok hs2
        have hf2 := check_block_literals_rules_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s2 hs2'
        cases s2 with
        | inl input2 =>
          cases Result.ok_injective hs3
          exact hf.trans (hf2.trans (ih _ _ _ s h3))
        | inr p =>
          cases Result.ok_injective hs3
          cases Result.ok_injective h3
          exact hf.trans hf2
      · cases Result.ok_injective hs1
        exact hf.trans (ih _ _ _ s h3)

/-- `inductive::check_block_literals` (`inductive.rs:640-655`) keeps the environment, the terms and the
checking store. -/
theorem check_block_literals_input {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = ok (r, input')) : InputFrame input input' := by
  unfold inductive.check_block_literals at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hf := check_block_literals_loop0_input _ _ s hs
  cases s with
  | inr p => cases Result.ok_injective h1; exact hf
  | inl input1 =>
    simp only at h1
    cases recursors with
    | Generated => cases Result.ok_injective h1; exact hf
    | Export recs =>
      simp only at h1
      obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hf1 := check_block_literals_loop1_input _ _ _ s1 hs1
      cases s1 with
      | inl input2 => cases Result.ok_injective h3; exact hf.trans hf1
      | inr p => cases Result.ok_injective h3; exact hf.trans hf1

#print axioms check_block_literals_input

/-- `inductive::generate` (`inductive.rs:968-975`) accepts what `generate_inner` accepts. -/
theorem generate_ok {inp out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {x : alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32}
    (h : inductive.generate inp inds ctors recnames = ok (.Ok x, out)) :
    inductive.generate_inner inp inds ctors recnames = ok (.Ok x, out) := by
  unfold inductive.generate at h
  obtain ⟨⟨r, inp1⟩, hgi, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  obtain ⟨r1, hme, h2⟩ := bind_eq_ok h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
  cases r with
  | Err _ =>
    unfold core.result.Result.map_err at hme
    obtain ⟨_, _, hme⟩ := bind_eq_ok hme
    cases Result.ok_injective hme
  | Ok v =>
    unfold core.result.Result.map_err at hme
    cases Result.ok_injective hme
    exact hgi

/-- `inductive::generate_nested` (`inductive.rs:2858-2918`) on a block of generated recursors: the
nested pass builds its state and replaces the constructors' nested occurrences; when it finds none,
the block is generated by `generate_inner` on the input the pass leaves, with no nested types. -/
theorem generate_nested_flat {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nested : Usize} {res : U32} {ils : alloc.vec.Vec U32}
    (h : inductive.generate_nested input inds ctors recnames .Generated =
      ok (.Ok (decls, recursive, reflexive, nested, res, ils), out)) :
    ∃ (nst nst1 : inductive.Nested) (inp1 inp2 : parse.Input),
      inductive.Nested.new input inds ctors = ok (.Ok nst, inp1) ∧
      inductive.Nested.replace_ctors nst inp1 = ok (.Ok (), nst1, inp2) ∧
      (nst1.mapping.val = [] → nested = 0#usize ∧
        inductive.generate_inner inp2 inds ctors recnames = ok (.Ok (decls, recursive, reflexive, res, ils), out)) := by
  unfold inductive.generate_nested at h
  obtain ⟨⟨r, inp1⟩, hnew, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | Ok nst =>
  simp only at h1
  obtain ⟨⟨r1, nst1, inp2⟩, hrc, h2⟩ := bind_eq_ok h1
  try simp only [Aeneas.Std.uncurry_apply_pair] at h2
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok u =>
  cases u
  refine ⟨nst, nst1, inp1, inp2, hnew, hrc, fun hmap => ?_⟩
  simp only at h2
  obtain ⟨r2, -, h3⟩ := bind_eq_ok h2
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h3)).1
  | Ok _ =>
  simp only at h3
  obtain ⟨s, hs, h4⟩ := bind_eq_ok h3
  cases Result.ok_injective hs
  simp only at h4
  have hlen : alloc.vec.Vec.len nst1.mapping = 0#usize :=
    UScalar.eq_of_val_eq (by change nst1.mapping.val.length = (0#usize).val; rw [hmap]; rfl)
  simp only [hlen, ↓reduceIte] at h4
  obtain ⟨⟨r3, inp3⟩, hgen, h5⟩ := bind_eq_ok h4
  try simp only [Aeneas.Std.uncurry_apply_pair] at h5
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
  | Ok val2 =>
  obtain ⟨g1, g2, g3, g4, g5⟩ := val2
  have h6 := Result.ok_injective h5
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h6
  obtain ⟨⟨rfl, rfl, rfl, hnn, rfl, rfl⟩, rfl⟩ := h6
  exact ⟨by rw [← hnn], generate_ok hgen⟩

/-- `inductive::generate_nested` (`inductive.rs:2886-2900`) with supplied recursors only adds a check of the
nested count, so an accepted run is the run with generated recursors. -/
theorem generate_nested_export {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {records : inductive.BlockRecords}
    {x : alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32}
    (h : inductive.generate_nested input inds ctors recnames records = ok (.Ok x, out)) :
    inductive.generate_nested input inds ctors recnames .Generated = ok (.Ok x, out) := by
  cases records with
  | Generated => exact h
  | Export recs =>
  unfold inductive.generate_nested at h ⊢
  obtain ⟨⟨r, i1⟩, hr, h⟩ := bind_eq_ok h
  rw [hr, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok nst =>
  simp only at h ⊢
  obtain ⟨⟨r1, n1, i2⟩, hr1, h⟩ := bind_eq_ok h
  rw [hr1, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  simp only at h ⊢
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  rw [hr2, bind_ok]
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  simp only at h ⊢
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  rw [bind_ok]
  cases s with
  | inl u =>
    cases u
    exact h
  | inr p =>
    unwind hs
    all_goals first
      | (cases Result.ok_injective hs
         simp only at h
         cases (Prod.mk.inj (Result.ok_injective h)).1)
      | cases Result.ok_injective hs

/-- The nested pass of `generate_nested` on a block it finds no nested occurrence in
(`inductive.rs:2132-2187`, `inductive.rs:2410-2425`): `Nested::new` opens the block's parameters in a
checker at the input's captured context and the store `package_store` selects there, and
`replace_ctors` rebuilds the constructors' types, binding each with a checker at that context. On an
idle input whose context cache is clean every capture returns the cached context unchanged
(`parse/views.rs:805-820`), so only the terms, which grow and keep their invariants, and the checking
store change; the store's verdict map keeps its receipts at its key (the selection may seed it from the
base map at the captured key, `package_store`), and its values keep the store invariant in the static
world of the captured context over the grown terms. -/
def NestedPassFrame : Prop :=
  ∀ (rows : U32 → Option env.Decl) (inp inp1 inp2 : parse.Input) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (nst nst1 : inductive.Nested) (G : Ghost),
    StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
    EnvOK inp.t inp.env synthetic.Context.LIVE rows →
    inp.env.name_map.flat = none → inp.views.current = none →
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize →
    CachedContextOK inp → inp.context_reset = false →
    inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) →
    HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native →
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2 →
    StoreInv (staticWorld inp.t inp.env inp.context inp.context.known) G inp.checks inp.env →
    inductive.Nested.new inp inds ctors = ok (.Ok nst, inp1) →
    inductive.Nested.replace_ctors nst inp1 = ok (.Ok (), nst1, inp2) → nst1.mapping.val = [] →
    inp2 = { inp with t := inp2.t, checks := inp2.checks } ∧
      ArenaExtends inp.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp2.t.u.levels ∧
      StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
      HolderOK inp2.t inp.env inp2.checks.verdict_known inp2.checks.native ∧
      ∃ G', StoreInv (staticWorld inp2.t inp.env inp.context inp.context.known) G' inp2.checks inp.env

/-- The refusals of the nested pass at its two calls, from the same clean idle input as `NestedPassFrame`:
`Nested::new` returning a Rust error (`inductive.rs:2132-2168`, which puts the checker's parts back before
the error), and `replace_ctors` returning one after a successful `Nested::new` (`inductive.rs:2171-2187`).
Every capture on the path returns the cached context unchanged (`parse/views.rs:805-820`). The entry store
invariant at the captured context starts the engines whose postconditions hold for every returned result,
an error included; their runs keep the verdict map, so the holder grows along the terms and names. On the
first refusal only the terms and the checking store change. On the second the name tables may also have
grown: four interning sites run before later fallible steps, the `name`, `replace_prefix` and `append_after`
calls of `auxiliary_name` (`inductive.rs:2649-2661`) and the `replace_prefix` call of `add_auxiliary_ctor`
(`inductive.rs:2665-2705`). No declaration is written, the synthetic install counter stays, the name tables
stay consistent, and the journal is kept. `NamesGrow` gives, for each lookup, the old answer or a fresh
index; equality for a particular old lookup needs its own argument. `NamesKeep` speaks of the old arena
cells. No value invariant is stated at exit: `finish_package` resets the values on both verdicts. Not
covered: a refusal of `group_order`, the nested success route, and refusals inside `generate`. -/
def NestedPassRefusalFrame : Prop :=
  ∀ (rows : U32 → Option env.Decl) (inp inp1 inp2 : parse.Input) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (nst nst1 : inductive.Nested) (G : Ghost) (e : error_ast.Error error.Diagnostic),
    StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
    EnvOK inp.t inp.env synthetic.Context.LIVE rows →
    inp.env.name_map.flat = none → inp.views.current = none →
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize →
    CachedContextOK inp → inp.context_reset = false →
    inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) →
    HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native →
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2 →
    StoreInv (staticWorld inp.t inp.env inp.context inp.context.known) G inp.checks inp.env →
    (inductive.Nested.new inp inds ctors = ok (.Err e, inp1) →
      inp1 = { inp with t := inp1.t, checks := inp1.checks } ∧
        ArenaExtends inp.t.scope.nodes inp1.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp1.t.u.levels ∧
        StoreOK inp1.t.u.levels inp1.t.scope ∧ LevelArenaWF inp1.t.u.levels ∧ InstOK inp1.t ∧
        HolderOK inp1.t inp.env inp1.checks.verdict_known inp1.checks.native) ∧
    (NameTablesOK inp.env → inductive.Nested.new inp inds ctors = ok (.Ok nst, inp1) →
      inductive.Nested.replace_ctors nst inp1 = ok (.Err e, nst1, inp2) →
      inp2 = { inp with t := inp2.t, checks := inp2.checks, env := inp2.env } ∧
        ArenaExtends inp.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp2.t.u.levels ∧
        StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
        inp2.env.decls = inp.env.decls ∧ inp2.env.synthetic_installs = inp.env.synthetic_installs ∧
        NamesGrow inp.env inp2.env ∧ NamesKeep inp.env inp2.env ∧ ArenaExtends inp.env.name_keys inp2.env.name_keys ∧
        NameTablesOK inp2.env ∧ (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp2.env snaps) ∧
        HolderOK inp2.t inp2.env inp2.checks.verdict_known inp2.checks.native)

#print axioms generate_nested_flat

/-- `inductive::reserved_recursor_names` interns the structural names `X.rec` over environments whose
name tables are consistent: a name already interned is found again without touching the name map, and a
new one gets a fresh name and its display text, which is none of the known constants' texts. So the
name tables stay consistent, the known constants are unchanged, native authorization persists, and the
recursor names are interned names whose texts are not reserved. -/
def RecursorNamesFrame : Prop :=
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inductive.reserved_recursor_names inp names = ok (recnames, inp') →
    nbe.Known.new inp'.env synthetic.Context.LIVE = nbe.Known.new inp.env synthetic.Context.LIVE ∧
    NameTablesOK inp'.env ∧
    (∀ rn ∈ recnames.val, rn.val < arenaLen inp'.env.names ∧
      ∀ text, arenaCell inp'.env.names rn.val = some text → text ∉ reservedTexts) ∧
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env synthetic.Context.LIVE rs →
      EnvOK t' inp'.env synthetic.Context.LIVE rs' →
      ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env synthetic.Context.LIVE m →
      NativeMatch t' inp'.env synthetic.Context.LIVE m

/-- A recursor name: an interned name whose text is not reserved. -/
def RecGood (ev : env.Environment) (rn : U32) : Prop :=
  rn.val < arenaLen ev.names ∧ ∀ text, arenaCell ev.names rn.val = some text → text ∉ reservedTexts

theorem RecGood.mono {ev ev' : env.Environment} {rn : U32} (h : RecGood ev rn) (hw : InMemoryArenaWF ev.names)
    (hw' : InMemoryArenaWF ev'.names) (hx : ArenaExtends ev.names ev'.names) : RecGood ev' rn := by
  obtain ⟨hlt, hs⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hlt (arenaLen_le_of_extends hw hw' hx), fun text hc => ?_⟩
  obtain ⟨x, hx0⟩ := arenaCell_of_lt hw hlt
  obtain rfl := Option.some.inj (hc.symm.trans (hx _ _ hx0))
  exact hs text hx0

/-- Writing the name map back keeps the synthetic install counter. -/
theorem name_map_mut_synthetic_installs {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = ok (m, back)) :
    ∀ m', (back m').synthetic_installs = ev.synthetic_installs := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  intro m'
  rfl

/-- Interning a name touches only the name tables: the synthetic install counter stays. -/
theorem intern_name_synthetic_installs {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : ev'.synthetic_installs = ev.synthetic_installs := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨n0, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, back⟩, hent, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, hV⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok hV
    cases s with
    | inr p =>
      cases key1 with
      | Root =>
        cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rfl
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
      simp only [lift, bind_ok, alloc.sync.Arc.clone] at h
      obtain ⟨display, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨entry2, hins, h⟩ := bind_eq_ok h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rfl
      · obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hmins, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact name_map_mut_synthetic_installs hnm m2

/-- The recursor-name loop keeps the name map's flat table, on consistent name tables, and the synthetic
install counter. -/
theorem reserved_recursor_names_loop_fixed :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = ok out → NameTablesOK inp.env →
      out.2.env.name_map.flat = inp.env.name_map.flat ∧
        out.2.env.synthetic_installs = inp.env.synthetic_installs := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    exact ⟨rfl, rfl⟩
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', -, -, -⟩ := str_name_tables hnt hsn
    have hsn' := hsn
    unfold env.Environment.str_name at hsn'
    obtain ⟨a, -, hin⟩ := bind_eq_ok hsn'
    obtain ⟨-, -, hflat⟩ := intern_name_shape hnt hin
    have hsyn := intern_name_synthetic_installs hin
    obtain ⟨hf, hs⟩ := ih iter1 { inp with env := e } recnames1 out h3 hnt'
    exact ⟨hf.trans hflat, hs.trans hsyn⟩

/-- A spelling reads the same result in views with the same route,
declarations and raw lookup at that text. -/
theorem spelling_eq_of_name_lookup {inp inp' : parse.Input} (views : inp'.views = inp.views)
    (decls : inp'.env.decls = inp.env.decls) {text : Str}
    (lookup : nameGet inp'.env text = nameGet inp.env text) :
    parse.views.Input.spelling inp' text = parse.views.Input.spelling inp text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  simp only [env.Environment.impl.name_map, env.Environment.impl.decls, bind_ok]
  unfold nameGet at lookup
  rw [lookup, views, decls]

/-- The spelling texts of `synthetic::SPELLINGS`. -/
def spellingStrings : List String :=
  ["And", "Bool", "Bool.false", "Bool.true", "Char", "Char.ofNat", "Eq", "Iff", "List", "List.cons", "List.nil",
    "Nat", "Nat.succ", "Nat.zero", "Nonempty", "Quot", "Quot.mk", "String", "String.ofList", "True", "autoParam",
    "eagerReduce", "optParam", "outParam", "semiOutParam"]

theorem spellingText_mem {text : Str} (h : SpellingText text) : ∃ K ∈ spellingStrings, text = toStr K := by
  obtain ⟨i, hi⟩ := h
  have hv : synthetic.SPELLINGS.val = spellingStrings.map toStr := by
    unfold synthetic.SPELLINGS spellingStrings
    simp [Aeneas.Std.Array.make]
  rw [hv, List.getElem?_map] at hi
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨K, List.mem_of_getElem? hK, rfl⟩

theorem rec_safe_spellings : ∀ K ∈ spellingStrings, K.length ≤ 1000 ∧ K ≠ "rec" ∧ K ≠ "«rec»" ∧
    ¬ ('.' :: "rec".toList) <:+ K.toList ∧ ¬ ('.' :: "«rec»".toList) <:+ K.toList := by
  decide

/-- The recursor-name loop keeps the name-map answer of every spelling text, on consistent name tables. -/
theorem reserved_recursor_names_loop_spellings :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = ok out → NameTablesOK inp.env →
      ∀ text, SpellingText text → nameGet out.2.env text = nameGet inp.env text := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt text hsp
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    rfl
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', hget, -, -⟩ := str_name_tables hnt hsn
    rw [ih iter1 { inp with env := e } recnames1 out h3 hnt' text hsp]
    obtain ⟨K, hK, rfl⟩ := spellingText_mem hsp
    rcases hget (toStr K) with he | ⟨d, hd, hdK, -⟩
    · exact he
    · obtain ⟨a, b, c, e', f⟩ := rec_safe_spellings K hK
      exact absurd hdK.symm (recDisplay_ne hd a b c e' f)

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`) on consistent name tables keeps
them consistent, leaves the known texts' lookups as they were, grows the key arena, and interns recursor
names. -/
theorem reserved_recursor_names_loop_tables :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = ok out → NameTablesOK inp.env →
      NameTablesOK out.2.env ∧ (∀ K ∈ knownTexts, nameGet out.2.env (toStr K) = nameGet inp.env (toStr K)) ∧
      ArenaExtends inp.env.name_keys out.2.env.name_keys ∧
      ((∀ rn ∈ recnames.val, RecGood inp.env rn) → ∀ rn ∈ out.1.val, RecGood out.2.env rn) := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    exact ⟨hnt, fun _ _ => rfl, ArenaExtends.refl _, fun h => h⟩
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', hget, hcell, hxk⟩ := str_name_tables hnt hsn
    obtain ⟨-, -, hkeep, -⟩ := str_name_interns hsn
    obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := ih iter1 { inp with env := e } recnames1 out h3 hnt'
    refine ⟨hntO, fun K hK => ?_, hxk.trans hxkO, fun hgood => hgoodO fun rn hrn => ?_⟩
    · rw [hknO K hK]
      rcases hget (toStr K) with he | ⟨d, hd, hdK, -⟩
      · exact he
      · exact absurd hdK.symm (recDisplay_safe hd (List.mem_append_left _ hK))
    · rw [Layered.Nbe.vec_push hpush, List.mem_append, List.mem_singleton] at hrn
      rcases hrn with hrn | rfl
      · exact (hgood rn hrn).mono hnt.1 hnt'.1 (hkeep hnt.1).2
      · exact rec_name_unreserved hnt' hcell

/-- Interning the recursor names keeps a clean context cache: the cached context resolves as before, the
synthetic install counter and the views stay, and no spelling text changes its spelling. -/
theorem reserved_recursor_names_cached {inp inp' : parse.Input} {names : Slice U32}
    {recnames : alloc.vec.Vec U32} (hc : CachedContextOK inp) (hnt : NameTablesOK inp.env)
    (h : inductive.reserved_recursor_names inp names = ok (recnames, inp')) :
    CachedContextOK inp' ∧ inp' = { inp with env := inp'.env } ∧
      inp'.env.synthetic_installs = inp.env.synthetic_installs ∧ inp'.env.name_map.flat = inp.env.name_map.flat ∧
      inp'.env.decls = inp.env.decls ∧ ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨-, hout, hk, -, -, -⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  obtain ⟨hflat, hsyn⟩ := reserved_recursor_names_loop_fixed _ inp _ (recnames, inp') h1 hnt
  have hsp := reserved_recursor_names_loop_spellings _ inp _ (recnames, inp') h1 hnt
  obtain ⟨-, -, hxk, -⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt
  simp only at hout hflat hsyn hsp hxk
  obtain ⟨hres, hlive, hgen, hspell⟩ := hc
  have hctx : inp'.context = inp.context := by rw [hout]
  have hviews : inp'.views = inp.views := by rw [hout]
  refine ⟨⟨?_, by rw [hctx]; exact hlive, by rw [hctx, show inp'.generations = inp.generations by rw [hout]]; exact hgen,
    fun hr hsrc text hst o hso => ?_⟩, hout, hsyn, hflat, hk.1, hxk⟩
  · intro i text o ht hk'
    rw [hctx, resolve_nonlive_env hlive]
    exact hres i text o ht (by rw [← hctx]; exact hk')
  · have hr0 : inp.context_reset = false := by rw [← show inp'.context_reset = inp.context_reset by rw [hout]]; exact hr
    have hsrc0 : inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) := by
      rw [← hsyn, ← hviews, ← show inp'.context_source = inp.context_source by rw [hout]]; exact hsrc
    have hseq := spelling_eq_of_name_lookup (inp := inp) (inp' := inp') hviews hk.1 (hsp text hst)
    rw [hctx, resolve_nonlive_env hlive]
    exact hspell hr0 hsrc0 text hst o (by rw [← hseq]; exact hso)

/-- The recursor names do not change any fixed raw spelling lookup or
the view route those keys take. -/
theorem reserved_recursor_names_route {inp inp' : parse.Input} {names : Slice U32}
    {recnames : alloc.vec.Vec U32} (route : SpellingRouteTotal inp) (hnt : NameTablesOK inp.env)
    (call : inductive.reserved_recursor_names inp names = ok (recnames, inp')) :
    SpellingRouteTotal inp' := by
  unfold inductive.reserved_recursor_names at call
  obtain ⟨iter, iterAt, next⟩ := bind_eq_ok call
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iterAt
  cases Result.ok_injective iterAt
  obtain ⟨_, shape, _, _, _, _⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') next
  change inp' = { inp with env := inp'.env } at shape
  exact route.of_frame (by rw [shape]) (reserved_recursor_names_loop_spellings _ inp _ (recnames, inp') next hnt)

/-- `inductive::reserved_recursor_names` keeps native authorization: interning the recursor names over
consistent name tables leaves an authorized name authorized over grown terms and rows. -/
def RecursorNamesAuthFrame : Prop :=
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inductive.reserved_recursor_names inp names = ok (recnames, inp') →
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env synthetic.Context.LIVE rs →
      EnvOK t' inp'.env synthetic.Context.LIVE rs' →
      ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env synthetic.Context.LIVE m →
      NativeMatch t' inp'.env synthetic.Context.LIVE m

/-- `inductive::reserved_recursor_names` keeps the lookups of the known texts. -/
theorem reserved_recursor_names_texts {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (h : inductive.reserved_recursor_names inp names = ok (recnames, inp')) :
    ∀ K ∈ knownTexts, nameGet inp'.env (toStr K) = nameGet inp.env (toStr K) := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact (reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt).2.1

/-- `inductive::reserved_recursor_names` keeps consistent name tables consistent and the known constants,
and interns names whose texts are not reserved. -/
theorem recursorNamesFrame_of (hRA : RecursorNamesAuthFrame) : RecursorNamesFrame := by
  intro inp inp' names recnames hnt h
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt
  refine ⟨known_new_of_texts hknO _, hntO, fun rn hrn => hgoodO (fun r hr => by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hr) rn hrn, ?_⟩
  have hfull : inductive.reserved_recursor_names inp names = ok (recnames, inp') := by
    unfold inductive.reserved_recursor_names
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    exact h1
  exact hRA inp inp' names recnames hnt hfull

#print axioms recursorNamesFrame_of

/-- The world of an engine over the environment with the recursor names interned extends the world of
the same engine over the environment before. -/
theorem recursor_names_world (hRN : RecursorNamesFrame) {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (h : inductive.reserved_recursor_names inp names = ok (recnames, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) {en : nbe.Engine} (ht : en.t = inp.t)
    (hev : en.env = inp'.env) (hctx : en.context = synthetic.Context.LIVE) :
    WorldExtends (engineWorld { en with env := inp.env }) (engineWorld en) := by
  obtain ⟨-, -, hnx, hE'⟩ := reserved_recursor_names_ok h hE
  obtain ⟨-, -, -, hauth⟩ := hRN _ _ _ _ hnt h
  exact engineWorld_extends_grow (by rw [ht]; exact ArenaExtends.refl _) (by rw [ht]; exact ArenaExtends.refl _)
    hE.table (by rw [hev]; exact hE'.table) (fun _ _ h => h) hE.namesWF (by rw [hev]; exact hE'.namesWF)
    (by rw [hev]; exact hnx) rfl
    (fun n ha => by
      change NativeMatch en.t inp.env en.context n at ha
      rw [ht, hctx] at ha
      rw [ht, hev, hctx]
      exact hauth _ _ _ _ n hok hlw hE hE' (ArenaExtends.refl _) (ArenaExtends.refl _) (fun _ _ h => h) ha)

/-- The store invariant carries across the interning of the recursor names. -/
theorem StoreInvAt.recursor_names (hRN : RecursorNamesFrame) {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32} {kn : nbe.Known}
    (hnt : NameTablesOK inp.env) (h : inductive.reserved_recursor_names inp names = ok (recnames, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hst : StoreInvAt inp.t inp.env kn inp.checks)
    (hv : VerdictsOK inp.t inp.env synthetic.Context.LIVE inp.checks.native) :
    VerdictsOK inp.t inp'.env synthetic.Context.LIVE inp.checks.native ∧
    StoreInvAt inp.t inp'.env kn inp.checks := by
  obtain ⟨_, _, _, hE'⟩ := reserved_recursor_names_ok h hE
  obtain ⟨_, _, _, ha⟩ := hRN _ _ _ _ hnt h
  have hv' : VerdictsOK inp.t inp'.env synthetic.Context.LIVE inp.checks.native := fun n hn =>
    ha _ _ _ _ n hok hlw hE hE' (ArenaExtends.refl _) (ArenaExtends.refl _) (fun _ _ h => h) (hv n hn)
  refine ⟨hv', ?_⟩
  intro en ht hev hctx hkn
  obtain ⟨G, hG⟩ := hst { en with env := inp.env } ht rfl hctx hkn
  exact ⟨G, (StoreInv.env_grow hG hE hE' (fun _ _ h => h)).mono_world_of_native
    (recursor_names_world hRN hnt h hok hlw hE ht hev hctx)
    (VerdictsOK.nativeOK_for (by rw [ht, hev, hctx]; exact hv'))⟩

/-- `builtins::validate` (`builtins.rs:68-137`) grows the term store, keeping its invariants: it checks a
reserved declaration's signature on a fresh checker over the terms. -/
def BuiltinsValidateFrame : Prop :=
  ∀ (t t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
    builtins.validate t ev ctx d = ok (r, t') →
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.u.levels t'.u.levels

/-- The term store of an input grows, keeping its invariants. -/
def TermsGrow (t t' : term.Terms) : Prop :=
  StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.u.levels t'.u.levels

theorem TermsGrow.refl (t : term.Terms) : TermsGrow t t := fun hok hlw hinst =>
  ⟨hok, hlw, hinst, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem TermsGrow.trans {a b c : term.Terms} (h1 : TermsGrow a b) (h2 : TermsGrow b c) : TermsGrow a c :=
  fun hok hlw hinst =>
    let ⟨hok1, hlw1, hinst1, hn1, hl1⟩ := h1 hok hlw hinst
    let ⟨hok2, hlw2, hinst2, hn2, hl2⟩ := h2 hok1 hlw1 hinst1
    ⟨hok2, hlw2, hinst2, hn1.trans hn2, hl1.trans hl2⟩

theorem ValidateChain.grow (hbv : BuiltinsValidateFrame) {t t' : term.Terms} (h : ValidateChain t t') :
    TermsGrow t t' := by
  induction h with
  | refl => exact TermsGrow.refl _
  | step hv _ ih => exact TermsGrow.trans (fun hok hlw hinst => hbv _ _ _ _ _ _ hv hok hlw hinst) ih

/-- `inductive::check_block` loop (`inductive.rs:595-597`): the used names gain the generated ones. -/
theorem check_block_loop_mem :
    ∀ (iter : core.slice.iter.Iter env.Decl)
      (used used' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.check_block_loop iter used = ok used' →
      ∀ q, SetMem used' q ↔ SetMem used q ∨ q ∈ (sliceRest iter).map (·.name) := by
  partial_induct inductive.check_block_loop
  intro loop ih iter used used' h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    intro q; rw [hnil]; simp
  | some d =>
    simp only at h1
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨b, used1⟩, hins, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨-, -, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    intro q
    rw [ih iter1 used1 used' h2 q, hmem q, hcons]
    simp only [List.map_cons, List.mem_cons]
    tauto

/-- The world of an engine over grown terms extends the world of the same engine over the terms before. -/
theorem terms_grow_world (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {t t' : term.Terms}
    {ev : env.Environment} (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hE' : EnvOK t' ev synthetic.Context.LIVE rows)
    (hxN : ArenaExtends t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends t.u.levels t'.u.levels)
    {en : nbe.Engine} (ht : en.t = t') (hev : en.env = ev) (hctx : en.context = synthetic.Context.LIVE) :
    WorldExtends (engineWorld { en with t := t }) (engineWorld en) :=
  engineWorld_extends_grow (by rw [ht]; exact hxN) (by rw [ht]; exact hxL) (by rw [hev]; exact hE.table)
    (by rw [hev]; exact hE'.table) (fun _ _ h => h) (by rw [hev]; exact hE.namesWF) (by rw [hev]; exact hE'.namesWF)
    (ArenaExtends.refl _) rfl
    (fun n ha => by
      change NativeMatch t en.env en.context n at ha
      rw [ht, hev, hctx]
      rw [hev, hctx] at ha
      rw [hF t t' ev synthetic.Context.LIVE rows n hok hlw hE hxN hxL]
      exact ha)

/-- A store invariant at every live engine survives the growth of the terms. -/
theorem StoreInvAt.terms_grow (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {t t' : term.Terms}
    {ev : env.Environment} {kn : nbe.Known} {s : nbe.Store} (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hE : EnvOK t ev synthetic.Context.LIVE rows)
    (hE' : EnvOK t' ev synthetic.Context.LIVE rows) (hxN : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends t.u.levels t'.u.levels) (h : StoreInvAt t ev kn s) : StoreInvAt t' ev kn s := by
  intro en ht hev hctx hkn
  obtain ⟨G, hG⟩ := h { en with t := t } rfl hev hctx hkn
  have hfun : nbe.View.name (engineView en) = nbe.View.name (engineView { en with t := t }) := funext fun n => by
    simp only [nbe.View.name, engineView, env.Environment.impl.names]
  exact ⟨G, hG.mono_world (terms_grow_world hF hok hlw hE hE' hxN hxL ht hev hctx) fun n op _ h => by
    simp only [engineWorld] at h ⊢
    rw [hfun] at h
    exact h⟩

end Layered.Check
