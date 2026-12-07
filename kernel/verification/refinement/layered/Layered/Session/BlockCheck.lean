import Layered.Session.BlockValidate
import Layered.Session.BlockSteps

/-!
# `check_block` on a block of generated recursors

`inductive::check_block` (`inductive.rs:559-602`) records the package's verdicts, which captures the context, reads
the block (closedness, literals, reserved names, metadata, constructor parameters, nested names), interns the
recursor names, generates the block, writes the formers' metadata rows and validates the block's names. Given the
frames of verdict recording and of `generate_nested`, it keeps the frame on every outcome: the rows it writes over
are the formers', whose names `reserve_names` found untaken before any row was written.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- A step writing none of the frame's fields keeps any cache property the context fields decide. -/
theorem Kept.step {C : parse.Input → Prop} {U : U32 → Prop} (hC : CacheCongr C) {a b : parse.Input} (h : Kept a b) :
    StepFrame C C U b a := fun rows k hc =>
  let p := Kept.typed h rows k hc
  have hb := h.1
  ⟨p.core, p.outer, p.base, p.progress, hC hb.env hb.context hb.views hb.contextReset hb.contextSource hb.generations,
    p.terms, p.names, fun m d hd _ => p.keeps m d hd id, p.journaled, p.depUndo⟩

/-- Interning the recursor names keeps the cache tracked. -/
theorem CacheTracked.recnames {inp out : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (T : CacheTracked inp) (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, out)) :
    CacheTracked out := by
  obtain ⟨cap, T⟩ := T
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨-, hout, hk, -, -, -⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, out) h1
  obtain ⟨hflat, hsyn⟩ := reserved_recursor_names_loop_fixed _ inp _ (recnames, out) h1 T.tables
  have hsp := reserved_recursor_names_loop_spellings _ inp _ (recnames, out) h1 T.tables
  obtain ⟨hnt', -, -, -⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, out) h1 T.tables
  dsimp only at hout hk hflat hsyn hsp hnt'
  obtain ⟨rows0, rows, N, hr0, hrw, S⟩ := T.track
  refine ⟨cap, T.cache, T.reset, T.source, T.route, T.unpacked,
    ⟨rows0, rows, N, hr0, hrw.of_declsKept hk, S.keep hsyn hsp⟩, hnt', by rw [hflat]; exact T.flat,
    ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hout]
  exacts [T.context, T.views, T.resetEq, T.sourceEq, T.generations]

/-- Interning the recursor names of live type names is a step that writes no row. -/
theorem reserved_recursor_names_step {U : U32 → Prop} {inp inp' : parse.Input} {names : Slice U32}
    {recnames : alloc.vec.Vec U32} (hlive : ∀ n ∈ names.val, n.val < arenaLen inp.env.name_keys)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) : TrackedFrame U inp' inp :=
  fun rows k hc =>
    let p := reserved_recursor_names_typed hlive h rows k hc
    ⟨p.core, p.outer, p.base, p.progress, fun T => CacheTracked.recnames T h, p.terms, p.names,
      fun m d hd _ => p.keeps m d hd id, p.journaled, p.depUndo⟩

theorem reserved_recursor_names_shape {inp out : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, out)) : out = { inp with env := out.env } := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact (reserved_recursor_names_loop_ok _ inp _ (recnames, out) h1).2.1

theorem install_metadata_loop_shape (recursive reflexive : Bool) (nested : Usize) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok res →
      res = { inp with env := res.env } := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; rfl
  | some p =>
    simp only at h1
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨_, -, h3⟩ := bind_eq_ok h2
    obtain ⟨_, -, h4⟩ := bind_eq_ok h3
    obtain ⟨_, -, h4⟩ := bind_eq_ok h4
    obtain ⟨_, -, h4⟩ := bind_eq_ok h4
    obtain ⟨_, -, h5⟩ := bind_eq_ok h4
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h5
    have e1 : inp1 = { inp with env := inp1.env } := by
      unfold inductive.replace at hrep
      simp only [lift, alloc.sync.Arc.new, bind_ok] at hrep
      obtain ⟨e, -, hrep⟩ := bind_eq_ok hrep
      cases Result.ok_injective hrep; rfl
    rw [ih _ _ _ h6, e1]

theorem install_inductive_metadata_shape {inp out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels =
      Result.ok out) : out = { inp with env := out.env } := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, -, h1⟩ := bind_eq_ok h
  obtain ⟨iter, -, h2⟩ := bind_eq_ok h1
  exact install_metadata_loop_shape recursive reflexive nested result _ inp out h2

/-- A name the environment has not taken has no row. -/
theorem taken_false_lookup {ev : env.Environment} {n : U32} (h : env.Environment.taken ev n = Result.ok false) :
    lookupDeclInMap ev.decls n = Result.ok none := by
  unfold env.Environment.taken at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold storage.Map.contains_key at hb
  obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
  unfold lookupDeclInMap
  rw [ho]
  cases o with
  | none => rfl
  | some _ =>
    cases Result.ok_injective hb
    simp at h

/-- The rows `check_block` writes over: the formers'. -/
def formerNames (inds : alloc.vec.Vec inductive.Ind) (m : U32) : Prop := ∃ i ∈ inds.val, i.d.name = m

/-- `check_block` on a block of generated recursors keeps the frame, given the frames of verdict recording and of
`generate_nested`, the latter returning the formers' rows when it accepts. -/
theorem check_block_typed (hArc : ArcGetMutLaw) {s out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hRec : ∀ o, parse.Input.record_package_verdicts s = Result.ok o →
      StepFrame CachedContextOK CacheTracked (fun _ => False) o s)
    (hGen : ∀ (i4 o : parse.Input) recn r, inductive.generate_nested i4 (alloc.vec.Vec.deref inds)
        (alloc.vec.Vec.deref ctors) recn .Generated = Result.ok (r, o) →
      TrackedFrame (fun _ => False) o i4 ∧
        (∀ v, r = .Ok v → ∀ i ∈ inds.val, ∃ x, lookupDeclInMap o.env.decls i.d.name = Result.ok (some x)))
    (hpart : ∀ i ∈ inds.val, i.d.«partial» = false)
    (hlive : ∀ n ∈ header.names.val, n.val < arenaLen s.env.name_keys)
    (hrecd : s.recording_deps = false)
    (h : inductive.check_block s inds ctors header .Generated = Result.ok (r, out)) :
    TypedFrame out s := by
  have done : ∀ {o : parse.Input}, StepFrame CachedContextOK CacheTracked (fun _ => False) o s → TypedFrame o s :=
    fun F => F.weaken fun _ T => T.cached
  unfold inductive.check_block at h
  obtain ⟨input1, hr1, h⟩ := bind_eq_ok h
  have F1 := hRec input1 hr1
  have he1 : input1.env = s.env := by
    obtain ⟨ctx, u, _, _, _, _, _, hctx, -, -, -, -, hout⟩ := record_package_verdicts_fields hr1
    rw [hout]; obtain ⟨-, he, -⟩ := input_context_frame hctx; exact he
  obtain ⟨rc, -, h⟩ := bind_eq_ok h
  cases rc with
  | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F1
  | Ok _ =>
  obtain ⟨⟨r1, input2⟩, hlit, h⟩ := bind_eq_ok h
  have K2 := check_block_literals_kept hlit
  have F2 := F1.trans (K2.step cacheTracked_congr)
  have he2 : input2.env = s.env := K2.1.env.trans he1
  cases r1 with
  | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F2
  | Ok _ =>
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨s7, -, hs4⟩ := bind_eq_ok hs4
  obtain ⟨r2, hres, hs4⟩ := bind_eq_ok hs4
  cases r2 with
  | Err _ =>
    cases Result.ok_injective hs4
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F2
  | Ok used =>
  cases Result.ok_injective hs4
  obtain ⟨hnd, hfresh, -⟩ := reserve_names_sound hres
  obtain ⟨i0, -, h⟩ := bind_eq_ok h
  obtain ⟨r3, -, h⟩ := bind_eq_ok h
  cases r3 with
  | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F2
  | Ok _ =>
  obtain ⟨r4, -, h⟩ := bind_eq_ok h
  cases r4 with
  | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F2
  | Ok _ =>
  obtain ⟨r5, -, h⟩ := bind_eq_ok h
  cases r5 with
  | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F2
  | Ok _ =>
  obtain ⟨⟨recnames, input4⟩, hrn, h⟩ := bind_eq_ok h
  have F4 := F2.trans (reserved_recursor_names_step (U := fun _ => False)
    (fun n hn => by rw [he2]; exact hlive n (by simpa [alloc.vec.Vec.deref] using hn)) hrn)
  obtain ⟨r6, -, h⟩ := bind_eq_ok h
  cases r6 with
  | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F4
  | Ok _ =>
  obtain ⟨⟨r7, input5⟩, hgen, h⟩ := bind_eq_ok h
  obtain ⟨G5, hrows5⟩ := hGen _ _ _ _ hgen
  have F5 := F4.trans G5
  cases r7 with
  | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact done F5
  | Ok v =>
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨used1, -, h⟩ := bind_eq_ok h
  obtain ⟨input6, hmeta, h⟩ := bind_eq_ok h
  obtain ⟨⟨r9, input8⟩, hval, h⟩ := bind_eq_ok h
  obtain ⟨r10, -, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  -- The recording flag along the steps.
  have hrec6 : input6.recording_deps = false := by
    obtain ⟨_, _, _, _, _, _, _, hctx, -, -, -, -, hout⟩ := record_package_verdicts_fields hr1
    obtain ⟨shape, -⟩ := input_context_progress hctx
    have r1 : input1.recording_deps = s.recording_deps := by rw [hout, shape]
    have r2 : input2.recording_deps = input1.recording_deps := (check_block_literals_input hlit).2.2.2.1.2.1
    have r4 : input4.recording_deps = input2.recording_deps := by rw [reserved_recursor_names_shape hrn]
    have r5 : input5.recording_deps = input4.recording_deps := (generate_nested_outer_eq hgen).2.2.1
    have r6 : input6.recording_deps = input5.recording_deps := by
      rw [install_inductive_metadata_shape hmeta]
    rw [r6, r5, r4, r2, r1]; exact hrecd
  have F6 := (StepFrame.mono (fun _ h => h.elim) F5).trans (install_metadata_step (U := formerNames inds) hmeta
    (fun i hi => by
      have hi' : i ∈ inds.val := by simpa [alloc.vec.Vec.deref] using hi
      exact ⟨hrows5 v rfl i hi', hpart i hi', i, hi', rfl⟩))
  have F7 := F6.trans (validate_all_step hArc hrec6 hval)
  refine done (StepFrame.close F7 fun m ⟨i, hi, hm⟩ => ?_)
  subst hm
  rw [← he2]
  exact taken_false_lookup (hfresh _ (by simp [blockNames, alloc.vec.Vec.deref]; exact .inl ⟨i, hi, rfl⟩))

end Layered.Session
