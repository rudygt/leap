import Layered.Session.BlockReserved
import Layered.Check.NestedDecls

/-!
# The members' flags across `generate_nested`

`GenerateNestedFlags` holds. Without nesting, `generate_nested` is `generate_inner` on the input the nested pass leaves,
which keeps the declarations, and `generate_inner` writes only rows with the members' flag. With nesting, the auxiliary
block runs under saved declarations, so the original block is declared over the pass's declarations: each member is
inserted with its own flag, and `Environment::insert` refuses a present name, so the restored recursors are inserted
only at names other than the members', and `install_rules` replaces only those.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

theorem update_keeps {R : U32 → Option env.Decl} {k : U32} {v : Option env.Decl} (hk : R k = none) :
    ∀ n x, R n = some x → Function.update R k v n = some x := by
  intro n x hx
  by_cases hn : n = k
  · subst hn; rw [hk] at hx; cases hx
  · rw [Function.update_of_ne hn]; exact hx

/-- `declare_inductives`' loop (`inductive.rs:3157-3183`) inserts each type it reaches with its own flag, keeping the
earlier rows; it reaches every type when the index levels are as many. -/
theorem declare_inductives_loop_rows (inds : Slice inductive.Ind) (recursive : Bool) (result : U32)
    (names : alloc.vec.Vec U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp inp' : parse.Input),
      inductive.declare_inductives_loop inds iter inp recursive result names = Result.ok (.Ok (), inp') →
      ∀ R, EnvRows inp.env R → (sliceRest iter.fst).length ≤ (sliceRest iter.snd).length →
      ∃ R', EnvRows inp'.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
        ∀ i ∈ sliceRest iter.fst, ∃ x, R' i.d.name = some x ∧ x.unsafe_ = i.d.unsafe_ := by
  partial_induct inductive.declare_inductives_loop
  intro loop ih iter inp inp' h R hR hlen
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    have hnil : sliceRest iter.fst = [] := by
      rcases hemp with he | he
      · exact he
      · rw [he] at hlen; exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact ⟨R, hR, fun _ _ hx => hx, fun i hi => by rw [hnil] at hi; cases hi⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    have hdd := decl_clone_eq hd
    subst hdd
    iterate 6 obtain ⟨_, _, h2⟩ := bind_eq_ok h2
    obtain ⟨⟨r, e⟩, hins, h3⟩ := bind_eq_ok h2
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h3)).1
    | Ok _ =>
      obtain ⟨hnone, hR1, -⟩ := env_insert_rows hR hins
      obtain ⟨R', hR', hkeep, hpres⟩ := ih _ _ _ h3 _ hR1 (by rw [hfst, hsnd] at hlen; simpa using hlen)
      refine ⟨R', hR', fun n x hx => hkeep n x (update_keeps hnone n x hx), fun i hi => ?_⟩
      rw [hfst] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨_, hkeep _ _ (Function.update_self _ _ _), rfl⟩
      · exact hpres i hi

theorem declare_inductives_rows {inp inp' : parse.Input} {inds : Slice inductive.Ind} {recursive : Bool}
    {result : U32} {index_levels : Slice U32} {R : U32 → Option env.Decl}
    (h : inductive.declare_inductives inp inds recursive result index_levels = Result.ok (.Ok (), inp'))
    (hR : EnvRows inp.env R) (hlen : inds.val.length ≤ index_levels.val.length) :
    ∃ R', EnvRows inp'.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
      ∀ i ∈ inds.val, ∃ x, R' i.d.name = some x ∧ x.unsafe_ = i.d.unsafe_ := by
  unfold inductive.declare_inductives at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  obtain ⟨names, -, h3⟩ := bind_eq_ok h2
  obtain ⟨iter1, hi1, h3⟩ := bind_eq_ok h3
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  obtain ⟨iter, hiter, h4⟩ := bind_eq_ok h3
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨R', hR', hkeep, hpres⟩ :=
    declare_inductives_loop_rows inds recursive result names _ inp inp' h4 R hR (by simpa [sliceRest] using hlen)
  exact ⟨R', hR', hkeep, fun i hi => hpres i (by simpa [sliceRest] using hi)⟩

/-- `declare_constructors`' loop (`inductive.rs:3184-3195`) inserts each constructor with its own flag, keeping the
earlier rows. -/
theorem declare_constructors_loop_rows (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = Result.ok res → res.1 = .Ok () →
      ∀ R, EnvRows inp.env R →
      ∃ R', EnvRows res.2.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
        ∀ c ∈ sliceRest iter, ∃ x, R' c.d.name = some x ∧ x.unsafe_ = c.d.unsafe_ := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h hok R hR
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hhd, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons y ys => rw [hr] at hhd; cases hhd
    exact ⟨R, hR, fun _ _ hx => hx, fun c hc => by rw [hnil] at hc; cases hc⟩
  | some c =>
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have hdd := decl_clone_eq hd
    subst hdd
    obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
    cases r with
    | Ok _ =>
      obtain ⟨hnone, hR1, -⟩ := env_insert_rows hR hins
      obtain ⟨R', hR', hkeep, hpres⟩ := ih _ _ _ h hok _ hR1
      refine ⟨R', hR', fun n x hx => hkeep n x (update_keeps hnone n x hx), fun c' hc' => ?_⟩
      cases hr : sliceRest iter with
      | nil => rw [hr] at hhd; cases hhd
      | cons y ys =>
        rw [hr] at hhd hc' hrest
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact ⟨_, hkeep _ _ (Function.update_self _ _ _), rfl⟩
        · exact hpres c' (by rw [hrest]; exact hc')
    | Err _ => cases Result.ok_injective h; cases hok

theorem declare_constructors_rows {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize}
    {R : U32 → Option env.Decl} (hR : EnvRows inp.env R)
    (h : inductive.declare_constructors inp ctors np = Result.ok (.Ok (), out)) :
    ∃ R', EnvRows out.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
      ∀ c ∈ ctors.val, ∃ x, R' c.d.name = some x ∧ x.unsafe_ = c.d.unsafe_ := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨R', hR', hkeep, hpres⟩ := declare_constructors_loop_rows np _ _ _ h rfl R hR
  exact ⟨R', hR', hkeep, fun c hc => hpres c (by simpa [sliceRest] using hc)⟩

/-- `declare`'s loop (`inductive.rs:3196-3201`) inserts each declaration at a name absent before, keeping the earlier
rows. -/
theorem declare_loop_rows :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () →
      ∀ R, EnvRows inp.env R →
      ∃ R', EnvRows res.2.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
        ∀ d ∈ sliceRest iter, R d.name = none := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok R hR
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hhd, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons y ys => rw [hr] at hhd; cases hhd
    exact ⟨R, hR, fun _ _ hx => hx, fun d hd => by rw [hnil] at hd; cases hd⟩
  | some d =>
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    rw [decl_clone_eq hd1] at h
    obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Ok _ =>
      obtain ⟨hnone, hR1, -⟩ := env_insert_rows hR hins
      obtain ⟨R', hR', hkeep, habs⟩ := ih _ _ _ h hok _ hR1
      refine ⟨R', hR', fun n x hx => hkeep n x (update_keeps hnone n x hx), fun d' hd' => ?_⟩
      cases hr : sliceRest iter with
      | nil => rw [hr] at hhd; cases hhd
      | cons y ys =>
        rw [hr] at hhd hd' hrest
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact hnone
        · have h1 := habs d' (by rw [hrest]; exact hd')
          by_cases hn : d'.name = d.name
          · rw [hn, Function.update_self] at h1; cases h1
          · rwa [Function.update_of_ne hn] at h1
    | Err _ => cases Result.ok_injective h; cases hok

theorem declare_rows {inp out : parse.Input} {decls : Slice env.Decl} {R : U32 → Option env.Decl}
    (hR : EnvRows inp.env R) (h : inductive.declare inp decls = Result.ok (.Ok (), out)) :
    ∃ R', EnvRows out.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧ ∀ d ∈ decls.val, R d.name = none := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨R', hR', hkeep, habs⟩ := declare_loop_rows _ _ _ h rfl R hR
  exact ⟨R', hR', hkeep, fun d hd => habs d (by simpa [sliceRest] using hd)⟩

/-- `install_rules`' loop (`inductive.rs:1905-1910`) replaces only its declarations' rows. -/
theorem install_rules_loop_rows :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
      inductive.install_rules_loop iter inp = Result.ok out → ∀ R, EnvRows inp.env R →
      ∃ R', EnvRows out.env R' ∧ ∀ n, (∀ d ∈ sliceRest iter, d.name ≠ n) → R' n = R n := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out h R hR
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hhd, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨R, hR, fun _ _ => rfl⟩
  | some d =>
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    rw [decl_clone_eq hd1] at h
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    obtain ⟨-, hR1, -⟩ := WritesU.replace (U := d.unsafe_) hR hrep rfl
    obtain ⟨R', hR', hout⟩ := ih _ _ _ h _ hR1
    refine ⟨R', hR', fun n hn => ?_⟩
    have hd : d ∈ sliceRest iter := List.mem_of_mem_head? hhd.symm
    rw [hout n (fun d' hd' => hn d' (by rw [hrest] at hd'; exact List.mem_of_mem_tail hd')),
      Function.update_of_ne (fun he => hn d hd he.symm)]

theorem install_rules_rows {inp out : parse.Input} {decls : Slice env.Decl} {R : U32 → Option env.Decl}
    (hR : EnvRows inp.env R) (h : inductive.install_rules inp decls = Result.ok out) :
    ∃ R', EnvRows out.env R' ∧ ∀ n, (∀ d ∈ decls.val, d.name ≠ n) → R' n = R n := by
  unfold inductive.install_rules at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨input1, hloop, h⟩ := bind_eq_ok h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨R', hR', hout⟩ := install_rules_loop_rows _ inp input1 hloop R hR
  exact ⟨R', hR', fun n hn => hout n (fun d hd => hn d (by simpa [sliceRest] using hd))⟩

theorem clearRules_name (d : env.Decl) : (clearRules d).name = d.name := by
  unfold clearRules; split <;> rfl

/-- `generate_nested` on acceptance (`inductive.rs:3069-3119`) leaves at each member's name only a row with the
members' flag. -/
theorem generate_nested_flags : GenerateNestedFlags := by
  intro inds ctors i4 o recn U v rows hU hUc hR habs hrecn h
  obtain ⟨decls, recursive, reflexive, nested, res, ils⟩ := v
  obtain ⟨nst, nst1, inp1, inp2, hnew, hrc, hflat⟩ := generate_nested_flat h
  have hk2 : DeclsKept i4.env inp2.env := (nested_new_decls hnew).trans (nested_replace_ctors_decls hrc)
  have hR2 : EnvRows inp2.env rows := hR.kept hk2
  intro n hn d hd
  by_cases hm : nst1.mapping.val = []
  · -- without nesting: `generate_inner` writes only rows with flag `U` over the pass's declarations
    obtain ⟨-, hgi⟩ := hflat hm
    obtain ⟨hw, -⟩ := generate_inner_flags (U := U) (R := rows)
      (fun i hi => hU i (by simpa [alloc.vec.Vec.deref] using hi))
      (fun c hc => hUc c (by simpa [alloc.vec.Vec.deref] using hc)) hR2 hgi
    rcases hw n d hd with hold | hflag
    · rw [hk2.1, habs n hn] at hold
      cases Result.ok_injective hold
    · exact hflag
  · -- with nesting: the original block is declared over the pass's declarations
    obtain ⟨nst2, auxrecnames, recmap, input3, inp0, inpA, inpB, inpC, input4, input5, input6, input7, input8,
      input9, input10, input11, generated, ilsA, s1, v', i0, depCtx, known, inputD, -, -, -, hrn, -, -, -, -, -, -, -,
      -, -, -, -, hlen, -, hd4, hc4, -, -, -, -, -, -, -, -, hdi, hoc, hocc, hdc, hctx, -, -, hwr, hdcl, hcar, hcr,
      hir⟩ := generate_nested_split h hnew hrc hm
    have hR3 : EnvRows input3.env rows := hR2.kept (nested_recursor_names_decls hrn)
    have hR4 : EnvRows input4.env rows := hR3.kept ⟨hd4, .inr hc4⟩
    obtain ⟨R5, hR5, hk5, hp5⟩ := declare_inductives_rows (R := rows) hdi hR4
      (by rw [vec_deref_val, vec_deref_val, hlen, vec_deref_val])
    have he7 : input7.env = input5.env := (check_occurrences_env hocc).trans (check_original_ctors_env hoc)
    obtain ⟨R8, hR8, hk8, hp8⟩ := declare_constructors_rows (R := R5) (by rw [he7]; exact hR5) hdc
    have heD : inputD.env = input8.env := input_context_env hctx
    obtain ⟨R9, hR9, hk9, habs9⟩ := declare_rows (R := R8) (by rw [heD]; exact hR8) hdcl
    have he11 : input11.env = input9.env := by
      rw [(check_computation_rules_frame hcr).fields, check_all_restored_env hcar]
    obtain ⟨R12, hR12, hout⟩ := install_rules_rows (R := R9) (by rw [he11]; exact hR9) hir
    -- the member's row at the pass's end
    obtain ⟨x, hx8, hxU⟩ : ∃ x, R8 n = some x ∧ x.unsafe_ = U := by
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
        obtain ⟨x, hx5, hxu⟩ := hp5 i (by simpa [alloc.vec.Vec.deref] using hi)
        exact ⟨x, hk8 _ _ hx5, hxu.trans (hU i hi)⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
        obtain ⟨x, hx8, hxu⟩ := hp8 c (by simpa [alloc.vec.Vec.deref] using hc)
        exact ⟨x, hx8, hxu.trans (hUc c hc)⟩
    -- the restored recursors were inserted at names absent then, so not at the member's
    have hfree : ∀ d' ∈ (alloc.vec.Vec.deref decls).val, d'.name ≠ n := by
      intro d' hd' he
      have h1 := habs9 (clearRules d') (by
        rw [vec_deref_val, without_rules_val hwr]
        exact List.mem_map_of_mem hd')
      rw [clearRules_name, he, hx8] at h1
      cases h1
    have hrow : R12 n = some x := by rw [hout n hfree]; exact hk9 _ _ hx8
    have := (hR12.map n).symm.trans hd
    rw [hrow] at this
    cases Result.ok_injective this
    exact hxU

#print axioms generate_nested_flags

end Layered.Session
