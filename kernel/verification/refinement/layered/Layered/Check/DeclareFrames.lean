import Layered.Check.SpellingSearch
import Layered.Check.FlushFrames
import Layered.Check.IntoDecl
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.MaskStores

/-!
# Declaration submission

Installation of a declaration's rows, the quotient and inductive package frames, and `declare_ok_dispatch`: what `declaration::Input::declare` keeps of the input and what its successful branches install.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

theorem InputOuterEq.vtf {a b : parse.Input} (o : InputOuterEq a b) :
    a.views = b.views ∧ a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed :=
  ⟨o.2.2.2.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1⟩

/-- The outer fields and the cached context and generations agree. -/
def InputOuterCtxEq (a b : parse.Input) : Prop :=
  InputOuterEq a b ∧ a.context = b.context ∧ a.generations = b.generations ∧ a.context_reset = b.context_reset

theorem InputOuterCtxEq.refl (a : parse.Input) : InputOuterCtxEq a a := ⟨InputOuterEq.refl a, rfl, rfl, rfl⟩

theorem InputOuterCtxEq.trans {a b c : parse.Input} (h1 : InputOuterCtxEq a b) (h2 : InputOuterCtxEq b c) :
    InputOuterCtxEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem InputInstallCoreEq.vtf {a b : parse.Input} (h : InputInstallCoreEq a b) :
    a.views = b.views ∧ a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed :=
  h.2.2.2.2.2.2.2.vtf

/-! ### 4. Declaration Submission (`parse.Input.install`, `finish_package`, `declare_ok_dispatch`, Quotients & Inductives) -/

private theorem env_name_loop_tables (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (out : U32 × env.Environment),
      NameTablesOK ev →
      env.Environment.name_loop s ev bytes n start i = Result.ok out →
      NameTablesOK out.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i out hnt h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact hnt)
    | exact ih _ _ _ _ _ hnt h
    | exact ih _ _ _ _ _ (str_name_tables hnt ‹_›).1 h

private theorem env_name_tables {ev ev' : env.Environment} {s : Str} {n : U32}
    (hnt : NameTablesOK ev) (h : env.Environment.name ev s = Result.ok (n, ev')) :
    NameTablesOK ev' := by
  unfold env.Environment.name at h
  unwind h
  · exact env_name_loop_tables s _ ev 0#u32 0#usize 0#usize (n, ev') hnt h
  · cases Result.ok_injective h; exact hnt

private theorem env_decls_mut_tables {ev : env.Environment}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = Result.ok (m, back))
    (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    (back m').names = ev.names ∧ (back m').name_map = ev.name_map ∧
    (back m').name_keys = ev.name_keys ∧ (back m').name_intern = ev.name_intern := by
  unfold env.Environment.decls_mut at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem env_insert_arc_tables {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.insert_arc ev d = Result.ok (.Ok (), ev')) :
    ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧
    ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern := by
  unfold env.Environment.insert_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · obtain ⟨b1, _, h⟩ := bind_eq_ok h
      have hput : ∀ {ev0 : env.Environment},
          env.Environment.put ev0 d = Result.ok ev' →
          ev0.names = ev.names → ev0.name_map = ev.name_map →
          ev0.name_keys = ev.name_keys → ev0.name_intern = ev.name_intern →
          ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧
          ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern := by
        intro ev0 hpu hn hm hk hi
        unfold env.Environment.put at hpu
        cases hw : ev0.written with
        | none =>
          rw [hw] at hpu; dsimp only at hpu
          obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
          simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
          obtain ⟨m2, _, hpu⟩ := bind_eq_ok hpu
          cases Result.ok_injective hpu
          obtain ⟨h1, h2, h3, h4⟩ := env_decls_mut_tables hdm m2
          exact ⟨h1.trans hn, h2.trans hm, h3.trans hk, h4.trans hi⟩
        | some w =>
          rw [hw] at hpu; dsimp only at hpu
          simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
          obtain ⟨w1, _, hpu⟩ := bind_eq_ok hpu
          obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
          obtain ⟨m2, _, hpu⟩ := bind_eq_ok hpu
          cases Result.ok_injective hpu
          obtain ⟨h1, h2, h3, h4⟩ := env_decls_mut_tables hdm m2
          exact ⟨h1.trans hn, h2.trans hm, h3.trans hk, h4.trans hi⟩
      split at h
      · obtain ⟨ev1, hpu, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hput hpu rfl rfl rfl rfl
      · obtain ⟨ev1, hpu, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hput hpu rfl rfl rfl rfl

private theorem views_spelling_some_nameGet {self : parse.Input} {text : Str} {n : U32}
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self.views.«local» = Result.ok 0#usize)
    (h : parse.views.Input.spelling self text = Result.ok (some n)) :
    nameGet self.env text = Result.ok (some n) := by
  unfold parse.views.Input.spelling at h
  simp only [env.Environment.impl.name_map, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some val =>
    obtain ⟨vis, hvis, h⟩ := bind_eq_ok h
    have hvisEq : vis = val := by
      unfold parse.views.Input.visible_constant at hvis
      rw [hNoLoc, bind_ok] at hvis
      simp only [↓reduceIte] at hvis
      exact (Result.ok_injective hvis).symm
    subst hvisEq
    simp only [↓reduceIte, env.Environment.impl.decls, bind_ok] at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    have hvalEq : vis = n := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at h
        cases Result.ok_injective h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨b1, _, h⟩ := bind_eq_ok h
        unfold core.bool.Bool.then_some at h
        cases b1 with
        | false => simp at h
        | true =>
          simp only [↓reduceIte] at h
          exact Option.some.inj (Result.ok_injective h)
    subst hvalEq
    unfold nameGet; exact ho

private theorem views_context_loop_ok (self : parse.Input)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self.views.«local» = Result.ok 0#usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names names' : Array (Option U32) spellingSlotCount),
      (∀ (i : Nat) (n : U32), names.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n)) →
      (∀ (k : Nat) (t : Str), (sliceRest iter.iter)[k]? = some t →
        synthetic.SPELLINGS.val[iter.count.val + k]? = some t) →
      parse.views.Input.context_loop iter self names = Result.ok names' →
      ∀ (i : Nat) (n : U32), names'.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n) := by
  partial_induct parse.views.Input.context_loop
  intro loop ih iter names names' hinv halign h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, s1⟩, hsnext, hnext⟩ := bind_eq_ok hnext
  obtain ⟨ho0, hrest⟩ := slice_next_rest hsnext
  cases o0 with
  | none =>
    cases Prod.mk.inj (Result.ok_injective hnext) |>.1
    cases Result.ok_injective h
    exact hinv
  | some text =>
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    have hc1Val : c1.val = iter.count.val + 1 := by
      have hadd := UScalar.add_equiv iter.count 1#usize
      rw [hc1] at hadd
      simp only [Result.match.ok] at hadd
      have h1 : (1#usize).val = 1 := rfl
      omega
    have htextAt : synthetic.SPELLINGS.val[iter.count.val]? = some text := by
      have h0 := halign 0 text (by
        cases hr : sliceRest iter.iter with
        | nil => rw [hr] at ho0; simp at ho0
        | cons x xs => rw [hr] at ho0; simp at ho0; rw [ho0]; rfl)
      simpa using h0
    have hinv1 : ∀ (i : Nat) (n : U32), a1.val[i]? = some (some n) →
        ∃ t, synthetic.SPELLINGS.val[i]? = some t ∧ nameGet self.env t = Result.ok (some n) := by
      have ha1Val : a1.val = names.val.set iter.count.val o1 := by
        unfold Array.update at ha1
        split at ha1
        · simp at ha1
        · cases Result.ok_injective ha1; simp
      intro i n hi
      rw [ha1Val] at hi
      by_cases heq : iter.count.val = i
      · subst heq
        have hlt : iter.count.val < names.val.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by rw [List.length_set]; omega)] at hi; cases hi
        rw [List.getElem?_set_self hlt] at hi
        cases Option.some.inj hi
        exact ⟨text, htextAt, views_spelling_some_nameGet hNoLoc ho1⟩
      · rw [List.getElem?_set_ne heq] at hi
        exact hinv i n hi
    have halign1 : ∀ (k : Nat) (t : Str), (sliceRest s1)[k]? = some t →
        synthetic.SPELLINGS.val[c1.val + k]? = some t := by
      intro k t hkt
      have hcons : sliceRest iter.iter = text :: sliceRest s1 := by
        cases hr : sliceRest iter.iter with
        | nil => rw [hr] at ho0; simp at ho0
        | cons x xs => rw [hr] at ho0 hrest; simp at ho0; rw [ho0, hrest]; rfl
      have h0 := halign (k + 1) t (by rw [hcons]; exact hkt)
      rw [hc1Val, show iter.count.val + 1 + k = iter.count.val + (k + 1) by omega]
      exact h0
    exact ih _ a1 names' hinv1 halign1 h

/-- Framing and invariant preservation of `parse.views.Input.context`: leaves `t`, `env`, `checks`,
`jobs`, `pending`, `pending_batch`, `stores`, `views`, `transaction`, `transaction_failed`
unchanged, returns `ctx = self'.context` with `ctx.live = false`, `KnownOK`, `nbe.Known.new`,
and `EnvOK self.t self.env ctx rows`. -/
theorem views_context_ok {self self' : parse.Input} {ctx : alloc.sync.Arc synthetic.Context}
    {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK self.env)
    (hE : EnvOK self.t self.env self.context rows)
    (hlive : self.context.live = false)
    (hknOK : KnownOK self.env self.context self.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self.views.«local» = Result.ok 0#usize)
    (h : parse.views.Input.context self = Result.ok (ctx, self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.checks = self.checks ∧
    self'.jobs = self.jobs ∧ self'.pending = self.pending ∧ self'.pending_batch = self.pending_batch ∧
    self'.stores = self.stores ∧ self'.views = self.views ∧ self'.transaction = self.transaction ∧
    self'.transaction_failed = self.transaction_failed ∧
    ctx = self'.context ∧
    self'.context.live = false ∧
    ((self'.context = self.context ∧ self'.generations = self.generations) ∨
     (self.generations.val < self'.generations.val ∧ self'.context.generation = self'.generations ∧
      (∀ text n, synthetic.resolve self'.env self'.context text = Result.ok (some n) →
        nameGet self'.env text = Result.ok (some n)) ∧
      synthetic.resolve self'.env self'.context nbe.EAGER_REDUCE_NAME = Result.ok self'.context.known.eager_reduce ∧
      synthetic.resolve self'.env self'.context (toStr "And") = Result.ok self'.context.known.and)) ∧
    KnownOK self'.env self'.context self'.context.known ∧
    nbe.Known.new self'.env self'.context = Result.ok self'.context.known ∧
    EnvOK self'.t self'.env self'.context rows := by
  have hKnownNew : ∀ (ev : env.Environment) (c : synthetic.Context),
      c.live = false → nbe.Known.new ev c = Result.ok c.known := by
    intro ev c hcl
    unfold nbe.Known.new synthetic.known
    simp only [hcl, Bool.false_eq_true, ↓reduceIte]
  unfold parse.views.Input.context at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases Result.ok_injective h
    have hp : (ctx, self') = (self.context, self) := by
      split at hs
      · cases Result.ok_injective hs
      · split at hs
        · cases Result.ok_injective hs
        · simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
          exact (Sum.inr.inj (Result.ok_injective hs)).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlive, Or.inl ⟨rfl, rfl⟩, hknOK,
      hKnownNew self'.env self'.context hlive, hE⟩
  | inl _ =>
    simp only [lift, bind_ok] at h
    obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨names1, hloop, h⟩ := bind_eq_ok h
    have hNames1 : ∀ (i : Nat) (n : U32), names1.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n) := by
      refine views_context_loop_ok self hNoLoc iter (Array.repeat spellingSlotCount none) names1 ?_ ?_ hloop
      · intro i n hi
        rw [Array.repeat_val, List.getElem?_replicate] at hi
        split at hi <;> cases hi
      · intro k t hkt
        unfold core.slice.Slice.iter at hit0
        cases Result.ok_injective hit0
        unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
        cases Result.ok_injective hiter
        simpa [sliceRest, Array.to_slice] using hkt
    have hCtxNewEnv : ∀ (gen : U64) (c : synthetic.Context),
        synthetic.Context.new gen names1 = Result.ok c →
        c.live = false ∧ c.generation = gen ∧ KnownOK self.env c c.known ∧ EnvOK self.t self.env c rows ∧
        (∀ text n, synthetic.resolve self.env c text = Result.ok (some n) → nameGet self.env text = Result.ok (some n)) ∧
        synthetic.resolve self.env c nbe.EAGER_REDUCE_NAME = Result.ok c.known.eager_reduce ∧
        synthetic.resolve self.env c (toStr "And") = Result.ok c.known.and := by
      intro gen c hc
      obtain ⟨hcl, hcgen, hcn, hck, hEag, hAnd⟩ := knownOK_of_context_new (ev := self.env) hc
      have hResGet : ∀ text n, synthetic.resolve self.env c text = Result.ok (some n) →
          nameGet self.env text = Result.ok (some n) := by
        intro text n hres
        unfold synthetic.resolve at hres
        obtain ⟨o, ho, hres⟩ := bind_eq_ok hres
        rw [hcl] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        cases o with
        | none => unfold core.option.Option.and_then at hres; cases Result.ok_injective hres
        | some idx =>
          unfold core.option.Option.and_then
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at hres
          dsimp only at hres
          rw [hcn] at hres
          have hget : names1.val[idx.val]? = some (some n) := by
            unfold Array.index_usize at hres
            split at hres
            · simp at hres
            · rename_i v hv; cases Result.ok_injective hres; exact hv
          obtain ⟨text', ht', hng⟩ := hNames1 idx.val n hget
          have hpos := synthetic_position_some_framing ho
          rw [hpos] at ht'
          cases Option.some.inj ht'
          exact hng
      exact ⟨hcl, hcgen, hck, envOK_change_ctx hE (fun text n _ hres => hnt.2.2.2.2.2.1 text n (hResGet text n hres)),
        hResGet, hEag, hAnd⟩
    split at h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hcl, hcgen, hck, hEc, hResCell, hEag, hAnd⟩ := hCtxNewEnv i1 c hc
      have hlt : self.generations.val < i1.val := by
        have hv := uscalar_checked_add_expect_val hi1
        simpa only [show (1#u64).val = 1 from rfl, hv] using Nat.lt_succ_self self.generations.val
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl,
        Or.inr ⟨hlt, hcgen, hResCell, hEag, hAnd⟩, hck, hKnownNew _ _ hcl, hEc⟩
    · simp only [alloc.sync.Arc.deref] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      split at h
      · simp only [alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlive,
          Or.inl ⟨rfl, rfl⟩, hknOK, hKnownNew _ _ hlive, hE⟩
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
        simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hcl, hcgen, hck, hEc, hResCell, hEag, hAnd⟩ := hCtxNewEnv i1 c1 hc1
        have hlt : self.generations.val < i1.val := by
          have hv := uscalar_checked_add_expect_val hi1
          simpa only [show (1#u64).val = 1 from rfl, hv] using Nat.lt_succ_self self.generations.val
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl,
          Or.inr ⟨hlt, hcgen, hResCell, hEag, hAnd⟩, hck, hKnownNew _ _ hcl, hEc⟩

private theorem views_context_views_frame {s s' : parse.Input} {c : alloc.sync.Arc synthetic.Context}
    (hc : parse.views.Input.context s = Result.ok (c, s')) :
    s'.views = s.views ∧ s'.transaction = s.transaction ∧ s'.transaction_failed = s.transaction_failed := by
  unfold parse.views.Input.context at hc
  unwind hc
  all_goals (cases Result.ok_injective hc; exact ⟨rfl, rfl, rfl⟩)

/-- Framing of `parse.Input.install`: for every declaration (safe or unsafe/partial, deferred or
auto-submitted), `parse.Input.install` preserves `views`, `transaction`, and `transaction_failed`. -/
theorem input_install_views_frame
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed := by
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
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
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          obtain ⟨sVal, hsVal, h⟩ := bind_eq_ok h
          cases sVal with
          | inr p =>
            have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
            have hErr : ∃ e, p.1 = .Err e := by
              cases value with
              | none => cases Result.ok_injective hsVal
              | some v =>
                obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Ok _ => cases Result.ok_injective hsVal
                | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
            obtain ⟨_, he⟩ := hErr; rw [he] at hp1; cases hp1
          | inl value1 =>
            obtain ⟨unint, _, h⟩ := bind_eq_ok h
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            cases s1 with
            | inr p =>
              exfalso
              have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
              cases unint <;> (
                simp only [↓reduceIte, Bool.false_eq_true] at hs1
                unwind hs1
                all_goals first
                  | (simp at hs1; done)
                  | (cases Result.ok_injective hs1; done)
                  | (have h0 := Sum.inr.inj (Result.ok_injective hs1); rw [← h0] at hp1; cases hp1))
            | inl tup =>
              rcases tup with ⟨self1, k1, value2⟩
              have hCore1 : InputInstallCoreEq self1 inp := by
                cases unint <;> (
                  simp only [↓reduceIte, Bool.false_eq_true] at hs1
                  unwind hs1 using [check_uninterpreted_expr_install_core, check_dependencies_for_install_core,
                    check_dependencies_install_core, check_universe_scope_install_core]
                  all_goals first
                    | (simp at hs1; done)
                    | (cases Result.ok_injective hs1; done)
                    | (have h0 := Sum.inl.inj (Result.ok_injective hs1)
                       obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h0
                       clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true]))
              obtain ⟨b2, _, h⟩ := bind_eq_ok h
              obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
              cases s2 with
              | inr p =>
                exfalso
                have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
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
                cases unint with
                | true =>
                  simp only [↓reduceIte, lift, bind_ok] at h
                  obtain ⟨⟨ctx3, self3⟩, hctx3, h⟩ := bind_eq_ok h
                  have hF3 := (input_context_frame hctx3).2.2.2.2.1.vtf
                  obtain ⟨⟨r2, e4⟩, _, h⟩ := bind_eq_ok h
                  cases r2 with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    obtain ⟨⟨r3, _⟩, _, h⟩ := bind_eq_ok h
                    cases r3 with
                    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                    | Ok _ =>
                      simp only [Aeneas.Std.uncurry_apply_pair] at h
                      have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                      rw [← hinp']
                      exact ⟨hF3.1.trans hCore20.vtf.1, hF3.2.1.trans hCore20.vtf.2.1, hF3.2.2.trans hCore20.vtf.2.2⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
                  obtain ⟨_, -, h⟩ := bind_eq_ok h
                  obtain ⟨dg, _, h⟩ := bind_eq_ok h
                  simp only [alloc.sync.Arc.new] at h
                  obtain ⟨⟨ctx3, self3⟩, hctx3, h⟩ := bind_eq_ok h
                  have hF3 := views_context_views_frame hctx3
                  simp only [alloc.sync.Arc.clone] at h
                  obtain ⟨⟨r2, e4⟩, _, h⟩ := bind_eq_ok h
                  cases r2 with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases hds : self3.defer_submit with
                    | true =>
                      rw [hds] at h; simp only [↓reduceIte] at h
                      have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                      rw [← hinp']
                      exact ⟨hF3.1.trans hCore20.vtf.1,
                        hF3.2.1.trans hCore20.vtf.2.1,
                        hF3.2.2.trans hCore20.vtf.2.2⟩
                    | false =>
                      rw [hds] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                      split at h
                      · obtain ⟨sb, _, h⟩ := bind_eq_ok h
                        obtain ⟨⟨r3, self4⟩, hsub, h⟩ := bind_eq_ok h
                        cases r3 with
                        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                        | Ok _ =>
                          have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                          rw [← hinp']
                          obtain ⟨_, _, hv4, ht4, htf4, _⟩ := submit_ok hMapErr1 hsub
                          exact ⟨hv4.trans (hF3.1.trans hCore20.vtf.1),
                            ht4.trans (hF3.2.1.trans hCore20.vtf.2.1),
                            htf4.trans (hF3.2.2.trans hCore20.vtf.2.2)⟩
                      · have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                        rw [← hinp']
                        exact ⟨hF3.1.trans hCore20.vtf.1,
                          hF3.2.1.trans hCore20.vtf.2.1,
                          hF3.2.2.trans hCore20.vtf.2.2⟩

/-- The successful safe installer opens its package, inserts the exact row
and adds its job before deciding whether to submit a batch. -/
theorem input_install_safe_calls
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    TermClosed inp.t d.ty ∧ (∀ v, value = some v → TermClosed inp.t v) ∧
    ∃ (self2 : parse.Input) (dg : parse.DepGraph) (ctx3 : synthetic.Context) (self3 : parse.Input)
      (idOpt : Option (alloc.sync.Arc env.Identity)) (e4 : env.Environment) (lim : limits.Limits)
      (vJobs : alloc.vec.Vec parse.Job),
      let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
      let inpMid : parse.Input := { self3 with env := e4, jobs := vJobs }
      InputInstallCoreEq self2 inp ∧
      parse.views.Input.context { self2 with dep_graph := dg } = Result.ok (ctx3, self3) ∧
      env.Environment.insert_arc self3.env d1 = Result.ok (.Ok (), e4) ∧
      alloc.vec.Vec.push self3.jobs ⟨d1, value, thm, lim, ctx3⟩ = Result.ok vJobs ∧
      (inp' = { inpMid with count := inp'.count } ∨
        (inpMid.defer_submit = false ∧ parse.BATCH.val ≤ inpMid.jobs.val.length ∧
          ∃ (sb : Usize) (self4 : parse.Input), parse.Input.submit inpMid sb = Result.ok (.Ok (), self4) ∧
            inp' = { self4 with count := inp'.count })) := by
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
          have hTyClosed : TermClosed inp.t d.ty := check_closed_ok hok hr1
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
                  let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
                  let inpMid : parse.Input := { self3 with env := e4, jobs := vJobs }
                  refine ⟨hTyClosed, hValClosed, self2, dg, ctx3, self3, idOpt, e4, lim, vJobs,
                    hCore20, hctx3, hins, hvJobs, ?_⟩
                  cases hds : self3.defer_submit with
                  | true =>
                    rw [hds] at hAfter1; simp only [↓reduceIte] at hAfter1
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                    exact Or.inl rfl
                  | false =>
                    rw [hds] at hAfter1; simp only [Bool.false_eq_true, ↓reduceIte] at hAfter1
                    split at hAfter1
                    · rename_i hge
                      obtain ⟨sb, _, hAfter1⟩ := bind_eq_ok hAfter1
                      obtain ⟨⟨r3, self4⟩, hsub, hAfter1⟩ := bind_eq_ok hAfter1
                      cases r3 with
                      | Err _ => cases (Prod.mk.inj (Result.ok_injective hAfter1)).1
                      | Ok u3 =>
                        cases u3
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                        have hlenGe : parse.BATCH.val ≤ inpMid.jobs.val.length := by
                          simpa [inpMid, alloc.vec.Vec.len] using hge
                        have hsub' : parse.Input.submit inpMid sb = Result.ok (.Ok (), self4) := by
                          simpa [inpMid, hds] using hsub
                        exact Or.inr ⟨rfl, hlenGe, sb, self4, (by simpa only [inpMid, hds] using hsub'), rfl⟩
                    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                      exact Or.inl rfl

/-- **Full specification of `parse.Input.install` for safe constant declarations**
(`Axiom`, `Definition`, `Theorem`/`Opaque` with `d.unsafe_ = false ∧ d.partial = false`):
checks closedness (`TermClosed`) of `d.ty` and `value`, computes `context` (`live = false`, `KnownOK`,
`EnvOK`), inserts `d1` into `env` (proving `rows d.name = none`, `NameTablesOK`, and `EnvOK` on
`Function.update rows d.name (some d1)`), pushes the job onto `jobs`, and splits cleanly between
deferred/below-batch queueing and auto-submit (`parse.Input.submit`). -/
theorem input_install_safe_ok
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    rows d.name = none ∧
    TermClosed inp.t d.ty ∧
    (∀ v, value = some v → TermClosed inp.t v) ∧
    ∃ (d1 : env.Decl) (inpMid : parse.Input) (lim : limits.Limits),
      d1.name = d.name ∧ d1.params = d.params ∧ d1.ty = d.ty ∧ d1.kind = d.kind ∧
      d1.unsafe_ = false ∧ d1.«partial» = false ∧
      inpMid.t = inp.t ∧ inpMid.checks = inp.checks ∧
      inpMid.pending = inp.pending ∧ inpMid.pending_batch = inp.pending_batch ∧
      inpMid.stores = inp.stores ∧ inpMid.views = inp.views ∧
      inpMid.transaction = inp.transaction ∧ inpMid.transaction_failed = inp.transaction_failed ∧
      inpMid.defer_submit = inp.defer_submit ∧
      inpMid.env.names = inp.env.names ∧ inpMid.env.name_map = inp.env.name_map ∧
      inpMid.env.name_keys = inp.env.name_keys ∧ inpMid.env.name_intern = inp.env.name_intern ∧
      NameTablesOK inpMid.env ∧
      inpMid.context.live = false ∧
      ((inpMid.context = inp.context ∧ inpMid.generations = inp.generations) ∨
       (inp.generations.val < inpMid.generations.val ∧ inpMid.context.generation = inpMid.generations ∧
        (∀ text n, synthetic.resolve inpMid.env inpMid.context text = Result.ok (some n) →
          nameGet inpMid.env text = Result.ok (some n)) ∧
        synthetic.resolve inpMid.env inpMid.context nbe.EAGER_REDUCE_NAME = Result.ok inpMid.context.known.eager_reduce ∧
        synthetic.resolve inpMid.env inpMid.context (toStr "And") = Result.ok inpMid.context.known.and)) ∧
      KnownOK inpMid.env inpMid.context inpMid.context.known ∧
      nbe.Known.new inpMid.env inpMid.context = Result.ok inpMid.context.known ∧
      EnvOK inpMid.t inpMid.env inpMid.context (Function.update rows d.name (some d1)) ∧
      inpMid.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value, «theorem» := thm, limits := lim, context := inpMid.context }] ∧
      (inp.context_reset = true → inp.generations.val < inpMid.context.generation.val) ∧
      ((inp' = { inpMid with count := inp'.count }) ∨
       (inpMid.defer_submit = false ∧ parse.BATCH.val ≤ inpMid.jobs.val.length ∧
        ∃ (sb : Usize) (self4 : parse.Input),
          parse.Input.submit inpMid sb = Result.ok (.Ok (), self4) ∧
          inp' = { self4 with count := inp'.count })) := by
  obtain ⟨hTyClosed, hValClosed, self2, dg, ctx3, self3, idOpt, e4, lim, vJobs,
    hCore20, hctx3, hins, hvJobs, hFinish⟩ := input_install_safe_calls hok hSafe hKind h
  let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
  have hins' : env.Environment.insert self3.env d1 = Result.ok (.Ok (), e4) := by
    unfold env.Environment.insert
    simp only [lift, alloc.sync.Arc.new, bind_ok]
    exact hins
  have hE2 : EnvOK self2.t self2.env self2.context rows := by
    rw [hCore20.1, hCore20.2.1, hCore20.2.2.2.2.1]; exact hE
  have hnt2 : NameTablesOK self2.env := by rw [hCore20.2.1]; exact hnt
  have hlive2 : self2.context.live = false := by rw [hCore20.2.2.2.2.1]; exact hlive
  have hknOK2 : KnownOK self2.env self2.context self2.context.known := by
    rw [hCore20.2.1, hCore20.2.2.2.2.1]; exact hknOK
  have hNoLoc2 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self2.views.«local» = Result.ok 0#usize := by
    rw [hCore20.vtf.1]; exact hNoLoc
  obtain ⟨ht3, he3, hchk3, hjb3, hpd3, hpb3, hst3, hvw3, htr3, htf3,
    hctxEq3, hlive3, hgenStep3, hknOK3, hknNew3, hE3⟩ :=
    views_context_ok (self := { self2 with dep_graph := dg }) hnt2 hE2 hlive2 hknOK2 hNoLoc2 hctx3
  have hDef3 : self3.defer_submit = self2.defer_submit := by
    unfold parse.views.Input.context at hctx3
    unwind hctx3
    all_goals (cases Result.ok_injective hctx3; rfl)
  have hNone3 : rows d.name = none := (env_insert_rows hE3.table hins').1
  obtain ⟨he4N, he4NM, he4NK, he4NI⟩ := env_insert_arc_tables hins
  have hnt4 : NameTablesOK e4 :=
    (he3 ▸ hnt2).congr he4N he4NM he4NK he4NI
  have hRowD1 : RowOK self3.t self3.env d1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht3, hCore20.1]; exact hTyClosed
    · intro val hints hk
      rcases hKind with hA | ⟨v, hi, hD, hveq⟩ | hO
      · rw [hA] at hk; cases hk
      · rw [hD] at hk; cases hk; rw [ht3, hCore20.1]; exact hValClosed val hveq
      · rw [hO] at hk; cases hk
    · intro _ _ _ _ _ _ _ _ hk
      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
      · rw [hA] at hk; cases hk
      · rw [hD] at hk; cases hk
      · rw [hO] at hk; cases hk
    · intro _ _ _ _ _ _ _ _ _ hk
      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
      · rw [hA] at hk; cases hk
      · rw [hD] at hk; cases hk
      · rw [hO] at hk; cases hk
    · intro _ _ _ hk
      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
      · rw [hA] at hk; cases hk
      · rw [hD] at hk; cases hk
      · rw [hO] at hk; cases hk
    · intro _ _ _; exact ⟨hSafe.1, hSafe.2⟩
    · rw [he3, hCore20.2.1]; exact hNamed
    · intro q hk
      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
      · rw [hA] at hk; cases hk
      · rw [hD] at hk; cases hk
      · rw [hO] at hk; cases hk
  have hE4 : EnvOK self3.t e4 self3.context (Function.update rows d.name (some d1)) :=
    hE3.insert hins' hRowD1
  have hknOK4 : KnownOK e4 self3.context self3.context.known := by
    intro slot text hs
    have h0 := hknOK3 slot text hs
    unfold synthetic.resolve env.Environment.impl.name_map at h0 ⊢
    rw [he4NM]; exact h0
  have hknNew4 : nbe.Known.new e4 self3.context = Result.ok self3.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hlive3, Bool.false_eq_true, ↓reduceIte]
  let inpMid : parse.Input := { self3 with env := e4, jobs := vJobs }
  have hvJobsVal : vJobs.val = inp.jobs.val ++
      [{ decl := d1, value := value, «theorem» := thm, limits := lim, context := inpMid.context }] := by
    dsimp only [inpMid]
    rw [Layered.Nbe.vec_push hvJobs, hjb3, hCore20.2.2.2.2.2.2.2.1, hctxEq3]
  refine ⟨hNone3, hTyClosed, hValClosed, d1, inpMid, lim,
    rfl, rfl, rfl, rfl, hSafe.1, hSafe.2,
    ht3.trans hCore20.1, hchk3.trans hCore20.2.2.1,
    hpd3.trans hCore20.2.2.2.2.2.2.2.2.1, hpb3.trans hCore20.2.2.2.2.2.2.2.2.2.1,
    hst3.trans hCore20.2.2.2.2.2.2.2.2.2.2.1, hvw3.trans hCore20.vtf.1,
    htr3.trans hCore20.vtf.2.1, htf3.trans hCore20.vtf.2.2,
    hDef3.trans hCore20.2.2.2.1,
    he4N.trans (congrArg env.Environment.names (he3.trans hCore20.2.1)),
    he4NM.trans (congrArg env.Environment.name_map (he3.trans hCore20.2.1)),
    he4NK.trans (congrArg env.Environment.name_keys (he3.trans hCore20.2.1)),
    he4NI.trans (congrArg env.Environment.name_intern (he3.trans hCore20.2.1)),
    hnt4, hlive3,
    by
      dsimp only [inpMid]
      rcases hgenStep3 with ⟨hc3, hg3⟩ | ⟨hlt3, hcg3, hres3, heag3, hand3⟩
      · exact Or.inl ⟨hc3.trans hCore20.2.2.2.2.1, hg3.trans hCore20.2.2.2.2.2.1⟩
      · refine Or.inr ⟨by rw [← hCore20.2.2.2.2.2.1]; exact hlt3, hcg3, fun text n hres => ?_, ?_, ?_⟩
        · unfold nameGet
          rw [he4NM]
          apply hres3 text n
          unfold synthetic.resolve env.Environment.impl.name_map at hres ⊢
          rw [he4NM] at hres; exact hres
        · unfold synthetic.resolve env.Environment.impl.name_map at heag3 ⊢
          rw [he4NM]; exact heag3
        · unfold synthetic.resolve env.Environment.impl.name_map at hand3 ⊢
          rw [he4NM]; exact hand3,
    hknOK4, hknNew4, hE4, hvJobsVal, fun hr => ?_, hFinish⟩
  · have h1 := capture_after_reset (i := { self2 with dep_graph := dg })
      (by change self2.context_reset = true; rw [show self2.context_reset = inp.context_reset from congrArg Prod.fst hCore20.2.2.2.2.2.2.1]; exact hr) hctx3
    change inp.generations.val < self3.context.generation.val
    rw [← hctxEq3, h1]
    change inp.generations.val < self2.generations.val + 1
    rw [hCore20.2.2.2.2.2.1]; omega

/-- The dependency tables of two inputs agree. -/
def DepKeep (a b : parse.Input) : Prop :=
  a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧ a.dep_graph.owner = b.dep_graph.owner

theorem DepKeep.refl (a : parse.Input) : DepKeep a a := ⟨rfl, rfl, rfl⟩

theorem DepKeep.trans {a b c : parse.Input} (h1 : DepKeep a b) (h2 : DepKeep b c) : DepKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem display_outer_tables (inp : parse.Input) :
    ∀ (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      InputOuterCtxEq res.2 inp ∧ DepKeep res.2 inp ∧ (NameTablesOK inp.env → NameTablesOK res.2.env) := by
  partial_induct parse.views.Input.display
  intro loop ih n res h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  cases o1 with
  | some _ =>
    cases Result.ok_injective h
    exact ⟨InputOuterCtxEq.refl _, DepKeep.refl _, id⟩
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nk1, _, h⟩ := bind_eq_ok h
    cases nk1 with
    | Root =>
      cases Result.ok_injective h
      exact ⟨InputOuterCtxEq.refl _, DepKeep.refl _, id⟩
    | Str pre s =>
      obtain ⟨⟨p, self1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨hO1, hD1, hnt1⟩ := ih pre (p, self1) hrec
      change (if p = pre then _ else _) = _ at h
      by_cases hpeq : p = pre
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
        cases Result.ok_injective h
        exact ⟨hO1, hD1, hnt1⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
        obtain ⟨s1, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨n1, e⟩, hsn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨hO1, hD1, fun hnt => (str_name_tables (hnt1 hnt) hsn).1⟩
    | Num pre i =>
      obtain ⟨⟨p, self1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨hO1, hD1, hnt1⟩ := ih pre (p, self1) hrec
      change (if p = pre then _ else _) = _ at h
      by_cases hpeq : p = pre
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
        cases Result.ok_injective h
        exact ⟨hO1, hD1, hnt1⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
        obtain ⟨⟨n1, e⟩, hnn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold env.Environment.num_name at hnn
        exact ⟨hO1, hD1, fun hnt => (intern_name_tables (hnt1 hnt) hnn).1⟩

theorem display_name_outer_tables {inp inp' : parse.Input} {n d : U32}
    (h : parse.views.Input.display_name inp n = Result.ok (d, inp')) :
    InputOuterCtxEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  unfold parse.views.Input.display_name at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  by_cases hi : i = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    by_cases hi1 : i1 = 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi1)] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨InputOuterCtxEq.refl _, DepKeep.refl _, id⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi1)] at h
      exact display_outer_tables inp n (d, inp') h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at h
    exact display_outer_tables inp n (d, inp') h

private theorem quotient_prerequisite_outer_tables {inp inp' : parse.Input} {text : Str} {n : U32}
    (h : quotient.prerequisite inp text = Result.ok (n, inp')) :
    InputOuterCtxEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  unfold quotient.prerequisite at h
  obtain ⟨⟨n0, e⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    obtain ⟨n1, _, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨InputOuterCtxEq.refl _, DepKeep.refl _, fun hnt => env_name_tables hnt he⟩
  | false =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨InputOuterCtxEq.refl _, DepKeep.refl _, fun hnt => env_name_tables hnt he⟩

theorem quotient_declare_outer_tables {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) :
    InputOuterCtxEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  have hInsNT : ∀ {e1 e2 : env.Environment} {d0 : env.Decl},
      env.Environment.insert e1 d0 = Result.ok (.Ok (), e2) →
      NameTablesOK e1 → NameTablesOK e2 := by
    intro e1 e2 d0 hi hnt
    unfold env.Environment.insert at hi
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hi
    obtain ⟨h1, h2, h3, h4⟩ := env_insert_arc_tables hi
    exact hnt.congr h1 h2 h3 h4
  obtain ⟨_, _, first, _, selected, _, atMk, _, atEq, _, checked, _, _, _, _, display,
    _, family, lookupMk, _, _, lookupEq, _, _, _, primitive, _, _, insert, rfl⟩ :=
    quotient_declare_calls h
  have displayFrame : InputOuterCtxEq first inp ∧ DepKeep first inp ∧
      (NameTablesOK inp.env → NameTablesOK first.env) := by
    rcases display with ⟨_, rfl, _⟩ | ⟨_, call⟩
    · exact ⟨.refl _, .refl _, id⟩
    · exact display_name_outer_tables call
  have familyFrame : InputOuterCtxEq selected first ∧ DepKeep selected first ∧
      (NameTablesOK first.env → NameTablesOK selected.env) := by
    rcases family with ⟨_, _, rfl⟩ | ⟨_, call⟩
    · exact ⟨.refl _, .refl _, id⟩
    · exact quotient_prerequisite_outer_tables call
  obtain ⟨outerMk, depsMk, tablesMk⟩ := quotient_prerequisite_outer_tables lookupMk
  obtain ⟨outerEq, depsEq, tablesEq⟩ := quotient_prerequisite_outer_tables lookupEq
  obtain ⟨t, hchecked⟩ : ∃ t, checked = {atEq with t := t} :=
    ⟨_, quotient_primitive_frame primitive⟩
  subst checked
  exact ⟨outerEq.trans (outerMk.trans (familyFrame.1.trans displayFrame.1)),
    depsEq.trans (depsMk.trans (familyFrame.2.1.trans displayFrame.2.1)),
    fun hnt => hInsNT insert (tablesEq (tablesMk (familyFrame.2.2 (displayFrame.2.2 hnt))))⟩

/-- `quotient::declare` leaves the dependency tables as they were. -/
theorem quotient_declare_depKeep {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) : DepKeep inp' inp :=
  (quotient_declare_outer_tables h).2.1

private theorem check_string_literals_loop_outer_eq (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → InputOuterEq (litOut s) i := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact InputOuterEq.refl _ | exact (string_literal_support_install_core ‹_›).2.2.2.2.2.2.2)
    | exact ih _ _ _ h

private theorem check_string_literals_outer_eq {inp inp' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals inp e = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact InputOuterEq.refl _
  · obtain ⟨_, _, h1⟩ := bind_eq_ok h
    obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_outer_eq inp _ _ s hs
    cases s with
    | inl _ => cases Result.ok_injective h3; exact hf
    | inr _ => cases Result.ok_injective h3; exact hf

private theorem check_block_literals_loop0_outer_eq :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, _, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_outer_eq hcs
    cases r with
    | Ok _ => exact (ih iter1 input1 s h2).trans hf
    | Err _ => cases Result.ok_injective h2; exact hf

private theorem check_block_literals_rules_outer_eq (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | exact (ih _ _ _ h).trans (check_string_literals_outer_eq ‹_›)
    | (cases Result.ok_injective h; exact check_string_literals_outer_eq ‹_›)

private theorem check_block_literals_loop1_outer_eq :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  obtain ⟨⟨o, iter1⟩, _, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_outer_eq hcs
    obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h3
      exact hf
    | Ok _ =>
      simp only at hs1
      split at hs1
      · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2', hs3⟩ := bind_eq_ok hs2
        have hf2 := check_block_literals_rules_outer_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s2 hs2'
        cases s2 with
        | inl input2 =>
          cases Result.ok_injective hs3
          exact ((ih _ _ _ s h3).trans hf2).trans hf
        | inr p =>
          cases Result.ok_injective hs3
          cases Result.ok_injective h3
          exact hf2.trans hf
      · cases Result.ok_injective hs1
        exact (ih _ _ _ s h3).trans hf

theorem check_block_literals_outer_eq {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals inp inds ctors recs = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold inductive.check_block_literals at h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hf := check_block_literals_loop0_outer_eq _ _ s hs
  cases s with
  | inr p => cases Result.ok_injective h1; exact hf
  | inl input1 =>
    simp only at h1
    cases recs with
    | Generated => cases Result.ok_injective h1; exact hf
    | Export recs1 =>
      simp only at h1
      obtain ⟨_, _, h2⟩ := bind_eq_ok h1
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hf1 := check_block_literals_loop1_outer_eq _ _ _ s1 hs1
      cases s1 with
      | inl _ => cases Result.ok_injective h3; exact hf1.trans hf
      | inr _ => cases Result.ok_injective h3; exact hf1.trans hf

/-- The outer fields and the dependency tables of two inputs agree: what the inductive generators keep. -/
def GenFrame (a b : parse.Input) : Prop := InputOuterEq a b ∧ DepFields a b

theorem GenFrame.refl (a : parse.Input) : GenFrame a a := ⟨InputOuterEq.refl a, DepFields.refl a⟩

theorem GenFrame.trans {a b c : parse.Input} (h1 : GenFrame a b) (h2 : GenFrame b c) : GenFrame a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- A context capture keeps the outer fields and the dependency tables. -/
theorem input_context_genFrame {inp out : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok (ctx, out)) : GenFrame out inp := by
  rw [input_context_shape h]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Selecting a stage's package store keeps the outer fields and the dependency tables. -/
theorem package_store_genFrame {inp taken : parse.Input} {ctx : synthetic.Context} {store : nbe.Store}
    (h : parse.Input.package_store inp ctx = Result.ok (store, taken)) : GenFrame taken inp := by
  obtain ⟨_, _, _, rfl, _⟩ := package_store_fields h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem validate_all_rules_outer_eq (n0 : U32)
    (iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
    (name1 : U32) (decl : alloc.sync.Arc env.Decl) (i i1 i2 i3 : Usize)
    (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 i5 : U32) (v : alloc.vec.Vec U32) (i6 : U32)
    (b1 b2 : Bool) (o : Option (alloc.sync.Arc env.Identity)) :
    ∀ iter (input : parse.Input) s,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o
        = Result.ok s → InputOuterEq (litOut s) input := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input s h
  unwind h using [check_dependencies_install_core]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, InputInstallCoreEq, InputOuterEq, and_self])
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [litOut, InputInstallCoreEq, InputOuterEq, and_self])

private theorem validate_all_rules_outer_eq' {n0 : U32}
    {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {name1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize}
    {rules : alloc.vec.Vec env.Rule} {b : Bool} {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32}
    {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {iter : core.slice.iter.Iter env.Rule} {input : parse.Input}
    {s : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    (h : inductive.validate_all_loop0_loop0 iter input n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o
        = Result.ok s) :
    InputOuterEq (litOut s) input :=
  validate_all_rules_outer_eq n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o iter input s h

theorem validate_all_outer_eq {inp inp' : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all inp used = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  have hLoop : ∀ (iter : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
      (s : parse.Input) (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.validate_all_loop0 iter s = Result.ok res → InputOuterEq res.2 s := by
    partial_induct inductive.validate_all_loop0
    intro loop ih iter s res hl
    unwind hl using [check_dependencies_install_core, validate_all_rules_outer_eq', input_context_genFrame]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps
         simp_all only [litOut, InputInstallCoreEq, InputOuterEq, GenFrame, DepFields, and_self])
      | (have h1 := ih _ _ _ hl; clear_steps
         simp_all only [litOut, InputInstallCoreEq, InputOuterEq, GenFrame, DepFields, and_self])
  unfold inductive.validate_all at h
  unwind h
  exact hLoop _ inp (r, inp') h

private theorem nested_auxiliary_name_loop_outer_eq (j : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (out : U32 × inductive.Nested × parse.Input),
      inductive.Nested.auxiliary_name_loop self input j = Result.ok out →
      GenFrame out.2.2 input := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih self input out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact GenFrame.refl _)
    | exact (ih _ _ _ h).trans (GenFrame.refl _)

private theorem nested_auxiliary_name_loop_outer_eq' {self : inductive.Nested} {input : parse.Input}
    {j : U32} {out : U32 × inductive.Nested × parse.Input}
    (h : inductive.Nested.auxiliary_name_loop self input j = Result.ok out) :
    GenFrame out.2.2 input :=
  nested_auxiliary_name_loop_outer_eq j self input out h

private theorem nested_instantiate_params_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {e : U32} {ps : Slice U32} {r0}
    (hi : inductive.Nested.instantiate_params ns s e ps = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter U32) (s0 : parse.Input) (e0 : U32) (out),
      inductive.Nested.instantiate_params_loop it s0 e0 = Result.ok out → GenFrame out.2 s0 := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih it s0 e0 out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.Nested.instantiate_params at hi
  unwind hi
  exact hLoop _ s e (r0, s') hi

private theorem nested_bind_outer_eq {ns : inductive.Nested} {s s' : parse.Input} {e : U32}
    {b : Bool} {r0}
    (hb : inductive.Nested.bind ns s e b = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.Nested.bind at hb
  unwind hb using [input_context_genFrame, package_store_genFrame]
  all_goals (cases Result.ok_injective hb; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_add_auxiliary_ctor_outer_eq {self : inductive.Nested} {input : parse.Input}
    {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (hc : inductive.Nested.add_auxiliary_ctor self input j aux idx cn us params = Result.ok out) :
    GenFrame out.2.2 input := by
  unfold inductive.Nested.add_auxiliary_ctor at hc
  unwind hc using [nested_instantiate_params_outer_eq, nested_bind_outer_eq]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private abbrev addAuxOut
    (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) : parse.Input :=
  match out with | .inl p => p.2.1 | .inr p => p.2.2

private theorem nested_add_auxiliary_loop_outer_eq (us params : Slice U32) (j aux : U32) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (input : parse.Input) (auxctors : alloc.vec.Vec U32)
      (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
        (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)),
      inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = Result.ok out →
      GenFrame (addAuxOut out) input := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih iter self input auxctors out hl
  unwind hl using [nested_add_auxiliary_ctor_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; clear_steps; simp_all only [addAuxOut, GenFrame, InputOuterEq, DepFields, and_self])
    | (have h1 := ih _ _ _ _ _ hl; clear_steps; simp_all only [addAuxOut, GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_add_auxiliary_loop_outer_eq' {us params : Slice U32} {j aux : U32}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {self : inductive.Nested} {input : parse.Input} {auxctors : alloc.vec.Vec U32}
    {out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)}
    (hl : inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = Result.ok out) :
    GenFrame (addAuxOut out) input :=
  nested_add_auxiliary_loop_outer_eq us params j aux iter self input auxctors out hl

private theorem nested_add_auxiliary_outer_eq {ns0 ns1 : inductive.Nested} {s0 s1 : parse.Input}
    {j : U32} {us params : Slice U32} {r0 : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ha : inductive.Nested.add_auxiliary ns0 s0 j us params = Result.ok (r0, ns1, s1)) :
    GenFrame s1 s0 := by
  unfold inductive.Nested.add_auxiliary inductive.Nested.auxiliary_name at ha
  unwind ha using [nested_auxiliary_name_loop_outer_eq', nested_add_auxiliary_loop_outer_eq',
    nested_instantiate_params_outer_eq, nested_bind_outer_eq]
  all_goals (cases Result.ok_injective ha; clear_steps; simp_all only [addAuxOut, GenFrame, InputOuterEq, DepFields, and_self])

private theorem replace_uncached_loop_outer_eq (e f : U32) (args : small_args.Arguments)
    (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs) (d : alloc.sync.Arc env.Decl)
    (params i : Usize) (v : alloc.vec.Vec U32) (b b1 : Bool) (i1 : Usize)
    (all : alloc.vec.Vec U32) (i2 i3 i4 : U32) (v1 : alloc.vec.Vec U32) (i5 : U32)
    (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity)) (np : Usize)
    (names : alloc.vec.Vec U32) (nested : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input),
      inductive.Nested.replace_uncached_loop self input e f args n n1 us d params i v b b1 i1
        all i2 i3 i4 v1 i5 b2 b3 o np names nested result «at» = Result.ok out →
      GenFrame out.2.2 input := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self input result «at» out h
  unwind h using [nested_add_auxiliary_outer_eq]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
    | (have h1 := ih _ _ _ _ _ h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem replace_uncached_loop_outer_eq' {self : inductive.Nested} {input : parse.Input}
    {e f : U32} {args : small_args.Arguments} {n n1 : U32} {us : expr_ast.universe_args.UniverseArgs}
    {d : alloc.sync.Arc env.Decl} {params i : Usize} {v : alloc.vec.Vec U32} {b b1 : Bool}
    {i1 : Usize} {all : alloc.vec.Vec U32} {i2 i3 i4 : U32} {v1 : alloc.vec.Vec U32} {i5 : U32}
    {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)} {np : Usize}
    {names : alloc.vec.Vec U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (h : inductive.Nested.replace_uncached_loop self input e f args n n1 us d params i v b b1 i1
        all i2 i3 i4 v1 i5 b2 b3 o np names nested result «at» = Result.ok out) :
    GenFrame out.2.2 input :=
  replace_uncached_loop_outer_eq e f args n n1 us d params i v b b1 i1 all i2 i3 i4 v1 i5
    b2 b3 o np names nested self input result «at» out h

private theorem nested_new_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {r0}
    (hn : inductive.Nested.new s is0 cs0 = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.Nested.new at hn
  unwind hn using [input_context_genFrame, package_store_genFrame]
  all_goals (cases Result.ok_injective hn; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_replace_outer_eq {ns ns' : inductive.Nested} {s s' : parse.Input}
    {e : U32} {r0}
    (hr : inductive.Nested.replace ns s e = Result.ok (r0, ns', s')) :
    GenFrame s' s := by
  let P1 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) → Prop :=
    fun f => ∀ ns s e r0 ns' s', f ns s e = Result.ok (r0, ns', s') → GenFrame s' s
  let P2 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) → Prop :=
    fun f => ∀ ns s e r0 ns' s', f ns s e = Result.ok (r0, ns', s') → GenFrame s' s
  have hMain : P1 inductive.Nested.replace := by
    refine inductive.Nested.replace.fixpoint_induct P1 P2
      (by unfold P1; admissible_call_eq_ok) (by unfold P2; admissible_call_eq_ok) ?_ ?_
    · intro repU ih2 ns s e r0 ns' s' h0
      dsimp only at h0
      unwind h0
      all_goals first
        | (cases Result.ok_injective h0; exact GenFrame.refl _)
        | (cases Result.ok_injective h0; exact ih2 _ _ _ _ _ _ ‹_›)
    · intro rep ih1 ns s e r0 ns' s' h0
      dsimp only at h0
      obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨s1, hs1, h0⟩ := bind_eq_ok h0
      obtain ⟨s2, hs2, h0⟩ := bind_eq_ok h0
      have hs1O : match s1 with
          | Sum.inr (Sum.inl p) => GenFrame p.2.2 s
          | _ => True := by
        unwind hs1 using [replace_uncached_loop_outer_eq']
        all_goals (cases Result.ok_injective hs1; trivial)
      cases s2 with
      | inr t =>
        cases Result.ok_injective h0
        cases s1 with
        | inl _ => cases Result.ok_injective hs2
        | inr s3 =>
          cases s3 with
          | inr _ => cases Result.ok_injective hs2
          | inl p => cases Sum.inr.inj (Result.ok_injective hs2); exact hs1O
      | inl self1 =>
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨n3, _, h0⟩ := bind_eq_ok h0
        cases n3 with
        | App a b | Lam a b | Pi a b =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨r2, self3, input2⟩, h2, h0⟩ := bind_eq_ok h0
            have hO2 := (ih1 _ _ _ _ _ _ h2).trans hO1
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO2
            | Ok _ =>
              obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
              cases Result.ok_injective h0; exact hO2
        | Let a b c =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨r2, self3, input2⟩, h2, h0⟩ := bind_eq_ok h0
            have hO2 := (ih1 _ _ _ _ _ _ h2).trans hO1
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO2
            | Ok _ =>
              obtain ⟨⟨r3, self4, input3⟩, h3, h0⟩ := bind_eq_ok h0
              have hO3 := (ih1 _ _ _ _ _ _ h3).trans hO2
              cases r3 with
              | Err _ => cases Result.ok_injective h0; exact hO3
              | Ok _ =>
                obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
                cases Result.ok_injective h0; exact hO3
        | Proj _ _ a =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
            cases Result.ok_injective h0; exact hO1
        | _ =>
          obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
          cases Result.ok_injective h0; exact GenFrame.refl _
  exact hMain ns s e r0 ns' s' hr

private theorem nested_replace_ctors_outer_eq {ns ns' : inductive.Nested} {s s' : parse.Input} {r0}
    (hr : inductive.Nested.replace_ctors ns s = Result.ok (r0, ns', s')) :
    GenFrame s' s := by
  have hLoop : ∀ (ns : inductive.Nested) (s : parse.Input) (idx : Usize) (out),
      inductive.Nested.replace_ctors_loop ns s idx = Result.ok out → GenFrame out.2.2 s := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih ns s idx out hl
    unwind hl using [nested_instantiate_params_outer_eq, nested_replace_outer_eq, nested_bind_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  exact hLoop ns s 0#usize (r0, ns', s') hr

private theorem nested_recursor_names_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {rn : Slice U32} {r0}
    (hr : inductive.Nested.recursor_names ns s is0 rn = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (s : parse.Input) (v1 : alloc.vec.Vec U32) (v2 : alloc.vec.Vec (U32 × U32)) (out),
      inductive.Nested.recursor_names_loop is0 it ns s v1 v2 = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.Nested.recursor_names_loop
    intro loop ih it s v1 v2 out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.Nested.recursor_names at hr
  unwind hr
  exact hLoop _ s _ _ (r0, s') hr

private theorem declare_inductives_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {rec : Bool} {res0 : U32} {ils : Slice U32} {r0}
    (hd : inductive.declare_inductives s is0 rec res0 ils = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (names : alloc.vec.Vec U32)
      (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s : parse.Input) (out),
      inductive.declare_inductives_loop is0 it s rec res0 names = Result.ok out → GenFrame out.2 s := by
    intro names
    partial_induct inductive.declare_inductives_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare_inductives at hd
  unwind hd
  exact hLoop _ _ s (r0, s') hd

/-- Provisional former installation writes the environment over the fixed
module view. The generated loop puts rows without invoking view naming. -/
theorem declare_checked_inductives_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {names : Slice U32} {rec : Bool} {res0 : U32} {ils : Slice U32} {r0}
    (hd : inductive.declare_checked_inductives s is0 cs0 names rec res0 ils = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s : parse.Input) (out),
      inductive.declare_checked_inductives_loop is0 cs0 names it s rec res0 = Result.ok out →
      GenFrame (litOut out) s := by
    partial_induct inductive.declare_checked_inductives_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare_checked_inductives at hd
  obtain ⟨_, _, hd⟩ := bind_eq_ok hd
  obtain ⟨o, _, hd⟩ := bind_eq_ok hd
  dsimp only at hd
  split at hd
  · obtain ⟨_, _, hd⟩ := bind_eq_ok hd
    cases Result.ok_injective hd
    exact GenFrame.refl _
  · obtain ⟨_, _, hd⟩ := bind_eq_ok hd
    obtain ⟨_, _, hd⟩ := bind_eq_ok hd
    obtain ⟨out, hout, hd⟩ := bind_eq_ok hd
    have h0 := hLoop _ s out hout
    cases out with
    | inl _ => cases Result.ok_injective hd; exact h0
    | inr _ => cases Result.ok_injective hd; exact h0

/-- Constructor installation writes the same provisional environment with
the routing and visibility fields in force at entry. -/
theorem declare_constructors_outer_eq {s s' : parse.Input} {cs0 : Slice inductive.Ctor}
    {np : Usize} {r0}
    (hd : inductive.declare_constructors s cs0 np = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter inductive.Ctor) (s : parse.Input) (out),
      inductive.declare_constructors_loop it s np = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.declare_constructors_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare_constructors at hd
  unwind hd
  exact hLoop _ s (r0, s') hd

private theorem inductive_declare_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0}
    (hd : inductive.declare s ds = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) (out),
      inductive.declare_loop it s = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.declare_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare at hd
  unwind hd
  exact hLoop _ s (r0, s') hd

private theorem check_restored_outer_eq {s s' : parse.Input} {d : env.Decl} {r0}
    (hc : inductive.check_restored s d = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.check_restored at hc
  unwind hc using [input_context_genFrame, package_store_genFrame]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem check_all_restored_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0}
    (hc : inductive.check_all_restored s ds = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) (out),
      inductive.check_all_restored_loop it s = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.check_all_restored_loop
    intro loop ih it s out hl
    unwind hl using [check_restored_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.check_all_restored at hc
  unwind hc
  exact hLoop _ s (r0, s') hc

private theorem check_recursor_rules_outer_eq {s s' : parse.Input} {d : env.Decl} {r0}
    (hc : inductive.check_recursor_rules s d = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.check_recursor_rules at hc
  unwind hc using [input_context_genFrame, package_store_genFrame]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem check_computation_rules_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0}
    (hc : inductive.check_computation_rules s ds = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) (out),
      inductive.check_computation_rules_loop it s = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.check_computation_rules_loop
    intro loop ih it s out hl
    unwind hl using [check_recursor_rules_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.check_computation_rules at hc
  unwind hc
  exact hLoop _ s (r0, s') hc

private theorem inductive_replace_outer_eq {s s' : parse.Input} {d : env.Decl}
    (hr : inductive.replace s d = Result.ok s') :
    GenFrame s' s := by
  unfold inductive.replace at hr
  unwind hr
  all_goals (cases Result.ok_injective hr; exact GenFrame.refl _)

private theorem install_rules_loop_outer_eq :
    ∀ (it : core.slice.iter.Iter env.Decl) (s s' : parse.Input),
      inductive.install_rules_loop it s = Result.ok s' → GenFrame s' s := by
  partial_induct inductive.install_rules_loop
  intro loop ih it s s' hl
  unwind hl using [inductive_replace_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; exact GenFrame.refl _)
    | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem install_rules_outer_eq {s s' : parse.Input} {ds : Slice env.Decl}
    (hi : inductive.install_rules s ds = Result.ok s') :
    GenFrame s' s := by
  unfold inductive.install_rules at hi
  obtain ⟨it, _, hi⟩ := bind_eq_ok hi
  obtain ⟨s1, hs1, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  exact install_rules_loop_outer_eq it s s1 hs1

theorem generate_inner_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {rn : Slice U32} {r0}
    (hg : inductive.generate_inner s is0 cs0 rn = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.generate_inner at hg
  iterate 6 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, input1⟩, hc1, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, input2⟩, hs1, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨res0, _, _⟩, _, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  have f1 := input_context_genFrame hc1
  have f2 := package_store_genFrame hs1
  cases res0 with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok val =>
  rcases val with ⟨_, _⟩
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨r1, input3⟩, h1, hg⟩ := bind_eq_ok hg
  have f3 := declare_checked_inductives_outer_eq h1
  cases r1 with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok _ =>
  obtain ⟨⟨_, input4⟩, hc2, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, input5⟩, hs2, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨checked, _⟩, _, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  have f4 := input_context_genFrame hc2
  have f5 := package_store_genFrame hs2
  cases checked with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok val1 =>
  rcases val1 with ⟨_, _⟩
  obtain ⟨⟨r2, input6⟩, h2, hg⟩ := bind_eq_ok hg
  have f6 := declare_constructors_outer_eq h2
  cases r2 with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok _ =>
  obtain ⟨⟨_, input7⟩, hc3, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, input8⟩, hs3, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨only_prop, _⟩, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  have f7 := input_context_genFrame hc3
  have f8 := package_store_genFrame hs3
  cases only_prop with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok _ =>
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _, _, _⟩, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, input9⟩, hc4, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, input10⟩, hs4, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨generated, _⟩, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  have f9 := input_context_genFrame hc4
  have f10 := package_store_genFrame hs4
  cases generated with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok _ =>
  obtain ⟨⟨_, input11⟩, hc5, hg⟩ := bind_eq_ok hg
  iterate 2 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨r3, _, hg⟩ := bind_eq_ok hg
  have f11 := input_context_genFrame hc5
  cases r3 with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok _ =>
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨r4, input12⟩, h4, hg⟩ := bind_eq_ok hg
  have f12 := inductive_declare_outer_eq h4
  cases r4 with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok _ =>
  obtain ⟨⟨r5, input13⟩, h5, hg⟩ := bind_eq_ok hg
  have f13 := check_computation_rules_outer_eq h5
  cases r5 with
  | Err _ => cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  | Ok _ =>
  obtain ⟨input14, h6, hg⟩ := bind_eq_ok hg
  have f14 := install_rules_outer_eq h6
  cases Result.ok_injective hg; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]

private theorem nested_check_original_ctors_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {cs0 : Slice inductive.Ctor} {res0 : U32} {r0}
    (hc : inductive.Nested.check_original_ctors ns s is0 cs0 res0 = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.Nested.check_original_ctors at hc
  unwind hc using [input_context_genFrame, package_store_genFrame]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_check_occurrences_outer_eq {ns : inductive.Nested} {s s' : parse.Input} {r0}
    (hc : inductive.Nested.check_occurrences ns s = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (c : synthetic.Context) (s0 : Slice expr_ast.Node) (s1 : Slice scope_backend.Meta)
      (e : env.Environment) (c1 : synthetic.Context) (s2 : Slice expr_ast.Node)
      (s3 : Slice scope_backend.Meta) (e1 : env.Environment) (c2 : synthetic.Context)
      (i : parse.Input) (ctx : alloc.sync.Arc synthetic.Context) (ck : check.Checker)
      (it : core.slice.iter.Iter (U32 × U32)) (out),
      inductive.Nested.check_occurrences_loop ns i ctx ck it c s0 s1 e c1 s2 s3 e1 c2 = Result.ok out →
      GenFrame out.1 i := by
    intro c s0 s1 e c1 s2 s3 e1 c2
    partial_induct inductive.Nested.check_occurrences_loop
    intro loop ih i ctx ck it out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact ih _ _ _ _ _ hl
  unfold inductive.Nested.check_occurrences at hc
  unwind hc using [input_context_genFrame, package_store_genFrame]
  all_goals (have h1 := hLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›; cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_check_container_levels_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {res0 : U32} {ils : Slice U32} {r0}
    (hc : inductive.Nested.check_container_levels ns s res0 ils = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter (U32 × U32)) (input : parse.Input) (out),
      inductive.Nested.check_container_levels_loop0 ils it ns input res0 = Result.ok out → GenFrame out.2 input := by
    partial_induct inductive.Nested.check_container_levels_loop0
    intro loop ih it input out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.Nested.check_container_levels at hc
  unwind hc
  exact hLoop _ s (r0, s') hc

private theorem nested_restore_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {e : U32} {rm : Slice (U32 × U32)} {r0}
    (hr : inductive.Nested.restore ns s e rm = Result.ok (r0, s')) :
    GenFrame s' s := by
  let Q1 : (core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 →
      Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ it n0 s0 out r1 s1, f it n0 s0 out = Result.ok (r1, s1) → GenFrame s1 s0
  let Q2 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ n0 s0 e0 r1 s1, f n0 s0 e0 = Result.ok (r1, s1) → GenFrame s1 s0
  let Q3 : (inductive.Nested → parse.Input → Slice U32 →
      Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ n0 s0 es r1 s1, f n0 s0 es = Result.ok (r1, s1) → GenFrame s1 s0
  let Q4 : (inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments → U32 → U32 →
      expr_ast.universe_args.UniverseArgs → U32 → U32 → U32 → U32 → Slice U32 → Slice U32 →
      core.slice.iter.Iter U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ n0 s0 e0 f0 args n1 n2 us aux nf t0 t1 sl0 sl1 it r1 s1,
      f n0 s0 e0 f0 args n1 n2 us aux nf t0 t1 sl0 sl1 it = Result.ok (r1, s1) → GenFrame s1 s0
  have hRest : Q2 (fun n0 s0 e0 => inductive.Nested.restore n0 s0 e0 rm) :=
    inductive.Nested.restore.fixpoint_induct rm Q1 Q2 Q3 Q4
      (by unfold Q1; admissible_call_eq_ok) (by unfold Q2; admissible_call_eq_ok)
      (by unfold Q3; admissible_call_eq_ok) (by unfold Q4; admissible_call_eq_ok)
      (fun _ _ ih1 ih2 it n0 s0 out r1 s1 h0 => by
        dsimp only at h0
        unwind h0
        all_goals first
          | (cases Result.ok_injective h0; exact GenFrame.refl _)
          | (have hA := ih2 _ _ _ _ _ ‹_›; cases Result.ok_injective h0; exact hA)
          | (have hA := ih2 _ _ _ _ _ ‹_›; have hB := ih1 _ _ _ _ _ _ h0; exact hB.trans hA))
      (fun _ _ _ ih2 ih3 ih4 n0 s0 e0 r1 s1 h0 => by
        dsimp only at h0
        obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨s1', hs1', h0⟩ := bind_eq_ok h0
        cases s1' with
        | inr p =>
          cases Result.ok_injective h0
          unwind hs1' using [nested_bind_outer_eq]
          all_goals first
            | (simp at hs1'; done)
            | (exfalso; exact absurd (by assumption : (0#u32 != 0#u32) = true) (by decide))
            | (exfalso; have hf : fail Error.panic = Result.ok (Sum.inr ‹_›) := ‹_›; simp at hf)
            | (cases Result.ok_injective hs1'; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]; done)
            | (have hA := ih3 _ _ _ _ _ ‹_›; cases Result.ok_injective hs1'; exact hA)
            | (have hA := ih4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›;
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1'));
               clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
        | inl p =>
          rcases p with ⟨n2, t⟩
          iterate 3 obtain ⟨_, _, h0⟩ := bind_eq_ok h0
          obtain ⟨n4, _, h0⟩ := bind_eq_ok h0
          cases n4 with
          | App a b | Lam a b | Pi a b =>
            obtain ⟨⟨r2, input1⟩, h1, h0⟩ := bind_eq_ok h0
            have hO1 : GenFrame input1 s0 := (ih2 _ _ _ _ _ h1).trans (GenFrame.refl _)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO1
            | Ok _ =>
              obtain ⟨⟨r3, input2⟩, h2, h0⟩ := bind_eq_ok h0
              have hO2 : GenFrame input2 s0 := (ih2 _ _ _ _ _ h2).trans hO1
              cases r3 with
              | Err _ => cases Result.ok_injective h0; exact hO2
              | Ok _ =>
                obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
                cases Result.ok_injective h0; exact hO2
          | Let a b c =>
            obtain ⟨⟨r2, input1⟩, h1, h0⟩ := bind_eq_ok h0
            have hO1 : GenFrame input1 s0 := (ih2 _ _ _ _ _ h1).trans (GenFrame.refl _)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO1
            | Ok _ =>
              obtain ⟨⟨r3, input2⟩, h2, h0⟩ := bind_eq_ok h0
              have hO2 : GenFrame input2 s0 := (ih2 _ _ _ _ _ h2).trans hO1
              cases r3 with
              | Err _ => cases Result.ok_injective h0; exact hO2
              | Ok _ =>
                obtain ⟨⟨r4, input3⟩, h3, h0⟩ := bind_eq_ok h0
                have hO3 : GenFrame input3 s0 := (ih2 _ _ _ _ _ h3).trans hO2
                cases r4 with
                | Err _ => cases Result.ok_injective h0; exact hO3
                | Ok _ =>
                  obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
                  cases Result.ok_injective h0; exact hO3
          | Proj _ _ a =>
            obtain ⟨⟨r2, input1⟩, h1, h0⟩ := bind_eq_ok h0
            have hO1 : GenFrame input1 s0 := (ih2 _ _ _ _ _ h1).trans (GenFrame.refl _)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO1
            | Ok _ =>
              obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
              cases Result.ok_injective h0; exact hO1
          | _ =>
            obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
            cases Result.ok_injective h0; exact GenFrame.refl _)
      (fun _ ih1 n0 s0 es r1 s1 h0 => by
        dsimp only at h0
        unwind h0
        exact ih1 _ _ _ _ _ _ h0)
      (fun _ _ _ ih2 ih3 ih4 n0 s0 e0 f0 args n1 n2 us aux nf t0 t1 sl0 sl1 it r1 s1 h0 => by
        dsimp only at h0
        unwind h0
        all_goals first
          | (cases Result.ok_injective h0; exact GenFrame.refl _)
          | (have h1 := ih3 _ _ _ _ _ ‹_›; cases Result.ok_injective h0; exact h1)
          | (have h1 := ih2 _ _ _ _ _ ‹_›
             first
               | (cases Result.ok_injective h0; exact h1)
               | (have h2 := ih4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0; exact (h2.trans (GenFrame.refl _)).trans h1)))
  exact hRest ns s e r0 s' hr

private theorem nested_restore_binders_outer_eq {n0 : inductive.Nested} {s0 s1 : parse.Input}
    {e0 : U32} {rm : Slice (U32 × U32)} {r1}
    (hb : inductive.Nested.restore_binders n0 s0 e0 rm = Result.ok (r1, s1)) :
    GenFrame s1 s0 := by
  have hBindLoop : ∀ (lam : Bool) (it : core.slice.iter.Iter U32) (s : parse.Input) (e : U32) (out),
      inductive.Nested.restore_binders_loop rm it n0 s e lam = Result.ok out → GenFrame out.2 s := by
    intro lam
    partial_induct inductive.Nested.restore_binders_loop
    intro loop ih it s e out hl
    unwind hl using [nested_restore_outer_eq, nested_bind_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.Nested.restore_binders at hb
  unwind hb
  all_goals exact hBindLoop _ _ s0 e0 (r1, s1) hb

private abbrev rrOut
    (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
      (core.result.Result env.Decl (error_ast.Error error.Diagnostic) × parse.Input)) : parse.Input :=
  match out with | .inl (_, s1, _) => s1 | .inr (_, s1) => s1

private theorem nested_restore_recursor_loop_outer_eq {rm : Slice (U32 × U32)}
    {it : alloc.vec.into_iter.IntoIter env.Rule} {n0 : inductive.Nested} {s0 : parse.Input}
    {rs : alloc.vec.Vec env.Rule}
    {out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
      (core.result.Result env.Decl (error_ast.Error error.Diagnostic) × parse.Input)}
    (hl : inductive.Nested.restore_recursor_loop rm it n0 s0 rs = Result.ok out) :
    GenFrame (rrOut out) s0 := by
  have hL : ∀ (it : alloc.vec.into_iter.IntoIter env.Rule)
      (s : parse.Input) (rs : alloc.vec.Vec env.Rule) (out),
      inductive.Nested.restore_recursor_loop rm it n0 s rs = Result.ok out →
      GenFrame (rrOut out) s := by
    partial_induct inductive.Nested.restore_recursor_loop
    intro loop ih it s rs out h0
    unwind h0 using [nested_restore_binders_outer_eq]
    all_goals first
      | (cases Result.ok_injective h0; clear_steps; simp_all only [rrOut, GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ h0; clear_steps; simp_all only [rrOut, GenFrame, InputOuterEq, DepFields, and_self])
  exact hL it s0 rs out hl

private theorem nested_restore_recursor_outer_eq {n0 : inductive.Nested} {s0 s1 : parse.Input}
    {d : env.Decl} {rm : Slice (U32 × U32)} {r1}
    (h1 : inductive.Nested.restore_recursor n0 s0 d rm = Result.ok (r1, s1)) :
    GenFrame s1 s0 := by
  unfold inductive.Nested.restore_recursor at h1
  unwind h1 using [nested_restore_binders_outer_eq, nested_restore_recursor_loop_outer_eq]
  all_goals first
    | (simp at h1; done)
    | (cases Result.ok_injective h1; clear_steps; simp_all only [rrOut, GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_restore_recursors_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {gen : alloc.vec.Vec env.Decl} {rm : Slice (U32 × U32)} {r0}
    (hrr : inductive.Nested.restore_recursors ns s gen rm = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hRestAll : ∀ (it : alloc.vec.into_iter.IntoIter env.Decl)
      (s0 : parse.Input) (rs : alloc.vec.Vec env.Decl) (out),
      inductive.Nested.restore_recursors_loop rm it ns s0 rs = Result.ok out → GenFrame out.2 s0 := by
    partial_induct inductive.Nested.restore_recursors_loop
    intro loop ih it s0 rs out hl
    unwind hl using [nested_restore_recursor_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.Nested.restore_recursors at hrr
  unwind hrr
  exact hRestAll _ s _ (r0, s') hrr

private theorem with_saved_decls_outer_eq {T T1 : Type}
    (inst : core.ops.function.FnOnce T1 parse.Input (core.result.Result T (error_ast.Error error.Diagnostic) × parse.Input))
    {s s' : parse.Input} {f : T1} {r0}
    (hcall : ∀ s0 s1 r1, inst.call_once f s0 = Result.ok (r1, s1) → GenFrame s1 s0)
    (hs : parse.Input.with_saved_decls inst s f = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hGuarded : ∀ (s0 s1 : parse.Input) (r1),
      parse.Input.guarded inst s0 f = Result.ok (r1, s1) → GenFrame s1 s0 := by
    intro s0 s1 r1 hg
    unfold parse.Input.guarded at hg
    simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hg
    obtain ⟨⟨_, s2⟩, hc, hg⟩ := bind_eq_ok hg
    obtain ⟨_, hs1⟩ := Prod.mk.inj (Result.ok_injective hg)
    subst hs1
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩, hD⟩ := hcall _ _ _ hc
    exact ⟨⟨h1, h2, h3, h4, h5, h6, rfl, h8, h9, h10, h11, h12⟩, hD⟩
  unfold parse.Input.with_saved_decls at hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨r1, s1⟩, hg, hs⟩ := bind_eq_ok hs
  have hO := hGuarded _ s1 r1 hg
  cases r1 with
  | Ok _ =>
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
    exact hO
  | Err _ =>
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
    exact hO

private theorem generate_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {rn : Slice U32} {r0}
    (hg : inductive.generate s is0 cs0 rn = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.generate at hg
  obtain ⟨⟨r1, s1⟩, h1, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
  exact generate_inner_outer_eq h1

private theorem generate_nested_aux_outer_eq {s0 s1 : parse.Input} {ns : inductive.Nested}
    {is0 : Slice inductive.Ind} {cs0 : Slice inductive.Ctor}
    {rn : alloc.vec.Vec U32} {rm : alloc.vec.Vec (U32 × U32)} {r0}
    (hw : parse.Input.with_saved_decls
      inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic
      s0 (ns, is0, cs0, rn, rm) = Result.ok (r0, s1)) :
    GenFrame s1 s0 := by
  refine with_saved_decls_outer_eq _ (fun a b r1 hc => ?_) hw
  change inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once
      (ns, is0, cs0, rn, rm) a = Result.ok (r1, b) at hc
  unfold inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once
    inductive.generate_auxiliary at hc
  unwind hc using [generate_outer_eq, nested_check_container_levels_outer_eq, nested_restore_recursors_outer_eq,
    input_context_genFrame, package_store_genFrame]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

theorem generate_nested_outer_eq {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {recs : inductive.BlockRecords}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (h : inductive.generate_nested inp inds ctors recnames recs = Result.ok (r, inp')) :
    GenFrame inp' inp := by
  unfold inductive.generate_nested at h
  unwind h using [nested_new_outer_eq, nested_replace_ctors_outer_eq, generate_outer_eq, generate_inner_outer_eq,
    nested_recursor_names_outer_eq, generate_nested_aux_outer_eq,
    declare_inductives_outer_eq, nested_check_original_ctors_outer_eq, nested_check_occurrences_outer_eq,
    declare_constructors_outer_eq, inductive_declare_outer_eq, check_all_restored_outer_eq,
    check_computation_rules_outer_eq, install_rules_outer_eq, input_context_genFrame, package_store_genFrame]
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

theorem reserved_recursor_names_outer_eq {s s' : parse.Input} {ns : Slice U32}
    {rn : alloc.vec.Vec U32}
    (hr : inductive.reserved_recursor_names s ns = Result.ok (rn, s')) :
    InputOuterEq s' s := by
  unfold inductive.reserved_recursor_names at hr
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok hr
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have hEq := (reserved_recursor_names_loop_ok _ s _ (rn, s') h1).2.1
  dsimp only at hEq; rw [hEq]; exact InputOuterEq.refl _

theorem install_inductive_metadata_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {rec refl : Bool} {nst : Usize} {res0 : U32} {ils : Slice U32}
    (hm : inductive.install_inductive_metadata s is0 rec refl nst res0 ils = Result.ok s') :
    InputOuterEq s' s := by
  have hLoop : ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s s' : parse.Input),
      inductive.install_inductive_metadata_loop it s rec refl nst res0 = Result.ok s' →
      InputOuterEq s' s := by
    partial_induct inductive.install_inductive_metadata_loop
    intro loop ih it s s' hl
    unwind hl using [inductive_replace_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; exact InputOuterEq.refl _)
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.install_inductive_metadata at hm
  unwind hm
  exact hLoop _ s s' hm

private theorem record_package_verdicts_outer_eq {inp out : parse.Input}
    (h : parse.Input.record_package_verdicts inp = Result.ok out) : InputOuterEq out inp := by
  obtain ⟨_, _, _, _, _, _, _, hctx, _, _, _, _, hout⟩ := record_package_verdicts_fields h
  rw [hout]
  exact (input_context_genFrame hctx).1

private theorem verify_rec_loop0_loop0_outer_eq (v us : alloc.vec.Vec U32) :
    ∀ iter (i : parse.Input) rhss p, inductive.verify_rec_loop0_loop0 iter i v us rhss = Result.ok p →
      InputOuterEq p.1 i := by
  partial_induct inductive.verify_rec_loop0_loop0
  intro loop ih iter i rhss p h
  unwind h
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [InputOuterEq, and_self])

private theorem verify_rec_loop0_loop0_outer_eq' {iter i v us rhss p}
    (h : inductive.verify_rec_loop0_loop0 iter i v us rhss = Result.ok p) : InputOuterEq p.1 i := by
  apply verify_rec_loop0_loop0_outer_eq; exact h

private theorem verify_rec_loop0_loop1_outer_eq (i : parse.Input) (i1 : U32) (v : alloc.vec.Vec U32) (i2 : U32)
    (ap ai am an : Usize) (rules : alloc.vec.Vec env.Rule) (ak : Bool) (i3 : U32) (b b1 : Bool)
    (o : Option (alloc.sync.Arc env.Identity)) (v1 : alloc.vec.Vec U32) (i4 : U32) (v2 : alloc.vec.Vec U32)
    (i5 : U32) (ep ei em en : Usize) (er : alloc.vec.Vec env.Rule) (ek : Bool) (i6 : U32) (b2 b3 : Bool)
    (o1 : Option (alloc.sync.Arc env.Identity)) (us : alloc.vec.Vec U32) (actual_ty : U32)
    (rhss : alloc.vec.Vec U32) (s : Slice U32) (s1 : Str) :
    ∀ iter seen r, inductive.verify_rec_loop0_loop1 iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei
      em en er ek i6 b2 b3 o1 us actual_ty rhss seen s s1 = Result.ok r →
      Sum.elim (fun i' => i' = i) (fun _ => True) r := by
  partial_induct inductive.verify_rec_loop0_loop1
  intro loop ih iter seen r h
  unwind h
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact rfl)
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; exact trivial)

private theorem verify_rec_loop0_loop1_outer_eq' {iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei em
      en er ek i6 b2 b3 o1 us actual_ty rhss seen s s1 r}
    (h : inductive.verify_rec_loop0_loop1 iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei em en er ek
      i6 b2 b3 o1 us actual_ty rhss seen s s1 = Result.ok r) :
    Sum.elim (fun i' => i' = i) (fun _ => True) r := by
  apply verify_rec_loop0_loop1_outer_eq; exact h

private theorem verify_rec_loop0_outer_eq :
    ∀ iter (input : parse.Input) i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 o1 s s1
      r, inductive.verify_rec_loop0 iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5
        b2 b3 o1 s s1 = Result.ok r →
      InputOuterEq (Sum.elim (fun p => p.2) id r) input := by
  partial_induct inductive.verify_rec_loop0
  intro loop ih iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 o1 s s1 r h
  unwind h using [verify_rec_loop0_loop0_outer_eq', verify_rec_loop0_loop1_outer_eq']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (apply ih; exact h)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inl, Sum.elim_inr, id_eq, and_self])

private theorem verify_rec_loop0_outer_eq' {iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en
      er ek i5 b2 b3 o1 s s1 r}
    (h : inductive.verify_rec_loop0 iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5
      b2 b3 o1 s s1 = Result.ok r) :
    InputOuterEq (Sum.elim (fun p => p.2) id r) input := by
  apply verify_rec_loop0_outer_eq; exact h

private theorem verify_rec_outer_eq {input : parse.Input} {actual : inductive.Rec} {generated : Slice env.Decl}
    {names : Slice U32} {p} (h : inductive.verify_rec input actual generated names = Result.ok p) :
    InputOuterEq p.2 input := by
  unfold inductive.verify_rec at h
  unwind h using [verify_rec_loop0_outer_eq']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inl, Sum.elim_inr, id_eq, and_self])

private theorem verify_recs_loop0_outer_eq (generated : Slice env.Decl) (names : Slice U32) :
    ∀ iter (input : parse.Input) r, inductive.verify_recs_loop0 generated names iter input = Result.ok r →
      InputOuterEq (Sum.elim id (fun p => p.2) r) input := by
  partial_induct inductive.verify_recs_loop0
  intro loop ih iter input r h
  unwind h using [verify_rec_outer_eq]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [InputOuterEq, and_self])
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inr, and_self])

private theorem verify_recs_loop0_outer_eq' {generated names iter input r}
    (h : inductive.verify_recs_loop0 generated names iter input = Result.ok r) :
    InputOuterEq (Sum.elim id (fun p => p.2) r) input := by
  apply verify_recs_loop0_outer_eq; exact h

private theorem declare_supplied_loop_outer_eq (generated : Slice env.Decl) :
    ∀ iter (input out : parse.Input), inductive.declare_supplied_loop generated iter input = Result.ok out →
      InputOuterEq out input := by
  partial_induct inductive.declare_supplied_loop
  intro loop ih iter input out h
  unwind h using [inductive_replace_outer_eq]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem declare_supplied_outer_eq {input out : parse.Input} {recs : Slice inductive.Rec}
    {generated : Slice env.Decl} (h : inductive.declare_supplied input recs generated = Result.ok out) :
    InputOuterEq out input := by
  unfold inductive.declare_supplied at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact declare_supplied_loop_outer_eq generated iter input out h

/-- Unconditional outer framing of `inductive.verify_recs`. -/
theorem verify_recs_outer_eq {input : parse.Input} {recs : Slice inductive.Rec} {generated : Slice env.Decl}
    {names : Slice U32} {p} (h : inductive.verify_recs input recs generated names = Result.ok p) :
    InputOuterEq p.2 input := by
  unfold inductive.verify_recs at h
  unwind h using [verify_recs_loop0_outer_eq', declare_supplied_outer_eq]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inl, Sum.elim_inr, id_eq, and_self])

theorem block_header_outer_eq {s s' : parse.Input} {inds : Slice inductive.Ind} {r}
    (hb : inductive.block_header s inds = Result.ok (r, s')) : InputOuterEq s' s := by
  unfold inductive.block_header at hb
  unwind hb
  all_goals (cases Result.ok_injective hb; clear_steps; simp_all only [InputOuterEq, and_self])

/-- Unconditional outer framing of `inductive::check_block`, for generated and supplied recursors. -/
theorem check_block_outer_eq {s s' : parse.Input} {is0 : alloc.vec.Vec inductive.Ind}
    {cs0 : alloc.vec.Vec inductive.Ctor} {hd : inductive.BlockHeader} {recs : inductive.BlockRecords} {r}
    (hc : inductive.check_block s is0 cs0 hd recs = Result.ok (r, s')) : InputOuterEq s' s := by
  unfold inductive.check_block at hc
  unwind hc using [record_package_verdicts_outer_eq, check_block_literals_outer_eq, reserved_recursor_names_outer_eq,
    generate_nested_outer_eq, verify_recs_outer_eq, install_inductive_metadata_outer_eq, validate_all_outer_eq]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem add_typed_loop_outer_eq (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter inds ctors res, inductive.add_typed_loop0 iter input i names inds ctors = Result.ok res →
      InputOuterEq res.2 input := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors res hl
  rcases res with ⟨r, s'⟩
  unwind hl using [block_header_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; clear_steps; simp_all only [InputOuterEq, and_self])
    | exact ih _ _ _ _ hl
    | (have h2 := check_block_outer_eq hl; clear_steps; simp_all only [InputOuterEq, and_self])

/-- Unconditional outer framing of `inductive.add_typed`: leaves `jobs`, `pending`, `pending_batch`,
`stores`, `views`, `transaction` and `transaction_failed` unchanged. -/
theorem inductive_add_typed_outer_eq {inp inp' : parse.Input} {block : declaration.InductiveBlock} {r}
    (h : inductive.add_typed inp block = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold inductive.add_typed at h
  unwind h
  exact add_typed_loop_outer_eq _ _ _ _ _ _ _ h

private theorem declare_closure1_loop_inl_err (v : alloc.vec.Vec U32) (inp : parse.Input) :
    ∀ (i : Usize) (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
        v inp i = Result.ok (Sum.inl r) →
      ∃ e, r = .Err e := by
  partial_induct
    declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
  intro loop ih i r h
  beta_reduce at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok u =>
      cases u
      obtain ⟨i4, _, h⟩ := bind_eq_ok h
      exact ih i4 r h
    | Err e =>
      have hinj := Result.ok_injective h
      cases Sum.inl.inj hinj
      exact ⟨e, rfl⟩
  · cases Result.ok_injective h

private def safetyIsUnsafe : declaration.Safety → Bool
  | .Unsafe => true
  | _ => false

private def safetyIsPartial : declaration.Safety → Bool
  | .Partial => true
  | _ => false

private abbrev DeclareArm (inp inp' : parse.Input) (d : declaration.Declaration) : Prop :=
  match d with
  | .Axiom sig uns =>
    ∃ decl, declaration.Signature.into_decl sig inp .Axiom uns false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl none false false = Result.ok (.Ok (), inp')
  | .Definition sig val hints safety =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp (.Definition val hints)
        (safetyIsUnsafe safety) (safetyIsPartial safety) = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
  | .Theorem sig val =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp .Opaque false false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) true true = Result.ok (.Ok (), inp')
  | .Opaque sig val uns =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp .Opaque uns false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
  | .Inductive block =>
    ∃ inp1, inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
  | .Quotient sig kind =>
    ∃ kindStr s decl inp1,
      declaration.QuotientKind.as_str kind = Result.ok kindStr ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok s ∧
      declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) ∧
      quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
  | .MutualDefinitions defs safety =>
    declaration.Input.mutual_definition_block inp defs safety = Result.ok (.Ok (), inp')

/-- A successful typed declaration exposes the inner checker return and, when run
in a module with fresh keys, the pre-check lookups and registration call. -/
theorem declare_success_registration {inp inp' : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      (inp' = checked ∨ ∃ names types, d.names = Result.ok (names, types) ∧
        parse.views.Input.in_module checked = Result.ok true ∧
        (∀ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none) ∧
        parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp') := by
  unfold declaration.Input.declare at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  · rename_i htf
    have htfFalse : inp.transaction_failed = false := by
      cases h0 : inp.transaction_failed with
      | false => rfl
      | true => exact (htf h0).elim
    cases Result.ok_injective hrdy
    obtain ⟨⟨names, types⟩, namesAt, h⟩ := bind_eq_ok h
    obtain ⟨it, iterator, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, rest⟩, found, h⟩ := bind_eq_ok h
    have absent (empty : b = false) : ∀ key ∈ names.val,
        Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none := by
      have restAt := slice_iter_rest iterator
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at found
      rw [empty] at found
      have all := any_false
        (pred := declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool)
        (Q := fun key => Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none)
        (p0 := (inp.env : declaration.Input.declare.closure)) slice_pops
        (fun key value state call => by
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool at call
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
            env.Environment.impl.decls at call
          simp only [alloc.sync.Arc.deref, bind_ok] at call
          obtain ⟨present, tested, call⟩ := bind_eq_ok call
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          refine ⟨rfl, ?_⟩
          intro noKey
          have absent := same.trans noKey
          unfold storage.Map.contains_key at tested
          obtain ⟨row, lookup, verdict⟩ := bind_eq_ok tested
          rw [absent] at verdict
          cases row with
          | none => exact lookup
          | some _ => cases Result.ok_injective verdict)
        _ _ rest found rfl
      intro key member
      apply all
      simpa only [restAt] using member
    obtain ⟨bRoot, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      have hp := (Prod.mk.inj (Result.ok_injective h)).1
      have hErr : ∃ e, p.1 = .Err e := by
        cases bRoot with
        | false =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs1
          cases Result.ok_injective hs1
        | true =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs1
          obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Ok _ => cases Result.ok_injective hs1
          | Err e => cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨e, rfl⟩
      obtain ⟨_, he⟩ := hErr; rw [he] at hp; cases hp
    | inl _ =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨res, c⟩, hand, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases hres : res with
    | Err e =>
      unfold core.result.Result.is_ok at hb1
      rw [hres] at hb1
      cases Result.ok_injective hb1
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold parse.transaction.Input.transaction_result at h
      obtain ⟨be, hbe, h⟩ := bind_eq_ok h
      unfold core.result.Result.is_err at hbe
      rw [hres] at hbe
      cases Result.ok_injective hbe
      simp only [↓reduceIte] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      rw [hres] at hinj
      cases hinj.1
    | Ok u =>
      cases u
      unfold core.result.Result.is_ok at hb1
      rw [hres] at hb1
      cases Result.ok_injective hb1
      simp only [↓reduceIte] at h
      rcases c with ⟨cb, cnames, cself1, cd⟩
      have hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), cself1) := by
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
        cases hr1c : r1 with
        | Err e =>
          simp only [hr1c, bind_ok] at hand
          simp at hand
          have h1 : core.result.Result.Err e = res := congrArg Prod.fst hand
          rw [← h1] at hres
          cases hres
        | Ok u1 =>
          cases u1
          simp only [hr1c] at hand
          obtain ⟨⟨r2, b2, back⟩, hcall, hand⟩ := bind_eq_ok hand
          obtain ⟨⟨r1', c1⟩, hco, hcall⟩ := bind_eq_ok hcall
          rcases c1 with ⟨_, _, i1, _⟩
          have hinjC := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at hinjC
          obtain ⟨rfl, rfl, rfl⟩ := hinjC
          simp at hand
          have hEqR : r1' = res ∧ i1 = cself1 :=
            ⟨congrArg Prod.fst hand, congrArg (fun x => x.2.2.2.1) hand⟩
          unfold declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hco
          cases b with
          | false =>
            simp only [Bool.false_eq_true, not_false_eq_true, decide_true] at hco
            obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
            have hinj := Prod.mk.inj (Result.ok_injective hco)
            have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
            rw [hinj.1, hi2Eq] at hdi3
            rw [hEqR.1, hres, hEqR.2] at hdi3
            exact hdi3
          | true =>
            simp only [not_true_eq_false, decide_false] at hco
            obtain ⟨sloop, hsloop, hco⟩ := bind_eq_ok hco
            cases sloop with
            | inl rl =>
              obtain ⟨e, rfl⟩ := declare_closure1_loop_inl_err names inp 0#usize rl hsloop
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              rw [← hEqR.1, ← hinj.1] at hres
              cases hres
            | inr _ =>
              obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
              rw [hinj.1, hi2Eq] at hdi3
              rw [hEqR.1, hres, hEqR.2] at hdi3
              exact hdi3
      have returned (input : parse.Input)
          (call : parse.transaction.Input.transaction_result input res = Result.ok (.Ok (), inp')) :
          inp' = input := by
        unfold parse.transaction.Input.transaction_result at call
        obtain ⟨failed, tested, call⟩ := bind_eq_ok call
        unfold core.result.Result.is_err at tested
        rw [hres] at tested
        cases Result.ok_injective tested
        simp only [Bool.false_eq_true, ↓reduceIte] at call
        exact (Prod.mk.inj (Result.ok_injective call)).2.symm
      refine ⟨cself1, htfFalse, hdi, ?_⟩
      split at h
      · rename_i fresh
        have empty : b = false := by cases b <;> first | rfl | exact (fresh rfl).elim
        obtain ⟨active, activeAt, h⟩ := bind_eq_ok h
        cases active with
        | false => exact .inl (returned _ h)
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨registered, registration, h⟩ := bind_eq_ok h
          exact .inr ⟨names, types, namesAt, activeAt, absent empty, (returned _ h) ▸ registration⟩
      · exact .inl (returned _ h)

/-- A successful typed declaration exposes the inner checker and the
registration it runs when it installs fresh names in an active module. -/
theorem declare_success_calls {inp inp' : parse.Input} {d : declaration.Declaration}
    (call : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      (inp' = checked ∨ ∃ names types, d.names = Result.ok (names, types) ∧
        parse.views.Input.in_module checked = Result.ok true ∧
        parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp') := by
  obtain ⟨checked, ready, inner, same | ⟨names, types, keys, active, _, registered⟩⟩ :=
    declare_success_registration call
  · exact ⟨checked, ready, inner, .inl same⟩
  · exact ⟨checked, ready, inner, .inr ⟨names, types, keys, active, registered⟩⟩

/-- The inner declaration checker supplies the selected Rust arm. -/
theorem declare_inner_arms {inp checked : parse.Input} {d : declaration.Declaration}
    (hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked)) :
    (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ checked = inp) ∨
    (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧ DeclareArm inp checked d) := by
  unfold declaration.Input.declare_inner at hdi
  obtain ⟨rid, hrid, hdi⟩ := bind_eq_ok hdi
  cases rid with
  | Err e =>
    have hinj := Result.ok_injective hdi
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at hdi
      have hinj := Result.ok_injective hdi
      simp only [Prod.mk.injEq] at hinj
      exact Or.inl ⟨hrid, hinj.2.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdi
      right
      refine ⟨hrid, ?_⟩
      cases d with
      | Axiom sig uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl => exact ⟨decl, hr1, hdi⟩
      | Definition sig val hints safety =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          cases safety <;>
          · simp only [bind_ok] at hdi
            obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
            cases r2 with
            | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
            | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Theorem sig val =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Opaque sig val uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Inductive block =>
        obtain ⟨⟨res1, inp1⟩, hadd, hfp⟩ := bind_eq_ok hdi
        obtain ⟨rfl, _⟩ := finish_package_ok hfp
        exact ⟨inp1, hadd, hfp⟩
      | Quotient sig kind =>
        obtain ⟨kindStr, hks, hdi⟩ := bind_eq_ok hdi
        obtain ⟨s, hs, hdi⟩ := bind_eq_ok hdi
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl =>
          obtain ⟨⟨res1, inp1⟩, hqd, hfp⟩ := bind_eq_ok hdi
          obtain ⟨rfl, _⟩ := finish_package_ok hfp
          exact ⟨kindStr, s, decl, inp1, hks, hs, hr1, hqd, hfp⟩
      | MutualDefinitions defs safety => exact hdi

theorem declare_ok_dispatch_with {inp inp' : parse.Input} {d : declaration.Declaration}
    (hInnerFrame : ∀ inp1, declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') ∧
    ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ inp' = inp) ∨
     (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
      DeclareArm inp inp' d)) := by
  obtain ⟨checked, ready, inner, registration⟩ := declare_success_calls h
  have ⟨idle, transaction⟩ := hInnerFrame checked inner
  rcases registration with heq | ⟨_, _, _, active, _⟩
  · subst inp'
    exact ⟨ready, transaction.trans ready, inner, declare_inner_arms inner⟩
  · unfold parse.views.Input.in_module at active
    simp [idle, core.option.Option.is_some] at active

/-- Proved `declare_inner` framing across ALL 7 arms (`Axiom`, `Definition`, `Theorem`, `Opaque`,
`Inductive`, `Quotient`, `MutualDefinitions`) and identical redeclaration: preserves `views`,
`transaction`, and `transaction_failed` with ZERO external `hNoMod'` assumption. -/
theorem declare_inner_views_frame
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp1 : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1)) :
    inp1.views = inp.views ∧ inp1.transaction = inp.transaction ∧
    inp1.transaction_failed = inp.transaction_failed := by
  unfold declaration.Input.declare_inner at h
  obtain ⟨rid, _, h⟩ := bind_eq_ok h
  cases rid with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases d with
      | Axiom sig uns =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ => exact input_install_views_frame hMapErr1 h
      | Definition sig val hints safety =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u =>
          cases u
          cases safety <;>
          · simp only [bind_ok] at h
            obtain ⟨r2, _, h⟩ := bind_eq_ok h
            cases r2 with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
            | Ok _ => exact input_install_views_frame hMapErr1 h
      | Theorem sig val =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u =>
          cases u
          obtain ⟨r2, _, h⟩ := bind_eq_ok h
          cases r2 with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok _ => exact input_install_views_frame hMapErr1 h
      | Opaque sig val uns =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u =>
          cases u
          obtain ⟨r2, _, h⟩ := bind_eq_ok h
          cases r2 with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok _ => exact input_install_views_frame hMapErr1 h
      | Inductive block =>
        obtain ⟨⟨res1, inp0⟩, hadd, hfp⟩ := bind_eq_ok h
        obtain ⟨rfl, _, _, _, _, _, _, hvw, htr, htf, _, _, _⟩ := finish_package_ok hfp
        have hO := inductive_add_typed_outer_eq hadd
        exact ⟨hvw.trans hO.2.2.2.2.1, htr.trans hO.2.2.2.2.2.1, htf.trans hO.2.2.2.2.2.2.1⟩
      | Quotient sig kind =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          obtain ⟨⟨res1, inp0⟩, hqd, hfp⟩ := bind_eq_ok h
          obtain ⟨rfl, _, _, _, _, _, _, hvw, htr, htf, _, _, _⟩ := finish_package_ok hfp
          have hO := (quotient_declare_outer_tables hqd).1.1.vtf
          exact ⟨hvw.trans hO.1, htr.trans hO.2.1, htf.trans hO.2.2⟩
      | MutualDefinitions defs safety =>
        exact (mutual_definition_block_outer_eq h).1.vtf

/-- **Exact Rust-faithful case analysis of `declaration.Input.declare` (`R1` fixed — ZERO `hNoMod'`):**
takes ONLY `(hNoMod : inp.views.current = none)` (plus `hMapErr1` for the auto-submit path in
`install`) and proves `inp'.views.current = none`, `transaction_failed = false`, `declare_inner`,
and the exact Rust declaration arm. -/
theorem declare_ok_dispatch
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : declaration.Declaration}
    (hNoMod : inp.views.current = none)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.views = inp.views ∧
    declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') ∧
    ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ inp' = inp) ∨
     (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
      DeclareArm inp inp' d)) := by
  have hIF : ∀ inp1, declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed := by
    intro inp1 hdi
    obtain ⟨hvw, _, htf⟩ := declare_inner_views_frame hMapErr1 hdi
    exact ⟨by rw [hvw]; exact hNoMod, htf⟩
  obtain ⟨htf0, htf', hdi, hcases⟩ := declare_ok_dispatch_with hIF h
  exact ⟨htf0, htf', (declare_inner_views_frame hMapErr1 hdi).1, hdi, hcases⟩

/-- `quotient::declare` of a quotient row followed by `finish_package` (`quotient.rs:17-63`,
`parse.rs:1146-1151`), shared by the typed `declare` and the NDJSON `quot` record. The quotient checkers use private stores. Finishing the package preserves the entry verdict map and its key. -/
theorem quotient_package_entry_sound {inp inp1 inp' : parse.Input} {decl : env.Decl} {s : String} {kindStr : Str}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hroot : inp.root = false) (htf : inp.transaction_failed = false)
    (hdk : decl.kind = .Quot s) (hStrEq : StdModel.strOfString s = Result.ok kindStr)
    (hqd : quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      ((kindStr = toStr "type" ∧ quot = decl.name ∧ eA = inp.env) ∨
       (kindStr ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kindStr = toStr "type" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot")) ∨
       (kindStr = toStr "ctor" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.mk")) ∨
       (kindStr = toStr "lift" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.lift")) ∨
       (kindStr = toStr "ind" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.ind"))) ∧
      decl.params.val.length = (if kindStr = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = decl.params.val[0]?.map level_ast.Univ.Param ∧
      (kindStr = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = decl.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (arenaCell inp.t.scope.nodes) decl.ty (quotSigRaw kindStr quot mk eq u v) ∧
      (kindStr ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kindStr = toStr "lift" ∨ kindStr = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      decl.unsafe_ = false ∧ decl.«partial» = false ∧
      rows decl.name = none ∧
      NameTablesOK inp'.env ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
      EnvOK inp.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
      inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧ inp'.env.name_keys = e3.name_keys ∧
      DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
      EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
      nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
      ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
      NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
      ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
      inp'.t = inp1.t ∧ inp'.env = inp1.env ∧
      inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = false ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp1.checks = inp.checks ∧ inp'.checks.native = inp.checks.native ∧ inp'.checks.verdict_known = inp.checks.verdict_known ∧
      (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
      ∀ (g : GenContextC),
        let W := engineWorld ck6.en
        GenKnownMatch W g →
        (∀ (n : U32), W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
          EnvOK inp'.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node decl.ty) L →
          L.ps = decl.params.val → L.unsafe_ = false →
          ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty' ∧
            ExprProjTeleOK L.E L.B L.nodes decl.ty ty' ∧
            (L.E[.nil] ⊢ ty' : .sort lv) ∧
            ∀ (ty₂ : Expr L.ζ L.ps.length 0),
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty₂ →
              (L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) := by
  obtain ⟨_, htEq, hevEq, hjb, hpd, hpb, hst, hvw, htr, htf1, hctx, hgenEq, -, hMap, hKey, hstOut, _⟩ := finish_package_ok hfp
  obtain ⟨⟨hO, hOc, hOg, -⟩, -, hnt1Of⟩ := quotient_declare_outer_tables hqd
  have hnt' : NameTablesOK inp'.env := by rw [hevEq]; exact hnt1Of hnt
  have hStrOk : ∃ x, StdModel.strOfString s = Result.ok x := ⟨kindStr, hStrEq⟩
  have hELive : EnvOK inp.t inp.env synthetic.Context.LIVE rows := envOK_live_of_nameTablesOK hE hnt
  obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
    hCheckEq, _, hQ, hMk, hEq, hName, hPLen, hU, hV, hTy, hDq, hDm, hEqInd,
    huns, hpart, hE1, hnone, hN3, hNM3, hKeys3, hDK3, hNG3, hNK3, hE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
    hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL, hPost⟩ :=
    quotient_declare_metalean_sound hok hlw hinst hELive hdk hStrOk hroot hqd
  have hCtxEq : inp'.context = inp.context := hctx.trans hOc
  have hExtNames : ArenaExtends inp.env.names inp'.env.names := by
    rw [hevEq, hN3]; exact (hNK3 hE.namesWF).2
  have hDeadRes : ∀ (t0 : term.Terms) (hEL : EnvOK t0 inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl))),
      EnvOK t0 inp'.env inp'.context (Function.update rows decl.name (some decl)) := fun t0 hEL =>
    envOK_change_ctx hEL (fun text n hrt hres => by
      rw [hCtxEq] at hres
      have hres0 : synthetic.resolve inp.env inp.context text = Result.ok (some n) := by
        unfold synthetic.resolve at hres ⊢
        simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hres ⊢
        exact hres
      exact hExtNames n.val text (hE.reservedNamed text n hrt hres0))
  refine ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
    hQ, hMk, hEq, hName, hPLen, hU, hV, hTy, hDq, hDm, hEqInd,
    huns, hpart, hnone, hnt', by rw [hevEq]; exact hE1, hDeadRes inp.t (by rw [hevEq]; exact hE1),
    by rw [hevEq]; exact hN3, by rw [hevEq]; exact hNM3, by rw [hevEq]; exact hKeys3,
    hDK3, hNG3, hNK3, hE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
    hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL, htEq, hevEq,
    hjb.trans hO.1, hpd.trans hO.2.1, hpb.trans hO.2.2.1, hst.trans hO.2.2.2.1,
    hvw.trans hO.2.2.2.2.1, htr.trans hO.2.2.2.2.2.1, htf1.trans (hO.2.2.2.2.2.2.1.trans htf), hCtxEq,
    hgenEq.trans hOg, hCheckEq, hMap.trans (congrArg nbe.Store.native hCheckEq),
    hKey.trans (congrArg nbe.Store.verdict_known hCheckEq), hstOut, ?_⟩
  intro g W hgkmW hauthW
  obtain ⟨⟨hE1', hok1', hlw1', hinst1', hxN', hxL', hxLc'⟩, hMeta⟩ :=
    hPost g hgkmW hauthW
  have hE' : EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) := by
    rw [htEq, hevEq]; exact hE1'
  exact ⟨⟨hE', hDeadRes inp'.t hE', by rw [htEq]; exact hok1', by rw [htEq]; exact hlw1',
    by rw [htEq]; exact hinst1', by rw [htEq]; exact hxN', by rw [htEq]; exact hxL',
    by rw [htEq]; exact hxLc'⟩, hMeta⟩

/-- **Entry-Point Quotient Declaration Metalean Soundness (`R1` + `B2` fixed):**
eliminates `hNoMod'`, `hStrOk`, and `hDeclKind` completely, composes `declare_ok_dispatch_with` +
`quotient_declare_metalean_sound` + `finish_package_ok`, exports `decl.params.val.Nodup`,
`NameTablesOK inp'.env`, `EnvOK` at both `LIVE` and `inp'.context`, ALL chaining fields (`jobs`,
`pending`, `pending_batch`, `stores`, `views`, `transaction`, `transaction_failed = false`,
`context`, `StoreInv` on `checks`), and `quotient_declare_metalean_sound`'s closed Metalean typing
derivation (directly feeding `quot_decl_step_type_sound` / `quot_decl_step_member_sound`). -/
theorem quotient_declare_entry_sound {inp inp' : parse.Input}
    {sig : declaration.Signature} {kind : declaration.QuotientKind}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hNoMod : inp.views.current = none)
    (hroot : inp.root = false)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig kind) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Quotient sig kind) = Result.ok (.Ok (), inp')) :
    ∃ (kindStr : Str) (s : String) (decl : env.Decl) (inp1 : parse.Input)
      (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      declaration.QuotientKind.as_str kind = Result.ok kindStr ∧
      StdModel.strOfString s = Result.ok kindStr ∧
      declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) ∧
      decl.kind = .Quot s ∧ decl.params.val.Nodup ∧
      quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      ((kindStr = toStr "type" ∧ quot = decl.name ∧ eA = inp.env) ∨
       (kindStr ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kindStr = toStr "type" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot")) ∨
       (kindStr = toStr "ctor" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.mk")) ∨
       (kindStr = toStr "lift" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.lift")) ∨
       (kindStr = toStr "ind" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.ind"))) ∧
      decl.params.val.length = (if kindStr = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = decl.params.val[0]?.map level_ast.Univ.Param ∧
      (kindStr = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = decl.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (arenaCell inp.t.scope.nodes) decl.ty (quotSigRaw kindStr quot mk eq u v) ∧
      (kindStr ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kindStr = toStr "lift" ∨ kindStr = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      decl.unsafe_ = false ∧ decl.«partial» = false ∧
      rows decl.name = none ∧
      NameTablesOK inp'.env ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
      EnvOK inp.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
      inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧ inp'.env.name_keys = e3.name_keys ∧
      DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
      EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
      nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
      ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
      NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
      ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
      inp'.t = inp1.t ∧ inp'.env = inp1.env ∧
      inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = false ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp1.checks = inp.checks ∧ inp'.checks.native = inp.checks.native ∧ inp'.checks.verdict_known = inp.checks.verdict_known ∧
      (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
      ∀ (g : GenContextC),
        let W := engineWorld ck6.en
        GenKnownMatch W g →
        (∀ (n : U32), W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
          EnvOK inp'.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node decl.ty) L →
          L.ps = decl.params.val → L.unsafe_ = false →
          ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty' ∧
            ExprProjTeleOK L.E L.B L.nodes decl.ty ty' ∧
            (L.E[.nil] ⊢ ty' : .sort lv) ∧
            ∀ (ty₂ : Expr L.ζ L.ps.length 0),
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty₂ →
              (L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) := by
  have hIF : ∀ inp1, declaration.Input.declare_inner inp (.Quotient sig kind) = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed := by
    intro inp1 hdi
    unfold declaration.Input.declare_inner at hdi
    obtain ⟨rid, _, hdi⟩ := bind_eq_ok hdi
    cases rid with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
    | Ok same =>
      cases same with
      | true =>
        simp only [↓reduceIte] at hdi
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdi)
        exact ⟨hNoMod, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdi
        obtain ⟨_, _, hdi⟩ := bind_eq_ok hdi
        obtain ⟨_, _, hdi⟩ := bind_eq_ok hdi
        obtain ⟨r1, _, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok _ =>
          obtain ⟨⟨_, inp0⟩, hqd, hfp⟩ := bind_eq_ok hdi
          obtain ⟨rfl, _, _, _, _, _, _, hvw, _, htf, _, _, _⟩ := finish_package_ok hfp
          have hO := (quotient_declare_outer_tables hqd).1.1
          exact ⟨by rw [hvw, hO.2.2.2.2.1]; exact hNoMod, htf.trans hO.2.2.2.2.2.2.1⟩
  obtain ⟨_, htfOut, _, hCases⟩ := declare_ok_dispatch_with hIF h
  rcases hCases with ⟨hid, _⟩ | ⟨_, kindStr, s, decl, inp1, hks, hs, hsig, hqd, hfp⟩
  · rw [hFresh] at hid; cases Result.ok_injective hid
  · obtain ⟨_, _, _, hdk, _, _, _, _, hnd, _⟩ := signature_into_decl_ok hsig
    have hStrEq : StdModel.strOfString s = Result.ok kindStr := by
      unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
        alloc.string.String.Insts.CoreConvertFromShared0Str.from at hs
      exact strOfString_stringOfStr hs
    have htf0 : inp.transaction_failed = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, htf1, _⟩ := finish_package_ok hfp
      rw [← (quotient_declare_outer_tables hqd).1.1.2.2.2.2.2.2.1, ← htf1]; exact htfOut
    obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6, hrest⟩ :=
      quotient_package_entry_sound hok hlw hinst hnt hE hlive hroot htf0 hdk hStrEq hqd hfp
    exact ⟨kindStr, s, decl, inp1, quot, mk, eq, u, v, eA, eB, e3, ck6, hks, hStrEq, hsig, hdk, hnd, hqd, hfp, hrest⟩

end Layered.Check
