import Layered.Check.SpellingSearch
import Layered.Check.FlushFrames
import Layered.Check.IntoDecl
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.MaskStores
import Layered.Check.ModuleRegistration
import Layered.Check.VerifyRecs

/-!
# Declaration submission

Installation of a declaration's rows, the quotient and inductive package frames, and `declare_ok_dispatch`: what `declaration::Input::declare` keeps of the input and what its successful branches install.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes termCell lookupDeclInMap)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

theorem InputOuterEq.vtf {a b : parse.Input} (o : InputOuterEq a b) :
    a.views = b.views ∧ a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed := by
  exact ⟨o.2.2.1, o.2.2.2.1, o.2.2.2.2.1⟩

/-- The outer fields and the cached context and generations agree. -/
def InputOuterCtxEq (a b : parse.Input) : Prop :=
  InputOuterEq a b ∧ a.context = b.context ∧ a.generations = b.generations

theorem InputOuterCtxEq.refl (a : parse.Input) : InputOuterCtxEq a a := ⟨InputOuterEq.refl a, rfl, rfl⟩

theorem InputOuterCtxEq.trans {a b c : parse.Input} (h1 : InputOuterCtxEq a b) (h2 : InputOuterCtxEq b c) :
    InputOuterCtxEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem InputInstallCoreEq.vtf {a b : parse.Input} (h : InputInstallCoreEq a b) :
    a.views = b.views ∧ a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed := by
  exact h.2.2.2.2.2.vtf

/-! ### 4. Declaration Submission (`parse.Input.install`, `finish_package`, `declare_ok_dispatch`, Quotients & Inductives) -/

/-- Framing and invariant preservation of `parse.views.Input.refresh_context`: it changes only the context and the
generation counter, keeping the context or building one at a new generation whose resolutions name interned names,
and the new context is not live, with `KnownOK`, `nbe.Known.new` and `EnvOK` at it. -/
theorem refresh_context_ok {self self' : parse.Input} {force : Bool} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK self.env)
    (hE : EnvOK self.t self.env self.context rows)
    (hlive : self.context.live = false)
    (hknOK : KnownOK self.env self.context self.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self.views.«local» = Result.ok 0#usize)
    (h : parse.views.Input.refresh_context self force = Result.ok self') :
    self' = { self with context := self'.context, generations := self'.generations } ∧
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
  sorry

/-- The successful safe installer validates the row's signature at the input's context, inserts the row and
queues its job at that context. -/
theorem input_install_safe_calls
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    TermClosed inp.t d.ty ∧ (∀ v, value = some v → TermClosed inp.t v) ∧
    ∃ (self2 : parse.Input) (ctx3 : synthetic.Context) (t1 : term.Terms) (self3 : parse.Input)
      (idOpt : Option (alloc.sync.Arc env.Identity)) (lim : limits.Limits) (vJobs : alloc.vec.Vec parse.Job),
      let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
      InputInstallCoreEq self2 inp ∧
      parse.views.Input.context self2 = Result.ok ctx3 ∧
      parse.validate_signature self2.t self2.env ctx3 d1 = Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl_arc { self2 with t := t1 } d1 = Result.ok (.Ok (), self3) ∧
      limits.Limits.declaring = Result.ok lim ∧
      alloc.vec.Vec.push self3.jobs ⟨d1, value, thm, lim, ctx3⟩ = Result.ok vJobs ∧
      inp' = { self3 with count := inp'.count, jobs := vJobs } := by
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
              obtain ⟨⟨r2, self1'⟩, hd2, hs2⟩ := bind_eq_ok hs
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
                simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok,
                  alloc.sync.Arc.deref, alloc.sync.Arc.new, alloc.sync.Arc.clone] at hAfter1
                obtain ⟨ctx3, hctx3, hAfter1⟩ := bind_eq_ok hAfter1
                obtain ⟨⟨r2, t1⟩, hvalidate, hAfter1⟩ := bind_eq_ok hAfter1
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective hAfter1)).1
                | Ok u2 =>
                  cases u2
                  obtain ⟨⟨r3, self3⟩, hins, hAfter1⟩ := bind_eq_ok hAfter1
                  cases r3 with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective hAfter1)).1
                  | Ok u3 =>
                    cases u3
                    obtain ⟨lim, hlim, hAfter1⟩ := bind_eq_ok hAfter1
                    obtain ⟨vJobs, hvJobs, hAfter1⟩ := bind_eq_ok hAfter1
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                    exact ⟨hTyClosed, hValClosed, self2, ctx3, t1, self3, idOpt, lim, vJobs,
                      hCore20, hctx3, hvalidate, hins, hlim, hvJobs, rfl⟩

/-- **Full specification of `parse.Input.install` for safe constant declarations**
(`Axiom`, `Definition`, `Theorem`/`Opaque` with `d.unsafe_ = false ∧ d.partial = false`):
checks closedness (`TermClosed`) of `d.ty` and `value`, validates the signature at the input's context, inserts `d1`
into `env` (proving `rows d.name = none`, `NameTablesOK`, and `EnvOK` on `Function.update rows d.name (some d1)`),
possibly refreshing the context, and pushes the job, at the input's context, onto `jobs`. -/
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
      TermArenasEq inpMid.t.scope inp.t.scope ∧ arenaVals inpMid.t.u.levels = arenaVals inp.t.u.levels ∧
      inpMid.package_verdicts = inp.package_verdicts ∧
      inpMid.stores = inp.stores ∧ inpMid.views = inp.views ∧
      inpMid.transaction = inp.transaction ∧ inpMid.transaction_failed = inp.transaction_failed ∧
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
      inpMid.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value, «theorem» := thm, limits := lim, context := inp.context }] ∧
      inp' = { inpMid with count := inp'.count } := by
  sorry

/-- The dependency tables of two inputs agree. -/
def DepKeep (a b : parse.Input) : Prop :=
  a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧ a.stream_memo = b.stream_memo

theorem DepKeep.refl (a : parse.Input) : DepKeep a a := ⟨rfl, rfl, rfl⟩

theorem DepKeep.trans {a b c : parse.Input} (h1 : DepKeep a b) (h2 : DepKeep b c) : DepKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem display_outer_tables (inp : parse.Input) :
    ∀ (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      InputOuterCtxEq res.2 inp ∧ DepKeep res.2 inp ∧ (NameTablesOK inp.env → NameTablesOK res.2.env) := by
  sorry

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

theorem quotient_declare_outer_tables {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) :
    InputOuterCtxEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  sorry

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
    | (cases Result.ok_injective h; first | exact InputOuterEq.refl _ | exact (string_literal_support_install_core ‹_›).2.2.2.2.2)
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
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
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
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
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

/-- Additional `parse.Input` fields kept by `BlockInputFrame` beyond `InputOuterEq`. -/
private def BlockExtraFields (a b : parse.Input) : Prop :=
  a.count = b.count ∧ a.threads = b.threads ∧ a.checkers = b.checkers ∧
  a.recording_deps = b.recording_deps ∧ a.import_hints = b.import_hints ∧
  a.stream_memo = b.stream_memo ∧ a.large_checking_release = b.large_checking_release ∧
  a.fingerprints = b.fingerprints ∧ a.root = b.root ∧ a.root_view = b.root_view

private theorem BlockExtraFields.refl (a : parse.Input) : BlockExtraFields a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem BlockExtraFields.trans {a b c : parse.Input}
    (h1 : BlockExtraFields a b) (h2 : BlockExtraFields b c) : BlockExtraFields a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7,
    a8.trans b8, a9.trans b9, a10.trans b10⟩

private theorem blockInputFrame_of_outer_extra {a b : parse.Input}
    (ho : InputOuterEq a b) (he : BlockExtraFields a b) : BlockInputFrame b a := by
  cases a; cases b
  simp only [InputOuterEq, BlockExtraFields, BlockInputFrame] at ho he ⊢
  rcases ho with ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
  rcases he with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- `GenFrame` extended with `BlockExtraFields` (giving `BlockInputFrame`) and unchanged `context`
and `generations` for scratch-only nested steps. -/
private def GenCtxFrame (a b : parse.Input) : Prop :=
  GenFrame a b ∧ BlockExtraFields a b ∧ a.context = b.context ∧ a.generations = b.generations

private theorem GenCtxFrame.refl (a : parse.Input) : GenCtxFrame a a :=
  ⟨GenFrame.refl a, BlockExtraFields.refl a, rfl, rfl⟩

private theorem GenCtxFrame.trans {a b c : parse.Input} (h1 : GenCtxFrame a b) (h2 : GenCtxFrame b c) :
    GenCtxFrame a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem GenCtxFrame.of_eq {a b : parse.Input} (h : a = b) : GenCtxFrame a b := by
  subst h; exact GenCtxFrame.refl _

private theorem GenCtxFrame.with_terms (a : parse.Input) (t : term.Terms) : GenCtxFrame { a with t } a :=
  GenCtxFrame.refl a

private theorem GenFrame.of_eq {a b : parse.Input} (h : a = b) : GenFrame a b := by
  subst h
  exact GenFrame.refl _

open Lean Elab Tactic Meta in
/-- Close `GenFrame out start` or `GenCtxFrame out start` by chaining the frame facts and input equalities in context.
A structure update of an input that keeps the framed fields steps to the updated input. -/
local elab "chain_gen_frame" : tactic => liftMetaTactic1 fun goal => goal.withContext do
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  let isCtx := ty.isAppOfArity ``GenCtxFrame 2
  unless isCtx || ty.isAppOfArity ``GenFrame 2 do
    throwError "chain_gen_frame: expected a GenFrame or GenCtxFrame goal"
  let frameNm := if isCtx then ``GenCtxFrame else ``GenFrame
  let reflNm := if isCtx then ``GenCtxFrame.refl else ``GenFrame.refl
  let transNm := if isCtx then ``GenCtxFrame.trans else ``GenFrame.trans
  let ofEqNm := if isCtx then ``GenCtxFrame.of_eq else ``GenFrame.of_eq
  let start ← whnfR ty.appArg!
  let mut frames : Array (Expr × Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← instantiateMVars decl.type).consumeMData
    if dty.isAppOfArity frameNm 2 then
      frames := frames.push (← whnfR dty.appFn!.appArg!, ← whnfR dty.appArg!, decl.toExpr)
    else if !isCtx && dty.isAppOfArity ``GenCtxFrame 2 then
      frames := frames.push (← whnfR dty.appFn!.appArg!, ← whnfR dty.appArg!, Expr.proj ``And 0 decl.toExpr)
    else if let some (t, l, r) := dty.eq? then
      if t.isConstOf ``parse.Input then
        let wl ← whnfR l
        let wr ← whnfR r
        frames := frames.push (wl, wr, ← mkAppM ofEqNm #[decl.toExpr])
        frames := frames.push (wr, wl, ← mkAppM ofEqNm #[← mkAppM ``Eq.symm #[decl.toExpr]])
  let updateBase (out : Expr) : MetaM (Option Expr) := do
    unless out.isAppOf ``parse.Input.mk do return none
    for arg in out.getAppArgs do
      let a := arg.consumeMData
      if let .proj ``parse.Input _ b := a then return some b
      if let some fn := a.getAppFn.constName? then
        if let some info ← getProjectionFnInfo? fn then
          if info.ctorName == ``parse.Input.mk && a.getAppNumArgs == info.numParams + 1 then
            return some a.appArg!
    return none
  let rec prove (frames : Array (Expr × Expr × Expr)) (fuel : Nat) (out : Expr) : MetaM (Option Expr) := do
    if ← withReducible (isDefEq out start) then
      return some (← mkAppM reflNm #[out])
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (lhs, rhs, frame) in frames do
        if ← withReducible (isDefEq out lhs) then
          if let some tail ← prove frames fuel rhs then
            return some (← mkAppM transNm #[frame, tail])
      if let some base ← updateBase out then
        let stepTy ← mkAppM frameNm #[out, base]
        if ← isDefEq stepTy (← mkAppM frameNm #[base, base]) then
          if let some tail ← prove frames fuel (← whnfR base) then
            let step ← mkExpectedTypeHint (← mkAppM reflNm #[base]) stepTy
            return some (← mkAppM transNm #[step, tail])
      return none
  let some h ← prove frames (frames.size + 4) (← whnfR ty.appFn!.appArg!) |
    throwError "chain_gen_frame: no chain of frames"
  goal.assign h
  pure none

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

theorem validate_all_outer_eq {inp inp' : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all inp used = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  have validateRules' {n0 : U32}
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

  have validate : ∀ (iter : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
      (input : parse.Input) (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.validate_all_loop0 iter input = Result.ok res → InputOuterEq res.2 input := by
    partial_induct inductive.validate_all_loop0
    intro loop ih iter input res run
    unwind run using [check_dependencies_install_core, validateRules']
    all_goals first
      | (cases Result.ok_injective run; clear_steps
         simp_all only [InputInstallCoreEq, InputOuterEq, litOut, and_self])
      | (have step := ih _ _ _ run; clear_steps
         simp_all only [InputInstallCoreEq, InputOuterEq, litOut, and_self])
  unfold inductive.validate_all at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact validate iter inp (r, inp') h

private theorem nested_auxiliary_name_loop_outer_eq (j : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (out : inductive.Nested × parse.Input × U32),
      inductive.Nested.auxiliary_name_loop self input j = Result.ok out →
      GenCtxFrame out.2.1 input := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih self input out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact GenCtxFrame.refl _)
    | exact (ih _ _ _ h).trans (GenCtxFrame.refl _)

private theorem nested_auxiliary_name_loop_outer_eq' {self : inductive.Nested} {input : parse.Input}
    {j : U32} {out : inductive.Nested × parse.Input × U32}
    (h : inductive.Nested.auxiliary_name_loop self input j = Result.ok out) :
    GenCtxFrame out.2.1 input := by
  exact nested_auxiliary_name_loop_outer_eq j self input out h

private theorem nested_instantiate_params_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {e : U32} {ps : Slice U32} {r0}
    (hi : inductive.Nested.instantiate_params ns s e ps = Result.ok (r0, s')) :
    GenCtxFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter U32) (s0 : parse.Input) (e0 : U32) (out),
      inductive.Nested.instantiate_params_loop it s0 e0 = Result.ok out → GenCtxFrame out.2 s0 := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih it s0 e0 out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenCtxFrame.refl _)
      | exact (ih _ _ _ _ hl).trans (GenCtxFrame.refl _)
  unfold inductive.Nested.instantiate_params at hi
  unwind hi
  exact hLoop _ s e (r0, s') hi

private theorem nested_bind_outer_eq {ns : inductive.Nested} {s s' : parse.Input} {e : U32}
    {b : Bool} {r0}
    (hb : inductive.Nested.bind ns s e b = Result.ok (r0, s')) :
    GenCtxFrame s' s := by
  unfold inductive.Nested.bind at hb
  unwind hb
  cases Result.ok_injective hb; exact GenCtxFrame.refl _

private theorem nested_add_auxiliary_ctor_outer_eq {self : inductive.Nested} {input : parse.Input}
    {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (hc : inductive.Nested.add_auxiliary_ctor self input j aux idx cn us params = Result.ok out) :
    GenCtxFrame out.2.2 input := by
  unfold inductive.Nested.add_auxiliary_ctor at hc
  unwind hc using [nested_instantiate_params_outer_eq, nested_bind_outer_eq]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])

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
      GenCtxFrame (addAuxOut out) input := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih iter self input auxctors out hl
  unwind hl using [nested_add_auxiliary_ctor_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; clear_steps; simp_all only [addAuxOut, GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
    | (have h1 := ih _ _ _ _ _ hl; clear_steps; simp_all only [addAuxOut, GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])

private theorem nested_add_auxiliary_loop_outer_eq' {us params : Slice U32} {j aux : U32}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {self : inductive.Nested} {input : parse.Input} {auxctors : alloc.vec.Vec U32}
    {out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)}
    (hl : inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = Result.ok out) :
    GenCtxFrame (addAuxOut out) input :=
  nested_add_auxiliary_loop_outer_eq us params j aux iter self input auxctors out hl

private theorem nested_add_auxiliary_outer_eq {ns0 ns1 : inductive.Nested} {s0 s1 : parse.Input}
    {j : U32} {us params : Slice U32} {r0 : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ha : inductive.Nested.add_auxiliary ns0 s0 j us params = Result.ok (r0, ns1, s1)) :
    GenCtxFrame s1 s0 := by
  have nameFrame {n : inductive.Nested} {i : parse.Input} {j : U32}
      {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
      (h : inductive.Nested.auxiliary_name n i j = Result.ok out) : GenCtxFrame out.2.2 i := by
    unfold inductive.Nested.auxiliary_name at h
    unwind h using [nested_auxiliary_name_loop_outer_eq']
    all_goals (cases Result.ok_injective h; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
  unfold inductive.Nested.add_auxiliary at ha
  unwind ha using [nameFrame, nested_instantiate_params_outer_eq, nested_bind_outer_eq,
    nested_add_auxiliary_loop_outer_eq']
  all_goals (cases Result.ok_injective ha; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, addAuxOut, and_self])

private theorem replace_uncached_loop_outer_eq (e f n : U32) (empty : Bool) (np : Usize) (f1 n1 : U32)
    (empty1 : Bool) (np1 : Usize) (args : small_args.Arguments) (d : alloc.sync.Arc env.Decl)
    (all : alloc.vec.Vec U32) (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32)
    (b b1 : Bool) (i4 : Usize) (i5 i6 : U32) (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input),
      inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = Result.ok out →
      GenCtxFrame out.2.2 input := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self input result atIndex out h
  unwind h using [nested_add_auxiliary_outer_eq]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
    | (have step := ih _ _ _ _ _ h; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])

private theorem replace_uncached_loop_outer_eq' {self : inductive.Nested} {input : parse.Input}
    {e f n : U32} {empty : Bool} {np : Usize} {f1 n1 : U32} {empty1 : Bool} {np1 : Usize}
    {args : small_args.Arguments} {d : alloc.sync.Arc env.Decl} {all : alloc.vec.Vec U32} {i : U32}
    {v : alloc.vec.Vec U32} {i1 : U32} {i2 i3 : Usize} {v1 : alloc.vec.Vec U32} {b b1 : Bool} {i4 : Usize}
    {i5 i6 : U32} {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (h : inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = Result.ok out) :
    GenCtxFrame out.2.2 input := by
  exact replace_uncached_loop_outer_eq e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
    b b1 i4 i5 i6 b2 b3 o us nested self input result «at» out h

private theorem nested_new_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {r0} {c c' : nbe.Store}
    (hn : inductive.Nested.new s c is0 cs0 = Result.ok (r0, s', c')) :
    GenCtxFrame s' s := by
  unfold inductive.Nested.new inductive.Nested.new_inner at hn
  unwind hn
  all_goals (cases Result.ok_injective hn; exact GenCtxFrame.refl _)

open Lean Elab Tactic Meta in
/-- Record frame facts for the recursive calls exposed by `unwind`. -/
local elab "recursive_frames " fn:ident ih:ident : tactic => withMainContext do
  let function ← getLocalDeclFromUserName fn.getId
  let inductionHypothesis ← getLocalDeclFromUserName ih.getId
  for decl in (← getLCtx) do
    if let some (_, lhs, rhs) := decl.type.eq? then
      if lhs.getAppFn == function.toExpr && rhs.isAppOf ``Result.ok then
        let args := lhs.getAppArgs.push rhs.appArg!
        let frame := mkAppN inductionHypothesis.toExpr (args.push decl.toExpr)
        let frameType ← inferType frame
        let frameName ← mkFreshUserName (Name.mkSimple "frame")
        liftMetaTactic1 fun goal => do
          let (_, goal) ← (← goal.assert frameName frameType frame).intro1P
          return goal

private theorem nested_replace_outer_eq {ns ns' : inductive.Nested} {s s' : parse.Input}
    {e : U32} {r0}
    (hr : inductive.Nested.replace ns s e = Result.ok (r0, ns', s')) :
    GenCtxFrame s' s := by
  let P (f : inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) : Prop :=
    ∀ n i e out, f n i e = Result.ok out → GenCtxFrame out.2.2 i
  have preserve : P inductive.Nested.replace := by
    apply inductive.Nested.replace.fixpoint_induct P P
    · unfold P
      admissible_ok_imp
    · unfold P
      admissible_ok_imp
    · intro replace ih n i e out h
      unwind h
      all_goals recursive_frames replace ih
      all_goals (cases Result.ok_injective h; chain_gen_frame)
    · intro replace ih n i e out h
      unwind h using [replace_uncached_loop_outer_eq']
      all_goals recursive_frames replace ih
      all_goals first
        | (simp at h; done)
        | (have frame := replace_uncached_loop_outer_eq' h; chain_gen_frame)
        | (cases Result.ok_injective h; chain_gen_frame)
  exact preserve ns s e (r0, ns', s') hr

private theorem nested_replace_ctors_outer_eq {ns ns' : inductive.Nested} {s s' : parse.Input} {r0}
    (hr : inductive.Nested.replace_ctors ns s = Result.ok (r0, ns', s')) :
    GenCtxFrame s' s := by
  have hLoop : ∀ (ns : inductive.Nested) (s : parse.Input) (idx : Usize) (out),
      inductive.Nested.replace_ctors_loop ns s idx = Result.ok out → GenCtxFrame out.2.2 s := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih ns s idx out hl
    unwind hl using [nested_instantiate_params_outer_eq, nested_replace_outer_eq, nested_bind_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
  exact hLoop ns s 0#usize (r0, ns', s') hr

private theorem nested_recursor_names_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {rn : Slice U32} {r0}
    (hr : inductive.Nested.recursor_names ns s is0 rn = Result.ok (r0, s')) :
    GenCtxFrame s' s := by
  have hLoop : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (s : parse.Input) (v1 : alloc.vec.Vec U32) (v2 : alloc.vec.Vec (U32 × U32)) (out),
      inductive.Nested.recursor_names_loop is0 it ns s v1 v2 = Result.ok out → GenCtxFrame out.2 s := by
    partial_induct inductive.Nested.recursor_names_loop
    intro loop ih it s v1 v2 out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenCtxFrame.refl _)
      | exact (ih _ _ _ _ _ hl).trans (GenCtxFrame.refl _)
  unfold inductive.Nested.recursor_names at hr
  unwind hr
  exact hLoop _ s _ _ (r0, s') hr

private theorem insert_gen_frame {i i' : parse.Input} {d : env.Decl} {r}
    (h : parse.Input.insert_decl i d = Result.ok (r, i')) : GenFrame i' i ∧ BlockExtraFields i' i := by
  rw [(insert_decl_frame h).1]
  exact ⟨GenFrame.refl _, BlockExtraFields.refl _⟩

private theorem declare_inductives_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {rec : Bool} {res0 : U32} {ils : Slice U32} {r0}
    (hd : inductive.declare_inductives s is0 rec res0 ils = Result.ok (r0, s')) :
    GenFrame s' s ∧ BlockExtraFields s' s := by
  have loopFrame (names : alloc.vec.Vec U32) : ∀ iter i r,
      inductive.declare_inductives_loop is0 iter i rec res0 names = Result.ok r →
      GenFrame r.2 i ∧ BlockExtraFields r.2 i := by
    partial_induct inductive.declare_inductives_loop
    intro loop ih iter i r h
    unwind h using [insert_gen_frame]
    all_goals first
      | (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
      | (have h1 := ih _ _ _ h; have h2 := insert_gen_frame ‹_›; exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩)
  unfold inductive.declare_inductives at hd
  unwind hd
  exact loopFrame _ _ s (r0, s') hd

/-- Provisional former installation writes the environment over the fixed
module view. The generated loop puts rows without invoking view naming. -/
theorem declare_checked_inductives_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {names : Slice U32} {rec : Bool} {res0 : U32} {ils : Slice U32} {r0}
    (hd : inductive.declare_checked_inductives s is0 cs0 names rec res0 ils = Result.ok (r0, s')) :
    GenFrame s' s := by
  have checkedLoop (inds : Slice inductive.Ind) (cs : Slice inductive.Ctor) (names : Slice U32) :
      ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind)
        (core.slice.iter.Iter U32)) (i : parse.Input) (rec : Bool) (res : U32) out,
      inductive.declare_checked_inductives_loop inds cs names iter i rec res = Result.ok out →
        GenFrame (litOut out) i := by
    partial_induct inductive.declare_checked_inductives_loop
    intro loop ih iter i rec res out h
    unwind h using [insert_gen_frame]
    all_goals first
      | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, GenFrame, InputOuterEq, DepFields, and_self])
      | exact (ih _ _ _ _ _ h).trans (insert_gen_frame ‹_›).1
  have checked {i i' : parse.Input} {inds : Slice inductive.Ind}
      {cs : Slice inductive.Ctor} {names : Slice U32} {rec : Bool} {res : U32} {ls : Slice U32} {r}
      (h : inductive.declare_checked_inductives i inds cs names rec res ls = Result.ok (r, i')) :
      GenFrame i' i := by
    unfold inductive.declare_checked_inductives at h
    have checkedStep {iter sum}
        (h : inductive.declare_checked_inductives_loop inds cs names iter i rec res = Result.ok sum) :
        GenFrame (litOut sum) i := checkedLoop _ _ _ _ _ _ _ _ h
    unwind h using [checkedStep]
    all_goals (cases Result.ok_injective h; clear_steps; simp_all only [litOut, GenFrame, InputOuterEq, DepFields, and_self])
  exact checked hd

/-- Constructor installation writes the same provisional environment with
the routing and visibility fields in force at entry. -/
theorem declare_constructors_outer_eq {s s' : parse.Input} {cs0 : Slice inductive.Ctor}
    {np : Usize} {r0}
    (hd : inductive.declare_constructors s cs0 np = Result.ok (r0, s')) :
    GenFrame s' s := by
  have ctorLoop (np : Usize) : ∀ (iter : core.slice.iter.Iter inductive.Ctor) (i : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter i np = Result.ok res → GenFrame res.2 i := by
    partial_induct inductive.declare_constructors_loop
    intro loop ih iter i res h
    unwind h using [insert_gen_frame]
    all_goals first
      | (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | exact (ih _ _ _ h).trans (insert_gen_frame ‹_›).1
  have ctors {i i' : parse.Input} {cs : Slice inductive.Ctor} {np : Usize} {r}
      (h : inductive.declare_constructors i cs np = Result.ok (r, i')) : GenFrame i' i := by
    unfold inductive.declare_constructors at h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    exact ctorLoop np iter i (r, i') h
  exact ctors hd

private theorem inductive_declare_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0}
    (hd : inductive.declare s ds = Result.ok (r0, s')) :
    GenFrame s' s := by
  have declareLoop : ∀ (iter : core.slice.iter.Iter env.Decl) (i : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter i = Result.ok res → GenFrame res.2 i := by
    partial_induct inductive.declare_loop
    intro loop ih iter i res h
    unwind h using [insert_gen_frame]
    all_goals first
      | (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | exact (ih _ _ _ h).trans (insert_gen_frame ‹_›).1
  have declare {i i' : parse.Input} {ds : Slice env.Decl} {r}
      (h : inductive.declare i ds = Result.ok (r, i')) : GenFrame i' i := by
    unfold inductive.declare at h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    exact declareLoop iter i (r, i') h
  exact declare hd

private theorem check_restored_outer_eq {s s' : parse.Input} {d : env.Decl} {r0} {c c' : nbe.Store}
    (hc : inductive.check_restored s c d = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  unfold inductive.check_restored at hc
  unwind hc
  cases Result.ok_injective hc; exact GenFrame.refl _

private theorem check_all_restored_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0} {c c' : nbe.Store}
    (hc : inductive.check_all_restored s c ds = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  have loopFrame : ∀ iter i c res,
      inductive.check_all_restored_loop iter i c = Result.ok res → GenFrame res.2.1 i := by
    partial_induct inductive.check_all_restored_loop
    intro loop ih iter i c res h
    unwind h using [check_restored_outer_eq]
    all_goals first
      | (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | exact (ih _ _ _ _ h).trans (check_restored_outer_eq ‹_›)
  unfold inductive.check_all_restored at hc
  obtain ⟨iter, _, hc⟩ := bind_eq_ok hc
  exact loopFrame iter s c (r0, s', c') hc

private theorem check_recursor_rules_outer_eq {s s' : parse.Input} {d : env.Decl} {r0} {c c' : nbe.Store}
    (hc : inductive.check_recursor_rules s c d = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  unfold inductive.check_recursor_rules at hc
  unwind hc
  cases Result.ok_injective hc
  exact GenFrame.refl _

private theorem check_computation_rules_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0} {c c' : nbe.Store}
    (hc : inductive.check_computation_rules s c ds = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  have ruleLoop : ∀ (iter : core.slice.iter.Iter env.Decl) (i : parse.Input) (a : nbe.Store)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store),
      inductive.check_computation_rules_loop iter i a = Result.ok r → GenFrame r.2.1 i := by
    partial_induct inductive.check_computation_rules_loop
    intro loop ih iter i a r h
    unwind h using [check_recursor_rules_outer_eq]
    all_goals first
      | (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | exact (ih _ _ _ _ h).trans (check_recursor_rules_outer_eq ‹_›)
  have rules {i i' : parse.Input} {ds : Slice env.Decl} {a b : nbe.Store} {r}
      (h : inductive.check_computation_rules i a ds = Result.ok (r, i', b)) : GenFrame i' i := by
    unfold inductive.check_computation_rules at h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    exact ruleLoop iter i a (r, i', b) h
  exact rules hc

private theorem inductive_replace_outer_eq {s s' : parse.Input} {d : env.Decl}
    (hr : inductive.replace s d = Result.ok s') :
    GenFrame s' s := by
  unfold inductive.replace at hr
  unwind hr
  cases Result.ok_injective hr; exact GenFrame.refl _

private theorem install_rules_loop_outer_eq :
    ∀ (it : core.slice.iter.Iter env.Decl) (s s' : parse.Input),
      inductive.install_rules_loop it s = Result.ok s' → GenFrame s' s := by
  partial_induct inductive.install_rules_loop
  intro loop ih it s s' hl
  unwind hl using [inductive_replace_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; exact GenFrame.refl _)
    | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem install_rules_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {c c' : nbe.Store}
    (hi : inductive.install_rules s c ds = Result.ok (s', c')) :
    GenFrame s' s := by
  unfold inductive.install_rules at hi
  obtain ⟨iter, _, hi⟩ := bind_eq_ok hi
  obtain ⟨_, replaced, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  exact install_rules_loop_outer_eq iter s _ replaced

/-- The installation tail of `inductive::generate_inner`: declare, check the computation rules, install them. -/
private theorem generate_inner_tail_outer_eq {inp s' : parse.Input} {checks4 c' : nbe.Store}
    {val3 : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result1 : U32} {index_levels : alloc.vec.Vec U32}
    {r0 : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (h : (do
      let v4 ← inductive.without_rules (alloc.vec.Vec.deref val3)
      let (r3, input3) ← inductive.declare inp (alloc.vec.Vec.deref v4)
      match r3 with
      | core.result.Result.Ok _ =>
        let (r4, input4, checks5) ← inductive.check_computation_rules input3 checks4 (alloc.vec.Vec.deref val3)
        match r4 with
        | core.result.Result.Ok _ =>
          let (input5, checks6) ← inductive.install_rules input4 checks5 (alloc.vec.Vec.deref val3)
          Result.ok (core.result.Result.Ok (val3, recursive, reflexive, result1, index_levels), input5, checks6)
        | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, input4, checks5)
      | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, input3, checks4)) =
        Result.ok (r0, s', c')) :
    GenFrame s' inp := by
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨d4, input3⟩, hd4, h⟩ := bind_eq_ok h
  have f3 := inductive_declare_outer_eq hd4
  cases d4 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f3
  | Ok _ =>
  obtain ⟨⟨cr, input4, _⟩, hcr, h⟩ := bind_eq_ok h
  have f4 := (check_computation_rules_outer_eq hcr).trans f3
  cases cr with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f4
  | Ok _ =>
    obtain ⟨⟨_, _⟩, hlast, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact (install_rules_outer_eq hlast).trans f4

theorem generate_inner_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {rn : Slice U32} {r0} {c c' : nbe.Store}
    (hg : inductive.generate_inner s c is0 cs0 rn = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  unfold inductive.generate_inner at hg
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default, check.Checker.into_parts, nbe.Engine.into_parts] at hg
  iterate 11 obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨r1, _, _⟩, -, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  cases r1 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hg)).2).1
    exact GenFrame.refl _
  | Ok _ =>
  obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨d2, input1⟩, hd2, hg⟩ := bind_eq_ok hg
  have f1 := declare_checked_inductives_outer_eq hd2
  clear hd2
  cases d2 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hg)).2).1
    exact f1
  | Ok _ =>
  iterate 5 obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨r2, _⟩, -, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  cases r2 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hg)).2).1
    exact f1
  | Ok _ =>
  obtain ⟨⟨d3, input2⟩, hd3, hg⟩ := bind_eq_ok hg
  have f2 := (declare_constructors_outer_eq hd3).trans f1
  clear hd3 f1
  cases d3 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hg)).2).1
    exact f2
  | Ok _ =>
  iterate 5 obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨r3, _⟩, -, hg⟩ := bind_eq_ok hg
  obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  cases r3 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hg)).2).1
    exact f2
  | Ok _ =>
  iterate 7 obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨r4, _⟩, -, hg⟩ := bind_eq_ok hg
  cases r4 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hg)).2).1
    exact f2
  | Ok _ =>
  iterate 2 obtain ⟨_, -, hg⟩ := bind_eq_ok hg
  obtain ⟨dep, -, hg⟩ := bind_eq_ok hg
  cases dep with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hg)).2).1
    exact f2
  | Ok _ =>
    exact (generate_inner_tail_outer_eq hg).trans f2

private theorem nested_check_original_ctors_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {cs0 : Slice inductive.Ctor} {res0 : U32} {r0} {c c' : nbe.Store}
    (hc : inductive.Nested.check_original_ctors ns s c is0 cs0 res0 = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  unfold inductive.Nested.check_original_ctors at hc
  unwind hc
  all_goals (cases Result.ok_injective hc; exact GenFrame.refl _)

private theorem nested_check_occurrences_outer_eq {ns : inductive.Nested} {s s' : parse.Input} {r0} {c c' : nbe.Store}
    (hc : inductive.Nested.check_occurrences ns s c = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  have loopInput {checks ctx cc s0 s1 s2 e c0 s3 s4 s5 e1 c1} :
      ∀ i ck iter res,
        inductive.Nested.check_occurrences_loop ns i checks ctx ck iter cc s0 s1 s2 e c0 s3 s4 s5 e1 c1
          = Result.ok res → res.1 = i := by
    partial_induct inductive.Nested.check_occurrences_loop
    intro loop ih i ck iter res h
    unwind h
    all_goals first
      | (cases Result.ok_injective h; rfl)
      | exact ih _ _ _ _ h
  have loopStep {i checks ctx ck iter cc s0 s1 s2 e c0 s3 s4 s5 e1 c1 res}
      (h : inductive.Nested.check_occurrences_loop ns i checks ctx ck iter cc s0 s1 s2 e c0 s3 s4 s5 e1 c1
        = Result.ok res) : res.1 = i := loopInput i ck iter res h
  unfold inductive.Nested.check_occurrences at hc
  unwind hc using [loopStep]
  cases Result.ok_injective hc
  clear_steps
  simp_all only [GenFrame, InputOuterEq, DepFields, and_self]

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

/-- `restore_all`'s loop keeps the generator frame. -/
private abbrev RestoreAllLoopFrame (f : core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 →
    Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)) : Prop :=
  ∀ it n i es out, f it n i es = Result.ok out → GenCtxFrame out.2 i

/-- `restore` keeps the generator frame. -/
private abbrev RestoreFrame (f : inductive.Nested → parse.Input → U32 →
    Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)) : Prop :=
  ∀ n i e out, f n i e = Result.ok out → GenCtxFrame out.2 i

/-- `restore_all` keeps the generator frame. -/
private abbrev RestoreAllFrame (f : inductive.Nested → parse.Input → Slice U32 →
    Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)) : Prop :=
  ∀ n i es out, f n i es = Result.ok out → GenCtxFrame out.2 i

/-- `restore`'s template loop keeps the generator frame. -/
private abbrev RestoreLoopFrame (f : inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments →
    U32 → Bool → U32 → Bool → U32 → U32 → U32 → U32 → Slice U32 → Slice U32 → core.slice.iter.Iter U32 →
    Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)) : Prop :=
  ∀ n i e f0 args a b c d aux nf tm tm' us ps it out,
    f n i e f0 args a b c d aux nf tm tm' us ps it = Result.ok out → GenCtxFrame out.2 i

open Lean Elab Term Meta in
/-- The premise at position `i` (from zero) of the partially applied induction principle `c`. -/
local elab "induct_premise% " c:term:max i:num : term => do
  let e ← elabTerm c none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars (← inferType (← instantiateMVars e))
  forallBoundedTelescope ty (some (i.getNat + 1)) fun xs _ => do
    let some x := xs[i.getNat]? | throwError "induct_premise%: no premise {i.getNat}"
    let p ← instantiateMVars (← inferType x)
    if p.hasAnyFVar (fun id => xs.any (·.fvarId! == id)) then
      throwError "induct_premise%: the premise depends on earlier premises"
    return p

private theorem nested_restore_all_loop_frame (rm : Slice (U32 × U32)) :
    induct_premise% (inductive.Nested.restore.fixpoint_induct rm RestoreAllLoopFrame RestoreFrame RestoreAllFrame
      RestoreLoopFrame) 4 := by
  intro allLoop restore allFrame restoreFrame it n i es out h
  unwind h
  all_goals recursive_frames restore restoreFrame
  all_goals first
    | (have frame := allFrame _ _ _ _ _ h; chain_gen_frame)
    | (cases Result.ok_injective h; chain_gen_frame)


/-- A node of two restored children keeps the generator frame. -/
private theorem restore_pair_frame
    {restore : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)}
    (hr : RestoreFrame restore) (mk : U32 → U32 → expr_ast.Node)
    {nst : inductive.Nested} {inp inp' : parse.Input} {a b : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : (do
      let (r, input1) ← restore nst inp a
      match r with
      | core.result.Result.Ok val =>
        let (r1, input2) ← restore nst input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i2, t1) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i2, { input2 with t := t1 })
        | core.result.Result.Err _ => Result.ok (r1, input2)
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok (r, inp')) :
    GenCtxFrame inp' inp := by
  obtain ⟨⟨r1, inp1⟩, h1, h⟩ := bind_eq_ok h
  have f1 : GenCtxFrame inp1 inp := hr _ _ _ _ h1
  cases r1 with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact f1
  | Ok _ =>
    obtain ⟨⟨r2, inp2⟩, h2, h⟩ := bind_eq_ok h
    have f2 : GenCtxFrame inp2 inp := (hr _ _ _ _ h2).trans f1
    cases r2 with
    | Err _ =>
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact f2
    | Ok _ =>
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact (GenCtxFrame.with_terms _ _).trans f2

/-- A `let` node of three restored children keeps the generator frame. -/
private theorem restore_let_frame
    {restore : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)}
    (hr : RestoreFrame restore)
    {nst : inductive.Nested} {inp inp' : parse.Input} {a b c : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : (do
      let (r, input1) ← restore nst inp a
      match r with
      | core.result.Result.Ok val =>
        let (r1, input2) ← restore nst input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (r2, input3) ← restore nst input2 c
          match r2 with
          | core.result.Result.Ok val2 =>
            let (i, t1) ← term.Terms.node input3.t (expr_ast.Node.Let val val1 val2)
            Result.ok (core.result.Result.Ok i, { input3 with t := t1 })
          | core.result.Result.Err _ => Result.ok (r2, input3)
        | core.result.Result.Err _ => Result.ok (r1, input2)
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok (r, inp')) :
    GenCtxFrame inp' inp := by
  obtain ⟨⟨r1, inp1⟩, h1, h⟩ := bind_eq_ok h
  have f1 : GenCtxFrame inp1 inp := hr _ _ _ _ h1
  cases r1 with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact f1
  | Ok _ =>
    obtain ⟨⟨r2, inp2⟩, h2, h⟩ := bind_eq_ok h
    have f2 : GenCtxFrame inp2 inp := (hr _ _ _ _ h2).trans f1
    cases r2 with
    | Err _ =>
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact f2
    | Ok _ =>
      obtain ⟨⟨r3, inp3⟩, h3, h⟩ := bind_eq_ok h
      have f3 : GenCtxFrame inp3 inp := (hr _ _ _ _ h3).trans f2
      cases r3 with
      | Err _ =>
        cases (Prod.mk.inj (Result.ok_injective h)).2
        exact f3
      | Ok _ =>
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        exact (GenCtxFrame.with_terms _ _).trans f3

/-- A projection node of a restored child keeps the generator frame. -/
private theorem restore_proj_frame
    {restore : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)}
    (hr : RestoreFrame restore)
    {nst : inductive.Nested} {inp inp' : parse.Input} {n1 i a : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : (do
      let (r, input1) ← restore nst inp a
      match r with
      | core.result.Result.Ok val =>
        let (i1, t1) ← term.Terms.node input1.t (expr_ast.Node.Proj n1 i val)
        Result.ok (core.result.Result.Ok i1, { input1 with t := t1 })
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok (r, inp')) :
    GenCtxFrame inp' inp := by
  obtain ⟨⟨r1, inp1⟩, h1, h⟩ := bind_eq_ok h
  have f1 : GenCtxFrame inp1 inp := hr _ _ _ _ h1
  cases r1 with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact f1
  | Ok _ =>
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact (GenCtxFrame.with_terms _ _).trans f1

private theorem nested_restore_one_frame (rm : Slice (U32 × U32)) :
    induct_premise% (inductive.Nested.restore.fixpoint_induct rm RestoreAllLoopFrame RestoreFrame RestoreAllFrame
      RestoreLoopFrame) 5 := by
  intro restore restoreAll restoreLoop oneFrame allFrame loopFrame n i e out h
  obtain ⟨r, o⟩ := out
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have key : (∃ t, s1 = .inl (n, t)) ∨ (∃ r1 inp1, s1 = .inr (r1, inp1) ∧ GenCtxFrame inp1 i) := by
    clear h
    rename_i nv
    cases nv
    case Const =>
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨o, _⟩, -, hs1⟩ := bind_eq_ok hs1
      cases o with
      | some _ =>
        iterate 4 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨r1, input1⟩, ha, hs1⟩ := bind_eq_ok hs1
        have fa := (allFrame _ _ _ _ ha).trans (GenCtxFrame.with_terms _ _)
        cases r1 with
        | Err _ => exact .inr ⟨_, _, (Result.ok_injective hs1).symm, fa⟩
        | Ok _ =>
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          exact .inr ⟨_, _, (Result.ok_injective hs1).symm, (GenCtxFrame.with_terms _ _).trans fa⟩
      | none =>
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨o1, _⟩, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
        have key3 : (∃ x, s3 = .inl x) ∨ (∃ e2, s3 = .inr (.Err e2, i)) := by
          clear hs1
          cases o1 with
          | some _ => exact .inl ⟨_, (Result.ok_injective hs3).symm⟩
          | none =>
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨o2, _⟩, -, hs3⟩ := bind_eq_ok hs3
            cases o2 with
            | none => exact .inl ⟨_, (Result.ok_injective hs3).symm⟩
            | some _ =>
              iterate 2 obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
              obtain ⟨r3, -, hs3⟩ := bind_eq_ok hs3
              cases r3 with
              | Err _ =>
                obtain ⟨e2, -, hs3⟩ := bind_eq_ok hs3
                exact .inr ⟨e2, (Result.ok_injective hs3).symm⟩
              | Ok _ =>
                iterate 3 obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
                rename_i nv1
                cases nv1
                case Const =>
                  iterate 5 obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
                  exact .inl ⟨_, (Result.ok_injective hs3).symm⟩
                all_goals exact (vis_not_ok hs3).elim
        clear hs3
        rcases key3 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        swap
        · exact .inr ⟨_, _, (Result.ok_injective hs1).symm, GenCtxFrame.refl _⟩
        rcases Layered.Terms.ite_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
        swap
        · exact .inl ⟨_, (Result.ok_injective hs1).symm⟩
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        rcases Layered.Terms.ite_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
        · iterate 2 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          rcases Layered.Terms.ite_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩ <;>
          · iterate 5 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            exact .inr ⟨_, _, (Result.ok_injective hs1).symm, GenCtxFrame.with_terms _ _⟩
        · obtain ⟨⟨_, input1⟩, hb, hs1⟩ := bind_eq_ok hs1
          have fb := nested_bind_outer_eq hb
          iterate 3 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, hl, hs1⟩ := bind_eq_ok hs1
          exact .inr ⟨_, _, (Result.ok_injective hs1).symm,
            ((loopFrame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl).trans fb).trans (GenCtxFrame.with_terms _ _)⟩
    all_goals exact .inl ⟨_, (Result.ok_injective hs1).symm⟩
  clear hs1
  rcases key with ⟨t, rfl⟩ | ⟨r1, inp1, rfl, fr⟩
  swap
  · cases Result.ok_injective h
    exact fr
  iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
  rename_i nv
  cases nv
  case App => exact (restore_pair_frame oneFrame .App h).trans (GenCtxFrame.with_terms _ _)
  case Lam => exact (restore_pair_frame oneFrame .Lam h).trans (GenCtxFrame.with_terms _ _)
  case Pi => exact (restore_pair_frame oneFrame .Pi h).trans (GenCtxFrame.with_terms _ _)
  case Let => exact (restore_let_frame oneFrame h).trans (GenCtxFrame.with_terms _ _)
  case Proj => exact (restore_proj_frame oneFrame h).trans (GenCtxFrame.with_terms _ _)
  all_goals
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact GenCtxFrame.with_terms _ _

private theorem nested_restore_loop_frame (rm : Slice (U32 × U32)) :
    induct_premise% (inductive.Nested.restore.fixpoint_induct rm RestoreAllLoopFrame RestoreFrame RestoreAllFrame
      RestoreLoopFrame) 7 := by
  intro restore restoreAll restoreLoop oneFrame allFrame loopFrame n i x f args a b c d aux nf tm tm' us ps it out h
  unwind h
  all_goals recursive_frames restore oneFrame
  all_goals recursive_frames restoreAll allFrame
  all_goals first
    | (have frame := loopFrame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; chain_gen_frame)
    | (cases Result.ok_injective h; chain_gen_frame)

private theorem nested_restore_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {e : U32} {rm : Slice (U32 × U32)} {r0}
    (hr : inductive.Nested.restore ns s e rm = Result.ok (r0, s')) :
    GenCtxFrame s' s := by
  have preserve : RestoreFrame (fun n i x => inductive.Nested.restore n i x rm) := by
    apply inductive.Nested.restore.fixpoint_induct rm RestoreAllLoopFrame RestoreFrame RestoreAllFrame RestoreLoopFrame
    · unfold RestoreAllLoopFrame; admissible_ok_imp
    · unfold RestoreFrame; admissible_ok_imp
    · unfold RestoreAllFrame; admissible_ok_imp
    · unfold RestoreLoopFrame; admissible_ok_imp
    · exact nested_restore_all_loop_frame rm
    · exact nested_restore_one_frame rm
    · intro allLoop loopFrame n i es out h
      unwind h
      exact loopFrame _ _ _ _ _ h
    · exact nested_restore_loop_frame rm
  exact preserve ns s e (r0, s') hr

private theorem nested_restore_binders_outer_eq {n0 : inductive.Nested} {s0 s1 : parse.Input}
    {e0 : U32} {rm : Slice (U32 × U32)} {r1}
    (hb : inductive.Nested.restore_binders n0 s0 e0 rm = Result.ok (r1, s1)) :
    GenCtxFrame s1 s0 := by
  have hBindLoop : ∀ (lam : Bool) (it : core.slice.iter.Iter U32) (s : parse.Input) (e : U32) (out),
      inductive.Nested.restore_binders_loop rm it n0 s e lam = Result.ok out → GenCtxFrame out.2 s := by
    intro lam
    partial_induct inductive.Nested.restore_binders_loop
    intro loop ih it s e out hl
    unwind hl using [nested_restore_outer_eq, nested_bind_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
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
    GenCtxFrame (rrOut out) s0 := by
  have hL : ∀ (it : alloc.vec.into_iter.IntoIter env.Rule)
      (s : parse.Input) (rs : alloc.vec.Vec env.Rule) (out),
      inductive.Nested.restore_recursor_loop rm it n0 s rs = Result.ok out →
      GenCtxFrame (rrOut out) s := by
    partial_induct inductive.Nested.restore_recursor_loop
    intro loop ih it s rs out h0
    unwind h0 using [nested_restore_binders_outer_eq]
    all_goals first
      | (cases Result.ok_injective h0; clear_steps; simp_all only [rrOut, GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
      | (have h1 := ih _ _ _ _ h0; clear_steps; simp_all only [rrOut, GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
  exact hL it s0 rs out hl

private theorem nested_restore_recursor_outer_eq {n0 : inductive.Nested} {s0 s1 : parse.Input}
    {d : env.Decl} {rm : Slice (U32 × U32)} {r1}
    (h1 : inductive.Nested.restore_recursor n0 s0 d rm = Result.ok (r1, s1)) :
    GenCtxFrame s1 s0 := by
  unfold inductive.Nested.restore_recursor at h1
  unwind h1 using [nested_restore_binders_outer_eq, nested_restore_recursor_loop_outer_eq]
  all_goals first
    | (simp at h1; done)
    | (cases Result.ok_injective h1; clear_steps; simp_all only [rrOut, GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])

private theorem nested_restore_recursors_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {gen : alloc.vec.Vec env.Decl} {rm : Slice (U32 × U32)} {r0}
    (hrr : inductive.Nested.restore_recursors ns s gen rm = Result.ok (r0, s')) :
    GenCtxFrame s' s := by
  have hRestAll : ∀ (it : alloc.vec.into_iter.IntoIter env.Decl)
      (s0 : parse.Input) (rs : alloc.vec.Vec env.Decl) (out),
      inductive.Nested.restore_recursors_loop rm it ns s0 rs = Result.ok out → GenCtxFrame out.2 s0 := by
    partial_induct inductive.Nested.restore_recursors_loop
    intro loop ih it s0 rs out hl
    unwind hl using [nested_restore_recursor_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
  unfold inductive.Nested.restore_recursors at hrr
  unwind hrr
  exact hRestAll _ s _ (r0, s') hrr

private theorem generate_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {rn : Slice U32} {r0} {c c' : nbe.Store}
    (hg : inductive.generate s c is0 cs0 rn = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  unfold inductive.generate at hg
  unwind hg using [generate_inner_outer_eq]
  cases Result.ok_injective hg
  assumption

private theorem generate_nested_aux_outer_eq {s0 s1 : parse.Input} {ns : inductive.Nested}
    {is0 : Slice inductive.Ind} {cs0 : Slice inductive.Ctor}
    {rn : alloc.vec.Vec U32} {rm : alloc.vec.Vec (U32 × U32)} {r0} {c : nbe.Store}
    {f' : inductive.generate_nested.closure_1}
    (hw : parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s0 (c, ns, is0, cs0, rn, rm) = Result.ok (r0, s1, f')) :
    GenFrame s1 s0 := by
  have auxiliary {i o a b n inds ctors recnames recmap r}
      (h : inductive.generate_auxiliary i a n inds ctors recnames recmap = Result.ok (r, o, b)) :
      GenFrame o i := by
    unfold inductive.generate_auxiliary at h
    unwind h using [generate_outer_eq, nested_check_container_levels_outer_eq, nested_restore_recursors_outer_eq]
    all_goals (cases Result.ok_injective h; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
  have refresh {i o force} (h : parse.views.Input.refresh_context i force = Result.ok o) : GenFrame o i := by
    rw [(refresh_context_progress h).1]
    exact GenFrame.refl _
  erw [parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_def] at hw
  obtain ⟨⟨saved, envSaved⟩, _, hw⟩ := bind_eq_ok hw
  obtain ⟨⟨r, mid, c0⟩, guarded, hw⟩ := bind_eq_ok hw
  have midFrame : GenFrame mid s0 := by
    erw [parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_def] at guarded
    simp only [core.mem.replace] at guarded
    obtain ⟨⟨_, returned, _⟩, called, guarded⟩ := bind_eq_ok guarded
    erw [inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once.eq_def] at called
    dsimp only at called
    obtain ⟨⟨_, _, _⟩, generated, called⟩ := bind_eq_ok called
    have frame := auxiliary generated
    rcases returned with ⟨_, _, _, _, _, _⟩
    cases Result.ok_injective called
    cases Result.ok_injective guarded
    clear_steps
    simp_all only [GenFrame, InputOuterEq, DepFields, and_self]
  rcases c0 with ⟨_, _, _, _, _, _⟩
  cases r with
  | Ok _ =>
    obtain ⟨_, _, hw⟩ := bind_eq_ok hw
    obtain ⟨_, refreshed, hw⟩ := bind_eq_ok hw
    cases Result.ok_injective hw
    exact (refresh refreshed).trans midFrame
  | Err _ =>
    obtain ⟨_, _, hw⟩ := bind_eq_ok hw
    cases Result.ok_injective hw
    exact midFrame

private abbrev ZeroRankTargets := std.collections.hash.map.HashMap U32 U32
  rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev ZeroRankFamilies := alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor)

private theorem zero_rank_template_outer_eq {i o a b inds ctors skip r}
    (h : inductive.Nested.new_template i a inds ctors skip = Result.ok (r, o, b)) :
    GenCtxFrame o i := by
  unfold inductive.Nested.new_template inductive.Nested.new_inner at h
  unwind h
  all_goals (cases Result.ok_injective h; exact GenCtxFrame.refl _)

private abbrev zeroRankFindInput (out : _root_.Sum (ZeroRankFamilies × parse.Input × ZeroRankTargets)
    (core.result.Result ZeroRankFamilies (error_ast.Error error.Diagnostic) × parse.Input × ZeroRankTargets)) :
    parse.Input := match out with
  | .inl (_, input, _) | .inr (_, input, _) => input

private theorem zero_rank_find_outer_eq {all aux us ps k_np inds ctors}
    (n : inductive.Nested) :
    ∀ it input target store template found out,
      inductive.Nested.zero_rank_nested_family_loop0_loop0 all aux us ps it n input k_np target inds ctors
        store template found = Result.ok out → GenCtxFrame (zeroRankFindInput out) input := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop0
  intro loop ih it input target store template found out h
  unwind h using [nested_bind_outer_eq, nested_instantiate_params_outer_eq]
  all_goals first
    | (have frame := ih _ _ _ _ _ _ _ h; clear_steps; simp_all only [GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])
    | (cases Result.ok_injective h; clear_steps; simp_all only [zeroRankFindInput, GenCtxFrame, GenFrame, InputOuterEq, DepFields, BlockExtraFields, and_self])

private abbrev zeroRankCtorInput (out : _root_.Sum
    (parse.Input × alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor)
    (core.result.Result ZeroRankFamilies (error_ast.Error error.Diagnostic) × parse.Input)) :
    parse.Input := match out with
  | .inl (input, _, _) | .inr (_, input) => input

private theorem zero_rank_ctor_input {all input n np target inds j it j' key ps ty nps ni cs rec refl nest names ret il safe partial_ id nps' ni' cs'} :
    ∀ iter ctors out,
      inductive.Nested.zero_rank_nested_family_loop0_loop1 all iter n input np target inds ctors j it j'
        key ps ty nps ni cs rec refl nest names ret il safe partial_ id nps' ni' cs' = Result.ok out →
      zeroRankCtorInput out = input := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop1
  intro loop ih iter ctors out h
  unwind h
  all_goals first
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; rfl)

private theorem zero_rank_family_outer_eq {i o n np all aux us ps target target' r}
    (h : inductive.Nested.zero_rank_nested_family n i np all aux us ps target = Result.ok (r, o, target')) :
    GenCtxFrame o i := by
  have found {it input target store template pairs out inds ctors}
      (h : inductive.Nested.zero_rank_nested_family_loop0_loop0 all aux us ps it n input np target inds ctors
        store template pairs = Result.ok out) : GenCtxFrame (zeroRankFindInput out) input :=
    zero_rank_find_outer_eq n _ _ _ _ _ _ _ h
  have ctorFrame {iter input target inds ctors j it j' key ps ty nps ni cs rec refl nest names ret il safe partial_ id nps' ni' cs' out}
      (h : inductive.Nested.zero_rank_nested_family_loop0_loop1 all iter n input np target inds ctors j it j'
        key ps ty nps ni cs rec refl nest names ret il safe partial_ id nps' ni' cs' = Result.ok out) :
      zeroRankCtorInput out = input := zero_rank_ctor_input _ _ _ h
  have loopFrame : ∀ it input (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) out,
      inductive.Nested.zero_rank_nested_family_loop0 all aux us ps it n input np target inds ctors = Result.ok out →
      GenCtxFrame out.2.1 input := by
    partial_induct inductive.Nested.zero_rank_nested_family_loop0
    intro loop ih it input inds ctors out h0
    unwind h0 using [zero_rank_template_outer_eq, nested_replace_ctors_outer_eq, found, ctorFrame]
    all_goals first
      | (have frame := ih _ _ _ _ _ h0; clear_steps; simp_all only [zeroRankCtorInput, zeroRankFindInput])
      | (cases Result.ok_injective h0; clear_steps; simp_all only [zeroRankCtorInput, zeroRankFindInput]; done)
      | (cases Result.ok_injective h0; clear_steps; simp_all only [zeroRankCtorInput, zeroRankFindInput]; chain_gen_frame)
  unfold inductive.Nested.zero_rank_nested_family at h
  unwind h
  exact loopFrame _ _ _ _ _ h

private theorem check_zero_rank_loop_input (result : U32) : ∀ (n : inductive.Nested) (i : parse.Input) (g : Usize) out,
    inductive.Nested.check_zero_rank_loop n i result g = Result.ok out → out.2.1 = i := by
  partial_induct inductive.Nested.check_zero_rank_loop
  intro loop ih n i g out h
  unwind h
  all_goals first
    | exact ih _ _ _ _ h
    | (cases Result.ok_injective h; rfl)

private theorem check_zero_rank_loop_input' {n : inductive.Nested} {i : parse.Input} {result : U32} {g : Usize} {out}
    (h : inductive.Nested.check_zero_rank_loop n i result g = Result.ok out) : out.2.1 = i :=
  check_zero_rank_loop_input result _ _ _ _ h

private theorem check_zero_rank_inner_loop1_outer_eq (ngroups : Usize) (groupOf : std.collections.hash.map.HashMap U32 Usize
    rustc_hash.FxBuildHasher alloc.alloc.Global) (n : inductive.Nested) :
    ∀ it input edges out,
      inductive.Nested.check_zero_rank_inner_loop1 it n input ngroups groupOf edges = Result.ok out →
      GenCtxFrame out.2 input := by
  partial_induct inductive.Nested.check_zero_rank_inner_loop1
  intro loop ih it input edges out h
  unwind h using [zero_rank_family_outer_eq]
  all_goals first
    | (have frame := ih _ _ _ _ h; chain_gen_frame)
    | (cases Result.ok_injective h; chain_gen_frame)

private theorem check_zero_rank_inner_outer_eq {n : inductive.Nested} {i : parse.Input} {r}
    (h : inductive.Nested.check_zero_rank_inner n i = Result.ok r) : GenCtxFrame r.2 i := by
  unfold inductive.Nested.check_zero_rank_inner at h
  unwind h
  exact check_zero_rank_inner_loop1_outer_eq _ _ _ _ _ _ _ h

private theorem check_zero_rank_outer_eq {i o n result r}
    (h : inductive.Nested.check_zero_rank n i result = Result.ok (r, o)) : GenCtxFrame o i := by
  unfold inductive.Nested.check_zero_rank at h
  unwind h using [check_zero_rank_loop_input', check_zero_rank_inner_outer_eq]
  all_goals (cases Result.ok_injective h; chain_gen_frame)

/-- `inductive.Nested.new` leaves `context` and `generations` unchanged. -/
theorem nested_new_context_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {r0} {c c' : nbe.Store}
    (hn : inductive.Nested.new s c is0 cs0 = Result.ok (r0, s', c')) :
    s'.context = s.context ∧ s'.generations = s.generations :=
  (nested_new_outer_eq hn).2.2

/-- `inductive.Nested.replace_ctors` leaves `context` and `generations` unchanged. -/
theorem nested_replace_ctors_context_eq {ns ns' : inductive.Nested} {s s' : parse.Input} {r0}
    (hr : inductive.Nested.replace_ctors ns s = Result.ok (r0, ns', s')) :
    s'.context = s.context ∧ s'.generations = s.generations :=
  (nested_replace_ctors_outer_eq hr).2.2

/-- `inductive.Nested.recursor_names` leaves `context` and `generations` unchanged. -/
theorem nested_recursor_names_context_eq {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {rn : Slice U32} {r0}
    (hr : inductive.Nested.recursor_names ns s is0 rn = Result.ok (r0, s')) :
    s'.context = s.context ∧ s'.generations = s.generations :=
  (nested_recursor_names_outer_eq hr).2.2

/-- `inductive.Nested.restore_recursors` leaves `context` and `generations` unchanged. -/
theorem nested_restore_recursors_context_eq {ns : inductive.Nested} {s s' : parse.Input}
    {gen : alloc.vec.Vec env.Decl} {rm : Slice (U32 × U32)} {r0}
    (hrr : inductive.Nested.restore_recursors ns s gen rm = Result.ok (r0, s')) :
    s'.context = s.context ∧ s'.generations = s.generations :=
  (nested_restore_recursors_outer_eq hrr).2.2

/-- `inductive.Nested.check_zero_rank` leaves `context` and `generations` unchanged. -/
theorem check_zero_rank_context_eq {i o : parse.Input} {n : inductive.Nested} {result : U32} {r}
    (h : inductive.Nested.check_zero_rank n i result = Result.ok (r, o)) :
    o.context = i.context ∧ o.generations = i.generations :=
  (check_zero_rank_outer_eq h).2.2

/-- `inductive.Nested.replace_ctors` preserves `BlockInputFrame`. -/
theorem nested_replace_ctors_block_input_frame {ns ns' : inductive.Nested} {s s' : parse.Input} {r0}
    (hr : inductive.Nested.replace_ctors ns s = Result.ok (r0, ns', s')) :
    BlockInputFrame s s' :=
  have h := nested_replace_ctors_outer_eq hr
  blockInputFrame_of_outer_extra h.1.1 h.2.1

/-- `inductive.Nested.recursor_names` preserves `BlockInputFrame`. -/
theorem nested_recursor_names_block_input_frame {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {rn : Slice U32} {r0}
    (hr : inductive.Nested.recursor_names ns s is0 rn = Result.ok (r0, s')) :
    BlockInputFrame s s' :=
  have h := nested_recursor_names_outer_eq hr
  blockInputFrame_of_outer_extra h.1.1 h.2.1

/-- `inductive.Nested.restore_recursors` preserves `BlockInputFrame`. -/
theorem nested_restore_recursors_block_input_frame {ns : inductive.Nested} {s s' : parse.Input}
    {gen : alloc.vec.Vec env.Decl} {rm : Slice (U32 × U32)} {r0}
    (hrr : inductive.Nested.restore_recursors ns s gen rm = Result.ok (r0, s')) :
    BlockInputFrame s s' :=
  have h := nested_restore_recursors_outer_eq hrr
  blockInputFrame_of_outer_extra h.1.1 h.2.1

/-- `inductive.Nested.check_zero_rank` preserves `BlockInputFrame`. -/
theorem check_zero_rank_block_input_frame {i o : parse.Input} {n : inductive.Nested} {result : U32} {r}
    (h : inductive.Nested.check_zero_rank n i result = Result.ok (r, o)) :
    BlockInputFrame i o :=
  have h0 := check_zero_rank_outer_eq h
  blockInputFrame_of_outer_extra h0.1.1 h0.2.1

/-- `inductive.declare_inductives` preserves `BlockInputFrame`. -/
theorem declare_inductives_block_input_frame {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {rec : Bool} {res0 : U32} {ils : Slice U32} {r0}
    (hd : inductive.declare_inductives s is0 rec res0 ils = Result.ok (r0, s')) :
    BlockInputFrame s s' :=
  have h := declare_inductives_outer_eq hd
  blockInputFrame_of_outer_extra h.1.1 h.2

theorem generate_nested_outer_eq {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {recs : inductive.BlockRecords}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {c c' : nbe.Store} (h : inductive.generate_nested inp c inds ctors recnames recs = Result.ok (r, inp', c')) :
    GenFrame inp' inp := by
  unfold inductive.generate_nested at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  rcases Layered.Terms.ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  swap
  · obtain ⟨⟨r, input1, _⟩, hgen, h⟩ := bind_eq_ok h
    have f := generate_outer_eq hgen
    cases r with
    | Err _ =>
      cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
      exact f
    | Ok v =>
      obtain ⟨_, _, _, _, _⟩ := v
      cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
      exact f
  obtain ⟨⟨r, input1, checks1⟩, hnew, h⟩ := bind_eq_ok h
  have f1 := (nested_new_outer_eq hnew).1
  cases r with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f1
  | Ok _ =>
  obtain ⟨⟨r1, _, input2⟩, hrep, h⟩ := bind_eq_ok h
  have f2 := (nested_replace_ctors_outer_eq hrep).1.trans f1
  cases r1 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f2
  | Ok _ =>
  obtain ⟨r2, -, h⟩ := bind_eq_ok h
  cases r2 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f2
  | Ok _ =>
  obtain ⟨sv, hs, h⟩ := bind_eq_ok h
  have key : (∃ checks2, sv = .inl checks2) ∨ (∃ e, sv = .inr (.Err e, input2, checks1)) := by
    clear h
    cases recs with
    | Generated => exact .inl ⟨_, (Result.ok_injective hs).symm⟩
    | Export _ =>
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨b1, _⟩, -, hs⟩ := bind_eq_ok hs
      cases b1
      · exact .inl ⟨_, (Result.ok_injective hs).symm⟩
      · obtain ⟨e, -, hs⟩ := bind_eq_ok hs
        exact .inr ⟨e, (Result.ok_injective hs).symm⟩
  clear hs
  rcases key with ⟨_, rfl⟩ | ⟨_, rfl⟩
  swap
  · cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f2
  rcases Layered.Terms.ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f2
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r3, input3⟩, hrn, h⟩ := bind_eq_ok h
  have f3 := (nested_recursor_names_outer_eq hrn).1.trans f2
  cases r3 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f3
  | Ok v =>
  obtain ⟨_, _⟩ := v
  obtain ⟨⟨r4, input4, cl⟩, hw, h⟩ := bind_eq_ok h
  have f4 := (generate_nested_aux_outer_eq hw).trans f3
  clear hw
  obtain ⟨_, _, _, _, _, _⟩ := cl
  cases r4 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f4
  | Ok v =>
  obtain ⟨_, _, _, _, _⟩ := v
  obtain ⟨⟨r5, input5⟩, hz, h⟩ := bind_eq_ok h
  have f5 := (check_zero_rank_outer_eq hz).1.trans f4
  cases r5 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f5
  | Ok _ =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, input6⟩, hdi, h⟩ := bind_eq_ok h
  have f6 := (declare_inductives_outer_eq hdi).1.trans f5
  obtain ⟨r7, -, h⟩ := bind_eq_ok h
  cases r7 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f6
  | Ok _ =>
  obtain ⟨⟨_, input7, _⟩, hco, h⟩ := bind_eq_ok h
  have f7 := (nested_check_original_ctors_outer_eq hco).trans f6
  obtain ⟨r9, -, h⟩ := bind_eq_ok h
  cases r9 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f7
  | Ok _ =>
  obtain ⟨⟨_, input8, _⟩, hoc, h⟩ := bind_eq_ok h
  have f8 := (nested_check_occurrences_outer_eq hoc).trans f7
  obtain ⟨r11, -, h⟩ := bind_eq_ok h
  cases r11 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f8
  | Ok _ =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, input9⟩, hdc, h⟩ := bind_eq_ok h
  have f9 := (declare_constructors_outer_eq hdc).trans f8
  obtain ⟨r13, -, h⟩ := bind_eq_ok h
  cases r13 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f9
  | Ok _ =>
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨r15, -, h⟩ := bind_eq_ok h
  cases r15 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f9
  | Ok _ =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, input10⟩, hd, h⟩ := bind_eq_ok h
  have f10 := (inductive_declare_outer_eq hd).trans f9
  obtain ⟨r17, -, h⟩ := bind_eq_ok h
  cases r17 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f10
  | Ok _ =>
  obtain ⟨⟨_, input11, _⟩, har, h⟩ := bind_eq_ok h
  have f11 := (check_all_restored_outer_eq har).trans f10
  obtain ⟨r19, -, h⟩ := bind_eq_ok h
  cases r19 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f11
  | Ok _ =>
  obtain ⟨⟨_, input12, _⟩, hcr, h⟩ := bind_eq_ok h
  have f12 := (check_computation_rules_outer_eq hcr).trans f11
  obtain ⟨r21, -, h⟩ := bind_eq_ok h
  cases r21 with
  | Err _ =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact f12
  | Ok _ =>
    obtain ⟨⟨_, _⟩, hir, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
    exact (install_rules_outer_eq hir).trans f12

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

private theorem take_package_store_outer_eq {inp out : parse.Input} {store : nbe.Store}
    (h : parse.Input.take_package_store inp = Result.ok (store, out)) : InputOuterEq out inp := by
  unfold parse.Input.take_package_store at h
  unwind h
  cases Result.ok_injective h
  exact InputOuterEq.refl _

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

private theorem generate_nested_input_outer_eq {i o : parse.Input} {a b : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {recs : inductive.BlockRecords} {r}
    (h : inductive.generate_nested i a inds ctors recnames recs = Result.ok (r, o, b)) :
    InputOuterEq o i := (generate_nested_outer_eq h).1

private theorem check_block_with_store_outer_eq {i o : parse.Input} {is0 : alloc.vec.Vec inductive.Ind}
    {cs0 : alloc.vec.Vec inductive.Ctor} {hd : inductive.BlockHeader} {recs : inductive.BlockRecords}
    {checks checks' : nbe.Store} {r}
    (h : inductive.check_block_with_store i checks is0 cs0 hd recs = Result.ok (r, o, checks')) :
    InputOuterEq o i := by
  unfold inductive.check_block_with_store at h
  unwind h using [check_block_literals_outer_eq, reserved_recursor_names_outer_eq, generate_nested_input_outer_eq,
    install_inductive_metadata_outer_eq, validate_all_outer_eq, verify_recs_outer_eq]
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, and_self])

/-- Unconditional outer framing of `inductive::check_block`, for generated and supplied recursors. -/
theorem check_block_outer_eq {s s' : parse.Input} {is0 : alloc.vec.Vec inductive.Ind}
    {cs0 : alloc.vec.Vec inductive.Ctor} {hd : inductive.BlockHeader} {recs : inductive.BlockRecords} {r}
    (hc : inductive.check_block s is0 cs0 hd recs = Result.ok (r, s')) : InputOuterEq s' s := by
  unfold inductive.check_block at hc
  obtain ⟨⟨checks, input⟩, takeStore, hc⟩ := bind_eq_ok hc
  obtain ⟨⟨_, output, checks'⟩, checked, hc⟩ := bind_eq_ok hc
  obtain ⟨_, returned, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  unfold parse.Input.return_package_verdicts at returned
  obtain ⟨_, _, returned⟩ := bind_eq_ok returned
  cases Result.ok_injective returned
  exact (check_block_with_store_outer_eq checked).trans (take_package_store_outer_eq takeStore)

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

/-- Unconditional outer framing of `inductive.add_typed`: leaves `jobs`,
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
        erw [core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1.eq_def] at hand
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
          erw [declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_def] at hco
          cases b with
          | false =>
            simp only [Bool.not_false] at hco
            obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
            have hinj := Prod.mk.inj (Result.ok_injective hco)
            have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
            rw [hinj.1, hi2Eq] at hdi3
            rw [hEqR.1, hres, hEqR.2] at hdi3
            exact hdi3
          | true =>
            simp only [Bool.not_true] at hco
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
        have empty : b = false := by cases b <;> first | rfl | exact absurd fresh (by decide)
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

/-- `declaration.Input.declare` on acceptance, split by the Rust branch it took: an active module registers,
an inactive one returns the checked input, and a block with a declared name returns it unregistered. -/
private theorem declare_success_split {inp inp' : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      ∃ names types, d.names = Result.ok (names, types) ∧
        (((∀ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none) ∧
          ((parse.views.Input.in_module checked = Result.ok false ∧ inp' = checked) ∨
           (parse.views.Input.in_module checked = Result.ok true ∧
             parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp'))) ∨
         ((∃ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none) ∧
           inp' = checked)) := by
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
    have present (full : b = true) : ∃ key ∈ names.val,
        Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none := by
      have restAt := slice_iter_rest iterator
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at found
      rw [full] at found
      obtain ⟨key, member, hk⟩ := any_true
        (pred := declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool)
        (Q := fun key => Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none)
        (p0 := (inp.env : declaration.Input.declare.closure)) slice_pops
        (fun key value state call => by
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool at call
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
            env.Environment.impl.decls at call
          simp only [alloc.sync.Arc.deref, bind_ok] at call
          obtain ⟨present, tested, call⟩ := bind_eq_ok call
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          refine ⟨rfl, ?_⟩
          intro yesKey hnone
          have hp := same.trans yesKey
          unfold storage.Map.contains_key at tested
          obtain ⟨row, lookup, verdict⟩ := bind_eq_ok tested
          cases row with
          | none =>
            rw [hp] at verdict
            simp [core.option.Option.is_some] at verdict
          | some _ =>
            have := hnone.symm.trans lookup
            cases Result.ok_injective this)
        _ _ rest found rfl
      exact ⟨key, by simpa only [restAt] using member, hk⟩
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
        erw [core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1.eq_def] at hand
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
          erw [declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_def] at hco
          cases b with
          | false =>
            simp only [Bool.not_false] at hco
            obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
            have hinj := Prod.mk.inj (Result.ok_injective hco)
            have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
            rw [hinj.1, hi2Eq] at hdi3
            rw [hEqR.1, hres, hEqR.2] at hdi3
            exact hdi3
          | true =>
            simp only [Bool.not_true] at hco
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
      refine ⟨cself1, htfFalse, hdi, names, types, namesAt, ?_⟩
      split at h
      · rename_i fresh
        have empty : b = false := by cases b <;> first | rfl | exact absurd fresh (by decide)
        obtain ⟨active, activeAt, h⟩ := bind_eq_ok h
        cases active with
        | false => exact .inl ⟨absent empty, .inl ⟨activeAt, returned _ h⟩⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨registered, registration, h⟩ := bind_eq_ok h
          exact .inl ⟨absent empty, .inr ⟨activeAt, (returned _ h) ▸ registration⟩⟩
      · rename_i taken
        have full : b = true := by cases b <;> first | rfl | exact absurd rfl taken
        exact .inr ⟨present full, returned _ h⟩

/-- A fresh declaration's names are registered in the view when a module is active
(`declaration.rs:241-243`, `parse/views.rs` `register_installed`); without one the checked input is
the result. -/
def DeclRegistered (d : declaration.Declaration) (checked inp' : parse.Input) : Prop :=
  (parse.views.Input.in_module checked = Result.ok false ∧ inp' = checked) ∨
  (parse.views.Input.in_module checked = Result.ok true ∧
    ∃ (names types : alloc.vec.Vec U32), d.names = Result.ok (names, types) ∧
      parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp')

private noncomputable def declTaken (i : parse.Input) (key : U32) : Bool :=
  open Classical in decide (lookupDeclInMap i.env.decls key ≠ Result.ok none)

private theorem decl_contains_taken {i : parse.Input} {key : U32} {b : Bool}
    (h : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord i.env.decls key = Result.ok b) :
    b = declTaken i key := by
  unfold storage.Map.contains_key at h
  obtain ⟨entry, read, h⟩ := bind_eq_ok h
  change lookupDeclInMap i.env.decls key = Result.ok entry at read
  cases Result.ok_injective h
  unfold declTaken
  rw [read]
  cases entry <;> simp [core.option.Option.is_some]

private abbrev OccupiedSet := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem identical_ctor_occupancy (i : parse.Input) (ib : declaration.InductiveBlock) :
    ∀ (it : core.slice.iter.Iter declaration.Constructor) (used : OccupiedSet) (occupied missing : Bool)
      (out : _root_.Sum (parse.Input × declaration.InductiveBlock × OccupiedSet × Bool × Bool)
        (error_ast.Error error.Diagnostic)),
      declaration.identical.Input.identical_block_loop0_loop1 it i ib used occupied missing = Result.ok out →
      match out with
      | .inl (j, ib', _, occupied', _) =>
        j = i ∧ ib' = ib ∧ occupied' = (occupied || ((sliceRest it).map (·.signature.name)).any (declTaken i))
      | .inr _ => True := by
  partial_induct declaration.identical.Input.identical_block_loop0_loop1
  intro loop ih it used occupied missing out h
  obtain ⟨⟨o, it'⟩, pop, h⟩ := bind_eq_ok h
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases old : sliceRest it with
  | nil =>
    rw [old, List.head?_nil] at head
    subst o
    cases Result.ok_injective h
    simp
  | cons ctor rest =>
    rw [old] at head tail
    simp only [List.head?_cons] at head
    subst o
    obtain ⟨⟨_, used'⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
      obtain ⟨b, found, h⟩ := bind_eq_ok h
      have present := decl_contains_taken (i := i) found
      split at h
      · have result := ih _ used' true missing out h
        have yes : declTaken i ctor.signature.name = true := present.symm.trans ‹b = true›
        simpa [tail, yes] using result
      · have result := ih _ used' occupied true out h
        have no : declTaken i ctor.signature.name = false := by
          apply present.symm.trans
          cases b
          · rfl
          · exact (‹¬ true = true› rfl).elim
        simpa [tail, no] using result
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      trivial

private theorem identical_former_check_err (i : parse.Input) (ib : declaration.InductiveBlock)
    (names : alloc.vec.Vec U32) :
    ∀ it eq out, declaration.identical.Input.identical_block_loop0_loop0 it i ib names eq = Result.ok out →
      ∀ b, out ≠ .inr (.Ok b) := by
  partial_induct declaration.identical.Input.identical_block_loop0_loop0
  intro loop ih it eq out h b bad
  unwind h
  all_goals first
    | exact ih _ _ _ h b bad
    | (cases Result.ok_injective h; cases bad)

private theorem identical_block_occupancy (i : parse.Input) (ib : declaration.InductiveBlock) :
    ∀ it names used occupied missing answer,
      declaration.identical.Input.identical_block_loop0 it i ib names used occupied missing =
        Result.ok (.Ok answer) →
      answer = (occupied ||
        ((sliceRest it).flatMap (fun t => t.signature.name :: t.constructors.val.map (·.signature.name))).any (declTaken i)) := by
  partial_induct declaration.identical.Input.identical_block_loop0
  intro loop ih it names used occupied missing answer h
  obtain ⟨⟨o, it'⟩, pop, h⟩ := bind_eq_ok h
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases old : sliceRest it with
  | nil =>
    rw [old, List.head?_nil] at head
    subst o
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · rename_i hOccupied
      simp only [List.flatMap_nil, List.any_nil, Bool.or_false, hOccupied]
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨out, checked, h⟩ := bind_eq_ok h
        cases out with
        | inl _ =>
          cases Result.ok_injective h
          rfl
        | inr r =>
          exact (identical_former_check_err i ib names _ _ _ checked answer
            (congrArg Sum.inr (Result.ok_injective h))).elim
    · cases Result.ok_injective h
      cases occupied <;> simp_all
  | cons former tailFormers =>
    rw [old] at head tail
    simp only [List.head?_cons] at head
    subst o
    obtain ⟨names', _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, used'⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
      obtain ⟨present, found, h⟩ := bind_eq_ok h
      have hasRow := decl_contains_taken (i := i) found
      obtain ⟨⟨occ, miss⟩, set, h⟩ := bind_eq_ok h
      have occEq : occ = (occupied || declTaken i former.signature.name) := by
        rw [← hasRow]
        cases present
        · simp only [Bool.false_eq_true, ↓reduceIte] at set
          exact (Prod.mk.inj (Result.ok_injective set)).1.symm.trans (Bool.or_false _).symm
        · simp only [↓reduceIte] at set
          exact (Prod.mk.inj (Result.ok_injective set)).1.symm.trans (Bool.or_true _).symm
      obtain ⟨cs, start, h⟩ := bind_eq_ok h
      have elems : sliceRest cs = former.constructors.val := by
        unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at start
        unfold core.slice.Slice.iter at start
        cases Result.ok_injective start
        rfl
      obtain ⟨collect, ctor, remaining⟩ := bind_eq_ok h
      have hf := identical_ctor_occupancy i ib cs used' occ miss collect ctor
      cases collect with
      | inr err => cases Result.ok_injective remaining
      | inl state =>
        obtain ⟨j, ib', used'', occ', miss'⟩ := state
        obtain ⟨rfl, rfl, next⟩ := hf
        simp only [Aeneas.Std.uncurry_apply_pair] at remaining
        rw [ih _ _ _ _ _ _ remaining, next, elems, occEq, tail]
        simp only [List.tail_cons, List.flatMap_cons, List.any_append, List.any_cons, Bool.or_assoc]
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h

private theorem count_remaining_occupancy {I T : Type} {it : core.iter.traits.iterator.Iterator I T}
    {rest : I → List T} (pops : NextPops it.next rest) :
    ∀ x acc n, StdModel.countLoop it x acc = .ok n →
      acc.val + (rest x).length ≤ Usize.max → n.val = acc.val + (rest x).length := by
  partial_induct StdModel.countLoop
  intro loop ih x acc n h bound
  peel h as ⟨step, call⟩
  obtain ⟨item, x'⟩ := step
  obtain ⟨head, tail⟩ := pops _ _ _ call
  cases hs : rest x with
  | nil =>
    rw [hs] at head
    cases head
    cases Result.ok_injective h
    simp
  | cons y ys =>
    rw [hs] at head tail bound
    cases head
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have noWrap : (acc.wrapping_add 1#usize).val = acc.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
        have one : (1#usize).val = 1 := rfl
        simp only [List.length_cons] at bound
        omega)
    have res := ih _ _ _ h (by rw [noWrap, tail]; simp only [List.tail_cons, List.length_cons] at *; omega)
    rw [noWrap, tail] at res
    simp only [List.tail_cons, List.length_cons] at *
    omega

private noncomputable abbrev MutualPredicate :=
  declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool

private theorem mutual_keep : ∀ (input : parse.Input) d b input',
    MutualPredicate.call_mut input d = .ok (b, input') →
    b = declTaken input d.signature.name ∧ input' = input := by
  intro inp d b out h
  change declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut
    inp d = .ok (b, out) at h
  unfold declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut at h
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨hit, check, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨decl_contains_taken check, rfl⟩

private theorem mutual_count_occupancy {i : parse.Input} {it : core.slice.iter.Iter declaration.MutualDefinition} {out : Usize}
    (h : core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (core.iter.traits.iterator.IteratorSliceIter declaration.MutualDefinition) MutualPredicate
      { source := it, predicate := i } = .ok out) :
    out.val = ((sliceRest it).filter (fun d => declTaken i d.signature.name)).length := by
  have pops := filter_pops (it := core.iter.traits.iterator.IteratorSliceIter declaration.MutualDefinition)
    (rest := sliceRest) (p := MutualPredicate) (q := fun inp d => declTaken inp d.signature.name) slice_pops mutual_keep
  simpa only [show (0#usize).val = 0 from rfl, Nat.zero_add] using
    count_remaining_occupancy pops _ 0#usize _ h (by
      simp only [show (0#usize).val = 0 from rfl, Nat.zero_add]
      refine (List.length_filter_le _ _).trans ?_
      unfold sliceRest
      rw [List.length_drop]
      exact (Nat.sub_le _ _).trans it.slice.property)

private theorem identical_mutual_check_err (i : parse.Input) (safety : declaration.Safety) :
    ∀ it out, declaration.identical.Input.identical_mutual_definitions_loop it i safety = Result.ok out →
      ∀ b, out ≠ .inr (.Ok b) := by
  let P (f : core.slice.iter.Iter declaration.MutualDefinition → declaration.Safety →
      Result (_root_.Sum Unit (core.result.Result Bool (error_ast.Error error.Diagnostic)))) : Prop :=
    ∀ it safety out, f it safety = Result.ok out → ∀ b, out ≠ .inr (.Ok b)
  have tail : P (fun it safety => declaration.identical.Input.identical_mutual_definitions_loop it i safety) := by
    apply declaration.identical.Input.identical_mutual_definitions_loop.fixpoint_induct i (fun _ => True) (fun _ => True) P
    · intro; intros; trivial
    · intro; intros; trivial
    · unfold P
      admissible_ok_imp
    · intros
      trivial
    · intros
      trivial
    · intro redeclare loop _ ih it safety out h b bad
      unwind h
      all_goals first
        | exact ih _ _ _ h b bad
        | (cases Result.ok_injective h; cases bad)
  exact fun it out h => tail it safety out h

private theorem identical_mutual_occupancy {input : parse.Input} {defs : Slice declaration.MutualDefinition}
    {safety : declaration.Safety} {ans : Bool}
    (h : declaration.identical.Input.identical_mutual_definitions input defs safety = Result.ok (.Ok ans)) :
    ans = (defs.val.map (·.signature.name)).any (declTaken input) := by
  rw [declaration.identical.Input.identical_mutual_definitions.eq_def] at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  · obtain ⟨it, started, h⟩ := bind_eq_ok h
    obtain ⟨filter, filtered, h⟩ := bind_eq_ok h
    obtain ⟨occupied, count, finish⟩ := bind_eq_ok h
    unfold core.iter.traits.iterator.Iterator.filter.default at filtered
    cases Result.ok_injective filtered
    have vals : sliceRest it = defs.val := by
      unfold core.slice.Slice.iter at started
      cases Result.ok_injective started
      rfl
    have card := mutual_count_occupancy count
    rw [vals] at card
    have nonempty : (defs.val.map (·.signature.name)).any (declTaken input) = true ↔ occupied ≠ 0#usize := by
      rw [List.any_map]
      constructor
      · intro anyTaken zero
        rw [zero] at card
        obtain ⟨x, mem, yes⟩ := List.any_eq_true.mp anyTaken
        exact (List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp card.symm)) x mem yes
      · intro pos
        cases yes : defs.val.any (fun d => declTaken input d.signature.name)
        · exfalso
          apply pos
          apply UScalar.eq_of_val_eq
          simpa only [List.filter_eq_nil_iff.mpr (List.any_eq_false.mp yes), List.length_nil,
            show (0#usize).val = 0 from rfl] using card
        · exact yes
    split at finish
    · rename_i empty
      cases Result.ok_injective finish
      cases present : (defs.val.map (·.signature.name)).any (declTaken input)
      · rfl
      · exact ((nonempty.mp present) empty).elim
    · rename_i nonzero
      dsimp only at finish
      split at finish
      · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
      · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        obtain ⟨out, checked, finish⟩ := bind_eq_ok finish
        cases out with
        | inl _ =>
          cases Result.ok_injective finish
          exact (nonempty.mpr nonzero).symm
        | inr r =>
          exact (identical_mutual_check_err input safety _ _ checked ans
            (congrArg Sum.inr (Result.ok_injective finish))).elim

theorem mutual_names_list :
    ∀ it names out,
      declaration.Declaration.names_loop1 it names = Result.ok out →
      out.val = names.val ++ (sliceRest it).map (·.signature.name) := by
  partial_induct declaration.Declaration.names_loop1
  intro loop ih it names out h
  obtain ⟨⟨o, it'⟩, pop, h⟩ := bind_eq_ok h
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases hs : sliceRest it with
  | nil =>
    rw [hs, List.head?_nil] at head
    subst o
    cases Result.ok_injective h
    simp
  | cons defn defs =>
    rw [hs] at head tail
    simp only [List.head?_cons] at head
    subst o
    obtain ⟨n, pushed, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, vec_push_val pushed, tail]
    simp

private theorem redeclaration_occupancy {i : parse.Input} {d : declaration.Declaration} {ans : Bool}
    {names types : alloc.vec.Vec U32}
    (h : declaration.identical.Input.identical_redeclaration i d = Result.ok (.Ok ans))
    (hn : d.names = Result.ok (names, types)) :
    ans = names.val.any (declTaken i) := by
  cases d
  case Inductive block =>
    rw [(declaration_inductive_names hn).1]
    rw [declaration.identical.Input.identical_redeclaration.eq_def] at h
    change declaration.identical.Input.identical_block i block = _ at h
    unfold declaration.identical.Input.identical_block at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨it, start, h⟩ := bind_eq_ok h
    have taken := identical_block_occupancy i block _ _ _ _ _ _ h
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at start
    unfold core.slice.Slice.iter at start
    cases Result.ok_injective start
    simpa only [sliceRest, List.drop_zero, Bool.false_or, alloc.vec.Vec.val] using taken
  case MutualDefinitions defs safety =>
    rw [declaration.identical.Input.identical_redeclaration.eq_def] at h
    change declaration.identical.Input.identical_mutual_definitions i defs.deref safety = _ at h
    have taken := identical_mutual_occupancy h
    unfold declaration.Declaration.names at hn
    dsimp only at hn
    obtain ⟨it, start, hn⟩ := bind_eq_ok hn
    obtain ⟨ns, listed, final⟩ := bind_eq_ok hn
    have keys := mutual_names_list it _ ns listed
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at start
    unfold core.slice.Slice.iter at start
    cases Result.ok_injective start
    have keysEq := congrArg (fun p : alloc.vec.Vec U32 × alloc.vec.Vec U32 => p.1.val) (Result.ok_injective final)
    rw [← keysEq, keys]
    simpa only [sliceRest, List.drop_zero, show (alloc.vec.Vec.new U32).slice.val = [] from rfl,
      List.nil_append, vec_deref_val, alloc.vec.Vec.val] using taken
  all_goals
    rw [declaration.identical.Input.identical_redeclaration.eq_def] at h
    dsimp only at h
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨value, read, h⟩ := bind_eq_ok h
    unfold declaration.Declaration.names at hn
    obtain ⟨ns, pushed, hn⟩ := bind_eq_ok hn
    have keysEq := congrArg (fun p : alloc.vec.Vec U32 × alloc.vec.Vec U32 => p.1.val) (Result.ok_injective hn)
    rw [← keysEq, vec_push_val pushed]
    simp only [show (alloc.vec.Vec.new U32).val = [] from rfl,
      List.nil_append, List.any_cons, List.any_nil, Bool.or_false, declTaken]
    change lookupDeclInMap _ _ = Result.ok _ at read
    rw [read]
    cases value
    next =>
      cases Result.ok_injective h
      simp
    next =>
      dsimp only at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      unwind h
      all_goals cases Result.ok_injective h
      simp

/-- A declaration that is not an identical redeclaration is accepted by the inner checker only when none
of its names is declared yet: each arm (`install` for axioms, definitions, theorems and opaques,
`add_typed`, `quotient::declare`, the mutual block) refuses a name already in the declaration map. -/
theorem declare_inner_fresh_names {inp : parse.Input} {d : declaration.Declaration}
    {names types : alloc.vec.Vec U32}
    (hid : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false))
    (hn : d.names = Result.ok (names, types)) :
    ∀ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none := by
  have vacant := List.any_eq_false.mp (redeclaration_occupancy hid hn).symm
  intro key mem
  by_contra taken
  exact vacant key mem (by simp [declTaken, taken])

/-- An identical redeclaration answers `true` only after finding one of the declaration's names already
declared (`declaration/identical.rs`, per arm). -/
theorem identical_redeclaration_taken {inp : parse.Input} {d : declaration.Declaration}
    {names types : alloc.vec.Vec U32}
    (hid : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true))
    (hn : d.names = Result.ok (names, types)) :
    ∃ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none := by
  obtain ⟨key, mem, taken⟩ := List.any_eq_true.mp (redeclaration_occupancy hid hn).symm
  exact ⟨key, mem, by simpa [declTaken] using taken⟩

/-- `declaration.Input.declare` on acceptance (`declaration.rs:223-246`): the transaction is live and the inner
checker accepts into `checked`; an identical redeclaration leaves the input as it was, and a fresh
declaration takes the Rust arm and registers its names when a module is active. -/
theorem declare_ok_cases {inp inp' : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ checked = inp ∧
          inp' = inp) ∨
       (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
        DeclareArm inp checked d ∧ DeclRegistered d checked inp')) := by
  obtain ⟨checked, ready, inner, names, types, hnames, hcase⟩ := declare_success_split h
  refine ⟨checked, ready, inner, ?_⟩
  rcases declare_inner_arms inner with ⟨hid, rfl⟩ | ⟨hid, harm⟩
  · refine .inl ⟨hid, rfl, ?_⟩
    obtain ⟨key, hkey, hpres⟩ := identical_redeclaration_taken hid hnames
    rcases hcase with ⟨habs, -⟩ | ⟨-, rfl⟩
    · exact absurd (habs key hkey) hpres
    · rfl
  · refine .inr ⟨hid, harm, ?_⟩
    have hfresh := declare_inner_fresh_names hid hnames
    rcases hcase with ⟨-, ⟨hm, rfl⟩ | ⟨hm, hr⟩⟩ | ⟨⟨key, hkey, hpres⟩, -⟩
    · exact .inl ⟨hm, rfl⟩
    · exact .inr ⟨hm, names, types, hnames, hr⟩
    · exact absurd (hfresh key hkey) hpres

private theorem quotient_declare_outer_eq {i o d kind}
    (h : quotient.declare i d kind = Result.ok (.Ok (), o)) : InputOuterEq o i := by
  have displayLoop (input : parse.Input) : ∀ key (out : U32 × parse.Input),
      parse.views.Input.display input key = Result.ok out → InputOuterEq out.2 input := by
    partial_induct parse.views.Input.display
    intro loop ih key out h
    unwind h
    all_goals first
      | (cases Result.ok_injective h; exact InputOuterEq.refl _)
      | (have frame := ih _ _ (by assumption)
         cases Result.ok_injective h
         exact frame)
  have display {i o key name'}
      (h : parse.views.Input.display_name i key = Result.ok (name', o)) : InputOuterEq o i := by
    unfold parse.views.Input.display_name at h
    unwind h
    all_goals first
      | exact displayLoop _ _ _ h
      | (cases Result.ok_injective h; exact InputOuterEq.refl _)
  have named {i o text n}
      (h : quotient.prerequisite i text = Result.ok (n, o)) : InputOuterEq o i := by
    unfold quotient.prerequisite at h
    unwind h
    all_goals (cases Result.ok_injective h; exact InputOuterEq.refl _)
  obtain ⟨_, _, first, _, selected, _, afterMk, _, afterEq, _, checked, t, _, _, shown, _, pick, atMk, _, _, atEq,
    _, _, _, primitive, _, _, inserted⟩ := quotient_declare_calls h
  have firstFrame : InputOuterEq first i := by
    rcases shown with ⟨_, rfl, _⟩ | ⟨_, call⟩
    · exact InputOuterEq.refl _
    · exact display call
  have choiceFrame : InputOuterEq selected first := by
    rcases pick with ⟨_, _, rfl⟩ | ⟨_, call⟩
    · exact InputOuterEq.refl _
    · exact named call
  have checkedFrame : InputOuterEq checked afterEq := by
    rw [quotient_primitive_frame primitive]
    exact InputOuterEq.refl _
  have install : parse.Input.insert_decl {checked with t} d = Result.ok (.Ok (), o) := by
    simpa only [parse.Input.insert_decl, lift, alloc.sync.Arc.new, bind_ok] using inserted
  have insertedFrame : InputOuterEq o checked := by
    rw [(insert_decl_frame install).1]
    exact InputOuterEq.refl _
  exact insertedFrame.trans (checkedFrame.trans ((named atEq).trans ((named atMk).trans (choiceFrame.trans firstFrame))))

private theorem install_stage_frame {inp : parse.Input} {d : env.Decl} {value1 : Option U32}
    {uninterpreted : Bool}
    {stage : _root_.Sum (parse.Input × env.Kind × Option U32)
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    (checked :
      (if uninterpreted
              then
                do
                let s2 := alloc.vec.Vec.deref d.params
                let s3 ←
                  lift (Array.to_slice (Std.Array.empty (Std.U32 × Std.Usize)))
                let (r2, self1) ←
                  parse.Input.check_uninterpreted_expr inp d.ty s2 s3 (!
                    d.unsafe_)
                let r3 ←
                  core.result.Result.map_err
                    parse.Input.install.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                    r2 (self1, d.name, d.ty)
                match r3 with
                | core.result.Result.Ok _ =>
                  match value1 with
                  | none =>
                    _root_.Aeneas.Std.Result.ok (Sum.inl (self1, d.kind, none))
                  | some value2 =>
                    let i := alloc.vec.Vec.len d.params
                    let (k, b2) ←
                      match d.kind with
                      | env.Kind.Axiom =>
                        _root_.Aeneas.Std.Result.ok (env.Kind.Axiom, false)
                      | env.Kind.Definition _ _ =>
                        _root_.Aeneas.Std.Result.ok (d.kind, true)
                      | env.Kind.Opaque =>
                        _root_.Aeneas.Std.Result.ok (env.Kind.Opaque, false)
                      | _ => _root_.Aeneas.Std.Result.ok (d.kind, false)
                    let scope ←
                      if b2
                      then
                        _root_.Aeneas.Std.Result.ok (Array.to_slice
                          (Array.make 1#usize (List.cons (d.name, i) List.nil)))
                      else
                        _root_.Aeneas.Std.Result.ok (Array.to_slice
                          (Std.Array.empty (Std.U32 × Std.Usize)))
                    let s4 := alloc.vec.Vec.deref d.params
                    let (r4, self2) ←
                      parse.Input.check_uninterpreted_expr self1 value2 s4
                        scope (! d.unsafe_)
                    let r5 ←
                      core.result.Result.map_err
                        parse.Input.install.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                        r4 (self2, d.name, value2)
                    match r5 with
                    | core.result.Result.Ok _ =>
                      _root_.Aeneas.Std.Result.ok (Sum.inl (self2, k, value1))
                    | core.result.Result.Err _ =>
                      _root_.Aeneas.Std.Result.ok (Sum.inr (r5, self2))
                | core.result.Result.Err _ =>
                  _root_.Aeneas.Std.Result.ok (Sum.inr (r3, self1))
              else
                do
                let (r2, self1) ← parse.Input.check_dependencies inp d.ty
                match r2 with
                | core.result.Result.Ok _ =>
                  let s2 := alloc.vec.Vec.deref d.params
                  let (r3, self2) ←
                    parse.Input.check_universe_scope self1 d.ty s2 d.name
                  match r3 with
                  | core.result.Result.Ok _ =>
                    match value1 with
                    | none =>
                      _root_.Aeneas.Std.Result.ok (Sum.inl (self2, d.kind,
                        none))
                    | some value2 =>
                      let (r4, self3) ←
                        parse.Input.check_dependencies self2 value2
                      match r4 with
                      | core.result.Result.Ok _ =>
                        let (k, b2) ←
                          match d.kind with
                          | env.Kind.Axiom =>
                            _root_.Aeneas.Std.Result.ok (env.Kind.Axiom, false)
                          | env.Kind.Definition _ _ =>
                            _root_.Aeneas.Std.Result.ok (d.kind, true)
                          | env.Kind.Opaque =>
                            _root_.Aeneas.Std.Result.ok (env.Kind.Opaque,
                              false)
                          | _ => _root_.Aeneas.Std.Result.ok (d.kind, false)
                        if b2
                        then
                          let s3 := alloc.vec.Vec.deref d.params
                          let (r5, self4) ←
                            parse.Input.check_universe_scope self3 value2 s3
                              d.name
                          match r5 with
                          | core.result.Result.Ok _ =>
                            _root_.Aeneas.Std.Result.ok (Sum.inl (self4, k,
                              value1))
                          | core.result.Result.Err _ =>
                            _root_.Aeneas.Std.Result.ok (Sum.inr (r5, self4))
                        else
                          _root_.Aeneas.Std.Result.ok (Sum.inl (self3, k,
                            value1))
                      | core.result.Result.Err _ =>
                        _root_.Aeneas.Std.Result.ok (Sum.inr (r4, self3))
                  | core.result.Result.Err _ =>
                    _root_.Aeneas.Std.Result.ok (Sum.inr (r3, self2))
                | core.result.Result.Err _ =>
                  _root_.Aeneas.Std.Result.ok (Sum.inr (r2, self1)))
      = Result.ok stage) :
    InputOuterEq (Sum.elim Prod.fst Prod.snd stage) inp := by
  unwind checked using [check_dependencies_install_core, check_universe_scope_install_core,
    check_uninterpreted_expr_install_core]
  all_goals
    cases Result.ok_injective checked
    clear_steps
    refine (?_ : InputInstallCoreEq _ inp).2.2.2.2.2
    repeat' first
      | assumption
      | refine InputInstallCoreEq.trans (by assumption) ?_

/-- Framing of `parse.Input.install`: for every declaration (safe or unsafe/partial, deferred or
not), `parse.Input.install` preserves `views`, `transaction`, and `transaction_failed`. -/
theorem input_install_views_frame
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed := by
  suffices ∀ {i o : parse.Input} {decl value thm fp r},
      parse.Input.install i decl value thm fp = Result.ok (r, o) →
      o.views = i.views ∧ o.transaction = i.transaction ∧ o.transaction_failed = i.transaction_failed from
    this h
  intro i o decl value thm fp r call
  have insertArc {i o decl r} (h : parse.Input.insert_decl_arc i decl = Result.ok (r, o)) :
      InputOuterEq o i := by
    have insert : parse.Input.insert_decl i decl = Result.ok (r, o) := by
      simpa only [parse.Input.insert_decl, lift, alloc.sync.Arc.new, bind_ok] using h
    rw [(insert_decl_frame insert).1]
    exact InputOuterEq.refl _
  have insert {i o decl r} (h : parse.Input.insert_decl i decl = Result.ok (r, o)) :
      InputOuterEq o i := by
    rw [(insert_decl_frame h).1]
    exact InputOuterEq.refl _
  unfold parse.Input.install at call
  obtain ⟨admissible, _, call⟩ := bind_eq_ok call
  cases admissible with
  | Err _ =>
    cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl⟩
  | Ok _ =>
  obtain ⟨badPrefix, _, call⟩ := bind_eq_ok call
  split at call
  · unwind call
    cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨occupied, _, call⟩ := bind_eq_ok call
    split at call
    · unwind call
      cases Result.ok_injective call
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨closed, _, call⟩ := bind_eq_ok call
      cases closed with
      | Err _ =>
        cases Result.ok_injective call
        exact ⟨rfl, rfl, rfl⟩
      | Ok _ =>
      obtain ⟨checked, valueCall, call⟩ := bind_eq_ok call
      cases checked with
      | inr err =>
        have same : err.2 = i := by
          unwind valueCall
          all_goals cases Result.ok_injective valueCall
          rfl
        cases Result.ok_injective call
        exact same ▸ ⟨rfl, rfl, rfl⟩
      | inl v =>
      obtain ⟨uninterpreted, _, call⟩ := bind_eq_ok call
      obtain ⟨stage, checked, call⟩ := bind_eq_ok call
      have stageFrame := install_stage_frame checked
      cases stage with
      | inr err =>
        rcases err with ⟨_, mid⟩
        cases Result.ok_injective call
        exact stageFrame.vtf
      | inl state =>
      rcases state with ⟨mid, kind, value⟩
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨identified, identityCall, call⟩ := bind_eq_ok call
      have identityFrame : match identified with
        | .inl (ready, _) => InputOuterEq ready mid
        | .inr (_, ready) => InputOuterEq ready mid := by
        unwind identityCall using [fingerprint_of_install_core]
        all_goals
          cases Result.ok_injective identityCall
          clear_steps
          refine (?_ : InputInstallCoreEq _ mid).2.2.2.2.2
          first | exact InputInstallCoreEq.refl _ | assumption
      cases identified with
      | inr err =>
        rcases err with ⟨_, ready⟩
        cases Result.ok_injective call
        exact (identityFrame.trans stageFrame).vtf
      | inl ready =>
        rcases ready with ⟨before, identity⟩
        have lastFrame : o.views = before.views ∧ o.transaction = before.transaction ∧
            o.transaction_failed = before.transaction_failed := by
          clear identityFrame stageFrame
          unwind call using [insertArc, insert]
          all_goals
            cases Result.ok_injective call
            clear_steps
            first
              | exact ⟨rfl, rfl, rfl⟩
              | (obtain ⟨-, -, sameViews, sameTransaction, sameFailed, -⟩ := ‹InputOuterEq _ _›
                 exact ⟨sameViews, sameTransaction, sameFailed⟩)
        exact ⟨lastFrame.1.trans (identityFrame.trans stageFrame).vtf.1,
          lastFrame.2.1.trans (identityFrame.trans stageFrame).vtf.2.1,
          lastFrame.2.2.trans (identityFrame.trans stageFrame).vtf.2.2⟩

/-- Proved `declare_inner` framing across ALL 7 arms (`Axiom`, `Definition`, `Theorem`, `Opaque`,
`Inductive`, `Quotient`, `MutualDefinitions`) and identical redeclaration: preserves `views`,
`transaction`, and `transaction_failed` with ZERO external `hNoMod'` assumption. -/
theorem declare_inner_views_frame
    {inp inp1 : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1)) :
    inp1.views = inp.views ∧ inp1.transaction = inp.transaction ∧
    inp1.transaction_failed = inp.transaction_failed := by
  have finish {i o r} (h : parse.Input.finish_package i r = Result.ok (.Ok (), o)) :
      InputOuterEq o i := by
    unfold parse.Input.finish_package at h
    unwind h
    all_goals cases Result.ok_injective h
    exact InputOuterEq.refl _
  rcases declare_inner_arms h with ⟨_, rfl⟩ | ⟨_, arm⟩
  · exact ⟨rfl, rfl, rfl⟩
  · cases d with
    | Axiom _ _ =>
      obtain ⟨_, _, run⟩ := arm
      exact input_install_views_frame run
    | Definition _ _ _ _ | Theorem _ _ | Opaque _ _ _ =>
      obtain ⟨_, _, _, run⟩ := arm
      exact input_install_views_frame run
    | Inductive _ =>
      obtain ⟨_, run, last⟩ := arm
      exact ((finish last).trans (inductive_add_typed_outer_eq run)).vtf
    | Quotient _ _ =>
      obtain ⟨_, _, _, _, _, _, _, run, last⟩ := arm
      exact ((finish last).trans (quotient_declare_outer_eq run)).vtf
    | MutualDefinitions _ _ =>
      exact (mutual_definition_block_outer_eq arm).1.vtf

/-- `declaration.Input.declare` on acceptance with no module active: `declare_ok_cases` without the
registration, the views kept and the transaction live. -/
theorem declare_ok_dispatch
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
  obtain ⟨checked, ready, inner, arms⟩ := declare_ok_cases h
  obtain ⟨hvw, _, htf⟩ := declare_inner_views_frame inner
  rcases arms with ⟨hid, rfl, rfl⟩ | ⟨hid, arm, ⟨_, rfl⟩ | ⟨active, _⟩⟩
  · exact ⟨ready, ready, rfl, inner, .inl ⟨hid, rfl⟩⟩
  · exact ⟨ready, htf.trans ready, hvw, inner, .inr ⟨hid, arm⟩⟩
  · unfold parse.views.Input.in_module at active
    simp [hvw, hNoMod, core.option.Option.is_some] at active

end Layered.Check
