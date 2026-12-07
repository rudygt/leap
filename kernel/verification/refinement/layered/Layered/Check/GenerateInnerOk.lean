import Layered.Check.GenerateStages
import Layered.Check.StageObligations
import Layered.Check.StageKnown
import Layered.Check.RecursorCounts

/-!
# `generate_inner` End to End

`inductive.rs:generate_inner` on a block without nested occurrences, from the input's invariants.
The phases run on checkers built over the input; between phases the checker is taken apart, the
input's environment gains the block's rows, and the next checker continues from the earlier one's
store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)


/-- A continuing checker caches no gadgets. -/
theorem checker_continuing_gadgets {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {locals : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    (h : check.Checker.continuing t ev ctx s params unsafe_ locals lb = ok ck) : ck.gadgets = none := by
  unfold check.Checker.continuing at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

include hF in
/-- The second phase of `generate_inner` (`inductive.rs:1020-1035`): a checker continuing from the first
phase's locals over the environment with the formers, at the captured context `ctx` and the selected store
`s`, checks the constructors, which are declared. -/
theorem generate_phase2 {rows1 : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {captured taken : parse.Input} {ctx : synthetic.Context}
    {s : nbe.Store} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {params levels names : Slice U32} {np : Usize} {v : alloc.vec.Vec U32}
    {unsafe_ : Bool}
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en) (ho1 : OuterOK rows ck1.en)
    (hEL : EnvOK ck1.en.t taken.env synthetic.Context.LIVE rows1) (hE1 : EnvOK ck1.en.t taken.env ctx rows1)
    (hsub1 : ∀ n d, rows n = some d → rows1 n = some d)
    (hnames : ArenaExtends ck1.en.env.names taken.env.names)
    {kn2 : nbe.Known} (hkn : nbe.Known.new taken.env ctx = ok kn2) (hKO : KnownOK taken.env ctx kn2)
    (hreuse : (ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) → kn2 = ck1.en.known ∧
      ∀ n, NativeMatch ck1.en.t ck1.en.env ck1.en.context n → NativeMatch ck1.en.t taken.env ctx n)
    (hck : captured.checks = ck1.en.s) (hsel : parse.Input.package_store captured ctx = ok (s, taken))
    {ck2 : check.Checker}
    (hc2 : check.Checker.continuing ck1.en.t taken.env ctx s v unsafe_ ck1.en.locals
      ck1.en.local_binders = ok ck2)
    (native : NativeOK (engineWorld ck2.en) ⟨s, taken.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = ok ck1.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck1.en.s, taken.env⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (hsafe : ∀ c ∈ ctors.val, c.d.unsafe_ = unsafe_)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck1.en.t.scope.nodes)
    {res : U32} {ul : Lvl} (hrl : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    {pqs : List (U32 × RawTerm)} (hps : OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs)
    (hvfp : ValueFree ck1.en.locals pqs) {refl : Bool} {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {ck3 : check.Checker}
    (hcc : inductive.check_ctors ck2 ctors inds params levels res names .Positive = ok (.Ok (refl, shapes), ck3))
    {inp2 : parse.Input}
    (hdc : inductive.declare_constructors { taken with t := ck3.en.t, checks := ck3.en.s } ctors np = ok (.Ok (), inp2))
    (hfs : ∀ c ∈ ctors.val, DeclFacts ck1.en.t taken.env c.d ∧ c.fields.val ≤ 2 ^ 32) :
    ∃ (G3 : Ghost) (Δ2 : Ctx), Inv (engineWorld ck3.en) G3 Δ2 ck3.en ∧ OuterOK rows1 ck3.en ∧
      ((ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) →
        WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
      ck3.en.env = taken.env ∧ ck3.en.context = ctx ∧ ck3.en.known = kn2 ∧ ck3.en.«meta».val = [] ∧
      Δ2.params = v.val ∧ Δ2.unsafe_ = unsafe_ ∧ Δ2.partial_ = false ∧
      ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧ ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added) ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = taken.env ∧ ck0.en.context = ctx ∧
        CtorCert rows1 (engineWorld ck3.en) G3.locals Δ2 ck0 ck3 x inds params levels ul .Positive sh)
        ctors.val shapes.val ∧
      inp2 = { taken with t := ck3.en.t, checks := ck3.en.s, env := inp2.env } ∧ inp2.env.names = taken.env.names ∧
      inp2.env.name_map = taken.env.name_map ∧ inp2.env.name_keys = taken.env.name_keys ∧
      inp2.env.name_intern = taken.env.name_intern ∧
      (∀ (n : U32) (d : env.Decl), rows1 n = some d → (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) n = some d) ∧
      EnvOK ck3.en.t inp2.env ctx (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) ∧
      EnvOK ck3.en.t inp2.env synthetic.Context.LIVE (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) ∧ ck3.en.s.generation = s.generation ∧ ck3.en.s.native = ck2.en.s.native ∧
      ck3.en.s.verdict_known = ck2.en.s.verdict_known := by
  have hk2 : ck2.en.known = kn2 := Result.ok_injective ((checker_continuing_fields hc2).2.2.2.symm.trans hkn)
  obtain ⟨G2, Δ2', hinv2, hX2, ho2, hloc2, ht2, hev2, hctx2, hm2, hpar2, huns2, hpart2⟩ :
      ∃ G2 Δ2', Inv (engineWorld ck2.en) G2 Δ2' ck2.en ∧
        ((ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) →
          WorldExtends (engineWorld ck1.en) (engineWorld ck2.en)) ∧ OuterOK rows1 ck2.en ∧ ck2.en.locals = ck1.en.locals ∧
        ck2.en.t = ck1.en.t ∧ ck2.en.env = taken.env ∧ ck2.en.context = ctx ∧ ck2.en.«meta».val = [] ∧
        Δ2'.params = v.val ∧ Δ2'.unsafe_ = unsafe_ ∧ Δ2'.partial_ = false := by
    by_cases hr : ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation
    · obtain ⟨rfl, hauth⟩ := hreuse hr
      obtain ⟨G2, Δ2', hinv2, ho2, hX, -, hloc2, -, ht2, hev2, hctx2, hm2, -, hpar2, huns2, hpart2⟩ :=
        phase_selected hinv1 ho1 hE1 hsub1 hnames hkn hKO hauth hck hsel native nativeOld hNat hc2
      exact ⟨G2, Δ2', hinv2, fun _ => hX, ho2, hloc2, ht2, hev2, hctx2, hm2, hpar2, huns2, hpart2⟩
    · obtain ⟨g, hg, hne⟩ : ∃ g, ck1.en.s.generation = some g ∧ g ≠ ctx.generation := by
        cases hgen : ck1.en.s.generation with
        | none => exact absurd (.inl hgen) hr
        | some g => exact ⟨g, rfl, fun e => hr (.inr (by rw [hgen, e]))⟩
      obtain ⟨G2, Δ2', hinv2, ho2, -, hloc2, -, ht2, hev2, hctx2, -, hm2, -, hpar2, huns2, hpart2⟩ :=
        phase_selected_reset ho1 hE1 hkn hKO hck hg hne hsel native nativeOld hNat hc2
      exact ⟨G2, Δ2', hinv2, fun h => absurd h hr, ho2, hloc2, ht2, hev2, hctx2, hm2, hpar2, huns2, hpart2⟩
  obtain ⟨G3, hq3, -, hm3, hcerts⟩ := check_ctors_ok hF hcc
    (fun x hx => ⟨(hsafe x hx).trans huns2.symm, ho2.decodes (by rw [ht2]; exact hctys x hx)⟩) hinv2 ho2 hm2
    (by rw [ht2]; exact hrl) (by rw [ht2, hloc2]; exact hps) (by rw [hloc2]; exact hvfp)
    (fun g hg => by rw [checker_continuing_gadgets hc2] at hg; cases hg)
  have hev3 : ck3.en.env = taken.env := by rw [hq3.env, hev2]
  have hctx3 : ck3.en.context = ctx := by rw [hq3.context, hctx2]
  have hE3 : EnvOK ck3.en.t taken.env ctx rows1 := by
    have := hq3.outer.env; rw [hev3, hctx3] at this; exact this
  have hxN3 : ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes := by
    have := hq3.xN; rw [ht2] at this; exact this
  have hxL3 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels := by
    have := hq3.xL; rw [ht2] at this; exact this
  have hEL3 : EnvOK ck3.en.t taken.env synthetic.Context.LIVE rows1 :=
    hEL.grow hxN3 ho1.levels.mem hq3.outer.levels.mem hxL3
  have hcs : ∀ c ∈ ctors.val, DeclFacts ck3.en.t taken.env c.d ∧ c.fields.val ≤ 2 ^ 32 := fun c hc => by
    obtain ⟨⟨⟨raw, hr, h0⟩, h2, h3⟩, h4⟩ := hfs c hc
    exact ⟨⟨⟨raw, hr.mono hxN3, h0⟩, h2, h3⟩, h4⟩
  obtain ⟨hinp2, hn2, hm2', hk2', hi2', hsub2, hE2⟩ := declare_constructors_ok hdc hE3 hcs
  obtain ⟨-, -, -, -, -, -, hEL2⟩ := declare_constructors_ok hdc hEL3 hcs
  obtain ⟨added, hadd⟩ := hq3.locals
  refine ⟨G3, Δ2', hq3.inv, hq3.outer, fun h => (hX2 h).trans hq3.wx, hev3, hctx3, by rw [hq3.known]; exact hk2, hm3,
    hpar2, huns2, hpart2, hxN3, hxL3, ⟨added, by rw [hadd, hloc2]⟩,
    hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, by rw [he, hev2], by rw [hc, hctx2], hcert⟩,
    by rw [hinp2], hn2, hm2', hk2', hi2', hsub2, hE2, hEL2,
    hq3.generation.trans (checker_continuing_generation hc2), hq3.native, hq3.verdictKnown⟩

#print axioms generate_phase2

include hF in
/-- The third phase of `generate_inner` (`inductive.rs:1036-1048`): a checker continuing from the second
phase's locals over the environment with the constructors, at the captured context `ctx` and the selected
store `s`, decides whether the family eliminates only
into `Prop`. -/
theorem generate_phase3 {rows1 rows2 : U32 → Option env.Decl} {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {captured taken : parse.Input} {ctx : synthetic.Context} {s : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32}
    {v : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en) (ho3 : OuterOK rows1 ck3.en)
    (hE2 : EnvOK ck3.en.t taken.env ctx rows2) (hsub2 : ∀ n d, rows1 n = some d → rows2 n = some d)
    (hnames : ArenaExtends ck3.en.env.names taken.env.names)
    {kn4 : nbe.Known} (hkn : nbe.Known.new taken.env ctx = ok kn4) (hKO : KnownOK taken.env ctx kn4)
    (hreuse : (ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation) → kn4 = ck3.en.known ∧
      ∀ n, NativeMatch ck3.en.t ck3.en.env ck3.en.context n → NativeMatch ck3.en.t taken.env ctx n)
    (hck : captured.checks = ck3.en.s) (hsel : parse.Input.package_store captured ctx = ok (s, taken))
    {ck4 : check.Checker}
    (hc4 : check.Checker.continuing ck3.en.t taken.env ctx s v unsafe_ ck3.en.locals
      ck3.en.local_binders = ok ck4)
    (native : NativeOK (engineWorld ck4.en) ⟨s, taken.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = ok ck3.en.s.verdict_known →
      NativeOK (engineWorld ck4.en) ⟨ck3.en.s, taken.env⟩)
    (hNat : ∀ n, (engineWorld ck4.en).authorized n → NatReservedOK (engineWorld ck4.en))
    {res : U32} {b : Bool} {ck5 : check.Checker}
    (heo : inductive.eliminates_only_into_prop ck4 inds ctors params res = ok (.Ok b, ck5))
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck3.en.t.scope.nodes)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck3.en.t.scope.nodes ck3.en.locals) params.val pqs) :
    ∃ (G5 : Ghost) (Δ4 : Ctx), Inv (engineWorld ck5.en) G5 Δ4 ck5.en ∧ OuterOK rows2 ck5.en ∧
      ((ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation) →
        WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) ∧
      ck5.en.env = taken.env ∧ ck5.en.context = ctx ∧ ck5.en.known = kn4 ∧ ck5.en.«meta».val = [] ∧
      Δ4.params = v.val ∧ Δ4.unsafe_ = unsafe_ ∧ Δ4.partial_ = false ∧
      ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧ ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      (b = false → term.Terms.positive ck3.en.t res = ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ4 ck5.en rc params.val.length pqs)) ∧
      ck5.en.s.generation = s.generation ∧ ck5.en.s.native = ck4.en.s.native ∧
      ck5.en.s.verdict_known = ck4.en.s.verdict_known := by
  have hk4 : ck4.en.known = kn4 := Result.ok_injective ((checker_continuing_fields hc4).2.2.2.symm.trans hkn)
  obtain ⟨G4, Δ4, hinv4, hX4, ho4, hloc4, ht4, hev4, hctx4, hm4, hpar4, huns4, hpart4⟩ :
      ∃ G4 Δ4, Inv (engineWorld ck4.en) G4 Δ4 ck4.en ∧
        ((ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation) →
          WorldExtends (engineWorld ck3.en) (engineWorld ck4.en)) ∧ OuterOK rows2 ck4.en ∧ ck4.en.locals = ck3.en.locals ∧
        ck4.en.t = ck3.en.t ∧ ck4.en.env = taken.env ∧ ck4.en.context = ctx ∧ ck4.en.«meta».val = [] ∧
        Δ4.params = v.val ∧ Δ4.unsafe_ = unsafe_ ∧ Δ4.partial_ = false := by
    by_cases hr : ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation
    · obtain ⟨rfl, hauth⟩ := hreuse hr
      obtain ⟨G4, Δ4, hinv4, ho4, hX, -, hloc4, -, ht4, hev4, hctx4, hm4, -, hpar4, huns4, hpart4⟩ :=
        phase_selected hinv3 ho3 hE2 hsub2 hnames hkn hKO hauth hck hsel native nativeOld hNat hc4
      exact ⟨G4, Δ4, hinv4, fun _ => hX, ho4, hloc4, ht4, hev4, hctx4, hm4, hpar4, huns4, hpart4⟩
    · obtain ⟨g, hg, hne⟩ : ∃ g, ck3.en.s.generation = some g ∧ g ≠ ctx.generation := by
        cases hgen : ck3.en.s.generation with
        | none => exact absurd (.inl hgen) hr
        | some g => exact ⟨g, rfl, fun e => hr (.inr (by rw [hgen, e]))⟩
      obtain ⟨G4, Δ4, hinv4, ho4, -, hloc4, -, ht4, hev4, hctx4, -, hm4, -, hpar4, huns4, hpart4⟩ :=
        phase_selected_reset ho3 hE2 hkn hKO hck hg hne hsel native nativeOld hNat hc4
      exact ⟨G4, Δ4, hinv4, fun h => absurd h hr, ho4, hloc4, ht4, hev4, hctx4, hm4, hpar4, huns4, hpart4⟩
  obtain ⟨G5, hq5, hb⟩ := eliminates_only_into_prop_ok hF heo hinv4 ho4 hm4
    (fun c hc => by rw [ht4]; exact hctys c hc) (by rw [ht4, hloc4]; exact hps)
  have hxN : ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes := by
    have := hq5.xN; rw [ht4] at this; exact this
  have hxL : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels := by
    have := hq5.xL; rw [ht4] at this; exact this
  refine ⟨G5, Δ4, hq5.inv, hq5.outer, fun h => (hX4 h).trans hq5.wx, by rw [hq5.env, hev4], by rw [hq5.context, hctx4],
    by rw [hq5.known]; exact hk4, by rw [hq5.«meta»]; exact hm4, hpar4, huns4, hpart4, hxN, hxL,
    fun hb0 => ?_, hq5.generation.trans (checker_continuing_generation hc4), hq5.native, hq5.verdictKnown⟩
  rcases hb hb0 with h | h | ⟨h1, c0, rc, hc0, hr, hf⟩
  · left; rw [ht4] at h; exact h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, c0, rc, hc0, by rw [ht4] at hr; exact hr, hf⟩)

#print axioms generate_phase3

/-- A telescope walk of `check_ctor` appends one bound handle per step. -/
theorem ctorTele_grow {nodes : Nat → Option expr_ast.Node} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32} (h : CtorTele nodes (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    ∃ rest, s''.1 = s.1 ++ rest := by
  induction h with
  | stop => exact ⟨[], by simp⟩
  | pi _ hp _ ih =>
    obtain ⟨_, q, _, _, hs', -⟩ := hp
    obtain ⟨rest, hr⟩ := ih
    exact ⟨q :: rest, by rw [hr, hs']; simp⟩

/-- A `Positive` telescope walk of `check_ctor` over a closed constructor type, after the block's scoped
parameters, records shapes that each denote a closed raw term: a recursive field's shape binds the
parameters, the earlier fields and its arguments over its family. -/
theorem ctorTele_shapes {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {pqs : List (U32 × RawTerm)}
    (hps : List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) ps.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs)
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (arenaCell ckF.en.t.scope.nodes) (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls)
      s e xs s'' ef) :
    ∀ re, RawTermDenotes (arenaCell ckF.en.t.scope.nodes) e re → (∀ i, ¬ FreeIn i re) →
      TeleScoped (fun _ => False) s.1 → (s.1.length ≤ np.val → s.1 = pqs.take s.1.length) →
      (∀ rest, s''.1 = s.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) xs rest) →
      ∀ rs, List.Forall₂ (ShapeDen ckF.en.t.scope.nodes) s.2.2.val rs →
        (∀ rsh n, some (rsh, n) ∈ rs → ∀ i, ¬ FreeIn i rsh) →
        ∃ rs', List.Forall₂ (ShapeDen ckF.en.t.scope.nodes) s''.2.2.val rs' ∧
          ∀ rsh n, some (rsh, n) ∈ rs' → ∀ i, ¬ FreeIn i rsh := by
  induction h with
  | stop => exact fun _ _ _ _ _ _ rs h hc => ⟨rs, h, hc⟩
  | @pi s s' s'' e a b x ef xs hc hp ht ih =>
    intro re hre hcl hTs hpre hrest rs hrs hrsc
    obtain ⟨ck0, q, ra, d, hs', -, -, -, -, hra, -, hP, hFd⟩ := hp
    obtain ⟨ra0, rb0, hre0, hra0, hrb0⟩ := raw_inv hc hre
    subst hre0
    obtain rfl := RawTermDenotes.functional hra hra0
    -- the bound handle's local
    obtain ⟨r', hr'⟩ := ctorTele_grow ht
    have hvq : VarOK ckF.en.t.scope.nodes ckF.en.locals x q ∧
        ∀ rest, s''.1 = s'.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) xs rest := by
      have h1 := hrest (q :: r') (by rw [hr', hs']; simp)
      cases h1 with
      | cons hx hxs =>
        refine ⟨hx, fun rest hrs' => ?_⟩
        have : rest = r' := by
          rw [hr'] at hrs'
          exact (List.append_cancel_left hrs').symm
        rw [this]
        exact hxs
    have hraS : ∀ i, FreeIn i (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) →
        addQs (fun _ => False) s.1 i.val := fun i hi => by
      rcases freeIn_substBlock hi with h | ⟨y, hy, h⟩
      · exact (hcl i (.inl h)).elim
      · obtain ⟨p, hp, rfl⟩ := freeIn_frees hy h
        exact .inr ⟨p, hp, rfl⟩
    have hrb0c : ∀ i, ¬ FreeIn i rb0 := fun i hi => hcl i (.inr hi)
    by_cases hlt : s.1.length < np.val
    · -- a parameter: the block's next parameter
      obtain ⟨hpx, -, hsh, -⟩ := hP hlt
      have hpl : s.1.length < pqs.length := by
        rw [← hps.length_eq]; exact (List.getElem?_eq_some_iff.mp hpx).1
      obtain ⟨qp, hqp, hvp⟩ := forall₂_getElem?_some hps hpx
      obtain rfl := VarOK.functional hvq.1 hvp
      have hs1 : s'.1 = pqs.take s'.1.length := by
        rw [hs', hpre (Nat.le_of_lt hlt), List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left (Nat.le_of_lt hpl), List.take_add_one, hqp]
        simp
      exact ih rb0 hrb0 hrb0c (by rw [hs1]; exact hTP.take _) (fun _ => hs1) hvq.2 rs (by rw [hsh]; exact hrs)
        hrsc
    · obtain ⟨-, -, -, ⟨g, -, hUn⟩, -, hpos⟩ := hFd (Nat.le_of_not_lt hlt)
      have hqS : ∀ i, FreeIn i q.2 → addQs (fun _ => False) s.1 i.val := fun i hi =>
        hraS i (freeIn_unannotates hUn hi)
      have hTs' : TeleScoped (fun _ => False) s'.1 := by
        rw [hs']; exact hTs.append ⟨hqS, trivial⟩
      have hpre' : s'.1.length ≤ np.val → s'.1 = pqs.take s'.1.length := fun hle => by
        rw [hs', List.length_append, List.length_singleton] at hle
        omega
      obtain ⟨cA, cB, nm, po, -, -, -, -, -, -, -, -, -, hxN, -, hlB, ⟨-, hscope⟩, hsh⟩ := hpos rfl
      rcases hsh with ⟨-, hsh, -⟩ | ⟨fam, xs', i3, pps, rfam, hpo, hsh, -, hpps, hfam, hi3⟩
      · exact ih rb0 hrb0 hrb0c hTs' hpre' hvq.2 (rs ++ [none])
          (by rw [hsh]; exact List.rel_append hrs (.cons trivial .nil))
          (fun rsh n hm i => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hrsc rsh n hm i
            · simp at hm)
      · -- a recursive field: its shape is closed
        obtain ⟨ps', raw', hxs', hfam', hT, hR⟩ := hscope hTs hraS fam xs' hpo
        obtain rfl := RawTermDenotes.functional hfam (hfam'.mono hxN)
        have hpq : pps = ps' :=
          forall₂_varOK_functional hpps (by simpa using hxs'.imp fun _ _ hv => hv.grow hxN hlB)
        subst hpq
        have hclosed : ∀ i, ¬ FreeIn i (bindRaw false (s.1 ++ pps) rfam) := by
          intro i hi
          rw [bindRaw_append] at hi
          exact bindRaw_scoped hTs (fun j hj => bindRaw_scoped hT hR j hj) i hi
        exact ih rb0 hrb0 hrb0c hTs' hpre' hvq.2 (rs ++ [some (bindRaw false (s.1 ++ pps) rfam, xs'.len.val)])
          (by rw [hsh]; exact List.rel_append hrs (.cons ⟨hi3, rfl⟩ .nil))
          (fun rsh n hm i => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hrsc rsh n hm i
            · simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, -⟩ := hm
              exact hclosed i)

/-- The constructors' certificates of `check_ctors` over closed constructor types, after the block's
scoped parameters, give the raw constructors `recursor_declarations` reads, with closed types and
shapes. -/
theorem ctorRaw_of_certs {W : World} {T : LocalTable} {Δ : Ctx} {ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {ul : Lvl} {Q : check.Checker → Prop}
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck'.en.t.scope.nodes ck'.en.locals) params.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs) :
    ∀ {cs : List inductive.Ctor} {shs : List (alloc.vec.Vec (Option (U32 × Usize)))},
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, Q ck0 ∧
        CtorCert rows W T Δ ck0 ck' x inds params levels ul .Positive sh) cs shs →
      (∀ c ∈ cs, ∃ raw, RawTermDenotes (arenaCell ck'.en.t.scope.nodes) c.d.ty raw ∧ ∀ i, ¬ FreeIn i raw) →
      ∃ crs, List.Forall₂ (CtorRaw ck'.en.t.scope.nodes) (cs.zip shs) crs ∧
        ∀ cr ∈ crs, (∀ i, ¬ FreeIn i cr.2.1) ∧ ∀ rsh n, some (rsh, n) ∈ cr.2.2 → ∀ i, ¬ FreeIn i rsh
  | _, _, .nil, _ => ⟨[], .nil, fun _ h => by cases h⟩
  | c :: cs, sh :: shs, .cons ⟨_, _, i0, xs, qsF, _, _, _, hi0, _, hrun, _, hT, _⟩ t, hty => by
    obtain ⟨raw, hr, hcl⟩ := hty c List.mem_cons_self
    obtain ⟨rs, hrs, hrsc⟩ := ctorTele_shapes hps hTP hT raw hr hcl trivial
      (fun _ => by simp) (fun rest he => by simp only [List.nil_append] at he; rw [← he]; exact hrun.1) [] .nil
      (fun _ _ h => by cases h)
    obtain ⟨crs, hcrs, hcrsc⟩ := ctorRaw_of_certs hps hTP t fun c' hc' => hty c' (List.mem_cons_of_mem _ hc')
    refine ⟨(c, raw, rs) :: crs, .cons ⟨rfl, hr, hrs⟩ hcrs, fun cr hcr => ?_⟩
    rcases List.mem_cons.mp hcr with rfl | hcr
    · exact ⟨hcl, hrsc⟩
    · exact hcrsc cr hcr

/-- The eliminator universe of a family that may eliminate into any sort (`inductive.rs:1049-1056`):
a fresh universe name, interned into the environment, and its level, interned into the term store. -/
theorem elim_universe_ok {rows' : U32 → Option env.Decl} {t t' : term.Terms} {ev ev' : env.Environment}
    {ps : Slice U32} {n elim : U32}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows') (hfu : inductive.fresh_universe ev ps = ok (n, ev'))
    (hl : term.Terms.level t (level_ast.Univ.Param n) = ok (elim, t')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧ t'.scope = t.scope ∧
      ArenaExtends t.u.levels t'.u.levels ∧ arenaCell t'.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      EnvOK t' ev' synthetic.Context.LIVE rows' ∧ ArenaExtends ev.names ev'.names := by
  obtain ⟨hk, hg, hkeep, hc⟩ := fresh_universe_interns hfu
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : t'.scope = t.scope := by rw [ht']
  refine ⟨hok', hlw', hinst', hsc, hxL, hcell, ?_, (hkeep hE.namesWF).2⟩
  exact (hE.intern hk hg hkeep hc).grow (by rw [hsc]; exact ArenaExtends.refl _) hlw.mem hlw'.mem hxL

/-- The fourth phase of `generate_inner` (`inductive.rs:1057-1060`): a fresh checker over the term store
and the environment with the eliminator universe, under the recursors' universe parameters, at the
captured context `ctx` and the selected store `s`. -/
theorem generate_phase4 {rows2 : U32 → Option env.Decl} {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx}
    {captured taken : parse.Input} {ctx : synthetic.Context} {s : nbe.Store}
    {v1 : alloc.vec.Vec U32} {unsafe_ : Bool} {ck7 : check.Checker}
    (hinv5 : Inv (engineWorld ck5.en) G5 Δ5 ck5.en) (ho5 : OuterOK rows2 ck5.en)
    (hok7 : StoreOK taken.t.u.levels taken.t.scope) (hlw7 : LevelArenaWF taken.t.u.levels) (hinst7 : InstOK taken.t)
    (hE7 : EnvOK taken.t taken.env ctx rows2)
    (hxN7 : ArenaExtends ck5.en.t.scope.nodes taken.t.scope.nodes)
    (hxL7 : ArenaExtends ck5.en.t.u.levels taken.t.u.levels)
    (hnames7 : ArenaExtends ck5.en.env.names taken.env.names)
    {kn7 : nbe.Known} (hkn7 : nbe.Known.new taken.env ctx = ok kn7) (hKO7 : KnownOK taken.env ctx kn7)
    (hreuse : (ck5.en.s.generation = none ∨ ck5.en.s.generation = some ctx.generation) → kn7 = ck5.en.known ∧
      ∀ n, NativeMatch ck5.en.t ck5.en.env ck5.en.context n → NativeMatch taken.t taken.env ctx n)
    (hck : captured.checks = ck5.en.s) (hsel : parse.Input.package_store captured ctx = ok (s, taken))
    (hws : check.Checker.with_safety taken.t taken.env ctx s v1 unsafe_ = ok ck7)
    (native : NativeOK (engineWorld ck7.en) ⟨s, taken.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = ok ck5.en.s.verdict_known →
      NativeOK (engineWorld ck7.en) ⟨ck5.en.s, taken.env⟩)
    (hNat : ∀ n, (engineWorld ck7.en).authorized n → NatReservedOK (engineWorld ck7.en)) :
    ∃ (G7 : Ghost) (Δ7 : Ctx), Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ OuterOK rows2 ck7.en ∧
      ((ck5.en.s.generation = none ∨ ck5.en.s.generation = some ctx.generation) →
        WorldExtends (engineWorld ck5.en) (engineWorld ck7.en)) ∧
      StoreInv (engineWorld ck7.en) G7 ck7.en.s taken.env ∧
      ck7.en.t = taken.t ∧ ck7.en.env = taken.env ∧ ck7.en.context = ctx ∧ ck7.en.known = kn7 ∧
      ck7.en.locals.val = [] ∧ ck7.en.«meta».val = [] ∧ Δ7.params = v1.val ∧ Δ7.unsafe_ = unsafe_ ∧
      Δ7.partial_ = false := by
  by_cases hr : ck5.en.s.generation = none ∨ ck5.en.s.generation = some ctx.generation
  · obtain ⟨rfl, hauth7⟩ := hreuse hr
    obtain ⟨G7, Δ7, hinv7, ho7, hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7, -⟩ :=
      phase_selected_fresh hinv5 ho5 hok7 hlw7 hinst7 hE7 (fun _ _ h => h) hxN7 hxL7 hnames7 hkn7 hKO7 hauth7
        hck hsel native nativeOld hNat hws
    exact ⟨G7, Δ7, hinv7, ho7, fun _ => hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7⟩
  · obtain ⟨g, hg, hne⟩ : ∃ g, ck5.en.s.generation = some g ∧ g ≠ ctx.generation := by
      cases hgen : ck5.en.s.generation with
      | none => exact absurd (.inl hgen) hr
      | some g => exact ⟨g, rfl, fun e => hr (.inr (by rw [hgen, e]))⟩
    obtain ⟨G7, Δ7, hinv7, ho7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7, -⟩ :=
      phase_selected_fresh_reset hok7 hlw7 hinst7 hE7 hkn7 hKO7 hck hg hne hsel native nativeOld hNat hws
    exact ⟨G7, Δ7, hinv7, ho7, fun h => absurd h hr, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7⟩

#print axioms generate_phase4

/-- The last phase of `generate_inner` (`inductive.rs:1061-1072`): the generated recursors are declared
without their rules, the computation rules are checked, and the rules are installed, resetting the
checking store but its verdict map and key, whose positive entries come from the stage's store or its base
verdicts. -/
theorem generate_phase5 (hccr : ComputationRulesFrame) {rows2 : U32 → Option env.Decl} {inpD : parse.Input}
    {t9 : term.Terms} {e : env.Environment} {decls : Slice env.Decl}
    {v2 : alloc.vec.Vec env.Decl} {inp3 inp4 inp5 : parse.Input}
    (hok9 : StoreOK t9.u.levels t9.scope) (hlw9 : LevelArenaWF t9.u.levels) (hinst9 : InstOK t9)
    (hE9 : EnvOK t9 e synthetic.Context.LIVE rows2) (hrows : ∀ d ∈ decls.val, RowOK t9 e d)
    (hwr : inductive.without_rules decls = ok v2)
    (htD : inpD.t = t9) (heD : inpD.env = e)
    (hdc : inductive.declare inpD (alloc.vec.Vec.deref v2) = ok (.Ok (), inp3))
    (hcr : inductive.check_computation_rules inp3 decls = ok (.Ok (), inp4))
    (hir : inductive.install_rules inp4 decls = ok inp5) :
    StoreOK inp5.t.u.levels inp5.t.scope ∧ LevelArenaWF inp5.t.u.levels ∧ InstOK inp5.t ∧
      ArenaExtends t9.scope.nodes inp5.t.scope.nodes ∧ ArenaExtends t9.u.levels inp5.t.u.levels ∧
      inp5.env.names = e.names ∧ inp5.env.name_map = e.name_map ∧ inp5.env.name_keys = e.name_keys ∧
      inp5.env.name_intern = e.name_intern ∧
      (∀ W, NativeOK W ⟨inp5.checks, inp5.env⟩ → StoreInv W Ghost.init inp5.checks inp5.env) ∧
      (∀ (n : U32) (d0 : env.Decl), rows2 n = some d0 →
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) n
          = some d0) ∧
      EnvOK inp5.t inp5.env synthetic.Context.LIVE
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) ∧
      VerdictsFrom inp5.checks inpD.checks inpD.base_verdicts ∧
      inp5 = { inpD with
        t := inp5.t
        env := inp5.env
        checks := inp5.checks
        context := inp5.context
        context_source := inp5.context_source
        context_reset := inp5.context_reset
        generations := inp5.generations } := by
  have hv2 : (alloc.vec.Vec.deref v2).val = decls.val.map clearRules := by
    rw [← without_rules_val hwr]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  obtain ⟨hinp3, hn3, hm3, hk3, hi3, hnot3, hE3⟩ := declare_ok hdc (by rw [heD]; exact hE9) (fun d hd => by
    rw [hv2] at hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
    rw [heD]; exact (hrows d0 hd0).clear_rules)
  have ht3 : inp3.t = t9 := by rw [hinp3]; exact htD
  obtain ⟨hok4, hlw4, hinst4, hxN4, hxL4, hprov4⟩ :=
    hccr inp3 inp4 decls hcr (by rw [ht3]; exact hok9) (by rw [ht3]; exact hlw9) (by rw [ht3]; exact hinst9)
  have hinp4 := (check_computation_rules_frame hcr).fields
  rw [ht3] at hxN4 hxL4
  have hev4 : inp4.env = inp3.env := by rw [hinp4]
  have hE4 : EnvOK inp4.t inp4.env synthetic.Context.LIVE
      ((alloc.vec.Vec.deref v2).val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) := by
    rw [hev4]; exact hE3.grow hxN4 hlw9.mem hlw4.mem hxL4
  obtain ⟨ht5, hn5, hm5, hk5, hi5, ⟨fresh5, -, hch5⟩, guarded5, hE5, hinp5⟩ := install_rules_ok hir hE4 (fun d hd =>
    (hrows d hd).mono hxN4 hlw9.mem hlw4.mem hxL4 (by rw [hev4, hn3, heD]))
  have hfold := foldl_update_clearRules decls.val rows2
  rw [hv2, hfold] at hE5
  refine ⟨by rw [ht5]; exact hok4, by rw [ht5]; exact hlw4, by rw [ht5]; exact hinst4, by rw [ht5]; exact hxN4,
    by rw [ht5]; exact hxL4, by rw [hn5, hev4, hn3, heD], by rw [hm5, hev4, hm3, heD], by rw [hk5, hev4, hk3, heD],
    by rw [hi5, hev4, hi3, heD],
    fun W => guarded5 W inp5.env, fun n d0 hd0 => ?_, by rw [ht5]; exact hE5, ?_, ?_⟩
  rotate_left
  · intro m hm
    rw [hch5] at hm ⊢
    have h3 : inp3.checks = inpD.checks ∧ inp3.base_verdicts = inpD.base_verdicts := by rw [hinp3]; exact ⟨rfl, rfl⟩
    rw [← h3.1, ← h3.2]
    exact hprov4 m hm
  · rw [hinp5, hinp4, hinp3]
  have hnm := hnot3 n d0 hd0
  rw [hv2, List.map_map] at hnm
  simp only [Function.comp_def, clearRules_name] at hnm
  rw [foldl_update_not_mem decls.val rows2 hnm]
  exact hd0

#print axioms generate_phase5

/-- A recursor row whose type and rule right-hand sides are closed is admissible when its name is an
interned name, reserved names are safe, and it is not partial. -/
theorem RowOK.recursor {t : term.Terms} {ev : env.Environment} {d : env.Decl} {np ni nm nmin : Usize}
    {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : U32}
    (hk : d.kind = .Recursor np ni nm nmin rules k ind) (hty : TermClosed t d.ty)
    (hrhs : ∀ r ∈ rules.val, TermClosed t r.rhs)
    (hres : ∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts → d.unsafe_ = false)
    (hpart : d.«partial» = false) (hname : d.name.val < arenaLen ev.names) : RowOK t ev d := by
  refine ⟨hty, ?_, ?_, ?_, ?_, fun text hc ht => ⟨hres text hc ht, hpart⟩, hname, ?_⟩
  · intro _ _ h; rw [hk] at h; cases h
  · intro _ _ _ _ _ _ _ r h hm
    rw [hk] at h
    cases h
    exact hrhs r hm
  · intro _ _ _ _ _ _ _ _ _ h; rw [hk] at h; cases h
  · intro _ _ _ h; rw [hk] at h; cases h
  · intro _ h; rw [hk] at h; cases h

theorem mem_zipIdx_get {α : Type} : ∀ {l : List α} {k : Nat} {x : α × Nat}, x ∈ l.zipIdx k →
    k ≤ x.2 ∧ l[x.2 - k]? = some x.1
  | [], _, _, h => by cases h
  | a :: l, k, x, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_zipIdx_get h
      refine ⟨by omega, ?_⟩
      rw [show x.2 - k = (x.2 - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact h2

/-- The generated recursor rows are admissible when their types and rule right-hand sides are closed,
their names are interned, and a recursor with a reserved name belongs to a safe family. -/
theorem declOut_rowOK {self : inductive.Recursors} {inds : List inductive.Ind}
    {N : verified_arena.Arena expr_ast.Node} {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np nInds : Usize} {k : Bool}
    {t : term.Terms} {ev : env.Environment} {decls : List env.Decl}
    (hd : List.Forall₂ (DeclOut self inds N Pv Mv Miv P M Mi Rs Is np nInds k) decls (inds.zipIdx 0))
    (hcl : ∀ d ∈ decls, TermClosed t d.ty ∧ ∀ np ni nm nmin (rules : alloc.vec.Vec env.Rule) k ind,
      d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, TermClosed t r.rhs)
    (hnm : ∀ n ∈ self.names.val, n.val < arenaLen ev.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), self.names.val[i]? = some n → inds[i]? = some ind →
      ∀ text, arenaCell ev.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false) :
    ∀ d ∈ decls, RowOK t ev d := by
  intro d hdm
  have hd' := forall₂_imp_mem
    (S := fun a b => b ∈ inds.zipIdx 0 ∧ DeclOut self inds N Pv Mv Miv P M Mi Rs Is np nInds k a b) hd
    fun _ _ hab hb => ⟨hb, hab⟩
  obtain ⟨ik, hik, hD⟩ := forall₂_mem_left hd' hdm
  obtain ⟨iq, -, hname, -, hunsafe, hpart, -, rules, hk, -⟩ := hD
  obtain ⟨-, hget⟩ := mem_zipIdx_get hik
  rw [Nat.sub_zero] at hget
  obtain ⟨hty, hrhs⟩ := hcl d hdm
  exact RowOK.recursor hk hty (hrhs _ _ _ _ _ _ _ hk)
    (fun text hc ht => by rw [hunsafe]; exact hrsv ik.2 d.name ik.1 hname hget text hc ht) hpart
    (hnm _ (List.mem_of_getElem? hname))

#print axioms declOut_rowOK

include hF in
/-- `inductive::generate_inner` (`inductive.rs:991-1085`) on a non-nested block, along the calls of its run (`generate_inner_calls`). The input's cached context was captured fresh (`T`), its checking store and base verdicts hold their receipts, and its checking store satisfies the store invariant at the cached context. Each stage captures the context: the first capture returns the cached one, and every stage entry keeps a clean cache (`CacheTracked`), so each stage checker runs at a captured context whose known constants resolve as recorded and whose reserved `Nat` constructors are safe rows. A stage reuses the previous checker's store exactly when the two contexts share a generation, which makes them one context; otherwise its store starts afresh in its own world. Over an input whose term store and environment satisfy the invariants, the formers are checked and declared (phase 1), the constructors are checked and declared (phase 2), and whether the family eliminates only into `Prop` is decided (phase 3), with their certificates. The recursors' checker satisfies the premises of `recursor_declarations_ok` and runs `recursor_declarations` to the generated rows, whose types and rule right-hand sides are closed; the output's term store and environment satisfy the invariants, the positive verdicts of its checking store come from the input's checking store or its base verdicts, each under a key equal to the output's (`VerdictsFrom`), its name keys extend the input's, and its environment holds exactly the input's rows, the formers', the constructors' and the generated recursors'. -/
theorem generate_inner_ok (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hEI : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hntI : NameTablesOK inp.env)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < arenaLen inp.t.scope.nodes)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen inp.t.scope.nodes)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    (hcfs : ∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (hflags : ∀ c ∈ ctors.val, ∀ i ∈ inds.val, c.d.unsafe_ = i.d.unsafe_)
    (hrlen : inds.val.length ≤ recnames.val.length) (hrn : ∀ n ∈ recnames.val, n.val < arenaLen inp.env.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), recnames.val[i]? = some n → inds.val[i]? = some ind →
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false)
    -- the calls of the run
    {t : term.Terms} {i0 : inductive.Ind} {levels params names recps : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {res elim : U32} {ils : alloc.vec.Vec U32}
    {recursive reflexive b k : Bool} {decls : alloc.vec.Vec env.Decl}
    {ck0 ck1 ck2 ck3 ck4 ck5 ck7 ck8 : check.Checker} {before2 before3 : parse.Input} {t7 : term.Terms}
    {e7 : env.Environment} (p1 : PackageCapture { inp with t }) (p2 : PackageCapture before2)
    (p3 : PackageCapture before3) (p4 : PackageCapture { p3.taken with t := t7, env := e7, checks := ck5.en.s })
    {depCtx : synthetic.Context} {depInput declared checked out : parse.Input} {without : alloc.vec.Vec env.Decl}
    (hi0 : inds.val[0]? = some i0)
    (hpl : term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = ok (levels, t))
    (hws : check.Checker.with_safety p1.taken.t p1.taken.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = ok ck0)
    (hfd : inductive.check_formers_and_domains ck0 inds ctors i0.params (alloc.vec.Vec.new U32) =
      ok (.Ok (res, ils), ck1, params))
    (hrec : inductive.has_recursive_ctor ck1.en.t p1.taken.env ctors (alloc.vec.Vec.deref names) = ok recursive)
    (hdci : inductive.declare_checked_inductives { p1.taken with t := ck1.en.t, checks := ck1.en.s } inds ctors
      (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = ok (.Ok (), before2))
    (hc2 : check.Checker.continuing p2.taken.t p2.taken.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
      ck1.en.locals ck1.en.local_binders = ok ck2)
    (hcc : inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
      (alloc.vec.Vec.deref names) .Positive = ok (.Ok (reflexive, shapes), ck3))
    (hdc : inductive.declare_constructors { p2.taken with t := ck3.en.t, checks := ck3.en.s } ctors i0.params =
      ok (.Ok (), before3))
    (hc4 : check.Checker.continuing p3.taken.t p3.taken.env p3.ctx p3.selected i0.d.params i0.d.unsafe_
      ck3.en.locals ck3.en.local_binders = ok ck4)
    (heo : inductive.eliminates_only_into_prop ck4 inds ctors (alloc.vec.Vec.deref params) res = ok (.Ok b, ck5))
    (hk : (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq ck5.en.t res 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let ctor ← Slice.index_usize ctors 0#usize
              ok (ck5, decide (ctor.fields = 0#usize))
            else ok (ck5, false)
          else ok (ck5, false)
        else ok (ck5, false)) = ok (ck5, k))
    (hbr : (if b then ok (ck5.en.t, p3.taken.env, i0.d.params, 0#u32) else do
          let (freshName, nextEnv) ← inductive.fresh_universe p3.taken.env (alloc.vec.Vec.deref i0.d.params)
          let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level ck5.en.t (.Param freshName)
          ok (nextTerms, nextEnv, recParams, elimLevel)) = ok (t7, e7, recps, elim))
    (hws7 : check.Checker.with_safety p4.taken.t p4.taken.env p4.ctx p4.selected recps i0.d.unsafe_ = ok ck7)
    (hrd : inductive.recursor_declarations ck7 inds ctors (alloc.vec.Vec.deref shapes) recnames
      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = ok (.Ok decls, ck8))
    (hdep : parse.views.Input.context { p4.taken with t := ck8.en.t, checks := ck8.en.s } = ok (depCtx, depInput))
    (hwr : inductive.without_rules (alloc.vec.Vec.deref decls) = ok without)
    (hdcl : inductive.declare depInput (alloc.vec.Vec.deref without) = ok (.Ok (), declared))
    (hcr : inductive.check_computation_rules declared (alloc.vec.Vec.deref decls) = ok (.Ok (), checked))
    (hir : inductive.install_rules checked (alloc.vec.Vec.deref decls) = ok out)
    -- the entry: a fresh capture, its verdict holders and its store at the captured context
    (T : CacheTrack inp inp)
    (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hst : StoreInv (staticWorld inp.t inp.env inp.context inp.context.known) G inp.checks inp.env) :
    ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G5 : Ghost) (Δ5 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (staticWorld inp.t inp.env inp.context inp.context.known) (engineWorld ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp.env ∧ ck3.en.env.name_map = inp.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ S, NamesFresh (staticWorld inp.t inp.env inp.context inp.context.known) S → (∀ ind ∈ inds.val, RawNamed inp.t.scope.nodes ind.d.ty S) →
        ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = i0.params.val + (inds.val[s]'hs).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
            (inds.val[s]'hs).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s = 0)) i0.params.val k (xs[k]'hk)) ∧ GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧
      ((∀ ind ∈ inds.val, RawLit inp.t.scope.nodes ind.d.ty) →
        (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit inp.t.scope.nodes root) →
        ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧ TeleScoped (fun _ => False) pqs ∧ ValueFree ck1.en.locals pqs ∧
      params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell ck1.en.t.scope.nodes) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true) a) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
      ((∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o → parse.views.Input.spelling inp text = ok o) ∧
        (∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
          o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ ds.map (·.name), o3 = some n ∧ arenaCell inp.env.names n.val = some text)) ∧
        ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck3.en.known)[i]? = some (some m) →
          nameGet ck3.en.env text = ok (some m) ∧ ((ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) m).isSome) ∧
      NameTablesOK ck3.en.env ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      (p2.ctx = p1.ctx → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
      WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }) ∧
      ArenaExtends inp.t.scope.nodes ck1.en.t.scope.nodes ∧
      ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = p2.ctx ∧
        CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
          (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
      LevelArenaWF ck5.en.t.u.levels ∧
      (p3.ctx = p2.ctx → WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) ∧
      ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧
      ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
      (b = false → term.Terms.positive ck3.en.t res = ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
      t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
      ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
      OuterOK (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
        ck7.en ∧
      ck7.en.«meta».val = [] ∧ ck7.en.t = t7 ∧
      ck7.en.env = e7 ∧ ck7.en.context = p4.ctx ∧
      (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
      (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) = ok (n, e7) ∧
        term.Terms.level ck5.en.t (level_ast.Univ.Param n) = ok (elim, t7)) ∧
      Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < arenaLen ck7.en.t.scope.nodes) ∧
      (∀ i ∈ inds.val, RawScoped ck7.en.t.scope.nodes i.d.ty (fun _ => False)) ∧
      (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope.nodes) (ctors.val.zip shapes.val) crs) ∧
      ctors.val.length = shapes.val.length ∧
      (k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = ok true ∧
        ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
      (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      res.val < arenaLen out.t.u.levels ∧
      ArenaExtends inp.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends inp.t.u.levels out.t.u.levels ∧
      ArenaExtends ck5.en.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends ck5.en.t.u.levels out.t.u.levels ∧
      ArenaExtends ck8.en.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends ck8.en.t.u.levels out.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp.env.names out.env.names ∧ NameTablesOK out.env ∧
      nbe.Known.new out.env synthetic.Context.LIVE = nbe.Known.new inp.env synthetic.Context.LIVE ∧
      (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) ∧
      (∀ d ∈ decls.val, RowOK out.t out.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out.t out.env synthetic.Context.LIVE (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom out.checks inp.checks inp.base_verdicts ∧
      IndexExtends inp.env.name_keys out.env.name_keys ∧
      out = { depInput with
        t := out.t
        env := out.env
        checks := out.checks
        context := out.context
        context_source := out.context_source
        context_reset := out.context_reset
        generations := out.generations } ∧
      (∀ d ∈ decls.val, CountsBelow d) ∧
      SpellingAgrees p1.taken p1.ctx ∧ SpellingAgrees p2.taken p2.ctx ∧
      SpellingAgrees p3.taken p3.ctx ∧ SpellingAgrees p4.taken p4.ctx := by
  obtain ⟨hpt1, hpe1, -⟩ := p1.fields
  simp only at hpt1 hpe1
  -- the first stage: the entry's capture returns its cached context
  have cache := T.cache
  have T0 : CacheTracked inp := ⟨inp, T⟩
  obtain ⟨hctx1e, hcapt1⟩ := input_context_reuse (inp := { inp with t }) T.reset T.source p1.capture
  have envCtx1 : ∀ (t' : term.Terms) (rows' : U32 → Option env.Decl),
      EnvOK t' inp.env synthetic.Context.LIVE rows' → EnvOK t' inp.env p1.ctx rows' := by
    intro t' rows' h
    have := PackageCapture.envCtx p1 cache T.unpacked T.route t' rows'
    rw [hpe1] at this
    exact this h
  have hK1 : nbe.Known.new inp.env p1.ctx = ok inp.context.known := by
    rw [hctx1e]; exact known_new_nonlive cache.2.1
  have hKO1 : KnownOK inp.env p1.ctx inp.context.known := by rw [hctx1e]; exact cache.1.knownOK
  have hW1 : WorldOf inp.t inp.env p1.ctx inp.context.known (staticWorld inp.t inp.env inp.context inp.context.known) := by
    rw [hctx1e]; exact worldOf_static _ _ _ _
  obtain ⟨hsc0, -, -, -, hxLt0⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxNt0 : ArenaExtends inp.t.scope.nodes t.scope.nodes := by rw [hsc0]; exact ArenaExtends.refl _
  have checksT : HolderOK t inp.env inp.checks.verdict_known inp.checks.native :=
    HolderOK.grow checks hxNt0 hxLt0 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
  have baseT : HolderOK t inp.env inp.base_verdicts.1 inp.base_verdicts.2 :=
    HolderOK.grow base hxNt0 hxLt0 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
  have hsel1 : parse.Input.package_store { inp with t } p1.ctx = ok (p1.selected, p1.taken) := by
    have h := p1.selectStore
    rw [hcapt1] at h
    exact h
  obtain ⟨-, -, -, -, -, -, hvkSel1, hval1, hhold1⟩ := package_store_frame
    (by rw [hctx1e]; exact cache.1) checksT baseT hsel1
  have hval1i : VerdictsOK inp.t inp.env p1.ctx p1.selected.native := fun m hm =>
    NativeMatch.shrink hokI hlwI (envCtx1 _ _ hEI) hxNt0 hxLt0 (hval1 m hm)
  have native1S : NativeOK (staticWorld inp.t inp.env inp.context inp.context.known) ⟨p1.selected, inp.env⟩ := by
    have := VerdictsOK.nativeOK_static (kn := inp.context.known) (reader := inp.env) hval1i
    rw [hctx1e] at this; exact this
  have nativeOld1S : synthetic.Context.impl.known p1.ctx = ok inp.checks.verdict_known →
      NativeOK (staticWorld inp.t inp.env inp.context inp.context.known) ⟨inp.checks, inp.env⟩ := by
    intro hk
    unfold synthetic.Context.impl.known at hk
    obtain ⟨_, _, hk⟩ := bind_eq_ok hk
    have hvk := Result.ok_injective hk
    rw [hctx1e] at hvk
    exact VerdictsOK.nativeOK_static (checks inp.context (by rw [← hvk]; exact cache.1.headsAt))
  obtain ⟨G1', hst1, -⟩ := stage_store_inv (inp := { inp with t }) (WorldExtends.refl _) hst rfl hsel1 native1S
    nativeOld1S
  obtain ⟨htc0, hevc0, hctxc0, hknc0, -⟩ := checker_with_safety_fields hws
  have hknc0' : ck0.en.known = inp.context.known :=
    Result.ok_injective (hknc0.symm.trans (by rw [hpe1]; exact hK1))
  have hNat1 : ∀ n, (staticWorld inp.t inp.env inp.context inp.context.known).authorized n → NatReservedOK (staticWorld inp.t inp.env inp.context inp.context.known) := by
    intro _ _
    have hWen : engineWorld { ck0.en with t := inp.t } = (staticWorld inp.t inp.env inp.context inp.context.known) :=
      engineWorld_eq_staticWorld rfl (by rw [hevc0, hpe1]) (by rw [hctxc0, hctx1e]) hknc0'
    rw [← hWen]
    refine natReservedOK_engine (rows := rows) ?_ ?_ ?_
    · change EnvOK inp.t ck0.en.env ck0.en.context rows
      rw [hevc0, hpe1, hctxc0]; exact envCtx1 _ _ hEI
    · change KnownOK ck0.en.env ck0.en.context ck0.en.known
      rw [hevc0, hpe1, hctxc0, hknc0']; exact hKO1
    · intro text hst' n hn
      change synthetic.resolve ck0.en.env ck0.en.context text = _ at hn
      rw [hevc0, hpe1, hctxc0] at hn
      exact p1.resolve_present cache T.unpacked T.route hEI.table text hst' n hn
  have native1 : NativeOK (engineWorld ck0.en) ⟨p1.selected, inp.env⟩ := by
    have := (p1.checker_native cache.1 checksT baseT htc0 hevc0 hctxc0).2
    rw [hpe1] at this; exact this
  have hselS0 := checker_with_safety_store hws (by rw [hvkSel1]; exact p1.knownNew cache)
  rw [hpt1, hpe1] at hws
  rw [hpe1] at hrec
  -- phase 1
  obtain ⟨G1, Δ1, ul, ds, hinv1, ho1, hX1, hev1, hctx1, hkn1, hm1, hpar1, huns1, hpart1, hxN1, hxL1, hrl, hlv, hlvC,
    hall, hallC, hgI1, ⟨pqs, hrun, hTP, hlitP, hvfP⟩, hplen, hrecF, hinp1, hn1, hmap1, hkeys1, hint1, hres1, hils, hcs, hds, hsub1,
    hE1, hgen1, hnat1, hvk1, hxLt1⟩ :=
    generate_phase1 hF hokI hlwI hinstI hEI envCtx1 hK1 hKO1 hW1 hst1 hNat1 htys hctys hfs hi0 hpl hws native1
      hfd hrec hpe1 hdci
  -- phase 2
  obtain ⟨hpt2, hpe2, hpc2⟩ := p2.fields
  have hb2t : before2.t = ck1.en.t := by rw [hinp1]
  have hb2c : before2.checks = ck1.en.s := by rw [hinp1]
  have hE1L : EnvOK ck1.en.t p2.taken.env synthetic.Context.LIVE
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
    rw [hpe2]; exact hE1
  -- the second stage's entry keeps a clean cache and the verdict map the first checker hands on
  have T1 : CacheTracked p1.taken :=
    ((T0.congr (inp' := { inp with t }) rfl rfl rfl rfl rfl rfl).capture p1.capture).package p1.selectStore
  have T2 : CacheTracked before2 := declare_checked_inductives_track hdci (T1.congr rfl rfl rfl rfl rfl rfl)
  have cache2 := T2.cached
  have envCtx2 := PackageCapture.envCtx p2 cache2 T2.flat T2.route
  have hK2 := p2.knownNew cache2
  have hKO2 := p2.knownOK cache2.1
  obtain ⟨htc2, hevc2, hctxc2, hknc2⟩ := checker_continuing_fields hc2
  have hctxB2 : before2.context = p1.ctx := by rw [hinp1]; exact p1.takenFields.1
  have hold2 : HolderOK before2.t before2.env before2.checks.verdict_known before2.checks.native := by
    rw [hb2t, hb2c, hvk1, hnat1, hselS0.1, hselS0.2]
    exact HolderOK.grow hhold1 (by rw [hsc0]; exact hxN1) hxLt1 (by rw [hkeys1]; exact IndexExtends.refl _)
      (by rw [hn1]; exact IndexExtends.refl _) (rowsKept_of_rows hEI.table hE1.table hsub1)
  have base2 : HolderOK before2.t before2.env before2.base_verdicts.1 before2.base_verdicts.2 := by
    have hb : before2.base_verdicts = inp.base_verdicts := by rw [hinp1]; exact p1.takenFields.2.2
    rw [hb, hb2t]
    exact HolderOK.grow base hxN1 hxL1 (by rw [hkeys1]; exact IndexExtends.refl _) (by rw [hn1]; exact IndexExtends.refl _)
      (rowsKept_of_rows hEI.table hE1.table hsub1)
  have native2 := (p2.checker_native (ck := ck2) cache2.1 hold2 base2 htc2 hevc2 hctxc2).2
  have nativeOld2 : synthetic.Context.impl.known p2.ctx = ok ck1.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck1.en.s, p2.taken.env⟩ := by
    have := p2.nativeOld (ck := ck2) cache2.1 hold2 htc2 hevc2 hctxc2
    rw [hb2c] at this; exact this
  have hNat2 : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en) := by
    intro _ _
    refine natReservedOK_engine (rows := (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) ?_ ?_ ?_
    · rw [htc2, hevc2, hctxc2, hpt2, hb2t]; exact envCtx2 _ _ hE1L
    · have hk2e : ck2.en.known = p2.ctx.known := Result.ok_injective (hknc2.symm.trans hK2)
      rw [hevc2, hctxc2, hk2e]; exact hKO2
    · intro text hst' n hn
      rw [hevc2, hctxc2, hpe2] at hn
      exact p2.resolve_present cache2 T2.flat T2.route hE1.table text hst' n hn
  have reuse2 : (ck1.en.s.generation = none ∨ ck1.en.s.generation = some p2.ctx.generation) →
      p2.ctx.known = ck1.en.known ∧
        ∀ n, NativeMatch ck1.en.t ck1.en.env ck1.en.context n → NativeMatch ck1.en.t p2.taken.env p2.ctx n := by
    intro hr
    have hg := retained_generation (hgen1.trans (package_store_generation p1.selectStore)) hr
    have hsame : p2.ctx = p1.ctx := by
      have := p2.same_of_generation cache2 (by rw [hctxB2]; exact hg)
      rw [this, hctxB2]
    refine ⟨by rw [hsame, hkn1, hctx1e], fun n hn => ?_⟩
    rw [hev1, hctx1] at hn
    rw [hsame]
    exact NativeMatch.mono (ArenaExtends.refl _) (ArenaExtends.refl _)
      (by rw [hpe2, hkeys1]; exact IndexExtends.refl _) (by rw [hpe2, hn1]; exact IndexExtends.refl _)
      (fun text m h => (resolve_nonlive_env (ev := inp.env) (p1.live cache) text).trans h)
      (by rw [hpe2]; exact declsKept_of_rows hEI.table hE1.table hsub1) hn
  -- the selected store of the second stage and the store its checker hands on
  obtain ⟨sh2, -⟩ := input_context_progress p2.capture
  obtain ⟨-, -, -, -, -, -, hvkSel2, -, hhold2s⟩ := package_store_frame (ctx := p2.ctx)
    (input_context_fields cache2.1 p2.capture).2.2.1 (by rw [sh2]; exact hold2) (by rw [sh2]; exact base2)
    p2.selectStore
  have hsel2h : HolderOK before2.t before2.env p2.selected.verdict_known p2.selected.native := by
    have h := hhold2s; rw [sh2] at h; exact h
  have hselS2 := checker_continuing_store hc2 (by rw [hvkSel2]; exact hK2)
  rw [hpt2, hb2t] at hc2
  obtain ⟨G3, Δ3, hinv3, ho3, hX13, hev3, hctx3, hk3, hm3, hpar3, huns3, hpart3, hxN3, hxL3, hloc3, hcerts, hinp2,
    hn2, hmap2, hkeys2, hint2, hsub2, -, hE2, hgen3, hnat3, hvk3⟩ :=
    generate_phase2 hF hinv1 ho1 hE1L (envCtx2 _ _ hE1L) hsub1
      (by rw [hpe2, hn1, hev1]; exact ArenaExtends.refl _) hK2 hKO2 reuse2
      (by rw [hpc2, hb2c]) p2.selectStore hc2 native2 nativeOld2 hNat2
      (fun c hc => hflags c hc i0 (List.mem_of_getElem? hi0))
      (fun c hc => Nat.lt_of_lt_of_le (hctys c hc)
        (arenaLen_le_of_extends hokI.terms.nodesWF ho1.store.terms.nodesWF hxN1)) hrl
      (by rw [vec_deref_val]; exact hrun) hvfP hcc hdc
      (fun c hc => by
        rw [hpe2]
        obtain ⟨⟨⟨raw, hr, h0⟩, h2, h3⟩, h4⟩ := hcfs c hc
        exact ⟨⟨⟨raw, hr.mono hxN1, h0⟩, fun text hc' ht => h2 text (by rw [← hn1]; exact hc') ht,
          by rw [hn1]; exact h3⟩, h4⟩)
  have hxN13 := hxN1.trans hxN3
  -- phase 3
  obtain ⟨hpt3, hpe3, hpc3⟩ := p3.fields
  have hb3t : before3.t = ck3.en.t := by rw [hinp2]
  have hb3c : before3.checks = ck3.en.s := by rw [hinp2]
  have hE2L : EnvOK ck3.en.t p3.taken.env synthetic.Context.LIVE
      (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) := by
    rw [hpe3]; exact hE2
  -- the third stage's entry keeps a clean cache and the verdict map the second checker hands on
  have T3' : CacheTracked p2.taken := (T2.capture p2.capture).package p2.selectStore
  have T3 : CacheTracked before3 := declare_constructors_track hdc (T3'.congr rfl rfl rfl rfl rfl rfl)
  have cache3 := T3.cached
  have envCtx3 := PackageCapture.envCtx p3 cache3 T3.flat T3.route
  have hK3 := p3.knownNew cache3
  have hKO3 := p3.knownOK cache3.1
  obtain ⟨htc4, hevc4, hctxc4, hknc4⟩ := checker_continuing_fields hc4
  have hctxB3 : before3.context = p2.ctx := by rw [hinp2]; exact p2.takenFields.1
  have hold3 : HolderOK before3.t before3.env before3.checks.verdict_known before3.checks.native := by
    rw [hb3t, hb3c, hvk3, hnat3, hselS2.1, hselS2.2]
    exact HolderOK.grow hsel2h (by rw [hb2t]; exact hxN3) (by rw [hb2t]; exact hxL3)
      (by rw [hkeys2, hpe2]; exact IndexExtends.refl _) (by rw [hn2, hpe2]; exact IndexExtends.refl _)
      (rowsKept_of_rows hE1.table hE2.table hsub2)
  have base3 : HolderOK before3.t before3.env before3.base_verdicts.1 before3.base_verdicts.2 := by
    have hb : before3.base_verdicts = before2.base_verdicts := by rw [hinp2]; exact p2.takenFields.2.2
    rw [hb, hb3t]
    have h := base2
    rw [hb2t] at h
    exact HolderOK.grow h hxN3 hxL3 (by rw [hkeys2, hpe2]; exact IndexExtends.refl _)
      (by rw [hn2, hpe2]; exact IndexExtends.refl _) (rowsKept_of_rows hE1.table hE2.table hsub2)
  have native3 := (p3.checker_native (ck := ck4) cache3.1 hold3 base3 htc4 hevc4 hctxc4).2
  have nativeOld3 : synthetic.Context.impl.known p3.ctx = ok ck3.en.s.verdict_known →
      NativeOK (engineWorld ck4.en) ⟨ck3.en.s, p3.taken.env⟩ := by
    have := p3.nativeOld (ck := ck4) cache3.1 hold3 htc4 hevc4 hctxc4
    rw [hb3c] at this; exact this
  have hNat3 : ∀ n, (engineWorld ck4.en).authorized n → NatReservedOK (engineWorld ck4.en) := by
    intro _ _
    refine natReservedOK_engine (rows := (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) ?_ ?_ ?_
    · rw [htc4, hevc4, hctxc4, hpt3, hb3t]; exact envCtx3 _ _ hE2L
    · have hk4e : ck4.en.known = p3.ctx.known := Result.ok_injective (hknc4.symm.trans hK3)
      rw [hevc4, hctxc4, hk4e]; exact hKO3
    · intro text hst' n hn
      rw [hevc4, hctxc4, hpe3] at hn
      exact p3.resolve_present cache3 T3.flat T3.route hE2.table text hst' n hn
  have reuse3 : (ck3.en.s.generation = none ∨ ck3.en.s.generation = some p3.ctx.generation) →
      p3.ctx.known = ck3.en.known ∧
        ∀ n, NativeMatch ck3.en.t ck3.en.env ck3.en.context n → NativeMatch ck3.en.t p3.taken.env p3.ctx n := by
    intro hr
    have hg := retained_generation (hgen3.trans (package_store_generation p2.selectStore)) hr
    have hsame : p3.ctx = p2.ctx := by
      have := p3.same_of_generation cache3 (by rw [hctxB3]; exact hg)
      rw [this, hctxB3]
    refine ⟨by rw [hsame, hk3], fun n hn => ?_⟩
    rw [hev3, hctx3] at hn
    rw [hsame]
    exact NativeMatch.mono (ArenaExtends.refl _) (ArenaExtends.refl _)
      (by rw [hpe3, hkeys2]; exact IndexExtends.refl _) (by rw [hpe3, hn2]; exact IndexExtends.refl _)
      (fun text m h => (resolve_nonlive_env (ev := p2.taken.env) (p2.live cache2) text).trans h)
      (by rw [hpe3, hpe2]; exact declsKept_of_rows hE1.table hE2.table hsub2) hn
  -- the selected store of the third stage and the store its checker hands on
  obtain ⟨sh3, -⟩ := input_context_progress p3.capture
  obtain ⟨-, -, -, -, -, -, hvkSel3, -, hhold3s⟩ := package_store_frame (ctx := p3.ctx)
    (input_context_fields cache3.1 p3.capture).2.2.1 (by rw [sh3]; exact hold3) (by rw [sh3]; exact base3)
    p3.selectStore
  have hsel3h : HolderOK before3.t before3.env p3.selected.verdict_known p3.selected.native := by
    have h := hhold3s; rw [sh3] at h; exact h
  have hselS4 := checker_continuing_store hc4 (by rw [hvkSel3]; exact hK3)
  rw [hpt3, hb3t] at hc4
  obtain ⟨G5, Δ5, hinv5, ho5, hX35, hev5, hctx5, hk5, hm5, hpar5, huns5, hpart5, hxN5, hxL5, hb, hgen5, hnat5, hvk5⟩ :=
    generate_phase3 hF hinv3 ho3 (envCtx3 _ _ hE2L) hsub2 (by rw [hpe3, hn2, hev3]; exact ArenaExtends.refl _)
      hK3 hKO3 reuse3 (by rw [hpc3, hb3c]) p3.selectStore
      hc4 native3 nativeOld3 hNat3 heo
      (fun c hc => Nat.lt_of_lt_of_le (hctys c hc)
        (arenaLen_le_of_extends hokI.terms.nodesWF ho3.store.terms.nodesWF hxN13))
      (by rw [vec_deref_val]; exact hrun.1.imp fun _ _ hv => hv.grow hxN3 hloc3)
  rw [vec_deref_val] at hb
  have hxN15 := hxN13.trans hxN5
  have hE5 : EnvOK ck5.en.t p3.taken.env synthetic.Context.LIVE
      (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) :=
    hE2L.grow hxN5 ho3.levels.mem ho5.levels.mem hxL5
  -- the K-like flag
  have hkeq : k = true ↔ inds.val.length = 1 ∧
      universe.Terms.level_eq ck5.en.t res 0#u32 = ok true ∧ ∃ c, ctors.val = [c] ∧ c.fields = 0#usize := by
    split at hk
    · rename_i hl1
      have hl1' : inds.val.length = 1 := by
        have : (Slice.len inds).val = 1 := by rw [hl1]; rfl
        exact this
      obtain ⟨b0, hb0, hk1⟩ := bind_eq_ok hk
      split at hk1
      · rename_i hbt
        split at hk1
        · rename_i hc1
          obtain ⟨c, hc, hk2⟩ := bind_eq_ok hk1
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk2)
          have hcl : ctors.val = [c] := by
            have hlen : ctors.val.length = 1 := by
              have : (Slice.len ctors).val = 1 := by rw [hc1]; rfl
              exact this
            obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
            have hg := slice_index_usize_eq hc
            rw [ha] at hg ⊢
            have hg' : ([a] : List inductive.Ctor)[0]? = some c := hg
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hg'
            rw [hg']
          refine ⟨fun hd => ⟨hl1', by rw [hb0, hbt], c, hcl, of_decide_eq_true hd⟩, ?_⟩
          rintro ⟨-, -, c', hc', hf⟩
          rw [hcl] at hc'
          cases hc'
          exact decide_eq_true hf
        · rename_i hc1
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk1)
          refine ⟨(fun h => by cases h), ?_⟩
          rintro ⟨-, -, c', hc', -⟩
          exact absurd (UScalar.eq_of_val_eq (by
            change ctors.val.length = (1#usize).val; rw [hc']; rfl)) hc1
      · rename_i hbf
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk1)
        refine ⟨(fun h => by cases h), ?_⟩
        rintro ⟨-, hlt, -⟩
        rw [hlt] at hb0
        cases Result.ok_injective hb0
        exact absurd rfl hbf
    · rename_i hl1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
      refine ⟨(fun h => by cases h), ?_⟩
      rintro ⟨hlen, -⟩
      exact absurd (UScalar.eq_of_val_eq (by change inds.val.length = (1#usize).val; rw [hlen]; rfl)) hl1
  -- the eliminator universe
  have hnt2 : NameTablesOK p3.taken.env := by
    have h1 : NameTablesOK p2.taken.env := by rw [hpe2]; exact hntI.congr hn1 hmap1 hkeys1 hint1
    rw [hpe3]; exact h1.congr hn2 hmap2 hkeys2 hint2
  have hbranch : StoreOK t7.u.levels t7.scope ∧ LevelArenaWF t7.u.levels ∧ InstOK t7 ∧ t7.scope = ck5.en.t.scope ∧
      t7.instance_params = ck5.en.t.instance_params ∧ ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      EnvOK t7 e7 synthetic.Context.LIVE
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) ∧
      ArenaExtends p3.taken.env.names e7.names ∧
      nbe.Known.new e7 synthetic.Context.LIVE = nbe.Known.new p3.taken.env synthetic.Context.LIVE ∧ NameTablesOK e7 ∧
      (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (b = false → ∃ n, arenaCell t7.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      (b = true → e7 = p3.taken.env ∧ t7 = ck5.en.t) ∧
      (b = false → ∃ n, inductive.fresh_universe p3.taken.env (alloc.vec.Vec.deref i0.d.params) = ok (n, e7) ∧
        term.Terms.level ck5.en.t (level_ast.Univ.Param n) = ok (elim, t7)) := by
    cases b with
    | true =>
      simp only [↓reduceIte] at hbr
      have hb1 := Result.ok_injective hbr
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb1
      exact ⟨ho5.store, ho5.levels, ho5.inst, rfl, rfl, ArenaExtends.refl _, hE5, ArenaExtends.refl _, rfl, hnt2,
        fun _ => ⟨rfl, rfl⟩, (fun hf => by cases hf), fun _ => ⟨rfl, rfl⟩, fun hf => by cases hf⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      obtain ⟨⟨n, e1⟩, hfu', hb1⟩ := bind_eq_ok hbr
      try simp only [Aeneas.Std.uncurry_apply_pair] at hb1
      obtain ⟨recps1, hins, hb2⟩ := bind_eq_ok hb1
      obtain ⟨⟨elim1, t10⟩, hlev, hb3⟩ := bind_eq_ok hb2
      try simp only [Aeneas.Std.uncurry_apply_pair] at hb3
      have hb4 := Result.ok_injective hb3
      simp only [Prod.mk.injEq] at hb4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb4
      obtain ⟨hok', hlw', hinst', hsc, hxL, hcell, hE', hnm⟩ :=
        elim_universe_ok ho5.store ho5.levels ho5.inst hE5 hfu' hlev
      obtain ⟨hknE, hnps, hntE, -⟩ := fresh_universe_ok hauth hnt2 hfu'
      exact ⟨hok', hlw', hinst', hsc, (by rw [(terms_level_ok ho5.store ho5.levels ho5.inst hlev).1]), hxL, hE',
        hnm, hknE, hntE, (fun ht => by cases ht),
        fun _ => ⟨n, hcell, vec_insert_zero hins, by rw [vec_deref_val] at hnps; exact hnps⟩,
        (fun ht => by cases ht), fun _ => ⟨n, hfu', hlev⟩⟩
  obtain ⟨hok7, hlw7, hinst7, hsc7, hip7, hxL7, hE7L, hnm7, hknE, hntE, hbt, hbf, hbte, hbfe⟩ := hbranch
  -- phase 4
  obtain ⟨hpt4, hpe4, hpc4⟩ := p4.fields
  simp only at hpt4 hpe4 hpc4
  -- the fourth stage's entry: the environment with the eliminator universe
  have hfu4 : e7.decls = p3.taken.env.decls ∧
      IndexExtends p3.taken.env.name_keys e7.name_keys := by
    rcases Bool.eq_false_or_eq_true b with hbv | hbv
    · obtain ⟨he7, -⟩ := hbte hbv
      rw [he7]; exact ⟨rfl, IndexExtends.refl _⟩
    · obtain ⟨n, hfu, -⟩ := hbfe hbv
      obtain ⟨-, -, -, -, hxk⟩ := fresh_universe_spell hnt2 hfu
      exact ⟨(fresh_universe_interns hfu).1.1, IndexExtends.of_extends hxk⟩
  have hrk4 : RowsKept p3.taken.env e7 := fun m d hd => ⟨d, by rw [hfu4.1]; exact hd, RowKept.refl d⟩
  have T4' : CacheTracked p3.taken := (T3.capture p3.capture).package p3.selectStore
  have T4 : CacheTracked { p3.taken with t := t7, env := e7, checks := ck5.en.s } := by
    rcases Bool.eq_false_or_eq_true b with hbv | hbv
    · exact T4'.congr (hbte hbv).1 rfl rfl rfl rfl rfl
    · obtain ⟨n, hfu, -⟩ := hbfe hbv
      exact (T4'.fresh_universe hfu).congr rfl rfl rfl rfl rfl rfl
  have cache4 := T4.cached
  have envCtx4 := PackageCapture.envCtx p4 cache4 T4.flat T4.route
  have hK4 := p4.knownNew cache4
  have hKO4 := p4.knownOK cache4.1
  obtain ⟨htc7, hevc7, hctxc7, hknc7, -⟩ := checker_with_safety_fields hws7
  have hold4 : HolderOK t7 e7 ck5.en.s.verdict_known ck5.en.s.native := by
    rw [hvk5, hnat5, hselS4.1, hselS4.2]
    exact HolderOK.grow hsel3h (by rw [hb3t, hsc7]; exact hxN5) (by rw [hb3t]; exact hxL5.trans hxL7)
      (by rw [← hpe3]; exact hfu4.2) (by rw [← hpe3]; exact IndexExtends.of_extends hnm7) (by rw [← hpe3]; exact hrk4)
  have base4 : HolderOK t7 e7 p3.taken.base_verdicts.1 p3.taken.base_verdicts.2 := by
    rw [p3.takenFields.2.2]
    have h := base3
    rw [hb3t] at h
    exact HolderOK.grow h (by rw [hsc7]; exact hxN5) (hxL5.trans hxL7) (by rw [← hpe3]; exact hfu4.2)
      (by rw [← hpe3]; exact IndexExtends.of_extends hnm7) (by rw [← hpe3]; exact hrk4)
  have native4 := (p4.checker_native (ck := ck7) cache4.1 hold4 base4 htc7 hevc7 hctxc7).2
  have nativeOld4 := p4.nativeOld (ck := ck7) cache4.1 hold4 htc7 hevc7 hctxc7
  have hE7 := envCtx4 p4.taken.t _ (by rw [hpt4, hpe4]; exact hE7L)
  have hNat4 : ∀ n, (engineWorld ck7.en).authorized n → NatReservedOK (engineWorld ck7.en) := by
    intro _ _
    refine natReservedOK_engine (rows := (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) ?_ ?_ ?_
    · rw [htc7, hevc7, hctxc7]; exact hE7
    · have hk7e : ck7.en.known = p4.ctx.known := Result.ok_injective (hknc7.symm.trans hK4)
      rw [hevc7, hctxc7, hk7e]; exact hKO4
    · intro text hst' n hn
      rw [hevc7, hctxc7, hpe4] at hn
      exact p4.resolve_present cache4 T4.flat T4.route hE7L.table text hst' n hn
  have reuse4 : (ck5.en.s.generation = none ∨ ck5.en.s.generation = some p4.ctx.generation) →
      p4.ctx.known = ck5.en.known ∧
        ∀ n, NativeMatch ck5.en.t ck5.en.env ck5.en.context n → NativeMatch p4.taken.t p4.taken.env p4.ctx n := by
    intro hr
    have hg := retained_generation (hgen5.trans (package_store_generation p3.selectStore)) hr
    have hctxE4 : ({ p3.taken with t := t7, env := e7, checks := ck5.en.s } : parse.Input).context = p3.ctx :=
      p3.takenFields.1
    have hsame : p4.ctx = p3.ctx := by
      have := p4.same_of_generation cache4 (by rw [hctxE4]; exact hg)
      rw [this, hctxE4]
    refine ⟨by rw [hsame, hk5], fun n hn => ?_⟩
    rw [hev5, hctx5] at hn
    rw [hsame]
    exact NativeMatch.mono (ts := ck5.en.t) (tt := p4.taken.t) (by rw [hpt4, hsc7]; exact ArenaExtends.refl _)
      (by rw [hpt4]; exact hxL7) (by rw [hpe4]; exact hfu4.2) (by rw [hpe4]; exact IndexExtends.of_extends hnm7)
      (fun text m h => (resolve_nonlive_env (ev := p3.taken.env) (p3.live cache3) text).trans h)
      (fun m d hd => by rw [hpe4, hfu4.1]; exact hd) hn
  -- the fourth stage's capture returns the third stage's context: the eliminator universe installs no spelling
  have hsame4 : p4.ctx = p3.ctx := by
    obtain ⟨hrst, hsrc, -⟩ := input_context_cached T3.cached p3.capture
    obtain ⟨_, _, _, htk, _⟩ := package_store_fields p3.selectStore
    have hsi : e7.synthetic_installs = p3.taken.env.synthetic_installs := by
      rcases Bool.eq_false_or_eq_true b with hbv | hbv
      · rw [(hbte hbv).1]
      · obtain ⟨n, hfu, -⟩ := hbfe hbv
        exact (fresh_universe_spell hnt2 hfu).2.2.1
    have h := (input_context_reuse (inp := { p3.taken with t := t7, env := e7, checks := ck5.en.s })
      (by rw [htk]; exact hrst) (by rw [hsi, htk]; exact hsrc) p4.capture).1
    rw [h]
    exact p3.takenFields.1
  have hreuse4 : ck5.en.s.generation = none ∨ ck5.en.s.generation = some p4.ctx.generation :=
    .inr (by rw [hgen5, package_store_generation p3.selectStore, hsame4])
  obtain ⟨G7, Δ7, hinv7, ho7, hX57, -, ht7, hev7, hctx7, -, -, hm7, hp7, -, -⟩ :=
    generate_phase4 hinv5 ho5 (by rw [hpt4]; exact hok7) (by rw [hpt4]; exact hlw7) (by rw [hpt4]; exact hinst7) hE7
      (by rw [hpt4, hsc7]; exact ArenaExtends.refl _) (by rw [hpt4]; exact hxL7) (by rw [hpe4, hev5]; exact hnm7)
      hK4 hKO4 reuse4 hpc4 p4.selectStore hws7
      native4 nativeOld4 hNat4
  rw [hpt4] at ht7
  rw [hpe4] at hev7
  have hN57 : ArenaExtends ck5.en.t.scope.nodes ck7.en.t.scope.nodes := by
    rw [ht7, hsc7]; exact ArenaExtends.refl _
  have htys7 : ∀ i ∈ inds.val, i.d.ty.val < arenaLen ck7.en.t.scope.nodes := fun i hi =>
    Nat.lt_of_lt_of_le (htys i hi)
      (arenaLen_le_of_extends hokI.terms.nodesWF ho7.store.terms.nodesWF (hxN15.trans hN57))
  obtain ⟨crs, hcrs, hcrsc⟩ := ctorRaw_of_certs
    (Q := fun ck0 : check.Checker => ck0.en.env = p2.taken.env ∧ ck0.en.context = p2.ctx)
    (pqs := pqs) (by rw [vec_deref_val]; exact hrun.1.imp fun _ _ hv => hv.grow hxN3 hloc3) hTP
    (hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, ⟨he, hc⟩, hcert⟩) (fun c hc => by
    obtain ⟨⟨⟨raw, hr, h0⟩, -, -⟩, -⟩ := hcfs c hc
    exact ⟨raw, hr.mono hxN13, freeBound_eq_zero_iff.mp h0⟩)
  have hcrs7 : List.Forall₂ (CtorRaw ck7.en.t.scope.nodes) (ctors.val.zip shapes.val) crs :=
    hcrs.imp fun _ _ hc => hc.mono (hxN5.trans hN57)
  have hlen : ctors.val.length = shapes.val.length := hcerts.length_eq
  have hcls7 : ∀ i ∈ inds.val, RawScoped ck7.en.t.scope.nodes i.d.ty (fun _ => False) := fun i hi =>
    RawScoped.of_closed (hfs i hi).1 (hxN15.trans hN57)
  obtain ⟨G8, self, _, _, _, _, _, _, _, _, _, _, _, hq8, -, -, -, hsn, -, -, -, -, -, -, -, -, hcertsM, hIs, -, -, -,
    hMiv, hMivLen, -, -, hcertsMin, hR, -, hdo, hTPR⟩ :=
    recursor_declarations_ok hF hrd hinv7 ho7 hm7 htys7 (by rw [vec_deref_val]; exact hcrs7)
      (by rw [vec_deref_val]; exact hlen) hrlen hcls7 (by rw [with_safety_gadgets hws7]; exact gadgetsInv_none)
  have hcounts : ∀ d ∈ decls.val, CountsBelow d :=
    recursor_declarations_counts hF hrd hinv7 ho7 hm7 htys7 (by rw [vec_deref_val]; exact hcrs7)
      (by rw [vec_deref_val]; exact hlen) hrlen hcls7 (by rw [with_safety_gadgets hws7]; exact gadgetsInv_none)
  -- the generated rows are closed
  have hcl := recursor_rows_closed hTPR hcertsM hIs hMiv hcertsMin hR
      (by rw [← hcrs7.length_eq, hMiv.length_eq, hMivLen, List.length_zip, ← hlen, Nat.min_self])
    (by rw [hMiv.length_eq, hMivLen]) (fun cr hcr => hcrsc cr hcr) hdo
  -- phase 5
  have hnI3 : p3.taken.env.names = inp.env.names := by rw [hpe3, hn2, hpe2, hn1]
  have hmI3 : p3.taken.env.name_map = inp.env.name_map := by rw [hpe3, hmap2, hpe2, hmap1]
  have hIE : ArenaExtends inp.env.names e7.names := by rw [← hnI3]; exact hnm7
  have hxN78 : ArenaExtends t7.scope.nodes ck8.en.t.scope.nodes := by
    have := hq8.xN; rw [ht7] at this; exact this
  have hxL78 : ArenaExtends t7.u.levels ck8.en.t.u.levels := by
    have := hq8.xL; rw [ht7] at this; exact this
  have hE9 : EnvOK ck8.en.t e7 synthetic.Context.LIVE
      (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) :=
    hE7L.grow hxN78 hlw7.mem hq8.outer.levels.mem hxL78
  have hrows : ∀ d ∈ (alloc.vec.Vec.deref decls).val, RowOK ck8.en.t e7 d := by
    rw [vec_deref_val]
    refine declOut_rowOK hdo hcl (fun n hn => ?_) (fun i n ind hni hind text hc ht => ?_)
    · rw [hsn] at hn
      exact Nat.lt_of_lt_of_le (hrn n hn) (arenaLen_le_of_extends hEI.namesWF hE7L.namesWF hIE)
    · rw [hsn] at hni
      obtain ⟨x, hx⟩ := arenaCell_of_lt hEI.namesWF (hrn n (List.mem_of_getElem? hni))
      obtain rfl := Option.some.inj (hc.symm.trans (hIE _ _ hx))
      exact hrsv i n ind hni hind text hx ht
  obtain ⟨hdshape, -⟩ := input_context_progress hdep
  have htD : depInput.t = ck8.en.t := by rw [hdshape]
  have heD : depInput.env = e7 := by rw [hdshape]; exact hpe4
  obtain ⟨hokO, hlwO, hinstO, hxNO, hxLO, hnO, hmO, hkO, hiO, hstO, hpresO, hEO, hfrO⟩ :=
    generate_phase5 hccr hq8.outer.store hq8.outer.levels hq8.outer.inst hE9 hrows hwr htD heD hdcl hcr hir
  rw [vec_deref_val] at hEO
  have hDeclRec : ∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hlenD : decls.val.length = inds.val.length := by
      have := hdo.length_eq; simpa using this
    obtain ⟨_, _, _, _, _, _, _, rules, hdk, _⟩ := hdo.get (i := j) hj (by simp; omega)
    exact ⟨_, _, _, _, rules, _, _, hdk⟩
  have hDeclNames : ∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name := by
    intro j hj
    have hlenD : decls.val.length = inds.val.length := by
      have := hdo.length_eq; simpa using this
    obtain ⟨_, _, hnm, _⟩ := hdo.get (i := j) hj (by simp; omega)
    rw [hsn] at hnm
    simp at hnm
    exact hnm
  have hN58 : ArenaExtends ck5.en.t.scope.nodes ck8.en.t.scope.nodes := by
    rw [← hsc7]; exact hxN78
  have hL58 : ArenaExtends ck5.en.t.u.levels ck8.en.t.u.levels := hxL7.trans hxL78
  -- the positive verdicts the block hands on come from the entry's checking store or its base verdicts
  have hfrom : VerdictsFrom out.checks inp.checks inp.base_verdicts := by
    obtain ⟨sh4, -⟩ := input_context_progress p4.capture
    have hbase2 : before2.base_verdicts = inp.base_verdicts := by rw [hinp1]; exact p1.takenFields.2.2
    have hbase3 : before3.base_verdicts = inp.base_verdicts := by
      rw [hinp2]; exact p2.takenFields.2.2.trans hbase2
    have hbase4 : p4.taken.base_verdicts = inp.base_verdicts :=
      p4.takenFields.2.2.trans (p3.takenFields.2.2.trans hbase3)
    have f1 : VerdictsFrom p1.selected inp.checks inp.base_verdicts := (package_store_from hsel1).2
    have f2 := (package_store_from p2.selectStore).2
    have h2c : p2.captured.checks = before2.checks := by rw [sh2]
    have h2b : p2.captured.base_verdicts = before2.base_verdicts := by rw [sh2]
    rw [h2c, h2b, hbase2] at f2
    have f3 := (package_store_from p3.selectStore).2
    have h3c : p3.captured.checks = before3.checks := by rw [sh3]
    have h3b : p3.captured.base_verdicts = before3.base_verdicts := by rw [sh3]
    rw [h3c, h3b, hbase3] at f3
    have f4 := package_store_from p4.selectStore
    have h4c : p4.captured.checks = ck5.en.s := by rw [sh4]
    have h4b : p4.captured.base_verdicts = p3.taken.base_verdicts := by rw [sh4]
    rw [h4c, h4b, p3.takenFields.2.2, hbase3] at f4
    have hselS7 := checker_with_safety_store hws7 (by rw [f4.1]; exact hK4)
    have hfrD := hfrO.1
    have hDc : depInput.checks = ck8.en.s := by rw [hdshape]
    have hDb : depInput.base_verdicts = p4.taken.base_verdicts := by rw [hdshape]
    rw [hDc, hDb, hbase4] at hfrD
    refine hfrD.trans ((VerdictsFrom.of_eq _ (hq8.native.trans hselS7.1) (hq8.verdictKnown.trans hselS7.2)).trans
      (f4.2.trans ((VerdictsFrom.of_eq _ (hnat5.trans hselS4.1) (hvk5.trans hselS4.2)).trans
      (f3.trans ?_))))
    exact (VerdictsFrom.of_eq _ (by rw [hb3c, hnat3, hselS2.1]) (by rw [hb3c, hvk3, hselS2.2])).trans
      (f2.trans ((VerdictsFrom.of_eq _ (by rw [hb2c, hnat1, hselS0.1]) (by rw [hb2c, hvk1, hselS0.2])).trans f1))
  have hkeysO : IndexExtends inp.env.name_keys out.env.name_keys := by
    have h := hfu4.2
    rw [hpe3, hkeys2, hpe2, hkeys1] at h
    rw [hkO]; exact h
  -- the known constants of the first two stages
  have hk1s := known_spellings T.cache T.reset T.source hEI.table T.unpacked T.route
  rw [← hkn1] at hk1s
  have hr3 : EnvRows p2.taken.env (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) rows) := hE1L.table
  have hk3s := p2.spellings T2 hr3
  rw [← hk3] at hk3s
  have view3 : p2.taken.views = inp.views := by
    rw [p2.takenFields.2.1, hinp1]
    exact p1.takenFields.2.1
  have scoped1 := p1.spelling_agrees cache T.unpacked T.route hEI.table
  have scoped2 := p2.spelling_agrees cache2 T2.flat T2.route (hpe2 ▸ hr3)
  have scoped3 := p3.spelling_agrees cache3 T3.flat T3.route (hpe3 ▸ hE2L.table)
  have scoped4 := p4.spelling_agrees cache4 T4.flat T4.route hE7L.table
  have hcls := known_classify (added := ds.map (·.name)) hEI.table hr3 view3
    (by rw [hpe2, hmap1]) (by rw [hpe2]; exact hntI.congr hn1 hmap1 hkeys1 hint1)
    (fun n h => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
      rw [hsub1 n d hd]; rfl)
    (fun n h => by
      by_cases hn : n ∈ ds.map (·.name)
      · exact .inr hn
      · rw [foldl_update_not_mem ds rows hn] at h; exact .inl h)
    hk1s hk3s
  have hX13k : WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }) :=
    engineWorld_extends_known (added := ds.map (·.name)) hxN3 hxL3
      (by rw [hev1]; exact hEI.table) (by rw [hev3]; exact hr3)
      (fun n d hd => hsub1 n d hd) (by rw [hev3, hpe2, hn1, hev1]) (by rw [hev3, hpe2, hkeys1, hev1])
      (by rw [hev1, hctx1, hkn1, hctx1e]; exact cache.1)
      (by rw [hev3, hctx3, hk3]; exact p2.resolutions cache2.1)
      hcls (by rw [hev1, hev3]; exact rowsKept_of_rows hEI.table hr3 hsub1)
  refine ⟨G1, Δ1, ul, pqs, ds, G3, Δ3, G5, Δ5, G7, Δ7, hinv1, hX1, ho1.env, ⟨hev1, by rw [hev3, hpe2, hmap1]⟩,
    hpar1, huns1, hpart1, hrl, hlv, hlvC, hall, hallC, hgI1, hrun, hlitP, hTP, hvfP, hplen, hrecF, hcs, hds, hils,
    ⟨hinv3, ho3, hctx3, hk3, by rw [hev3, hpe2, hn1, hev1], hloc3⟩,
    ⟨hk1s, fun i text o1 o3 ht h1 h3 => by
        have := hcls i text o1 o3 ht h1 h3
        rwa [hpe2, hn1] at this,
      fun i text m ht hi => by
        rw [hev3]
        exact slot_of_spelling hr3 hk3s i text m ht hi⟩,
    by rw [hev3, hpe2]; exact hntI.congr hn1 hmap1 hkeys1 hint1, ho3.levels,
    fun hs => hX13 (.inr (by rw [hgen1, package_store_generation p1.selectStore, hs])), hX13k, hxN1, hxN3, hxL3, hpar3,
    huns3,
    hpart3, hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, by rw [he, hev3], hc, hcert⟩,
    hinv5, ho5.levels,
    fun hs => hX35 (.inr (by rw [hgen3, package_store_generation p2.selectStore, hs])), hxN5, hxL5, hpar5, huns5, hpart5, hb, hsc7, hip7, hxL7,
    hinv7, hX57 hreuse4, ho7, hm7, ht7, hev7, hctx7,
    fun hb' => ⟨by rw [(hbte hb').1, hev5], (hbte hb').2⟩,
    fun hb' => by obtain ⟨n, h1, h2⟩ := hbfe hb'; exact ⟨n, by rw [hev5]; exact h1, h2⟩,
    hp7, htys7, hcls7, ⟨crs, hcrs7⟩, hlen, hkeq, hbt, fun hf => by rw [ht7]; exact hbf hf,
    hokO, hlwO, hinstO,
    Nat.lt_of_lt_of_le hres1 (arenaLen_le_of_extends ho1.levels.mem hlwO.mem
      (((hxL3.trans hxL5).trans hL58).trans hxLO)),
    (hxN15.trans hN58).trans hxNO,
    (((hxL1.trans hxL3).trans hxL5).trans hL58).trans hxLO,
    hN58.trans hxNO, hL58.trans hxLO, hxNO, hxLO, hq8.xL, by rw [hnO]; exact hIE, hntE.congr hnO hmO hkO hiO,
    by rw [known_new_name_map hmO, hknE, known_new_name_map hmI3], hstO,
    fun d hd => (hrows d (by rw [vec_deref_val]; exact hd)).mono hxNO hq8.outer.levels.mem hlwO.mem hxLO hnO,
    fun n d0 hd0 => by rw [vec_deref_val] at hpresO; exact hpresO n d0 (hsub2 n d0 (hsub1 n d0 hd0)), hEO, hDeclRec, hDeclNames, hfrom, hkeysO, hfrO.2, hcounts, scoped1, scoped2, scoped3, scoped4⟩

#print axioms generate_inner_ok
#print axioms ctorRaw_of_certs
#print axioms elim_universe_ok
#print axioms known_new_name_map

end Layered.Check
