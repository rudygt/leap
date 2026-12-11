import Layered.Check.FreshEngine
import Layered.Check.VerifierCalls
import Layered.Check.VerifierFrameOperations

/-! Native verdicts guarantee the presence of the resolved constructors that arithmetic reads. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A constant reached through application nodes and lambda bodies of a checked schema. -/
private inductive SchemaUse (nodes : U32 → Option expr_ast.Node) (n : U32) : U32 → Prop where
  | const {e us} : nodes e = some (.Const n us) → SchemaUse nodes n e
  | fn {e f a} : nodes e = some (.App f a) → SchemaUse nodes n f → SchemaUse nodes n e
  | arg {e f a} : nodes e = some (.App f a) → SchemaUse nodes n a → SchemaUse nodes n e
  | body {e a b} : nodes e = some (.Lam a b) → SchemaUse nodes n b → SchemaUse nodes n e

private theorem schemaUse_lam_body {node n f a b}
    (lam : node f = some (.Lam a b)) (used : SchemaUse node n f) : SchemaUse node n b := by
  cases used <;> simp_all

private def SchemaDecl (W : Nbe.World) (n : U32) : Form → Prop
  | .infer .full _ e _ => SchemaUse W.node n e → ∃ d, W.decl n = some d
  | .checkValue _ _ e _ => SchemaUse W.node n e → ∃ d, W.decl n = some d
  | _ => True

set_option maxHeartbeats 800000 in
-- Induction generates a case for each evaluator judgment.
private theorem schema_decl {W Δ form n} (derivation : Derives W Δ form) :
    SchemaDecl W n form := by
  induction derivation <;> simp only [SchemaDecl] at *
  all_goals try trivial
  case inferAgree => split <;> simp_all
  case appFullLamClosed =>
    intro used
    cases used <;> simp_all
    solve_by_elim [schemaUse_lam_body]
  all_goals
    try split
    all_goals
      first
      | trivial
      | (intro used; cases used <;> simp_all)

private def ResolvedDecl (ev : env.Environment) (ctx : synthetic.Context) (text : String) : Prop :=
  ∃ n d, synthetic.resolve ev ctx (toStr text) = Result.ok (some n) ∧
    lookupDeclInMap ev.decls n = Result.ok (some d)

private theorem reserved_of_resolved {en : nbe.Engine} {rows : U32 → Option env.Decl} {text : String}
    {k : Option U32} (envOK : EnvOK en.t en.env en.context rows)
    (resolve : synthetic.resolve en.env en.context (toStr text) = Result.ok k)
    (mem : toStr text ∈ reservedTexts) (present : ResolvedDecl en.env en.context text) :
    ∀ n, k = some n → (engineWorld en).ReservedSafe k n := by
  intro n key
  obtain ⟨m, d, head, row⟩ := present
  rw [key] at resolve
  have same := Option.some.inj (Result.ok_injective (head.symm.trans resolve))
  subst m
  have logicalRow : rows n = some d := Result.ok_injective ((envOK.table.map n).symm.trans row)
  exact ⟨key, declInfo d, by rw [engineWorld_decl_rows envOK.table, logicalRow]; rfl,
    envOK.reservedResolved mem head logicalRow⟩


private def RawSchemaUse (n : U32) : RawTerm → Prop
  | .const c _ => c = n
  | .app f a => RawSchemaUse n f ∨ RawSchemaUse n a
  | .lam _ b => RawSchemaUse n b
  | _ => False

private theorem rawSchemaUse_of_close {n p : U32} {body : RawTerm} {depth : Nat}
    (used : RawSchemaUse n body) : RawSchemaUse n (body.close p depth) := by
  induction body generalizing depth <;> simp only [RawSchemaUse, RawTerm.close] at *
  case app _ _ ihf iha => exact used.imp (fun h => ihf h) (fun h => iha h)
  case lam _ _ _ ih => exact ih used
  all_goals assumption

private theorem schemaUse_of_raw {nodes : Nat → Option expr_ast.Node} {n e : U32} {r : RawTerm}
    (read : RawTermDenotes nodes e r) (used : RawSchemaUse n r) :
    SchemaUse (fun x => nodes x.val) n e := by
  induction read <;> simp only [RawSchemaUse] at used
  case const cell => cases used; exact .const cell
  case app cell _ _ ihf iha => exact used.elim (fun h => .fn cell (ihf h)) (fun h => .arg cell (iha h))
  case lam cell _ _ _ ihb => exact .body cell (ihb used)

private theorem holds_loop_schema_use (ctx : Slice (U32 × U32)) (n : U32) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out →
    TermsPrivExt v.en.t v.en.t → InNodes v.en.t pi → InNodes v.en.t r →
    (∀ pair ∈ ctx.val, InNodes v.en.t pair.2) →
    (∃ lhs, RawTermDenotes (termCell v.en.t.scope) l lhs ∧ RawSchemaUse n lhs) →
    ∃ lhs, RawTermDenotes (termCell out.1.en.t.scope) out.2.2.1 lhs ∧ RawSchemaUse n lhs := by
  partial_induct native.Verifier.holds_loop
  intro loop ih v pi l r i out h base hpi hr hctx ⟨lhs, read, used⟩
  dsimp only at h
  split at h
  · obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨p, x⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨y, dom⟩, hd, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨pi1, v1⟩, c1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨l1, v2⟩, c2, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r1, v3⟩, c3, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hdm : InNodes v.en.t dom :=
      hctx (y, dom) (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hd))
    obtain ⟨domain, hdomain⟩ := base.1.terms.decodes dom hdm
    obtain ⟨typeRaw, typRead⟩ := base.1.terms.decodes pi hpi
    obtain ⟨rhs, rhsRead⟩ := base.1.terms.decodes r hr
    obtain ⟨_, piBuilt⟩ := verifier_pi_term base hdomain typRead c1
    have x1 := piBuilt.growth
    have b1 : TermsPrivExt v1.en.t v1.en.t := TermsPrivExt.of_base x1.1 x1.2.1 x1.2.2.1
    obtain ⟨_, lhsBuilt⟩ := verifier_lam_term b1 (hdomain.mono x1.nodesExt.cells) (read.mono x1.nodesExt.cells) c2
    have x2 := lhsBuilt.growth
    have b2 : TermsPrivExt v2.en.t v2.en.t := TermsPrivExt.of_base x2.1 x2.2.1 x2.2.2.1
    have x12 := x1.trans x2
    obtain ⟨_, rhsBuilt⟩ := verifier_lam_term b2
      (hdomain.mono x12.nodesExt.cells) (rhsRead.mono x12.nodesExt.cells) c3
    have x3 := rhsBuilt.growth
    have b3 : TermsPrivExt v3.en.t v3.en.t := TermsPrivExt.of_base x3.1 x3.2.1 x3.2.2.1
    exact ih _ _ _ _ _ _ h b3 (nodes_mono b1.1 (x2.trans x3) piBuilt.bound) rhsBuilt.bound
      (fun pr hp => nodes_mono base.1 (x12.trans x3) (hctx pr hp))
      ⟨_, lhsBuilt.reads.mono x3.nodesExt.cells, rawSchemaUse_of_close used⟩
  · cases Result.ok_injective h
    exact ⟨lhs, read, used⟩


private theorem holds_schema_row {rows Δ v out ctx ty lhs rhs n}
    (hv : VS rows Δ v) (ht : Live v ty) (hr : Live v rhs)
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out))
    (domains : ∀ pair ∈ ctx.val, Live v pair.2)
    (used : ∃ raw, RawTermDenotes (termCell v.en.t.scope) lhs raw ∧ RawSchemaUse n raw) :
    ∃ d, rows n = some d := by
  obtain ⟨raw, read, huse⟩ := used
  have base := hv.base
  have hl := rawTermDenotes_lt base.1.terms.store read
  obtain ⟨built, p, l, r, wrap, cert⟩ := holds_certificate call
  obtain ⟨hb, ext, _⟩ := holds_loop_frame ctx v ty lhs rhs _ _ wrap base ht hl hr domains
  have hen : built.en = {v.en with t := built.en.t} := congrArg (·.en) hb
  obtain ⟨G, state⟩ := hv
  obtain ⟨st, _⟩ := state.terms ext
  rw [← hen] at st
  obtain ⟨G', _, schema⟩ := cert _ _ _ st.inv
  obtain ⟨_, wrapped, wrappedUse⟩ := holds_loop_schema_use ctx n _ _ _ _ _ _ wrap base ht hr domains
    ⟨raw, read, huse⟩
  have checked := schema.2.1 {Δ with locals := G'.locals Δ.context} ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have schemaUse := schemaUse_of_raw wrapped wrappedUse
  obtain ⟨d, row⟩ := schema_decl checked schemaUse
  change (engineWorld built.en).decl n = some d at row
  rw [engineWorld_decl_rows st.envOK.table] at row
  cases hrow : rows n with
  | none => simp [hrow] at row
  | some d' => exact ⟨d', rfl⟩


private def ResolvedNatRows (ev : env.Environment) (ctx : synthetic.Context) : Prop :=
  ResolvedDecl ev ctx "Nat.zero" ∧ ResolvedDecl ev ctx "Nat.succ"

private abbrev VerdictCall :=
  term.Terms → NativeVerdicts → U32 → Result (Bool × term.Terms × NativeVerdicts)

private abbrev LoopCall :=
  term.Terms → NativeVerdicts → U32 → native.Op → native.Closure → Slice native.Op → Usize →
    Result (Sum (term.Terms × NativeVerdicts) (Bool × term.Terms × NativeVerdicts))

private def RunReady (ev : env.Environment) (ctx : synthetic.Context) (t : term.Terms) : Prop :=
  ∃ rows, StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧ EnvOK t ev ctx rows

private def NatRowsCall (ev : env.Environment) (ctx : synthetic.Context) (fn : VerdictCall) : Prop :=
  ∀ t vs n out after, fn t vs n = Result.ok (true, out, after) →
    RunReady ev ctx t → ((∃ m, (m, true) ∈ vs.contents.entries) → ResolvedNatRows ev ctx) →
    ResolvedNatRows ev ctx

private def NatRowsLoop (ev : env.Environment) (ctx : synthetic.Context) (fn : LoopCall) : Prop :=
  ∀ t vs n op closure deps out after,
    fn t vs n op closure deps 0#usize = Result.ok (.inr (true, out, after)) →
    native.Op.dependencies op = Result.ok deps →
    RunReady ev ctx t → ((∃ m, (m, true) ∈ vs.contents.entries) → ResolvedNatRows ev ctx) →
    ResolvedNatRows ev ctx

private def SameNatSlots (v w : native.Verifier) : Prop :=
  w.zero = v.zero ∧ w.succ = v.succ

private theorem SameNatSlots.trans {u v w : native.Verifier}
    (uv : SameNatSlots u v) (vw : SameNatSlots v w) : SameNatSlots u w :=
  ⟨vw.1.trans uv.1, vw.2.trans uv.2⟩

private def SchemaStep (rows : U32 → Option env.Decl) (Δ : Ctx) (v w : native.Verifier) : Prop :=
  Step v w ∧ VS rows Δ w ∧ SameNatSlots v w

private theorem SchemaStep.trans {rows Δ v w u}
    (one : SchemaStep rows Δ v w) (two : SchemaStep rows Δ w u) : SchemaStep rows Δ v u :=
  ⟨one.1.trans two.1, two.2.1, one.2.2.trans two.2.2⟩

private theorem SchemaStep.read {rows Δ v w e raw} (step : SchemaStep rows Δ v w)
    (read : RawTermDenotes (termCell v.en.t.scope) e raw) : RawTermDenotes (termCell w.en.t.scope) e raw :=
  read.mono step.1.ext.nodesExt.cells

private theorem SchemaStep.live {rows Δ v w e} (step : SchemaStep rows Δ v w) (bound : Live v e) :
    Live w e := bound.lift step.1

private theorem schema_c {rows Δ v w n e} (state : VS rows Δ v)
    (call : native.Verifier.c v n = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.const n List.nil) := by
  obtain ⟨eq, built⟩ := verifier_c_term state.base call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.reads⟩

private theorem schema_hole {rows Δ v w p e} (state : VS rows Δ v)
    (call : native.Verifier.hole v = Result.ok ((p, e), w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.free p) := by
  obtain ⟨_, eq, built⟩ := verifier_hole_term state.base call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.reads⟩

private theorem schema_bool {rows Δ v w b e} (state : VS rows Δ v)
    (call : native.Verifier.bool_lit v b = Result.ok (some e, w)) :
    SchemaStep rows Δ v w ∧ Live w e := by
  obtain ⟨_, _, _, _, eq, built⟩ := verifier_bool_lit_term state.base call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.bound⟩

private theorem schema_app {rows Δ v w fn e args fnRaw argsRaw} (state : VS rows Δ v)
    (fnRead : RawTermDenotes (termCell v.en.t.scope) fn fnRaw)
    (argsRead : List.Forall₂ (RawTermDenotes (termCell v.en.t.scope)) args.val argsRaw)
    (call : native.Verifier.app v fn args = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (argsRaw.foldl .app fnRaw) := by
  obtain ⟨eq, built⟩ := verifier_app_term state.base fnRead argsRead call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.reads⟩

private theorem schema_succ {rows Δ v w arg e argRaw} (state : VS rows Δ v)
    (read : RawTermDenotes (termCell v.en.t.scope) arg argRaw)
    (call : native.Verifier.impl.succ v arg = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.app (.const v.succ List.nil) argRaw) := by
  unfold native.Verifier.impl.succ at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨head, w1⟩, constant, call⟩ := bind_eq_ok call
  obtain ⟨step1, fnRead⟩ := schema_c state constant
  obtain ⟨step2, result⟩ := schema_app step1.2.1 fnRead
    (by exact List.Forall₂.cons (step1.read read) List.Forall₂.nil) call
  exact ⟨step1.trans step2, result⟩

private theorem schema_app2 {rows Δ v w f a b e rawA rawB} (state : VS rows Δ v)
    (ha : RawTermDenotes (termCell v.en.t.scope) a rawA) (hb : RawTermDenotes (termCell v.en.t.scope) b rawB)
    (call : native.Verifier.app2 v f a b = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧
      RawTermDenotes (termCell w.en.t.scope) e (.app (.app (.const f List.nil) rawA) rawB) := by
  unfold native.Verifier.app2 at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨head, w1⟩, constant, call⟩ := bind_eq_ok call
  obtain ⟨step1, fnRead⟩ := schema_c state constant
  obtain ⟨step2, result⟩ := schema_app step1.2.1 fnRead
    (by exact List.Forall₂.cons (step1.read ha) (List.Forall₂.cons (step1.read hb) List.Forall₂.nil)) call
  exact ⟨step1.trans step2, result⟩

private theorem schema_hold {rows Δ v w ctx ty lhs rhs} (state : VS rows Δ v)
    (ht : Live v ty) (hl : Live v lhs) (hr : Live v rhs)
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), w))
    (domains : ∀ pair ∈ ctx.val, Live v pair.2) :
    SchemaStep rows Δ v w := by
  have base := state.base
  obtain ⟨G, st⟩ := state
  obtain ⟨built, p, l, r, G', wrapped, _, growth, hu, next, _, _⟩ :=
    holds_verifier_state st ht hl hr domains call
  obtain ⟨_, _, _, _, _, _, _, hWrap, _, _, tail⟩ := holds_calls call
  have eq : built = {v with en := {v.en with t := built.en.t}} :=
    (holds_loop_frame ctx v ty lhs rhs _ _ wrapped base ht hl hr domains).1
  refine ⟨⟨st.store, st.levels, growth, fun _ => by rw [hu]⟩, ⟨G', next⟩, ?_⟩
  rw [wrapped] at hWrap
  cases Result.ok_injective hWrap
  rcases tail with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rw [eq] <;> exact ⟨rfl, rfl⟩

private theorem schema_read_live {rows Δ v e raw} (state : VS rows Δ v)
    (read : RawTermDenotes (termCell v.en.t.scope) e raw) : Live v e :=
  rawTermDenotes_lt state.store.terms.store read


private theorem schema_base {rows Δ v w op} (state : VS rows Δ v)
    (call : native.Verifier.base v op none = Result.ok (some (), w)) :
    SchemaStep rows Δ v w ∧ ∃ d, rows v.zero = some d := by
  unfold native.Verifier.base native.Verifier.impl.nat native.Verifier.impl.zero at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px, x⟩, w2⟩, hole, call⟩ := bind_eq_ok call
  obtain ⟨⟨zero, w3⟩, buildZero, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, w4⟩, buildLhs, call⟩ := bind_eq_ok call
  obtain ⟨p1, natRead⟩ := schema_c state buildNat
  obtain ⟨p2, xRead⟩ := schema_hole p1.2.1 hole
  obtain ⟨p3, zeroRead⟩ := schema_c p2.2.1 buildZero
  obtain ⟨p4, lhsRead⟩ := schema_app2 p3.2.1 (p3.read xRead) zeroRead buildLhs
  have throughApp := p2.trans (p3.trans p4)
  have natLive := schema_read_live p4.2.1 (throughApp.read natRead)
  have xLive := schema_read_live p4.2.1 ((p3.trans p4).read xRead)
  have lhsLive := schema_read_live p4.2.1 lhsRead
  have p5 := schema_hold p4.2.1 natLive lhsLive xLive call (by vlive_slice)
  have zero_ := holds_schema_row p4.2.1 natLive xLive call (by vlive_slice)
    ⟨_, lhsRead, show RawSchemaUse w2.zero (.app (.app (.const op List.nil) (.free px)) (.const w2.zero List.nil))
      from .inr rfl⟩
  exact ⟨(p1.trans throughApp).trans p5, (p1.trans p2).2.2.1 ▸ zero_⟩

private theorem schema_add {rows Δ v w op} (state : VS rows Δ v)
    (call : native.Verifier.add v op = Result.ok (some (), w)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  unfold native.Verifier.add native.Verifier.impl.nat at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
  obtain ⟨⟨o, w2⟩, base, call⟩ := bind_eq_ok call
  cases o with
  | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
  | some yes =>
    obtain ⟨⟨⟨px, x⟩, w3⟩, holeX, call⟩ := bind_eq_ok call
    obtain ⟨⟨⟨py, y⟩, w4⟩, holeY, call⟩ := bind_eq_ok call
    obtain ⟨⟨sy, w5⟩, buildSy, call⟩ := bind_eq_ok call
    obtain ⟨⟨lhs, w6⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨xy, w7⟩, buildXy, call⟩ := bind_eq_ok call
    obtain ⟨⟨rhs, w8⟩, buildRhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨o1, w9⟩, check, call⟩ := bind_eq_ok call
    cases o1 with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some yes1 =>
      cases yes
      cases yes1
      obtain ⟨p1, natRead⟩ := schema_c state buildNat
      obtain ⟨p2, zero_⟩ := schema_base p1.2.1 base
      obtain ⟨p3, xRead⟩ := schema_hole p2.2.1 holeX
      obtain ⟨p4, yRead⟩ := schema_hole p3.2.1 holeY
      obtain ⟨p5, syRead⟩ := schema_succ p4.2.1 yRead buildSy
      obtain ⟨p6, lhsRead⟩ := schema_app2 p5.2.1 ((p4.trans p5).read xRead) syRead buildLhs
      obtain ⟨p7, xyRead⟩ := schema_app2 p6.2.1 ((p4.trans (p5.trans p6)).read xRead)
        ((p5.trans p6).read yRead) buildXy
      obtain ⟨p8, rhsRead⟩ := schema_succ p7.2.1 xyRead buildRhs
      have throughHoles := p2.trans (p3.trans p4)
      have throughApps := p5.trans (p6.trans (p7.trans p8))
      have natLive := schema_read_live p8.2.1 ((throughHoles.trans throughApps).read natRead)
      have rhsLive := schema_read_live p8.2.1 rhsRead
      have succ_ := holds_schema_row p8.2.1 natLive rhsLive check (by vlive_slice)
        ⟨_, (p7.trans p8).read lhsRead, show RawSchemaUse w4.succ
          (.app (.app (.const op List.nil) (.free px)) (.app (.const w4.succ List.nil) (.free py))) from .inr (.inl rfl)⟩
      exact ⟨p1.2.2.1 ▸ zero_, (p1.trans throughHoles).2.2.2 ▸ succ_⟩


private theorem schema_sub {rows Δ v w op closure} (state : VS rows Δ v)
    (call : native.Verifier.sub v op closure = Result.ok (some (), w)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  unfold native.Verifier.sub native.Verifier.impl.nat native.Verifier.impl.zero at call
  simp only [lift, bind_ok] at call
  obtain ⟨pred, _, call⟩ := bind_eq_ok call
  cases pred with
  | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
  | some pred =>
    obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
    obtain ⟨⟨zero, w2⟩, buildZero, call⟩ := bind_eq_ok call
    obtain ⟨⟨p, w3⟩, buildPred, call⟩ := bind_eq_ok call
    obtain ⟨⟨lhs, w4⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨o, w5⟩, checkZero, call⟩ := bind_eq_ok call
    cases o with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some yes =>
      obtain ⟨⟨⟨py, y⟩, w6⟩, holeY, call⟩ := bind_eq_ok call
      obtain ⟨⟨sy, w7⟩, buildSy, call⟩ := bind_eq_ok call
      obtain ⟨⟨lhs', w8⟩, buildLhs', call⟩ := bind_eq_ok call
      obtain ⟨⟨o1, w9⟩, checkSucc, call⟩ := bind_eq_ok call
      cases o1 with
      | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
      | some yes1 =>
        cases yes
        cases yes1
        obtain ⟨p1, natRead⟩ := schema_c state buildNat
        obtain ⟨p2, zeroRead⟩ := schema_c p1.2.1 buildZero
        obtain ⟨p3, predRead⟩ := schema_c p2.2.1 buildPred
        obtain ⟨p4, lhsRead⟩ := schema_app p3.2.1 predRead
          (by exact List.Forall₂.cons (p3.read zeroRead) List.Forall₂.nil) buildLhs
        have natLive := schema_read_live p4.2.1 ((p2.trans (p3.trans p4)).read natRead)
        have lhsLive := schema_read_live p4.2.1 lhsRead
        have zeroLive := schema_read_live p4.2.1 ((p3.trans p4).read zeroRead)
        have zero_ := holds_schema_row p4.2.1 natLive zeroLive checkZero (by vlive_slice)
          ⟨_, lhsRead, show RawSchemaUse w1.zero (.app (.const pred List.nil) (.const w1.zero List.nil)) from .inr rfl⟩
        have p5 := schema_hold p4.2.1 natLive lhsLive zeroLive checkZero (by vlive_slice)
        obtain ⟨p6, yRead⟩ := schema_hole p5.2.1 holeY
        obtain ⟨p7, syRead⟩ := schema_succ p6.2.1 yRead buildSy
        have throughSucc := p4.trans (p5.trans (p6.trans p7))
        obtain ⟨p8, lhsRead'⟩ := schema_app p7.2.1 (throughSucc.read predRead)
          (by exact List.Forall₂.cons syRead List.Forall₂.nil) buildLhs'
        have natLive' := (p5.trans (p6.trans (p7.trans p8))).live natLive
        have yLive := schema_read_live p8.2.1 ((p7.trans p8).read yRead)
        have succ_ := holds_schema_row p8.2.1 natLive' yLive checkSucc (by vlive_slice)
          ⟨_, lhsRead', show RawSchemaUse w6.succ
            (.app (.const pred List.nil) (.app (.const w6.succ List.nil) (.free py))) from .inr (.inl rfl)⟩
        have throughHole := (p1.trans (p2.trans p3)).trans (p4.trans (p5.trans p6))
        exact ⟨p1.2.2.1 ▸ zero_, throughHole.2.2.2 ▸ succ_⟩


private theorem bool_prefix {rows Δ v w1 w2 w3 w4 w5 nat ty yes no zero b} (state : VS rows Δ v)
    (buildNat : native.Verifier.impl.nat v = Result.ok (nat, w1))
    (buildType : native.Verifier.c w1 b = Result.ok (ty, w2))
    (buildYes : native.Verifier.bool_lit w2 true = Result.ok (some yes, w3))
    (buildNo : native.Verifier.bool_lit w3 false = Result.ok (some no, w4))
    (buildZero : native.Verifier.impl.zero w4 = Result.ok (zero, w5)) :
    SchemaStep rows Δ v w5 ∧ Live w5 nat ∧ Live w5 ty ∧ Live w5 yes ∧ Live w5 no ∧
      RawTermDenotes (termCell w5.en.t.scope) zero (.const v.zero List.nil) := by
  obtain ⟨p1, natRead⟩ := schema_c state buildNat
  obtain ⟨p2, tyRead⟩ := schema_c p1.2.1 buildType
  obtain ⟨p3, yesLive⟩ := schema_bool p2.2.1 buildYes
  obtain ⟨p4, noLive⟩ := schema_bool p3.2.1 buildNo
  obtain ⟨p5, zeroRead⟩ := schema_c p4.2.1 buildZero
  have p345 := p3.trans (p4.trans p5)
  have throughBooleans := p1.trans (p2.trans (p3.trans p4))
  exact ⟨throughBooleans.trans p5, schema_read_live p5.2.1 ((p2.trans p345).read natRead),
    schema_read_live p5.2.1 (p345.read tyRead), (p4.trans p5).live yesLive, p5.live noLive,
    throughBooleans.2.2.1 ▸ zeroRead⟩

private theorem schema_beq_or_ble {rows Δ v w op} (state : VS rows Δ v)
    (call : native.Verifier.beq v op = Result.ok (some (), w) ∨
      native.Verifier.ble v op = Result.ok (some (), w)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  rcases call with call | call <;>
    (first | unfold native.Verifier.beq at call | unfold native.Verifier.ble at call) <;>
    simp only [lift, bind_ok] at call
  all_goals
    obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
    obtain ⟨b, _, call⟩ := bind_eq_ok call
    cases b
    · exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    rename_i b
    obtain ⟨⟨ty, w2⟩, buildType, call⟩ := bind_eq_ok call
    obtain ⟨⟨yes, w3⟩, buildYes, call⟩ := bind_eq_ok call
    cases yes
    · exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨⟨no, w4⟩, buildNo, call⟩ := bind_eq_ok call
    cases no
    · exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨⟨zero, w5⟩, buildZero, call⟩ := bind_eq_ok call
    obtain ⟨start, natLive, tyLive, yesLive, noLive, zeroRead⟩ :=
      bool_prefix state buildNat buildType buildYes buildNo buildZero
  · obtain ⟨⟨lhs, w6⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨okZero, w7⟩, checkZero, call⟩ := bind_eq_ok call
    cases okZero with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some good =>
      obtain ⟨⟨⟨py, y⟩, w8⟩, holeY, call⟩ := bind_eq_ok call
      obtain ⟨⟨sy, w9⟩, buildSy, call⟩ := bind_eq_ok call
      obtain ⟨⟨lhs', w10⟩, buildLhs', call⟩ := bind_eq_ok call
      obtain ⟨⟨okSucc, w11⟩, checkSucc, call⟩ := bind_eq_ok call
      cases okSucc with
      | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
      | some good' =>
        cases good
        cases good'
        obtain ⟨p6, lhsRead⟩ := schema_app2 start.2.1 zeroRead zeroRead buildLhs
        have lhsLive := schema_read_live p6.2.1 lhsRead
        have p7 := schema_hold p6.2.1 (p6.live tyLive) lhsLive (p6.live yesLive) checkZero (by vlive_slice)
        obtain ⟨p8, yRead⟩ := schema_hole p7.2.1 holeY
        obtain ⟨p9, syRead⟩ := schema_succ p8.2.1 yRead buildSy
        have throughHole := p6.trans (p7.trans p8)
        have throughSucc := throughHole.trans p9
        obtain ⟨p10, lhsRead'⟩ := schema_app2 p9.2.1 (throughSucc.read zeroRead) syRead buildLhs'
        have steps := throughSucc.trans p10
        have natLive' := steps.live natLive
        have tyLive' := steps.live tyLive
        have noLive' := steps.live noLive
        refine ⟨holds_schema_row p10.2.1 tyLive' noLive' checkSucc (by vlive_slice)
          ⟨_, lhsRead', .inl (.inr rfl)⟩, ?_⟩
        have succ_ := holds_schema_row p10.2.1 tyLive' noLive' checkSucc (by vlive_slice)
          ⟨_, lhsRead', show RawSchemaUse w8.succ
            (.app (.app (.const op List.nil) (.const v.zero List.nil)) (.app (.const w8.succ List.nil) (.free py)))
            from .inr (.inl rfl)⟩
        exact (start.trans throughHole).2.2.2 ▸ succ_
  · obtain ⟨⟨⟨py, y⟩, w6⟩, holeY, call⟩ := bind_eq_ok call
    obtain ⟨⟨lhs, w7⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨okZero, w8⟩, checkZero, call⟩ := bind_eq_ok call
    cases okZero with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some good =>
      obtain ⟨⟨⟨px, x⟩, w9⟩, holeX, call⟩ := bind_eq_ok call
      obtain ⟨⟨sx, w10⟩, buildSx, call⟩ := bind_eq_ok call
      obtain ⟨⟨lhs', w11⟩, buildLhs', call⟩ := bind_eq_ok call
      obtain ⟨⟨okSucc, w12⟩, checkSucc, call⟩ := bind_eq_ok call
      cases okSucc with
      | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
      | some good' =>
        cases good
        cases good'
        obtain ⟨p6, yRead⟩ := schema_hole start.2.1 holeY
        obtain ⟨p7, lhsRead⟩ := schema_app2 p6.2.1 (p6.read zeroRead) yRead buildLhs
        have throughLhs := p6.trans p7
        have natLive' := throughLhs.live natLive
        have lhsLive := schema_read_live p7.2.1 lhsRead
        have p8 := schema_hold p7.2.1 (throughLhs.live tyLive) lhsLive (throughLhs.live yesLive) checkZero (by vlive_slice)
        obtain ⟨p9, xRead⟩ := schema_hole p8.2.1 holeX
        obtain ⟨p10, sxRead⟩ := schema_succ p9.2.1 xRead buildSx
        have throughHole := throughLhs.trans (p8.trans p9)
        have throughSucc := throughHole.trans p10
        obtain ⟨p11, lhsRead'⟩ := schema_app2 p10.2.1 sxRead (throughSucc.read zeroRead) buildLhs'
        have steps := throughSucc.trans p11
        have natLive'' := steps.live natLive
        have tyLive' := steps.live tyLive
        have noLive' := steps.live noLive
        refine ⟨holds_schema_row p11.2.1 tyLive' noLive' checkSucc (by vlive_slice) ⟨_, lhsRead', .inr rfl⟩, ?_⟩
        have succ_ := holds_schema_row p11.2.1 tyLive' noLive' checkSucc (by vlive_slice)
          ⟨_, lhsRead', show RawSchemaUse w9.succ
            (.app (.app (.const op List.nil) (.app (.const w9.succ List.nil) (.free px))) (.const v.zero List.nil))
            from .inl (.inr (.inl rfl))⟩
        exact (start.trans throughHole).2.2.2 ▸ succ_


private theorem base_checks_nat_rows {rows Δ v out opName ev closure op deps} (state : VS rows Δ v)
    (depsCall : native.Op.dependencies op = Result.ok deps) (empty : ¬ (0#usize : Usize) < Slice.len deps)
    (call : native.Verifier.op v op opName ev closure = Result.ok (some (), out)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  cases op with
  | Add => exact schema_add state call
  | Sub => exact schema_sub state call
  | Beq => exact schema_beq_or_ble state (.inl call)
  | Ble => exact schema_beq_or_ble state (.inr call)
  | _ =>
    cases Result.ok_injective depsCall
    exact (empty (by decide)).elim

set_option maxHeartbeats 800000 in
-- The three mutual steps unfold the extracted verifier bodies.
/-- The first dependency of a successful run already needs both constructor rows. At the end of
an empty dependency list, the operation's own schemas supply them. -/
private theorem verify_nat_rows {ev ctx kn} (hk : nbe.Known.new ev ctx = Result.ok kn)
    (resolved : KnownResolutions ev ctx kn) :
    NatRowsCall ev ctx (fun t => native.verify t ev ctx) := by
  refine native.verify.fixpoint_induct ev ctx (NatRowsCall ev ctx) (NatRowsCall ev ctx)
    (NatRowsLoop ev ctx) (by unfold NatRowsCall; admissible_call_eq_ok)
    (by unfold NatRowsCall; admissible_call_eq_ok) (by unfold NatRowsLoop; admissible_call_eq_ok) ?_ ?_ ?_
  · intro verify ih t vs n out after h ready prior
    dsimp only at h
    obtain ⟨o, lookup, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨⟨yes, t1, vs1⟩, checked, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have positive := (Prod.mk.inj (Result.ok_injective h)).1
      subst yes
      exact ih _ _ _ _ _ checked ready prior
    | some yes =>
      have positive := (Prod.mk.inj (Result.ok_injective h)).1
      subst yes
      exact prior ⟨n, hashmap_get_mem_u32 lookup⟩
  · intro verifyLoop ih t vs n out after h ready prior
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
    | some op =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨d, _, h⟩ := bind_eq_ok h
      cases d with
      | none => exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
      | some d =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
        obtain ⟨found, _, h⟩ := bind_eq_ok h
        cases found with
        | none => exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
        | some closure =>
          obtain ⟨deps, dependencyCall, h⟩ := bind_eq_ok h
          obtain ⟨result, loopCall, h⟩ := bind_eq_ok h
          rcases result with ⟨_, _⟩ | ⟨verdict, _, _⟩
          · exact nomatch (Prod.mk.inj (Result.ok_injective h)).1
          · cases Result.ok_injective h
            exact ih _ _ _ _ _ _ _ _ loopCall dependencyCall ready prior
  · intro authorized verifyLoop ihAuth _ t vs n op closure deps out after h dependencyCall ready prior
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨o, _, h⟩ := bind_eq_ok h
      split at h
      · exact nomatch Result.ok_injective h
      · obtain ⟨⟨yes, t1, vs1⟩, checked, h⟩ := bind_eq_ok h
        cases yes
        · exact nomatch Result.ok_injective h
        · exact ihAuth _ _ _ _ _ checked ready prior
    · rename_i done_
      have call : native.verify_loop t ev ctx vs n op closure deps 0#usize = Result.ok (.inr (true, out, after)) := by
        rw [native.verify_loop.eq_def]
        simp only [done_, ↓reduceIte]
        exact h
      obtain ⟨k, nat, zero, succ, mark, hb, en, one, built, boolean, r, v, known, hn, hz, hs,
        _, _, engine, levelCall, _, checked, accepted, _, _⟩ := verify_loop_op_calls done_ call
      have same : k = kn := Result.ok_injective (known.symm.trans hk)
      subst k
      have good : r = some () := by
        cases r with
        | none => change true = false at accepted; cases accepted
        | some u => cases u; rfl
      rw [good] at checked
      obtain ⟨rows, store, levels, inst, envOK⟩ := ready
      obtain ⟨G, Δ, st, _, _, _, _, _, het, heenv, _, _⟩ :=
        verifier_state_new store levels inst envOK known resolved engine
      obtain ⟨st1, _, _, _, _, _⟩ := verifier_one st levelCall
      have hv : VS rows Δ ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ := ⟨G, st1⟩
      obtain ⟨⟨dz, rowz⟩, ⟨ds, rows_⟩⟩ := base_checks_nat_rows hv dependencyCall done_ checked
      refine ⟨⟨zero, dz, resolved 1 _ _ rfl (by change some kn.nat_zero = some (some zero); rw [hz]), ?_⟩,
        ⟨succ, ds, resolved 2 _ _ rfl (by change some kn.nat_succ = some (some succ); rw [hs]), ?_⟩⟩
      · simpa only [rowz] using envOK.table.map zero
      · simpa only [rows_] using envOK.table.map succ


/-- The two positive resolutions and their declaration rows survive the transports of a receipt. -/
private theorem receipt_nat_rows {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    ResolvedNatRows ev ctx := by
  induction receipt with
  | run store levels inst envOK known resolved _ previous call ih =>
    refine verify_nat_rows known resolved _ _ _ _ _ call
      ⟨_, store, levels, inst, envOK⟩ ?_
    rintro ⟨m, positive⟩
    exact ih m positive
  | grow =>
    rename_i heads rows receipt ih
    rcases ih with ⟨⟨z, dz, zHead, zRow⟩, ⟨s, ds, sHead, sRow⟩⟩
    obtain ⟨dz', zRow', _⟩ := rows z dz zRow
    obtain ⟨ds', sRow', _⟩ := rows s ds sRow
    exact ⟨⟨z, dz', heads _ (by simp [knownTexts]) _ zHead, zRow'⟩,
      ⟨s, ds', heads _ (by simp [knownTexts]) _ sHead, sRow'⟩⟩
  | shrink => assumption

theorem authorizedNatReserved : AuthorizedNatReserved := by
  intro en rows envOK ctx known n authorized
  obtain ⟨zero, succ⟩ := receipt_nat_rows authorized.2
  have E : EnvOK en.t en.env en.context rows := ctx.symm ▸ envOK
  have K : KnownOK en.env en.context en.known := ctx.symm ▸ knownOK_live known
  exact ⟨reserved_of_resolved E (K en.known.nat_zero _ (by simp [knownSlots])) (by simp [reservedTexts]) zero,
    reserved_of_resolved E (K en.known.nat_succ _ (by simp [knownSlots])) (by simp [reservedTexts]) succ⟩


end Layered.Check
