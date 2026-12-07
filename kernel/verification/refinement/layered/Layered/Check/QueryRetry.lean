import Layered.Check.HoldsRefusal
import Layered.Check.QueryLoop
import Layered.Check.QueryRead
import Layered.Check.ValidateAllDeps
import Layered.Check.NativeVerdicts
import Layered.Check.InputBuilders
import Layered.Check.Transaction
import Layered.Check.GenerateStages

/-!
# The checker's operations on every verdict

A query pass that requests a native authorization continues with the terms and value store it ended with, whatever
its verdict was. `Checker::reduce`, `Checker::infer` and `Checker::defeq` run the engine's public operations, each
followed by `diagnostic::verdict`: an accepted result passes through, and a refusal is read back. On every verdict
each operation is a readback step of the engine (`ReadbackPostIn`), in either authorization mode.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Session

namespace Layered.Check

variable {rows : U32 → Option env.Decl} {A : Bool} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}

/-! ### The engine's public operations -/

theorem weak_head_frameIn {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.weak_head en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ w, r = .Ok w → ValAt G' Δ (EngineRd out) out.d w := by
  unfold nbe.Engine.weak_head at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨a, ra, ba, aa⟩ := hv
  obtain ⟨G1, pre, result⟩ := engine_whnf_sound _ inv ra ba aa run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun w okW => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success w okW
  obtain ⟨b, read, bound, use, _⟩ := result
  exact ⟨b, read, by rw [pre.sameD]; exact bound _ ba, use Δ aa⟩

theorem read_back_frameIn {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.read_back en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ x, r = .Ok x → x.val < arenaLen out.t.scope.nodes := by
  unfold nbe.Engine.read_back at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨G1, pre, hout, hf⟩ := quote_valIn inv outer hv run
  obtain ⟨G', post, success⟩ := read_verdictIn pre.inv pre.outer hf diag
  refine ⟨G', pre.trans post, fun x hx => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success x hx
  exact hout x rfl

theorem infer_term_frameIn {e : U32} {chk : Bool} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : nbe.Engine.infer_term en chk e = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_infer_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allows)⟩

/-! ### The checker's operations -/

theorem reduce_frameIn {ck ck' : check.Checker} {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en) (he : e.val < arenaLen ck.en.t.scope.nodes)
    (call : check.Checker.reduce ck e = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      ∀ x, r = .Ok x → x.val < arenaLen ck'.en.t.scope.nodes := by
  unfold check.Checker.reduce at call
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G, .refl inv outer, rfl, fun x hx => by cases hx; exact he⟩
  · obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
    obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G1, p1, rfl, fun _ hx => by cases hx⟩
    | Ok val =>
      obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
      obtain ⟨G2, p2, v2⟩ := weak_head_frameIn p1.inv p1.outer (v1 val rfl) h2
      cases r2 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G2, p1.trans p2, rfl, fun _ hx => by cases hx⟩
      | Ok val1 =>
        obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
        obtain ⟨G3, p3, v3⟩ := read_back_frameIn p2.inv p2.outer (v2 val1 rfl) h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G3, (p1.trans p2).trans p3, rfl, v3⟩

theorem infer_frameIn {ck ck' : check.Checker} {e : U32} {chk : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.infer ck e chk = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      ∀ x, r = .Ok x → x.val < arenaLen ck'.en.t.scope.nodes := by
  unfold check.Checker.infer at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := infer_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl, fun _ hx => by cases hx⟩
  | Ok val =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, v2⟩ := read_back_frameIn p1.inv p1.outer (v1 val rfl) h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G2, p1.trans p2, rfl, v2⟩

theorem defeq_frameIn {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.defeq ck a b = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } := by
  unfold check.Checker.defeq at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl⟩
  | Ok x =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, v2⟩ := eval_term_frameIn p1.inv p1.outer h2
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G2, p1.trans p2, rfl⟩
    | Ok y =>
      obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
      obtain ⟨G3, p3⟩ := types_agree_frameIn p2.inv p2.outer (valAt_post p2 (v1 x rfl)) (v2 y rfl) h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G3, (p1.trans p2).trans p3, rfl⟩

/-! ### Declarations stay closed while the terms grow -/

theorem RawTermDenotes.child_raw {nodes : Nat → Option expr_ast.Node} {e c : U32} {x : expr_ast.Node}
    {raw : RawTerm} (h : RawTermDenotes nodes e raw) (hx : nodes e.val = some x) (hc : c ∈ nodeChildren x) :
    ∃ rc, RawTermDenotes nodes c rc := by
  cases h with
  | app hn h1 h2 | lam hn h1 h2 | pi hn h1 h2 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | letE hn h1 h2 h3 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | proj hn h1 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact ⟨_, h1⟩
  | _ => rename_i hn; rw [hn] at hx; cases hx; simp [nodeChildren] at hc

/-- A node below a root that decodes in a smaller arena, in a larger one, is below it in the smaller one and
decodes there. -/
theorem nodeBelow_back {nb na : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends nb na) {root : U32}
    {raw : RawTerm} (hr : RawTermDenotes (arenaCell nb) root raw) {e : U32}
    (h : NodeBelow (arenaCell na) root e) :
    NodeBelow (arenaCell nb) root e ∧ ∃ re, RawTermDenotes (arenaCell nb) e re := by
  induction h with
  | root => exact ⟨.root, _, hr⟩
  | child _ hxe hc ih =>
    obtain ⟨hb, re, hre⟩ := ih
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hre
    have hy' := hx _ _ hy
    rw [hxe] at hy'
    cases hy'
    exact ⟨.child hb hy hc, RawTermDenotes.child_raw hre hy hc⟩

/-- The roots of a declared row are closed terms. -/
theorem EnvOK.root_closed {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) {m : U32} {d : env.Decl}
    (hd : lookupDeclInMap ev.decls m = Result.ok (some d)) {root : U32} (hroot : root ∈ declRoots d) :
    TermClosed t root := by
  have hrow : rows m = some d := by
    have := hE.table.map m
    rw [hd] at this
    exact (Result.ok_injective this).symm
  unfold declRoots at hroot
  rcases List.mem_cons.mp hroot with rfl | hroot
  · exact hE.tyClosed m d hrow
  · cases hk : d.kind <;> simp only [hk, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hroot
    case Definition v hints => rw [hroot]; exact hE.valueClosed m d v hints hrow hk
    case Recursor np ni nm nmin rules k ind =>
      obtain ⟨r, hr, rfl⟩ := hroot
      exact hE.rhsClosed m d np ni nm nmin rules k ind r hrow hk hr

/-- The declarations stay closed while the node arena grows. -/
theorem DeclsClosed.grow {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : DeclsClosed t ev) (hE : EnvOK t ev ctx rows)
    (hx : ArenaExtends t.scope.nodes t'.scope.nodes) : DeclsClosed t' ev where
  partialShape := h.partialShape
  consts := fun m d hd root hroot n hreach => by
    obtain ⟨raw, hraw, -⟩ := hE.root_closed hd hroot
    exact h.consts m d hd root hroot n (constReach_back hx hreach hraw)
  blockMeta := h.blockMeta
  nat := fun m d hd root hroot e k hb hc => by
    obtain ⟨raw, hraw, -⟩ := hE.root_closed hd hroot
    obtain ⟨hb', re, hre⟩ := nodeBelow_back hx hraw hb
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hre
    have hy' := hx _ _ hy
    rw [hc] at hy'
    cases hy'
    exact h.nat m d hd root hroot e k hb' hy
  str := fun m d hd root hroot e k hb hc => by
    obtain ⟨raw, hraw, -⟩ := hE.root_closed hd hroot
    obtain ⟨hb', re, hre⟩ := nodeBelow_back hx hraw hb
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hre
    have hy' := hx _ _ hy
    rw [hc] at hy'
    cases hy'
    exact h.str m d hd root hroot e k hb' hy

/-! ### The request of a pass -/

/-- A fresh engine requests no native operation. -/
theorem engine_new_wanted {t : term.Terms} {nodes : Option (storage.Base expr_ast.Node)}
    {metas : Option (storage.Base scope_backend.Meta)} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {en : nbe.Engine}
    (h : nbe.Engine.new t nodes metas ev ctx s params unsafe_ partial_ = Result.ok en) : en.wanted = none := by
  unfold nbe.Engine.new at h
  rcases hls : s.last_scope with ⟨v, b, b1, scope⟩
  rw [hls] at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_eq_ok h
  iterate 10 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

theorem QueryChecker.wanted {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms} {s : nbe.Store}
    {ck : check.Checker} (hq : QueryChecker ev params t s ck) : ck.en.wanted = none := by
  obtain ⟨v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new check.Checker.with_safety at hck
  obtain ⟨store1, -, h0⟩ := bind_eq_ok hck
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  exact (engine_new_wanted hnew :)

/-- A query pass starts with the verdict map it is given, or with an empty one. -/
theorem QueryChecker.receipts {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms}
    {s : nbe.Store} {ck : check.Checker} (hq : QueryChecker ev params t s ck)
    (hv : VerdictsOK t ev synthetic.Context.LIVE s.native) :
    VerdictsOK t ev synthetic.Context.LIVE ck.en.s.native := by
  obtain ⟨v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new check.Checker.with_safety at hck
  obtain ⟨store1, hs1, h0⟩ := bind_eq_ok hck
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  have hn1 : store1.native = s.native := by
    unfold nbe.Store.new_local_context at hs1
    simp only [lift, bind_ok] at hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, same, cleared⟩ := engine_new_fields hnew
  by_cases hk : store1.verdict_known = en.known
  · change VerdictsOK t ev _ en.s.native
    rw [same hk, hn1]
    exact hv
  · intro m hm
    change (m, true) ∈ en.s.native.contents.entries at hm
    rw [cleared hk] at hm
    simp at hm

theorem checker_local_wanted {c c' : check.Checker} {ty x : U32} {val binder : Option U32}
    (h : check.Checker.local c ty val binder = Result.ok (x, c')) : c'.en.wanted = c.en.wanted := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpl, h⟩ := bind_eq_ok h
  have he : e.wanted = c.en.wanted := by
    unfold nbe.Engine.push_local at hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    cases Result.ok_injective hpl
    rfl
  cases binder with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact he
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact he

theorem open_loop0_loop0_wanted (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out →
        (∀ err c', out = Sum.inl (err, c') → c'.en.wanted = c.en.wanted) ∧
        (∀ c' ls' body, out = Sum.inr (c', ls', body) → c'.en.wanted = c.en.wanted) := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have hs : (∀ err c', s1 = Sum.inr (err, c') → c'.en.wanted = c.en.wanted) ∧
        (∀ c1 ls1 b, s1 = Sum.inl (c1, ls1, b) → c1.en.wanted = c.en.wanted) := by
      cases n1 with
      | Lam ty b =>
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective h3
          obtain ⟨⟨ty1, t1⟩, -, hin1⟩ := bind_eq_ok hin
          obtain ⟨⟨x, ck⟩, hloc, hin2⟩ := bind_eq_ok hin1
          obtain ⟨ls2, -, hin3⟩ := bind_eq_ok hin2
          cases Result.ok_injective hin3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; have hw := checker_local_wanted hloc; exact hw⟩
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective hx
          cases Result.ok_injective h3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; rfl⟩
      | Let ty v b =>
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective h3
          obtain ⟨⟨ty1, t1⟩, -, hin1⟩ := bind_eq_ok hin
          obtain ⟨⟨v1, t2⟩, -, hin2⟩ := bind_eq_ok hin1
          obtain ⟨⟨x, ck⟩, hloc, hin3⟩ := bind_eq_ok hin2
          obtain ⟨ls2, -, hin4⟩ := bind_eq_ok hin3
          cases Result.ok_injective hin4
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; have hw := checker_local_wanted hloc; exact hw⟩
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective hx
          cases Result.ok_injective h3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; rfl⟩
      | _ =>
        iterate 6 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ⟨(fun _ _ h => by cases h; rfl), fun _ _ _ h => by cases h⟩
    cases s1 with
    | inl p =>
      obtain ⟨c1, ls1, b⟩ := p
      have hw1 := hs.2 c1 ls1 b rfl
      obtain ⟨ih1, ih2⟩ := ih _ _ _ _ _ h2
      exact ⟨fun err c' ho => (ih1 err c' ho).trans hw1, fun c' ls' body ho => (ih2 c' ls' body ho).trans hw1⟩
    | inr p =>
      obtain ⟨err, c'⟩ := p
      have hw := hs.1 err c' rfl
      cases Result.ok_injective h2
      exact ⟨(fun _ _ ho => by cases ho; exact hw), fun _ _ _ ho => by cases ho⟩
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨(fun _ _ ho => by cases ho), fun _ _ _ ho => by cases ho; rfl⟩

theorem open_loop0_wanted (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out → out.2.en.wanted = c.en.wanted := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h1; rfl
  | some p =>
    obtain ⟨q, e⟩ := p
    obtain ⟨sm, hs, h2⟩ := bind_eq_ok h1
    have hw := open_loop0_loop0_wanted n q _ _ _ _ _ hs
    cases sm with
    | inl p1 =>
      obtain ⟨e1, c1⟩ := p1
      cases Result.ok_injective h2
      exact hw.1 _ _ rfl
    | inr t =>
      obtain ⟨c1, ls1, body⟩ := t
      obtain ⟨⟨i, t1⟩, -, h3⟩ := bind_eq_ok h2
      obtain ⟨bs1, -, h4⟩ := bind_eq_ok h3
      exact (ih _ _ _ _ _ h4).trans (show c1.en.wanted = c.en.wanted from hw.2 c1 ls1 body rfl)

/-- `open` requests no native operation of its own. -/
theorem open_wanted {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (h : parse.query.open ck es n = Result.ok (r, ck')) : ck'.en.wanted = ck.en.wanted := by
  unfold parse.query.open at h
  obtain ⟨it, -, h1⟩ := bind_eq_ok h
  obtain ⟨en, -, h2⟩ := bind_eq_ok h1
  exact open_loop0_wanted n _ _ _ _ _ h2

/-! ### A pass that requests an authorization -/

/-- The operands of a query. -/
def queryOperands : parse.query.Query → List U32
  | .Whnf e => [e]
  | .Infer e => [e]
  | .DefEq a b => [a, b]

/-- Opening a query's single operand: its body lies in the opened store, and closing a later checker's term over the
opened locals is a checker step. -/
theorem retry_open_first (hF : NativeAuthorizedFrame) {G : Ghost} {Δ : Ctx} {ck ck1 : check.Checker} {e : U32}
    {n : Usize} {ls bs : alloc.vec.Vec U32} {ta : RawTerm}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (hloc : ck.en.locals.val = []) (hta : RawTermDenotes (arenaCell ck.en.t.scope.nodes) e ta)
    (hrun : OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs) :
    ∃ r, bs.val = [r] ∧ QuotePost rows G Δ ck.en ck1.en G ∧ ck1.en.«meta».val = [] ∧
      r.val < arenaLen ck1.en.t.scope.nodes ∧
      ∀ {G2 : Ghost} {ck2 ck3 : check.Checker} {w0 w : U32} {lam : Bool},
        QuotePost rows G Δ ck1.en ck2.en G2 → ck2.en.locals = ck1.en.locals → ck2.en.«meta» = ck1.en.«meta» →
        w0.val < arenaLen ck2.en.t.scope.nodes → ls.val ≠ [] →
        check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 lam = Result.ok (w, ck3) →
        QuotePost rows G2 Δ ck2.en ck3.en G2 := by
  cases hrun with
  | @cons _ _ _ _ _ _ q1 c1 ls' bodyA r1 t1 bs' _ _ _ hsA hsubA hpushA _ hrun2 =>
  cases hrun2 with
  | nil =>
  have hnil : List.Forall₂ (RawTermDenotes (arenaCell ck.en.t.scope.nodes)) (alloc.vec.Vec.new U32).val
      ([] : List RawTerm) := .nil
  have hne0 : (alloc.vec.Vec.new U32).val ≠ [] → ck.en.locals.val ≠ [] := fun h => absurd rfl h
  obtain ⟨hpA, hmA, -, hneA, tbA, fsA, htbA, hfsA⟩ := openSteps_post hF hsA hinv ho hmeta hta hnil hne0
  obtain ⟨hpSA, hrA⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hpA.inv hpA.outer
    hmA (by simpa [alloc.vec.Vec.deref] using hneA) htbA (by simpa [alloc.vec.Vec.deref] using hfsA) hsubA
  have hbs : bs.val = [r1] := by
    have := vec_push_val hpushA
    simpa [alloc.vec.Vec.new] using this
  have hp1 := hpA.trans hpSA
  refine ⟨r1, hbs, hp1, hmA, ?_, ?_⟩
  · obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hrA
    exact arenaCell_some_lt hp1.outer.store.terms.nodesWF hnd
  · intro G2 ck2 ck3 w0 w lam hq hlocs2 hmeta2 hw0 hne hbind
    obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hlocs1, hxs, hob⟩ := openSteps_first hF hsA hinv ho hmeta hta hnil hne0 rfl
    obtain ⟨ysl, hysl, hyslen⟩ := openSteps_locals hsA
    have hlen0 : ck.en.locals.val.length = 0 := by rw [hloc]; rfl
    rw [hlen0] at hob
    have hx12 : ArenaExtends c1.en.t.scope.nodes ck2.en.t.scope.nodes := hpSA.xN.trans hq.xN
    have hloc2 : ck2.en.locals.val = [] ++ zs := by
      rw [hlocs2]
      change c1.en.locals.val = [] ++ zs
      rw [hlocs1, hloc]
    have hlsxs : ls.val = xs := by simpa [alloc.vec.Vec.new] using hls1
    have hysl0 : ls.val = ysl := by simpa [alloc.vec.Vec.new] using hysl
    have hxslen : xs.length = n.val := by rw [← hlsxs, hysl0]; exact hyslen rfl
    have hzlen : zs.length = n.val := by
      rw [(hob.length).2, ← (hob.length).1, ← hxs.length_eq, hxslen]
    obtain ⟨ys, hys, -, -⟩ := opened_varOK (a := ck2.en.t.scope.nodes) (locals := ck2.en.locals)
      (hxs.imp fun _ _ h => hx12 _ _ h) (hob.mono hx12) hloc2 rfl
    have hnd_ids := (OpenedBinders.ids_ge hob).2
    have hxne : xs ≠ [] := hlsxs ▸ hne
    have hnpos : 0 < n.val := by rw [← hxslen]; exact List.length_pos_of_ne_nil hxne
    have hn' : n.val = (n.val - 1) + 1 := by omega
    have hsmall : (alloc.vec.Vec.deref ls).val.length < 2 ^ 32 := by
      have := opened_vars_small hxs hnd_ids (k := n.val - 1) (by rw [← hn']; exact hpeelA)
      simpa [alloc.vec.Vec.deref, hlsxs] using this
    obtain ⟨rw0, hrw0⟩ := hq.outer.decodes hw0
    have hlocne : ck2.en.locals.val ≠ [] := by
      rw [hloc2]
      intro h0
      simp only [List.nil_append] at h0
      rw [h0] at hzlen
      simp at hzlen
      omega
    exact (checker_bind_post hF hq.inv hq.outer (by rw [hmeta2]; exact hmA) hlocne
      (by simpa [alloc.vec.Vec.deref, hlsxs] using hys) hsmall hrw0 hbind).1

/-- A pass that requests an authorization is a checker step, whatever its answer. Its `open` requests nothing, so
it opened its operands, and every later step is a checker step on every verdict. -/
theorem answer_retry_post (hF : NativeAuthorizedFrame) {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize} {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {op : U32} (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hmeta : ck.en.«meta».val = []) (hloc : ck.en.locals.val = []) (hw : ck.en.wanted = none)
    (hops : ∀ x ∈ queryOperands q, x.val < arenaLen ck.en.t.scope.nodes)
    (h : parse.query.answer ck q n = Result.ok (r, ck')) (hw' : ck'.en.wanted = some op) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by
  unfold parse.query.answer at h
  cases q
  case DefEq a b =>
    obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
    obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
    cases r2 with
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      rw [open_wanted hop, hw] at hw'
      cases hw'
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hop
      have hslv : sl.val = a :: b :: List.nil := by
        rw [← Result.ok_injective hsl]
        rfl
      rw [hslv] at hrun
      obtain ⟨ta, hta⟩ := ho.decodes (hops a (by simp [queryOperands]))
      obtain ⟨tb, htb⟩ := ho.decodes (hops b (by simp [queryOperands]))
      obtain ⟨hp1, -, -, -⟩ := openRun_post hF hrun hinv ho hmeta (tes := [ta, tb]) (.cons hta (.cons htb .nil))
        .nil .nil (fun h => absurd rfl h)
      obtain ⟨_, -, h3⟩ := bind_eq_ok h2
      obtain ⟨_, -, h4⟩ := bind_eq_ok h3
      obtain ⟨⟨r3, c3⟩, hdq, h5⟩ := bind_eq_ok h4
      obtain ⟨G2, p2, -⟩ := defeq_frameIn (A := true) hp1.inv (hp1.outer.toIn true) hdq
      cases r3 <;>
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
        exact ⟨G2, hp1.trans p2.toQuotePost⟩
  all_goals
    rename_i e
    obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
    obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
    cases r2 with
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      rw [open_wanted hop, hw] at hw'
      cases hw'
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hop
      have hslv : sl.val = e :: List.nil := by
        rw [← Result.ok_injective hsl]
        rfl
      rw [hslv] at hrun
      obtain ⟨ta, hta⟩ := ho.decodes (hops e (by simp [queryOperands]))
      obtain ⟨r1, hbs, hp1, hm1, hr1, hbindF⟩ := retry_open_first hF hinv ho hmeta hloc hta hrun
      obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
      have e2 := vec_index_usize_val hi2
      rw [hbs] at e2
      obtain rfl : r1 = i2 := by simpa using e2
      obtain ⟨⟨r3, c3⟩, hstep, h4⟩ := bind_eq_ok h3
      have hframe : ∃ G2, ReadbackPostIn true rows G Δ c2.en c3.en G2 ∧
          ∀ x, r3 = .Ok x → x.val < arenaLen c3.en.t.scope.nodes := by
        first
          | exact (reduce_frameIn (A := true) hp1.inv (hp1.outer.toIn true) hr1 hstep).imp fun _ h => ⟨h.1, h.2.2⟩
          | exact (infer_frameIn (A := true) hp1.inv (hp1.outer.toIn true) hstep).imp fun _ h => ⟨h.1, h.2.2⟩
      obtain ⟨G2, p2, hok2⟩ := hframe
      have q2 := p2.toQuotePost
      cases r3 with
      | Err _ =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
        exact ⟨G2, hp1.trans q2⟩
      | Ok w0 =>
        obtain ⟨rLv, -, h5⟩ := bind_eq_ok h4
        cases rLv with
        | Err _ =>
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
          exact ⟨G2, hp1.trans q2⟩
        | Ok u =>
          obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
          have hbv : b = ls.val.isEmpty := by
            simp only [alloc.vec.Vec.is_empty] at hb
            exact (Result.ok_injective hb).symm
          split at h6
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
            exact ⟨G2, hp1.trans q2⟩
          · rename_i hb0
            obtain ⟨⟨val2, c4⟩, hbind, h7⟩ := bind_eq_ok h6
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h7)
            have hne : ls.val ≠ [] := fun h0 => hb0 (by rw [hbv, h0]; rfl)
            exact ⟨G2, (hp1.trans q2).trans (hbindF q2 p2.sameLocals p2.meta (hok2 w0 rfl) hne hbind)⟩

/-! ### The passes of a query -/

/-- An authorization that keeps the cells keeps the world read off the terms. -/
theorem staticWorld_of_cells {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (hn : arenaCell t'.scope.nodes = arenaCell t.scope.nodes) (hl : arenaCell t'.u.levels = arenaCell t.u.levels) :
    staticWorld t' ev ctx kn = staticWorld t ev ctx kn := by
  have hm : ∀ n, NativeMatch t' ev ctx n ↔ NativeMatch t ev ctx n := fun n =>
    ⟨NativeMatch.of_equal_cells hn.symm hl.symm, NativeMatch.of_equal_cells hn hl⟩
  unfold staticWorld
  rw [hn, hl]
  simp only [hm]

/-- What a query pass needs of its terms and store: the term store's and environment's invariants, closed
declarations, receipts for the verdict map and a store invariant in the world read off the terms. -/
structure QueryState (rows : U32 → Option env.Decl) (ev : env.Environment) (kn : nbe.Known) (t : term.Terms)
    (s : nbe.Store) : Prop where
  store : StoreOK t.u.levels t.scope
  levels : LevelArenaWF t.u.levels
  inst : InstOK t
  env : EnvOK t ev synthetic.Context.LIVE rows
  closed : DeclsClosed t ev
  receipts : VerdictsOK t ev synthetic.Context.LIVE s.native
  inv : ∃ G, StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev

/-- Reserved safety at the world read off a pass's terms. -/
theorem QueryState.nat (hNR : AuthorizedNatReserved) {ev : env.Environment} {kn : nbe.Known} {t : term.Terms}
    {s : nbe.Store} (st : QueryState rows ev kn t s) (en : nbe.Engine)
    (hK : nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn) :
    ∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
      NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn) := by
  have h := hNR { en with t := t, env := ev, context := synthetic.Context.LIVE, known := kn } rows st.env rfl hK
  rwa [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h

/-- A pass that requests an authorization, and the authorization, keep what a query pass needs and extend the
terms. -/
theorem query_retry_step (hF : NativeAuthorizedFrame) (vf : VerifierFrame) (hNR : AuthorizedNatReserved)
    {ev : env.Environment} {kn : nbe.Known} {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {t t2 : term.Terms} {s : nbe.Store} {ck ck' : check.Checker}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)} {op : U32} {b : Bool}
    {hm : NativeVerdicts}
    (hK : nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn) (hR : KnownResolutions ev synthetic.Context.LIVE kn)
    (st : QueryState rows ev kn t s) (hops : ∀ x ∈ queryOperands q, x.val < arenaLen t.scope.nodes)
    (pass : QueryPass ev params q n t s ck r ck' (some op))
    (auth : native.authorized ck'.en.t ev synthetic.Context.LIVE ck'.en.s.native op = Result.ok (b, t2, hm)) :
    QueryState rows ev kn t2 { ck'.en.s with native := hm } ∧ ArenaExtends t.scope.nodes t2.scope.nodes ∧
      ArenaExtends t.u.levels t2.u.levels := by
  obtain ⟨hqc, hans, hwant⟩ := pass
  obtain ⟨G, hst⟩ := st.inv
  obtain ⟨G1, Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, hloc, hmeta, -⟩ :=
    query_checker_ok (rows := rows) hqc st.store st.levels st.inst st.env hK (st.nat hNR ck.en hK) hst
  obtain ⟨G2, hp⟩ := answer_retry_post hF hinv ho hmeta hloc hqc.wanted (by rw [hckt]; exact hops) hans hwant
  have hE1 : EnvOK ck'.en.t ev synthetic.Context.LIVE rows := by
    have := hp.outer.env
    rwa [hp.env, hp.context, hcke, hckc] at this
  have hxN : ArenaExtends t.scope.nodes ck'.en.t.scope.nodes := hckt ▸ hp.xN
  have hxL : ArenaExtends t.u.levels ck'.en.t.u.levels := hckt ▸ hp.xL
  have hclosed1 : DeclsClosed ck'.en.t ev := st.closed.grow st.env hxN
  have hv1 : VerdictsOK ck'.en.t ev synthetic.Context.LIVE ck'.en.s.native := by
    rw [hp.native]
    intro m hmem
    exact NativeMatch.mono hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (fun _ _ h => h) (fun _ _ h => h)
      (hqc.receipts st.receipts m hmem)
  have hS1 : StoreInv (staticWorld ck'.en.t ev synthetic.Context.LIVE kn) G2 ck'.en.s ev := by
    have := hp.inv.toStoreInv
    rwa [engineWorld_eq_staticWorld rfl (hp.env.trans hcke) (hp.context.trans hckc) (hp.known.trans hckk),
      hp.env, hcke] at this
  obtain ⟨hs2, hl2, hi2, nvals, -, lvals, -, -, -⟩ :=
    vf _ _ _ _ _ _ _ _ _ _ hp.outer.store hp.outer.levels hp.outer.inst hE1 hK hR hclosed1 hv1 auth
  have nodes := arenaCell_agree hp.outer.store.terms.nodesWF hs2.terms.nodesWF nvals
  have levels := arenaCell_agree hp.outer.levels.mem hl2.mem lvals
  have env2 : EnvOK t2 ev synthetic.Context.LIVE rows := envOK_of_cells_eq hE1 rfl rfl rfl hE1.namesWF
    rfl (fun _ => rfl) (congrFun nodes) (arenaLen_agree hp.outer.levels.mem hl2.mem lvals)
  have world := staticWorld_of_cells (ev := ev) (ctx := synthetic.Context.LIVE) (kn := kn) nodes levels
  have fresh := (authorized_verdicts vf hp.outer.store hp.outer.levels hp.outer.inst hE1 hK hR hclosed1 hv1 auth).1
  refine ⟨⟨hs2, hl2, hi2, env2, hclosed1.of_cells nodes, fresh, G2, ?_⟩, fun i x hx => ?_, fun i x hx => ?_⟩
  · exact hS1.mono_world_with_native (by rw [world]; exact WorldExtends.refl _) (VerdictsOK.nativeOK_static fresh)
  · rw [nodes]; exact hxN i x hx
  · rw [levels]; exact hxL i x hx

/-- Every authorization round of a query keeps what a query pass needs and extends the terms, so the pass of the
last round runs on terms and a store satisfying it. -/
theorem QueryPasses.state (hF : NativeAuthorizedFrame) (vf : VerifierFrame) (hNR : AuthorizedNatReserved)
    {ev : env.Environment} {kn : nbe.Known} {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    (hK : nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn) (hR : KnownResolutions ev synthetic.Context.LIVE kn)
    {t : term.Terms} {s : nbe.Store} {out : term.Terms × nbe.Store}
    (hp : QueryPasses ev params q n t s out) :
    QueryState rows ev kn t s → (∀ x ∈ queryOperands q, x.val < arenaLen t.scope.nodes) →
      QueryState rows ev kn out.1 out.2 ∧ ArenaExtends t.scope.nodes out.1.scope.nodes ∧
        ArenaExtends t.u.levels out.1.u.levels := by
  induction hp with
  | done => intro st _; exact ⟨st, fun _ _ h => h, fun _ _ h => h⟩
  | retry pass auth _ ih =>
    intro st hops
    obtain ⟨st2, hxN, hxL⟩ := query_retry_step hF vf hNR hK hR st hops pass auth
    obtain ⟨st3, hxN3, hxL3⟩ := ih st2 fun x hx =>
      Nat.lt_of_lt_of_le (hops x hx) (arenaLen_le_of_extends st.store.terms.nodesWF st2.store.terms.nodesWF hxN)
    exact ⟨st3, hxN.trans hxN3, hxL.trans hxL3⟩

#print axioms QueryPasses.state

/-- A store seeded with a verdict map satisfies the store invariant in every world that authorizes the map. -/
theorem with_verdicts_storeInv {known : nbe.Known} {hm : NativeVerdicts} {s : nbe.Store}
    (hs : nbe.Store.with_verdicts known hm = Result.ok s) {W : Nbe.World} {ev : env.Environment}
    (hn : NativeOK W ⟨s, ev⟩) : StoreInv W Ghost.init s ev := by
  unfold nbe.Store.with_verdicts at hs
  obtain ⟨fresh, hdef, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  have inv := (store_default_inv (W := W) (env := ev) hdef).1
  exact inv.transport (hnat := hn) (by cases inv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid

/-- The first pass of a query starts from the post-guard input's terms and the store its guards seed, which
satisfy what a query pass needs when the input's terms, environment and holders do. -/
theorem QueryStart.state {inp ready : parse.Input} {q : parse.query.Query} {store : nbe.Store}
    (start : QueryStart inp q ready store) (hok : StoreOK ready.t.u.levels ready.t.scope)
    (hlw : LevelArenaWF ready.t.u.levels) (hinst : InstOK ready.t)
    (hE : EnvOK ready.t ready.env synthetic.Context.LIVE rows) (hc : DeclsClosed ready.t ready.env)
    (base : HolderOK ready.t ready.env ready.base_verdicts.1 ready.base_verdicts.2)
    (pool : ∀ s ∈ ready.stores.val, HolderOK ready.t ready.env s.verdict_known s.native) :
    ∃ kn, nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn ∧
      KnownResolutions ready.env synthetic.Context.LIVE kn ∧ QueryState rows ready.env kn ready.t store := by
  have receipts := start.verdicts base pool
  obtain ⟨_, known, _, _, _, hk, _, hs⟩ := start
  exact ⟨known, hk, knownResolutions_of_live_known hk, hok, hlw, hinst, hE, hc, receipts, Ghost.init,
    with_verdicts_storeInv hs (VerdictsOK.nativeOK_static receipts)⟩

/-- A returning query passes its guards and runs its authorization rounds to a last pass whose terms and store
satisfy what a query pass needs and extend the post-guard input's terms. -/
theorem query_last_pass_state (hF : NativeAuthorizedFrame) (vf : VerifierFrame) (hNR : AuthorizedNatReserved)
    {inp out : parse.Input} {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {answer : parse.query.Answer} (run : parse.query.Input.query inp params q n = Result.ok (.Ok answer, out)) :
    ∃ ready store t s ck ck', QueryStart inp q ready store ∧
      QueryPasses ready.env params q n ready.t store (t, s) ∧
      QueryPass ready.env params q n t s ck (.Ok answer) ck' none ∧ out = { ready with t := ck'.en.t } ∧
      (StoreOK ready.t.u.levels ready.t.scope → LevelArenaWF ready.t.u.levels → InstOK ready.t →
        EnvOK ready.t ready.env synthetic.Context.LIVE rows → DeclsClosed ready.t ready.env →
        HolderOK ready.t ready.env ready.base_verdicts.1 ready.base_verdicts.2 →
        (∀ s ∈ ready.stores.val, HolderOK ready.t ready.env s.verdict_known s.native) →
        (∀ x ∈ queryOperands q, x.val < arenaLen ready.t.scope.nodes) →
        ∃ kn, nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn ∧
          KnownResolutions ready.env synthetic.Context.LIVE kn ∧ QueryState rows ready.env kn t s ∧
          (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
            NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) ∧
          ArenaExtends ready.t.scope.nodes t.scope.nodes ∧ ArenaExtends ready.t.u.levels t.u.levels ∧
          ∀ x ∈ queryOperands q, x.val < arenaLen t.scope.nodes) := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, last, hout⟩ := query_last_pass run
  refine ⟨ready, store, t, s, ck, ck', start, passes, last, hout, ?_⟩
  intro hok hlw hinst hE hc base pool hops
  obtain ⟨kn, hK, hR, st0⟩ := start.state hok hlw hinst hE hc base pool
  obtain ⟨st, hxN, hxL⟩ := passes.state hF vf hNR hK hR st0 hops
  exact ⟨kn, hK, hR, st, st.nat hNR ck.en hK, hxN, hxL, fun x hx =>
    Nat.lt_of_lt_of_le (hops x hx) (arenaLen_le_of_extends hok.terms.nodesWF st.store.terms.nodesWF hxN)⟩

#print axioms query_last_pass_state

end Layered.Check
