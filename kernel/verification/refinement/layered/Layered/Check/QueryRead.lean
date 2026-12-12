import Layered.Check.CheckLevels
import Layered.Check.QueryReclose
import Layered.Check.QuoteSound

/-!
# Reading Queries (`parse/query.rs`: `whnf_under`, `infer_under`)

`Input::whnf_under` and `Input::infer_under` open the first `n` binders of their operand, reduce or infer
its body, read the result back and close it over the opened locals again. Read-back soundness
(`QuoteSound.lean`) gives the returned term a reading definitionally equal to what the query asks for, and the
query's level check (`CheckLevels.lean`) certifies that the read-back result's levels use only the query's universe
parameters.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Input::whnf_under` returns the term answer of its query (`parse/query.rs:29-34`). -/
theorem whnf_under_query {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    parse.query.Input.query inp params (.Whnf e) n = Result.ok (.Ok (.Term w), inp') := by
  unfold parse.query.Input.whnf_under at h
  obtain ⟨⟨r, self1⟩, hq, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok ans =>
    cases ans with
    | DefEq _ => simp at h
    | Term v =>
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases h1
      exact hq

/-- A weak-head answer with no binders to open (`parse/query.rs:83-102`) is `Checker::reduce` on the operand itself,
followed by the level check. -/
theorem answer_whnf_zero {ck ck' : check.Checker} {e w : U32} {n : Usize} (hn : n.val = 0)
    (h : parse.query.answer ck (.Whnf e) n = Result.ok (.Ok (.Term w), ck')) :
    check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
  rw [hr2, hck2] at h2
  have hslv : sl.val = [e] := by
    rw [← Result.ok_injective hsl]
    rfl
  obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
  have e2 := vec_index_usize_val hi2
  rw [hbv, hslv] at e2
  have he2 : e = i2 := Option.some.inj e2
  subst he2
  obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
  | Ok val1 =>
    obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
    cases rLv with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
    | Ok u =>
      cases u
      obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
      have hbt : b = true := by
        simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.new] at hb
        cases Result.ok_injective hb
        rfl
      subst hbt
      simp only [↓reduceIte] at h6
      obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
      cases h7
      exact ⟨hop3, hlv⟩

/-- A weak-head answer (`parse/query.rs:83-102`) opens the operand's first `n` binders, answers with `Checker::reduce` on
the opened body and the level check, and closes the result over the opened locals as λs when there are any. -/
theorem answer_whnf {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (h : parse.query.answer ck (.Whnf e) n = Result.ok (.Ok (.Term w), ck')) :
    ∃ ck1 ls bs r w0 ck2,
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck')) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  cases r2 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok p =>
    obtain ⟨ls, bs⟩ := p
    have hrun := open_ok hop
    have hslv : sl.val = e :: List.nil := by
      rw [← Result.ok_injective hsl]
      rfl
    rw [hslv] at hrun
    obtain ⟨rs, hrs, hlen⟩ := openRun_bodies hrun
    simp only [alloc.vec.Vec.new] at hrs
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    have e2 := vec_index_usize_val hi2
    match rs, hlen with
    | [r], _ =>
      rw [hrs] at e2
      obtain rfl : r = i2 := by simpa using e2
      obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
      cases r3 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
      | Ok w0 =>
        obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
        cases rLv with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
        | Ok u =>
          cases u
          obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
          have hbv : b = ls.val.isEmpty := by
            simp only [alloc.vec.Vec.is_empty] at hb
            exact (Result.ok_injective hb).symm
          subst hbv
          cases hls : ls.val.isEmpty with
          | true =>
            rw [hls] at h6
            simp only [↓reduceIte] at h6
            obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
            cases h7
            exact ⟨c2, ls, bs, r, _, c3, hrun, hrs, hop3, hlv, fun _ => ⟨rfl, rfl⟩,
              fun hne => absurd (List.isEmpty_iff.mp hls) hne⟩
          | false =>
            rw [hls] at h6
            simp only [Bool.false_eq_true, ↓reduceIte] at h6
            obtain ⟨⟨val2, c4⟩, hbind, h7⟩ := bind_eq_ok h6
            obtain ⟨h8, rfl⟩ := Prod.mk.inj (Result.ok_injective h7)
            cases h8
            exact ⟨c2, ls, bs, r, w0, c3, hrun, hrs, hop3, hlv, fun hnil => by simp [hnil] at hls, fun _ => hbind⟩

/-- `Input::whnf_under` with no binders to open (`parse/query.rs:29-34`) answers with `Checker::reduce` on the operand
itself in the last pass of its query, whose terms it keeps. -/
theorem whnf_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck', QueryStart inp (.Whnf e) ready store ∧
      QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (whnf_under_query h)
  obtain ⟨hop, hlv⟩ := answer_whnf_zero hn hans
  exact ⟨ready, store, t, s, ck, ck', start, passes, hqc, hop, hlv, hw, hout⟩

#print axioms whnf_under_zero_frame

/-- A checker over a fresh engine starts at binder depth `0`. -/
theorem with_safety_d {t : term.Terms} {ev : env.Environment} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety t ev synthetic.Context.LIVE s params unsafe_ = Result.ok ck) : ck.en.d = 0#u32 := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, -, h0⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  exact (engine_new_fields hnew).2.2.2.2.2.2.2.1

/-- The checker of a query pass starts at binder depth `0`. -/
theorem QueryChecker.d {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms} {s : nbe.Store}
    {ck : check.Checker} (hq : QueryChecker ev params t s ck) : ck.en.d = 0#u32 := by
  obtain ⟨v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new at hck
  exact (with_safety_d hck :)

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of the final whnf pass over the checker's input world. -/
theorem whnf_zero_pass_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {s : nbe.Store} {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (hn : n.val = 0) (pass : QueryPass ev params (.Whnf e) n t s ck (.Ok (.Term w)) ck' none) :
    check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ev synthetic.Context.LIVE rows →
        nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev →
        e.val < termLen t.scope →
        ck'.en.env = ev ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (e₀ T : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ →
            ExprProjTeleOK L.E L.B L.nodes e e₀ → (L.E[.nil] ⊢ e₀ : T) →
            ∃ w' : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w' ∧
              ExprProjTeleOK L.E L.B L.nodes w w' ∧ (L.E[.nil] ⊢ w' : T) ∧ (L.E[.nil] ⊢ e₀ ≡ w' : T) ∧
              ∀ w₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w₂ →
                L.E[.nil] ⊢ w' ≡ w₂ : T) := by
  obtain ⟨hq, answer, _⟩ := pass
  obtain ⟨hred, hlv⟩ := answer_whnf_zero hn answer
  refine ⟨hred, ?_⟩
  intro G hok hlw hinst hE hK hNat hst hev
  obtain ⟨G', Δ, hinv, ho, -, -, ht, henv, hctx, hkn, -, hpar, -, -, -⟩ :=
    query_checker_ok (rows := rows) hq hok hlw hinst hE hK hNat hst
  have he : e.val < termLen ck.en.t.scope := by rw [ht]; exact hev
  obtain ⟨G'', hqp, -, -, -, hmot⟩ := reduce_sound hF hinv ho he hred
  have hd : ck.en.d.val = 0 := by rw [hq.d]; rfl
  refine ⟨hqp.env.trans henv, hqp.context.trans hctx, hqp.known.trans hkn, ht ▸ hqp.xN, ht ▸ hqp.xL,
    hqp.outer.store, hqp.outer.levels, hqp.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus e₀ T hden hpt hty
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w := by
    rw [← hqp.inv.frame.params]; exact check_levels_sound hqp.outer.store hqp.outer.levels hlv
  have hm := hmot g
  rw [hd] at hm
  let Δ' : Ctx := { Δ with locals := G''.locals Δ.context }
  have hFree0 : FreeMapAgrees (VarMap.empty : VarMap L.ζ L.ps.length 0).loc (fun _ => none) Subst.id :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hPart0 : LocalsPartialOK (engineWorld ck'.en) L .nil (VarMap.empty : VarMap L.ζ L.ps.length 0) Δ'.locals :=
    fun _ _ _ _ h => by cases h
  have hβ0 : RigidDomBelow (VarMap.empty : VarMap L.ζ L.ps.length 0).rigid 0 := fun _ h => absurd rfl h
  have hfr : QuoteFrame (engineWorld ck'.en) L Δ' 0
      (.nil : Metalean.Ctx L.ζ L.ps.length 0 0) VarMap.empty .nil (fun _ => none) Subst.id :=
    ⟨.nil, .nil, fun v => v.elim0, hFree0, hPart0, hβ0, ⟨Nat.le_refl 0, fun _ _ hj => absurd hj (by omega)⟩⟩
  obtain ⟨r', hdr, hptr, hEq, huniq⟩ := hm (engineWorld ck'.en) G''.locals Δ' L (WorldExtends.refl _)
    (fun _ _ _ h => h) ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ hL (hps.trans hpar.symm) hus hlvIn
    .nil VarMap.empty .nil (fun _ => none) Subst.id hfr (fun v => v.elim0)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) e₀ hden hpt ⟨T, by rw [Expr.subst_id]; exact hty⟩
  have hty' : L.E[.nil] ⊢ e₀.subst Subst.id : T := by rw [Expr.subst_id]; exact hty
  have hEqT := hEq T hty'
  rw [Expr.subst_id, Expr.subst_id] at hEqT
  refine ⟨r', hdr, hptr, Defeq.right hEqT, hEqT, fun w₂ hw₂ => ?_⟩
  have hu := huniq w₂ hw₂ T hty'
  rwa [Expr.subst_id, Expr.subst_id] at hu

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::whnf_under` with no binders to open (`parse/query.rs:29-34`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, the returned
term reads back as every typed reading of the operand, at the operand's type, in every logical world agreeing
with the checker's final world on the operand's names and the materialized local frame. The checker keeps the
pass's environment, context and known constants and extends its terms, which the returned input keeps with their
invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem whnf_under_zero_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : n.val = 0) (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck' : check.Checker),
      QueryStart inp (.Whnf e) ready store ∧ QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧ ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < termLen t.scope →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (e₀ T : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ →
            ExprProjTeleOK L.E L.B L.nodes e e₀ → (L.E[.nil] ⊢ e₀ : T) →
            ∃ w' : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w' ∧
              ExprProjTeleOK L.E L.B L.nodes w w' ∧ (L.E[.nil] ⊢ w' : T) ∧ (L.E[.nil] ⊢ e₀ ≡ w' : T) ∧
              ∀ w₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w₂ →
                L.E[.nil] ⊢ w' ≡ w₂ : T) := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, pass, hout⟩ :=
    query_last_pass (whnf_under_query h)
  obtain ⟨checkCall, sound⟩ := whnf_zero_pass_sound hF hn pass (g := g) (rows := rows) (kn := kn)
  refine ⟨ready, store, s, t, ck, ck', start, passes, pass.1, checkCall, pass.2.2, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst he
  obtain ⟨env, ctx, known, nodes, levels, storeOK, levelWF, inst, semantics⟩ :=
    sound G hok hlw hinst hE hK hNat hst he
  have outTerms := congrArg parse.Input.t hout
  exact ⟨env, ctx, known, nodes, levels, outTerms, outTerms.symm ▸ storeOK, outTerms.symm ▸ levelWF,
    outTerms.symm ▸ inst, semantics⟩

#print axioms whnf_under_zero_sound

/-- `Input::infer_under` returns the term answer of its query (`parse/query.rs:38-43`). -/
theorem infer_under_query {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    parse.query.Input.query inp params (.Infer e) n = Result.ok (.Ok (.Term w), inp') := by
  unfold parse.query.Input.infer_under at h
  obtain ⟨⟨r, self1⟩, hq, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok ans =>
    cases ans with
    | DefEq _ => simp at h
    | Term v =>
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases h1
      exact hq

/-- A type-inference answer with no binders to open (`parse/query.rs:83-102`) is `Checker::infer` on the operand itself,
followed by the level check. -/
theorem answer_infer_zero {ck ck' : check.Checker} {e w : U32} {n : Usize} (hn : n.val = 0)
    (h : parse.query.answer ck (.Infer e) n = Result.ok (.Ok (.Term w), ck')) :
    check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
  rw [hr2, hck2] at h2
  have hslv : sl.val = [e] := by
    rw [← Result.ok_injective hsl]
    rfl
  obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
  have e2 := vec_index_usize_val hi2
  rw [hbv, hslv] at e2
  have he2 : e = i2 := Option.some.inj e2
  subst he2
  obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
  | Ok val1 =>
    obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
    cases rLv with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
    | Ok u =>
      cases u
      obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
      have hbt : b = true := by
        simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.new] at hb
        cases Result.ok_injective hb
        rfl
      subst hbt
      simp only [↓reduceIte] at h6
      obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
      cases h7
      exact ⟨hop3, hlv⟩

/-- A type-inference answer (`parse/query.rs:83-102`) opens the operand's first `n` binders, answers with `Checker::infer` on
the opened body and the level check, and closes the result over the opened locals as Πs when there are any. -/
theorem answer_infer {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (h : parse.query.answer ck (.Infer e) n = Result.ok (.Ok (.Term w), ck')) :
    ∃ ck1 ls bs r w0 ck2,
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck')) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  cases r2 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok p =>
    obtain ⟨ls, bs⟩ := p
    have hrun := open_ok hop
    have hslv : sl.val = e :: List.nil := by
      rw [← Result.ok_injective hsl]
      rfl
    rw [hslv] at hrun
    obtain ⟨rs, hrs, hlen⟩ := openRun_bodies hrun
    simp only [alloc.vec.Vec.new] at hrs
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    have e2 := vec_index_usize_val hi2
    match rs, hlen with
    | [r], _ =>
      rw [hrs] at e2
      obtain rfl : r = i2 := by simpa using e2
      obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
      cases r3 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
      | Ok w0 =>
        obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
        cases rLv with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
        | Ok u =>
          cases u
          obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
          have hbv : b = ls.val.isEmpty := by
            simp only [alloc.vec.Vec.is_empty] at hb
            exact (Result.ok_injective hb).symm
          subst hbv
          cases hls : ls.val.isEmpty with
          | true =>
            rw [hls] at h6
            simp only [↓reduceIte] at h6
            obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
            cases h7
            exact ⟨c2, ls, bs, r, _, c3, hrun, hrs, hop3, hlv, fun _ => ⟨rfl, rfl⟩,
              fun hne => absurd (List.isEmpty_iff.mp hls) hne⟩
          | false =>
            rw [hls] at h6
            simp only [Bool.false_eq_true, ↓reduceIte] at h6
            obtain ⟨⟨val2, c4⟩, hbind, h7⟩ := bind_eq_ok h6
            obtain ⟨h8, rfl⟩ := Prod.mk.inj (Result.ok_injective h7)
            cases h8
            exact ⟨c2, ls, bs, r, w0, c3, hrun, hrs, hop3, hlv, fun hnil => by simp [hnil] at hls, fun _ => hbind⟩

/-- `Input::infer_under` with no binders to open (`parse/query.rs:38-43`) answers with `Checker::infer` on the operand
itself in the last pass of its query, whose terms it keeps. -/
theorem infer_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck', QueryStart inp (.Infer e) ready store ∧
      QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (infer_under_query h)
  obtain ⟨hop, hlv⟩ := answer_infer_zero hn hans
  exact ⟨ready, store, t, s, ck, ck', start, passes, hqc, hop, hlv, hw, hout⟩

#print axioms infer_under_zero_frame

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of the final infer pass over the checker's input world. -/
theorem infer_zero_pass_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {s : nbe.Store} {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (hn : n.val = 0) (pass : QueryPass ev params (.Infer e) n t s ck (.Ok (.Term w)) ck' none) :
    check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ev synthetic.Context.LIVE rows →
        nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev →
        e.val < termLen t.scope →
        ck'.en.env = ev ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∃ (e₀ T : Expr L.ζ L.ps.length 0) (u : Level L.ps.length),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ ∧
            ExprProjTeleOK L.E L.B L.nodes e e₀ ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T ∧
            ExprProjTeleOK L.E L.B L.nodes w T ∧
            (L.E[.nil] ⊢ e₀ : T) ∧ (L.E[.nil] ⊢ T : .sort u) ∧
            (∀ e₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
              L.E[.nil] ⊢ e₀ ≡ e₂ : T) ∧
            ∀ T₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T₂ →
              L.E[.nil] ⊢ T ≡ T₂ : .sort u) := by
  obtain ⟨hq, answer, _⟩ := pass
  obtain ⟨hinf, hlv⟩ := answer_infer_zero hn answer
  refine ⟨hinf, ?_⟩
  intro G hok hlw hinst hE hK hNat hst _
  obtain ⟨G', Δ, hinv, ho, -, -, ht, henv, hctx, hkn, hloc, hpar, hus0, -, -⟩ :=
    query_checker_ok (rows := rows) hq hok hlw hinst hE hK hNat hst
  obtain ⟨G'', hqp, hlocs, -, -, hmot⟩ := infer_sound hF hinv ho hus0 hinf
  have hd : ck.en.d.val = 0 := by rw [hq.d]; rfl
  refine ⟨hqp.env.trans henv, hqp.context.trans hctx, hqp.known.trans hkn, ht ▸ hqp.xN, ht ▸ hqp.xL,
    hqp.outer.store, hqp.outer.levels, hqp.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w := by
    rw [← hqp.inv.frame.params]; exact check_levels_sound hqp.outer.store hqp.outer.levels hlv
  have hm := hmot g
  rw [hd] at hm
  let Δ' : Ctx := { Δ with locals := G''.locals Δ.context }
  have hFree0 : FreeMapAgrees (VarMap.empty : VarMap L.ζ L.ps.length 0).loc (fun _ => none) Subst.id :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hPart0 : LocalsPartialOK (engineWorld ck'.en) L .nil (VarMap.empty : VarMap L.ζ L.ps.length 0) Δ'.locals :=
    fun _ _ _ _ h => by cases h
  have hβ0 : RigidDomBelow (VarMap.empty : VarMap L.ζ L.ps.length 0).rigid 0 := fun _ h => absurd rfl h
  have hfr : QuoteFrame (engineWorld ck'.en) L Δ' 0
      (.nil : Metalean.Ctx L.ζ L.ps.length 0 0) VarMap.empty .nil (fun _ => none) Subst.id :=
    ⟨.nil, .nil, fun v => v.elim0, hFree0, hPart0, hβ0, ⟨Nat.le_refl 0, fun _ _ hj => absurd hj (by omega)⟩⟩
  have hLoc0 : LocalsOK (engineWorld ck'.en) L .nil (VarMap.empty : VarMap L.ζ L.ps.length 0) Δ'.locals := by
    refine ⟨fun lid l hl => ?_, hPart0⟩
    obtain ⟨_, hget, -⟩ := hqp.inv.extra.openLocals lid l hl
    rw [hlocs, hloc] at hget
    simp at hget
  obtain ⟨e', T', hde, hpte, hty, hun, r', hdr, hptr, hEq, huniq⟩ := hm (engineWorld ck'.en) G''.locals Δ' L
    (WorldExtends.refl _) (fun _ _ _ h => h) ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ hL (hps.trans hpar.symm) hus
    hlvIn .nil VarMap.empty .nil (fun _ => none) Subst.id hfr hLoc0 (fun v => v.elim0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  rw [Expr.subst_id] at hty
  obtain ⟨u, hTu⟩ := Defeq.regular hty
  have hTr := hEq _ hTu
  rw [Expr.subst_id] at hTr
  refine ⟨e', r', u, hde, hpte, hdr, hptr, Defeq.defeqDF hTr hty, Defeq.right hTr, fun e₂ he₂ => ?_,
    fun T₂ hT₂ => ?_⟩
  · have h1 := hun e₂ he₂
    rw [Expr.subst_id, Expr.subst_id] at h1
    exact Defeq.defeqDF hTr h1
  · have h1 := huniq T₂ hT₂ _ hTu
    rwa [Expr.subst_id, Expr.subst_id] at h1

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::infer_under` with no binders to open (`parse/query.rs:38-43`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, the operand
is well typed and the returned term reads back as its type, in every logical world agreeing with the checker's
final world on the operand's names and the materialized local frame: the operand has a reading typed at a reading
of the returned term, which is a type, and all readings of either agree. The checker keeps the pass's environment,
context and known constants and extends its terms, which the returned input keeps with their invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem infer_under_zero_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : n.val = 0) (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck' : check.Checker),
      QueryStart inp (.Infer e) ready store ∧ QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧ ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < termLen t.scope →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∃ (e₀ T : Expr L.ζ L.ps.length 0) (u : Level L.ps.length),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ ∧
            ExprProjTeleOK L.E L.B L.nodes e e₀ ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T ∧
            ExprProjTeleOK L.E L.B L.nodes w T ∧
            (L.E[.nil] ⊢ e₀ : T) ∧ (L.E[.nil] ⊢ T : .sort u) ∧
            (∀ e₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
              L.E[.nil] ⊢ e₀ ≡ e₂ : T) ∧
            ∀ T₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T₂ →
              L.E[.nil] ⊢ T ≡ T₂ : .sort u) := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, pass, hout⟩ :=
    query_last_pass (infer_under_query h)
  obtain ⟨checkCall, sound⟩ := infer_zero_pass_sound hF hn pass (g := g) (rows := rows) (kn := kn)
  refine ⟨ready, store, s, t, ck, ck', start, passes, pass.1, checkCall, pass.2.2, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst he
  obtain ⟨env, ctx, known, nodes, levels, storeOK, levelWF, inst, semantics⟩ :=
    sound G hok hlw hinst hE hK hNat hst he
  have outTerms := congrArg parse.Input.t hout
  exact ⟨env, ctx, known, nodes, levels, outTerms, outTerms.symm ▸ storeOK, outTerms.symm ▸ levelWF,
    outTerms.symm ▸ inst, semantics⟩

#print axioms infer_under_zero_sound

/-- `Input::whnf_under` (`parse/query.rs:29-34`): in the last pass of its query, the pass's checker opens the
operand's first `n` binders, `Checker::reduce` answers on the opened body, and the result is closed over the opened
locals as λs when there are any. -/
theorem whnf_under_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck1 ls bs r w0 ck2 ck', QueryStart inp (.Whnf e) ready store ∧
      QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck')) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (whnf_under_query h)
  obtain ⟨ck1, ls, bs, r, w0, ck2, hrun, hbs, hop, hlv, hnil, hbind⟩ := answer_whnf hans
  exact ⟨ready, store, t, s, ck, ck1, ls, bs, r, w0, ck2, ck', start, passes, hqc, hrun, hbs, hop, hlv, hnil, hbind,
    hw, hout⟩

#print axioms whnf_under_frame

/-- `Input::infer_under` (`parse/query.rs:38-43`): in the last pass of its query, the pass's checker opens the
operand's first `n` binders, `Checker::infer` answers on the opened body, and the result is closed over the opened
locals as Πs when there are any. -/
theorem infer_under_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck1 ls bs r w0 ck2 ck', QueryStart inp (.Infer e) ready store ∧
      QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck')) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (infer_under_query h)
  obtain ⟨ck1, ls, bs, r, w0, ck2, hrun, hbs, hop, hlv, hnil, hbind⟩ := answer_infer hans
  exact ⟨ready, store, t, s, ck, ck1, ls, bs, r, w0, ck2, ck', start, passes, hqc, hrun, hbs, hop, hlv, hnil, hbind,
    hw, hout⟩

#print axioms infer_under_frame

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of the final whnf pass over the checker's input world. -/
theorem whnf_pass_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {s : nbe.Store} {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (pass : QueryPass ev params (.Whnf e) n t s ck (.Ok (.Term w)) ck' none) :
    ∃ (ck1 ck2 : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck') ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ev synthetic.Context.LIVE rows →
        nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev →
        e.val < termLen t.scope →
        ck'.en.env = ev ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
          ∀ (e₁ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
            ExprProjTeleOK L.E L.B L.nodes body₁ e₁ → (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
            ∃ (lamDoms : List U32) (resBody : U32) (w' : Expr L.ζ L.ps.length n.val),
              peelWrittenLams L.nodes n.val w = some (lamDoms, resBody) ∧
              (∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ lamDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody w' T ∧
              ExprProjTeleOK L.E L.B L.nodes resBody w' ∧
              (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ w'.subst Ξ.letSubst : T)) := by
  obtain ⟨hq, answer, _⟩ := pass
  obtain ⟨ck1, ls, bs, r, w0, ck2, hrun, hbs, hred, hlv, -, hbind⟩ := answer_whnf answer
  have hrun0 := hrun
  have hnil : (alloc.vec.Vec.new U32).val = [] := rfl
  cases hrun with
  | @cons _ _ _ _ _ _ q' c1 ls1 body r1 t1 bs1 _ _ _ hsA hsubA hpushA hq' hrestA =>
  cases hrestA
  have hbs1 : bs.val = [r1] := by rw [Leap.Refinement.Models.vec_push_val hpushA, hnil]; rfl
  rw [hbs1] at hbs
  obtain rfl : r = r1 := (by simpa using hbs : r1 = r).symm
  obtain ⟨ys0, hys0, hlen0⟩ := openSteps_locals hsA
  have hlsn : ls.val.length = n.val := by rw [hys0, hnil, List.nil_append]; exact hlen0 rfl
  have hlsne : ls.val ≠ [] := fun h0 => by rw [h0] at hlsn; simp at hlsn; omega
  have hbind' := hbind hlsne
  refine ⟨_, ck2, ls, bs, r, w0, hrun0, hbs1, hred, hbind', ?_⟩
  intro G hok hlw hinst hE hK hNat hst hev
  obtain ⟨G', Δ, hinv, ho, -, -, ht, henv, hctx, hkn, hloc, hpar, -, -, -⟩ :=
    query_checker_ok (rows := rows) hq hok hlw hinst hE hK hNat hst
  obtain ⟨te, hte⟩ := ho.decodes (by rw [ht]; exact hev)
  -- the opened binders
  obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hloc1, hxs, hob⟩ :=
    openSteps_first hF hsA hinv ho hte .nil (fun h => absurd rfl h) rfl
  rw [hloc, List.nil_append] at hloc1
  rw [hnil, List.nil_append] at hls1
  obtain ⟨hp1, -, hl1, tbA, fs1, hbA, hfs1⟩ := openSteps_post hF hsA hinv ho hte .nil (fun h => absurd rfl h)
  have hfsE : fs1 = ids.map .free := freeArgs_eq hxs (by rw [hls1] at hfs1; exact hfs1)
  have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨hqA, hrawA⟩ := subst_many_post hF (values := alloc.vec.Vec.deref ls) hp1.inv hp1.outer
    (by rw [hdv]; exact hl1) hbA (by rw [hdv]; exact hfs1) hsubA
  rw [hfsE] at hrawA
  rw [hloc] at hob
  have hids : ∀ j (hj : j < ids.length), ids[j].val = 0 + j := hob.ids_val
  have hnodup : ids.Nodup := ids_nodup_of_val hids
  have hidsn : ids.length = n.val := by rw [← hxs.length_eq, ← hls1, hlsn]
  have hzsn : zs.length = n.val := by rw [(hob.length).2, ← (hob.length).1, hidsn]
  -- the reduct
  have hrl : r.val < termLen t1.scope := rawTermDenotes_lt hqA.outer.store.terms.store hrawA
  obtain ⟨G'', hqp2, hlocs2, -, hwl, hmot⟩ := reduce_sound hF hqA.inv hqA.outer hrl hred
  obtain ⟨rw0, hrw0⟩ := hqp2.outer.decodes hwl
  -- the reclosing bind
  have hloc2 : ck2.en.locals.val = zs := by rw [hlocs2]; exact hloc1
  obtain ⟨ys, hys, hfst, hrawz⟩ := opened_varOK (a := ck2.en.t.scope) (locals := ck2.en.locals) (pre := [])
    (hxs.imp fun _ _ h => (hqA.xN.trans hqp2.xN).cells _ _ h)
    (hob.mono (hqA.xN.trans hqp2.xN)) (by rw [hloc2]; rfl) rfl
  obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  have hsmall : (alloc.vec.Vec.deref ls).val.length < 2 ^ 32 := by
    rw [hdv, hls1]
    exact opened_vars_small hxs hnodup (by rw [← hk]; exact hpeelA)
  obtain ⟨hqp3, hraw'⟩ := checker_bind_post hqp2.inv hqp2.outer
    (by rw [hloc2]; intro h0; rw [h0] at hzsn; simp at hzsn; omega)
    (by rw [hdv, hls1]; exact hys) hsmall hrw0 hbind'
  have hd : c1.en.d.val = 0 := by rw [hp1.d, hq.d]; rfl
  refine ⟨hqp3.env.trans (hqp2.env.trans (hqA.env.trans (hp1.env.trans henv))),
    hqp3.context.trans (hqp2.context.trans (hqA.context.trans (hp1.context.trans hctx))),
    hqp3.known.trans (hqp2.known.trans (hqA.known.trans (hp1.known.trans hkn))),
    ht ▸ (hp1.xN.trans (hqA.xN.trans (hqp2.xN.trans hqp3.xN))),
    ht ▸ (hp1.xL.trans (hqA.xL.trans (hqp2.xL.trans hqp3.xL))),
    hqp3.outer.store, hqp3.outer.levels, hqp3.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus bs₁ body₁ hpeel1 m Ξ hP hWF e₁ T hden hpt hty
  have hnd := nodes_eq_of_agrees hL
  have hnd' : ∀ u : U32, termCell ck'.en.t.scope u.val = L.nodes u.val := hnd
  have hx1 := hqA.xN.trans (hqp2.xN.trans hqp3.xN)
  have hx2 := hqp2.xN.trans hqp3.xN
  -- the peeled binders are the opened ones
  have hpA := peelWrittenBinders_mono hx1 n.val e hpeelA
  rw [peelWrittenBinders_congr hnd' n.val e, hpeel1] at hpA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpA).symm
  have hlen : ids.length = n.val := hidsn
  -- the opened reading
  have hrA := rawTermDenotes_congr hnd' (hrawA.mono hx2.cells)
  have hbAL := rawTermDenotes_congr hnd' (hbA.mono hx1.cells)
  have hmbA := exprDenotes_maxBound hden hbAL
  have hclA : (tbA.substBlock (ids.map .free) 0).maxBound = 0 :=
    Nat.le_zero.mp (maxBound_substBlock_free ids tbA 0 (by omega))
  have heClA : RawTermDenotes L.nodes body (closeStack (tbA.substBlock (ids.map .free) 0) ids.reverse 0) := by
    rw [closeStack_substBlock_free hnodup tbA 0 (exprDenotes_none_noFree hden hbAL) (by omega)]; exact hbAL
  obtain ⟨hden', hpt'⟩ := exprDenotes_open hlen hnodup hden hpt hrA hclA heClA
  -- the telescope of the opened locals
  have hpre : zs <+: ck'.en.locals.val := by
    obtain ⟨added, hadd⟩ := hqp3.locals
    exact ⟨added, by rw [hadd, hloc2]⟩
  obtain ⟨ρ, hΓ, hEnvT, hrig, hfresh, hfree, hlocOK⟩ := openedTele_sound (T := G''.locals) (Δ := Δ)
    hL.knownMatch hL hnd (zsF := ck'.en.locals.val)
    (fun lid l hl => by
      obtain ⟨tyE, hget, hev⟩ := hqp3.inv.extra.openLocals lid l hl
      exact ⟨tyE, hget, Evidence.replays hev rfl⟩)
    (fun c hc => .inl (.inr hc)) (fun z hz c hc => .inr ⟨z, hz, hc⟩) hP hWF hlen
    ((hob.mono hx1).congr hnd') hpre
  obtain ⟨hagree, -⟩ := freeMapAgrees_of_opened hlen hnodup (fun j hj => by rw [hids j hj]; omega) hfresh hfree
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context } 0 Ξ.toCtx ρ Ξ _
      Ξ.letSubst :=
    ⟨hΓ, CtxEquiv.refl hΓ, fun _ => .inl rfl, hagree, hlocOK, fun lvl hne => absurd (hrig lvl) hne,
      ⟨Nat.zero_le _, fun j x hj _ => absurd hj (by omega)⟩⟩
  -- the reduct reads back
  have hauth : NativeAuthorizedPersists ck2.en ck'.en := fun nn hnn => by
    rw [hqp3.env, hqp3.context]
    exact (hF ck2.en.t ck'.en.t ck2.en.env ck2.en.context rows nn hqp2.outer.store hqp2.outer.levels
      hqp2.outer.env hqp3.xN hqp3.xL).2 hnn
  have hWX : WorldExtends (engineWorld ck2.en) (engineWorld ck'.en) :=
    engineWorld_extends hqp3.xN hqp3.xL hqp3.env hqp3.known hauth
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w0 := by
    have h1 := check_levels_sound hqp2.outer.store hqp2.outer.levels hlv
    rw [hqp2.inv.frame.params] at h1
    exact h1.mono_world hWX
  have hm := hmot g
  change ReduceMotive g ck2.en G'' Δ c1.en.d.val r w0 at hm
  rw [hd] at hm
  obtain ⟨r', hdr, hptr, hEq, -⟩ := hm (engineWorld ck'.en) G''.locals { Δ with locals := G''.locals Δ.context } L hWX (fun _ _ _ h => h)
    ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ (hL.of_sub fun c hc => .inl hc) (hps.trans hpar.symm) hus hlvIn
    Ξ.toCtx ρ Ξ _ Ξ.letSubst hfr hEnvT
    (fun i _ => avoids_of_closed (nodes := termCell ck'.en.t.scope) (fun _ => rfl) (hrawA.mono hx2.cells) hclA i)
    e₁ hden' hpt' ⟨T, hty⟩
  have hEqT := hEq T hty
  -- reclosing
  have hrw0L := rawTermDenotes_congr hnd' (hrw0.mono hqp3.xN.cells)
  obtain ⟨ds, resBody, hR, hdslen, hds, hbody⟩ :=
    bindRaw_reclosed true ys List.nil (rawTermDenotes_congr hnd' hraw')
  rw [hfst, List.append_nil] at hbody
  obtain ⟨hdenB, hptB⟩ := exprDenotes_reclose hlen hnodup hdr hptr hrw0L hbody
  have hysn : ys.length = n.val := by rw [← hlen, ← hfst, List.length_map]
  have hdsn : ds.length = n.val := by rw [hdslen, hysn]
  have hobL := (hob.mono hx1).congr hnd'
  have hD : DomainsRead L ds Ξ := domainsRead_of_opened hP hobL (by rw [hdsn, ← (hob.length).1, hlen])
    (fun i hdi hzi => by
      have hyi : i < ys.length := by omega
      refine ⟨ys[i].2, rawTermDenotes_congr hnd' ((hrawz i hyi hzi).mono hqp3.xN.cells), ?_⟩
      have h1 := hds i hdi (by omega)
      rwa [List.append_nil, List.map_take, hfst] at h1)
  refine ⟨ds, resBody, r', by rw [← hdsn]; exact hR.peelLams,
    (returnedDomainsMatch_of_domainsRead hD hWF).2, ⟨hdenB, Defeq.right hEqT, fun r₂ h₂ =>
      exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hdenB h₂ (Defeq.right hEqT)⟩,
    hptB, hEqT⟩

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::whnf_under` with binders to open (`parse/query.rs:29-34`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, in every
logical world agreeing with the final checker's world on the opened body, the opened locals' types and the
materialized local frame: for every well-formed telescope read from the operand's peeled binders and every typed
reading of the peeled body, the returned term has `n` λs whose domains match the source binders as `QueryPost`
asks, and a body read in the telescope as a term definitionally equal to the body's reading. The checker keeps the
pass's environment, context and known constants and extends its terms, which the returned input keeps with their
invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem whnf_under_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck1 ck2 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      QueryStart inp (.Whnf e) ready store ∧ QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck') ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < termLen t.scope →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
          ∀ (e₁ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
            ExprProjTeleOK L.E L.B L.nodes body₁ e₁ → (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
            ∃ (lamDoms : List U32) (resBody : U32) (w' : Expr L.ζ L.ps.length n.val),
              peelWrittenLams L.nodes n.val w = some (lamDoms, resBody) ∧
              (∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ lamDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody w' T ∧
              ExprProjTeleOK L.E L.B L.nodes resBody w' ∧
              (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ w'.subst Ξ.letSubst : T)) := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, pass, hout⟩ :=
    query_last_pass (whnf_under_query h)
  obtain ⟨ck1, ck2, ls, bs, r, w0, openRun, bodies, checkCall, reclose, sound⟩ := whnf_pass_sound hF hn pass (g := g) (rows := rows) (kn := kn)
  refine ⟨ready, store, s, t, ck, ck1, ck2, ck', ls, bs, r, w0, start, passes, pass.1, openRun, bodies, checkCall, reclose, pass.2.2, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst he
  obtain ⟨env, ctx, known, nodes, levels, storeOK, levelWF, inst, semantics⟩ :=
    sound G hok hlw hinst hE hK hNat hst he
  have outTerms := congrArg parse.Input.t hout
  exact ⟨env, ctx, known, nodes, levels, outTerms, outTerms.symm ▸ storeOK, outTerms.symm ▸ levelWF,
    outTerms.symm ▸ inst, semantics⟩

#print axioms whnf_under_sound

open Metalean Layered.Nbe Layered.Nbe.Physical in
private theorem inferSuccessAvoids {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (inv : Inv (engineWorld ck.en) G Δ ck.en)
    (run : check.Checker.infer ck e true = Result.ok (.Ok w, ck')) :
    ∀ i, Avoids (engineWorld ck.en) e i := by
  unfold check.Checker.infer at run
  obtain ⟨⟨r, _⟩, first, run⟩ := bind_eq_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
    unfold nbe.Engine.infer_term at first
    obtain ⟨⟨r, en1⟩, inf, verdict⟩ := bind_eq_ok first
    cases r with
    | Err _ =>
      unfold nbe.diagnostic.verdict at verdict
      unwind verdict
      all_goals cases (Prod.mk.inj (Result.ok_injective verdict)).1
    | Ok val =>
      have root : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty :=
        envRep_root_id inv.cache.substRoots
      have rootAllowed : (G.handles.env nbe.ROOT).Allows Δ := by
        rw [inv.cache.substRootsOrigin.1]
        trivial
      obtain ⟨G1, post, τ, _, _, _, proof⟩ :=
        engine_infer_sound (engineWorld ck.en) inv root CEnv.Below.root rootAllowed inf
      have allowed := evalOrigin_allows_of_env (W := engineWorld ck.en) (e := e) rootAllowed
      let Δ1 : Ctx := { Δ with locals := G1.locals Δ.context }
      have frame : ScopeFrame G1.locals Δ Δ1 :=
        ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
      have derived : Derives (engineWorld ck.en) Δ1 (.infer .full CEnv.empty e τ) :=
        ScopedEvidence.replay post.inv.frame.scopeEntry proof allowed Δ1 frame
      exact fun i => avoids_of_infer_full derived i (by simp [CEnv.empty, CEnv.cell, CEnv.cells])

private theorem maxBound_le_of_substBlock_free (ids : List U32) :
    ∀ (t : RawTerm) (d : Nat), (t.substBlock (ids.map .free) d).maxBound ≤ d →
      t.maxBound ≤ d + ids.length
  | .bound i, d, h => by
    by_cases small : i < d
    · simp only [RawTerm.maxBound]; omega
    · by_cases inside : i - d < ids.length
      · simp only [RawTerm.maxBound]; omega
      · simp only [RawTerm.substBlock, small, ↓reduceIte, List.length_map, inside, ↓reduceDIte, RawTerm.maxBound] at h
        simp only [RawTerm.maxBound]; omega
  | .free _, _, _ | .sort _, _, _ | .const .., _, _ | .natLit _, _, _ | .strLit _, _, _ => by
    exact Nat.zero_le _
  | .app f a, d, h => by
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le] at h ⊢
    exact ⟨maxBound_le_of_substBlock_free ids f d h.1, maxBound_le_of_substBlock_free ids a d h.2⟩
  | .lam t b, d, h | .pi t b, d, h => by
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le] at h ⊢
    refine ⟨maxBound_le_of_substBlock_free ids t d h.1, ?_⟩
    have body := maxBound_le_of_substBlock_free ids b (d + 1) (by omega)
    omega
  | .letE t v b, d, h => by
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le] at h ⊢
    refine ⟨maxBound_le_of_substBlock_free ids t d h.1, maxBound_le_of_substBlock_free ids v d h.2.1, ?_⟩
    have body := maxBound_le_of_substBlock_free ids b (d + 1) (by omega)
    omega
  | .proj _ _ b, d, h => maxBound_le_of_substBlock_free ids b d h

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of the final infer pass over the checker's input world. -/
theorem infer_pass_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {s : nbe.Store} {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (pass : QueryPass ev params (.Infer e) n t s ck (.Ok (.Term w)) ck' none) :
    ∃ (ck1 ck2 : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck') ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ev synthetic.Context.LIVE rows →
        nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev →
        e.val < termLen t.scope →
        ck'.en.env = ev ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
            (∀ raw, RawTermDenotes L.nodes body₁ raw → ∀ i, ¬ FreeIn i raw) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
            ∃ (piDoms : List U32) (resBody : U32) (e₀ T : Expr L.ζ L.ps.length n.val) (uT : Level L.ps.length),
              peelWrittenPis L.nodes n.val w = some (piDoms, resBody) ∧
              (∀ A' : CapturedArenas, A'.nodes = L.nodes → A'.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A' L.ps L.hnodup Ξ piDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody T (.sort uT) ∧
              ExprProjTeleOK L.E L.B L.nodes resBody T ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₀
                (T.subst Ξ.letSubst) ∧
              ExprProjTeleOK L.E L.B L.nodes body₁ e₀ ∧
              (L.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
              (L.E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T.subst Ξ.letSubst)) := by
  obtain ⟨hq, answer, _⟩ := pass
  obtain ⟨ck1, ls, bs, r, w0, ck2, hrun, hbs, hred, hlv, -, hbind⟩ := answer_infer answer
  have hrun0 := hrun
  have hnil : (alloc.vec.Vec.new U32).val = [] := rfl
  cases hrun with
  | @cons _ _ _ _ _ _ q' c1 ls1 body r1 t1 bs1 _ _ _ hsA hsubA hpushA hq' hrestA =>
  cases hrestA
  have hbs1 : bs.val = [r1] := by rw [Leap.Refinement.Models.vec_push_val hpushA, hnil]; rfl
  rw [hbs1] at hbs
  obtain rfl : r = r1 := (by simpa using hbs : r1 = r).symm
  obtain ⟨ys0, hys0, hlen0⟩ := openSteps_locals hsA
  have hlsn : ls.val.length = n.val := by rw [hys0, hnil, List.nil_append]; exact hlen0 rfl
  have hlsne : ls.val ≠ [] := fun h0 => by rw [h0] at hlsn; simp at hlsn; omega
  have hbind' := hbind hlsne
  refine ⟨_, ck2, ls, bs, r, w0, hrun0, hbs1, hred, hbind', ?_⟩
  intro G hok hlw hinst hE hK hNat hst hev
  obtain ⟨G', Δ, hinv, ho, -, -, ht, henv, hctx, hkn, hloc, hpar, hus0, -, -⟩ :=
    query_checker_ok (rows := rows) hq hok hlw hinst hE hK hNat hst
  obtain ⟨te, hte⟩ := ho.decodes (by rw [ht]; exact hev)
  -- the opened binders
  obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hloc1, hxs, hob⟩ :=
    openSteps_first hF hsA hinv ho hte .nil (fun h => absurd rfl h) rfl
  rw [hloc, List.nil_append] at hloc1
  rw [hnil, List.nil_append] at hls1
  obtain ⟨hp1, -, hl1, tbA, fs1, hbA, hfs1⟩ := openSteps_post hF hsA hinv ho hte .nil (fun h => absurd rfl h)
  have hfsE : fs1 = ids.map .free := freeArgs_eq hxs (by rw [hls1] at hfs1; exact hfs1)
  have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨hqA, hrawA⟩ := subst_many_post hF (values := alloc.vec.Vec.deref ls) hp1.inv hp1.outer
    (by rw [hdv]; exact hl1) hbA (by rw [hdv]; exact hfs1) hsubA
  rw [hfsE] at hrawA
  rw [hloc] at hob
  have hids : ∀ j (hj : j < ids.length), ids[j].val = 0 + j := hob.ids_val
  have hnodup : ids.Nodup := ids_nodup_of_val hids
  have hidsn : ids.length = n.val := by rw [← hxs.length_eq, ← hls1, hlsn]
  have hzsn : zs.length = n.val := by rw [(hob.length).2, ← (hob.length).1, hidsn]
  -- the reduct
  have hrl : r.val < termLen t1.scope := rawTermDenotes_lt hqA.outer.store.terms.store hrawA
  obtain ⟨G'', hqp2, hlocs2, -, hwl, hmot⟩ := infer_sound hF hqA.inv hqA.outer hus0 hred
  obtain ⟨rw0, hrw0⟩ := hqp2.outer.decodes hwl
  -- the reclosing bind
  have hloc2 : ck2.en.locals.val = zs := by rw [hlocs2]; exact hloc1
  obtain ⟨ys, hys, hfst, hrawz⟩ := opened_varOK (a := ck2.en.t.scope) (locals := ck2.en.locals) (pre := [])
    (hxs.imp fun _ _ h => (hqA.xN.trans hqp2.xN).cells _ _ h)
    (hob.mono (hqA.xN.trans hqp2.xN)) (by rw [hloc2]; rfl) rfl
  obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  have hsmall : (alloc.vec.Vec.deref ls).val.length < 2 ^ 32 := by
    rw [hdv, hls1]
    exact opened_vars_small hxs hnodup (by rw [← hk]; exact hpeelA)
  obtain ⟨hqp3, hraw'⟩ := checker_bind_post hqp2.inv hqp2.outer
    (by rw [hloc2]; intro h0; rw [h0] at hzsn; simp at hzsn; omega)
    (by rw [hdv, hls1]; exact hys) hsmall hrw0 hbind'
  have hd : c1.en.d.val = 0 := by rw [hp1.d, hq.d]; rfl
  refine ⟨hqp3.env.trans (hqp2.env.trans (hqA.env.trans (hp1.env.trans henv))),
    hqp3.context.trans (hqp2.context.trans (hqA.context.trans (hp1.context.trans hctx))),
    hqp3.known.trans (hqp2.known.trans (hqA.known.trans (hp1.known.trans hkn))),
    ht ▸ (hp1.xN.trans (hqA.xN.trans (hqp2.xN.trans hqp3.xN))),
    ht ▸ (hp1.xL.trans (hqA.xL.trans (hqp2.xL.trans hqp3.xL))),
    hqp3.outer.store, hqp3.outer.levels, hqp3.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus bs₁ body₁ hpeel1 bodyNoFree m Ξ hP hWF
  have hnd := nodes_eq_of_agrees hL
  have hnd' : ∀ u : U32, termCell ck'.en.t.scope u.val = L.nodes u.val := hnd
  have hx1 := hqA.xN.trans (hqp2.xN.trans hqp3.xN)
  have hx2 := hqp2.xN.trans hqp3.xN
  -- the peeled binders are the opened ones
  have hpA := peelWrittenBinders_mono hx1 n.val e hpeelA
  rw [peelWrittenBinders_congr hnd' n.val e, hpeel1] at hpA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpA).symm
  have hlen : ids.length = n.val := hidsn
  -- the opened body is closed
  have hrA := rawTermDenotes_congr hnd' (hrawA.mono hx2.cells)
  have hbAL := rawTermDenotes_congr hnd' (hbA.mono hx1.cells)
  have hnoFree := bodyNoFree _ hbAL
  have avoids := inferSuccessAvoids hqA.inv hred
  have hclA : (tbA.substBlock (ids.map .free) 0).maxBound = 0 :=
    Nat.le_zero.mp (maxBound_le_of_avoids (fun _ => rfl) hrawA (fun i _ => avoids i))
  have hmbA := maxBound_le_of_substBlock_free ids tbA 0 hclA.le
  have heClA : RawTermDenotes L.nodes body (closeStack (tbA.substBlock (ids.map .free) 0) ids.reverse 0) := by
    rw [closeStack_substBlock_free hnodup tbA 0 hnoFree (by omega)]; exact hbAL
  -- the telescope of the opened locals
  have hpre : zs <+: ck'.en.locals.val := by
    obtain ⟨added, hadd⟩ := hqp3.locals
    exact ⟨added, by rw [hadd, hloc2]⟩
  obtain ⟨ρ, hΓ, hEnvT, hrig, hfresh, hfree, hlocOK⟩ := openedTele_sound (T := G''.locals) (Δ := Δ)
    hL.knownMatch hL hnd (zsF := ck'.en.locals.val)
    (fun lid l hl => by
      obtain ⟨tyE, hget, hev⟩ := hqp3.inv.extra.openLocals lid l hl
      exact ⟨tyE, hget, Evidence.replays hev rfl⟩)
    (fun c hc => .inl (.inr hc)) (fun z hz c hc => .inr ⟨z, hz, hc⟩) hP hWF hlen
    ((hob.mono hx1).congr hnd') hpre
  obtain ⟨hagree, hall⟩ := freeMapAgrees_of_opened hlen hnodup (fun j hj => by rw [hids j hj]; omega) hfresh hfree
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context } 0 Ξ.toCtx ρ Ξ _
      Ξ.letSubst :=
    ⟨hΓ, CtxEquiv.refl hΓ, fun _ => .inl rfl, hagree, hlocOK, fun lvl hne => absurd (hrig lvl) hne,
      ⟨Nat.zero_le _, fun j x hj _ => absurd hj (by omega)⟩⟩
  have hLocOK : LocalsOK (engineWorld ck'.en) L Ξ.toCtx ρ (G''.locals Δ.context) := by
    refine ⟨fun lid l hl => hall l.index ?_, hlocOK⟩
    obtain ⟨_, hget, -⟩ := hqp2.inv.extra.openLocals lid l hl
    rw [hloc2] at hget
    have := (List.getElem?_eq_some_iff.mp hget).1
    omega
  -- the inferred type reads back
  have hauth : NativeAuthorizedPersists ck2.en ck'.en := fun nn hnn => by
    rw [hqp3.env, hqp3.context]
    exact (hF ck2.en.t ck'.en.t ck2.en.env ck2.en.context rows nn hqp2.outer.store hqp2.outer.levels
      hqp2.outer.env hqp3.xN hqp3.xL).2 hnn
  have hWX : WorldExtends (engineWorld ck2.en) (engineWorld ck'.en) :=
    engineWorld_extends hqp3.xN hqp3.xL hqp3.env hqp3.known hauth
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w0 := by
    have h1 := check_levels_sound hqp2.outer.store hqp2.outer.levels hlv
    rw [hqp2.inv.frame.params] at h1
    exact h1.mono_world hWX
  have hm := hmot g
  change InferMotive g ck2.en G'' Δ c1.en.d.val r w0 at hm
  rw [hd] at hm
  obtain ⟨e', T', hde, hpte, hty, -, r', hdr, hptr, hEq, -⟩ := hm (engineWorld ck'.en) G''.locals
    { Δ with locals := G''.locals Δ.context } L hWX (fun _ _ _ h => h)
    ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ (hL.of_sub fun c hc => .inl hc) (hps.trans hpar.symm) hus hlvIn
    Ξ.toCtx ρ Ξ _ Ξ.letSubst hfr hLocOK hEnvT
    (fun i _ => avoids_of_closed (nodes := termCell ck'.en.t.scope) (fun _ => rfl) (hrawA.mono hx2.cells) hclA i)
  obtain ⟨u, hTu⟩ := Defeq.regular hty
  have hTr := hEq _ hTu
  have htyR := Defeq.defeqDF hTr hty
  -- reclosing
  obtain ⟨hdenE, hptE⟩ := exprDenotes_reclose hlen hnodup hde hpte hrA heClA
  have hrw0L := rawTermDenotes_congr hnd' (hrw0.mono hqp3.xN.cells)
  obtain ⟨ds, resBody, hR, hdslen, hds, hbody⟩ :=
    bindRaw_reclosed false ys List.nil (rawTermDenotes_congr hnd' hraw')
  rw [hfst, List.append_nil] at hbody
  obtain ⟨hdenB, hptB⟩ := exprDenotes_reclose hlen hnodup hdr hptr hrw0L hbody
  have hysn : ys.length = n.val := by rw [← hlen, ← hfst, List.length_map]
  have hdsn : ds.length = n.val := by rw [hdslen, hysn]
  have hobL := (hob.mono hx1).congr hnd'
  have hD : DomainsRead L ds Ξ := domainsRead_of_opened hP hobL (by rw [hdsn, ← (hob.length).1, hlen])
    (fun i hdi hzi => by
      have hyi : i < ys.length := by omega
      refine ⟨ys[i].2, rawTermDenotes_congr hnd' ((hrawz i hyi hzi).mono hqp3.xN.cells), ?_⟩
      have h1 := hds i hdi (by omega)
      rwa [List.append_nil, List.map_take, hfst] at h1)
  refine ⟨ds, resBody, e', r', u, by rw [← hdsn]; exact hR.peelPis,
    (returnedDomainsMatch_of_domainsRead hD hWF).2, ⟨hdenB, Defeq.right hTr, fun r₂ h₂ =>
      exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hdenB h₂ (Defeq.right hTr)⟩,
    hptB, ⟨hdenE, htyR, fun r₂ h₂ =>
      exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hdenE h₂ htyR⟩,
    hptE, Defeq.right hTr, htyR⟩

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::infer_under` with binders to open (`parse/query.rs:38-43`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, in every
logical world agreeing with the final checker's world on the opened body, the opened locals' types and the
materialized local frame: for safely scoped input and every well-formed telescope read from its peeled binders,
the returned term has `n` Πs whose domains match the source binders as `QueryPost` asks, and a body read in the
telescope as a type of a reading of the peeled body. The checker keeps the pass's environment, context and known
constants and extends its terms, which the returned input keeps with their invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem infer_under_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck1 ck2 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      QueryStart inp (.Infer e) ready store ∧ QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck') ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < termLen t.scope →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ {pre' : punitEnv.as ⟶ L.E.as} (B' : BindingTable L.E pre') (A : CapturedArenas),
            A.nodes = L.nodes → SafeScopedExpr B' A L.ps 0 e →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
            ∃ (piDoms : List U32) (resBody : U32) (e₀ T : Expr L.ζ L.ps.length n.val) (uT : Level L.ps.length),
              peelWrittenPis L.nodes n.val w = some (piDoms, resBody) ∧
              (∀ A' : CapturedArenas, A'.nodes = L.nodes → A'.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A' L.ps L.hnodup Ξ piDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody T (.sort uT) ∧
              ExprProjTeleOK L.E L.B L.nodes resBody T ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₀
                (T.subst Ξ.letSubst) ∧
              ExprProjTeleOK L.E L.B L.nodes body₁ e₀ ∧
              (L.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
              (L.E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T.subst Ξ.letSubst)) := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, pass, hout⟩ :=
    query_last_pass (infer_under_query h)
  obtain ⟨ck1, ck2, ls, bs, r, w0, openRun, bodies, checkCall, reclose, sound⟩ := infer_pass_sound hF hn pass (g := g) (rows := rows) (kn := kn)
  refine ⟨ready, store, s, t, ck, ck1, ck2, ck', ls, bs, r, w0, start, passes, pass.1, openRun, bodies, checkCall, reclose, pass.2.2, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst he
  obtain ⟨env, ctx, known, nodes, levels, storeOK, levelWF, inst, Δfin, semantics⟩ :=
    sound G hok hlw hinst hE hK hNat hst he
  have outTerms := congrArg parse.Input.t hout
  refine ⟨env, ctx, known, nodes, levels, outTerms, outTerms.symm ▸ storeOK, outTerms.symm ▸ levelWF,
    outTerms.symm ▸ inst, Δfin, ?_⟩
  intro L hL hps hus _ B' A hAn hsafe bs body peel
  apply semantics L hL hps hus bs body peel
  intro raw read
  have scopedBody := safeScoped_peel n.val hsafe (by rw [hAn]; exact peel)
  exact (safeScoped_raw scopedBody (by rw [hAn]; exact read)).1

#print axioms infer_under_sound

end Layered.Check
